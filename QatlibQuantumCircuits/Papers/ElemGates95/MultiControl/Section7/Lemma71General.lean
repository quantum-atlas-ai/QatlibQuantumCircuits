/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumCircuits.Papers.ElemGates95.MultiControl.Section7.GrayParity

@[expose] public section

/-!
# General-n Lemma 7.1 circuit construction for ElemGates95

This module proves Lemma 7.1 of [BarencoEtAl1995] (Section 7, pp. 17–18) for every `n ≥ 3`:
for any unitary `U ∈ U(2)` and any `n - 1` distinct control wires disjoint from the target `t`,
choosing a unitary `2^(n - 2)`-th root `V` (`V^(2^(n - 2)) = U`) yields an explicit recursive
Gray-code network composed of:

* `2^(n - 1) - 1` singly controlled `∧₁(V)` / `∧₁(V†)` gates, and
* `2^(n - 1) - 2` CNOT (`∧₁(σx)`) gates,

for `2^n - 3` two-qubit gates in total, implementing `∧_{n - 1}(U)` exactly on every target
state with no workspace qubits and restoring all control wires. Expanding each `∧₁(V)` /
`∧₁(V†)` into 6 elementary gates (`multiKnownPairSteps`) further yields a legal, query-free
`ReflectionGate` circuit of length `7 * 2^(n - 1) - 8`.

## Main statements

* `lemma7_1_paper`: exact two-qubit network with `2^(n - 1) - 1` `∧₁(V)`/`∧₁(V†)` gates and
  `2^(n - 1) - 2` CNOTs for every `n ≥ 3`.
* `lemma7_1_elementary`: legal, query-free elementary `ReflectionGate` compilation of the
  Lemma 7.1 circuit of length `7 * 2^(n - 1) - 8`.

## References

* [Barenco et al., 1995][BarencoEtAl1995], Section 7, Lemma 7.1.
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Papers.ElemGates95.MultiControl.Section7
open scoped BigOperators

namespace QatlibQuantumCircuits.ElemGates95

/-! ## Gate vocabulary for Lemma 7.1 two-qubit networks -/

/-- A two-qubit gate used in the Lemma 7.1 network: either a CNOT `∧₁(σx)` or a singly
controlled `∧₁(V)` (`inv = false`) / `∧₁(V†)` (`inv = true`). -/
inductive Lemma71Gate (N : ℕ) where
  | cnot (c t : Fin N)
  | ctrlV (c t : Fin N) (inv : Bool)

/-- Matrix semantics of a `Lemma71Gate` on `Reg N` with root unitary `V`. -/
def lemma71GateMatrix {N : ℕ} (V : Matrix Bool Bool ℂ) :
    Lemma71Gate N → Matrix (Reg N) (Reg N) ℂ
  | .cnot c t => cnotGate N c t
  | .ctrlV c t inv =>
      let W := if inv then Vᴴ else V
      fun x y =>
        if ∀ k : Fin N, k ≠ t → x k = y k then
          (if x c then W (x t) (y t) else (1 : Matrix Bool Bool ℂ) (x t) (y t))
        else 0

/-- Compile a `Lemma71Gate` list into a two-qubit `Circuit (Reg N)` in left-to-right order. -/
def compileLemma71 {N : ℕ} (V : Matrix Bool Bool ℂ) (gs : List (Lemma71Gate N)) :
    Circuit (Reg N) :=
  gs.map (fun g => Step.gate (lemma71GateMatrix V g))

/-- Expand a `Lemma71Gate` list into elementary `ReflectionGate N` steps (1 CNOT per `.cnot`,
and 6 elementary gates via `multiKnownPairSteps` per `.ctrlV`). -/
def expandLemma71 {N : ℕ} (V : Matrix Bool Bool ℂ) (gs : List (Lemma71Gate N)) :
    List (ReflectionGate N) :=
  let p := knownQubitAnglesOfUnitary V
  let padj := knownQubitAngleAdjoint p
  gs.flatMap fun g =>
    match g with
    | .cnot c t => [.inr (c, t)]
    | .ctrlV c t inv => multiKnownPairSteps c t (if inv then padj else p)

/-- Number of `∧₁(V)` / `∧₁(V†)` gates in a `Lemma71Gate` word. -/
def lemma71CtrlVCount {N : ℕ} (gs : List (Lemma71Gate N)) : ℕ :=
  (gs.filter fun g => match g with | .ctrlV _ _ _ => true | .cnot _ _ => false).length

/-- Number of CNOT (`∧₁(σx)`) gates in a `Lemma71Gate` word. -/
def lemma71CnotCount {N : ℕ} (gs : List (Lemma71Gate N)) : ℕ :=
  (gs.filter fun g => match g with | .cnot _ _ => true | .ctrlV _ _ _ => false).length

/-! ## Reflected Gray flip sequence on subsets of `Fin m` -/

private def grayFlips : (m : ℕ) → List (Fin m)
  | 0 => []
  | m + 1 => (grayFlips m).map Fin.succ ++ [0] ++ (grayFlips m).reverse.map Fin.succ

private def applyFlips {m : ℕ} (S : Finset (Fin m)) (l : List (Fin m)) : Finset (Fin m) :=
  l.foldl (fun A k => symmDiff A {k}) S

private def grayTrace {m : ℕ} (S : Finset (Fin m)) : List (Fin m) → List (Finset (Fin m))
  | [] => [S]
  | k :: ks => S :: grayTrace (symmDiff S {k}) ks

private theorem grayFlips_length : ∀ m : ℕ, (grayFlips m).length = 2 ^ m - 1
  | 0 => rfl
  | m + 1 => by
      simp only [grayFlips, List.length_append, List.length_map, List.length_reverse,
        List.length_singleton, grayFlips_length m]
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      rw [pow_succ]
      omega

private theorem applyFlips_append {m : ℕ} (S : Finset (Fin m)) (l₁ l₂ : List (Fin m)) :
    applyFlips S (l₁ ++ l₂) = applyFlips (applyFlips S l₁) l₂ :=
  List.foldl_append

private theorem symmDiff_singleton_cancel {m : ℕ} (A : Finset (Fin m)) (k : Fin m) :
    symmDiff (symmDiff A {k}) {k} = A := by
  rw [symmDiff_assoc, symmDiff_self, symmDiff_bot]

private theorem applyFlips_reverse_cancel {m : ℕ} (S : Finset (Fin m)) (l : List (Fin m)) :
    applyFlips (applyFlips S l) l.reverse = S := by
  induction l generalizing S with
  | nil => rfl
  | cons k ks ih =>
      simp only [applyFlips, List.foldl_cons, List.reverse_cons, List.foldl_append,
        List.foldl_nil]
      change symmDiff (applyFlips (applyFlips (symmDiff S {k}) ks) ks.reverse) {k} = S
      rw [ih, symmDiff_singleton_cancel]

private theorem applyFlips_symmDiff_comm {m : ℕ} (S B : Finset (Fin m)) (l : List (Fin m)) :
    applyFlips (symmDiff S B) l = symmDiff (applyFlips S l) B := by
  induction l generalizing S with
  | nil => rfl
  | cons k ks ih =>
      simp only [applyFlips, List.foldl_cons]
      have h : symmDiff (symmDiff S B) {k} = symmDiff (symmDiff S {k}) B := by
        rw [symmDiff_assoc, symmDiff_comm B {k}, ← symmDiff_assoc]
      rw [h]
      exact ih (symmDiff S {k})

private theorem applyFlips_map_succ {m : ℕ} (S : Finset (Fin m)) (l : List (Fin m)) :
    applyFlips (S.map (Fin.succEmb m)) (l.map Fin.succ) =
      (applyFlips S l).map (Fin.succEmb m) := by
  induction l generalizing S with
  | nil => rfl
  | cons k ks ih =>
      simp only [applyFlips, List.map_cons, List.foldl_cons]
      have hstep : symmDiff (S.map (Fin.succEmb m)) {k.succ} =
          (symmDiff S {k}).map (Fin.succEmb m) := by
        ext x
        simp only [Finset.mem_symmDiff, Finset.mem_map, Finset.mem_singleton, Fin.coe_succEmb]
        constructor
        · rintro (⟨⟨a, ha, rfl⟩, hne⟩ | ⟨rfl, hnot⟩)
          · refine ⟨a, Or.inl ⟨ha, fun h => hne (congrArg Fin.succ h)⟩, rfl⟩
          · refine ⟨k, Or.inr ⟨rfl, fun hk => hnot ⟨k, hk, rfl⟩⟩, rfl⟩
        · rintro ⟨a, (⟨ha, hne⟩ | ⟨rfl, hnot⟩), rfl⟩
          · exact Or.inl ⟨⟨a, ha, rfl⟩, fun h => hne (Fin.succ_injective _ h)⟩
          · refine Or.inr ⟨rfl, ?_⟩
            rintro ⟨b, hb, hbe⟩
            exact hnot (Fin.succ_injective _ hbe ▸ hb)
      rw [hstep]
      exact ih (symmDiff S {k})

private theorem applyFlips_grayFlips_succ (m : ℕ) :
    applyFlips (∅ : Finset (Fin (m + 1))) (grayFlips (m + 1)) = {0} := by
  simp only [grayFlips, applyFlips_append]
  have h0 : applyFlips (applyFlips ∅ ((grayFlips m).map Fin.succ)) [0] =
      symmDiff (applyFlips ∅ ((grayFlips m).map Fin.succ)) {0} := rfl
  rw [h0, applyFlips_symmDiff_comm]
  have hrev : (grayFlips m).reverse.map Fin.succ = ((grayFlips m).map Fin.succ).reverse :=
    List.map_reverse
  rw [hrev, applyFlips_reverse_cancel]
  simp

private theorem grayTrace_append_cons {m : ℕ} (S : Finset (Fin m)) (l₁ : List (Fin m))
    (k : Fin m) (l₂ : List (Fin m)) :
    grayTrace S (l₁ ++ k :: l₂) =
      grayTrace S l₁ ++ grayTrace (symmDiff (applyFlips S l₁) {k}) l₂ := by
  induction l₁ generalizing S with
  | nil => rfl
  | cons a as ih =>
      simp only [List.cons_append, grayTrace]
      rw [ih (symmDiff S {a})]
      rfl

private theorem grayTrace_reverse {m : ℕ} (S : Finset (Fin m)) (l : List (Fin m)) :
    grayTrace (applyFlips S l) l.reverse = (grayTrace S l).reverse := by
  induction l generalizing S with
  | nil => rfl
  | cons k ks ih =>
      have hstep : applyFlips S (k :: ks) = applyFlips (symmDiff S {k}) ks := rfl
      rw [hstep, List.reverse_cons, grayTrace]
      have h1 : grayTrace (applyFlips (symmDiff S {k}) ks) (ks.reverse ++ [k]) =
          grayTrace (applyFlips (symmDiff S {k}) ks) ks.reverse ++
            grayTrace (symmDiff (applyFlips (applyFlips (symmDiff S {k}) ks) ks.reverse) {k}) [] :=
        grayTrace_append_cons _ ks.reverse k []
      rw [h1, ih (symmDiff S {k}), applyFlips_reverse_cancel, symmDiff_singleton_cancel]
      simp [grayTrace]

private theorem grayTrace_symmDiff {m : ℕ} (S B : Finset (Fin m)) (l : List (Fin m)) :
    grayTrace (symmDiff S B) l = (grayTrace S l).map (fun A => symmDiff A B) := by
  induction l generalizing S with
  | nil => rfl
  | cons k ks ih =>
      simp only [grayTrace, List.map_cons]
      have h : symmDiff (symmDiff S B) {k} = symmDiff (symmDiff S {k}) B := by
        rw [symmDiff_assoc, symmDiff_comm B {k}, ← symmDiff_assoc]
      rw [h, ih (symmDiff S {k})]

private theorem grayTrace_map_succ {m : ℕ} (S : Finset (Fin m)) (l : List (Fin m)) :
    grayTrace (S.map (Fin.succEmb m)) (l.map Fin.succ) =
      (grayTrace S l).map (fun A => A.map (Fin.succEmb m)) := by
  induction l generalizing S with
  | nil => rfl
  | cons k ks ih =>
      simp only [List.map_cons, grayTrace]
      have hstep : symmDiff (S.map (Fin.succEmb m)) {k.succ} =
          (symmDiff S {k}).map (Fin.succEmb m) := by
        ext x
        simp only [Finset.mem_symmDiff, Finset.mem_map, Finset.mem_singleton, Fin.coe_succEmb]
        constructor
        · rintro (⟨⟨a, ha, rfl⟩, hne⟩ | ⟨rfl, hnot⟩)
          · refine ⟨a, Or.inl ⟨ha, fun h => hne (congrArg Fin.succ h)⟩, rfl⟩
          · refine ⟨k, Or.inr ⟨rfl, fun hk => hnot ⟨k, hk, rfl⟩⟩, rfl⟩
        · rintro ⟨a, (⟨ha, hne⟩ | ⟨rfl, hnot⟩), rfl⟩
          · exact Or.inl ⟨⟨a, ha, rfl⟩, fun h => hne (Fin.succ_injective _ h)⟩
          · refine Or.inr ⟨rfl, ?_⟩
            rintro ⟨b, hb, hbe⟩
            exact hnot (Fin.succ_injective _ hbe ▸ hb)
      rw [hstep, ih (symmDiff S {k})]

private theorem grayTrace_succ (m : ℕ) :
    grayTrace (∅ : Finset (Fin (m + 1))) (grayFlips (m + 1)) =
      (grayTrace ∅ (grayFlips m)).map (fun A => A.map (Fin.succEmb m)) ++
      (grayTrace ∅ (grayFlips m)).reverse.map (fun A => symmDiff (A.map (Fin.succEmb m)) {0}) := by
  have hsplit : grayFlips (m + 1) =
      (grayFlips m).map Fin.succ ++ (0 :: (grayFlips m).reverse.map Fin.succ) := by
    simp [grayFlips]
  rw [hsplit, grayTrace_append_cons]
  have h1 : grayTrace (∅ : Finset (Fin (m + 1))) ((grayFlips m).map Fin.succ) =
      (grayTrace ∅ (grayFlips m)).map (fun A => A.map (Fin.succEmb m)) := by
    simpa only [Finset.map_empty] using grayTrace_map_succ (∅ : Finset (Fin m)) (grayFlips m)
  have hrev : (grayFlips m).reverse.map Fin.succ = ((grayFlips m).map Fin.succ).reverse :=
    List.map_reverse
  rw [hrev, grayTrace_symmDiff, grayTrace_reverse, h1, ← List.map_reverse, List.map_map]
  rfl

private theorem grayTrace_nodup : ∀ m : ℕ, (grayTrace (∅ : Finset (Fin m)) (grayFlips m)).Nodup
  | 0 => by simp [grayFlips, grayTrace]
  | m + 1 => by
      rw [grayTrace_succ]
      have hinj1 : Function.Injective (fun A : Finset (Fin m) => A.map (Fin.succEmb m)) := by
        intro A B h
        ext i
        have := Finset.ext_iff.mp h i.succ
        simpa using this
      have hinj2 : Function.Injective
          (fun A : Finset (Fin m) => symmDiff (A.map (Fin.succEmb m)) {0}) := by
        intro A B h
        have h' : A.map (Fin.succEmb m) = B.map (Fin.succEmb m) := by
          have := congrArg (fun X => symmDiff X {0}) h
          simpa only [symmDiff_singleton_cancel] using this
        exact hinj1 h'
      refine List.Nodup.append
        ((grayTrace_nodup m).map hinj1)
        ((List.nodup_reverse.mpr (grayTrace_nodup m)).map hinj2) ?_
      intro X hX1 hX2
      simp only [List.mem_map] at hX1 hX2
      obtain ⟨A, _, rfl⟩ := hX1
      obtain ⟨B, _, hB⟩ := hX2
      have h0A : (0 : Fin (m + 1)) ∉ A.map (Fin.succEmb m) := by simp
      have h0B : (0 : Fin (m + 1)) ∈ symmDiff (B.map (Fin.succEmb m)) {0} := by
        simp [Finset.mem_symmDiff]
      rw [hB] at h0B
      exact h0A h0B

private theorem mem_grayTrace : ∀ {m : ℕ} (S : Finset (Fin m)),
    S ∈ grayTrace (∅ : Finset (Fin m)) (grayFlips m)
  | 0, S => by
      have hS : S = ∅ := by ext i; exact Fin.elim0 i
      subst hS; simp [grayFlips, grayTrace]
  | m + 1, S => by
      rw [grayTrace_succ, List.mem_append, List.mem_map, List.mem_map]
      let A : Finset (Fin m) := Finset.univ.filter (fun i => i.succ ∈ S)
      by_cases h0 : (0 : Fin (m + 1)) ∈ S
      · right
        refine ⟨A, List.mem_reverse.mpr (mem_grayTrace A), ?_⟩
        ext x
        refine Fin.cases ?_ ?_ x
        · simp [Finset.mem_symmDiff, h0]
        · intro i
          simp [A, Finset.mem_symmDiff]
      · left
        refine ⟨A, mem_grayTrace A, ?_⟩
        ext x
        refine Fin.cases ?_ ?_ x
        · simp [h0]
        · intro i
          simp [A]

private theorem grayTrace_sum {m : ℕ} (f : Finset (Fin m) → ℤ) :
    ((grayTrace (∅ : Finset (Fin m)) (grayFlips m)).map f).sum =
      ∑ S : Finset (Fin m), f S := by
  rw [(List.sum_toFinset f (grayTrace_nodup m)).symm]
  have hset : (grayTrace (∅ : Finset (Fin m)) (grayFlips m)).toFinset = Finset.univ := by
    ext S; simp [mem_grayTrace S]
  rw [hset]

/-! ## Subset parity and gate actions -/

private def subsetParity {N m : ℕ} (c : ℕ → Fin N) (x : Reg N) (S : Finset (Fin m)) : Bool :=
  decide (Odd (S.filter (fun i : Fin m => x (c i.val))).card)

private theorem subsetParity_empty {N m : ℕ} (c : ℕ → Fin N) (x : Reg N) :
    subsetParity c x (∅ : Finset (Fin m)) = false := by
  simp [subsetParity]

private theorem subsetParity_singleton {N m : ℕ} (c : ℕ → Fin N) (x : Reg N) (k : Fin m) :
    subsetParity c x {k} = x (c k.val) := by
  cases h : x (c k.val) <;> simp [subsetParity, Finset.filter_singleton, h]

private theorem subsetParity_symmDiff_singleton {N m : ℕ} (c : ℕ → Fin N) (x : Reg N)
    (S : Finset (Fin m)) (k : Fin m) :
    subsetParity c x (symmDiff S {k}) = (subsetParity c x S ^^ x (c k.val)) := by
  classical
  by_cases hk : k ∈ S
  · have hsd : symmDiff S {k} = S.erase k := by
      ext i; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
      by_cases hik : i = k
      · subst hik; simp [hk]
      · simp [hik]
    rw [hsd]
    cases hx : x (c k.val)
    · have hf : (S.erase k).filter (fun i => x (c i.val)) = S.filter (fun i => x (c i.val)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hi⟩, hxi⟩; exact ⟨hi, hxi⟩
        · rintro ⟨hi, hxi⟩
          refine ⟨⟨?_, hi⟩, hxi⟩
          rintro rfl; simp [hx] at hxi
      simp [subsetParity, hf]
    · have hf : (S.erase k).filter (fun i => x (c i.val)) =
          (S.filter (fun i => x (c i.val))).erase k := by
        ext i; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      have hkm : k ∈ S.filter (fun i => x (c i.val)) := by simp [hk, hx]
      have hcard : (S.filter (fun i => x (c i.val))).card =
          ((S.filter (fun i => x (c i.val))).erase k).card + 1 :=
        (Finset.card_erase_add_one hkm).symm
      simp only [subsetParity, hf, Bool.xor_true, hcard]
      by_cases ho : Odd ((S.filter (fun i => x (c i.val))).erase k).card
      · have hne : ¬ Odd (((S.filter (fun i => x (c i.val))).erase k).card + 1) := by
          obtain ⟨q, hq⟩ := ho; rw [hq]; intro ⟨r, hr⟩; omega
        simp [ho, hne]
      · have ho' : Odd (((S.filter (fun i => x (c i.val))).erase k).card + 1) := by
          rw [Nat.not_odd_iff_even] at ho
          obtain ⟨q, hq⟩ := ho; exact ⟨q, by omega⟩
        simp [ho, ho']
  · have hsd : symmDiff S {k} = insert k S := by
      ext i; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
      by_cases hik : i = k
      · subst hik; simp [hk]
      · simp [hik]
    rw [hsd]
    cases hx : x (c k.val)
    · have hf : (insert k S).filter (fun i => x (c i.val)) = S.filter (fun i => x (c i.val)) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hi, hxi⟩
          · simp [hx] at hxi
          · exact ⟨hi, hxi⟩
        · rintro ⟨hi, hxi⟩; exact ⟨Or.inr hi, hxi⟩
      simp [subsetParity, hf]
    · have hf : (insert k S).filter (fun i => x (c i.val)) =
          insert k (S.filter (fun i => x (c i.val))) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨rfl | hi, hxi⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hi, hxi⟩
        · rintro (rfl | ⟨hi, hxi⟩)
          · exact ⟨Or.inl rfl, hx⟩
          · exact ⟨Or.inr hi, hxi⟩
      have hkn : k ∉ S.filter (fun i => x (c i.val)) := fun h => hk (Finset.mem_filter.mp h).1
      rw [subsetParity, hf, Finset.card_insert_of_notMem hkn, subsetParity, Bool.xor_true]
      by_cases ho : Odd (S.filter (fun i => x (c i.val))).card
      · have hne : ¬ Odd ((S.filter (fun i => x (c i.val))).card + 1) := by
          obtain ⟨q, hq⟩ := ho; rw [hq]; intro ⟨r, hr⟩; omega
        simp [ho, hne]
      · have ho' : Odd ((S.filter (fun i => x (c i.val))).card + 1) := by
          rw [Nat.not_odd_iff_even] at ho
          obtain ⟨q, hq⟩ := ho; exact ⟨q, by omega⟩
        simp [ho, ho']

private theorem multiWireState_ctrlV {N : ℕ} (a t : Fin N) (hat : a ≠ t)
    (V : Matrix Bool Bool ℂ) (inv : Bool) (x : Reg N) (φ : QState Bool) :
    ApplyGate (lemma71GateMatrix V (.ctrlV a t inv)) (multiWireState t x φ) =
      multiWireState t x (ApplyGate (if x a then (if inv then Vᴴ else V) else 1) φ) := by
  let W := if inv then Vᴴ else V
  funext y
  simp only [ApplyGate, Matrix.mulVec, dotProduct, multiWireState, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, ket_apply, lemma71GateMatrix]
  change (∑ z : Reg N,
      (if ∀ k : Fin N, k ≠ t → y k = z k then
        if y a = true then W (y t) (z t) else (1 : Matrix Bool Bool ℂ) (y t) (z t)
      else 0) *
      (φ false * (if z = Function.update x t false then 1 else 0) +
       φ true * (if z = Function.update x t true then 1 else 0))) =
      ((∑ b : Bool, (if x a = true then W else 1) false b * φ b) *
        (if y = Function.update x t false then 1 else 0) +
       (∑ b : Bool, (if x a = true then W else 1) true b * φ b) *
        (if y = Function.update x t true then 1 else 0))
  by_cases hxy : ∀ k : Fin N, k ≠ t → y k = x k
  · have hya : y a = x a := hxy a hat
    have hupd : ∀ b : Bool, (∀ k : Fin N, k ≠ t → y k = Function.update x t b k) := by
      intro b k hk; rw [Function.update_of_ne hk]; exact hxy k hk
    have hne : Function.update x t false ≠ Function.update x t true := by
      intro h; have := congrFun h t; simp at this
    have hsum : (∑ z : Reg N,
        (if ∀ k : Fin N, k ≠ t → y k = z k then
          if y a = true then W (y t) (z t) else (1 : Matrix Bool Bool ℂ) (y t) (z t)
        else 0) *
        (φ false * (if z = Function.update x t false then 1 else 0) +
         φ true * (if z = Function.update x t true then 1 else 0))) =
        (if x a = true then W (y t) false else (1 : Matrix Bool Bool ℂ) (y t) false) * φ false +
        (if x a = true then W (y t) true else (1 : Matrix Bool Bool ℂ) (y t) true) * φ true := by
      rw [Finset.sum_eq_add (Function.update x t false) (Function.update x t true) hne]
      · rw [ite_eq_left (hupd false), ite_eq_left (hupd true)]
        simp only [hya, hne, hne.symm, ite_true, ite_false,
          mul_one, mul_zero, add_zero, zero_add]
        rw [Function.update_self, Function.update_self]
      · rintro z _ ⟨hz0, hz1⟩; simp [hz0, hz1]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    have hyt : y = Function.update x t (y t) := by
      funext k; by_cases hk : k = t
      · subst hk; simp
      · rw [Function.update_of_ne hk]; exact hxy k hk
    cases hy : y t
    · have heq : y = Function.update x t false := by simpa [hy] using hyt
      rw [heq]
      simp only [ite_true, ite_false, hne, mul_one, mul_zero, add_zero, Fintype.sum_bool]
      cases hxa : x a <;> simp [add_comm]
    · have heq : y = Function.update x t true := by simpa [hy] using hyt
      rw [heq]
      simp only [ite_true, ite_false, hne.symm, mul_one, mul_zero, zero_add, Fintype.sum_bool]
      cases hxa : x a <;> simp [add_comm]
  · have hno : ∀ b : Bool, y ≠ Function.update x t b := by
      intro b h; apply hxy; intro k hk; rw [h, Function.update_of_ne hk]
    rw [ite_eq_right (hno false), ite_eq_right (hno true)]
    simp only [mul_zero, add_zero]
    apply Finset.sum_eq_zero
    intro z _
    by_cases hz0 : z = Function.update x t false
    · subst hz0
      have hcond : ¬ ∀ k : Fin N, k ≠ t → y k = Function.update x t false k := by
        intro h; apply hxy; intro k hk
        simpa [Function.update_of_ne hk] using h k hk
      simp [hcond]
    · by_cases hz1 : z = Function.update x t true
      · subst hz1
        have hcond : ¬ ∀ k : Fin N, k ≠ t → y k = Function.update x t true k := by
          intro h; apply hxy; intro k hk
          simpa [Function.update_of_ne hk] using h k hk
        simp [hcond]
      · simp [hz0, hz1]

private theorem multiWireState_cnot_ctrl {N : ℕ} (a b t : Fin N)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (x : Reg N) (φ : QState Bool) :
    ApplyGate (cnotGate N a b) (multiWireState t x φ) =
      multiWireState t (Function.update x b (x b ^^ x a)) φ := by
  have hcb : ∀ v : Bool,
      ApplyGate (cnotGate N a b) (Qatlib.Foundations.PureStateMath.Ket (Function.update x t v)) =
        Qatlib.Foundations.PureStateMath.Ket
          (Function.update (Function.update x b (x b ^^ x a)) t v) := by
    intro v
    rw [applyGate_cnotGate_ket (n := N) a b hab (Function.update x t v)]
    congr 1; funext k
    by_cases hkt : k = t
    · subst hkt; simp [hbt.symm]
    · by_cases hkb : k = b
      · subst hkb; simp [hbt, Function.update_of_ne hat]
      · simp [hkt, hkb]
  simp only [multiWireState, ApplyGate, Matrix.mulVec_add, Matrix.mulVec_smul]
  change φ false • ApplyGate (cnotGate N a b)
        (Qatlib.Foundations.PureStateMath.Ket (Function.update x t false)) +
      φ true • ApplyGate (cnotGate N a b)
        (Qatlib.Foundations.PureStateMath.Ket (Function.update x t true)) = _
  rw [hcb false, hcb true]

/-! ## Recursive Lemma 7.1 word construction -/

private def grayLayerAux {N m : ℕ} (c : ℕ → Fin N) (w t : Fin N)
    (S : Finset (Fin m)) : List (Fin m) → List (Lemma71Gate N)
  | [] => []
  | k :: ks =>
      let S' := symmDiff S {k}
      .cnot (c k.val) w :: .ctrlV w t (decide (Odd S'.card)) :: grayLayerAux c w t S' ks

private def grayLayer {N : ℕ} (c : ℕ → Fin N) (t : Fin N) (m : ℕ) : List (Lemma71Gate N) :=
  .ctrlV (c m) t false :: grayLayerAux c (c m) t (∅ : Finset (Fin m)) (grayFlips m) ++
    [.cnot (c 0) (c m)]

private def lemma71Word {N : ℕ} (c : ℕ → Fin N) (t : Fin N) : ℕ → List (Lemma71Gate N)
  | 0 => []
  | 1 => [.ctrlV (c 0) t false]
  | m + 2 => lemma71Word c t (m + 1) ++ grayLayer c t (m + 1)

private theorem lemma71CtrlVCount_append {N : ℕ} (l₁ l₂ : List (Lemma71Gate N)) :
    lemma71CtrlVCount (l₁ ++ l₂) = lemma71CtrlVCount l₁ + lemma71CtrlVCount l₂ := by
  simp [lemma71CtrlVCount, List.filter_append]

private theorem lemma71CnotCount_append {N : ℕ} (l₁ l₂ : List (Lemma71Gate N)) :
    lemma71CnotCount (l₁ ++ l₂) = lemma71CnotCount l₁ + lemma71CnotCount l₂ := by
  simp [lemma71CnotCount, List.filter_append]

private theorem grayLayerAux_counts {N m : ℕ} (c : ℕ → Fin N) (w t : Fin N)
    (S : Finset (Fin m)) (l : List (Fin m)) :
    lemma71CtrlVCount (grayLayerAux c w t S l) = l.length ∧
      lemma71CnotCount (grayLayerAux c w t S l) = l.length ∧
      (grayLayerAux c w t S l).length = 2 * l.length := by
  induction l generalizing S with
  | nil => simp [grayLayerAux, lemma71CtrlVCount, lemma71CnotCount]
  | cons k ks ih =>
      obtain ⟨h1, h2, h3⟩ := ih (symmDiff S {k})
      refine ⟨?_, ?_, ?_⟩
      · simp only [grayLayerAux, lemma71CtrlVCount, List.filter_cons, List.length_cons,
          ite_true, ite_false, Bool.false_eq_true] at h1 ⊢
        omega
      · simp only [grayLayerAux, lemma71CnotCount, List.filter_cons, List.length_cons,
          ite_true, ite_false, Bool.false_eq_true] at h2 ⊢
        omega
      · simp only [grayLayerAux, List.length_cons] at h3 ⊢
        omega

private theorem lemma71Word_counts {N : ℕ} (c : ℕ → Fin N) (t : Fin N) (m : ℕ) (hm : 1 ≤ m) :
    lemma71CtrlVCount (lemma71Word c t m) = 2 ^ m - 1 ∧
      lemma71CnotCount (lemma71Word c t m) = 2 ^ m - 2 ∧
      (lemma71Word c t m).length = 2 ^ (m + 1) - 3 := by
  induction m with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero =>
          simp [lemma71Word, lemma71CtrlVCount, lemma71CnotCount]
      | succ j =>
          obtain ⟨h1, h2, h3⟩ := ih (by omega)
          have hlay := grayLayerAux_counts c (c (j + 1)) t (∅ : Finset (Fin (j + 1)))
            (grayFlips (j + 1))
          have hfl : (grayFlips (j + 1)).length = 2 ^ (j + 1) - 1 := grayFlips_length (j + 1)
          have hpow : 2 ≤ 2 ^ (j + 1) := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have hlayV : lemma71CtrlVCount (grayLayer c t (j + 1)) = 2 ^ (j + 1) := by
            have hstep : grayLayer c t (j + 1) =
                [.ctrlV (c (j + 1)) t false] ++
                  grayLayerAux c (c (j + 1)) t (∅ : Finset (Fin (j + 1))) (grayFlips (j + 1)) ++
                  [.cnot (c 0) (c (j + 1))] := rfl
            rw [hstep, lemma71CtrlVCount_append, lemma71CtrlVCount_append, hlay.1, hfl]
            have h0 : lemma71CtrlVCount [.ctrlV (c (j + 1)) t false] = 1 := rfl
            have h0' : lemma71CtrlVCount [.cnot (c 0) (c (j + 1))] = 0 := rfl
            rw [h0, h0']; omega
          have hlayC : lemma71CnotCount (grayLayer c t (j + 1)) = 2 ^ (j + 1) := by
            have hstep : grayLayer c t (j + 1) =
                [.ctrlV (c (j + 1)) t false] ++
                  grayLayerAux c (c (j + 1)) t (∅ : Finset (Fin (j + 1))) (grayFlips (j + 1)) ++
                  [.cnot (c 0) (c (j + 1))] := rfl
            rw [hstep, lemma71CnotCount_append, lemma71CnotCount_append, hlay.2.1, hfl]
            have h0 : lemma71CnotCount [.ctrlV (c (j + 1)) t false] = 0 := rfl
            have h0' : lemma71CnotCount [.cnot (c 0) (c (j + 1))] = 1 := rfl
            rw [h0, h0']; omega
          have hlayL : (grayLayer c t (j + 1)).length = 2 * 2 ^ (j + 1) := by
            have hstep : grayLayer c t (j + 1) =
                [.ctrlV (c (j + 1)) t false] ++
                  grayLayerAux c (c (j + 1)) t (∅ : Finset (Fin (j + 1))) (grayFlips (j + 1)) ++
                  [.cnot (c 0) (c (j + 1))] := rfl
            rw [hstep, List.length_append, List.length_append, hlay.2.2, hfl]
            simp only [List.length_singleton]; omega
          refine ⟨?_, ?_, ?_⟩
          · rw [lemma71Word, lemma71CtrlVCount_append, h1, hlayV, pow_succ]; omega
          · rw [lemma71Word, lemma71CnotCount_append, h2, hlayC, pow_succ]; omega
          · rw [lemma71Word, List.length_append, h3, hlayL, pow_succ, pow_succ]; omega

/-! ## Unitary power semantics and exact evaluation -/

private def unitPow (V : Matrix Bool Bool ℂ) (hV : V ∈ Matrix.unitaryGroup Bool ℂ) (e : ℤ) :
    Matrix Bool Bool ℂ :=
  ((⟨V, hV⟩ : Matrix.unitaryGroup Bool ℂ) ^ e).val

private theorem unitPow_add (V : Matrix Bool Bool ℂ) (hV : V ∈ Matrix.unitaryGroup Bool ℂ)
    (e₁ e₂ : ℤ) :
    unitPow V hV e₁ * unitPow V hV e₂ = unitPow V hV (e₁ + e₂) := by
  change (((⟨V, hV⟩ : Matrix.unitaryGroup Bool ℂ) ^ e₁ *
      (⟨V, hV⟩ : Matrix.unitaryGroup Bool ℂ) ^ e₂).val) = _
  rw [← _root_.zpow_add]
  rfl

private theorem unitPow_zero (V : Matrix Bool Bool ℂ) (hV : V ∈ Matrix.unitaryGroup Bool ℂ) :
    unitPow V hV 0 = 1 := by
  simp [unitPow]

private theorem unitPow_one (V : Matrix Bool Bool ℂ) (hV : V ∈ Matrix.unitaryGroup Bool ℂ) :
    unitPow V hV 1 = V := by
  simp [unitPow]

private theorem unitPow_neg_one (V : Matrix Bool Bool ℂ) (hV : V ∈ Matrix.unitaryGroup Bool ℂ) :
    unitPow V hV (-1) = Vᴴ := by
  simp [unitPow, Matrix.star_eq_conjTranspose]

private theorem unitPow_natCast (V : Matrix Bool Bool ℂ) (hV : V ∈ Matrix.unitaryGroup Bool ℂ)
    (k : ℕ) :
    unitPow V hV (k : ℤ) = V ^ k := by
  induction k with
  | zero => simp [unitPow]
  | succ k ih =>
      have : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [this, ← unitPow_add, ih, unitPow_one, pow_succ]

private theorem ctrlV_unitPow (V : Matrix Bool Bool ℂ) (hV : V ∈ Matrix.unitaryGroup Bool ℂ)
    (cond inv : Bool) :
    (if cond then (if inv then Vᴴ else V) else 1) =
      unitPow V hV (if cond then (if inv then -1 else 1) else 0) := by
  cases cond <;> cases inv <;> simp [unitPow_zero, unitPow_one, unitPow_neg_one]

private theorem grayLayerAux_run {N m : ℕ} (c : ℕ → Fin N) (w t : Fin N)
    (hcw : ∀ i < m, c i ≠ w) (hct : ∀ i < m, c i ≠ t) (hwt : w ≠ t)
    (V : Matrix Bool Bool ℂ) (hV : V ∈ Matrix.unitaryGroup Bool ℂ)
    (x : Reg N) (S : Finset (Fin m)) (l : List (Fin m)) (φ : QState Bool) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ) (compileLemma71 V (grayLayerAux c w t S l))
      (multiWireState t (Function.update x w (x w ^^ subsetParity c x S)) φ) =
      multiWireState t (Function.update x w (x w ^^ subsetParity c x (applyFlips S l)))
        (ApplyGate (unitPow V hV
          (((grayTrace S l).tail.map fun A =>
              (-1 : ℤ) ^ A.card * (if (x w ^^ subsetParity c x A) then 1 else 0)).sum)) φ) := by
  induction l generalizing S φ with
  | nil =>
      simp [grayLayerAux, compileLemma71, applyFlips, grayTrace, run_nil, unitPow_zero,
        applyGate_one]
  | cons k ks ih =>
      let S' := symmDiff S {k}
      have hkw : c k.val ≠ w := hcw k.val k.isLt
      have hkt : c k.val ≠ t := hct k.val k.isLt
      have hupd : Function.update (Function.update x w (x w ^^ subsetParity c x S)) w
          (Function.update x w (x w ^^ subsetParity c x S) w ^^
            Function.update x w (x w ^^ subsetParity c x S) (c k.val)) =
          Function.update x w (x w ^^ subsetParity c x S') := by
        rw [Function.update_self, Function.update_of_ne hkw, Function.update_idem]
        congr 1
        rw [subsetParity_symmDiff_singleton]
        cases x w <;> cases subsetParity c x S <;> cases x (c k.val) <;> rfl
      simp only [grayLayerAux, compileLemma71, List.map_cons, run_gate]
      change Run 1 (compileLemma71 V (grayLayerAux c w t S' ks))
          (ApplyGate (lemma71GateMatrix V (.ctrlV w t (decide (Odd S'.card))))
            (ApplyGate (cnotGate N (c k.val) w) _)) = _
      rw [multiWireState_cnot_ctrl (c k.val) w t hkw hkt hwt, hupd,
        multiWireState_ctrlV w t hwt V, Function.update_self, ctrlV_unitPow V hV]
      rw [ih S']
      simp only [applyFlips, List.foldl_cons, grayTrace, List.tail_cons]
      have hsign : (if (x w ^^ subsetParity c x S') = true then
            (if decide (Odd S'.card) = true then (-1 : ℤ) else 1) else 0) =
          (-1 : ℤ) ^ S'.card * (if (x w ^^ subsetParity c x S') = true then 1 else 0) := by
        cases hcond : (x w ^^ subsetParity c x S')
        · simp
        · by_cases ho : Odd S'.card
          · simp [ho, Odd.neg_one_pow ho]
          · simp [ho, Even.neg_one_pow (Nat.not_odd_iff_even.mp ho)]
      rw [← applyGate_mul, unitPow_add, hsign]
      congr 2
      have htail : grayTrace S' ks = S' :: (grayTrace S' ks).tail := by
        cases ks <;> rfl
      conv_rhs => rw [htail]
      simp [add_comm]

private theorem grayLayer_run {N : ℕ} (c : ℕ → Fin N) (t : Fin N) (m : ℕ) (hm : 1 ≤ m)
    (hcw : ∀ i < m, c i ≠ c m) (hct : ∀ i ≤ m, c i ≠ t)
    (V : Matrix Bool Bool ℂ) (hV : V ∈ Matrix.unitaryGroup Bool ℂ)
    (x : Reg N) (φ : QState Bool) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ) (compileLemma71 V (grayLayer c t m))
      (multiWireState t x φ) =
      multiWireState t x
        (ApplyGate (unitPow V hV
          (∑ S : Finset (Fin m),
            (-1 : ℤ) ^ S.card * (if (x (c m) ^^ subsetParity c x S) then 1 else 0))) φ) := by
  let w := c m
  have hwt : w ≠ t := hct m (le_refl m)
  have h0w : c 0 ≠ w := hcw 0 (by omega)
  have h0t : c 0 ≠ t := hct 0 (by omega)
  have hsplit : compileLemma71 V (grayLayer c t m) =
      [Step.gate (lemma71GateMatrix V (.ctrlV w t false))] ++
        compileLemma71 V (grayLayerAux c w t (∅ : Finset (Fin m)) (grayFlips m)) ++
        [Step.gate (lemma71GateMatrix V (.cnot (c 0) w))] := by
    simp [grayLayer, compileLemma71, w]
  rw [hsplit, run_append, run_append]
  simp only [run_gate, run_nil]
  rw [multiWireState_ctrlV w t hwt V, ctrlV_unitPow V hV]
  have hx0 : x = Function.update x w (x w ^^ subsetParity c x (∅ : Finset (Fin m))) := by
    rw [subsetParity_empty, Bool.xor_false, Function.update_eq_self]
  have hgl := grayLayerAux_run c w t hcw (fun i hi => hct i (by omega)) hwt V hV x ∅ (grayFlips m)
    (ApplyGate (unitPow V hV (if x w = true then (if false = true then -1 else 1) else 0)) φ)
  rw [← hx0] at hgl
  rw [hgl]
  change ApplyGate (cnotGate N (c 0) w) _ = _
  rw [multiWireState_cnot_ctrl (c 0) w t h0w h0t hwt]
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hfin : applyFlips (∅ : Finset (Fin (k + 1))) (grayFlips (k + 1)) = {0} :=
    applyFlips_grayFlips_succ k
  have hrestore : Function.update (Function.update x w (x w ^^ subsetParity c x ({0} : Finset (Fin (k + 1))))) w
      (Function.update x w (x w ^^ subsetParity c x ({0} : Finset (Fin (k + 1)))) w ^^
        Function.update x w (x w ^^ subsetParity c x ({0} : Finset (Fin (k + 1)))) (c 0)) = x := by
    rw [Function.update_self, Function.update_of_ne h0w, Function.update_idem,
      subsetParity_singleton]
    have hx : (x w ^^ x (c 0) ^^ x (c 0)) = x w := by cases x w <;> cases x (c 0) <;> rfl
    rw [Fin.val_zero, hx, Function.update_eq_self]
  rw [hfin, hrestore, ← applyGate_mul, unitPow_add]
  congr 2
  have hhead : grayTrace (∅ : Finset (Fin (k + 1))) (grayFlips (k + 1)) =
      ∅ :: (grayTrace (∅ : Finset (Fin (k + 1))) (grayFlips (k + 1))).tail := by
    cases h : grayFlips (k + 1) <;> simp [grayTrace]
  have h0term : (if x w = true then (if false = true then (-1 : ℤ) else 1) else 0) =
      (-1 : ℤ) ^ (∅ : Finset (Fin (k + 1))).card *
        (if (x w ^^ subsetParity c x (∅ : Finset (Fin (k + 1)))) = true then 1 else 0) := by
    rw [subsetParity_empty, Bool.xor_false]; cases x w <;> simp
  rw [h0term, add_comm]
  have hsum := grayTrace_sum (m := k + 1)
    (fun S => (-1 : ℤ) ^ S.card * (if (x w ^^ subsetParity c x S) = true then 1 else 0))
  rw [← hsum]
  conv_rhs => rw [hhead]
  rfl

private theorem lemma71Word_run {N : ℕ} (c : ℕ → Fin N) (t : Fin N) (m : ℕ) (hm : 1 ≤ m)
    (hc : Set.InjOn c (Set.Iio m)) (hct : ∀ i < m, c i ≠ t)
    (V : Matrix Bool Bool ℂ) (hV : V ∈ Matrix.unitaryGroup Bool ℂ)
    (x : Reg N) (φ : QState Bool) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ) (compileLemma71 V (lemma71Word c t m))
      (multiWireState t x φ) =
      multiWireState t x
        (ApplyGate (unitPow V hV
          (∑ S : Finset (Fin m),
            (-1 : ℤ) ^ (S.card - 1) * (if subsetParity c x S then 1 else 0))) φ) := by
  induction m with
  | zero => omega
  | succ k ih =>
      cases k with
      | zero =>
          simp only [lemma71Word, compileLemma71, List.map_cons, List.map_nil, run_gate, run_nil]
          rw [multiWireState_ctrlV (c 0) t (hct 0 (by omega)) V false x φ, ctrlV_unitPow V hV]
          congr 2
          have hfin : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by
            ext S
            simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
            by_cases h0 : (0 : Fin 1) ∈ S
            · right; ext i; fin_cases i; simp [h0]
            · left; ext i; fin_cases i; simp [h0]
          rw [hfin, Finset.sum_pair (by decide)]
          rw [subsetParity_empty, subsetParity_singleton]
          cases hx : x (c 0) <;> simp [hx]
      | succ j =>
          have hcm : Set.InjOn c (Set.Iio (j + 1)) := fun a ha b hb he =>
            hc (show a < j + 2 by change a < j + 1 at ha; omega)
              (show b < j + 2 by change b < j + 1 at hb; omega) he
          have hctm : ∀ i < j + 1, c i ≠ t := fun i hi => hct i (by omega)
          have hcw : ∀ i < j + 1, c i ≠ c (j + 1) := fun i hi he => by
            have := hc (show i < j + 2 by omega) (show j + 1 < j + 2 by omega) he
            omega
          have hcomp : compileLemma71 V (lemma71Word c t (j + 2)) =
              compileLemma71 V (lemma71Word c t (j + 1)) ++ compileLemma71 V (grayLayer c t (j + 1)) := by
            simp [lemma71Word, compileLemma71]
          rw [hcomp, run_append, ih (by omega) hcm hctm,
            grayLayer_run c t (j + 1) (by omega) hcw (fun i hi => hct i (by omega)) V hV x]
          rw [← applyGate_mul, unitPow_add]
          refine congrArg (fun e => multiWireState t x (ApplyGate (unitPow V hV e) φ)) ?_
          let last : Fin (j + 2) := Fin.last (j + 1)
          let emb : Fin (j + 1) ↪ Fin (j + 2) := Fin.castSuccEmb
          have hsplit : (∑ T : Finset (Fin (j + 2)),
                (-1 : ℤ) ^ (T.card - 1) * (if subsetParity c x T = true then 1 else 0)) =
              (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (j + 2)) => last ∈ T),
                (-1 : ℤ) ^ (T.card - 1) * (if subsetParity c x T = true then 1 else 0)) +
              (∑ T ∈ Finset.univ.filter (fun T : Finset (Fin (j + 2)) => last ∉ T),
                (-1 : ℤ) ^ (T.card - 1) * (if subsetParity c x T = true then 1 else 0)) :=
            (Finset.sum_filter_add_sum_filter_not
              (Finset.univ : Finset (Finset (Fin (j + 2))))
              (fun T => last ∈ T)
              (fun T => (-1 : ℤ) ^ (T.card - 1) *
                (if subsetParity c x T = true then 1 else 0))).symm
          rw [hsplit]
          congr 1
          · refine Finset.sum_bij (fun (S : Finset (Fin (j + 1))) _ => insert last (S.map emb)) ?_ ?_ ?_ ?_
            · intro S _; simp
            · intro S₁ _ S₂ _ h
              ext i
              have := Finset.ext_iff.mp h (emb i)
              have hne : emb i ≠ last := by
                intro he; have := congrArg Fin.val he; simp [emb, last] at this; omega
              simpa [hne] using this
            · intro T hT
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
              refine ⟨Finset.univ.filter (fun i : Fin (j + 1) => emb i ∈ T), Finset.mem_univ _, ?_⟩
              ext a
              by_cases ha : a = last
              · subst ha; simp [hT]
              · have halt : a.val < j + 1 := by
                  have hlt := a.isLt
                  have hne : a.val ≠ j + 1 := fun h => ha (Fin.ext h)
                  omega
                let i : Fin (j + 1) := ⟨a.val, halt⟩
                have hie : emb i = a := Fin.ext rfl
                rw [← hie]
                have hne : i.castSucc ≠ last := fun h => ha (hie.symm.trans h)
                simp [emb, hne]
            · intro S _
              have hnot : last ∉ S.map emb := by
                rw [Finset.mem_map]; rintro ⟨i, _, hi⟩
                have := congrArg Fin.val hi; simp [emb, last] at this; omega
              have hcard : (insert last (S.map emb)).card - 1 = S.card := by
                rw [Finset.card_insert_of_notMem hnot, Finset.card_map]; omega
              have hpar : subsetParity c x (insert last (S.map emb)) =
                  (x (c (j + 1)) ^^ subsetParity c x S) := by
                have hsd : insert last (S.map emb) = symmDiff (S.map emb) {last} := by
                  ext a; simp only [Finset.mem_insert, Finset.mem_symmDiff, Finset.mem_singleton]
                  by_cases hal : a = last
                  · subst hal; simp [hnot]
                  · simp [hal]
                rw [hsd, subsetParity_symmDiff_singleton]
                have hpar0 : subsetParity c x (S.map emb) = subsetParity c x S := by
                  simp only [subsetParity]
                  have hf : (S.map emb).filter (fun i : Fin (j + 2) => x (c i.val)) =
                      (S.filter (fun i : Fin (j + 1) => x (c i.val))).map emb := by
                    ext a
                    simp only [Finset.mem_filter, Finset.mem_map]
                    constructor
                    · rintro ⟨⟨i, hi, rfl⟩, hxi⟩; exact ⟨i, ⟨hi, hxi⟩, rfl⟩
                    · rintro ⟨i, ⟨hi, hxi⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, hxi⟩
                  rw [hf, Finset.card_map]
                rw [hpar0]
                change (subsetParity c x S ^^ x (c (j + 1))) = _
                cases subsetParity c x S <;> cases x (c (j + 1)) <;> rfl
              rw [hcard, hpar]
          · refine Finset.sum_bij (fun (S : Finset (Fin (j + 1))) _ => S.map emb) ?_ ?_ ?_ ?_
            · intro S _
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb, last]
              rintro ⟨i, _, hi⟩
              have := congrArg Fin.val hi
              simp at this; omega
            · intro S₁ _ S₂ _ h
              ext i
              have := Finset.ext_iff.mp h (emb i)
              simpa using this
            · intro T hT
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
              refine ⟨Finset.univ.filter (fun i : Fin (j + 1) => emb i ∈ T), Finset.mem_univ _, ?_⟩
              ext a
              by_cases ha : a = last
              · subst ha
                simp only [hT, iff_false, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
                  true_and, emb, last]
                rintro ⟨i, _, hi⟩
                have := congrArg Fin.val hi; simp at this; omega
              · have halt : a.val < j + 1 := by
                  have hlt := a.isLt
                  have hne : a.val ≠ j + 1 := fun h => ha (Fin.ext h)
                  omega
                let i : Fin (j + 1) := ⟨a.val, halt⟩
                have hie : emb i = a := Fin.ext rfl
                rw [← hie]
                simp [emb]
            · intro S _
              have hcard : (S.map emb).card = S.card := Finset.card_map emb
              have hpar : subsetParity c x (S.map emb) = subsetParity c x S := by
                simp only [subsetParity]
                have hf : (S.map emb).filter (fun i : Fin (j + 2) => x (c i.val)) =
                    (S.filter (fun i : Fin (j + 1) => x (c i.val))).map emb := by
                  ext a
                  simp only [Finset.mem_filter, Finset.mem_map]
                  constructor
                  · rintro ⟨⟨i, hi, rfl⟩, hxi⟩; exact ⟨i, ⟨hi, hxi⟩, rfl⟩
                  · rintro ⟨i, ⟨hi, hxi⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, hxi⟩
                rw [hf, Finset.card_map]
              rw [hcard, hpar]

private theorem lemma71_exponent_eval {N : ℕ} (c : ℕ → Fin N) (m : ℕ) (hm : 1 ≤ m) (x : Reg N) :
    (∑ S : Finset (Fin m),
        (-1 : ℤ) ^ (S.card - 1) * (if subsetParity c x S then 1 else 0)) =
      if noWorkPrefixAnd (fun i => x (c i)) m then ((2 ^ (m - 1) : ℕ) : ℤ) else 0 := by
  let xv : Fin m → Bool := fun i => x (c i.val)
  have hall : (noWorkPrefixAnd (fun i => x (c i)) m = true) ↔ (∀ i : Fin m, xv i = true) := by
    simp only [noWorkPrefixAnd, List.all_eq_true, List.mem_range, xv]
    exact ⟨fun h i => h i.val i.isLt, fun h i hi => h ⟨i, hi⟩⟩
  have hcast : (((∑ S : Finset (Fin m),
      (-1 : ℤ) ^ (S.card - 1) * (if subsetParity c x S then 1 else 0)) : ℤ) : ℚ) =
      (((if noWorkPrefixAnd (fun i => x (c i)) m then ((2 ^ (m - 1) : ℕ) : ℤ) else 0) : ℤ) : ℚ) := by
    push_cast
    have hterm : ∀ S : Finset (Fin m),
        (-1 : ℚ) ^ (S.card - 1) * (if subsetParity c x S = true then 1 else 0) =
          (-1 : ℚ) ^ (S.card - 1) * xorVal xv S := by
      intro S
      rw [xorVal_eq_parity]
      by_cases ho : Odd (S.filter (fun i : Fin m => xv i)).card
      · have hne : ¬ Even (S.filter (fun i : Fin m => xv i)).card :=
          Nat.not_even_iff_odd.mpr ho
        simp [subsetParity, xv, ho, hne]
      · have he : Even (S.filter (fun i : Fin m => xv i)).card :=
          Nat.not_odd_iff_even.mp ho
        simp [subsetParity, xv, ho, he]
    simp_rw [hterm]
    rw [altSum_identity hm xv]
    by_cases h : noWorkPrefixAnd (fun i => x (c i)) m = true
    · rw [ite_eq_left h, ite_eq_left (hall.mp h)]; ring
    · rw [ite_eq_right h, ite_eq_right (fun ha => h (hall.mpr ha))]; ring
  exact Int.cast_injective hcast

/-! ## Elementary `ReflectionGate` expansion of `Lemma71Gate` words -/

private theorem expandLemma71_append {N : ℕ} (V : Matrix Bool Bool ℂ)
    (l₁ l₂ : List (Lemma71Gate N)) :
    expandLemma71 V (l₁ ++ l₂) = expandLemma71 V l₁ ++ expandLemma71 V l₂ := by
  simp [expandLemma71, List.flatMap_append]

private theorem expandLemma71_length {N : ℕ} (V : Matrix Bool Bool ℂ)
    (gs : List (Lemma71Gate N)) :
    (expandLemma71 V gs).length = 6 * lemma71CtrlVCount gs + lemma71CnotCount gs := by
  induction gs with
  | nil => simp [expandLemma71, lemma71CtrlVCount, lemma71CnotCount]
  | cons g gs ih =>
      cases g with
      | cnot a b =>
          simp only [expandLemma71, List.flatMap_cons, List.length_append,
            lemma71CtrlVCount, lemma71CnotCount, List.filter_cons, List.length_cons,
            List.length_nil, ite_true, ite_false, Bool.false_eq_true] at ih ⊢
          omega
      | ctrlV a b inv =>
          have h6 : (multiKnownPairSteps a b
              (if inv then knownQubitAngleAdjoint (knownQubitAnglesOfUnitary V)
                else knownQubitAnglesOfUnitary V)).length = 6 := by
            cases inv <;> rfl
          simp only [expandLemma71, List.flatMap_cons, List.length_append, h6,
            lemma71CtrlVCount, lemma71CnotCount, List.filter_cons, List.length_cons,
            ite_true, ite_false, Bool.false_eq_true] at ih ⊢
          omega

private theorem expandLemma71_legal_and_run {N : ℕ} (V : Matrix Bool Bool ℂ)
    (hV : V ∈ Matrix.unitaryGroup Bool ℂ) (t : Fin N) (gs : List (Lemma71Gate N))
    (hgs : ∀ g ∈ gs, match g with
      | .cnot a b => a ≠ b ∧ a ≠ t ∧ b ≠ t
      | .ctrlV a b _ => a ≠ t ∧ b = t) :
    reflectionLegal (expandLemma71 V gs) ∧
      ∀ (x : Reg N) (φ : QState Bool),
        Run 1 (reflectionCompile (expandLemma71 V gs)) (multiWireState t x φ) =
          Run 1 (compileLemma71 V gs) (multiWireState t x φ) := by
  let p := knownQubitAnglesOfUnitary V
  have hp : knownQubitUnitary p = V := (knownQubitEuler_explicit_angles_cover_unitaries V hV).1
  let padj := knownQubitAngleAdjoint p
  have hpadj : knownQubitUnitary padj = Vᴴ := by rw [knownQubitUnitary_adjoint, hp]
  induction gs with
  | nil =>
      refine ⟨fun _ h => by simp [expandLemma71] at h, fun _ _ => rfl⟩
  | cons g gs ih =>
      have hg := hgs g (by simp)
      obtain ⟨hleg_rest, hrun_rest⟩ := ih (fun g' hg' => hgs g' (by simp [hg']))
      have hsplit : expandLemma71 V (g :: gs) = expandLemma71 V [g] ++ expandLemma71 V gs := by
        simp [expandLemma71]
      cases g with
      | cnot a b =>
          obtain ⟨hab, hat, hbt⟩ := hg
          have hstep : expandLemma71 V [.cnot a b] = [.inr (a, b)] := by simp [expandLemma71]
          refine ⟨?_, ?_⟩
          · rw [hsplit, reflectionLegal_append, hstep]
            refine ⟨?_, hleg_rest⟩
            intro r hr
            simp only [List.mem_singleton] at hr
            subst hr; exact hab
          · intro x φ
            rw [hsplit, reflectionCompile_append, run_append, hstep]
            have h1 : Run (1 : Matrix (Reg N) (Reg N) ℂ) (reflectionCompile [.inr (a, b)])
                (multiWireState t x φ) =
                ApplyGate (cnotGate N a b) (multiWireState t x φ) := by
              simp [reflectionCompile, run_gate, run_nil, reflectionGateMatrix]
            have h2 : Run (1 : Matrix (Reg N) (Reg N) ℂ) (compileLemma71 V (.cnot a b :: gs))
                (multiWireState t x φ) =
                Run 1 (compileLemma71 V gs) (ApplyGate (cnotGate N a b) (multiWireState t x φ)) := by
              simp [compileLemma71, run_gate, lemma71GateMatrix]
            rw [h1, h2, multiWireState_cnot_ctrl a b t hab hat hbt x φ, hrun_rest]
      | ctrlV a b inv =>
          obtain ⟨hat, hbt⟩ := hg
          subst b
          have hstep : expandLemma71 V [.ctrlV a t inv] =
              multiKnownPairSteps a t (if inv then padj else p) := by
            simp [expandLemma71, p, padj]
          refine ⟨?_, ?_⟩
          · rw [hsplit, reflectionLegal_append, hstep]
            exact ⟨multiKnownPairSteps_legal a t hat (if inv then padj else p), hleg_rest⟩
          · intro x φ
            rw [hsplit, reflectionCompile_append, run_append, hstep,
              multiKnownPairSteps_action a t hat (if inv then padj else p)]
            have hU : knownQubitUnitary (if inv then padj else p) = (if inv then Vᴴ else V) := by
              cases inv <;> simp [hp, hpadj]
            rw [hU, hrun_rest]
            have h2 : Run (1 : Matrix (Reg N) (Reg N) ℂ) (compileLemma71 V (.ctrlV a t inv :: gs))
                (multiWireState t x φ) =
                Run 1 (compileLemma71 V gs)
                  (ApplyGate (lemma71GateMatrix V (.ctrlV a t inv)) (multiWireState t x φ)) := by
              simp [compileLemma71, run_gate]
            rw [h2, multiWireState_ctrlV a t hat V inv x φ]

private theorem lemma71Word_wf {N : ℕ} (c : ℕ → Fin N) (t : Fin N) (m : ℕ) (hm : 1 ≤ m)
    (hc : Set.InjOn c (Set.Iio m)) (hct : ∀ i < m, c i ≠ t) :
    ∀ g ∈ lemma71Word c t m, match g with
      | .cnot a b => a ≠ b ∧ a ≠ t ∧ b ≠ t
      | .ctrlV a b _ => a ≠ t ∧ b = t := by
  have haux : ∀ (k : ℕ) (w : Fin N) (S : Finset (Fin k)) (l : List (Fin k)),
      (∀ i < k, c i ≠ w) → (∀ i < k, c i ≠ t) → w ≠ t →
      ∀ g ∈ grayLayerAux c w t S l, match g with
        | .cnot a b => a ≠ b ∧ a ≠ t ∧ b ≠ t
        | .ctrlV a b _ => a ≠ t ∧ b = t := by
    intro k w S l hcw hct' hwt
    induction l generalizing S with
    | nil => intro g hg; simp [grayLayerAux] at hg
    | cons a as ih =>
        intro g hg
        simp only [grayLayerAux, List.mem_cons] at hg
        rcases hg with rfl | rfl | hg
        · exact ⟨hcw a.val a.isLt, hct' a.val a.isLt, hwt⟩
        · exact ⟨hwt, rfl⟩
        · exact ih (symmDiff S {a}) g hg
  revert hm hc hct
  induction m with
  | zero => intro hm; exact absurd hm (by decide)
  | succ k ih =>
      intro hm hc hct
      cases k with
      | zero =>
          intro g hg
          simp only [lemma71Word, List.mem_singleton] at hg
          subst hg; exact ⟨hct 0 (by omega), rfl⟩
      | succ j =>
          intro g hg
          simp only [lemma71Word, List.mem_append] at hg
          have hcm : Set.InjOn c (Set.Iio (j + 1)) := fun a ha b hb he =>
            hc (show a < j + 2 by change a < j + 1 at ha; omega)
              (show b < j + 2 by change b < j + 1 at hb; omega) he
          have hctm : ∀ i < j + 1, c i ≠ t := fun i hi => hct i (by omega)
          have hcw : ∀ i < j + 1, c i ≠ c (j + 1) := fun i hi he => by
            have := hc (show i < j + 2 by omega) (show j + 1 < j + 2 by omega) he
            omega
          rcases hg with hg | hg
          · exact ih (by omega) hcm hctm g hg
          · simp only [grayLayer, List.cons_append, List.mem_cons, List.mem_append,
              List.not_mem_nil, or_false] at hg
            rcases hg with rfl | hg | rfl
            · exact ⟨hct (j + 1) (by omega), rfl⟩
            · exact haux (j + 1) (c (j + 1)) ∅ (grayFlips (j + 1)) hcw hctm
                (hct (j + 1) (by omega)) g hg
            · exact ⟨hcw 0 (by omega), hct 0 (by omega), hct (j + 1) (by omega)⟩

/-! ## Main Lemma 7.1 theorems (`c012`) -/

/-- Lemma 7.1 of [BarencoEtAl1995] (Section 7, pp. 17–18) for every `n ≥ 3`:
for any unitary `U ∈ U(2)` and any `n - 1` distinct control wires `c 0, ..., c (n - 2)`
disjoint from the target `t`, there exist a unitary `V` with `V ^ (2 ^ (n - 2)) = U` and an
explicit Gray-code two-qubit network of `2 ^ (n - 1) - 1` singly controlled `∧₁(V)`/`∧₁(V†)`
gates and `2 ^ (n - 1) - 2` CNOT (`∧₁(σx)`) gates (`2 ^ n - 3` two-qubit gates total, 0 queries)
implementing `∧_{n - 1}(U)` exactly on every target state with no workspace qubits. -/
theorem lemma7_1_paper {N : ℕ} (n : ℕ) (hn : 3 ≤ n) (c : ℕ → Fin N) (t : Fin N)
    (hc : Set.InjOn c (Set.Iio (n - 1))) (hct : ∀ i < n - 1, c i ≠ t)
    (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    ∃ V : Matrix Bool Bool ℂ, V ∈ Matrix.unitaryGroup Bool ℂ ∧ V ^ (2 ^ (n - 2)) = U ∧
      ∃ gs : List (Lemma71Gate N),
        lemma71CtrlVCount gs = 2 ^ (n - 1) - 1 ∧
        lemma71CnotCount gs = 2 ^ (n - 1) - 2 ∧
        gs.length = 2 ^ n - 3 ∧
        GateCount (compileLemma71 V gs) = 2 ^ n - 3 ∧
        QueryCount (compileLemma71 V gs) = 0 ∧
        ∀ (x : Reg N) (φ : QState Bool),
          Run (1 : Matrix (Reg N) (Reg N) ℂ) (compileLemma71 V gs) (multiWireState t x φ) =
            multiWireState t x
              (ApplyGate (if noWorkPrefixAnd (fun i => x (c i)) (n - 1) then U else 1) φ) := by
  obtain ⟨V, hV, hVU⟩ := twoPow_root_exists (n - 2) U hU
  let gs := lemma71Word c t (n - 1)
  obtain ⟨hVcnt, hCcnt, hlen⟩ := lemma71Word_counts c t (n - 1) (by omega)
  have hlen' : gs.length = 2 ^ n - 3 := by
    have hn1 : (n - 1) + 1 = n := by omega
    simpa [gs, hn1] using hlen
  have hgc : GateCount (compileLemma71 V gs) = gs.length := by
    have haux : ∀ l : List (Lemma71Gate N), GateCount (compileLemma71 V l) = l.length := by
      intro l; induction l with
      | nil => rfl
      | cons g rest ih => simp [compileLemma71] at ih ⊢; omega
    exact haux gs
  have hqc : QueryCount (compileLemma71 V gs) = 0 := by
    have haux : ∀ l : List (Lemma71Gate N), QueryCount (compileLemma71 V l) = 0 := by
      intro l; induction l with
      | nil => rfl
      | cons g rest ih => simp [compileLemma71] at ih ⊢; exact ih
    exact haux gs
  refine ⟨V, hV, hVU, gs, hVcnt, hCcnt, hlen', hgc.trans hlen', hqc, ?_⟩
  intro x φ
  rw [lemma71Word_run c t (n - 1) (by omega) hc hct V hV x φ,
    lemma71_exponent_eval c (n - 1) (by omega) x]
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsub]
  cases noWorkPrefixAnd (fun i => x (c i)) (n - 1)
  · simp [unitPow_zero]
  · rw [ite_eq_left rfl, ite_eq_left rfl, unitPow_natCast, hVU]

/-- Elementary `ReflectionGate` compilation of Lemma 7.1 of [BarencoEtAl1995] for every
`n ≥ 3`: expanding each `∧₁(V)`/`∧₁(V†)` into 6 elementary gates yields a legal, query-free
circuit of length `7 * 2 ^ (n - 1) - 8` implementing `∧_{n - 1}(U)` with no workspace. -/
theorem lemma7_1_elementary {N : ℕ} (n : ℕ) (hn : 3 ≤ n) (c : ℕ → Fin N) (t : Fin N)
    (hc : Set.InjOn c (Set.Iio (n - 1))) (hct : ∀ i < n - 1, c i ≠ t)
    (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    ∃ es : List (ReflectionGate N), reflectionLegal es ∧
      es.length = 7 * 2 ^ (n - 1) - 8 ∧
      QueryCount (reflectionCompile es) = 0 ∧
      GateCount (reflectionCompile es) = es.length ∧
      ∀ (x : Reg N) (φ : QState Bool),
        Run (1 : Matrix (Reg N) (Reg N) ℂ) (reflectionCompile es) (multiWireState t x φ) =
          multiWireState t x
            (ApplyGate (if noWorkPrefixAnd (fun i => x (c i)) (n - 1) then U else 1) φ) := by
  obtain ⟨V, hV, hVU⟩ := twoPow_root_exists (n - 2) U hU
  let gs := lemma71Word c t (n - 1)
  obtain ⟨hVcnt, hCcnt, _⟩ := lemma71Word_counts c t (n - 1) (by omega)
  obtain ⟨hleg, hrun⟩ := expandLemma71_legal_and_run V hV t gs
    (lemma71Word_wf c t (n - 1) (by omega) hc hct)
  have helen : (expandLemma71 V gs).length = 7 * 2 ^ (n - 1) - 8 := by
    rw [expandLemma71_length, hVcnt, hCcnt]
    have hpow : 4 ≤ 2 ^ (n - 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨expandLemma71 V gs, hleg, helen,
    queryCount_reflectionCompile _, gateCount_reflectionCompile _, ?_⟩
  intro x φ
  rw [hrun x φ, lemma71Word_run c t (n - 1) (by omega) hc hct V hV x φ,
    lemma71_exponent_eval c (n - 1) (by omega) x]
  have hsub : n - 1 - 1 = n - 2 := by omega
  rw [hsub]
  cases noWorkPrefixAnd (fun i => x (c i)) (n - 1)
  · simp [unitPow_zero]
  · rw [ite_eq_left rfl, ite_eq_left rfl, unitPow_natCast, hVU]

end QatlibQuantumCircuits.ElemGates95
