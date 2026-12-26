/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumCircuits.Papers.MeasureOnly00.ClusterStabilizers

@[expose] public section

/-!
# Bell-state projection between arbitrary connected cluster sites

This module formalizes the claim following Eq. (1) in [RaussendorfBriegel2000]:
any two distinct qubits `a, a'` belonging to the same connected cluster can be projected into
a maximally entangled Bell state by single-qubit measurements on the remaining qubits of the
cluster.

Specifically:
* `exists_induced_path_of_walk`: Any walk between two distinct vertices `a ≠ a'` in a finite
  graph contains a chordless (induced) simple path between `a` and `a'`.
* `cluster_bell_projection_from_path`: Given an induced path `p` from `a` to `a'` of edge
  length `k = p.length - 1 ≥ 1`, measuring all qubits outside `p` in `σ_z` (arbitrary outcomes
  `μ`) and all `k - 1` internal path qubits in `σ_x` (arbitrary outcomes `s`) occurs with
  uniform probability `(1 / 2) ^ (n - 2)` and projects `(a, a')` into a maximally entangled
  two-qubit Bell state:
  - for even `k`, an exact standard Bell state satisfying `X_a X_{a'} = ±1` and `Z_a Z_{a'} = ±1`;
  - for odd `k`, an exact cluster Bell state satisfying `X_a Z_{a'} = ±1` and `Z_a X_{a'} = ±1`,
    locally unitary via `I ⊗ H` to a standard Bell state.
  In both parities the reduced density matrix on qubit `a` is `(1 / 2) • 1`.
* `cluster_any_pair_bell_projection`: Combines path extraction and measurement projection for
  any connected pair `a ≠ a'` in an arbitrary finite cluster graph `(Fin n, edges)`.

## References

* [Raussendorf and Briegel, 2000][RaussendorfBriegel2000]
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision

noncomputable section

namespace QatlibQuantumCircuits.MeasureOnly00

open Matrix
open scoped Classical BigOperators

/-- Undirected adjacency induced by a directed edge set. -/
def graphAdj {n : ℕ} (edges : Finset (Fin n × Fin n)) (u v : Fin n) : Prop :=
  (u, v) ∈ edges ∨ (v, u) ∈ edges

lemma graphAdj_symm {n : ℕ} {edges : Finset (Fin n × Fin n)} {u v : Fin n}
    (h : graphAdj edges u v) : graphAdj edges v u :=
  h.symm

lemma graphAdj_irrefl {n : ℕ} {edges : Finset (Fin n × Fin n)}
    (horder : ∀ e ∈ edges, e.1 < e.2) (u : Fin n) : ¬ graphAdj edges u u := by
  rintro (h | h) <;> exact lt_irrefl u (horder _ h)

/-- A nonempty walk in `(Fin n, edges)` from `a` to `a'`. -/
def IsGraphWalk {n : ℕ} (edges : Finset (Fin n × Fin n)) (a a' : Fin n) (p : List (Fin n)) : Prop :=
  0 < p.length ∧
  (∀ h0 : 0 < p.length, p[0] = a) ∧
  (∀ hl : p.length - 1 < p.length, p[p.length - 1] = a') ∧
  ∀ i : ℕ, (hi : i + 1 < p.length) → graphAdj edges p[i] p[i + 1]

/-- A chordless (induced) simple path in `(Fin n, edges)` from `a` to `a'`. -/
def IsInducedPath {n : ℕ} (edges : Finset (Fin n × Fin n)) (a a' : Fin n)
    (p : List (Fin n)) : Prop :=
  p.Nodup ∧ 2 ≤ p.length ∧
  (∀ h0 : 0 < p.length, p[0] = a) ∧
  (∀ hl : p.length - 1 < p.length, p[p.length - 1] = a') ∧
  ∀ (i j : Fin p.length), graphAdj edges p[i.1] p[j.1] ↔ (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1)

/-- Shortcutting a walk by keeping `p.take (i + 1)` and appending `p.drop j`. -/
private lemma shortcut_walk {n : ℕ} {edges : Finset (Fin n × Fin n)} {a a' : Fin n}
    {p : List (Fin n)} (hp : IsGraphWalk edges a a' p)
    {i j : ℕ} (hi : i < p.length) (hj : j ≤ p.length) (_hij : i < j)
    (hstep : ∀ hjl : j < p.length, graphAdj edges p[i] p[j])
    (hlast : j = p.length → p[i] = a') :
    IsGraphWalk edges a a' (p.take (i + 1) ++ p.drop j) ∧
      (p.take (i + 1) ++ p.drop j).length = i + 1 + (p.length - j) := by
  set q := p.take (i + 1) ++ p.drop j
  have htake_len : (p.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
  have hdrop_len : (p.drop j).length = p.length - j := List.length_drop
  have hqlen : q.length = i + 1 + (p.length - j) := by
    simp [q, htake_len, hdrop_len]
  have hqget : ∀ k : ℕ, (hk : k < q.length) →
      q[k] = if hk1 : k < i + 1 then p[k]'(by omega) else p[j + (k - (i + 1))]'(by omega) := by
    intro k hk
    by_cases hk1 : k < i + 1
    · simp only [q, hk1, dite_true]
      rw [List.getElem_append_left (by omega), List.getElem_take]
    · simp only [q, hk1, dite_false]
      rw [List.getElem_append_right (by omega), List.getElem_drop]
      congr 1; omega
  refine ⟨⟨by omega, ?_, ?_, ?_⟩, hqlen⟩
  · intro h0
    rw [hqget 0 h0]
    simp only [Nat.zero_lt_succ, dite_true]
    exact hp.2.1 hp.1
  · intro hl
    rw [hqget (q.length - 1) hl]
    by_cases hje : j = p.length
    · have hk1 : q.length - 1 < i + 1 := by omega
      simp only [hk1, dite_true]
      have hidx : q.length - 1 = i := by omega
      simp only [hidx]
      exact hlast hje
    · have hk1 : ¬ (q.length - 1 < i + 1) := by omega
      simp only [hk1, dite_false]
      have hidx : j + (q.length - 1 - (i + 1)) = p.length - 1 := by omega
      simp only [hidx]
      exact hp.2.2.1 (by omega)
  · intro k hk
    rw [hqget k (by omega), hqget (k + 1) hk]
    by_cases hk1 : k + 1 < i + 1
    · have hk0 : k < i + 1 := by omega
      simp only [hk0, hk1, dite_true]
      exact hp.2.2.2 k (by omega)
    · by_cases hk0 : k < i + 1
      · have hkeq : k = i := by omega
        have hjlt : j < p.length := by omega
        simp only [hk0, hk1, dite_true, dite_false]
        have hidx2 : j + (i + 1 - (i + 1)) = j := by omega
        simp only [hkeq, hidx2]
        exact hstep hjlt
      · simp only [hk0, hk1, dite_false]
        have hidx : j + (k + 1 - (i + 1)) = j + (k - (i + 1)) + 1 := by omega
        simp only [hidx]
        exact hp.2.2.2 (j + (k - (i + 1))) (by omega)

/-- Any walk between two distinct vertices `a ≠ a'` in a finite ordered graph yields a chordless
(induced) simple path between `a` and `a'`. -/
theorem exists_induced_path_of_walk {n : ℕ} (edges : Finset (Fin n × Fin n))
    (horder : ∀ e ∈ edges, e.1 < e.2) {a a' : Fin n} (hne : a ≠ a')
    (hwalk : ∃ w : List (Fin n), IsGraphWalk edges a a' w) :
    ∃ p : List (Fin n), IsInducedPath edges a a' p := by
  let P : ℕ → Prop := fun m => ∃ p : List (Fin n), p.length = m ∧ IsGraphWalk edges a a' p
  have hex : ∃ m : ℕ, P m := by
    obtain ⟨w, hw⟩ := hwalk
    exact ⟨w.length, w, rfl, hw⟩
  let m := Nat.find hex
  have hm : P m := Nat.find_spec hex
  have hmin : ∀ m' < m, ¬ P m' := fun m' hlt => Nat.find_min hex hlt
  obtain ⟨p, hplen, hp⟩ := hm
  have hlen2 : 2 ≤ p.length := by
    by_contra hlt
    have h1 : p.length = 1 := by have := hp.1; omega
    have ha := hp.2.1 (by omega)
    have ha' := hp.2.2.1 (by omega)
    have h0 : p.length - 1 = 0 := by omega
    simp only [h0] at ha'
    exact hne (ha.symm.trans ha')
  have hnodup : p.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    dsimp only at hij
    ext
    dsimp only
    by_contra hne_ij
    wlog hlt : i < j generalizing i j
    · exact this j hj i hi hij.symm (Ne.symm hne_ij) (by omega)
    have hshort := shortcut_walk hp hi (show j + 1 ≤ p.length by omega) (by omega)
      (fun hjl => by rw [hij]; exact hp.2.2.2 j hjl)
      (fun hje => by
        rw [hij]
        have hjlast : j = p.length - 1 := by omega
        simp only [hjlast]
        exact hp.2.2.1 (by omega))
    exact hmin _ (by rw [hshort.2, ← hplen]; omega) ⟨_, rfl, hshort.1⟩
  refine ⟨p, hnodup, hlen2, hp.2.1, hp.2.2.1, ?_⟩
  intro ⟨i, hi⟩ ⟨j, hj⟩
  dsimp only
  constructor
  · intro hadj
    have hne_ij : i ≠ j := by
      intro heq; subst heq
      exact graphAdj_irrefl horder p[i] hadj
    by_cases hlt : i < j
    · left
      by_contra hne_s
      have hgap : i + 1 < j := by omega
      have hshort := shortcut_walk hp hi (le_of_lt hj) hlt
        (fun _ => hadj)
        (fun hje => absurd hje (ne_of_lt hj))
      exact hmin _ (by rw [hshort.2, ← hplen]; omega) ⟨_, rfl, hshort.1⟩
    · right
      have hgt : j < i := by omega
      by_contra hne_s
      have hgap : j + 1 < i := by omega
      have hshort := shortcut_walk hp hj (le_of_lt hi) hgt
        (fun _ => graphAdj_symm hadj)
        (fun hie => absurd hie (ne_of_lt hi))
      exact hmin _ (by rw [hshort.2, ← hplen]; omega) ⟨_, rfl, hshort.1⟩
  · rintro (h | h)
    · subst h; exact hp.2.2.2 i hj
    · subst h; exact graphAdj_symm (hp.2.2.2 j hi)

/-- `2 × 2` Pauli `Z` raised to a Boolean exponent. -/
def pauliZBool (b : Bool) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun x => bitPhase (b && x)

/-- `2 × 2` Pauli `X` raised to a Boolean exponent. -/
def pauliXBool (b : Bool) : Matrix Bool Bool ℂ :=
  Matrix.of fun x y => if x = (y ^^ b) then 1 else 0

/-- `2 × 2` Hadamard matrix on `Bool`. -/
def hadamardBool : Matrix Bool Bool ℂ :=
  Matrix.of fun x y => ((Real.sqrt 2 : ℂ)⁻¹) * bitPhase (x && y)

/-- `2 × 2` chain transfer matrix `H * Z(t_0) * H * ⋯ * Z(t_{m-1}) * H` for `m` internal
`σ_x`-measured qubits along a path of `m + 1` edges. -/
def chainTransfer : (m : ℕ) → (Fin m → Bool) → Matrix Bool Bool ℂ
  | 0, _ => hadamardBool
  | m + 1, t => hadamardBool * pauliZBool (t 0) * chainTransfer m (Fin.tail t)

private lemma sqrt2_inv_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  field_simp [hne]
  rw [sq, h2]

/-- `hadamardBool` is involutive: `H * H = 1`. -/
private lemma hadamardBool_mul_self : hadamardBool * hadamardBool = 1 := by
  ext a b
  have hsq := sqrt2_inv_mul_self
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, hadamardBool, bitPhase] <;>
    linear_combination (2 : ℂ) * hsq

/-- `hadamardBool` is unitary. -/
lemma hadamardBool_unitary : hadamardBool ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hself : hadamardBoolᴴ = hadamardBool := by
    ext a b
    cases a <;> cases b <;> simp [hadamardBool, bitPhase, Matrix.conjTranspose_apply]
  rw [Matrix.star_eq_conjTranspose, hself, hadamardBool_mul_self]

/-- `pauliZBool b` is unitary. -/
lemma pauliZBool_unitary (b : Bool) : pauliZBool b ∈ Matrix.unitaryGroup Bool ℂ := by
  apply diagonal_mem_unitaryGroup
  intro x; simp

/-- `pauliXBool b` is unitary. -/
lemma pauliXBool_unitary (b : Bool) : pauliXBool b ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext a c
  cases b <;> cases a <;> cases c <;>
    simp [Matrix.mul_apply, pauliXBool]

private lemma hadamard_mul_z_mul_hadamard (b : Bool) :
    hadamardBool * pauliZBool b * hadamardBool = pauliXBool b := by
  have hsq := sqrt2_inv_mul_self
  ext a c
  cases b <;> cases a <;> cases c <;>
    simp [Matrix.mul_apply, hadamardBool, pauliZBool, pauliXBool, bitPhase] <;>
    linear_combination (2 : ℂ) * hsq

private lemma hadamard_mul_z (b : Bool) :
    hadamardBool * pauliZBool b = pauliXBool b * hadamardBool := by
  calc
    hadamardBool * pauliZBool b
      = (hadamardBool * pauliZBool b * hadamardBool) * hadamardBool := by
          rw [Matrix.mul_assoc, hadamardBool_mul_self, Matrix.mul_one]
    _ = pauliXBool b * hadamardBool := by rw [hadamard_mul_z_mul_hadamard]

private lemma hadamard_mul_x (b : Bool) :
    hadamardBool * pauliXBool b = pauliZBool b * hadamardBool := by
  calc
    hadamardBool * pauliXBool b
      = hadamardBool * (hadamardBool * pauliZBool b * hadamardBool) := by
          rw [hadamard_mul_z_mul_hadamard]
    _ = (hadamardBool * hadamardBool) * (pauliZBool b * hadamardBool) := by
          simp only [Matrix.mul_assoc]
    _ = pauliZBool b * hadamardBool := by rw [hadamardBool_mul_self, Matrix.one_mul]

private lemma pauliXBool_mul (a b : Bool) : pauliXBool a * pauliXBool b = pauliXBool (a ^^ b) := by
  ext x y
  cases a <;> cases b <;> cases x <;> cases y <;>
    simp [Matrix.mul_apply, pauliXBool]

private lemma pauliZBool_mul (a b : Bool) : pauliZBool a * pauliZBool b = pauliZBool (a ^^ b) := by
  ext x y
  cases a <;> cases b <;> cases x <;> cases y <;>
    simp [Matrix.mul_apply, pauliZBool, bitPhase]

private lemma pauliZBool_mul_pauliXBool (a b : Bool) :
    pauliZBool a * pauliXBool b = bitPhase (a && b) • (pauliXBool b * pauliZBool a) := by
  ext x y
  cases a <;> cases b <;> cases x <;> cases y <;>
    simp [Matrix.mul_apply, pauliZBool, pauliXBool, bitPhase]

private lemma hadamard_z_pauli_step (t0 α β : Bool) :
    hadamardBool * pauliZBool t0 * (pauliXBool α * pauliZBool β) =
      bitPhase (α && β) • (pauliXBool (t0 ^^ β) * pauliZBool α * hadamardBool) := by
  have hsign : bitPhase (t0 && α) * bitPhase (α && (t0 ^^ β)) = bitPhase (α && β) := by
    cases t0 <;> cases α <;> cases β <;> norm_num [bitPhase]
  calc
    hadamardBool * pauliZBool t0 * (pauliXBool α * pauliZBool β)
      = hadamardBool * ((pauliZBool t0 * pauliXBool α) * pauliZBool β) := by
          simp only [Matrix.mul_assoc]
    _ = hadamardBool * (bitPhase (t0 && α) • (pauliXBool α * pauliZBool t0) *
          pauliZBool β) := by rw [pauliZBool_mul_pauliXBool]
    _ = bitPhase (t0 && α) •
          ((hadamardBool * pauliXBool α) * (pauliZBool t0 * pauliZBool β)) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    _ = bitPhase (t0 && α) •
          (pauliZBool α * (hadamardBool * pauliZBool (t0 ^^ β))) := by
          rw [hadamard_mul_x, pauliZBool_mul, Matrix.mul_assoc]
    _ = bitPhase (t0 && α) •
          ((pauliZBool α * pauliXBool (t0 ^^ β)) * hadamardBool) := by
          rw [hadamard_mul_z, Matrix.mul_assoc]
    _ = (bitPhase (t0 && α) * bitPhase (α && (t0 ^^ β))) •
          (pauliXBool (t0 ^^ β) * pauliZBool α * hadamardBool) := by
          rw [pauliZBool_mul_pauliXBool, Matrix.smul_mul, smul_smul]
    _ = bitPhase (α && β) • (pauliXBool (t0 ^^ β) * pauliZBool α * hadamardBool) := by
          rw [hsign]

/-- Every `chainTransfer m t` is a signed Pauli matrix (when `m` is odd, i.e., even path edge
length) or a signed Pauli times Hadamard matrix (when `m` is even, i.e., odd path edge length). -/
lemma chainTransfer_pauli_form (m : ℕ) (t : Fin m → Bool) :
    (Even m → ∃ (γ : ℂ) (α β : Bool), (γ = 1 ∨ γ = -1) ∧
      chainTransfer m t = γ • (pauliXBool α * pauliZBool β * hadamardBool)) ∧
    (Odd m → ∃ (γ : ℂ) (α β : Bool), (γ = 1 ∨ γ = -1) ∧
      chainTransfer m t = γ • (pauliXBool α * pauliZBool β)) := by
  induction m with
  | zero =>
    constructor
    · intro _
      refine ⟨1, false, false, Or.inl rfl, ?_⟩
      ext a b
      cases a <;> cases b <;>
        simp [chainTransfer, pauliXBool, pauliZBool, hadamardBool, bitPhase, Matrix.mul_apply]
    · intro hodd
      exact absurd hodd (by decide)
  | succ m ih =>
    constructor
    · intro heven
      have hodd : Odd m := by
        rcases heven with ⟨k, hk⟩
        exact ⟨k - 1, by omega⟩
      obtain ⟨γ, α, β, hγ, hrec⟩ := (ih (Fin.tail t)).2 hodd
      refine ⟨γ * bitPhase (α && β), t 0 ^^ β, α, ?_, ?_⟩
      · rcases hγ with rfl | rfl <;> cases α <;> cases β <;> simp [bitPhase]
      · simp only [chainTransfer, hrec, Matrix.mul_smul, hadamard_z_pauli_step, smul_smul]
    · intro hodd
      have heven : Even m := by
        rcases hodd with ⟨k, hk⟩
        exact ⟨k, by omega⟩
      obtain ⟨γ, α, β, hγ, hrec⟩ := (ih (Fin.tail t)).1 heven
      refine ⟨γ * bitPhase (α && β), t 0 ^^ β, α, ?_, ?_⟩
      · rcases hγ with rfl | rfl <;> cases α <;> cases β <;> simp [bitPhase]
      · simp only [chainTransfer, hrec, Matrix.mul_smul]
        calc
          γ • (hadamardBool * pauliZBool (t 0) * (pauliXBool α * pauliZBool β * hadamardBool))
            = γ • ((hadamardBool * pauliZBool (t 0) * (pauliXBool α * pauliZBool β)) *
                hadamardBool) := by simp only [Matrix.mul_assoc]
          _ = γ • (bitPhase (α && β) •
                (pauliXBool (t 0 ^^ β) * pauliZBool α * hadamardBool) * hadamardBool) := by
                rw [hadamard_z_pauli_step]
          _ = (γ * bitPhase (α && β)) •
                (pauliXBool (t 0 ^^ β) * pauliZBool α * (hadamardBool * hadamardBool)) := by
                simp only [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
          _ = (γ * bitPhase (α && β)) • (pauliXBool (t 0 ^^ β) * pauliZBool α) := by
                rw [hadamardBool_mul_self, Matrix.mul_one]

/-- Every `chainTransfer m t` is unitary. -/
lemma chainTransfer_unitary (m : ℕ) (t : Fin m → Bool) :
    chainTransfer m t ∈ Matrix.unitaryGroup Bool ℂ := by
  induction m with
  | zero => exact hadamardBool_unitary
  | succ m ih =>
    exact (Matrix.unitaryGroup Bool ℂ).mul_mem
      ((Matrix.unitaryGroup Bool ℂ).mul_mem hadamardBool_unitary (pauliZBool_unitary _))
      (ih _)

/-- Recursive 1D chain partition sum over `m` internal `σ_x`-measured qubits. -/
def chainSum : (m : ℕ) → (Fin m → Bool) → Bool → Bool → ℂ
  | 0, _, b0, bk => bitPhase (b0 && bk)
  | m + 1, t, b0, bk =>
      ∑ y : Bool, bitPhase (b0 && y) * bitPhase (t 0 && y) * chainSum m (Fin.tail t) y bk

/-- Entrywise formula relating `chainTransfer` to `chainSum`. -/
lemma chainTransfer_apply_eq_chainSum (m : ℕ) (t : Fin m → Bool) (b0 bk : Bool) :
    chainTransfer m t b0 bk = ((Real.sqrt 2 : ℂ)⁻¹) ^ (m + 1) * chainSum m t b0 bk := by
  induction m generalizing b0 with
  | zero =>
    simp [chainTransfer, chainSum, hadamardBool]
  | succ m ih =>
    change (hadamardBool * pauliZBool (t 0) * chainTransfer m (Fin.tail t)) b0 bk = _
    rw [Matrix.mul_apply]
    have hmul : ∀ y : Bool, (hadamardBool * pauliZBool (t 0)) b0 y =
        ((Real.sqrt 2 : ℂ)⁻¹) * (bitPhase (b0 && y) * bitPhase (t 0 && y)) := by
      intro y
      rw [Matrix.mul_apply]
      cases b0 <;> cases t 0 <;> cases y <;> simp [hadamardBool, pauliZBool, bitPhase]
    simp_rw [hmul, ih]
    rw [chainSum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [pow_succ']
    ring

/-- Explicit sum-over-internal-bitstrings form of `chainSum`. -/
lemma chainSum_eq_sum_reg (m : ℕ) (t : Fin m → Bool) (b0 bk : Bool) :
    chainSum m t b0 bk =
      ∑ y : Fin m → Bool,
        (∏ j : Fin m, bitPhase (t j && y j)) *
        (∏ j : Fin (m + 1),
          bitPhase
            ((if h0 : j.1 = 0 then b0 else y ⟨j.1 - 1, by omega⟩) &&
             (if hk : j.1 = m then bk else y ⟨j.1, by omega⟩))) := by
  induction m generalizing b0 with
  | zero =>
    simp [chainSum]
  | succ m ih =>
    rw [chainSum]
    let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
      (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).symm
    rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro y0 _
    rw [ih (Fin.tail t) y0, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro yt _
    have hprod1 : (∏ j : Fin (m + 1), bitPhase (t j && e.symm (y0, yt) j)) =
        bitPhase (t 0 && y0) * ∏ j : Fin m, bitPhase (Fin.tail t j && yt j) := by
      rw [Fin.prod_univ_succ]
      simp [e, Fin.tail]
    have hprod2 :
        (∏ j : Fin (m + 2),
          bitPhase
            ((if h0 : j.1 = 0 then b0 else e.symm (y0, yt) ⟨j.1 - 1, by omega⟩) &&
             (if hk : j.1 = m + 1 then bk else e.symm (y0, yt) ⟨j.1, by omega⟩))) =
        bitPhase (b0 && y0) *
        (∏ j : Fin (m + 1),
          bitPhase
            ((if h0 : j.1 = 0 then y0 else yt ⟨j.1 - 1, by omega⟩) &&
             (if hk : j.1 = m then bk else yt ⟨j.1, by omega⟩))) := by
      rw [Fin.prod_univ_succ]
      refine congrArg₂ (· * ·) (by simp [e]) ?_
      apply Finset.prod_congr rfl
      intro j _
      have hcons_succ : ∀ (k : ℕ) (hk : k < m),
          Fin.cons (α := fun _ => Bool) y0 yt ⟨k + 1, by omega⟩ = yt ⟨k, hk⟩ := fun k hk =>
        Fin.cons_succ (α := fun _ => Bool) y0 yt ⟨k, hk⟩
      have hcons_pos : ∀ (k : ℕ) (hk0 : k ≠ 0) (hk : k < m + 1),
          Fin.cons (α := fun _ => Bool) y0 yt ⟨k, hk⟩ = yt ⟨k - 1, by omega⟩ := by
        intro k hk0 hk
        have hkm : k - 1 < m := by omega
        have hfin : (⟨k, hk⟩ : Fin (m + 1)) = ⟨(k - 1) + 1, by omega⟩ := by ext; simp; omega
        rw [hfin]
        exact hcons_succ (k - 1) hkm
      dsimp only [e, Fin.consEquiv_symm_apply]
      by_cases hj0 : j.1 = 0
      · by_cases hjm : j.1 = m
        · have hm0 : m = 0 := by omega
          simp [hj0, hm0]
        · have hm0 : m ≠ 0 := by omega
          have h1 := hcons_succ 0 (by omega)
          simp [hj0, hm0, hm0.symm, h1]
      · by_cases hjm : j.1 = m
        · have hm0 : m ≠ 0 := by omega
          have h1 := hcons_pos m hm0 (by omega)
          simp [hjm, hm0, h1]
        · have h1 := hcons_pos j.1 hj0 (by omega)
          have h2 := hcons_succ j.1 (by omega)
          simp [hj0, hjm, h1, h2]
    rw [hprod1, hprod2]
    ring

/-- The Boolean parity bit summarizing the `σ_z` boundary signs at vertex `v ∈ N`. -/
def boundaryBit {n : ℕ} (edges : Finset (Fin n × Fin n)) (N : Finset (Fin n))
    (μ : Reg n) (v : Fin n) : Bool :=
  decide ((Finset.univ.filter fun w : Fin n => w ∉ N ∧ graphAdj edges v w ∧ μ w = true).card % 2 = 1)

/-- The `boundaryZPhase` factors as a product of single-qubit `σ_z` phases over `N`. -/
lemma boundaryZPhase_eq_prod_N {n : ℕ} (edges : Finset (Fin n × Fin n))
    (horder : ∀ e ∈ edges, e.1 < e.2) (N : Finset (Fin n)) (μ x : Reg n) :
    boundaryZPhase edges N μ x = ∏ v ∈ N, bitPhase (boundaryBit edges N μ v && x v) := by
  let owner : Fin n × Fin n → Fin n := fun e => if e.1 ∈ N then e.1 else e.2
  have hmaps : ∀ e ∈ boundaryEdges edges N, owner e ∈ N := by
    intro e he
    simp only [boundaryEdges, Finset.mem_filter] at he
    rcases he.2 with ⟨h1, _⟩ | ⟨h1, h2⟩
    · simp [owner, h1]
    · simp [owner, h1, h2]
  have hfib := Finset.prod_fiberwise_of_maps_to (s := boundaryEdges edges N) (t := N)
    (g := owner) hmaps
    (f := fun e => if e.1 ∈ N then bitPhase (x e.1 && μ e.2) else bitPhase (μ e.1 && x e.2))
  rw [boundaryZPhase, ← hfib]
  apply Finset.prod_congr rfl
  intro v hv
  let E_v := (boundaryEdges edges N).filter (fun e => owner e = v)
  let W_v := Finset.univ.filter fun w : Fin n => w ∉ N ∧ graphAdj edges v w
  let opp : Fin n × Fin n → Fin n := fun e => if e.1 ∈ N then e.2 else e.1
  have hbij : Finset.prod E_v (fun e =>
        if e.1 ∈ N then bitPhase (x e.1 && μ e.2) else bitPhase (μ e.1 && x e.2)) =
      Finset.prod W_v (fun w => bitPhase (x v && μ w)) := by
    refine Finset.prod_bij (fun e _ => opp e) ?_ ?_ ?_ ?_
    · intro e he
      simp only [E_v, boundaryEdges, Finset.mem_filter] at he
      rcases he.1.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have he1 : e.1 = v := by simpa [owner, h1] using he.2
        simp only [W_v, opp, h1, ite_true, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨h2, Or.inl (he1 ▸ he.1.1)⟩
      · have he2 : e.2 = v := by simpa [owner, h1] using he.2
        simp only [W_v, opp, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [ite_eq_right h1]
        exact ⟨h1, Or.inr (he2 ▸ he.1.1)⟩
    · intro e₁ he₁ e₂ he₂ heq
      simp only [E_v, boundaryEdges, Finset.mem_filter] at he₁ he₂
      rcases he₁.1.2 with ⟨h1a, h2a⟩ | ⟨h1a, h2a⟩ <;>
        rcases he₂.1.2 with ⟨h1b, h2b⟩ | ⟨h1b, h2b⟩
      · have hv1 : e₁.1 = v := by simpa [owner, h1a] using he₁.2
        have hv2 : e₂.1 = v := by simpa [owner, h1b] using he₂.2
        have hw : e₁.2 = e₂.2 := by simpa [opp, h1a, h1b] using heq
        exact Prod.ext (hv1.trans hv2.symm) hw
      · have hv1 : e₁.1 = v := by simpa [owner, h1a] using he₁.2
        have hv2 : e₂.2 = v := by simpa [owner, h1b] using he₂.2
        have hw : e₁.2 = e₂.1 := by simpa [opp, h1a, h1b] using heq
        have hlt1 := horder e₁ he₁.1.1
        have hlt2 := horder e₂ he₂.1.1
        omega
      · have hv1 : e₁.2 = v := by simpa [owner, h1a] using he₁.2
        have hv2 : e₂.1 = v := by simpa [owner, h1b] using he₂.2
        have hw : e₁.1 = e₂.2 := by simpa [opp, h1a, h1b] using heq
        have hlt1 := horder e₁ he₁.1.1
        have hlt2 := horder e₂ he₂.1.1
        omega
      · have hv1 : e₁.2 = v := by simpa [owner, h1a] using he₁.2
        have hv2 : e₂.2 = v := by simpa [owner, h1b] using he₂.2
        have hw : e₁.1 = e₂.1 := by simpa [opp, h1a, h1b] using heq
        exact Prod.ext hw (hv1.trans hv2.symm)
    · intro w hw
      simp only [W_v, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rcases hw.2 with hvw | hwv
      · refine ⟨(v, w), ?_, by simp [opp, hv]⟩
        simp [E_v, boundaryEdges, owner, hv, hw.1, hvw]
      · refine ⟨(w, v), ?_, by simp [opp, hw.1]⟩
        simp [E_v, boundaryEdges, owner, hv, hw.1, hwv]
    · intro e he
      simp only [E_v, boundaryEdges, Finset.mem_filter] at he
      rcases he.1.2 with ⟨h1, _⟩ | ⟨h1, _⟩
      · have he1 : e.1 = v := by simpa [owner, h1] using he.2
        simp [opp, he1, hv]
      · have he2 : e.2 = v := by simpa [owner, h1] using he.2
        simp [opp, h1, he2, Bool.and_comm]
  rw [hbij]
  let W_t := Finset.univ.filter fun w : Fin n => w ∉ N ∧ graphAdj edges v w ∧ μ w = true
  have hsplit : Finset.prod W_v (fun w => bitPhase (x v && μ w)) =
      Finset.prod W_t (fun _ => bitPhase (x v)) := by
    have hfilt : W_t = W_v.filter (fun w => μ w = true) := by
      ext w; simp [W_t, W_v, and_assoc]
    rw [hfilt, Finset.prod_filter (s := W_v) (p := fun w => μ w = true)]
    apply Finset.prod_congr rfl
    intro w _
    cases hμ : μ w <;> simp [bitPhase]
  rw [hsplit, Finset.prod_const, bitPhase_pow]
  rfl

/-- For an induced path `p`, the induced edges correspond bijectively to consecutive pairs
along `p`, so `czPhase (inducedEdges edges p.toFinset) x` is the 1D chain product. -/
lemma czPhase_induced_path {n : ℕ} (edges : Finset (Fin n × Fin n))
    (horder : ∀ e ∈ edges, e.1 < e.2) {a a' : Fin n} {p : List (Fin n)}
    (hp : IsInducedPath edges a a' p) (x : Reg n) :
    czPhase (inducedEdges edges p.toFinset) x =
      ∏ j : Fin (p.length - 1), bitPhase (x p[j.1] && x p[j.1 + 1]) := by
  rcases hp with ⟨hnodup, hlen2, _, _, hadj⟩
  let edgeAt : Fin (p.length - 1) → Fin n × Fin n := fun j =>
    if (p[j.1], p[j.1 + 1]) ∈ edges then (p[j.1], p[j.1 + 1]) else (p[j.1 + 1], p[j.1])
  have hedge_mem : ∀ j : Fin (p.length - 1), edgeAt j ∈ inducedEdges edges p.toFinset := by
    intro j
    have hstep : graphAdj edges p[j.1] p[j.1 + 1] :=
      (hadj ⟨j.1, by omega⟩ ⟨j.1 + 1, by omega⟩).mpr (Or.inl rfl)
    have h1 : p[j.1] ∈ p.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
    have h2 : p[j.1 + 1] ∈ p.toFinset := List.mem_toFinset.mpr (List.getElem_mem _)
    by_cases hdir : (p[j.1], p[j.1 + 1]) ∈ edges
    · simp [edgeAt, inducedEdges, hdir]
    · have hrev : (p[j.1 + 1], p[j.1]) ∈ edges := hstep.resolve_left hdir
      simp [edgeAt, inducedEdges, hdir, hrev]
  have hinj_get : Function.Injective (fun i : Fin p.length => p[i.1]) :=
    (List.nodup_iff_injective_getElem.mp hnodup)
  have hedge_inj : ∀ (j₁ : Fin (p.length - 1)) (_ : j₁ ∈ Finset.univ)
      (j₂ : Fin (p.length - 1)) (_ : j₂ ∈ Finset.univ), edgeAt j₁ = edgeAt j₂ → j₁ = j₂ := by
    intro j₁ _ j₂ _ heq
    have hpair : (p[j₁.1] = p[j₂.1] ∧ p[j₁.1 + 1] = p[j₂.1 + 1]) ∨
        (p[j₁.1] = p[j₂.1 + 1] ∧ p[j₁.1 + 1] = p[j₂.1]) := by
      unfold edgeAt at heq
      split_ifs at heq
      · exact Or.inl (Prod.mk.inj heq)
      · exact Or.inr (Prod.mk.inj heq)
      · exact Or.inr ⟨(Prod.mk.inj heq).2, (Prod.mk.inj heq).1⟩
      · exact Or.inl ⟨(Prod.mk.inj heq).2, (Prod.mk.inj heq).1⟩
    rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
    · have hidx := congrArg Fin.val (hinj_get (a₁ := ⟨j₁.1, by omega⟩) (a₂ := ⟨j₂.1, by omega⟩) h1)
      exact Fin.ext hidx
    · have hidx1 := congrArg Fin.val (hinj_get (a₁ := ⟨j₁.1, by omega⟩) (a₂ := ⟨j₂.1 + 1, by omega⟩) h1)
      have hidx2 := congrArg Fin.val (hinj_get (a₁ := ⟨j₁.1 + 1, by omega⟩) (a₂ := ⟨j₂.1, by omega⟩) h2)
      dsimp only at hidx1 hidx2
      omega
  unfold czPhase
  symm
  refine Finset.prod_bij (fun j _ => edgeAt j) (fun j _ => hedge_mem j) hedge_inj ?_ ?_
  · intro e he
    simp only [inducedEdges, Finset.mem_filter, List.mem_toFinset] at he
    obtain ⟨i, hi, he1⟩ := List.getElem_of_mem he.2.1
    obtain ⟨k, hk, he2⟩ := List.getElem_of_mem he.2.2
    have hstep : graphAdj edges p[i] p[k] := by
      rw [he1, he2]; exact Or.inl he.1
    rcases (hadj ⟨i, hi⟩ ⟨k, hk⟩).mp hstep with hlt | hgt
    · dsimp only at hlt
      refine ⟨⟨i, by omega⟩, Finset.mem_univ _, ?_⟩
      have hk' : p[i + 1]'(by omega) = e.2 := by simp [hlt, he2]
      dsimp only [edgeAt]
      rw [he1, hk']
      simp [he.1]
    · dsimp only at hgt
      refine ⟨⟨k, by omega⟩, Finset.mem_univ _, ?_⟩
      have hk' : p[k + 1]'(by omega) = e.1 := by simp [hgt, he1]
      have hnot : (e.2, e.1) ∉ edges := fun hbad =>
        lt_asymm (horder e he.1) (horder _ hbad)
      dsimp only [edgeAt]
      rw [he2, hk']
      simp [hnot]
  · intro j _
    unfold edgeAt
    split_ifs
    · rfl
    · simp [Bool.and_comm]

/-- The unnormalized post-measurement 2-qubit state on `(a, a')` obtained from `czResource edges`
by measuring all vertices outside the path `p` in `σ_z` (outcomes `μ`) and all `p.length - 2`
internal vertices of `p` in `σ_x` (outcomes `s`). -/
def pathPostMeasurementState {n : ℕ} (edges : Finset (Fin n × Fin n))
    (p : List (Fin n)) (μ s : Reg n) : QState (Bool × Bool) :=
  fun q =>
    ((Real.sqrt 2 : ℂ)⁻¹) ^ (p.length - 2) *
    ∑ x ∈ Finset.univ.filter (fun x : Reg n =>
        (∀ v : Fin n, v ∉ p.toFinset → x v = μ v) ∧
        (∀ h0 : 0 < p.length, x p[0] = q.1) ∧
        (∀ hl : p.length - 1 < p.length, x p[p.length - 1] = q.2)),
      (∏ j : Fin (p.length - 2), bitPhase (s p[j.1 + 1] && x p[j.1 + 1])) *
        czResource edges x

/-- Exact transfer-matrix factorization of `pathPostMeasurementState` for any induced path `p`. -/
lemma pathPostMeasurementState_eq_transfer {n : ℕ} (edges : Finset (Fin n × Fin n))
    (horder : ∀ e ∈ edges, e.1 < e.2) {a a' : Fin n} {p : List (Fin n)}
    (hp : IsInducedPath edges a a' p) (μ s : Reg n) :
    let m := p.length - 2
    let c0 := boundaryBit edges p.toFinset μ a
    let ck := boundaryBit edges p.toFinset μ a'
    let t : Fin m → Bool := fun j =>
      s p[j.1 + 1] ^^ boundaryBit edges p.toFinset μ p[j.1 + 1]
    let U := exteriorPhase edges p.toFinset μ •
      (pauliZBool c0 * chainTransfer m t * pauliZBool ck)
    ∀ q : Bool × Bool,
      pathPostMeasurementState edges p μ s q =
        ((Real.sqrt 2 : ℂ)⁻¹) ^ (n - 1) * U q.1 q.2 := by
  intro m c0 ck t U ⟨b0, bk⟩
  rcases hp with ⟨hnodup, hlen2, hhead, hlast, hadj⟩
  have hp' : IsInducedPath edges a a' p := ⟨hnodup, hlen2, hhead, hlast, hadj⟩
  have hplen : p.length = m + 2 := by omega
  have hcardN : p.toFinset.card = p.length := List.toFinset_card_of_nodup hnodup
  have hle_n : p.length ≤ n := by
    have := Finset.card_le_univ p.toFinset
    simpa [hcardN, Fintype.card_fin] using this
  have hn2 : 2 ≤ n := by omega
  -- Construct bijection between the filtered register set and `Fin m → Bool`.
  let S := Finset.univ.filter (fun x : Reg n =>
      (∀ v : Fin n, v ∉ p.toFinset → x v = μ v) ∧
      (∀ h0 : 0 < p.length, x p[0] = b0) ∧
      (∀ hl : p.length - 1 < p.length, x p[p.length - 1] = bk))
  let extend : (Fin m → Bool) → Reg n := fun y v =>
    if hmem : v ∈ p then
      let idx := p.idxOf v
      if h0 : idx = 0 then b0
      else if hlast_i : idx = p.length - 1 then bk
      else y ⟨idx - 1, by
        have hlt : idx < p.length := List.idxOf_lt_length_iff.mpr hmem
        omega⟩
    else μ v
  have hinj_get : Function.Injective (fun i : Fin p.length => p[i.1]) :=
    List.nodup_iff_injective_getElem.mp hnodup
  have hidxOf_get : ∀ i : ℕ, (hi : i < p.length) → p.idxOf p[i] = i := by
    intro i hi
    exact List.Nodup.idxOf_getElem hnodup i hi
  have hext_at : ∀ (y : Fin m → Bool) (i : ℕ) (hi : i < p.length),
      extend y p[i] =
        if h0 : i = 0 then b0
        else if hl : i = p.length - 1 then bk
        else y ⟨i - 1, by omega⟩ := by
    intro y i hi
    have hmem : p[i] ∈ p := List.getElem_mem hi
    have hidx : p.idxOf p[i] = i := hidxOf_get i hi
    simp only [extend, hmem, dite_true, hidx]
  have hsum_eq :
      (∑ x ∈ S,
        (∏ j : Fin m, bitPhase (s p[j.1 + 1] && x p[j.1 + 1])) * czResource edges x) =
      exteriorPhase edges p.toFinset μ * ((Real.sqrt 2 : ℂ)⁻¹) ^ n *
        bitPhase (c0 && b0) * bitPhase (ck && bk) * chainSum m t b0 bk := by
    rw [chainSum_eq_sum_reg, Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun y _ => extend y) ?_ ?_ ?_ ?_
    · intro y _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_, ?_⟩
      · intro v hv
        have hnot : v ∉ p := fun h => hv (List.mem_toFinset.mpr h)
        simp [extend, hnot]
      · intro h0
        rw [hext_at y 0 h0]; simp
      · intro hl
        rw [hext_at y (p.length - 1) hl]
        have hne0 : p.length - 1 ≠ 0 := by omega
        simp [hne0]
    · intro y₁ _ y₂ _ heq
      funext j
      have hv := congrFun heq p[j.1 + 1]
      rw [hext_at y₁ (j.1 + 1) (by omega), hext_at y₂ (j.1 + 1) (by omega)] at hv
      have h1 : j.1 + 1 ≠ 0 := by omega
      have h2 : j.1 + 1 ≠ p.length - 1 := by omega
      simpa [h1, h2] using hv
    · intro x hx
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨fun j => x p[j.1 + 1], Finset.mem_univ _, ?_⟩
      funext v
      by_cases hmem : v ∈ p
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        rw [hext_at (fun j => x p[j.1 + 1]) i hi]
        split_ifs with h0 hl
        · subst h0; exact (hx.2.1 hi).symm
        · subst hl; exact (hx.2.2 hi).symm
        · congr 1; congr 1; simp; omega
      · have hv : v ∉ p.toFinset := fun h => hmem (List.mem_toFinset.mp h)
        simp [extend, hmem, hx.1 v hv]
    · intro y _
      have hagree : ∀ v : Fin n, v ∉ p.toFinset → extend y v = μ v := by
        intro v hv
        have hnot : v ∉ p := fun h => hv (List.mem_toFinset.mpr h)
        simp [extend, hnot]
      rw [czResource_apply_eq, czPhase_split edges p.toFinset μ (extend y) hagree,
        boundaryZPhase_eq_prod_N edges horder p.toFinset μ (extend y),
        czPhase_induced_path edges horder hp' (extend y)]
      have hunif : Uniform (Reg n) (extend y) = ((Real.sqrt 2 : ℂ)⁻¹) ^ n := by
        simp only [Uniform, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        push_cast
        have hsq : Real.sqrt (2 ^ n) = (Real.sqrt 2) ^ n := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
          have : ((2 : ℝ) ^ n) ^ (1 / 2 : ℝ) = ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ n := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
          exact this
        rw [hsq, Complex.ofReal_pow, inv_pow]
      rw [hunif]
      -- Rewrite the product over `p.toFinset` as product over `Fin p.length`.
      have hbd_prod : (∏ v ∈ p.toFinset, bitPhase (boundaryBit edges p.toFinset μ v && extend y v)) =
          bitPhase (c0 && b0) * bitPhase (ck && bk) *
            ∏ j : Fin m, bitPhase (boundaryBit edges p.toFinset μ p[j.1 + 1] && y j) := by
        have hbij_p : (∏ v ∈ p.toFinset, bitPhase (boundaryBit edges p.toFinset μ v && extend y v)) =
            ∏ i : Fin p.length, bitPhase (boundaryBit edges p.toFinset μ p[i.1] && extend y p[i.1]) := by
          symm
          refine Finset.prod_bij (fun i _ => p[i.1])
            (fun i _ => List.mem_toFinset.mpr (List.getElem_mem i.2))
            (fun i₁ _ i₂ _ h => hinj_get h)
            (fun v hv => by
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv)
              exact ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [hbij_p]
        have hcast : (∏ i : Fin p.length,
            bitPhase (boundaryBit edges p.toFinset μ p[i.1] && extend y p[i.1])) =
          ∏ i : Fin (m + 2),
            bitPhase (boundaryBit edges p.toFinset μ p[i.1] && extend y p[i.1]) := by
          refine Fintype.prod_equiv (finCongr hplen) _ _ (fun i => by simp)
        rw [hcast, Fin.prod_univ_succ, Fin.prod_univ_castSucc]
        simp only [Fin.val_zero, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
        have h0eq : bitPhase (boundaryBit edges p.toFinset μ p[0] && extend y p[0]) =
            bitPhase (c0 && b0) := by
          rw [hext_at y 0 (by omega), hhead (by omega)]
          simp [c0]
        have hleq : bitPhase (boundaryBit edges p.toFinset μ p[m + 1] && extend y p[m + 1]) =
            bitPhase (ck && bk) := by
          have hidx : m + 1 = p.length - 1 := by omega
          have hne0 : p.length - 1 ≠ 0 := by omega
          rw [hext_at y (m + 1) (by omega)]
          simp only [hidx, hne0, dite_false, dite_true, hlast (by omega)]
          rfl
        have hmid : (∏ j : Fin m,
            bitPhase (boundaryBit edges p.toFinset μ p[j.1 + 1] && extend y p[j.1 + 1])) =
          ∏ j : Fin m, bitPhase (boundaryBit edges p.toFinset μ p[j.1 + 1] && y j) := by
          apply Finset.prod_congr rfl
          intro j _
          rw [hext_at y (j.1 + 1) (by omega)]
          have h2 : j.1 + 1 ≠ p.length - 1 := by omega
          simp [h2]
        rw [h0eq, hleq, hmid]
        ring
      have hmeas_prod :
          (∏ j : Fin m, bitPhase (s p[j.1 + 1] && extend y p[j.1 + 1])) =
          ∏ j : Fin m, bitPhase (s p[j.1 + 1] && y j) := by
        apply Finset.prod_congr rfl
        intro j _
        rw [hext_at y (j.1 + 1) (by omega)]
        have h2 : j.1 + 1 ≠ p.length - 1 := by omega
        simp [h2]
      have hcz_prod :
          (∏ j : Fin (p.length - 1), bitPhase (extend y p[j.1] && extend y p[j.1 + 1])) =
          ∏ j : Fin (m + 1),
            bitPhase
              ((if h0 : j.1 = 0 then b0 else y ⟨j.1 - 1, by omega⟩) &&
               (if hk : j.1 = m then bk else y ⟨j.1, by omega⟩)) := by
        refine Fintype.prod_equiv (finCongr (by omega : p.length - 1 = m + 1)) _ _ ?_
        intro j
        rw [hext_at y j.1 (by omega), hext_at y (j.1 + 1) (by omega)]
        simp only [finCongr_apply, Fin.val_cast]
        congr 1; congr 1
        · by_cases hj0 : j.1 = 0
          · simp only [hj0, dite_true]
          · have hnl : j.1 ≠ p.length - 1 := by omega
            simp only [hj0, hnl, dite_false]
        · by_cases hjm : j.1 = m
          · have hnz' : p.length - 1 ≠ 0 := by omega
            have hlast_j : m + 1 = p.length - 1 := by omega
            simp only [hjm, hlast_j, hnz', dite_false, dite_true]
          · have hnz : j.1 + 1 ≠ 0 := by omega
            have hnlast_j : j.1 + 1 ≠ p.length - 1 := by omega
            simp only [hnz, hjm, hnlast_j, dite_false]
            apply congrArg y; ext; simp
      have hbit_xor : ∀ a b c : Bool,
          bitPhase (a && c) * bitPhase (b && c) = bitPhase ((a ^^ b) && c) := by
        intro a b c; cases a <;> cases b <;> cases c <;> norm_num [bitPhase]
      have ht_combine :
          (∏ j : Fin m, bitPhase (s p[j.1 + 1] && y j)) *
            (∏ j : Fin m, bitPhase (boundaryBit edges p.toFinset μ p[j.1 + 1] && y j)) =
          ∏ j : Fin m, bitPhase (t j && y j) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ => hbit_xor _ _ _
      rw [hbd_prod, hmeas_prod, hcz_prod, ← ht_combine]
      ring
  rw [pathPostMeasurementState]
  change ((Real.sqrt 2 : ℂ)⁻¹) ^ m *
      (∑ x ∈ S, (∏ j : Fin m, bitPhase (s p[j.1 + 1] && x p[j.1 + 1])) * czResource edges x) = _
  rw [hsum_eq]
  have hU_entry : U b0 bk =
      exteriorPhase edges p.toFinset μ * bitPhase (c0 && b0) * bitPhase (ck && bk) *
        chainTransfer m t b0 bk := by
    simp only [U, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, pauliZBool,
      Matrix.diagonal_apply, Fintype.sum_bool]
    cases b0 <;> cases bk <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
      mul_zero, zero_mul, add_zero, zero_add] <;> ring
  rw [hU_entry, chainTransfer_apply_eq_chainSum]
  have hpow : ((Real.sqrt 2 : ℂ)⁻¹) ^ m * ((Real.sqrt 2 : ℂ)⁻¹) ^ n =
      ((Real.sqrt 2 : ℂ)⁻¹) ^ (n - 1) * ((Real.sqrt 2 : ℂ)⁻¹) ^ (m + 1) := by
    rw [← pow_add, ← pow_add]
    congr 1; omega
  calc
    ((Real.sqrt 2 : ℂ)⁻¹) ^ m *
        (exteriorPhase edges p.toFinset μ * ((Real.sqrt 2 : ℂ)⁻¹) ^ n * bitPhase (c0 && b0) *
          bitPhase (ck && bk) * chainSum m t b0 bk)
      = exteriorPhase edges p.toFinset μ * bitPhase (c0 && b0) * bitPhase (ck && bk) *
          (((Real.sqrt 2 : ℂ)⁻¹) ^ m * ((Real.sqrt 2 : ℂ)⁻¹) ^ n) * chainSum m t b0 bk := by ring
    _ = ((Real.sqrt 2 : ℂ)⁻¹) ^ (n - 1) *
          (exteriorPhase edges p.toFinset μ * bitPhase (c0 && b0) * bitPhase (ck && bk) *
            (((Real.sqrt 2 : ℂ)⁻¹) ^ (m + 1) * chainSum m t b0 bk)) := by rw [hpow]; ring

/-- Helper: every `2 × 2` unitary matrix `U` defines a maximally entangled Bell state
`ψ(a, b) = (1/√2) U a b` with unit norm and reduced density matrix `(1/2) I_2`. -/
private lemma unitary_bell_state_properties (U : Matrix Bool Bool ℂ)
    (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    let ψ : QState (Bool × Bool) := fun q => ((Real.sqrt 2 : ℂ)⁻¹) * U q.1 q.2
    Normalized ψ ∧
    ∀ b0 b0' : Bool,
      (∑ bk : Bool, ψ (b0, bk) * star (ψ (b0', bk))) = if b0 = b0' then (1 / 2 : ℂ) else 0 := by
  intro ψ
  have hUUh : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
  have hred : ∀ b0 b0' : Bool,
      (∑ bk : Bool, ψ (b0, bk) * star (ψ (b0', bk))) = if b0 = b0' then (1 / 2 : ℂ) else 0 := by
    intro b0 b0'
    have hsum : (∑ bk : Bool, U b0 bk * star (U b0' bk)) = if b0 = b0' then 1 else 0 := by
      have h := congrFun (congrFun hUUh b0) b0'
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
    have hstar : star ((Real.sqrt 2 : ℂ)⁻¹) = ((Real.sqrt 2 : ℂ)⁻¹) := by
      simp
    calc
      (∑ bk : Bool, ψ (b0, bk) * star (ψ (b0', bk)))
        = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) *
            ∑ bk : Bool, U b0 bk * star (U b0' bk) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro bk _
            simp only [ψ, star_mul', hstar]
            ring
      _ = (1 / 2 : ℂ) * (if b0 = b0' then 1 else 0) := by rw [sqrt2_inv_mul_self, hsum]
      _ = if b0 = b0' then (1 / 2 : ℂ) else 0 := by split_ifs <;> ring
  refine ⟨?_, hred⟩
  rw [Normalized, Fintype.sum_prod_type]
  have hrow : ∀ b0 : Bool, (∑ bk : Bool, ‖ψ (b0, bk)‖ ^ 2) = (1 / 2 : ℝ) := by
    intro b0
    have hr := hred b0 b0
    simp only [ite_true] at hr
    have hcast : ((∑ bk : Bool, ‖ψ (b0, bk)‖ ^ 2 : ℝ) : ℂ) =
        ∑ bk : Bool, ψ (b0, bk) * star (ψ (b0, bk)) := by
      push_cast
      apply Finset.sum_congr rfl
      intro bk _
      rw [mul_comm, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    have heq : ((∑ bk : Bool, ‖ψ (b0, bk)‖ ^ 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      rw [hcast, hr]; push_cast; rfl
    exact Complex.ofReal_injective heq
  simp_rw [hrow]
  simp

/-- Stabilizer eigenvalues of a standard Bell state `ψ(a, b) = (1/√2) (γ • X^α Z^β) a b`. -/
private lemma standard_bell_stabilizers (γ : ℂ) (α β : Bool) :
    let ψ : QState (Bool × Bool) :=
      fun q => ((Real.sqrt 2 : ℂ)⁻¹) * (γ • (pauliXBool α * pauliZBool β)) q.1 q.2
    ApplyGate (TensorGate PauliX PauliX) ψ = bitPhase β • ψ ∧
    ApplyGate (TensorGate PauliZ PauliZ) ψ = bitPhase α • ψ := by
  intro ψ
  constructor <;>
  · funext ⟨a, b⟩
    cases α <;> cases β <;> cases a <;> cases b <;>
      simp [ψ, ApplyGate, TensorGate, Matrix.mulVec, dotProduct, PauliX, PauliZ, permMatrix,
        pauliXBool, pauliZBool, bitPhase, Matrix.mul_apply, Fintype.sum_prod_type]

/-- Stabilizer eigenvalues of a cluster Bell state `ψ(a, b) = (1/√2) (γ • X^α Z^β H) a b`. -/
private lemma cluster_bell_stabilizers (γ : ℂ) (α β : Bool) :
    let ψ : QState (Bool × Bool) :=
      fun q => ((Real.sqrt 2 : ℂ)⁻¹) * (γ • (pauliXBool α * pauliZBool β * hadamardBool)) q.1 q.2
    ApplyGate (TensorGate PauliX PauliZ) ψ = bitPhase β • ψ ∧
    ApplyGate (TensorGate PauliZ PauliX) ψ = bitPhase α • ψ := by
  intro ψ
  constructor <;>
  · funext ⟨a, b⟩
    cases α <;> cases β <;> cases a <;> cases b <;>
      simp [ψ, ApplyGate, TensorGate, Matrix.mulVec, dotProduct, PauliX, PauliZ, permMatrix,
        pauliXBool, pauliZBool, hadamardBool, bitPhase, Matrix.mul_apply,
        Fintype.sum_prod_type]

/-- Given an induced path `p` between distinct sites `a` and `a'` of a cluster state
`czResource edges`, measuring all qubits outside `p` in `σ_z` (arbitrary outcomes `μ`) and all
internal path qubits in `σ_x` (arbitrary outcomes `s`) occurs with exact probability
`(1 / 2) ^ (n - 2)` and projects `(a, a')` into a normalized maximally entangled Bell state
whose reduced density matrix is `(1 / 2) I_2` and which satisfies the exact Bell stabilizer
equations (standard Bell `X_a X_{a'} = ±1, Z_a Z_{a'} = ±1` for even path length; cluster Bell
`X_a Z_{a'} = ±1, Z_a X_{a'} = ±1` for odd path length); see [RaussendorfBriegel2000], p. 1. -/
theorem cluster_bell_projection_from_path {n : ℕ} (edges : Finset (Fin n × Fin n))
    (horder : ∀ e ∈ edges, e.1 < e.2) {a a' : Fin n} {p : List (Fin n)}
    (hp : IsInducedPath edges a a' p) (μ s : Reg n) :
    let ψ_raw := pathPostMeasurementState edges p μ s
    let ψ_bell : QState (Bool × Bool) := fun q => ((Real.sqrt 2 : ℂ) ^ (n - 2)) * ψ_raw q
    (∑ q : Bool × Bool, ‖ψ_raw q‖ ^ 2) = (1 / 2 : ℝ) ^ (n - 2) ∧
    Normalized ψ_bell ∧
    (∀ b0 b0' : Bool,
      (∑ bk : Bool, ψ_bell (b0, bk) * star (ψ_bell (b0', bk))) =
        if b0 = b0' then (1 / 2 : ℂ) else 0) ∧
    (Even (p.length - 1) →
      ∃ sX sZ : ℂ, (sX = 1 ∨ sX = -1) ∧ (sZ = 1 ∨ sZ = -1) ∧
        ApplyGate (TensorGate PauliX PauliX) ψ_bell = sX • ψ_bell ∧
        ApplyGate (TensorGate PauliZ PauliZ) ψ_bell = sZ • ψ_bell) ∧
    (Odd (p.length - 1) →
      ∃ sX sZ : ℂ, (sX = 1 ∨ sX = -1) ∧ (sZ = 1 ∨ sZ = -1) ∧
        ApplyGate (TensorGate PauliX PauliZ) ψ_bell = sX • ψ_bell ∧
        ApplyGate (TensorGate PauliZ PauliX) ψ_bell = sZ • ψ_bell) := by
  intro ψ_raw ψ_bell
  set m := p.length - 2
  set c0 := boundaryBit edges p.toFinset μ a
  set ck := boundaryBit edges p.toFinset μ a'
  set t : Fin m → Bool := fun j => s p[j.1 + 1] ^^ boundaryBit edges p.toFinset μ p[j.1 + 1]
  set U := exteriorPhase edges p.toFinset μ •
    (pauliZBool c0 * chainTransfer m t * pauliZBool ck)
  have hcardN : p.toFinset.card = p.length := List.toFinset_card_of_nodup hp.1
  have hle_n : p.length ≤ n := by
    have := Finset.card_le_univ p.toFinset
    simpa [hcardN, Fintype.card_fin] using this
  have hlen2 : 2 ≤ p.length := hp.2.1
  have hn2 : 2 ≤ n := by omega
  have hraw : ∀ q : Bool × Bool, ψ_raw q = ((Real.sqrt 2 : ℂ)⁻¹) ^ (n - 1) * U q.1 q.2 :=
    pathPostMeasurementState_eq_transfer edges horder hp μ s
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  have hbell_eq : ∀ q : Bool × Bool, ψ_bell q = ((Real.sqrt 2 : ℂ)⁻¹) * U q.1 q.2 := by
    intro q
    simp only [ψ_bell, hraw]
    have hpow : (Real.sqrt 2 : ℂ) ^ (n - 2) * ((Real.sqrt 2 : ℂ)⁻¹) ^ (n - 1) =
        ((Real.sqrt 2 : ℂ)⁻¹) := by
      have hsub : n - 1 = (n - 2) + 1 := by omega
      rw [hsub, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hsqrt_ne, one_pow, one_mul]
    rw [← mul_assoc, hpow]
  have hext_sign : exteriorPhase edges p.toFinset μ = 1 ∨ exteriorPhase edges p.toFinset μ = -1 := by
    have hgen : ∀ S : Finset (Fin n × Fin n),
        (∏ e ∈ S, bitPhase (μ e.1 && μ e.2)) = 1 ∨
        (∏ e ∈ S, bitPhase (μ e.1 && μ e.2)) = -1 := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact Or.inl (by simp)
      | @insert e S he ih =>
        rw [Finset.prod_insert he]
        rcases ih with h | h <;> rw [h] <;> cases μ e.1 <;> cases μ e.2 <;> simp [bitPhase]
    exact hgen (exteriorEdges edges p.toFinset)
  have hU_unit : U ∈ Matrix.unitaryGroup Bool ℂ := by
    have hprod : pauliZBool c0 * chainTransfer m t * pauliZBool ck ∈ Matrix.unitaryGroup Bool ℂ :=
      (Matrix.unitaryGroup Bool ℂ).mul_mem
        ((Matrix.unitaryGroup Bool ℂ).mul_mem (pauliZBool_unitary c0)
          (chainTransfer_unitary m t))
        (pauliZBool_unitary ck)
    rw [Matrix.mem_unitaryGroup_iff'] at hprod ⊢
    rcases hext_sign with h1 | h1
    · simpa [U, h1] using hprod
    · simp [U, h1, Matrix.star_eq_conjTranspose]
      simpa [Matrix.star_eq_conjTranspose] using hprod
  have hbell_props := unitary_bell_state_properties U hU_unit
  have hbell_fun : ψ_bell = fun q => ((Real.sqrt 2 : ℂ)⁻¹) * U q.1 q.2 := funext hbell_eq
  have hprob : (∑ q : Bool × Bool, ‖ψ_raw q‖ ^ 2) = (1 / 2 : ℝ) ^ (n - 2) := by
    have hnorm1 : (∑ q : Bool × Bool, ‖ψ_bell q‖ ^ 2) = 1 := by
      rw [hbell_fun]; exact hbell_props.1
    have hrel : ∀ q : Bool × Bool, ‖ψ_raw q‖ ^ 2 = (1 / 2 : ℝ) ^ (n - 2) * ‖ψ_bell q‖ ^ 2 := by
      intro q
      have hscale : ψ_raw q = ((Real.sqrt 2 : ℂ)⁻¹) ^ (n - 2) * ψ_bell q := by
        simp only [ψ_bell]
        rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hsqrt_ne, one_pow, one_mul]
      rw [hscale, norm_mul, mul_pow, norm_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), ← pow_mul, mul_comm (n - 2) 2, pow_mul,
        inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    simp_rw [hrel]
    rw [← Finset.mul_sum, hnorm1, mul_one]
  refine ⟨hprob, by rw [hbell_fun]; exact hbell_props.1,
    by rw [hbell_fun]; exact hbell_props.2, ?_, ?_⟩
  · intro heven
    have hodd_m : Odd m := by
      rcases heven with ⟨k, hk⟩
      exact ⟨k - 1, by omega⟩
    obtain ⟨γ, α, β, hγ, hct⟩ := (chainTransfer_pauli_form m t).2 hodd_m
    have hU_form : ∃ (γ' : ℂ) (α' β' : Bool), (γ' = 1 ∨ γ' = -1) ∧
        U = γ' • (pauliXBool α' * pauliZBool β') := by
      refine ⟨exteriorPhase edges p.toFinset μ * γ * bitPhase (c0 && α), α, c0 ^^ β ^^ ck, ?_, ?_⟩
      · rcases hext_sign with h1 | h1 <;> rcases hγ with h2 | h2 <;>
          cases c0 <;> cases α <;> simp [h1, h2, bitPhase]
      · simp only [U, hct, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
        calc
          (exteriorPhase edges p.toFinset μ * γ) •
              (pauliZBool c0 * (pauliXBool α * pauliZBool β) * pauliZBool ck)
            = (exteriorPhase edges p.toFinset μ * γ) •
                ((pauliZBool c0 * pauliXBool α) * (pauliZBool β * pauliZBool ck)) := by
                  simp only [Matrix.mul_assoc]
          _ = (exteriorPhase edges p.toFinset μ * γ * bitPhase (c0 && α)) •
                (pauliXBool α * (pauliZBool c0 * (pauliZBool β * pauliZBool ck))) := by
                  rw [pauliZBool_mul_pauliXBool]
                  simp only [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
          _ = (exteriorPhase edges p.toFinset μ * γ * bitPhase (c0 && α)) •
                (pauliXBool α * pauliZBool (c0 ^^ β ^^ ck)) := by
                  rw [pauliZBool_mul, pauliZBool_mul, Bool.xor_assoc]
    obtain ⟨γ', α', β', _, hU'⟩ := hU_form
    refine ⟨bitPhase β', bitPhase α', by cases β' <;> simp [bitPhase],
      by cases α' <;> simp [bitPhase], ?_⟩
    have hψ' : ψ_bell = fun q =>
        ((Real.sqrt 2 : ℂ)⁻¹) * (γ' • (pauliXBool α' * pauliZBool β')) q.1 q.2 := by
      rw [hbell_fun, hU']
    rw [hψ']
    exact standard_bell_stabilizers γ' α' β'
  · intro hodd
    have heven_m : Even m := by
      rcases hodd with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    obtain ⟨γ, α, β, hγ, hct⟩ := (chainTransfer_pauli_form m t).1 heven_m
    have hU_form : ∃ (γ' : ℂ) (α' β' : Bool), (γ' = 1 ∨ γ' = -1) ∧
        U = γ' • (pauliXBool α' * pauliZBool β' * hadamardBool) := by
      refine ⟨exteriorPhase edges p.toFinset μ * γ * bitPhase (c0 && α) *
          bitPhase ((c0 ^^ β) && ck), α ^^ ck, c0 ^^ β, ?_, ?_⟩
      · rcases hext_sign with h1 | h1 <;> rcases hγ with h2 | h2 <;>
          cases c0 <;> cases α <;> cases β <;> cases ck <;> simp [h1, h2, bitPhase]
      · simp only [U, hct, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
        calc
          (exteriorPhase edges p.toFinset μ * γ) •
              (pauliZBool c0 * (pauliXBool α * pauliZBool β * hadamardBool) * pauliZBool ck)
            = (exteriorPhase edges p.toFinset μ * γ) •
                ((pauliZBool c0 * pauliXBool α) * pauliZBool β * (hadamardBool * pauliZBool ck)) := by
                  simp only [Matrix.mul_assoc]
          _ = (exteriorPhase edges p.toFinset μ * γ * bitPhase (c0 && α)) •
                (pauliXBool α * (pauliZBool c0 * pauliZBool β) * (pauliXBool ck * hadamardBool)) := by
                  rw [pauliZBool_mul_pauliXBool, hadamard_mul_z]
                  simp only [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
          _ = (exteriorPhase edges p.toFinset μ * γ * bitPhase (c0 && α)) •
                (pauliXBool α * (pauliZBool (c0 ^^ β) * pauliXBool ck) * hadamardBool) := by
                  rw [pauliZBool_mul]
                  simp only [Matrix.mul_assoc]
          _ = (exteriorPhase edges p.toFinset μ * γ * bitPhase (c0 && α) *
                bitPhase ((c0 ^^ β) && ck)) •
                ((pauliXBool α * pauliXBool ck) * pauliZBool (c0 ^^ β) * hadamardBool) := by
                  rw [pauliZBool_mul_pauliXBool]
                  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
          _ = (exteriorPhase edges p.toFinset μ * γ * bitPhase (c0 && α) *
                bitPhase ((c0 ^^ β) && ck)) •
                (pauliXBool (α ^^ ck) * pauliZBool (c0 ^^ β) * hadamardBool) := by
                  rw [pauliXBool_mul]
    obtain ⟨γ', α', β', _, hU'⟩ := hU_form
    refine ⟨bitPhase β', bitPhase α', by cases β' <;> simp [bitPhase],
      by cases α' <;> simp [bitPhase], ?_⟩
    have hψ' : ψ_bell = fun q =>
        ((Real.sqrt 2 : ℂ)⁻¹) * (γ' • (pauliXBool α' * pauliZBool β' * hadamardBool)) q.1 q.2 := by
      rw [hbell_fun, hU']
    rw [hψ']
    exact cluster_bell_stabilizers γ' α' β'

/-- Any two distinct qubits `a, a'` connected by a walk in a cluster state `czResource edges` can
be projected into a maximally entangled Bell state by measuring all remaining qubits (those
outside an induced path in `σ_z` and the internal path vertices in `σ_x`), with uniform outcome
probability `(1 / 2) ^ (n - 2)` and exact reduced density matrix `(1 / 2) I_2`; see
[RaussendorfBriegel2000], p. 1 following Eq. (1). -/
theorem cluster_any_pair_bell_projection {n : ℕ} (edges : Finset (Fin n × Fin n))
    (horder : ∀ e ∈ edges, e.1 < e.2) {a a' : Fin n} (hne : a ≠ a')
    (hconn : ∃ w : List (Fin n), IsGraphWalk edges a a' w) :
    ∃ (p : List (Fin n)), IsInducedPath edges a a' p ∧
      ∀ (μ s : Reg n),
        let ψ_raw := pathPostMeasurementState edges p μ s
        let ψ_bell : QState (Bool × Bool) := fun q => ((Real.sqrt 2 : ℂ) ^ (n - 2)) * ψ_raw q
        (∑ q : Bool × Bool, ‖ψ_raw q‖ ^ 2) = (1 / 2 : ℝ) ^ (n - 2) ∧
        Normalized ψ_bell ∧
        (∀ b0 b0' : Bool,
          (∑ bk : Bool, ψ_bell (b0, bk) * star (ψ_bell (b0', bk))) =
            if b0 = b0' then (1 / 2 : ℂ) else 0) ∧
        ((Even (p.length - 1) →
            ∃ sX sZ : ℂ, (sX = 1 ∨ sX = -1) ∧ (sZ = 1 ∨ sZ = -1) ∧
              ApplyGate (TensorGate PauliX PauliX) ψ_bell = sX • ψ_bell ∧
              ApplyGate (TensorGate PauliZ PauliZ) ψ_bell = sZ • ψ_bell) ∧
         (Odd (p.length - 1) →
            ∃ sX sZ : ℂ, (sX = 1 ∨ sX = -1) ∧ (sZ = 1 ∨ sZ = -1) ∧
              ApplyGate (TensorGate PauliX PauliZ) ψ_bell = sX • ψ_bell ∧
              ApplyGate (TensorGate PauliZ PauliX) ψ_bell = sZ • ψ_bell)) := by
  obtain ⟨p, hp⟩ := exists_induced_path_of_walk edges horder hne hconn
  refine ⟨p, hp, fun μ s => ?_⟩
  obtain ⟨hprob, hnorm, hred, hev, hodd⟩ := cluster_bell_projection_from_path edges horder hp μ s
  exact ⟨hprob, hnorm, hred, hev, hodd⟩

end QatlibQuantumCircuits.MeasureOnly00
