module

public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import QatlibQuantumCircuits.Concepts.BinaryCircuit.Cnot
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Matrix.RowCol
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import QatlibQuantumCircuits.Papers.LinearCnot03.Counting

/-!
# Worst-Case Optimal CNOT Synthesis Bound Θ(n² / log₂ n)

Patel, Markov, and Hayes, arXiv:quant-ph/0302002v1, §2 Lemma 1 & §3 Theorem 1 (pp. 4, 10).
-/

section C004

@[expose] public section

namespace QatlibQuantumCircuits.LinearCnot03.WorstCase

open QatlibQuantumCircuits.BinaryCircuit

/-- The shortest CNOT word length whose parity realizes `A`. -/
noncomputable def shortestSynthesisLength (n : ℕ)
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) : ℕ :=
  sInf {k : ℕ | ∃ gs : List (Cnot (Fin n)),
    gs.length = k ∧ circuitParity gs = A}

/-- The maximum optimal synthesis length over all invertible binary matrices. -/
noncomputable def worstCaseSynthesisLength (n : ℕ) : ℕ :=
  Finset.univ.sup fun A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2) =>
    shortestSynthesisLength n A

/-- Patel--Markov--Hayes, Theorem 1: worst-case optimal CNOT synthesis is
`Θ(n²/log₂ n)` gates. -/
def Candidate : Prop :=
  (fun n : ℕ => (worstCaseSynthesisLength n : ℝ)) =Θ[Filter.atTop]
    (fun n : ℕ => (n : ℝ) ^ 2 / (Real.log (n : ℝ) / Real.log 2))

end QatlibQuantumCircuits.LinearCnot03.WorstCase

end

namespace QatlibQuantumCircuits.LinearCnot03.WorstCase.PMH

open QatlibQuantumCircuits.BinaryCircuit

attribute [local instance] Classical.propDecidable

abbrev BMat (n : ℕ) : Type := Matrix (Fin n) (Fin n) (ZMod 2)

theorem z2_add_self (x : ZMod 2) : x + x = 0 := by
  have h : ∀ x : ZMod 2, x + x = 0 := by decide
  exact h x

theorem z2_add_add (x y : ZMod 2) : (x + y) + y = x := by
  have h : ∀ x y : ZMod 2, (x + y) + y = x := by decide
  exact h x y

theorem z2_eq_zero_of_ne_one {x : ZMod 2} (h : x ≠ 1) : x = 0 := by
  have hz : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide
  exact hz x h

theorem list_map_congr {α β : Type} (f g : α → β) (l : List α) :
    (∀ x ∈ l, f x = g x) → l.map f = l.map g := by
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
      intro h
      have ha : f a = g a := h a (by simp)
      have hrest : ∀ x ∈ l, f x = g x := fun x hx => h x (by simp [hx])
      simp only [List.map_cons, ha, ih hrest]

def stepM {n : ℕ} (M : BMat n) (c t : Fin n) : BMat n :=
  if c = t then M else M.updateRow t (M t + M c)

theorem stepM_of_ne {n : ℕ} (M : BMat n) {c t : Fin n} (h : c ≠ t) :
    stepM M c t = M.updateRow t (M t + M c) := by
  simp [stepM, h]

theorem stepM_apply_of_ne {n : ℕ} (M : BMat n) {c t : Fin n} (h : c ≠ t) (i j : Fin n) :
    stepM M c t i j = if i = t then M t j + M c j else M i j := by
  by_cases hi : i = t <;> simp [stepM, h, Matrix.updateRow_apply, hi]

def execPairs {n : ℕ} (M : BMat n) (ps : List (Fin n × Fin n)) : BMat n :=
  match ps with
  | [] => M
  | (c, t) :: ps' => execPairs (stepM M c t) ps'

theorem execPairs_cons {n : ℕ} (M : BMat n) (c t : Fin n) (ps : List (Fin n × Fin n)) :
    execPairs M ((c, t) :: ps) = execPairs (stepM M c t) ps := rfl

theorem execPairs_append {n : ℕ} (M : BMat n) (ps qs : List (Fin n × Fin n)) :
    execPairs M (ps ++ qs) = execPairs (execPairs M ps) qs := by
  induction ps generalizing M with
  | nil => rfl
  | cons p ps ih =>
      obtain ⟨c, t⟩ := p
      exact ih (stepM M c t)

def pairGate {n : ℕ} (p : Fin n × Fin n) : Option (Cnot (Fin n)) :=
  if h : p.1 = p.2 then none else some ⟨p.1, p.2, h⟩

def toGates {n : ℕ} (ps : List (Fin n × Fin n)) : List (Cnot (Fin n)) :=
  ps.filterMap pairGate

theorem toGates_length {n : ℕ} (ps : List (Fin n × Fin n)) :
    (toGates ps).length ≤ ps.length :=
  List.length_filterMap_le _ _

theorem circuitParity_cons {n : ℕ} (g : Cnot (Fin n)) (gs : List (Cnot (Fin n))) :
    circuitParity (g :: gs) = circuitParity gs * g.parity := by
  simp [circuitParity, List.reverse_cons]

theorem execPairs_eq_circuit {n : ℕ} (M : BMat n) (ps : List (Fin n × Fin n)) :
    execPairs M ps = circuitParity (toGates ps) * M := by
  induction ps generalizing M with
  | nil => simp [execPairs, toGates, circuitParity]
  | cons p ps ih =>
      obtain ⟨c, t⟩ := p
      by_cases h : c = t
      · have hs : stepM M c t = M := by simp [stepM, h]
        calc
          execPairs M ((c, t) :: ps) = execPairs M ps := by rw [execPairs_cons, hs]
          _ = circuitParity (toGates ps) * M := ih M
          _ = circuitParity (toGates ((c, t) :: ps)) * M := by
              simp [toGates, pairGate, h]
      · let g : Cnot (Fin n) := ⟨c, t, h⟩
        have hg : g.parity * M = stepM M c t := by
          rw [Cnot.parity_mul]
          simp [stepM, h, g]
        have hgate : toGates ((c, t) :: ps) = g :: toGates ps := by
          simp [toGates, pairGate, h, g]
        calc
          execPairs M ((c, t) :: ps) = circuitParity (toGates ps) * stepM M c t := ih (stepM M c t)
          _ = circuitParity (toGates ps) * (g.parity * M) := by rw [hg]
          _ = (circuitParity (toGates ps) * g.parity) * M := (Matrix.mul_assoc _ _ _).symm
          _ = circuitParity (g :: toGates ps) * M := by rw [circuitParity_cons]
          _ = circuitParity (toGates ((c, t) :: ps)) * M := by rw [hgate]

theorem shortest_le_of_exec {n : ℕ} (A : BMat n) (ps : List (Fin n × Fin n))
    (h : execPairs A ps = 1) :
    QatlibQuantumCircuits.LinearCnot03.WorstCase.shortestSynthesisLength n A ≤ ps.length := by
  have hc : circuitParity (toGates ps) * A = 1 := by
    rw [← execPairs_eq_circuit]
    exact h
  have hsynth := QatlibQuantumCircuits.LinearCnot03.synthesize_reverse (toGates ps) A hc
  have hmem : ((toGates ps).reverse.length) ∈
      {k : ℕ | ∃ gs : List (Cnot (Fin n)), gs.length = k ∧ circuitParity gs = A} :=
    ⟨(toGates ps).reverse, rfl, hsynth⟩
  unfold QatlibQuantumCircuits.LinearCnot03.WorstCase.shortestSynthesisLength
  refine (Nat.sInf_le hmem).trans ?_
  have h2 : (toGates ps).reverse.length = (toGates ps).length := List.length_reverse
  rw [h2]
  exact toGates_length ps

theorem execPairs_outside {n : ℕ} (M : BMat n) (ps : List (Fin n × Fin n)) (R : List (Fin n))
    (ht : ∀ p ∈ ps, p.2 ∈ R) (i : Fin n) (hi : i ∉ R) :
    ∀ j, execPairs M ps i j = M i j := by
  induction ps generalizing M with
  | nil => intro j; rfl
  | cons p ps ih =>
      obtain ⟨c, t⟩ := p
      have ht' : t ∈ R := ht (c, t) (by simp)
      have htail : ∀ q ∈ ps, q.2 ∈ R := fun q hq => ht q (by simp [hq])
      have hit : i ≠ t := by
        intro h
        subst h
        exact hi ht'
      intro j
      by_cases hct : c = t
      · have hs : stepM M c t = M := by simp [stepM, hct]
        rw [execPairs_cons, hs]
        exact ih M htail j
      · rw [execPairs_cons, ih (stepM M c t) htail j, stepM_apply_of_ne M hct i j]
        simp [hit]

theorem execPairs_zero_col {n : ℕ} (M : BMat n) (ps : List (Fin n × Fin n)) (R : List (Fin n))
    (hpR : ∀ p ∈ ps, p.1 ∈ R ∧ p.2 ∈ R) (c0 : Fin n)
    (hM : ∀ x ∈ R, M x c0 = 0) :
    ∀ x ∈ R, execPairs M ps x c0 = 0 := by
  induction ps generalizing M with
  | nil => intro x hx; exact hM x hx
  | cons p ps ih =>
      obtain ⟨c, t⟩ := p
      have hp := hpR (c, t) (by simp)
      have htail : ∀ q ∈ ps, q.1 ∈ R ∧ q.2 ∈ R := fun q hq => hpR q (by simp [hq])
      have hM1 : ∀ x ∈ R, stepM M c t x c0 = 0 := by
        intro x hx
        by_cases hct : c = t
        · simpa [stepM, hct] using hM x hx
        · rw [stepM_apply_of_ne M hct x c0]
          by_cases hxt : x = t
          · simp [hxt, hM t hp.2, hM c hp.1]
          · simp [hxt, hM x hx]
      exact ih (stepM M c t) htail hM1

theorem execPairs_col_zero {n : ℕ} (r c0 : Fin n) (ts : List (Fin n)) :
    ∀ (M : BMat n), M r c0 = 0 →
      ∀ i, execPairs M (ts.map (fun t => (r, t))) i c0 = M i c0 := by
  induction ts with
  | nil => intro M _ i; rfl
  | cons t ts ih =>
      intro M hM i
      have hM1 : stepM M r t r c0 = 0 := by
        by_cases hrt : r = t
        · subst t; simpa [stepM] using hM
        · rw [stepM_apply_of_ne M hrt r c0]
          simp [hrt, hM]
      have hstep : stepM M r t i c0 = M i c0 := by
        by_cases hrt : r = t <;> by_cases hit : i = t <;> simp [stepM, hrt, hit, hM]
      change execPairs (stepM M r t) (ts.map (fun t => (r, t))) i c0 = M i c0
      rw [ih (stepM M r t) hM1 i, hstep]

theorem execPairs_fixedControl {n : ℕ} (r : Fin n) (ts : List (Fin n)) (M : BMat n)
    (hts : ts.Nodup) (hr : r ∉ ts) :
    (∀ j, execPairs M (ts.map (fun t => (r, t))) r j = M r j) ∧
    (∀ i, i ≠ r → (∀ t ∈ ts, i ≠ t) → ∀ j, execPairs M (ts.map (fun t => (r, t))) i j = M i j) ∧
    (∀ t ∈ ts, ∀ j, execPairs M (ts.map (fun t => (r, t))) t j = M t j + M r j) := by
  induction ts generalizing M with
  | nil =>
      refine ⟨?_, ?_, ?_⟩ <;> simp [execPairs]
  | cons t0 ts ih =>
      have ht0 : t0 ∉ ts := (List.nodup_cons.mp hts).1
      have hts' : ts.Nodup := (List.nodup_cons.mp hts).2
      have hr_t0 : r ≠ t0 := by
        intro h
        apply hr
        simp [h]
      have hr_ts : r ∉ ts := fun h => hr (by simp [h])
      have hR : execPairs M ((t0 :: ts).map (fun t => (r, t))) =
          execPairs (stepM M r t0) (ts.map (fun t => (r, t))) := rfl
      obtain ⟨ha, hb, hc⟩ := ih (stepM M r t0) hts' hr_ts
      refine ⟨?_, ?_, ?_⟩
      · intro j
        rw [hR, ha j, stepM_apply_of_ne M hr_t0 r j]
        simp [hr_t0]
      · intro i hir hnot j
        rw [hR, hb i hir (by intro t ht; exact hnot t (by simp [ht])) j,
          stepM_apply_of_ne M hr_t0 i j]
        have hit0 : i ≠ t0 := hnot t0 (by simp)
        simp [hit0]
      · intro t ht j
        rw [hR]
        by_cases htt0 : t = t0
        · subst t
          rw [hb t0 (Ne.symm hr_t0) (by intro u hu hEq; subst u; exact ht0 hu) j,
            stepM_apply_of_ne M hr_t0 t0 j]
          simp
        · have ht' : t ∈ ts := by
            simp only [List.mem_cons] at ht
            exact ht.resolve_left htt0
          rw [hc t ht' j, stepM_apply_of_ne M hr_t0 t j, stepM_apply_of_ne M hr_t0 r j]
          simp [htt0, hr_t0]

theorem execPairs_fixedTarget {n : ℕ} (t : Fin n) (cs : List (Fin n)) (M : BMat n)
    (hcs : cs.Nodup) (ht : t ∉ cs) :
    (∀ j, execPairs M (cs.map (fun c => (c, t))) t j = M t j + (cs.map (fun c => M c j)).sum) ∧
    (∀ i, i ≠ t → (∀ c ∈ cs, i ≠ c) → ∀ j, execPairs M (cs.map (fun c => (c, t))) i j = M i j) ∧
    (∀ c ∈ cs, ∀ j, execPairs M (cs.map (fun c => (c, t))) c j = M c j) := by
  induction cs generalizing M with
  | nil =>
      refine ⟨?_, ?_, ?_⟩ <;> simp [execPairs]
  | cons c0 cs ih =>
      have hc0 : c0 ∉ cs := (List.nodup_cons.mp hcs).1
      have hcs' : cs.Nodup := (List.nodup_cons.mp hcs).2
      have ht_c0 : t ≠ c0 := by
        intro h
        apply ht
        simp [h]
      have hc0_t : c0 ≠ t := Ne.symm ht_c0
      have ht_cs : t ∉ cs := fun h => ht (by simp [h])
      have hR : execPairs M ((c0 :: cs).map (fun c => (c, t))) =
          execPairs (stepM M c0 t) (cs.map (fun c => (c, t))) := rfl
      obtain ⟨ha, hb, hcIH⟩ := ih (stepM M c0 t) hcs' ht_cs
      refine ⟨?_, ?_, ?_⟩
      · intro j
        rw [hR, ha j]
        have hmap : cs.map (fun c => stepM M c0 t c j) = cs.map (fun c => M c j) :=
          list_map_congr _ _ cs (fun c hc' => by
            have hct : c ≠ t := by
              intro h
              subst h
              exact ht_cs hc'
            rw [stepM_apply_of_ne M hc0_t c j]
            simp [hct])
        rw [hmap]
        have hmt : stepM M c0 t t j = M t j + M c0 j := by
          rw [stepM_apply_of_ne M hc0_t t j]
          simp
        rw [hmt]
        simp only [List.map_cons, List.sum_cons]
        ring
      · intro i hit hnot j
        rw [hR, hb i hit (by intro c hc'; exact hnot c (by simp [hc'])) j,
          stepM_apply_of_ne M hc0_t i j]
        simp [hit]
      · intro c hc j
        rw [hR]
        by_cases hcc0 : c = c0
        · subst c
          rw [hb c0 hc0_t (by intro u hu hEq; subst u; exact hc0 hu) j,
            stepM_apply_of_ne M hc0_t c0 j]
          simp [hc0_t]
        · have hc' : c ∈ cs := by
            simp only [List.mem_cons] at hc
            exact hc.resolve_left hcc0
          have hct : c ≠ t := by
            intro h
            subst h
            exact ht_cs hc'
          rw [hcIH c hc' j, stepM_apply_of_ne M hc0_t c j]
          simp [hct]

def groupPairs {n : ℕ} (r : Fin n) (cs ts : List (Fin n)) : List (Fin n × Fin n) :=
  (cs.map (fun c => (c, r))) ++ (ts.map (fun t => (r, t))) ++ (cs.map (fun c => (c, r)))

theorem groupPairs_spec {n : ℕ} (M : BMat n) (r : Fin n) (cs ts : List (Fin n))
    (hcs : cs.Nodup) (hts : ts.Nodup) (hr_cs : r ∉ cs) (hr_ts : r ∉ ts)
    (hd : ∀ c ∈ cs, c ∉ ts) :
    ∃ M3 : BMat n,
      execPairs M (groupPairs r cs ts) = M3 ∧
      (∀ j, M3 r j = M r j) ∧
      (∀ c ∈ cs, ∀ j, M3 c j = M c j) ∧
      (∀ t ∈ ts, ∀ j, M3 t j = M t j + (M r j + (cs.map (fun c => M c j)).sum)) ∧
      (∀ i, i ≠ r → i ∉ cs → i ∉ ts → ∀ j, M3 i j = M i j) := by
  set b1 := cs.map (fun c => (c, r)) with hb1
  set b2 := ts.map (fun t => (r, t)) with hb2
  set M1 := execPairs M b1 with hM1
  set M2 := execPairs M1 b2 with hM2
  set M3 := execPairs M2 b1 with hM3
  have fA := execPairs_fixedTarget r cs M hcs hr_cs
  rw [← hb1, ← hM1] at fA
  obtain ⟨a1, b1lem, c1⟩ := fA
  have fB := execPairs_fixedControl r ts M1 hts hr_ts
  rw [← hb2, ← hM2] at fB
  obtain ⟨a2, b2lem, c2⟩ := fB
  have fC := execPairs_fixedTarget r cs M2 hcs hr_cs
  rw [← hb1, ← hM3] at fC
  obtain ⟨a3, b3, c3⟩ := fC
  refine ⟨M3, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [groupPairs, ← hb1, ← hb2, execPairs_append, ← hM1, ← hM2, ← hM3]
  · intro j
    have hmap : cs.map (fun c => M2 c j) = cs.map (fun c => M c j) :=
      list_map_congr _ _ cs (fun c hc => by
        have hcr : c ≠ r := by intro h; subst h; exact hr_cs hc
        have hcts : ∀ t ∈ ts, c ≠ t := fun t ht hEq => by
          subst t; exact hd c hc ht
        rw [b2lem c hcr hcts j, c1 c hc j])
    rw [a3 j, a2 j, a1 j, hmap, add_assoc, z2_add_self, add_zero]
  · intro c hc j
    have hcr : c ≠ r := by intro h; subst h; exact hr_cs hc
    have hcts : ∀ t ∈ ts, c ≠ t := fun t ht hEq => by
      subst t; exact hd c hc ht
    rw [c3 c hc j, b2lem c hcr hcts j, c1 c hc j]
  · intro t ht j
    have htr : t ≠ r := by intro h; subst h; exact hr_ts ht
    have htcs : ∀ c ∈ cs, t ≠ c := fun c hc hEq => by
      subst c; exact hd _ hc ht
    rw [b3 t htr htcs j, c2 t ht j, b1lem t htr htcs j, a1 j]
  · intro i hir hics hits j
    have hcs_i : ∀ c ∈ cs, i ≠ c := fun c hc hEq => by
      subst c; exact hics hc
    have hts_i : ∀ t ∈ ts, i ≠ t := fun t ht hEq => by
      subst t; exact hits ht
    rw [b3 i hir hcs_i j, b2lem i hir hts_i j, b1lem i hir hcs_i j]


theorem z2_0_ne_1 : (0 : ZMod 2) ≠ 1 := by decide

theorem z2_1_ne_0 : (1 : ZMod 2) ≠ 0 := by decide

theorem mul_succ_eq (j m : ℕ) : (j + 1) * m = j * m + m := by ring

def blk (n m j : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun c : Fin n => j * m ≤ c.val ∧ c.val < j * m + m)

theorem mem_blk (n m j : ℕ) (c : Fin n) :
    c ∈ blk n m j ↔ j * m ≤ c.val ∧ c.val < j * m + m := by
  simp [blk]

theorem card_blk_le (n m j : ℕ) : (blk n m j).card ≤ m := by
  have hinj : Function.Injective
      (fun x : ↥(blk n m j) => (⟨x.val.val - j * m, by
        have hx := (mem_blk n m j x.val).mp x.property
        omega⟩ : Fin m)) := by
    intro x y hxy
    have hfx : x.val.val - j * m = y.val.val - j * m := congrArg Fin.val hxy
    have hx := (mem_blk n m j x.val).mp x.property
    have hy := (mem_blk n m j y.val).mp y.property
    apply Subtype.ext
    apply Fin.ext
    omega
  have hle := Fintype.card_le_of_injective _ hinj
  have hcard : Fintype.card (↥(blk n m j)) = (blk n m j).card := Fintype.card_coe _
  simpa [hcard] using hle

theorem blk_nonempty {n m j : ℕ} (hm : 0 < m) (hj : j * m < n) :
    (blk n m j).Nonempty := by
  refine ⟨⟨j * m, by omega⟩, ?_⟩
  rw [mem_blk]
  show j * m ≤ j * m ∧ j * m < j * m + m
  omega

theorem stepA_spec {n : ℕ} (S : Finset (Fin n)) (rows kept : List (Fin n)) (M : BMat n)
    (hnd : (kept ++ rows).Nodup)
    (hpat0 : ∀ r₁ ∈ kept, ∀ r₂ ∈ kept, (∀ c ∈ S, M r₁ c = M r₂ c) → r₁ = r₂) :
    ∃ (kept' : List (Fin n)) (ps : List (Fin n × Fin n)),
      (∀ x ∈ kept, x ∈ kept') ∧
      (∀ x ∈ kept', x ∈ kept ∨ x ∈ rows) ∧
      kept'.Nodup ∧
      (∀ p ∈ ps, (p.1 ∈ kept ∨ p.1 ∈ rows) ∧ p.2 ∈ rows) ∧
      (∀ i ∈ kept', ∀ j, execPairs M ps i j = M i j) ∧
      (∀ i ∈ rows, i ∉ kept' → ∃ k ∈ kept',
        (∀ j, execPairs M ps i j = M i j + M k j) ∧ (∀ c ∈ S, M i c = M k c)) ∧
      ps.length ≤ rows.length ∧
      (∀ r₁ ∈ kept', ∀ r₂ ∈ kept', (∀ c ∈ S, M r₁ c = M r₂ c) → r₁ = r₂) := by
  induction rows generalizing M kept with
  | nil =>
      refine ⟨kept, [], ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpat0⟩
      · intro x hx; exact hx
      · intro x hx; exact Or.inl hx
      · simpa using hnd
      · intro p hp; simp at hp
      · intro i hi j; rfl
      · intro i hi; simp at hi
      · exact Nat.le_refl 0
  | cons r rs ih =>
      have hnd_kept : kept.Nodup := (List.nodup_append.mp hnd).1
      have hnd_rrows : (r :: rs).Nodup := (List.nodup_append.mp hnd).2.1
      have hdisj : ∀ a ∈ kept, ∀ b ∈ r :: rs, a ≠ b := (List.nodup_append.mp hnd).2.2
      have hr_kept : r ∉ kept := by
        intro h
        exact hdisj r h r (by simp) rfl
      have hr_rs : r ∉ rs := (List.nodup_cons.mp hnd_rrows).1
      have hrs_nd : rs.Nodup := (List.nodup_cons.mp hnd_rrows).2
      have hcross' : ∀ a ∈ kept, ∀ b ∈ rs, a ≠ b :=
        fun a ha b hb => hdisj a ha b (by simp [hb])
      have hnd_some : (kept ++ rs).Nodup :=
        List.nodup_append.mpr ⟨hnd_kept, hrs_nd, hcross'⟩
      have hnd_none : ((r :: kept) ++ rs).Nodup := by
        rw [List.cons_append]
        refine List.nodup_cons.mpr ⟨?_, hnd_some⟩
        rw [List.mem_append]
        rintro (h | h)
        · exact hr_kept h
        · exact hr_rs h
      cases hfind : kept.find? (fun k => decide (∀ c ∈ S, M r c = M k c)) with
      | none =>
          have hnone0 : ∀ x ∈ kept, ¬ (∀ c ∈ S, M r c = M x c) := by
            have h := List.find?_eq_none.mp hfind
            simp only [decide_eq_true_eq] at h
            exact h
          have hpat0_none : ∀ r₁ ∈ r :: kept, ∀ r₂ ∈ r :: kept,
              (∀ c ∈ S, M r₁ c = M r₂ c) → r₁ = r₂ := by
            intro r₁ hr1 r₂ hr2 hpat
            rw [List.mem_cons] at hr1 hr2
            rcases hr1 with h1r | h1k
            · rcases hr2 with h2r | h2k
              · exact h1r.trans h2r.symm
              · exfalso
                apply hnone0 r₂ h2k
                intro c hc
                rw [← h1r]
                exact hpat c hc
            · rcases hr2 with h2r | h2k
              · exfalso
                apply hnone0 r₁ h1k
                intro c hc
                rw [h2r] at hpat
                exact (hpat c hc).symm
              · exact hpat0 r₁ h1k r₂ h2k hpat
          obtain ⟨kept', ps', h1, h2, h3, h4, h5, h6, h7, h8IH⟩ :=
            ih (M := M) (kept := r :: kept) (hnd := hnd_none) (hpat0 := hpat0_none)
          refine ⟨kept', ps', ?_, ?_, ?_, ?_, ?_, ?_, ?_, h8IH⟩
          · intro x hx; exact h1 x (by simp [hx])
          · intro x hx
            have hx2 := h2 x hx
            rw [List.mem_cons] at hx2
            rcases hx2 with h | h
            · rcases h with h | h
              · exact Or.inr (by simp [h])
              · exact Or.inl h
            · exact Or.inr (by simp [h])
          · exact h3
          · intro p hp
            obtain ⟨hpl, hpr⟩ := h4 p hp
            rw [List.mem_cons] at hpl
            refine ⟨?_, by simp [hpr]⟩
            rcases hpl with h | h
            · rcases h with h | h
              · exact Or.inr (by simp [h])
              · exact Or.inl h
            · exact Or.inr (by simp [h])
          · exact h5
          · intro i hi hnot
            rw [List.mem_cons] at hi
            rcases hi with hir | hirs
            · subst i
              exact absurd (h1 r (by simp)) hnot
            · obtain ⟨k₀, hk₀, hrow, hpat⟩ := h6 i hirs hnot
              exact ⟨k₀, hk₀, hrow, hpat⟩
          · exact Nat.le_succ_of_le h7
      | some k =>
          have hk_bool := List.find?_some hfind
          have hk_pat : ∀ c ∈ S, M r c = M k c := by simpa using hk_bool
          have hk_mem : k ∈ kept := List.mem_of_find?_eq_some hfind
          have hk_ne_r : k ≠ r := by
            intro h
            subst k
            exact hr_kept hk_mem
          have hM1_kept : ∀ i ∈ kept, ∀ j, stepM M k r i j = M i j := by
            intro i hi j
            have hir : i ≠ r := by
              intro h
              subst i
              exact hr_kept hi
            rw [stepM_apply_of_ne M hk_ne_r i j]
            simp [hir]
          have hpat0_some : ∀ r₁ ∈ kept, ∀ r₂ ∈ kept,
              (∀ c ∈ S, stepM M k r r₁ c = stepM M k r r₂ c) → r₁ = r₂ := by
            intro r₁ hr1 r₂ hr2 hpat
            apply hpat0 r₁ hr1 r₂ hr2
            intro c hc
            have h := hpat c hc
            rw [hM1_kept r₁ hr1 c, hM1_kept r₂ hr2 c] at h
            exact h
          obtain ⟨kept', ps', h1, h2, h3, h4, h5, h6, h7, h8IH⟩ :=
            ih (M := stepM M k r) (kept := kept) (hnd := hnd_some) (hpat0 := hpat0_some)
          have hM1_kept' : ∀ i ∈ kept', ∀ j, stepM M k r i j = M i j := by
            intro i hi j
            have hi2 := h2 i hi
            have hi_ne_r : i ≠ r := by
              intro h
              subst i
              rcases hi2 with h' | h'
              · exact hr_kept h'
              · exact hr_rs h'
            rw [stepM_apply_of_ne M hk_ne_r i j]
            simp [hi_ne_r]
          refine ⟨kept', (k, r) :: ps', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact h1
          · intro x hx
            rcases h2 x hx with h | h
            · exact Or.inl h
            · exact Or.inr (by simp [h])
          · exact h3
          · intro p hp
            rw [List.mem_cons] at hp
            rcases hp with hpeq | hpmem
            · subst p
              exact ⟨by simp [hk_mem], by simp⟩
            · obtain ⟨hpl, hpr⟩ := h4 p hpmem
              refine ⟨?_, by simp [hpr]⟩
              rcases hpl with h | h
              · exact Or.inl h
              · exact Or.inr (by simp [h])
          · intro i hi j
            rw [execPairs_cons, h5 i hi j]
            exact hM1_kept' i hi j
          · intro i hi hnot
            rw [List.mem_cons] at hi
            rcases hi with hir | hirs
            · subst i
              refine ⟨k, h1 k hk_mem, ?_, hk_pat⟩
              intro j
              rw [execPairs_cons]
              have hout : execPairs (stepM M k r) ps' r j = stepM M k r r j :=
                execPairs_outside (stepM M k r) ps' rs (fun q hq => (h4 q hq).2) r hr_rs j
              rw [hout, stepM_apply_of_ne M hk_ne_r r j]
              simp
            · have hi_ne_r : i ≠ r := by
                intro h
                subst i
                exact hr_rs hirs
              obtain ⟨k₀, hk₀, hrow, hpat⟩ := h6 i hirs hnot
              have hk02 := h2 k₀ hk₀
              have hk₀_ne_r : k₀ ≠ r := by
                intro h
                subst k₀
                rcases hk02 with h' | h'
                · exact hr_kept h'
                · exact hr_rs h'
              refine ⟨k₀, hk₀, ?_, ?_⟩
              · intro j
                rw [execPairs_cons, hrow j, stepM_apply_of_ne M hk_ne_r i j,
                  stepM_apply_of_ne M hk_ne_r k₀ j]
                simp [hi_ne_r, hk₀_ne_r]
              · intro c hc
                have h := hpat c hc
                rw [stepM_apply_of_ne M hk_ne_r i c, stepM_apply_of_ne M hk_ne_r k₀ c] at h
                simpa [hi_ne_r, hk₀_ne_r] using h
          · exact Nat.add_le_add_right h7 1
          · intro r₁ hr1 r₂ hr2 hpat
            apply h8IH r₁ hr1 r₂ hr2
            intro c hc
            rw [hM1_kept' r₁ hr1 c, hM1_kept' r₂ hr2 c]
            exact hpat c hc

theorem gaussB_spec {n : ℕ} (S R : Finset (Fin n)) (K : ℕ) (cols : List (Fin n))
    (M : BMat n) (cs : List (Fin n)) (pivs : List (Fin n × Fin n))
    (hK : cs.length + (pivs.map Prod.fst).length = K)
    (hcols_nd : cols.Nodup)
    (hcols_S : ∀ c ∈ cols, c ∈ S)
    (hnd : (cs ++ pivs.map Prod.fst).Nodup)
    (hpiv : ∀ p c q d : Fin n, (p, c) ∈ pivs → (q, d) ∈ pivs →
      M p d = if p = q then 1 else 0)
    (hpcols_nd : (pivs.map Prod.snd).Nodup)
    (hcs_done : ∀ t ∈ cs, ∀ c ∈ S, c ∉ cols → M t c = 0)
    (hpiv_mem : ∀ (p c : Fin n), (p, c) ∈ pivs → p ∈ R ∧ c ∈ S ∧ c ∉ cols)
    (hcs_R : ∀ t ∈ cs, t ∈ R)
    (hR_cov : ∀ t ∈ R, t ∈ cs ∨ t ∈ pivs.map Prod.fst ∨ (∀ c ∈ S, M t c = 0)) :
    ∃ (pivs_f : List (Fin n × Fin n)) (ps : List (Fin n × Fin n)),
      (∀ p c q d : Fin n, (p, c) ∈ pivs_f → (q, d) ∈ pivs_f →
        execPairs M ps p d = if p = q then 1 else 0) ∧
      (∀ t ∈ R, t ∉ pivs_f.map Prod.fst → ∀ c ∈ S, execPairs M ps t c = 0) ∧
      ((pivs_f.map Prod.fst).Nodup ∧ (pivs_f.map Prod.snd).Nodup) ∧
      (∀ (p c : Fin n), (p, c) ∈ pivs_f → p ∈ R ∧ c ∈ S) ∧
      (∀ p ∈ ps, p.1 ∈ R ∧ p.2 ∈ R) ∧
      ps.length ≤ cols.length * K := by
  induction cols generalizing M cs pivs with
  | nil =>
      refine ⟨pivs, [], ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro p c q d hpc hqd
        exact hpiv p c q d hpc hqd
      · intro t ht htp c hcS
        rcases hR_cov t ht with htc | htp' | hz
        · exact hcs_done t htc c hcS (by simp)
        · exact absurd htp' htp
        · exact hz c hcS
      · exact ⟨List.Nodup.of_append_right hnd,
          hpcols_nd⟩
      · intro p c hpc
        have h := hpiv_mem p c hpc
        exact ⟨h.1, h.2.1⟩
      · intro p hp
        simp at hp
      · simp
  | cons col rest ih =>
      have hcol_notin_rest : col ∉ rest := (List.nodup_cons.mp hcols_nd).1
      have hrest_nd : rest.Nodup := (List.nodup_cons.mp hcols_nd).2
      have hcolS : col ∈ S := hcols_S col (by simp)
      have hrest_S : ∀ c ∈ rest, c ∈ S := fun c hc => hcols_S c (by simp [hc])
      have hcs_nd : cs.Nodup := List.Nodup.of_append_left hnd
      have hpivs_nd : (pivs.map Prod.fst).Nodup := List.Nodup.of_append_right hnd
      have hdisj : ∀ a ∈ cs, ∀ b ∈ pivs.map Prod.fst, a ≠ b := (List.nodup_append.mp hnd).2.2
      have hcol_notin_pcols : col ∉ pivs.map Prod.snd := by
        intro hmem
        rcases List.mem_map.mp hmem with ⟨⟨q, d⟩, hqd, heq⟩
        have hnot : d ∉ col :: rest := (hpiv_mem q d hqd).2.2
        have hdeq : d = col := heq
        exact hnot (by simp [hdeq])
      have hcs_or_piv_R : ∀ x ∈ cs ++ pivs.map Prod.fst, x ∈ R := by
        intro x hx
        rw [List.mem_append] at hx
        rcases hx with h | h
        · exact hcs_R x h
        · rcases List.mem_map.mp h with ⟨⟨q, d⟩, hqd, hxq⟩
          have hxq' : q = x := hxq
          subst x
          exact (hpiv_mem q d hqd).1
      cases hfind : cs.find? (fun r' => decide (M r' col = 1)) with
      | none =>
          have hnone_pred : ∀ x ∈ cs, M x col ≠ 1 := by
            have h0 := List.find?_eq_none.mp hfind
            simp only [decide_eq_true_eq] at h0
            exact h0
          obtain ⟨pivs_f, ps', hd1, hd2, hd3, hd4, hd5, hd6⟩ :=
            ih (M := M) (cs := cs) (pivs := pivs)
              (hK := hK) (hcols_nd := hrest_nd) (hcols_S := hrest_S)
              (hnd := hnd) (hpiv := hpiv) (hpcols_nd := hpcols_nd)
              (hcs_done := by
                intro t ht c hcS hcnot
                by_cases hceq : c = col
                · subst c
                  exact z2_eq_zero_of_ne_one (hnone_pred t ht)
                · exact hcs_done t ht c hcS (by
                    rw [List.mem_cons]
                    rintro (h | h)
                    · exact hceq h
                    · exact hcnot h))
              (hpiv_mem := by
                intro p c hpc
                have h := hpiv_mem p c hpc
                refine ⟨h.1, h.2.1, ?_⟩
                intro hcr
                exact h.2.2 (by simp [hcr]))
              (hcs_R := hcs_R) (hR_cov := hR_cov)
          refine ⟨pivs_f, ps', hd1, ?_, hd3, hd4, hd5, ?_⟩
          · intro t htR htp c hcS
            exact hd2 t htR htp c hcS
          · rw [List.length_cons, Nat.add_mul, one_mul]
            omega
      | some r =>
          have hr_mem : r ∈ cs := List.mem_of_find?_eq_some hfind
          have hr_col : M r col = 1 := by
            have hb := List.find?_some hfind
            simpa using hb
          have hcs_pos : 0 < cs.length := List.length_pos_of_mem hr_mem
          set targets := (cs ++ pivs.map Prod.fst).filter
            (fun t => decide (t ≠ r ∧ M t col = 1)) with htargets
          set pairs1 := targets.map (fun t => (r, t)) with hpairs1
          set M1 := execPairs M pairs1 with hM1
          have ht_info : ∀ t ∈ targets,
              (t ∈ cs ∨ t ∈ pivs.map Prod.fst) ∧ t ≠ r ∧ M t col = 1 := by
            intro t ht
            rw [htargets] at ht
            simp only [List.mem_filter, decide_eq_true_eq, List.mem_append] at ht
            exact ht
          have ht_notmem_r : r ∉ targets := by
            intro hrt
            exact (ht_info r hrt).2.1 rfl
          have ht_nd : targets.Nodup := by
            rw [htargets]
            exact List.Nodup.filter _ hnd
          have ht_len_le : targets.length ≤ K := by
            rw [htargets, ← hK, ← List.length_append]
            exact List.length_filter_le _ _
          have hfc := execPairs_fixedControl r targets M ht_nd ht_notmem_r
          rw [← hpairs1, ← hM1] at hfc
          obtain ⟨fc_a, fc_b, fc_c⟩ := hfc
          have hcol_piv : M1 r col = 1 := by
            rw [fc_a col]
            exact hr_col
          have hcol_target_zero : ∀ x, x ∈ cs ++ pivs.map Prod.fst → x ≠ r → M1 x col = 0 := by
            intro x hxsum hxr
            by_cases hx1 : M x col = 1
            · have hxt : x ∈ targets := by
                rw [htargets]
                simp only [List.mem_filter, decide_eq_true_eq]
                refine ⟨?_, hxr, hx1⟩
                exact hxsum
              rw [fc_c x hxt col, hx1, hr_col, z2_add_self]
            · have h0 : M x col = 0 := z2_eq_zero_of_ne_one hx1
              have hxt : x ∉ targets := by
                intro hxt'
                exact hx1 (ht_info x hxt').2.2
              rw [fc_b x hxr (fun t ht hEq => by subst t; exact hxt ht) col, h0]
          have hM1_of_ctrl0 : ∀ (x d : Fin n), x ≠ r → M r d = 0 → M1 x d = M x d := by
            intro x d hxr hrd
            by_cases hxt : x ∈ targets
            · rw [fc_c x hxt d, hrd, add_zero]
            · exact fc_b x hxr (fun t ht hEq => by subst t; exact hxt ht) d
          have hr_notin_pivs : r ∉ pivs.map Prod.fst := fun h => hdisj r hr_mem r h rfl
          have hK' : (cs.erase r).length + (((r, col) :: pivs).map Prod.fst).length = K := by
            rw [List.length_erase_of_mem hr_mem]
            simp only [List.map_cons, List.length_cons] at hK ⊢
            omega
          have hnd' : (cs.erase r ++ ((r, col) :: pivs).map Prod.fst).Nodup := by
            simp only [List.map_cons]
            apply List.nodup_append.mpr
            refine ⟨List.Nodup.erase r hcs_nd,
              List.nodup_cons.mpr ⟨hr_notin_pivs, hpivs_nd⟩, ?_⟩
            intro a ha b hb
            rw [List.mem_cons] at hb
            rcases hb with hbr | hbp
            · rw [hbr]
              intro har
              subst har
              exact List.Nodup.not_mem_erase hcs_nd ha
            · exact hdisj a (List.mem_of_mem_erase ha) b hbp
          have hpiv' : ∀ p c q d : Fin n, (p, c) ∈ (r, col) :: pivs → (q, d) ∈ (r, col) :: pivs →
              M1 p d = if p = q then 1 else 0 := by
            intro p c q d hpc hqd
            rw [List.mem_cons] at hpc hqd
            rcases hpc with hpeq | hpc'
            · have hp_r : p = r := congrArg Prod.fst hpeq
              have hc_col : c = col := congrArg Prod.snd hpeq
              subst p
              subst c
              rcases hqd with hqdeq | hqd'
              · have hq_r : q = r := congrArg Prod.fst hqdeq
                have hd_col : d = col := congrArg Prod.snd hqdeq
                rw [hq_r, hd_col]
                simp [fc_a, hr_col]
              · have hqd_info := hpiv_mem q d hqd'
                have hMrd : M r d = 0 := hcs_done r hr_mem d hqd_info.2.1 hqd_info.2.2
                have hrq : r ≠ q := hdisj r hr_mem q (by
                  apply List.mem_map.mpr
                  exact ⟨(q, d), hqd', rfl⟩)
                rw [fc_a d, hMrd]
                simp [hrq]
            · rcases hqd with hqdeq | hqd'
              · have hq_r : q = r := congrArg Prod.fst hqdeq
                have hd_col : d = col := congrArg Prod.snd hqdeq
                rw [hq_r, hd_col]
                have hp_in_map : p ∈ pivs.map Prod.fst := by
                  apply List.mem_map.mpr
                  exact ⟨(p, c), hpc', rfl⟩
                have hp_ne_r : p ≠ r := (hdisj r hr_mem p hp_in_map).symm
                have hp_in_sum : p ∈ cs ++ pivs.map Prod.fst := by
                  rw [List.mem_append]
                  exact Or.inr hp_in_map
                rw [hcol_target_zero p hp_in_sum hp_ne_r]
                simp [hp_ne_r]
              · have hp_in_map : p ∈ pivs.map Prod.fst := by
                  apply List.mem_map.mpr
                  exact ⟨(p, c), hpc', rfl⟩
                have hp_ne_r : p ≠ r := (hdisj r hr_mem p hp_in_map).symm
                have hqd_info := hpiv_mem q d hqd'
                have hMrd : M r d = 0 := hcs_done r hr_mem d hqd_info.2.1 hqd_info.2.2
                rw [hM1_of_ctrl0 p d hp_ne_r hMrd]
                exact hpiv p c q d hpc' hqd'
          have hpcols_nd' : (((r, col) :: pivs).map Prod.snd).Nodup := by
            simp only [List.map_cons]
            exact List.nodup_cons.mpr ⟨hcol_notin_pcols, hpcols_nd⟩
          have hcs_done' : ∀ t ∈ cs.erase r, ∀ c ∈ S, c ∉ rest → M1 t c = 0 := by
            intro t ht c hcS hcnot
            obtain ⟨ht_ne_r, ht_in_cs⟩ := (List.Nodup.mem_erase_iff hcs_nd).mp ht
            by_cases hceq : c = col
            · subst c
              have ht_in_sum : t ∈ cs ++ pivs.map Prod.fst := by
                rw [List.mem_append]
                exact Or.inl ht_in_cs
              exact hcol_target_zero t ht_in_sum ht_ne_r
            · have hnotcons : c ∉ col :: rest := by
                rw [List.mem_cons]
                rintro (h | h)
                · exact hceq h
                · exact hcnot h
              have hMtc := hcs_done t ht_in_cs c hcS hnotcons
              have hMrc := hcs_done r hr_mem c hcS hnotcons
              rw [hM1_of_ctrl0 t c ht_ne_r hMrc, hMtc]
          have hpiv_mem' : ∀ (p c : Fin n), (p, c) ∈ (r, col) :: pivs →
              p ∈ R ∧ c ∈ S ∧ c ∉ rest := by
            intro p c hpc
            rw [List.mem_cons] at hpc
            rcases hpc with hpeq | hpc'
            · have hp_r : p = r := congrArg Prod.fst hpeq
              have hc_col : c = col := congrArg Prod.snd hpeq
              subst p
              subst c
              exact ⟨hcs_R r hr_mem, hcolS, hcol_notin_rest⟩
            · have h := hpiv_mem p c hpc'
              refine ⟨h.1, h.2.1, ?_⟩
              intro hcr
              exact h.2.2 (by simp [hcr])
          have hcs_R' : ∀ t ∈ cs.erase r, t ∈ R := fun t ht =>
            hcs_R t (List.mem_of_mem_erase ht)
          have hR_cov' : ∀ t ∈ R,
              t ∈ cs.erase r ∨ t ∈ ((r, col) :: pivs).map Prod.fst ∨ (∀ c ∈ S, M1 t c = 0) := by
            intro t htR
            rcases hR_cov t htR with htc | htp | hz
            · by_cases htr : t = r
              · exact Or.inr (Or.inl (by simp [htr]))
              · exact Or.inl ((List.Nodup.mem_erase_iff hcs_nd).mpr ⟨htr, htc⟩)
            · exact Or.inr (Or.inl (by simp [htp]))
            · have hMtc0 : M t col = 0 := hz col hcolS
              have htr : t ≠ r := by
                intro h
                subst t
                exact z2_0_ne_1 (hMtc0.symm.trans hr_col)
              have htnot : t ∉ targets := by
                intro htt
                exact z2_1_ne_0 ((ht_info t htt).2.2.symm.trans hMtc0)
              refine Or.inr (Or.inr ?_)
              intro c hcS'
              exact (fc_b t htr (fun u hu hEq => by subst u; exact htnot hu) c).trans (hz c hcS')
          obtain ⟨pivs_f, ps', hd1, hd2, hd3, hd4, hd5, hd6⟩ :=
            ih (M := M1) (cs := cs.erase r) (pivs := (r, col) :: pivs)
              (hK := hK') (hcols_nd := hrest_nd) (hcols_S := hrest_S)
              (hnd := hnd') (hpiv := hpiv') (hpcols_nd := hpcols_nd')
              (hcs_done := hcs_done') (hpiv_mem := hpiv_mem')
              (hcs_R := hcs_R') (hR_cov := hR_cov')
          have hMfin : execPairs M (pairs1 ++ ps') = execPairs M1 ps' := by
            rw [execPairs_append, ← hM1]
          refine ⟨pivs_f, pairs1 ++ ps', ?_, ?_, hd3, hd4, ?_, ?_⟩
          · intro p c q d hpc hqd
            rw [hMfin]
            exact hd1 p c q d hpc hqd
          · intro t htR htp c hcS
            rw [hMfin]
            exact hd2 t htR htp c hcS
          · intro p hp
            rw [List.mem_append] at hp
            rcases hp with hpa | hpb
            · have hpa' : p ∈ targets.map (fun t => (r, t)) := by
                rw [← hpairs1]
                exact hpa
              rcases List.mem_map.mp hpa' with ⟨t, ht_t, hpeq⟩
              have hpeq' : p = (r, t) := hpeq.symm
              subst p
              have ht1 := ht_info t ht_t
              exact ⟨hcs_R r hr_mem, hcs_or_piv_R t (List.mem_append.mpr ht1.1)⟩
            · exact hd5 p hpb
          · rw [List.length_append, hpairs1, List.length_map, List.length_cons, Nat.add_mul,
              one_mul]
            omega


theorem fwdBlock_spec {n m : ℕ} (S R earlier : Finset (Fin n)) (M : BMat n)
    (hScard : S.card ≤ m)
    (hR0 : ∀ r ∈ R, ∀ c ∈ earlier, M r c = 0) :
    ∃ (pivs : List (Fin n × Fin n)) (ps : List (Fin n × Fin n)),
      (∀ p c q d : Fin n, (p, c) ∈ pivs → (q, d) ∈ pivs →
        execPairs M ps p d = if p = q then 1 else 0) ∧
      (∀ t ∈ R, t ∉ pivs.map Prod.fst → ∀ c ∈ S, execPairs M ps t c = 0) ∧
      ((pivs.map Prod.fst).Nodup ∧ (pivs.map Prod.snd).Nodup) ∧
      (∀ (p c : Fin n), (p, c) ∈ pivs → p ∈ R ∧ c ∈ S) ∧
      (∀ p ∈ ps, p.1 ∈ R ∧ p.2 ∈ R) ∧
      (∀ r ∈ R, ∀ c ∈ earlier, execPairs M ps r c = 0) ∧
      ps.length ≤ n + m * 2^m := by
  obtain ⟨kept', psA, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8⟩ :=
    stepA_spec S R.toList [] M (by simpa using Finset.nodup_toList R)
      (by intro r₁ hr1; simp at hr1)
  have hkeptR : ∀ x ∈ kept', x ∈ R := by
    intro x hx
    rcases ha2 x hx with h | h
    · simp at h
    · simpa using h
  have hpsA_Rlist : ∀ p ∈ psA, p.1 ∈ R.toList ∧ p.2 ∈ R.toList := by
    intro p hp
    simpa using ha4 p hp
  have hkept_len : kept'.length ≤ 2 ^ m := by
    have hinj : Function.Injective
        (fun x : ↥kept'.toFinset => (fun c : ↥S => M x.val c.val)) := by
      intro x y hxy
      have hx' : x.val ∈ kept' := List.mem_toFinset.mp x.property
      have hy' : y.val ∈ kept' := List.mem_toFinset.mp y.property
      apply Subtype.ext
      apply ha8 x.val hx' y.val hy'
      intro c hc
      have h : M x.val c = M y.val c := congrFun hxy (⟨c, hc⟩ : ↥S)
      exact h
    have hc_le := Fintype.card_le_of_injective _ hinj
    have hcard1 : Fintype.card (↥kept'.toFinset) = kept'.length := by
      rw [Fintype.card_coe, List.toFinset_card_of_nodup ha3]
    have hcard2 : Fintype.card (↥S → ZMod 2) = 2 ^ S.card := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_coe]
    rw [hcard1, hcard2] at hc_le
    exact hc_le.trans (Nat.pow_le_pow_right (by decide : (2 : ℕ) > 0) hScard)
  set MA := execPairs M psA with hMA
  have hK : kept'.length + (([] : List (Fin n × Fin n)).map Prod.fst).length = kept'.length := by
    simp
  have hg_nd : (kept' ++ (([] : List (Fin n × Fin n)).map Prod.fst)).Nodup := by
    simpa using ha3
  have hg_piv : ∀ p c q d : Fin n, (p, c) ∈ ([] : List (Fin n × Fin n)) →
      (q, d) ∈ ([] : List (Fin n × Fin n)) → MA p d = if p = q then 1 else 0 := by
    intro p c q d hpc
    simp at hpc
  have hg_done : ∀ t ∈ kept', ∀ c ∈ S, c ∉ S.toList → MA t c = 0 := by
    intro t ht c hcS hcnot
    exact absurd (by simpa using hcS) hcnot
  have hg_pivm : ∀ (p c : Fin n), (p, c) ∈ ([] : List (Fin n × Fin n)) →
      p ∈ R ∧ c ∈ S ∧ c ∉ S.toList := by
    intro p c hpc
    simp at hpc
  have hg_cov : ∀ t ∈ R, t ∈ kept' ∨
      t ∈ (([] : List (Fin n × Fin n)).map Prod.fst) ∨ (∀ c ∈ S, MA t c = 0) := by
    intro t ht
    by_cases htk : t ∈ kept'
    · exact Or.inl htk
    · refine Or.inr (Or.inr ?_)
      obtain ⟨k, hk, hrow, hpat⟩ := ha6 t (by simpa using ht) htk
      intro c hc
      have h1 : MA t c = M t c + M k c := hrow c
      rw [h1, hpat c hc, z2_add_self]
  obtain ⟨pivs_f, psB, hd1, hd2, hd3, hd4, hd5, hd6⟩ :=
    gaussB_spec S R kept'.length S.toList MA kept' []
      hK (Finset.nodup_toList S) (by intro c hc; simpa using hc)
      hg_nd hg_piv (by simp) hg_done hg_pivm hkeptR hg_cov
  have hMtot : execPairs M (psA ++ psB) = execPairs MA psB := by
    rw [execPairs_append, ← hMA]
  refine ⟨pivs_f, psA ++ psB, ?_, ?_, hd3, hd4, ?_, ?_, ?_⟩
  · intro p c q d hpc hqd
    rw [hMtot]
    exact hd1 p c q d hpc hqd
  · intro t ht htp c hcS
    rw [hMtot]
    exact hd2 t ht htp c hcS
  · intro p hp
    rw [List.mem_append] at hp
    rcases hp with h1 | h2
    · have h := ha4 p h1
      have hp1 : p.1 ∈ R := by
        rcases h.1 with h0 | h1'
        · simp at h0
        · simpa using h1'
      exact ⟨hp1, by simpa using h.2⟩
    · exact hd5 p h2
  · intro r hr c hc
    have hMA_zero : ∀ x ∈ R.toList, MA x c = 0 := by
      intro x hx
      exact execPairs_zero_col M psA R.toList hpsA_Rlist c
        (fun x hx' => hR0 x (by simpa using hx') c hc) x hx
    have hzB := execPairs_zero_col MA psB R.toList
      (by
        intro p hp
        have h := hd5 p hp
        exact ⟨by simpa using h.1, by simpa using h.2⟩)
      c hMA_zero r (by simpa using hr)
    rw [hMtot]
    exact hzB
  · have hpsA_len : psA.length ≤ n := by
      have h1 := ha7
      rw [Finset.length_toList] at h1
      have hRn : R.card ≤ n := by
        simpa using Finset.card_le_card (Finset.subset_univ R)
      omega
    have hpsB_len : psB.length ≤ m * 2 ^ m := by
      have hlen := hd6
      rw [Finset.length_toList] at hlen
      exact hlen.trans (Nat.mul_le_mul hScard hkept_len)
    rw [List.length_append]
    omega


def colsBefore (n b m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun c : Fin n => c.val < b * m)

theorem mem_colsBefore (n b m : ℕ) (c : Fin n) :
    c ∈ colsBefore n b m ↔ c.val < b * m := by
  simp [colsBefore]

theorem fwdLoop_spec {n m : ℕ} (b k : ℕ) (R : Finset (Fin n)) (M : BMat n)
    (hR0 : ∀ r ∈ R, ∀ c ∈ colsBefore n b m, M r c = 0) :
    ∃ (ps : List (Fin n × Fin n)) (pivsF : ℕ → List (Fin n × Fin n)),
      ps.length ≤ k * (n + m * 2^m) ∧
      (∀ j, b ≤ j → j < b + k →
        ((pivsF j |>.map Prod.fst).Nodup ∧ (pivsF j |>.map Prod.snd).Nodup) ∧
        (∀ (p c : Fin n), (p, c) ∈ pivsF j → p ∈ R ∧ c ∈ blk n m j) ∧
        (∀ (p c : Fin n), (p, c) ∈ pivsF j → ∀ c' : Fin n, c'.val < j*m → execPairs M ps p c' = 0) ∧
        (∀ (p c q d : Fin n), (p, c) ∈ pivsF j → (q, d) ∈ pivsF j →
          execPairs M ps p d = if p = q then 1 else 0)) ∧
      (∀ t ∈ R, (∀ j, b ≤ j → j < b + k → t ∉ (pivsF j).map Prod.fst) →
        ∀ c ∈ colsBefore n (b + k) m, execPairs M ps t c = 0) ∧
      (∀ t, t ∉ R → ∀ c : Fin n, execPairs M ps t c = M t c) := by
  induction k generalizing b R M with
  | zero =>
      refine ⟨[], fun _ => [], by simp, ?_, ?_, ?_⟩
      · intro j hj1 hj2
        exact absurd hj2 (by omega)
      · intro t ht hnot c hc
        have hc' : c.val < b * m := by
          rw [mem_colsBefore] at hc
          simpa using hc
        exact hR0 t ht c (by rw [mem_colsBefore]; exact hc')
      · intro t ht c
        rfl
  | succ k ih =>
      obtain ⟨pivs_b, ps_b, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ :=
        fwdBlock_spec (blk n m b) R (colsBefore n b m) M (card_blk_le n m b) hR0
      set M_b1 := execPairs M ps_b with hM_b1
      set R' := R \ (pivs_b.map Prod.fst).toFinset with hR'def
      have hR'_sub : ∀ t ∈ R', t ∈ R := by
        intro t ht
        rw [hR'def] at ht
        exact (Finset.mem_sdiff.mp ht).1
      have hR'_notpiv : ∀ t ∈ R', t ∉ pivs_b.map Prod.fst := by
        intro t ht hmem
        rw [hR'def] at ht
        exact (Finset.mem_sdiff.mp ht).2 (by simpa using hmem)
      have hp_not_R' : ∀ (p c : Fin n), (p, c) ∈ pivs_b → p ∉ R' := by
        intro p c hpc hp'
        have hnot := hR'_notpiv p hp'
        apply hnot
        exact List.mem_map.mpr ⟨(p, c), hpc, rfl⟩
      have hR0' : ∀ r ∈ R', ∀ c ∈ colsBefore n (b + 1) m, M_b1 r c = 0 := by
        intro r hr c hc
        rw [mem_colsBefore] at hc
        by_cases hc1 : c.val < b * m
        · have h0 := hb6 r (hR'_sub r hr) c (by rw [mem_colsBefore]; exact hc1)
          exact h0
        · have hcb : c ∈ blk n m b := by
            rw [mem_blk]
            rw [mul_succ_eq] at hc
            omega
          have h0 := hb2 r (hR'_sub r hr) (hR'_notpiv r hr) c hcb
          exact h0
      obtain ⟨ps_rest, pivsF_rest, ih_len, ih_blk, ih_left, ih_out⟩ :=
        ih (b := b + 1) (R := R') (M := M_b1) (hR0 := hR0')
      set pivsF := fun j => if j = b then pivs_b else pivsF_rest j with hpivsF
      have hPF_self : pivsF b = pivs_b := by
        rw [hpivsF]
        exact ite_eq_left rfl
      have hPF_ne : ∀ j, j ≠ b → pivsF j = pivsF_rest j := by
        intro j hjb
        rw [hpivsF]
        show (if j = b then pivs_b else pivsF_rest j) = pivsF_rest j
        exact ite_eq_right hjb
      have hMtot : execPairs M (ps_b ++ ps_rest) = execPairs M_b1 ps_rest := by
        rw [execPairs_append, ← hM_b1]
      refine ⟨ps_b ++ ps_rest, pivsF, ?_, ?_, ?_, ?_⟩
      · rw [List.length_append]
        have he : (k + 1) * (n + m * 2^m) = (n + m * 2^m) + k * (n + m * 2^m) := by ring
        rw [he]
        omega
      · intro j hj1 hj2
        by_cases hjb : j = b
        · subst j
          rw [hPF_self, hMtot]
          refine ⟨hb3, hb4, ?_, ?_⟩
          · intro p c hpc c' hc'
            rw [ih_out p (hp_not_R' p c hpc) c']
            exact hb6 p (hb4 p c hpc).1 c' (by rw [mem_colsBefore]; exact hc')
          · intro p c q d hpc hqd
            rw [ih_out p (hp_not_R' p c hpc) d]
            exact hb1 p c q d hpc hqd
        · rw [hPF_ne j hjb, hMtot]
          obtain ⟨hN, hM2, hM3, hM4⟩ := ih_blk j (by omega) (by omega)
          refine ⟨hN, ?_, hM3, hM4⟩
          intro p c hpc
          have h := hM2 p c hpc
          exact ⟨hR'_sub p h.1, h.2⟩
      · intro t ht hnot c hc
        have ht_notpiv_b : t ∉ pivs_b.map Prod.fst := by
          intro hmem
          have hpb := hnot b (Nat.le_refl b) (by omega)
          rw [hPF_self] at hpb
          exact hpb hmem
        have htR' : t ∈ R' := by
          rw [hR'def]
          exact Finset.mem_sdiff.mpr ⟨ht, by simpa using ht_notpiv_b⟩
        have hcond : ∀ j', b + 1 ≤ j' → j' < (b + 1) + k →
            t ∉ (pivsF_rest j').map Prod.fst := by
          intro j' hj1' hj2'
          have hjn := hnot j' (by omega) (by omega)
          have hjb' : j' ≠ b := by omega
          rw [hPF_ne j' hjb'] at hjn
          exact hjn
        have hc' : c ∈ colsBefore n ((b + 1) + k) m := by
          rw [mem_colsBefore] at hc ⊢
          have he : (b + 1) + k = b + (k + 1) := by omega
          rw [he]
          exact hc
        rw [hMtot]
        exact ih_left t htR' hcond c hc'
      · intro t htR c
        have htR' : t ∉ R' := fun h => htR (hR'_sub t h)
        have hout_b : execPairs M ps_b t c = M t c :=
          execPairs_outside M ps_b R.toList
            (by intro p hp; simpa using (hb5 p hp).2) t
            (by intro h; exact htR (by simpa using h)) c
        rw [hMtot, ih_out t htR' c]
        exact hout_b


theorem mem_pair_of_nodup_map {α β : Type} (f : α → β) (l : List α) (x y : α)
    (hnd : (l.map f).Nodup) (hx : x ∈ l) (hy : y ∈ l) (hfeq : f x = f y) : x = y := by
  induction l generalizing x y with
  | nil => simp at hx
  | cons a l ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rw [List.mem_cons] at hx hy
      rcases hx with hxa | hxl
      · rcases hy with hya | hyl
        · exact hxa.trans hya.symm
        · exfalso
          apply hnd.1
          apply List.mem_map.mpr
          refine ⟨y, hyl, ?_⟩
          rw [← hfeq, hxa]
      · rcases hy with hya | hyl
        · exfalso
          apply hnd.1
          apply List.mem_map.mpr
          refine ⟨x, hxl, ?_⟩
          rw [hfeq, hya]
        · exact ih (x := x) (y := y) (hnd := hnd.2) (hx := hxl) (hy := hyl) (hfeq := hfeq)

def pivQ {n : ℕ} (l : List (Fin n × Fin n)) : Finset (Fin n) :=
  (l.map Prod.fst).toFinset

theorem mem_pivQ {n : ℕ} (l : List (Fin n × Fin n)) (t : Fin n) :
    t ∈ pivQ l ↔ t ∈ l.map Prod.fst := by
  simp [pivQ]

theorem mem_pivQ_pair {n : ℕ} (l : List (Fin n × Fin n)) (t : Fin n) :
    t ∈ pivQ l ↔ ∃ c, (t, c) ∈ l := by
  simp only [pivQ, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨p, c⟩, hmem, hpt⟩
    have hp : p = t := hpt
    subst p
    exact ⟨c, hmem⟩
  · rintro ⟨c, hc⟩
    exact ⟨(t, c), hc, rfl⟩

theorem mem_snd_toFinset {n : ℕ} (l : List (Fin n × Fin n)) (s : Fin n) :
    s ∈ (l.map Prod.snd).toFinset ↔ ∃ p, (p, s) ∈ l := by
  simp only [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨p, c⟩, hmem, hcs⟩
    have hc : c = s := hcs
    subst c
    exact ⟨p, hmem⟩
  · rintro ⟨p, hp⟩
    exact ⟨(p, s), hp, rfl⟩

theorem blk_val_ne {a j₁ j₂ m : ℕ} (h1 : j₁ * m ≤ a ∧ a < j₁ * m + m)
    (h2 : j₂ * m ≤ a ∧ a < j₂ * m + m) (hne : j₁ ≠ j₂) : False := by
  by_cases hlt : j₁ < j₂
  · have hmul : (j₁ + 1) * m ≤ j₂ * m := Nat.mul_le_mul (by omega) (Nat.le_refl m)
    rw [mul_succ_eq] at hmul
    omega
  · have hgt : j₂ < j₁ := by omega
    have hmul : (j₂ + 1) * m ≤ j₁ * m := Nat.mul_le_mul (by omega) (Nat.le_refl m)
    rw [mul_succ_eq] at hmul
    omega

theorem forward_rowOf_spec {n m q : ℕ} (hm : 0 < m) (hqm : n ≤ q * m)
    (A : BMat n) (hA : ∃ W : BMat n, A * W = 1) :
    ∃ (ps : List (Fin n × Fin n)) (rowOf : ℕ → Fin n → Fin n) (Q : ℕ → Finset (Fin n)),
      ps.length ≤ q * (n + m * 2^m) ∧
      (∀ j₁ j₂ t, j₁ < q → j₂ < q → t ∈ Q j₁ → t ∈ Q j₂ → j₁ = j₂) ∧
      (∀ t : Fin n, ∃ j, j < q ∧ t ∈ Q j) ∧
      (∀ j, j < q → ∀ s ∈ blk n m j, rowOf j s ∈ Q j) ∧
      (∀ j, j < q → ∀ i ∈ Q j, ∃ s ∈ blk n m j, rowOf j s = i) ∧
      (∀ j, j < q → ∀ s ∈ blk n m j, ∀ c : Fin n, c.val < j*m → execPairs A ps (rowOf j s) c = 0) ∧
      (∀ j, j < q → ∀ s ∈ blk n m j, ∀ s' ∈ blk n m j,
        execPairs A ps (rowOf j s) s' = if s' = s then 1 else 0) ∧
      (∀ j, j < q → ∀ s₁ s₂, s₁ ∈ blk n m j → s₂ ∈ blk n m j →
        rowOf j s₁ = rowOf j s₂ → s₁ = s₂) := by
  have hR0_init : ∀ r ∈ (Finset.univ : Finset (Fin n)),
      ∀ c ∈ colsBefore n 0 m, A r c = 0 := by
    intro r hr c hc
    rw [mem_colsBefore] at hc
    simp at hc
  obtain ⟨ps, pivsF, hlen, hblkF, hleftF, houtF⟩ :=
    fwdLoop_spec (n := n) (m := m) 0 q (Finset.univ : Finset (Fin n)) A hR0_init
  simp only [Nat.zero_add] at hblkF hleftF
  have hB_N : ∀ j, j < q →
      (pivsF j |>.map Prod.fst).Nodup ∧ (pivsF j |>.map Prod.snd).Nodup := by
    intro j hj
    exact (hblkF j (by omega) (by omega)).1
  have hB_P : ∀ j, j < q → ∀ (p c : Fin n), (p, c) ∈ pivsF j → c ∈ blk n m j := by
    intro j hj p c hpc
    exact ((hblkF j (by omega) (by omega)).2.1 p c hpc).2
  have hB_Z : ∀ j, j < q → ∀ (p c : Fin n), (p, c) ∈ pivsF j →
      ∀ c' : Fin n, c'.val < j*m → execPairs A ps p c' = 0 := by
    intro j hj p c hpc c' hc'
    exact (hblkF j (by omega) (by omega)).2.2.1 p c hpc c' hc'
  have hB_E : ∀ j, j < q → ∀ (p c q' d : Fin n), (p, c) ∈ pivsF j → (q', d) ∈ pivsF j →
      execPairs A ps p d = if p = q' then 1 else 0 := by
    intro j hj p c q' d hpc hqd
    exact (hblkF j (by omega) (by omega)).2.2.2 p c q' d hpc hqd
  have hcontra : ∀ {j₁ j₂ : ℕ} {t : Fin n}, j₂ < q → j₁ < j₂ →
      t ∈ pivQ (pivsF j₁) → t ∈ pivQ (pivsF j₂) → False := by
    intro j₁ j₂ t hj₂ hlt hq1 hq2
    obtain ⟨c₁, hc₁⟩ := (mem_pivQ_pair _ _).mp hq1
    obtain ⟨c₂, hc₂⟩ := (mem_pivQ_pair _ _).mp hq2
    have hc₁b := hB_P j₁ (by omega) t c₁ hc₁
    have h1b := (mem_blk n m j₁ c₁).mp hc₁b
    have hmul : (j₁ + 1) * m ≤ j₂ * m := Nat.mul_le_mul (by omega : j₁ + 1 ≤ j₂) (Nat.le_refl m)
    rw [mul_succ_eq] at hmul
    have hc_lt : c₁.val < j₂ * m := by omega
    have h0 := hB_Z j₂ hj₂ t c₂ hc₂ c₁ hc_lt
    have h1 : execPairs A ps t c₁ = 1 := by
      have h := hB_E j₁ (by omega) t c₁ t c₁ hc₁ hc₁
      simpa using h
    exact z2_0_ne_1 (h0.symm.trans h1)
  have hQdisj : ∀ j₁ j₂ t, j₁ < q → j₂ < q →
      t ∈ pivQ (pivsF j₁) → t ∈ pivQ (pivsF j₂) → j₁ = j₂ := by
    intro j₁ j₂ t hj₁ hj₂ h1 h2
    by_cases h1lt : j₁ < j₂
    · exact False.elim (@hcontra j₁ j₂ t hj₂ h1lt h1 h2)
    · by_cases h2lt : j₂ < j₁
      · exact False.elim (@hcontra j₂ j₁ t hj₁ h2lt h2 h1)
      · have h2le : j₁ ≤ j₂ := Nat.le_of_not_lt h2lt
        have h1le : j₂ ≤ j₁ := Nat.le_of_not_lt h1lt
        omega
  obtain ⟨Ai, hAi⟩ := hA
  set C := circuitParity (toGates ps) with hC
  set D := circuitParity (toGates ps).reverse with hD
  have hCD : C * D = 1 := by
    rw [hC, hD]
    have h := circuitParity_rev_mul (toGates ps).reverse
    rw [List.reverse_reverse] at h
    exact h
  have hMW : execPairs A ps * (Ai * D) = 1 := by
    rw [execPairs_eq_circuit, ← hC]
    calc
      (C * A) * (Ai * D) = ((C * A) * Ai) * D := (Matrix.mul_assoc _ _ _).symm
      _ = (C * (A * Ai)) * D := by rw [Matrix.mul_assoc C A Ai]
      _ = (C * 1) * D := by rw [hAi]
      _ = C * D := by rw [Matrix.mul_one]
      _ = 1 := hCD
  have hno_zero_row : ∀ t : Fin n, ¬ (∀ c : Fin n, execPairs A ps t c = 0) := by
    intro t hz
    have h1 : (execPairs A ps * (Ai * D)) t t = 1 := by
      rw [hMW, Matrix.one_apply]
      simp
    have h0 : (execPairs A ps * (Ai * D)) t t = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k hk
      rw [hz k, zero_mul]
    rw [h0] at h1
    exact z2_0_ne_1 h1
  have hQcov : ∀ t : Fin n, ∃ j, j < q ∧ t ∈ pivQ (pivsF j) := by
    intro t
    by_contra h
    simp only [not_exists, not_and] at h
    apply hno_zero_row t
    intro c
    have hleft := hleftF t (Finset.mem_univ t) (by
      intro j hj0 hjq hmem
      exact h j hjq ((mem_pivQ (pivsF j) t).mpr hmem)) c (by
      rw [mem_colsBefore]
      have hc := c.isLt
      omega)
    exact hleft
  have hQpd : ((Finset.range q : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun j => pivQ (pivsF j)) := by
    intro j₁ hj₁ j₂ hj₂ hne
    apply Finset.disjoint_left.mpr
    intro a ha1 ha2
    exact hne (hQdisj j₁ j₂ a (by simpa using hj₁) (by simpa using hj₂) ha1 ha2)
  have hQbiu : (Finset.range q).biUnion (fun j => pivQ (pivsF j)) = Finset.univ := by
    ext x
    constructor
    · intro _
      exact Finset.mem_univ x
    · intro _
      obtain ⟨j, hj, hx⟩ := hQcov x
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, hx⟩
  have hsumQ : ∑ j ∈ Finset.range q, (pivQ (pivsF j)).card = n := by
    have hcb := Finset.card_biUnion hQpd
    rw [hQbiu] at hcb
    have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
    rw [hcard] at hcb
    exact hcb.symm
  have hBpd : ((Finset.range q : Finset ℕ) : Set ℕ).PairwiseDisjoint (blk n m) := by
    intro j₁ hj₁ j₂ hj₂ hne
    apply Finset.disjoint_left.mpr
    intro a ha1 ha2
    exact blk_val_ne ((mem_blk n m j₁ a).mp ha1) ((mem_blk n m j₂ a).mp ha2) hne
  have hBcov : ∀ x : Fin n, ∃ j, j < q ∧ x ∈ blk n m j := by
    intro x
    refine ⟨x.val / m, ?_, ?_⟩
    · exact (Nat.div_lt_iff_lt_mul hm).mpr (by have hx := x.isLt; omega)
    · rw [mem_blk]
      have h1 : (x.val / m) * m + x.val % m = x.val := Nat.div_add_mod' x.val m
      have h2 : x.val % m < m := Nat.mod_lt x.val hm
      omega
  have hBbiu : (Finset.range q).biUnion (blk n m) = Finset.univ := by
    ext x
    constructor
    · intro _
      exact Finset.mem_univ x
    · intro _
      obtain ⟨j, hj, hx⟩ := hBcov x
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, hx⟩
  have hsumB : ∑ j ∈ Finset.range q, (blk n m j).card = n := by
    have hcb := Finset.card_biUnion hBpd
    rw [hBbiu] at hcb
    have hcard : (Finset.univ : Finset (Fin n)).card = n := by simp
    rw [hcard] at hcb
    exact hcb.symm
  have hSsub : ∀ j, j < q → ((pivsF j).map Prod.snd).toFinset ⊆ blk n m j := by
    intro j hj s hs
    obtain ⟨p, hp⟩ := (mem_snd_toFinset _ _).mp hs
    exact hB_P j hj p s hp
  have hScard : ∀ j, j < q →
      ((pivsF j).map Prod.snd).toFinset.card = (pivQ (pivsF j)).card := by
    intro j hj
    obtain ⟨hN1, hN2⟩ := hB_N j hj
    show ((pivsF j).map Prod.snd).toFinset.card =
      ((pivsF j).map Prod.fst).toFinset.card
    rw [List.toFinset_card_of_nodup hN2, List.toFinset_card_of_nodup hN1,
      List.length_map, List.length_map]
  have hQeqB : ∀ j, j < q → (pivQ (pivsF j)).card = (blk n m j).card := by
    intro j hj
    by_contra hne
    have hle : ∀ k ∈ Finset.range q, (pivQ (pivsF k)).card ≤ (blk n m k).card := by
      intro k hk
      have hk' : k < q := Finset.mem_range.mp hk
      have h1 := Finset.card_le_card (hSsub k hk')
      have h2 := hScard k hk'
      omega
    have hjle := hle j (Finset.mem_range.mpr hj)
    have hlt : (pivQ (pivsF j)).card < (blk n m j).card := by omega
    have hsumlt := Finset.sum_lt_sum hle ⟨j, Finset.mem_range.mpr hj, hlt⟩
    rw [hsumQ, hsumB] at hsumlt
    omega
  have hSpiv_eq : ∀ j, j < q →
      ((pivsF j).map Prod.snd).toFinset = blk n m j := by
    intro j hj
    have h1 := hQeqB j hj
    have h2 := hScard j hj
    exact Finset.eq_of_subset_of_card_le (hSsub j hj) (by omega)
  have hex : ∀ (j : ℕ) (s : Fin n), j < q → s ∈ blk n m j → ∃ p, (p, s) ∈ pivsF j := by
    intro j s hj hs
    have hsm : s ∈ ((pivsF j).map Prod.snd).toFinset := by
      rw [hSpiv_eq j hj]
      exact hs
    exact (mem_snd_toFinset _ _).mp hsm
  have hGood : ∀ (j : ℕ) (s : Fin n), ∃ p : Fin n,
      (j < q → s ∈ blk n m j → (p, s) ∈ pivsF j) := by
    intro j s
    by_cases hj : j < q
    · by_cases hs : s ∈ blk n m j
      · obtain ⟨p, hp⟩ := hex j s hj hs
        exact ⟨p, fun _ _ => hp⟩
      · exact ⟨s, fun _ hs' => absurd hs' hs⟩
    · exact ⟨s, fun hj' _ => absurd hj' hj⟩
  set rowOf : ℕ → Fin n → Fin n := fun j s => Classical.choose (hGood j s) with hrowdef
  have hrowOf_pair : ∀ (j : ℕ) (s : Fin n), j < q → s ∈ blk n m j →
      (rowOf j s, s) ∈ pivsF j := by
    intro j s hj hs
    exact Classical.choose_spec (hGood j s) hj hs
  have hrowInj : ∀ j, j < q → ∀ s₁ s₂, s₁ ∈ blk n m j → s₂ ∈ blk n m j →
      rowOf j s₁ = rowOf j s₂ → s₁ = s₂ := by
    intro j hj s₁ s₂ hs₁ hs₂ heq
    have h1p := hrowOf_pair j s₁ hj hs₁
    have h2p := hrowOf_pair j s₂ hj hs₂
    have hp_eq := mem_pair_of_nodup_map Prod.fst (pivsF j)
      (rowOf j s₁, s₁) (rowOf j s₂, s₂) (hB_N j hj).1 h1p h2p heq
    exact congrArg Prod.snd hp_eq
  refine ⟨ps, rowOf, fun j => pivQ (pivsF j), hlen, hQdisj, hQcov, ?_, ?_, ?_, ?_, hrowInj⟩
  · intro j hj s hs
    exact (mem_pivQ_pair (pivsF j) (rowOf j s)).mpr ⟨s, hrowOf_pair j s hj hs⟩
  · intro j hj i hi
    obtain ⟨s₀, hs₀⟩ := (mem_pivQ_pair (pivsF j) i).mp hi
    have hs₀b := hB_P j hj i s₀ hs₀
    have hrp := hrowOf_pair j s₀ hj hs₀b
    have heq := mem_pair_of_nodup_map Prod.snd (pivsF j) (i, s₀) (rowOf j s₀, s₀)
      (hB_N j hj).2 hs₀ hrp rfl
    have hi_eq : i = rowOf j s₀ := congrArg Prod.fst heq
    exact ⟨s₀, hs₀b, hi_eq.symm⟩
  · intro j hj s hs c hc
    exact hB_Z j hj (rowOf j s) s (hrowOf_pair j s hj hs) c hc
  · intro j hj s hs s' hs'
    have hbase := hB_E j hj (rowOf j s) s (rowOf j s') s'
      (hrowOf_pair j s hj hs) (hrowOf_pair j s' hj hs')
    rw [hbase]
    by_cases hss : s' = s
    · have h1 : rowOf j s = rowOf j s' := by rw [hss]
      simp [h1, hss]
    · have h1 : rowOf j s ≠ rowOf j s' := by
        intro he
        exact hss (hrowInj j hj s s' hs hs' he).symm
      simp [h1, hss]



theorem list_sum_map_eq_zero {α : Type} (f : α → ZMod 2) (l : List α) :
    (∀ x ∈ l, f x = 0) → (l.map f).sum = 0 := by
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
      intro h
      have ha : f a = 0 := h a (by simp)
      have hl : ∀ x ∈ l, f x = 0 := fun x hx => h x (by simp [hx])
      simp only [List.map_cons, List.sum_cons, ha, ih hl, add_zero]

def tsFilter {n : ℕ} (Bset Tset : Finset (Fin n)) (M : BMat n)
    (v : ↥Bset → ZMod 2) : Finset (Fin n) :=
  Tset.filter (fun t => ∀ s : ↥Bset, M t s.val = v s)

theorem mem_tsFilter {n : ℕ} {Bset Tset : Finset (Fin n)} {M : BMat n}
    {v : ↥Bset → ZMod 2} {t : Fin n} :
    t ∈ tsFilter Bset Tset M v ↔ t ∈ Tset ∧ ∀ s : ↥Bset, M t s.val = v s := by
  simp [tsFilter]

theorem list_sum_card_filter_le {n : ℕ} (Bset Tset : Finset (Fin n)) (M₀ : BMat n)
    (pats : List (↥Bset → ZMod 2)) (hpats : pats.Nodup) :
    (pats.map (fun v => (tsFilter Bset Tset M₀ v).card)).sum ≤ Tset.card := by
  have hpd : (pats.toFinset : Set (↥Bset → ZMod 2)).PairwiseDisjoint
      (fun v => tsFilter Bset Tset M₀ v) := by
    intro v₁ _ v₂ _ hne
    apply Finset.disjoint_left.mpr
    intro t ht1 ht2
    have h1 := (mem_tsFilter.mp ht1).2
    have h2 := (mem_tsFilter.mp ht2).2
    have hv_eq : v₁ = v₂ := funext (fun s => (h1 s).symm.trans (h2 s))
    exact hne hv_eq
  have hsub : pats.toFinset.biUnion (fun v => tsFilter Bset Tset M₀ v) ⊆ Tset := by
    intro t ht
    obtain ⟨v, _, htv⟩ := Finset.mem_biUnion.mp ht
    exact (mem_tsFilter.mp htv).1
  calc
    (pats.map (fun v => (tsFilter Bset Tset M₀ v).card)).sum =
        ∑ v ∈ pats.toFinset, (tsFilter Bset Tset M₀ v).card := by
      rw [List.sum_toFinset (fun v => (tsFilter Bset Tset M₀ v).card) hpats]
    _ = (pats.toFinset.biUnion (fun v => tsFilter Bset Tset M₀ v)).card :=
      (Finset.card_biUnion hpd).symm
    _ ≤ Tset.card := Finset.card_le_card hsub

theorem clearColsAux_spec {n m j : ℕ} (rowOf : Fin n → Fin n) (r : Fin n)
    (Tset Qset : Finset (Fin n)) (M₀ : BMat n)
    (pats : List (↥(blk n m j) → ZMod 2)) (M : BMat n)
    (hr_T : r ∉ Tset) (hr_Q : r ∉ Qset)
    (hTQ : ∀ t ∈ Tset, t ∉ Qset)
    (hrowQ : ∀ s ∈ blk n m j, rowOf s ∈ Qset)
    (hrowInj : ∀ s₁ s₂, s₁ ∈ blk n m j → s₂ ∈ blk n m j → rowOf s₁ = rowOf s₂ → s₁ = s₂)
    (hpats : pats.Nodup)
    (hr0 : ∀ c : Fin n, c.val < j*m + m → M r c = 0)
    (hrowOf : ∀ s s' : Fin n, s ∈ blk n m j → s' ∈ blk n m j →
      M (rowOf s) s' = if s' = s then 1 else 0)
    (hrowPre : ∀ s ∈ blk n m j, ∀ c : Fin n, c.val < j*m → M (rowOf s) c = 0)
    (hE4 : ∀ t ∈ Tset, (∀ c ∈ blk n m j, M t c = 0) ∨
      (∃ v ∈ pats, t ∈ tsFilter (blk n m j) Tset M₀ v))
    (hE5 : ∀ t ∈ Tset, ∀ v ∈ pats, t ∈ tsFilter (blk n m j) Tset M₀ v →
      ∀ s : ↥(blk n m j), M t s.val = v s) :
    ∃ ps : List (Fin n × Fin n),
      (∀ t ∈ Tset, ∀ c ∈ blk n m j, execPairs M ps t c = 0) ∧
      (∀ i : Fin n, i ≠ r → i ∉ Tset → ∀ c : Fin n, execPairs M ps i c = M i c) ∧
      (∀ c : Fin n, execPairs M ps r c = M r c) ∧
      (∀ i : Fin n, ∀ c : Fin n, c.val < j*m → execPairs M ps i c = M i c) ∧
      ps.length ≤ 2*m*pats.length +
        (pats.map (fun v => (tsFilter (blk n m j) Tset M₀ v).card)).sum := by
  induction pats generalizing M with
  | nil =>
      refine ⟨[], ?_, ?_, ?_, ?_, by simp⟩
      · intro t htT c hc
        rcases hE4 t htT with hz | hex
        · exact hz c hc
        · simp at hex
      · intro i hir hiT c'
        rfl
      · intro c'
        rfl
      · intro i c hc
        rfl
  | cons v rest ih =>
      obtain ⟨hv_not_rest, hrest_nd⟩ := List.nodup_cons.mp hpats
      set svSub := (Finset.univ : Finset ↥(blk n m j)).filter (fun s => v s = 1) with hsvSub
      set csSet := svSub.image (fun s : ↥(blk n m j) => rowOf s.val) with hcsSet
      set tsSet := tsFilter (blk n m j) Tset M₀ v with htsSet
      set csList := csSet.toList with hcsList
      set tsList := tsSet.toList with htsList
      have hmem_sv : ∀ s : ↥(blk n m j), s ∈ svSub ↔ v s = 1 := by
        intro s
        rw [hsvSub]
        simp
      have hmem_cs : ∀ c, c ∈ csSet ↔ ∃ s : ↥(blk n m j), v s = 1 ∧ rowOf s.val = c := by
        intro c
        constructor
        · intro hc
          have hc' : c ∈ svSub.image (fun s : ↥(blk n m j) => rowOf s.val) := by
            rw [← hcsSet]
            exact hc
          obtain ⟨s, hs, hsc⟩ := Finset.mem_image.mp hc'
          have hsc' : rowOf s.val = c := hsc
          exact ⟨s, (hmem_sv s).mp hs, hsc'⟩
        · rintro ⟨s, hs1, hsc⟩
          rw [hcsSet]
          exact Finset.mem_image.mpr ⟨s, (hmem_sv s).mpr hs1, hsc⟩
      have hmem_ts : ∀ t, t ∈ tsSet ↔
          t ∈ Tset ∧ ∀ s : ↥(blk n m j), M₀ t s.val = v s := by
        intro t
        rw [htsSet]
        exact mem_tsFilter
      have hmem_csList : ∀ c, c ∈ csList ↔ c ∈ csSet := by
        intro c
        rw [hcsList]
        simp
      have hmem_tsList : ∀ t, t ∈ tsList ↔ t ∈ tsSet := by
        intro t
        rw [htsList]
        simp
      have hcs_sub_Q : ∀ c ∈ csSet, c ∈ Qset := by
        intro c hc
        obtain ⟨s, _, hsc⟩ := (hmem_cs c).mp hc
        rw [← hsc]
        exact hrowQ s.val s.property
      have hcsList_sub_Q : ∀ c ∈ csList, c ∈ Qset := fun c hc =>
        hcs_sub_Q c ((hmem_csList c).mp hc)
      have hts_sub_T : ∀ t ∈ tsSet, t ∈ Tset := fun t ht => ((hmem_ts t).mp ht).1
      have htsList_sub_T : ∀ t ∈ tsList, t ∈ Tset := fun t ht =>
        hts_sub_T t ((hmem_tsList t).mp ht)
      have hr_not_cs : r ∉ csSet := fun hrc => hr_Q (hcs_sub_Q r hrc)
      have hr_not_csList : r ∉ csList := fun h =>
        hr_not_cs ((hmem_csList r).mp h)
      have hr_not_tsList : r ∉ tsList := fun h =>
        hr_T (htsList_sub_T r h)
      have hcsList_nd : csList.Nodup := by
        rw [hcsList]
        exact Finset.nodup_toList csSet
      have htsList_nd : tsList.Nodup := by
        rw [htsList]
        exact Finset.nodup_toList tsSet
      have hd : ∀ c ∈ csList, c ∉ tsList := by
        intro c hc hct
        have hcQ := hcsList_sub_Q c hc
        have hctT := htsList_sub_T c hct
        exact hTQ _ hctT hcQ
      obtain ⟨M3, gM, g1, g2, g3, g4⟩ :=
        groupPairs_spec M r csList tsList hcsList_nd htsList_nd
          hr_not_csList hr_not_tsList hd
      have hQ_unch : ∀ p ∈ Qset, ∀ j', M3 p j' = M p j' := by
        intro p hp j'
        have hpr : p ≠ r := by intro h; subst p; exact hr_Q hp
        have hpT : p ∉ Tset := fun hpt => hTQ p hpt hp
        by_cases hpc : p ∈ csList
        · exact g2 p hpc j'
        · have hpts : p ∉ tsList := fun hpt => hpT (htsList_sub_T p hpt)
          exact g4 p hpr hpc hpts j'
      have hnot_ts_unch : ∀ t ∈ Tset, t ∉ tsSet → ∀ j', M3 t j' = M t j' := by
        intro t htT hts j'
        have htr : t ≠ r := by intro h; subst t; exact hr_T htT
        have hpcs : t ∉ csList := fun h => hTQ t htT (hcsList_sub_Q t h)
        have hpts : t ∉ tsList := fun h => hts ((hmem_tsList t).mp h)
        exact g4 t htr hpcs hpts j'
      have hM3_zero_of_ts : ∀ t ∈ tsSet, ∀ c ∈ blk n m j, M3 t c = 0 := by
        intro t hts c hc
        have htT := hts_sub_T t hts
        have htsL : t ∈ tsList := (hmem_tsList t).mpr hts
        have hts_f : t ∈ tsFilter (blk n m j) Tset M₀ v := by
          rw [← htsSet]
          exact hts
        have hMt : M t c = v (⟨c, hc⟩ : ↥(blk n m j)) :=
          hE5 t htT v (by simp) hts_f (⟨c, hc⟩ : ↥(blk n m j))
        have hcm := (mem_blk n m j c).mp hc
        have hMr0c : M r c = 0 := hr0 c (by omega)
        have hinjOn : Set.InjOn (fun s : ↥(blk n m j) => rowOf s.val) ↑svSub := by
          intro s₁ _ s₂ _ heq
          apply Subtype.ext
          have heq' : rowOf s₁.val = rowOf s₂.val := heq
          exact hrowInj s₁.val s₂.val s₁.property s₂.property heq'
        have hsum1 : (csList.map (fun x => M x c)).sum = ∑ p ∈ csSet, M p c := by
          rw [hcsList]
          exact Finset.sum_map_toList csSet (fun x => M x c)
        have hsum2 : ∑ p ∈ csSet, M p c = ∑ s ∈ svSub, M (rowOf s.val) c := by
          rw [hcsSet]
          exact Finset.sum_image hinjOn
        have hsum3 : ∑ s ∈ svSub, (if c = s.val then (1 : ZMod 2) else 0) =
            v (⟨c, hc⟩ : ↥(blk n m j)) := by
          by_cases hvc : v (⟨c, hc⟩ : ↥(blk n m j)) = 1
          · have hmem : (⟨c, hc⟩ : ↥(blk n m j)) ∈ svSub := (hmem_sv _).mpr hvc
            have hsingle := Finset.sum_eq_single (s := svSub)
              (f := fun s : ↥(blk n m j) => if c = s.val then (1 : ZMod 2) else 0)
              (⟨c, hc⟩ : ↥(blk n m j)) (by
                intro b _ hba
                by_cases hcb : c = b.val
                · have hbeq : b = (⟨c, hc⟩ : ↥(blk n m j)) := by
                    apply Subtype.ext
                    exact hcb.symm
                  exact False.elim (hba hbeq)
                · exact ite_eq_right hcb) (by
                intro hnot
                exact False.elim (hnot hmem))
            exact (hsingle.trans (ite_eq_left rfl)).trans hvc.symm
          · have hmem : (⟨c, hc⟩ : ↥(blk n m j)) ∉ svSub :=
              fun h => hvc ((hmem_sv _).mp h)
            have hzsum : ∑ s ∈ svSub, (if c = s.val then (1 : ZMod 2) else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro b hb
              by_cases hcb : c = b.val
              · have hbeq : b = (⟨c, hc⟩ : ↥(blk n m j)) := by
                  apply Subtype.ext
                  exact hcb.symm
                have hb' : (⟨c, hc⟩ : ↥(blk n m j)) ∈ svSub := by
                  rw [← hbeq]
                  exact hb
                exact False.elim (hmem hb')
              · exact ite_eq_right hcb
            have hv0 : v (⟨c, hc⟩ : ↥(blk n m j)) = 0 := z2_eq_zero_of_ne_one hvc
            exact hzsum.trans hv0.symm
        have hsum_cs : (csList.map (fun x => M x c)).sum = v (⟨c, hc⟩ : ↥(blk n m j)) := by
          calc
            (csList.map (fun x => M x c)).sum = ∑ p ∈ csSet, M p c := hsum1
            _ = ∑ s ∈ svSub, M (rowOf s.val) c := hsum2
            _ = ∑ s ∈ svSub, (if c = s.val then (1 : ZMod 2) else 0) :=
                Finset.sum_congr rfl (fun s _ => hrowOf s.val c s.property hc)
            _ = v (⟨c, hc⟩ : ↥(blk n m j)) := hsum3
        rw [g3 t htsL c, hMr0c, hsum_cs, hMt, zero_add, z2_add_self]
      have hr0_M3 : ∀ c : Fin n, c.val < j*m + m → M3 r c = 0 := by
        intro c hc
        rw [g1 c]
        exact hr0 c hc
      have hrowOf_M3 : ∀ s s' : Fin n, s ∈ blk n m j → s' ∈ blk n m j →
          M3 (rowOf s) s' = if s' = s then 1 else 0 := by
        intro s s' hs hs'
        rw [hQ_unch (rowOf s) (hrowQ s hs) s']
        exact hrowOf s s' hs hs'
      have hrowPre_M3 : ∀ s ∈ blk n m j, ∀ c : Fin n, c.val < j*m → M3 (rowOf s) c = 0 := by
        intro s hs c hc
        rw [hQ_unch (rowOf s) (hrowQ s hs) c]
        exact hrowPre s hs c hc
      have hE4_M3 : ∀ t ∈ Tset, (∀ c ∈ blk n m j, M3 t c = 0) ∨
          (∃ v' ∈ rest, t ∈ tsFilter (blk n m j) Tset M₀ v') := by
        intro t htT
        by_cases hts : t ∈ tsSet
        · exact Or.inl (hM3_zero_of_ts t hts)
        · rcases hE4 t htT with hzm | hexv
          · refine Or.inl ?_
            intro c hc
            rw [hnot_ts_unch t htT hts c]
            exact hzm c hc
          · obtain ⟨v', hv'mem, htmem⟩ := hexv
            have hv'ne : v' ≠ v := by
              intro hveq
              subst v'
              apply hts
              rw [htsSet]
              exact htmem
            rw [List.mem_cons] at hv'mem
            rcases hv'mem with h | h
            · exact absurd h hv'ne
            · exact Or.inr ⟨v', h, htmem⟩
      have hE5_M3 : ∀ t ∈ Tset, ∀ v' ∈ rest,
          t ∈ tsFilter (blk n m j) Tset M₀ v' → ∀ s : ↥(blk n m j), M3 t s.val = v' s := by
        intro t htT v' hv'rest hmem s
        have hv'ne : v' ≠ v := by
          intro hveq
          subst v'
          exact hv_not_rest hv'rest
        have hnot_ts : t ∉ tsSet := by
          intro ht
          have ht_f : t ∈ tsFilter (blk n m j) Tset M₀ v := by
            rw [← htsSet]
            exact ht
          have h1 := (mem_tsFilter.mp hmem).2
          have h2 := (mem_tsFilter.mp ht_f).2
          exact hv'ne (funext (fun s' => (h1 s').symm.trans (h2 s')))
        rw [hnot_ts_unch t htT hnot_ts s.val]
        exact hE5 t htT v' (by simp [hv'rest]) hmem s
      obtain ⟨ps_rest, ih1, ih2, ih3, ih4, ih5⟩ :=
        ih (M := M3) (hpats := hrest_nd) (hr0 := hr0_M3) (hrowOf := hrowOf_M3)
          (hrowPre := hrowPre_M3) (hE4 := hE4_M3) (hE5 := hE5_M3)
      have hMfin : execPairs M (groupPairs r csList tsList ++ ps_rest) =
          execPairs M3 ps_rest := by
        rw [execPairs_append, gM]
      refine ⟨groupPairs r csList tsList ++ ps_rest, ?_, ?_, ?_, ?_, ?_⟩
      · intro t htT c hc
        rw [hMfin]
        exact ih1 t htT c hc
      · intro i hir hiT c'
        rw [hMfin]
        rw [ih2 i hir hiT c']
        by_cases hics : i ∈ csList
        · exact g2 i hics c'
        · have hits : i ∉ tsList := fun h => hiT (htsList_sub_T i h)
          exact g4 i hir hics hits c'
      · intro c'
        rw [hMfin]
        rw [ih3 c']
        exact g1 c'
      · intro i c hc
        rw [hMfin]
        rw [ih4 i c hc]
        by_cases hir : i = r
        · subst i
          exact g1 c
        · by_cases hics : i ∈ tsList
          · have hcs_zero : ∀ x ∈ csList, M x c = 0 := by
              intro x hx
              obtain ⟨s, _, hsc⟩ := (hmem_cs x).mp ((hmem_csList x).mp hx)
              rw [← hsc]
              exact hrowPre s.val s.property c hc
            have hsum0 := list_sum_map_eq_zero (fun x => M x c) csList hcs_zero
            have hMrc0 : M r c = 0 := hr0 c (by omega)
            rw [g3 i hics c, hMrc0, hsum0, zero_add, add_zero]
          · by_cases hcs : i ∈ csList
            · exact g2 i hcs c
            · exact g4 i hir hcs hics c
      · have hcsList_len : csList.length = csSet.card := by
          rw [hcsList, Finset.length_toList]
        have hcsSet_card_le : csSet.card ≤ m := by
          have hsub : csSet ⊆ (blk n m j).image rowOf := by
            intro c hc
            obtain ⟨s, _, hsc⟩ := (hmem_cs c).mp hc
            exact Finset.mem_image.mpr ⟨s.val, s.property, hsc⟩
          have c1 := Finset.card_le_card hsub
          have c2 : ((blk n m j).image rowOf).card ≤ (blk n m j).card :=
            Finset.card_image_le
          have c3 := card_blk_le n m j
          omega
        have htsList_len : tsList.length =
            (tsFilter (blk n m j) Tset M₀ v).card := by
          rw [htsList, htsSet, Finset.length_toList]
        have hcsL_le : csList.length ≤ m := by
          rw [hcsList_len]
          exact hcsSet_card_le
        have hgp_len : (groupPairs r csList tsList).length ≤
            2*m + (tsFilter (blk n m j) Tset M₀ v).card := by
          rw [← htsList_len]
          simp only [groupPairs, List.length_append, List.length_map]
          omega
        have hlen_rest := ih5
        have hgoal_eq : 2*m*(v :: rest).length +
            ((v :: rest).map (fun v => (tsFilter (blk n m j) Tset M₀ v).card)).sum =
            (2*m + (tsFilter (blk n m j) Tset M₀ v).card) +
              (2*m*rest.length + (rest.map (fun v => (tsFilter (blk n m j) Tset M₀ v).card)).sum) := by
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          ring
        rw [List.length_append, hgoal_eq]
        exact Nat.add_le_add hgp_len hlen_rest

theorem z2_ite_congr {p q : Prop} [Decidable p] [Decidable q] (hiff : p ↔ q) :
    (if p then (1 : ZMod 2) else 0) = (if q then 1 else 0) := by
  by_cases hp : p
  · have hq : q := hiff.mp hp
    exact (ite_eq_left hp).trans (ite_eq_left hq).symm
  · have hq : ¬ q := fun hq => hp (hiff.mpr hq)
    exact (ite_eq_right hp).trans (ite_eq_right hq).symm

theorem z2_cancel_left {a b c : ZMod 2} (h : a + b = a + c) : b = c := by
  have hd : ∀ a b c : ZMod 2, a + b = a + c → b = c := by decide
  exact hd a b c h

theorem nat_le_real {a b : ℕ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr h

theorem clearBlock_spec {n m j : ℕ} (rowOf : Fin n → Fin n) (r : Fin n)
    (Tset Qset : Finset (Fin n)) (M : BMat n)
    (hr_T : r ∉ Tset) (hr_Q : r ∉ Qset)
    (hTQ : ∀ t ∈ Tset, t ∉ Qset)
    (hrowQ : ∀ s ∈ blk n m j, rowOf s ∈ Qset)
    (hrowInj : ∀ s₁ s₂, s₁ ∈ blk n m j → s₂ ∈ blk n m j → rowOf s₁ = rowOf s₂ → s₁ = s₂)
    (hr0 : ∀ c : Fin n, c.val < j*m + m → M r c = 0)
    (hrowOf : ∀ s s' : Fin n, s ∈ blk n m j → s' ∈ blk n m j →
      M (rowOf s) s' = if s' = s then 1 else 0)
    (hrowPre : ∀ s ∈ blk n m j, ∀ c : Fin n, c.val < j*m → M (rowOf s) c = 0) :
    ∃ ps : List (Fin n × Fin n),
      (∀ t ∈ Tset, ∀ c ∈ blk n m j, execPairs M ps t c = 0) ∧
      (∀ i : Fin n, i ≠ r → i ∉ Tset → ∀ c : Fin n, execPairs M ps i c = M i c) ∧
      (∀ c : Fin n, execPairs M ps r c = M r c) ∧
      (∀ i : Fin n, ∀ c : Fin n, c.val < j*m → execPairs M ps i c = M i c) ∧
      ps.length ≤ 2*m*2^m + n := by
  set pats : List (↥(blk n m j) → ZMod 2) :=
    (Finset.univ : Finset (↥(blk n m j) → ZMod 2)).toList with hpats_def
  have hpats_nd : pats.Nodup := by
    rw [hpats_def]
    exact Finset.nodup_toList _
  have hpats_mem : ∀ v : ↥(blk n m j) → ZMod 2, v ∈ pats := by
    intro v
    rw [hpats_def]
    exact Finset.mem_toList.mpr (Finset.mem_univ v)
  have hE4 : ∀ t ∈ Tset, (∀ c ∈ blk n m j, M t c = 0) ∨
      (∃ v ∈ pats, t ∈ tsFilter (blk n m j) Tset M v) := by
    intro t ht
    by_cases hz : ∀ c ∈ blk n m j, M t c = 0
    · exact Or.inl hz
    · right
      refine ⟨fun s => M t s.val, hpats_mem _, mem_tsFilter.mpr ⟨ht, ?_⟩⟩
      intro s
      rfl
  have hE5 : ∀ t ∈ Tset, ∀ v ∈ pats, t ∈ tsFilter (blk n m j) Tset M v →
      ∀ s : ↥(blk n m j), M t s.val = v s := by
    intro t _ v _ ht s
    exact (mem_tsFilter.mp ht).2 s
  obtain ⟨ps, o1, o2, o3, o4, o5⟩ :=
    clearColsAux_spec rowOf r Tset Qset M pats M hr_T hr_Q hTQ hrowQ hrowInj
      hpats_nd hr0 hrowOf hrowPre hE4 hE5
  refine ⟨ps, o1, o2, o3, o4, ?_⟩
  have hpats_len : pats.length ≤ 2^m := by
    have h1 : pats.length = (Finset.univ : Finset (↥(blk n m j) → ZMod 2)).card := by
      rw [hpats_def, Finset.length_toList]
    have h2 : (Finset.univ : Finset (↥(blk n m j) → ZMod 2)).card =
        Fintype.card (↥(blk n m j) → ZMod 2) := Finset.card_univ
    have h3 : Fintype.card (↥(blk n m j) → ZMod 2) = 2 ^ (blk n m j).card := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_coe]
    have h4 : 2 ^ (blk n m j).card ≤ 2^m :=
      Nat.pow_le_pow_right (by decide : (2:ℕ) > 0) (card_blk_le n m j)
    omega
  have hsum_le : (pats.map (fun v => (tsFilter (blk n m j) Tset M v).card)).sum ≤ n := by
    have h1 := list_sum_card_filter_le (blk n m j) Tset M pats hpats_nd
    have h2 := Finset.card_le_card (Finset.subset_univ Tset)
    have h3 : (Finset.univ : Finset (Fin n)).card = n := by simp
    rw [h3] at h2
    omega
  have hmul_le : 2*m*pats.length ≤ 2*m*2^m := Nat.mul_le_mul (Nat.le_refl (2*m)) hpats_len
  omega

noncomputable def naiveStepPairs {n : ℕ} (rowOf : Fin n → Fin n) (Tset : Finset (Fin n))
    (col : Fin n) (M : BMat n) : List (Fin n × Fin n) :=
  (Tset.toList.filter (fun t => decide (M t col = 1))).map (fun t => (rowOf col, t))

noncomputable def clearNaive {n : ℕ} (rowOf : Fin n → Fin n) (Tset : Finset (Fin n))
    (cols : List (Fin n)) (M : BMat n) : List (Fin n × Fin n) :=
  match cols with
  | [] => []
  | col :: rest =>
      naiveStepPairs rowOf Tset col M ++
        clearNaive rowOf Tset rest (execPairs M (naiveStepPairs rowOf Tset col M))

theorem clearNaive_nil {n : ℕ} (rowOf : Fin n → Fin n) (Tset : Finset (Fin n)) (M : BMat n) :
    clearNaive rowOf Tset [] M = [] := rfl

theorem clearNaive_cons {n : ℕ} (rowOf : Fin n → Fin n) (Tset : Finset (Fin n))
    (col : Fin n) (rest : List (Fin n)) (M : BMat n) :
    clearNaive rowOf Tset (col :: rest) M =
      naiveStepPairs rowOf Tset col M ++
        clearNaive rowOf Tset rest (execPairs M (naiveStepPairs rowOf Tset col M)) := rfl

theorem naiveStepPairs_info {n : ℕ} (rowOf : Fin n → Fin n) (Tset : Finset (Fin n))
    (col : Fin n) (M : BMat n) :
    (Tset.toList.filter (fun t => decide (M t col = 1))).Nodup ∧
    (∀ p ∈ naiveStepPairs rowOf Tset col M, p.2 ∈ Tset) ∧
    (naiveStepPairs rowOf Tset col M).length ≤ Tset.card ∧
    (∀ t, t ∈ (Tset.toList.filter (fun t => decide (M t col = 1))) ↔ (t ∈ Tset ∧ M t col = 1)) := by
  refine ⟨List.Nodup.filter _ (Finset.nodup_toList Tset), ?_, ?_, ?_⟩
  · intro p hp
    have hp' : p ∈ (Tset.toList.filter (fun t => decide (M t col = 1))).map
        (fun t => (rowOf col, t)) := hp
    obtain ⟨t, ht, htp⟩ := List.mem_map.mp hp'
    have h1 : t = p.2 := congrArg Prod.snd htp
    rw [← h1]
    exact Finset.mem_toList.mp (List.mem_filter.mp ht).1
  · calc
      (naiveStepPairs rowOf Tset col M).length
          = (Tset.toList.filter (fun t => decide (M t col = 1))).length := by
            show ((Tset.toList.filter (fun t => decide (M t col = 1))).map
              (fun t => (rowOf col, t))).length = _
            simp
      _ ≤ Tset.toList.length := List.length_filter_le _ _
      _ = Tset.card := Finset.length_toList Tset
  · intro t
    constructor
    · intro ht
      exact ⟨Finset.mem_toList.mp (List.mem_filter.mp ht).1,
        by simpa using (List.mem_filter.mp ht).2⟩
    · rintro ⟨ht, hM⟩
      exact List.mem_filter.mpr ⟨Finset.mem_toList.mpr ht, by simpa using hM⟩

theorem clearNaive_outside {n : ℕ} (rowOf : Fin n → Fin n) (Tset : Finset (Fin n))
    (cols : List (Fin n)) :
    ∀ (M : BMat n) (i : Fin n), i ∉ Tset →
      ∀ j, execPairs M (clearNaive rowOf Tset cols M) i j = M i j := by
  induction cols with
  | nil => intro M i _ j; rfl
  | cons col rest ih =>
      intro M i hi j
      rw [clearNaive_cons, execPairs_append]
      have hstep : execPairs M (naiveStepPairs rowOf Tset col M) i j = M i j := by
        refine execPairs_outside M _ Tset.toList ?_ i ?_ j
        · intro p hp
          exact Finset.mem_toList.mpr ((naiveStepPairs_info rowOf Tset col M).2.1 p hp)
        · intro hmem
          exact hi (Finset.mem_toList.mp hmem)
      exact (ih (execPairs M (naiveStepPairs rowOf Tset col M)) i hi j).trans hstep

theorem clearNaive_col_preserve {n : ℕ} (rowOf : Fin n → Fin n) (Tset : Finset (Fin n))
    (cols : List (Fin n)) (c0 : Fin n) :
    ∀ (M : BMat n), (∀ c ∈ cols, M (rowOf c) c0 = 0) →
      ∀ i, execPairs M (clearNaive rowOf Tset cols M) i c0 = M i c0 := by
  induction cols with
  | nil => intro M _ i; rfl
  | cons col rest ih =>
      intro M hctrl i
      have hctrl_col : M (rowOf col) c0 = 0 := hctrl col (by simp)
      have hctrl_rest : ∀ c ∈ rest, M (rowOf c) c0 = 0 := by
        intro c hc
        exact hctrl c (by simp [hc])
      set tsList := Tset.toList.filter (fun t => decide (M t col = 1)) with hts_def
      have hcol_pres : ∀ i, execPairs M (naiveStepPairs rowOf Tset col M) i c0 = M i c0 := by
        intro i
        have h := execPairs_col_zero (rowOf col) c0 tsList M hctrl_col i
        show execPairs M (naiveStepPairs rowOf Tset col M) i c0 = M i c0
        unfold naiveStepPairs
        exact h
      have hM1_ctrl : ∀ c ∈ rest,
          (execPairs M (naiveStepPairs rowOf Tset col M)) (rowOf c) c0 = 0 := by
        intro c hc
        rw [hcol_pres (rowOf c)]
        exact hctrl_rest c hc
      rw [clearNaive_cons, execPairs_append]
      exact (ih _ hM1_ctrl i).trans (hcol_pres i)

theorem clearNaive_col_zero {n m j : ℕ} (rowOf : Fin n → Fin n) (Tset Qset : Finset (Fin n))
    (hTQ : ∀ t ∈ Tset, t ∉ Qset)
    (hrowQ : ∀ s ∈ blk n m j, rowOf s ∈ Qset)
    (cols : List (Fin n)) :
    ∀ (M : BMat n), cols.Nodup → (∀ c ∈ cols, c ∈ blk n m j) →
      (∀ c ∈ cols, ∀ s' ∈ blk n m j, M (rowOf c) s' = if s' = c then 1 else 0) →
      ∀ t ∈ Tset, ∀ c ∈ cols, execPairs M (clearNaive rowOf Tset cols M) t c = 0 := by
  induction cols with
  | nil => intro M _ _ _ t _ c hc; simp at hc
  | cons col rest ih =>
      intro M hnd hsub hunit t ht c hc
      have hcol_mem : col ∈ blk n m j := hsub col (by simp)
      have hcol_in_cols : col ∈ col :: rest := by simp
      have hcol_not_rest : col ∉ rest := (List.nodup_cons.mp hnd).1
      have hrest_nd : rest.Nodup := (List.nodup_cons.mp hnd).2
      have hrest_sub : ∀ c' ∈ rest, c' ∈ blk n m j := by
        intro c' hc'
        exact hsub c' (by simp [hc'])
      have hrow_not_T : ∀ c' ∈ col :: rest, rowOf c' ∉ Tset := by
        intro c' hc' hmem
        exact hTQ _ hmem (hrowQ c' (hsub c' hc'))
      set tsList := Tset.toList.filter (fun t => decide (M t col = 1)) with hts_def
      have hts_nd : tsList.Nodup := (naiveStepPairs_info rowOf Tset col M).1
      have hr_not_ts : rowOf col ∉ tsList := by
        intro hmem
        have hmem' : rowOf col ∈ (Tset.toList.filter (fun t => decide (M t col = 1))) := hmem
        have hh := (naiveStepPairs_info rowOf Tset col M).2.2.2 (rowOf col)
        exact hrow_not_T col hcol_in_cols (hh.mp hmem').1
      have hM1_out : ∀ i, i ∉ Tset → ∀ j',
          execPairs M (naiveStepPairs rowOf Tset col M) i j' = M i j' := by
        intro i hiT j'
        refine execPairs_outside M _ Tset.toList ?_ i ?_ j'
        · intro p hp
          exact Finset.mem_toList.mpr ((naiveStepPairs_info rowOf Tset col M).2.1 p hp)
        · intro hmem
          exact hiT (Finset.mem_toList.mp hmem)
      have hunit_M1 : ∀ c' ∈ rest, ∀ s' ∈ blk n m j,
          execPairs M (naiveStepPairs rowOf Tset col M) (rowOf c') s' = if s' = c' then 1 else 0 := by
        intro c' hc' s' hs'
        rw [hM1_out (rowOf c') (hrow_not_T c' (by simp [hc'])) s']
        exact hunit c' (by simp [hc']) s' hs'
      rw [clearNaive_cons, execPairs_append]
      by_cases hcc : c = col
      · subst c
        have hM1_col : execPairs M (naiveStepPairs rowOf Tset col M) t col = 0 := by
          by_cases hMt : M t col = 1
          · have hfc := execPairs_fixedControl (rowOf col) tsList M hts_nd hr_not_ts
            have ht_ts : t ∈ tsList := by
              have hh := (naiveStepPairs_info rowOf Tset col M).2.2.2 t
              exact hh.mpr ⟨ht, hMt⟩
            have hrc1 : M (rowOf col) col = 1 :=
              (hunit col hcol_in_cols col hcol_mem).trans (ite_eq_left rfl)
            have h3 := hfc.2.2 t ht_ts col
            calc
              execPairs M (naiveStepPairs rowOf Tset col M) t col
                  = execPairs M (tsList.map (fun t' => (rowOf col, t'))) t col := rfl
              _ = M t col + M (rowOf col) col := h3
              _ = 1 + 1 := by rw [hMt, hrc1]
              _ = 0 := z2_add_self (1 : ZMod 2)
          · have ht_not_ts : t ∉ tsList := by
              intro hmem
              have hmem' : t ∈ (Tset.toList.filter (fun t => decide (M t col = 1))) := hmem
              exact hMt (((naiveStepPairs_info rowOf Tset col M).2.2.2 t).mp hmem').2
            have hunch : execPairs M (naiveStepPairs rowOf Tset col M) t col = M t col := by
              refine execPairs_outside M _ tsList ?_ t ?_ col
              · intro p hp
                have hp' : p ∈ tsList.map (fun u => (rowOf col, u)) := hp
                obtain ⟨u, hu, hup⟩ := List.mem_map.mp hp'
                have hpu : p.2 = u := (congrArg Prod.snd hup).symm
                rw [hpu]
                exact hu
              · exact ht_not_ts
            exact hunch.trans (z2_eq_zero_of_ne_one hMt)
        have hctrl_col_rest : ∀ c' ∈ rest,
            execPairs M (naiveStepPairs rowOf Tset col M) (rowOf c') col = 0 := by
          intro c' hc'
          rw [hM1_out (rowOf c') (hrow_not_T c' (by simp [hc'])) col]
          have hne : col ≠ c' := by
            intro h
            subst c'
            exact hcol_not_rest hc'
          exact (hunit c' (by simp [hc']) col hcol_mem).trans (ite_eq_right hne)
        have hpres := clearNaive_col_preserve rowOf Tset rest col
          (execPairs M (naiveStepPairs rowOf Tset col M)) hctrl_col_rest t
        exact hpres.trans hM1_col
      · have hc_rest : c ∈ rest := Or.resolve_left (List.mem_cons.mp hc) hcc
        exact ih _ hrest_nd hrest_sub hunit_M1 t ht c hc_rest

theorem clearNaive_len {n : ℕ} (rowOf : Fin n → Fin n) (Tset : Finset (Fin n))
    (cols : List (Fin n)) :
    ∀ M : BMat n, (clearNaive rowOf Tset cols M).length ≤ cols.length * Tset.card := by
  induction cols with
  | nil =>
      intro M
      rw [clearNaive_nil]
      exact Nat.zero_le _
  | cons col rest ih =>
      intro M
      have h1 : (naiveStepPairs rowOf Tset col M).length ≤ Tset.card :=
        (naiveStepPairs_info rowOf Tset col M).2.2.1
      have h2 := ih (execPairs M (naiveStepPairs rowOf Tset col M))
      rw [clearNaive_cons, List.length_append]
      have hlen_eq : (col :: rest).length * Tset.card =
          Tset.card + rest.length * Tset.card := by
        simp only [List.length_cons]
        ring
      rw [hlen_eq]
      exact Nat.add_le_add h1 h2

theorem not_mem_Q_of_mem_biUnion {n q : ℕ} {Q : ℕ → Finset (Fin n)} {t : Fin n} {j : ℕ}
    (hQdisj : ∀ j₁ j₂ t, j₁ < q → j₂ < q → t ∈ Q j₁ → t ∈ Q j₂ → j₁ = j₂)
    (hj : j < q) (ht : t ∈ (Finset.range j).biUnion Q) :
    t ∉ Q j := by
  intro htj
  obtain ⟨l, hl, hQl⟩ := Finset.mem_biUnion.mp ht
  have hlj : l < j := Finset.mem_range.mp hl
  have heq : l = j := hQdisj l j t (by omega : l < q) hj hQl htj
  omega

theorem not_mem_biUnion_of_mem_Q {n q : ℕ} {Q : ℕ → Finset (Fin n)} {t : Fin n} {l j : ℕ}
    (hQdisj : ∀ j₁ j₂ t, j₁ < q → j₂ < q → t ∈ Q j₁ → t ∈ Q j₂ → j₁ = j₂)
    (hl : l < q) (hjl : j ≤ l) (ht : t ∈ Q l) :
    t ∉ (Finset.range j).biUnion Q := by
  intro hmem
  obtain ⟨l', hl', hQl'⟩ := Finset.mem_biUnion.mp hmem
  have hl'j : l' < j := Finset.mem_range.mp hl'
  have heq : l' = l := hQdisj l' l t (by omega : l' < q) hl hQl' ht
  omega

theorem row_val_of_mem_Q_notT {n m q j : ℕ} {Q : ℕ → Finset (Fin n)}
    {rowOf : ℕ → Fin n → Fin n} {M : BMat n} {s : Fin n}
    (hQdisj : ∀ j₁ j₂ t, j₁ < q → j₂ < q → t ∈ Q j₁ → t ∈ Q j₂ → j₁ = j₂)
    (hQsurj : ∀ l, l < q → ∀ i ∈ Q l, ∃ u ∈ blk n m l, rowOf l u = i)
    (hrowQblk : rowOf j s ∈ Q j) (hj : j < q) (hs : s ∈ blk n m j)
    (hrowBlkM : ∀ s₀ s' : Fin n, s₀ ∈ blk n m j → s' ∈ blk n m j →
      M (rowOf j s₀) s' = if s' = s₀ then 1 else 0)
    (hrowInj : ∀ s₁ s₂, s₁ ∈ blk n m j → s₂ ∈ blk n m j → rowOf j s₁ = rowOf j s₂ → s₁ = s₂)
    (i : Fin n) (hiT : i ∉ (Finset.range j).biUnion Q)
    (hQcov_i : ∃ l, l < q ∧ i ∈ Q l)
    (hother_zero : ∀ l, l < q → j < l → i ∈ Q l → M i s = 0) :
    M i s = if i = rowOf j s then 1 else 0 := by
  obtain ⟨l, hlq, hiQ⟩ := hQcov_i
  by_cases hlj : l < j
  · exact False.elim (hiT (Finset.mem_biUnion.mpr ⟨l, Finset.mem_range.mpr hlj, hiQ⟩))
  · by_cases hlje : l = j
    · subst l
      obtain ⟨s₀, hs₀, hrow_eq⟩ := hQsurj j hlq i hiQ
      have hi_eq : i = rowOf j s₀ := hrow_eq.symm
      have hbase : M i s = (if s = s₀ then (1 : ZMod 2) else 0) :=
        (congrArg (fun x => M x s) hi_eq).trans (hrowBlkM s₀ s hs₀ hs)
      refine hbase.trans ?_
      by_cases hss : s = s₀
      · have hcond : i = rowOf j s := by
          rw [hi_eq, ← hss]
        exact (ite_eq_left hss).trans (ite_eq_left hcond).symm
      · have hcond : ¬ (i = rowOf j s) := by
          intro h
          have hroweq : rowOf j s₀ = rowOf j s := hrow_eq.trans h
          exact hss (hrowInj s₀ s hs₀ hs hroweq).symm
        exact (ite_eq_right hss).trans (ite_eq_right hcond).symm
    · have hjl : j < l := by omega
      have hne : i ≠ rowOf j s := by
        intro h
        have hiQj : i ∈ Q j := by
          rw [h]
          exact hrowQblk
        have hlj' : l = j := hQdisj l j i hlq hj hiQ hiQj
        omega
      exact (hother_zero l hlq hjl hiQ).trans (ite_eq_right hne).symm

theorem backLoop_spec {n m q : ℕ} (M_fwd : BMat n) (Q : ℕ → Finset (Fin n))
    (rowOf : ℕ → Fin n → Fin n) (rFun : ℕ → Fin n)
    (hQdisj : ∀ j₁ j₂ t, j₁ < q → j₂ < q → t ∈ Q j₁ → t ∈ Q j₂ → j₁ = j₂)
    (hQcov : ∀ t : Fin n, ∃ j, j < q ∧ t ∈ Q j)
    (hrowQ : ∀ j, j < q → ∀ s ∈ blk n m j, rowOf j s ∈ Q j)
    (hQsurj : ∀ j, j < q → ∀ i ∈ Q j, ∃ s ∈ blk n m j, rowOf j s = i)
    (hrowPre : ∀ j, j < q → ∀ s ∈ blk n m j, ∀ c : Fin n, c.val < j*m → M_fwd (rowOf j s) c = 0)
    (hrowBlk : ∀ j, j < q → ∀ s ∈ blk n m j, ∀ s' ∈ blk n m j,
      M_fwd (rowOf j s) s' = if s' = s then 1 else 0)
    (hrowInj : ∀ j, j < q → ∀ s₁ s₂, s₁ ∈ blk n m j → s₂ ∈ blk n m j →
      rowOf j s₁ = rowOf j s₂ → s₁ = s₂)
    (hrFun : ∀ j, j < q - 1 → rFun j ∈ Q (j+1))
    (k : ℕ) :
    ∀ (b : ℕ) (M : BMat n), b + k < q →
      (∀ j, b ≤ j → j < q → ∀ s ∈ blk n m j, ∀ c' : Fin n,
        M (rowOf j s) c' = M_fwd (rowOf j s) c') →
      ∃ ps : List (Fin n × Fin n),
        (∀ j, b ≤ j → j < b + k → ∀ s ∈ blk n m j, ∀ i : Fin n,
          execPairs M ps i s = if i = rowOf j s then 1 else 0) ∧
        (∀ j, b + k ≤ j → j < q → ∀ s ∈ blk n m j, ∀ c' : Fin n,
          execPairs M ps (rowOf j s) c' = M_fwd (rowOf j s) c') ∧
        (∀ i : Fin n, ∀ c : Fin n, c.val < b*m → execPairs M ps i c = M i c) ∧
        ps.length ≤ k * (2*m*2^m + n) := by
  induction k with
  | zero =>
      intro b M hb hI2
      refine ⟨[], ?_, ?_, ?_, by simp⟩
      · intro j hj1 hj2
        omega
      · intro j hj1 hj2 s hs c'
        exact hI2 j hj1 hj2 s hs c'
      · intro i c hc
        rfl
  | succ k ih =>
      intro b M hb hI2
      have hb_lt : b < q := by omega
      have hb1_lt : b + 1 < q := by omega
      set Tset := (Finset.range b).biUnion Q with hTset_def
      have hr_mem : rFun b ∈ Q (b+1) := hrFun b (by omega : b < q - 1)
      have hr_Q : rFun b ∉ Q b := by
        intro hmem
        have heq : b + 1 = b := hQdisj (b+1) b (rFun b) hb1_lt hb_lt hr_mem hmem
        omega
      have hr_T : rFun b ∉ Tset :=
        not_mem_biUnion_of_mem_Q hQdisj hb1_lt (by omega : b ≤ b + 1) hr_mem
      have hTQ : ∀ t ∈ Tset, t ∉ Q b := by
        intro t htT
        exact not_mem_Q_of_mem_biUnion hQdisj hb_lt htT
      have hr0 : ∀ c : Fin n, c.val < b*m + m → M (rFun b) c = 0 := by
        intro c hc
        obtain ⟨s_r, hs_r, hrow_eq⟩ := hQsurj (b+1) hb1_lt (rFun b) hr_mem
        have hc_pre : c.val < (b+1)*m := by
          rw [mul_succ_eq]
          exact hc
        calc
          M (rFun b) c = M (rowOf (b+1) s_r) c := congrArg (fun x => M x c) hrow_eq.symm
          _ = M_fwd (rowOf (b+1) s_r) c := hI2 (b+1) (by omega : b ≤ b + 1) hb1_lt s_r hs_r c
          _ = 0 := hrowPre (b+1) hb1_lt s_r hs_r c hc_pre
      have hrowOf_cb : ∀ s s' : Fin n, s ∈ blk n m b → s' ∈ blk n m b →
          M (rowOf b s) s' = if s' = s then 1 else 0 := by
        intro s s' hs hs'
        exact (hI2 b (Nat.le_refl b) hb_lt s hs s').trans (hrowBlk b hb_lt s hs s' hs')
      have hrowPre_cb : ∀ s ∈ blk n m b, ∀ c : Fin n, c.val < b*m → M (rowOf b s) c = 0 := by
        intro s hs c hc
        exact (hI2 b (Nat.le_refl b) hb_lt s hs c).trans (hrowPre b hb_lt s hs c hc)
      obtain ⟨ps_step, o1, o2, o3, o4, o5⟩ :=
        clearBlock_spec (rowOf b) (rFun b) Tset (Q b) M hr_T hr_Q hTQ
          (hrowQ b hb_lt) (hrowInj b hb_lt) hr0 hrowOf_cb hrowPre_cb
      set M_new := execPairs M ps_step with hM_new_def
      have hMnew_notT : ∀ i, i ∉ Tset → ∀ c', M_new i c' = M i c' := by
        intro i hiT c'
        by_cases hir : i = rFun b
        · subst i
          exact o3 c'
        · exact o2 i hir hiT c'
      have hqk_next : b + 1 + k < q := by omega
      have hI2_new : ∀ j, b + 1 ≤ j → j < q → ∀ s ∈ blk n m j, ∀ c' : Fin n,
          M_new (rowOf j s) c' = M_fwd (rowOf j s) c' := by
        intro j hj1 hj2 s hs c'
        have hp_notT : rowOf j s ∉ Tset :=
          not_mem_biUnion_of_mem_Q hQdisj hj2 (by omega : b ≤ j) (hrowQ j hj2 s hs)
        exact (hMnew_notT (rowOf j s) hp_notT c').trans (hI2 j (by omega : b ≤ j) hj2 s hs c')
      obtain ⟨ps_rest, B1r, B2r, B3r, B4r⟩ := ih (b + 1) M_new hqk_next hI2_new
      have hMtot : execPairs M (ps_step ++ ps_rest) = execPairs M_new ps_rest :=
        execPairs_append M ps_step ps_rest
      refine ⟨ps_step ++ ps_rest, ?_, ?_, ?_, ?_⟩
      · intro j hj1 hj2 s hs i
        rw [hMtot]
        by_cases hjb : j = b
        · subst j
          have hs_blk_b : s.val < (b+1)*m := by
            rw [mul_succ_eq]
            have hsb := (mem_blk n m b s).mp hs
            omega
          have hrow_notT_i : rowOf b s ∉ Tset :=
            not_mem_biUnion_of_mem_Q hQdisj hb_lt (Nat.le_refl b) (hrowQ b hb_lt s hs)
          have hrowBlkM_new : ∀ s₀ s' : Fin n, s₀ ∈ blk n m b → s' ∈ blk n m b →
              M_new (rowOf b s₀) s' = if s' = s₀ then 1 else 0 := by
            intro s₀ s' hs₀ hs'
            have hs₀_notT : rowOf b s₀ ∉ Tset :=
              not_mem_biUnion_of_mem_Q hQdisj hb_lt (Nat.le_refl b) (hrowQ b hb_lt s₀ hs₀)
            exact (hMnew_notT (rowOf b s₀) hs₀_notT s').trans (hrowOf_cb s₀ s' hs₀ hs')
          by_cases hiT : i ∈ Tset
          · have hMnew0 : M_new i s = 0 := o1 i hiT s hs
            have hne : i ≠ rowOf b s := by
              intro h
              apply hTQ i hiT
              rw [h]
              exact hrowQ b hb_lt s hs
            exact (B3r i s hs_blk_b).trans
              ((hMnew0.trans (ite_eq_right hne).symm))
          · have hiT' : i ∉ (Finset.range b).biUnion Q := hiT
            have hother : ∀ l, l < q → b < l → i ∈ Q l → M_new i s = 0 := by
              intro l hlq hbl hiQl
              obtain ⟨s_l, hsl, hrow_l⟩ := hQsurj l hlq i hiQl
              have hs_lt : s.val < l*m := by
                have hsb := (mem_blk n m b s).mp hs
                have hmul : (b+1)*m ≤ l*m := Nat.mul_le_mul (by omega : b + 1 ≤ l) (Nat.le_refl m)
                rw [mul_succ_eq] at hmul
                omega
              have hMnew_M : M_new i s = M i s := hMnew_notT i hiT s
              have hM_Mfwd : M i s = M_fwd (rowOf l s_l) s := by
                calc
                  M i s = M (rowOf l s_l) s := congrArg (fun x => M x s) hrow_l.symm
                  _ = M_fwd (rowOf l s_l) s := hI2 l (by omega : b ≤ l) hlq s_l hsl s
              exact hMnew_M.trans (hM_Mfwd.trans (hrowPre l hlq s_l hsl s hs_lt))
            have hval := row_val_of_mem_Q_notT hQdisj hQsurj (hrowQ b hb_lt s hs) hb_lt hs
              hrowBlkM_new (hrowInj b hb_lt) i hiT' (hQcov i) hother
            exact (B3r i s hs_blk_b).trans hval
        · exact B1r j (by omega : b + 1 ≤ j) (by omega : j < b + 1 + k) s hs i
      · intro j hj1 hj2 s hs c'
        rw [hMtot]
        exact B2r j (by omega : b + 1 + k ≤ j) hj2 s hs c'
      · intro i c hc
        rw [hMtot]
        have hc' : c.val < (b+1)*m := by
          rw [mul_succ_eq]
          omega
        exact (B3r i c hc').trans (o4 i c hc)
      · rw [List.length_append]
        have hmul : (k+1)*(2*m*2^m + n) = (2*m*2^m + n) + k*(2*m*2^m + n) := by ring
        rw [hmul]
        exact Nat.add_le_add o5 B4r

theorem execPairs_swap {n : ℕ} (M : BMat n) (u v : Fin n) (huv : u ≠ v) :
    ∀ r s, execPairs M [(v, u), (u, v), (v, u)] r s = M (Equiv.swap u v r) s := by
  intro r s
  have hvu : v ≠ u := Ne.symm huv
  set M1 := stepM M v u with hM1_def
  set M2 := stepM M1 u v with hM2_def
  have hE : execPairs M [(v, u), (u, v), (v, u)] = stepM M2 v u := rfl
  have hM1 : ∀ i, M1 i s = if i = u then M u s + M v s else M i s := by
    intro i
    exact stepM_apply_of_ne M hvu i s
  have hM2 : ∀ i, M2 i s = if i = v then M1 v s + M1 u s else M1 i s := by
    intro i
    exact stepM_apply_of_ne M1 huv i s
  have hM3 : ∀ i, stepM M2 v u i s = if i = u then M2 u s + M2 v s else M2 i s := by
    intro i
    exact stepM_apply_of_ne M2 hvu i s
  rw [hE]
  by_cases hru : r = u
  · rw [hru, hM3 u, ite_eq_left rfl]
    rw [hM2 u, ite_eq_right huv, hM2 v, ite_eq_left rfl]
    rw [hM1 u, ite_eq_left rfl, hM1 v, ite_eq_right hvu]
    rw [Equiv.swap_apply_left u v]
    have hz : ∀ a b : ZMod 2, (a + b) + (b + (a + b)) = b := by decide
    exact hz (M u s) (M v s)
  · by_cases hrv : r = v
    · rw [hrv, hM3 v, ite_eq_right hvu]
      rw [hM2 v, ite_eq_left rfl]
      rw [hM1 v, ite_eq_right hvu, hM1 u, ite_eq_left rfl]
      rw [Equiv.swap_apply_right u v]
      have hz : ∀ a b : ZMod 2, b + (a + b) = a := by decide
      exact hz (M u s) (M v s)
    · rw [hM3 r, ite_eq_right hru, hM2 r, ite_eq_right hrv, hM1 r, ite_eq_right hru,
        Equiv.swap_apply_of_ne_of_ne hru hrv]

theorem swap_eq_iff {α : Type} [DecidableEq α] (u v x y : α) :
    Equiv.swap u v x = y ↔ x = Equiv.swap u v y := by
  constructor
  · intro h
    rw [← h, Equiv.swap_apply_self]
  · intro h
    rw [h, Equiv.swap_apply_self]

theorem perm_reduce {n : ℕ} (k : ℕ) :
    ∀ (π : Fin n → Fin n) (M : BMat n),
      Function.Injective π →
      (∀ i s, M i s = if i = π s then 1 else 0) →
      (Finset.univ.filter (fun x => π x ≠ x)).card ≤ k →
      ∃ ps : List (Fin n × Fin n), ps.length ≤ 3*k ∧ execPairs M ps = 1 := by
  induction k with
  | zero =>
      intro π M hπinj hM hcard
      have hfix : ∀ x, π x = x := by
        intro x
        by_contra hx
        have hxmem : x ∈ Finset.univ.filter (fun x => π x ≠ x) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
        have hpos : 0 < (Finset.univ.filter (fun x => π x ≠ x)).card :=
          Finset.card_pos.mpr ⟨x, hxmem⟩
        omega
      have hM1 : M = 1 := by
        apply Matrix.ext
        intro i s
        rw [hM i s, hfix s, Matrix.one_apply]
      refine ⟨[], Nat.zero_le _, ?_⟩
      exact hM1
  | succ k ih =>
      intro π M hπinj hM hcard
      by_cases hfix : ∀ x, π x = x
      · have hM1 : M = 1 := by
          apply Matrix.ext
          intro i s
          rw [hM i s, hfix s, Matrix.one_apply]
        refine ⟨[], Nat.zero_le _, ?_⟩
        exact hM1
      · have hex : ∃ x, π x ≠ x := by
          by_contra h
          apply hfix
          intro x
          by_contra hx
          exact h ⟨x, hx⟩
        obtain ⟨i₀, hi₀⟩ := hex
        have huv : i₀ ≠ π i₀ := Ne.symm hi₀
        set π' : Fin n → Fin n := fun s => Equiv.swap i₀ (π i₀) (π s) with hπ'_def
        have hπ'_apply : ∀ s, π' s = Equiv.swap i₀ (π i₀) (π s) := fun s => rfl
        have hπ'inj : Function.Injective π' := by
          intro a b hab
          apply hπinj
          have h1 : Equiv.swap i₀ (π i₀) (π a) = Equiv.swap i₀ (π i₀) (π b) := by
            rw [← hπ'_apply a, ← hπ'_apply b]
            exact hab
          exact (Equiv.swap i₀ (π i₀)).injective h1
        have hM' : ∀ r s, execPairs M [(π i₀, i₀), (i₀, π i₀), (π i₀, i₀)] r s =
            if r = π' s then 1 else 0 := by
          intro r s
          calc
            execPairs M [(π i₀, i₀), (i₀, π i₀), (π i₀, i₀)] r s
                = M (Equiv.swap i₀ (π i₀) r) s :=
                  execPairs_swap M i₀ (π i₀) huv r s
            _ = (if Equiv.swap i₀ (π i₀) r = π s then (1 : ZMod 2) else 0) :=
                  hM (Equiv.swap i₀ (π i₀) r) s
            _ = (if r = π' s then (1 : ZMod 2) else 0) := by
                  refine z2_ite_congr ?_
                  rw [hπ'_apply s]
                  exact swap_eq_iff i₀ (π i₀) r (π s)
        have hπ'i0 : π' i₀ = i₀ := by
          rw [hπ'_apply]
          exact Equiv.swap_apply_right i₀ (π i₀)
        have hi₀_mem : i₀ ∈ Finset.univ.filter (fun x => π x ≠ x) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
        have hsub : (Finset.univ.filter (fun x => π' x ≠ x)) ⊆
            (Finset.univ.filter (fun x => π x ≠ x)).erase i₀ := by
          intro x hxNF
          have hx : π' x ≠ x := (Finset.mem_filter.mp hxNF).2
          have hxi0_ne : x ≠ i₀ := by
            intro hxieq
            have hπ'x : π' x = x := by
              rw [hxieq]
              exact hπ'i0
            exact hx hπ'x
          refine Finset.mem_erase.mpr
            ⟨hxi0_ne, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩⟩
          intro hxπ
          have hx_not_pi : x ≠ π i₀ := by
            intro hxi
            have h1 : π (π i₀) = π i₀ := by
              rw [← hxi]
              exact hxπ
            have h2 : π i₀ = i₀ := hπinj h1
            exact hi₀ h2
          have hπ'x_eq : π' x = x := by
            rw [hπ'_apply, hxπ]
            exact Equiv.swap_apply_of_ne_of_ne hxi0_ne hx_not_pi
          exact hx hπ'x_eq
        have hcard' : (Finset.univ.filter (fun x => π' x ≠ x)).card ≤ k := by
          have c1 := Finset.card_le_card hsub
          have c2 := Finset.card_erase_of_mem hi₀_mem
          have hpos : 0 < (Finset.univ.filter (fun x => π x ≠ x)).card :=
            Finset.card_pos.mpr ⟨i₀, hi₀_mem⟩
          omega
        obtain ⟨ps', hlen', hend'⟩ :=
          ih π' (execPairs M [(π i₀, i₀), (i₀, π i₀), (π i₀, i₀)]) hπ'inj hM' hcard'
        refine ⟨[(π i₀, i₀), (i₀, π i₀), (π i₀, i₀)] ++ ps', ?_, ?_⟩
        · have hl_list : ([(π i₀, i₀), (i₀, π i₀), (π i₀, i₀)] ++ ps').length =
              ps'.length + 3 := by
            simp only [List.length_append, List.length_cons, List.length_nil]
            ring
          rw [hl_list]
          omega
        · exact (execPairs_append M _ ps').trans hend'

theorem exists_gates_of_exec {n : ℕ} (A : BMat n) (ps : List (Fin n × Fin n))
    (h : execPairs A ps = 1) :
    ∃ gs : List (Cnot (Fin n)), gs.length ≤ ps.length ∧ circuitParity gs = A := by
  refine ⟨(toGates ps).reverse, ?_, ?_⟩
  · rw [List.length_reverse]
    exact toGates_length ps
  · have hc : circuitParity (toGates ps) * A = 1 := by
      rw [← execPairs_eq_circuit]
      exact h
    exact QatlibQuantumCircuits.LinearCnot03.synthesize_reverse (toGates ps) A hc

theorem synthesis_word_aux {n m q : ℕ} (hn16 : 16 ≤ n) (hm : 0 < m) (hq : 0 < q)
    (hqm : n ≤ q*m) (hjm : ∀ j, j < q → j*m < n) (hm2n : m*2^m ≤ n)
    (A : BMat n) (hA : ∃ W : BMat n, A * W = 1) :
    ∃ gs : List (Cnot (Fin n)), gs.length ≤ 9*(q*n) ∧ circuitParity gs = A := by
  obtain ⟨ps_fwd, rowOf, Q, Flen, F1disj, F2cov, F3rowQ, F4surj, F5pre, F6blk, F7inj⟩ :=
    forward_rowOf_spec (n := n) (m := m) (q := q) hm hqm A hA
  set M_fwd := execPairs A ps_fwd with hM_fwd_def
  have hrowPre_fwd : ∀ j, j < q → ∀ s ∈ blk n m j, ∀ c : Fin n, c.val < j*m →
      M_fwd (rowOf j s) c = 0 := F5pre
  have hrowBlk_fwd : ∀ j, j < q → ∀ s ∈ blk n m j, ∀ s' ∈ blk n m j,
      M_fwd (rowOf j s) s' = if s' = s then 1 else 0 := F6blk
  have hBlkGoodL : ∀ l, ∃ s : Fin n, (l < q → s ∈ blk n m l) := by
    intro l
    by_cases hl : l < q
    · obtain ⟨s, hs⟩ := blk_nonempty hm (hjm l hl)
      exact ⟨s, fun _ => hs⟩
    · exact ⟨⟨0, by omega⟩, fun hl' => absurd hl' hl⟩
  set sCh : ℕ → Fin n := fun l => Classical.choose (hBlkGoodL l) with hsCh_def
  have hsCh_mem : ∀ l, l < q → sCh l ∈ blk n m l := by
    intro l hl
    exact Classical.choose_spec (hBlkGoodL l) hl
  set rFun : ℕ → Fin n := fun j => rowOf (j+1) (sCh (j+1)) with hrFun_def
  have hrFun_spec : ∀ j, j < q - 1 → rFun j ∈ Q (j+1) := by
    intro j hj
    show rowOf (j+1) (sCh (j+1)) ∈ Q (j+1)
    exact F3rowQ (j+1) (by omega : j + 1 < q) (sCh (j+1)) (hsCh_mem (j+1) (by omega : j + 1 < q))
  have hI2_init : ∀ j, 0 ≤ j → j < q → ∀ s ∈ blk n m j, ∀ c' : Fin n,
      M_fwd (rowOf j s) c' = M_fwd (rowOf j s) c' := by
    intro j _ _ s _ c'
    rfl
  obtain ⟨ps_b1, B1, B2, B3, B4⟩ :=
    backLoop_spec M_fwd Q rowOf rFun F1disj F2cov F3rowQ F4surj hrowPre_fwd
      hrowBlk_fwd F7inj hrFun_spec (q - 1) 0 M_fwd (by omega : 0 + (q - 1) < q) hI2_init
  set M_b1 := execPairs M_fwd ps_b1 with hM_b1_def
  have hq1_lt : q - 1 < q := by omega
  have hB1 : ∀ j, j < q - 1 → ∀ s ∈ blk n m j, ∀ i : Fin n,
      M_b1 i s = if i = rowOf j s then 1 else 0 := by
    intro j hj s hs i
    exact B1 j (by omega : 0 ≤ j) (by omega : j < 0 + (q - 1)) s hs i
  have hB2_last : ∀ s ∈ blk n m (q-1), ∀ c' : Fin n,
      M_b1 (rowOf (q-1) s) c' = M_fwd (rowOf (q-1) s) c' := by
    intro s hs c'
    exact B2 (q-1) (by omega : 0 + (q - 1) ≤ q - 1) (by omega : q - 1 < q) s hs c'
  set Tset_last := (Finset.range (q-1)).biUnion Q with hTset_last_def
  set cols_last := (blk n m (q-1)).toList with hcols_last_def
  set ps_last := clearNaive (rowOf (q-1)) Tset_last cols_last M_b1 with hps_last_def
  set M_last := execPairs M_b1 ps_last with hM_last_def
  have hTQ_last : ∀ t ∈ Tset_last, t ∉ Q (q-1) := by
    intro t htT
    exact not_mem_Q_of_mem_biUnion F1disj hq1_lt htT
  have hcols_last_nd : cols_last.Nodup := by
    rw [hcols_last_def]
    exact Finset.nodup_toList _
  have hcols_last_mem : ∀ c ∈ cols_last, c ∈ blk n m (q-1) := by
    intro c hc
    have hc' : c ∈ (blk n m (q-1)).toList := hc
    exact Finset.mem_toList.mp hc'
  have hunit_cols_last : ∀ c ∈ cols_last, ∀ s' ∈ blk n m (q-1),
      M_b1 (rowOf (q-1) c) s' = if s' = c then 1 else 0 := by
    intro c hc s' hs'
    exact (hB2_last c (hcols_last_mem c hc) s').trans
      (hrowBlk_fwd (q-1) hq1_lt c (hcols_last_mem c hc) s' hs')
  have hrow_unit_b1 : ∀ c ∈ blk n m (q-1), ∀ s' ∈ blk n m (q-1),
      M_b1 (rowOf (q-1) c) s' = if s' = c then 1 else 0 := by
    intro c hc s' hs'
    exact (hB2_last c hc s').trans (hrowBlk_fwd (q-1) hq1_lt c hc s' hs')
  have hlast_pre : ∀ (i : Fin n) (c : Fin n), c.val < (q-1)*m → M_last i c = M_b1 i c := by
    intro i c hc
    have hctrl : ∀ c' ∈ cols_last, M_b1 (rowOf (q-1) c') c = 0 := by
      intro c' hc'
      exact (hB2_last c' (hcols_last_mem c' hc') c).trans
        (hrowPre_fwd (q-1) hq1_lt c' (hcols_last_mem c' hc') c hc)
    exact clearNaive_col_preserve (rowOf (q-1)) Tset_last cols_last c M_b1 hctrl i
  have hlast_early : ∀ j, j < q - 1 → ∀ s ∈ blk n m j, ∀ i : Fin n,
      M_last i s = if i = rowOf j s then 1 else 0 := by
    intro j hj s hs i
    have hs_lt : s.val < (q-1)*m := by
      have hsb := (mem_blk n m j s).mp hs
      have hmul : (j+1)*m ≤ (q-1)*m := Nat.mul_le_mul (by omega : j + 1 ≤ q - 1) (Nat.le_refl m)
      rw [mul_succ_eq] at hmul
      omega
    exact (hlast_pre i s hs_lt).trans (hB1 j hj s hs i)
  have hz_last_T : ∀ t ∈ Tset_last, ∀ s ∈ blk n m (q-1), M_last t s = 0 := by
    intro t ht s hs
    have hs_mem : s ∈ cols_last := by
      have hs' : s ∈ (blk n m (q-1)).toList := Finset.mem_toList.mpr hs
      exact hs'
    exact clearNaive_col_zero (rowOf (q-1)) Tset_last (Q (q-1)) hTQ_last
      (F3rowQ (q-1) hq1_lt) cols_last M_b1 hcols_last_nd hcols_last_mem
      hunit_cols_last t ht s hs_mem
  have hout_last : ∀ i, i ∉ Tset_last → ∀ s, M_last i s = M_b1 i s := by
    intro i hiT s
    exact clearNaive_outside (rowOf (q-1)) Tset_last cols_last M_b1 i hiT s
  have hM_last_last : ∀ i, ∀ s ∈ blk n m (q-1),
      M_last i s = if i = rowOf (q-1) s then 1 else 0 := by
    intro i s hs
    by_cases hiT : i ∈ Tset_last
    · have hzero : M_last i s = 0 := hz_last_T i hiT s hs
      have hne : i ≠ rowOf (q-1) s := by
        intro h
        apply hTQ_last i hiT
        rw [h]
        exact F3rowQ (q-1) hq1_lt s hs
      exact hzero.trans (ite_eq_right hne).symm
    · have hiT' : i ∉ (Finset.range (q-1)).biUnion Q := hiT
      have hother : ∀ l, l < q → q - 1 < l → i ∈ Q l → M_b1 i s = 0 := by
        intro l _hlq hlt _hiQl
        exact False.elim (by omega : False)
      exact (hout_last i hiT s).trans
        (row_val_of_mem_Q_notT (M := M_b1) (rowOf := rowOf) F1disj F4surj (F3rowQ (q-1) hq1_lt s hs) hq1_lt hs
          (fun (s₀ s' : Fin n) (hs₀ : s₀ ∈ blk n m (q - 1)) (hs' : s' ∈ blk n m (q - 1)) =>
            hrow_unit_b1 s₀ hs₀ s' hs') (F7inj (q-1) hq1_lt) i hiT' (F2cov i) hother)
  have hmem_blk_div : ∀ s : Fin n, s ∈ blk n m (s.val/m) := by
    intro s
    have hdiv := Nat.div_add_mod' s.val m
    have hmod := Nat.mod_lt s.val hm
    rw [mem_blk]
    exact ⟨by omega, by omega⟩
  have hdiv_lt : ∀ s : Fin n, s.val / m < q := by
    intro s
    have hslt : s.val < q*m := by
      have hs := s.isLt
      omega
    exact (Nat.div_lt_iff_lt_mul hm).mpr hslt
  set π : Fin n → Fin n := fun s => rowOf (s.val/m) s with hπ_def
  have hπ_apply : ∀ s, π s = rowOf (s.val/m) s := fun s => rfl
  have hM_last_pi : ∀ i s, M_last i s = if i = π s then 1 else 0 := by
    intro i s
    rw [hπ_apply s]
    by_cases hlast : s.val / m < q - 1
    · exact hlast_early (s.val/m) hlast s (hmem_blk_div s) i
    · have hjq : s.val / m = q - 1 := by
        have hjs := hdiv_lt s
        omega
      have hs_blk : s ∈ blk n m (q-1) := by
        rw [← hjq]
        exact hmem_blk_div s
      rw [hjq]
      exact hM_last_last i s hs_blk
  have hπinj : Function.Injective π := by
    intro a b hab
    rw [hπ_apply a, hπ_apply b] at hab
    have ha_q : a.val / m < q := hdiv_lt a
    have hb_q : b.val / m < q := hdiv_lt b
    have hQa : rowOf (a.val/m) a ∈ Q (a.val/m) := F3rowQ (a.val/m) ha_q a (hmem_blk_div a)
    have hQb : rowOf (b.val/m) b ∈ Q (b.val/m) := F3rowQ (b.val/m) hb_q b (hmem_blk_div b)
    have hQb' : rowOf (b.val/m) b ∈ Q (a.val/m) := by
      rw [← hab]
      exact hQa
    have hblk_eq : a.val / m = b.val / m :=
      F1disj (a.val/m) (b.val/m) (rowOf (b.val/m) b) ha_q hb_q hQb' hQb
    have ha_eq : rowOf (a.val/m) a = rowOf (a.val/m) b := by
      rw [hab, hblk_eq]
    have hb_blk' : b ∈ blk n m (a.val/m) := by
      rw [hblk_eq]
      exact hmem_blk_div b
    exact F7inj (a.val/m) ha_q a b (hmem_blk_div a) hb_blk' ha_eq
  have hcard_le_n : (Finset.univ.filter (fun x => π x ≠ x)).card ≤ n := by
    have h1 := Finset.card_le_card (Finset.subset_univ (Finset.univ.filter (fun x => π x ≠ x)))
    have h2 : (Finset.univ : Finset (Fin n)).card = n := by simp
    omega
  obtain ⟨ps_perm, plen, pend⟩ := perm_reduce n π M_last hπinj hM_last_pi hcard_le_n
  have hexec : execPairs A (ps_fwd ++ (ps_b1 ++ (ps_last ++ ps_perm))) = 1 := by
    have e1 : execPairs A (ps_fwd ++ (ps_b1 ++ (ps_last ++ ps_perm))) =
        execPairs M_fwd (ps_b1 ++ (ps_last ++ ps_perm)) :=
      execPairs_append A ps_fwd (ps_b1 ++ (ps_last ++ ps_perm))
    have e2 : execPairs M_fwd (ps_b1 ++ (ps_last ++ ps_perm)) =
        execPairs M_b1 (ps_last ++ ps_perm) :=
      execPairs_append M_fwd ps_b1 (ps_last ++ ps_perm)
    have e3 : execPairs M_b1 (ps_last ++ ps_perm) = execPairs M_last ps_perm :=
      execPairs_append M_b1 ps_last ps_perm
    exact e1.trans (e2.trans (e3.trans pend))
  obtain ⟨gs, hgs_len, hgs_par⟩ :=
    exists_gates_of_exec A (ps_fwd ++ (ps_b1 ++ (ps_last ++ ps_perm))) hexec
  refine ⟨gs, ?_, hgs_par⟩
  simp only [List.length_append] at hgs_len
  have hB_fwd : ps_fwd.length ≤ 2*(q*n) := by
    calc
      ps_fwd.length ≤ q * (n + m * 2^m) := Flen
      _ ≤ q * (2*n) := Nat.mul_le_mul (Nat.le_refl q) (by omega : n + m * 2 ^ m ≤ 2 * n)
      _ = 2*(q*n) := by ring
  have hB_b1 : ps_b1.length ≤ 3*(q*n) := by
    have hm_le2 : 2*(m*2^m) ≤ 2*n := Nat.mul_le_mul (Nat.le_refl 2) hm2n
    have hstep1 : 2*m*2^m + n ≤ 3*n := by
      calc
        2*m*2^m + n = 2*(m*2^m) + n := by ring
        _ ≤ 2*n + n := Nat.add_le_add hm_le2 (Nat.le_refl n)
        _ = 3*n := by ring
    calc
      ps_b1.length ≤ (q-1) * (2*m*2^m + n) := B4
      _ ≤ q * (3*n) := Nat.mul_le_mul (by omega : q - 1 ≤ q) hstep1
      _ = 3*(q*n) := by ring
  have hlast_le : ps_last.length ≤ q*n := by
    have hclen : ps_last.length ≤ cols_last.length * Tset_last.card :=
      clearNaive_len (rowOf (q-1)) Tset_last cols_last M_b1
    have hcols_len_le : cols_last.length ≤ m := by
      calc
        cols_last.length = (blk n m (q-1)).card := by
          rw [hcols_last_def]
          exact Finset.length_toList _
        _ ≤ m := card_blk_le n m (q-1)
    have hTset_card_le : Tset_last.card ≤ n := by
      have h := Finset.card_le_card (Finset.subset_univ Tset_last)
      have h2 : (Finset.univ : Finset (Fin n)).card = n := by simp
      omega
    have hm_lt : m < (2:ℕ)^m := Nat.lt_two_pow_self
    have hm_le : m ≤ (2:ℕ)^m := Nat.le_of_lt hm_lt
    have hm_le_q : m ≤ q := by
      have hchain : m*m ≤ m*q := by
        calc
          m*m ≤ m * (2:ℕ)^m := Nat.mul_le_mul (Nat.le_refl m) hm_le
          _ ≤ n := hm2n
          _ ≤ m*q := by
            rw [Nat.mul_comm m q]
            exact hqm
      exact Nat.le_of_mul_le_mul_left hchain hm
    calc
      ps_last.length ≤ cols_last.length * Tset_last.card := hclen
      _ ≤ m * n := Nat.mul_le_mul hcols_len_le hTset_card_le
      _ ≤ q * n := Nat.mul_le_mul hm_le_q (Nat.le_refl n)
  have hn_qn : n ≤ q*n := by
    have h1qn := Nat.mul_le_mul (by omega : (1:ℕ) ≤ q) (Nat.le_refl n)
    omega
  have hadd1 : ps_last.length + ps_perm.length ≤ q*n + 3*n := Nat.add_le_add hlast_le plen
  have hadd2 : ps_b1.length + (ps_last.length + ps_perm.length) ≤
      3*(q*n) + (q*n + 3*n) := Nat.add_le_add hB_b1 hadd1
  have hadd3 : ps_fwd.length + (ps_b1.length + (ps_last.length + ps_perm.length)) ≤
      2*(q*n) + (3*(q*n) + (q*n + 3*n)) := Nat.add_le_add hB_fwd hadd2
  have hsum_eq : 2*(q*n) + (3*(q*n) + (q*n + 3*n)) = 6*(q*n) + 3*n := by ring
  have h3n : 3*n ≤ 3*(q*n) := Nat.mul_le_mul (Nat.le_refl 3) hn_qn
  have hsum9 : 6*(q*n) + 3*n ≤ 9*(q*n) := by
    calc
      6*(q*n) + 3*n ≤ 6*(q*n) + 3*(q*n) := Nat.add_le_add (Nat.le_refl _) h3n
      _ = 9*(q*n) := by ring
  have hmain_le : ps_fwd.length + (ps_b1.length + (ps_last.length + ps_perm.length)) ≤
      6*(q*n) + 3*n := by
    rw [← hsum_eq]
    exact hadd3
  exact hgs_len.trans (hmain_le.trans hsum9)

theorem synthesis_word_wc {n : ℕ} (hn : 16 ≤ n) (A : BMat n) (hA : ∃ W : BMat n, A * W = 1) :
    ∃ gs : List (Cnot (Fin n)),
      gs.length ≤ 9 * (((n - 1)/(Nat.log 2 n / 4) + 1) * n) ∧ circuitParity gs = A := by
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = Nat.log 2 n / 4 := ⟨Nat.log 2 n / 4, rfl⟩
  obtain ⟨q, hq_def⟩ : ∃ q : ℕ, q = (n - 1)/m + 1 := ⟨(n - 1)/m + 1, rfl⟩
  have hn0 : n ≠ 0 := by omega
  have h24 : (2:ℕ)^4 = 16 := by norm_num
  have hle4 : (2:ℕ)^4 ≤ n := by
    rw [h24]
    omega
  have hL4 : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide : (1:ℕ) < 2) hle4
  have hm_pos : 0 < m := by
    rw [hm_def]
    omega
  have hq_pos : 0 < q := by
    rw [hq_def]
    exact Nat.add_one_pos _
  have h4mL : 4*m ≤ Nat.log 2 n := by
    rw [hm_def]
    omega
  have hm2n : m*2^m ≤ n := by
    have hp4 : (2:ℕ)^(4*m) = ((2:ℕ)^m)^4 := by
      rw [Nat.mul_comm 4 m]
      exact pow_mul (2:ℕ) m 4
    have hP4n : ((2:ℕ)^m)^4 ≤ n := by
      rw [← hp4]
      exact (Nat.pow_le_pow_right (by decide : (2:ℕ) > 0) h4mL).trans
        (Nat.pow_log_le_self 2 hn0)
    have hP1 : (1:ℕ) ≤ (2:ℕ)^m :=
      Nat.pow_le_pow_right (by decide : (2:ℕ) > 0) (by omega : (0:ℕ) ≤ m)
    have hm_lt : m < (2:ℕ)^m := Nat.lt_two_pow_self
    have hm_le : m ≤ (2:ℕ)^m := Nat.le_of_lt hm_lt
    have h1 : m * (2:ℕ)^m ≤ ((2:ℕ)^m) * ((2:ℕ)^m) := Nat.mul_le_mul hm_le (Nat.le_refl _)
    have hsq : (1:ℕ) ≤ ((2:ℕ)^m) * ((2:ℕ)^m) := by
      have hh := Nat.mul_le_mul hP1 hP1
      omega
    have hmulPP0 := Nat.mul_le_mul (Nat.le_refl (((2:ℕ)^m) * ((2:ℕ)^m))) hsq
    have hmulPP : ((2:ℕ)^m) * ((2:ℕ)^m) ≤
        (((2:ℕ)^m) * ((2:ℕ)^m)) * (((2:ℕ)^m) * ((2:ℕ)^m)) := by
      omega
    calc
      m * (2:ℕ)^m ≤ ((2:ℕ)^m) * ((2:ℕ)^m) := h1
      _ ≤ (((2:ℕ)^m) * ((2:ℕ)^m)) * (((2:ℕ)^m) * ((2:ℕ)^m)) := hmulPP
      _ = ((2:ℕ)^m)^4 := by ring
      _ ≤ n := hP4n
  have hqm : n ≤ q*m := by
    have hdiv := Nat.div_add_mod' (n-1) m
    have hmod := Nat.mod_lt (n-1) hm_pos
    have hqm_mul : q*m = (n-1)/m*m + m := by
      rw [hq_def]
      ring
    rw [hqm_mul]
    omega
  have hjm : ∀ j, j < q → j*m < n := by
    intro j hj
    have hj' : j ≤ (n-1)/m := by
      rw [hq_def] at hj
      omega
    have hmul : j*m ≤ (n-1)/m * m := Nat.mul_le_mul hj' (Nat.le_refl m)
    have hdiv := Nat.div_add_mod' (n-1) m
    omega
  have hfin := synthesis_word_aux hn hm_pos hq_pos hqm hjm hm2n A hA
  rw [hq_def, hm_def] at hfin
  exact hfin

theorem synthesis_bound_wc {n : ℕ} (hn : 16 ≤ n) (A : BMat n) (hA : ∃ W : BMat n, A * W = 1) :
    QatlibQuantumCircuits.LinearCnot03.WorstCase.shortestSynthesisLength n A ≤
      9 * (((n - 1)/(Nat.log 2 n / 4) + 1) * n) := by
  obtain ⟨gs, hlen, hpar⟩ := synthesis_word_wc hn A hA
  have hmem : gs.length ∈ {k : ℕ | ∃ gs' : List (Cnot (Fin n)),
      gs'.length = k ∧ circuitParity gs' = A} := ⟨gs, rfl, hpar⟩
  unfold QatlibQuantumCircuits.LinearCnot03.WorstCase.shortestSynthesisLength
  exact (Nat.sInf_le hmem).trans hlen

theorem worstCase_le {n : ℕ} (hn : 16 ≤ n) :
    QatlibQuantumCircuits.LinearCnot03.WorstCase.worstCaseSynthesisLength n ≤
      9 * (((n - 1)/(Nat.log 2 n / 4) + 1) * n) := by
  unfold QatlibQuantumCircuits.LinearCnot03.WorstCase.worstCaseSynthesisLength
  apply Finset.sup_le
  intro A _
  have hAv : (↑A : BMat n) * A.inv = 1 := A.val_inv
  exact synthesis_bound_wc hn (↑A : BMat n) ⟨A.inv, hAv⟩

def stripNone {n : ℕ} (l : List (Option (Fin n × Fin n))) : List (Fin n × Fin n) :=
  match l with
  | [] => []
  | none :: t => stripNone t
  | some p :: t => p :: stripNone t

theorem stripNone_ofFn_none {n : ℕ} (k : ℕ) :
    stripNone (List.ofFn (fun _ : Fin k => (none : Option (Fin n × Fin n)))) = [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [List.ofFn_succ]
      exact ih

theorem toGates_map_pair {n : ℕ} (gs : List (Cnot (Fin n))) :
    toGates (gs.map (fun g => (g.control, g.target))) = gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
      rw [List.map_cons]
      show toGates ((g.control, g.target) :: gs.map (fun g' => (g'.control, g'.target))) = g :: gs
      have hpair : pairGate (g.control, g.target) = some g := by
        unfold pairGate
        rw [dite_eq_right g.distinct]
      have hstep : toGates ((g.control, g.target) ::
          gs.map (fun g' => (g'.control, g'.target))) =
          g :: toGates (gs.map (fun g' => (g'.control, g'.target))) := by
        unfold toGates
        rw [List.filterMap_cons, hpair]
      exact hstep.trans (by rw [ih])

theorem exists_ofFn_stripNone {n : ℕ} (L : ℕ) :
    ∀ ps : List (Fin n × Fin n), ps.length ≤ L →
      ∃ w : Fin L → Option (Fin n × Fin n), stripNone (List.ofFn w) = ps := by
  induction L with
  | zero =>
      intro ps hL
      have hnil : ps = [] := List.eq_nil_of_length_eq_zero (by omega : ps.length = 0)
      subst ps
      refine ⟨fun i => Fin.elim0 i, ?_⟩
      rw [List.ofFn_zero]
      rfl
  | succ k ih =>
      intro ps hL
      cases ps with
      | nil =>
          refine ⟨fun _ : Fin (k+1) => none, ?_⟩
          exact stripNone_ofFn_none (k+1)
      | cons p t =>
          have htL : t.length ≤ k := by
            simp only [List.length_cons] at hL
            omega
          obtain ⟨w', hw'⟩ := ih t htL
          refine ⟨fun i => Fin.cases (some p) w' i, ?_⟩
          rw [List.ofFn_succ]
          show p :: stripNone (List.ofFn w') = p :: t
          exact congrArg (fun l => p :: l) hw'

theorem circuitParity_mul_rev {n : ℕ} (gs : List (Cnot (Fin n))) :
    circuitParity gs * circuitParity gs.reverse = 1 := by
  have h := circuitParity_rev_mul gs.reverse
  rw [List.reverse_reverse] at h
  exact h

def glOfWord {n : ℕ} (L : ℕ) (w : Fin L → Option (Fin n × Fin n)) :
    Matrix.GeneralLinearGroup (Fin n) (ZMod 2) :=
  ⟨circuitParity (toGates (stripNone (List.ofFn w))),
    circuitParity (toGates (stripNone (List.ofFn w))).reverse,
    circuitParity_mul_rev _, circuitParity_rev_mul _⟩

theorem card_GL_upper {n : ℕ} (L : ℕ)
    (hL : ∀ A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2),
      ∃ gs : List (Cnot (Fin n)), gs.length ≤ L ∧ circuitParity gs = (↑A : BMat n)) :
    Fintype.card (Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) ≤ (n*n + 1)^L := by
  have hF : Function.Surjective (glOfWord (n := n) L) := by
    intro A
    obtain ⟨gs, hgsL, hgsC⟩ := hL A
    set ps := gs.map (fun g => (g.control, g.target)) with hps_def
    have hps_len : ps.length ≤ L := by
      rw [hps_def, List.length_map]
      exact hgsL
    have hps_gates : toGates ps = gs := by
      rw [hps_def]
      exact toGates_map_pair gs
    obtain ⟨w, hw⟩ := exists_ofFn_stripNone L ps hps_len
    refine ⟨w, ?_⟩
    apply Units.ext
    show circuitParity (toGates (stripNone (List.ofFn w))) = (↑A : BMat n)
    rw [hw, hps_gates]
    exact hgsC
  have h := Fintype.card_le_of_surjective (glOfWord (n := n) L) hF
  have hWcard : Fintype.card (Fin L → Option (Fin n × Fin n)) = (n*n + 1)^L := by
    simp only [Fintype.card_fun, Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  rw [hWcard] at h
  exact h

def Nmat {n : ℕ} (M : Matrix (Fin (n/2)) (Fin (n/2)) (ZMod 2)) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j =>
    if h : i.val < n/2 then
      if h' : n/2 ≤ j.val ∧ j.val - n/2 < n/2 then
        M ⟨i.val, h⟩ ⟨j.val - n/2, h'.2⟩
      else 0
    else 0

theorem Nmat_at {n : ℕ} (M : Matrix (Fin (n/2)) (Fin (n/2)) (ZMod 2)) {i j : Fin n}
    (hi : i.val < n/2) (hj : n/2 ≤ j.val ∧ j.val - n/2 < n/2) :
    Nmat M i j = M ⟨i.val, hi⟩ ⟨j.val - n/2, hj.2⟩ := by
  unfold Nmat
  rw [dite_eq_left hi, dite_eq_left hj]

theorem Nmat_r_zero {n : ℕ} (M : Matrix (Fin (n/2)) (Fin (n/2)) (ZMod 2)) {i j : Fin n}
    (hi : ¬ i.val < n/2) : Nmat M i j = 0 := by
  unfold Nmat
  rw [dite_eq_right hi]

theorem Nmat_c_zero {n : ℕ} (M : Matrix (Fin (n/2)) (Fin (n/2)) (ZMod 2)) {i j : Fin n}
    (hj : ¬ (n/2 ≤ j.val ∧ j.val - n/2 < n/2)) : Nmat M i j = 0 := by
  unfold Nmat
  by_cases hi : i.val < n/2
  · rw [dite_eq_left hi, dite_eq_right hj]
  · rw [dite_eq_right hi]

theorem Nmat_entry {n : ℕ} (M : Matrix (Fin (n/2)) (Fin (n/2)) (ZMod 2))
    (a b : Fin (n/2)) (ia : a.val < n) (ib : b.val + n/2 < n) :
    Nmat M ⟨a.val, ia⟩ ⟨b.val + n/2, ib⟩ = M a b := by
  have hi : (⟨a.val, ia⟩ : Fin n).val < n/2 := a.isLt
  have hj : n/2 ≤ (⟨b.val + n/2, ib⟩ : Fin n).val ∧
      (⟨b.val + n/2, ib⟩ : Fin n).val - n/2 < n/2 := by
    show n/2 ≤ b.val + n/2 ∧ b.val + n/2 - n/2 < n/2
    have hb := b.isLt
    omega
  have h' : Nmat M ⟨a.val, ia⟩ ⟨b.val + n/2, ib⟩ =
      M ⟨a.val, hi⟩ ⟨b.val + n/2 - n/2, hj.2⟩ :=
    Nmat_at M (i := (⟨a.val, ia⟩ : Fin n)) (j := (⟨b.val + n/2, ib⟩ : Fin n)) hi hj
  have ea : (⟨a.val, hi⟩ : Fin (n/2)) = a := Fin.ext rfl
  have eb : (⟨b.val + n/2 - n/2, hj.2⟩ : Fin (n/2)) = b := by
    apply Fin.ext
    show b.val + n/2 - n/2 = b.val
    omega
  exact h'.trans (by rw [ea, eb])

theorem Nmat_sq_zero {n : ℕ} (M : Matrix (Fin (n/2)) (Fin (n/2)) (ZMod 2)) :
    Nmat M * Nmat M = 0 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro k _hk
  by_cases hk : k.val < n/2
  · have h1 : Nmat M i k = 0 := Nmat_c_zero M (j := k) (by omega : ¬ (n/2 ≤ k.val ∧ k.val - n/2 < n/2))
    exact (congrArg (fun x => x * Nmat M k j) h1).trans (zero_mul _)
  · have h2 : Nmat M k j = 0 := Nmat_r_zero M hk
    exact (congrArg (fun x => Nmat M i k * x) h2).trans (mul_zero _)

theorem Nmat_add_self {n : ℕ} (M : Matrix (Fin (n/2)) (Fin (n/2)) (ZMod 2)) :
    Nmat M + Nmat M = 0 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.add_apply, Matrix.zero_apply]
  exact z2_add_self _

theorem Nmat_unit_sq {n : ℕ} (M : Matrix (Fin (n/2)) (Fin (n/2)) (ZMod 2)) :
    (1 + Nmat M) * (1 + Nmat M) = 1 := by
  calc
    (1 + Nmat M) * (1 + Nmat M) = 1 + (Nmat M + Nmat M) + Nmat M * Nmat M := by
      noncomm_ring
    _ = 1 + 0 + 0 := by rw [Nmat_add_self M, Nmat_sq_zero M]
    _ = 1 := by simp

def nilpGL {n : ℕ} (M : Matrix (Fin (n/2)) (Fin (n/2)) (ZMod 2)) :
    Matrix.GeneralLinearGroup (Fin n) (ZMod 2) :=
  ⟨1 + Nmat M, 1 + Nmat M, Nmat_unit_sq M, Nmat_unit_sq M⟩

theorem card_GL_lower {n : ℕ} :
    2 ^ ((n/2)*(n/2)) ≤ Fintype.card (Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) := by
  have hu : Function.Injective (nilpGL (n := n)) := by
    intro M₁ M₂ hEq
    have hval : (1 : BMat n) + Nmat M₁ = 1 + Nmat M₂ :=
      congrArg (fun x : Matrix.GeneralLinearGroup (Fin n) (ZMod 2) => x.val) hEq
    have hNeq : Nmat M₁ = Nmat M₂ := by
      apply Matrix.ext
      intro i j
      have h : (1 : BMat n) i j + Nmat M₁ i j = (1 : BMat n) i j + Nmat M₂ i j :=
        congrArg (fun X : BMat n => X i j) hval
      exact z2_cancel_left h
    apply Matrix.ext
    intro a b
    have hia : a.val < n := by
      have ha := a.isLt
      omega
    have hib : b.val + n/2 < n := by
      have hb := b.isLt
      omega
    have hmid : Nmat M₁ ⟨a.val, hia⟩ ⟨b.val + n/2, hib⟩ =
        Nmat M₂ ⟨a.val, hia⟩ ⟨b.val + n/2, hib⟩ :=
      congrArg (fun X : BMat n => X ⟨a.val, hia⟩ ⟨b.val + n/2, hib⟩) hNeq
    calc
      M₁ a b = Nmat M₁ ⟨a.val, hia⟩ ⟨b.val + n/2, hib⟩ :=
        (Nmat_entry M₁ a b hia hib).symm
      _ = Nmat M₂ ⟨a.val, hia⟩ ⟨b.val + n/2, hib⟩ := hmid
      _ = M₂ a b := Nmat_entry M₂ a b hia hib
  have hMcard : Fintype.card (Matrix (Fin (n/2)) (Fin (n/2)) (ZMod 2)) =
      2 ^ ((n/2)*(n/2)) := by
    have e : Matrix (Fin (n/2)) (Fin (n/2)) (ZMod 2) ≃
        (Fin (n/2) → Fin (n/2) → ZMod 2) := Equiv.refl _
    rw [Fintype.card_congr e]
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact (pow_mul (2:ℕ) (n/2) (n/2)).symm
  calc
    2 ^ ((n/2)*(n/2)) = Fintype.card (Matrix (Fin (n/2)) (Fin (n/2)) (ZMod 2)) := hMcard.symm
    _ ≤ Fintype.card (Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :=
      Fintype.card_le_of_injective (nilpGL (n := n)) hu

theorem ne_zero_of_pos_real {x : ℝ} (hx : 0 < x) : x ≠ 0 := by
  intro h
  rw [h] at hx
  simp at hx

theorem exists_word_le_worstCase {n : ℕ} (hn : 16 ≤ n)
    (A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2)) :
    ∃ gs : List (Cnot (Fin n)),
      gs.length ≤ QatlibQuantumCircuits.LinearCnot03.WorstCase.worstCaseSynthesisLength n ∧
      circuitParity gs = (↑A : BMat n) := by
  have hAv : (↑A : BMat n) * A.inv = 1 := A.val_inv
  obtain ⟨gs0, _hlen0, hpar0⟩ := synthesis_word_wc hn (↑A : BMat n) ⟨A.inv, hAv⟩
  have hS_ne : ({k : ℕ | ∃ gs : List (Cnot (Fin n)),
      gs.length = k ∧ circuitParity gs = (↑A : BMat n)} : Set ℕ).Nonempty := by
    show ∃ k : ℕ, ∃ gs : List (Cnot (Fin n)), gs.length = k ∧ circuitParity gs = (↑A : BMat n)
    exact ⟨gs0.length, gs0, rfl, hpar0⟩
  have hmem := Nat.sInf_mem hS_ne
  obtain ⟨gs, hglen, hgpar⟩ := hmem
  have hshort_le : QatlibQuantumCircuits.LinearCnot03.WorstCase.shortestSynthesisLength n
      (↑A : BMat n) ≤
      QatlibQuantumCircuits.LinearCnot03.WorstCase.worstCaseSynthesisLength n := by
    unfold QatlibQuantumCircuits.LinearCnot03.WorstCase.worstCaseSynthesisLength
    exact Finset.le_sup
      (f := fun A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2) =>
        QatlibQuantumCircuits.LinearCnot03.WorstCase.shortestSynthesisLength n (↑A : BMat n))
      (Finset.mem_univ A)
  unfold QatlibQuantumCircuits.LinearCnot03.WorstCase.shortestSynthesisLength at hshort_le
  have hgsL : gs.length ≤
      QatlibQuantumCircuits.LinearCnot03.WorstCase.worstCaseSynthesisLength n := by
    rw [hglen]
    exact hshort_le
  exact ⟨gs, hgsL, hgpar⟩

theorem upper_bigO :
    (fun n : ℕ => (QatlibQuantumCircuits.LinearCnot03.WorstCase.worstCaseSynthesisLength n : ℝ))
      =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ 2 / (Real.log (n : ℝ) / Real.log 2)) := by
  refine Asymptotics.IsBigO.of_bound 144 ?_
  rw [Filter.eventually_atTop]
  refine ⟨16, ?_⟩
  intro n hn
  set m := Nat.log 2 n / 4 with hm_def
  set q := (n - 1)/m + 1 with hq_def
  set Wc := QatlibQuantumCircuits.LinearCnot03.WorstCase.worstCaseSynthesisLength n with hWc_def
  set Lr := Real.log (n : ℝ) / Real.log 2 with hLr_def
  change ‖(Wc : ℝ)‖ ≤ 144 * ‖(n : ℝ)^2 / Lr‖
  have hn0 : n ≠ 0 := by omega
  have h24 : (2:ℕ)^4 = 16 := by norm_num
  have hle4 : (2:ℕ)^4 ≤ n := by
    rw [h24]
    omega
  have hL4 : 4 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide : (1:ℕ) < 2) hle4
  have hm_pos : 0 < m := by
    rw [hm_def]
    omega
  have h4mL : 4*m ≤ Nat.log 2 n := by
    rw [hm_def]
    omega
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hnR : (16:ℝ) ≤ (n : ℝ) := by simpa using nat_le_real hn
  have hn1 : (1:ℝ) < (n : ℝ) := by linarith
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hLr_pos : 0 < Lr := div_pos hlogn_pos hlog2
  have hLr_eq : Lr * Real.log 2 = Real.log (n : ℝ) := by
    rw [hLr_def]
    exact div_mul_cancel₀ (Real.log (n : ℝ)) (ne_zero_of_pos_real hlog2)
  have hlog_lo : (Nat.log 2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
    have hpowl : (2:ℕ)^(Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 hn0
    have hcl := nat_le_real hpowl
    have hc2 : ((2:ℝ)^(Nat.log 2 n)) ≤ (n : ℝ) := by simpa using hcl
    have hlog1 := Real.log_le_log (by positivity : (0:ℝ) < (2:ℝ)^(Nat.log 2 n)) hc2
    rw [Real.log_pow] at hlog1
    exact hlog1
  have hlog_hi : Real.log (n : ℝ) ≤ ((Nat.log 2 n : ℝ) + 1) * Real.log 2 := by
    have hpowu : n ≤ (2:ℕ)^(Nat.log 2 n + 1) :=
      Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide : (1:ℕ) < 2) n)
    have hcu0 := nat_le_real hpowu
    have hcu : (n : ℝ) ≤ ((2:ℝ)^(Nat.log 2 n + 1)) := by simpa using hcu0
    have hlog2u := Real.log_le_log (by linarith : (0:ℝ) < (n : ℝ)) hcu
    rw [Real.log_pow] at hlog2u
    simpa using hlog2u
  have hLr_low : (Nat.log 2 n : ℝ) ≤ Lr := by
    have hlo2 := hlog_lo
    rw [← hLr_eq] at hlo2
    exact le_of_mul_le_mul_right hlo2 hlog2
  have hLr_up : Lr ≤ (Nat.log 2 n : ℝ) + 1 := by
    have hhi2 := hlog_hi
    rw [← hLr_eq] at hhi2
    exact le_of_mul_le_mul_right hhi2 hlog2
  have hLr_low4 : 4*(m : ℝ) ≤ Lr := by
    have hcast4a : (4*(m : ℝ)) ≤ (Nat.log 2 n : ℝ) := by simpa using nat_le_real h4mL
    linarith
  have hLr_up8 : Lr ≤ 8*(m : ℝ) := by
    have hL4up : Nat.log 2 n ≤ 4*m + 3 := by
      rw [hm_def]
      omega
    have hcast4b : (Nat.log 2 n : ℝ) ≤ 4*(m : ℝ) + 3 := by simpa using nat_le_real hL4up
    have hmR1 : (1:ℝ) ≤ (m : ℝ) := by
      simpa using nat_le_real (by omega : (1:ℕ) ≤ m)
    linarith
  have hm_le_n : m ≤ n := by
    have h := Nat.log_le_self 2 n
    omega
  have hqm_le : q*m ≤ 2*n := by
    have hdiv := Nat.div_add_mod' (n-1) m
    have hqm_mul : q*m = (n-1)/m*m + m := by
      rw [hq_def]
      ring
    rw [hqm_mul]
    omega
  have hqmR : (q : ℝ)*(m : ℝ) ≤ 2*(n : ℝ) := by simpa using nat_le_real hqm_le
  have hLq : Lr * (q : ℝ) ≤ 16*(n : ℝ) := by
    calc
      Lr * (q : ℝ) ≤ (8*(m : ℝ)) * (q : ℝ) :=
        mul_le_mul_of_nonneg_right hLr_up8 (by positivity : (0:ℝ) ≤ (q : ℝ))
      _ = (8:ℝ) * ((q : ℝ)*(m : ℝ)) := by ring
      _ ≤ (8:ℝ) * (2*(n : ℝ)) := mul_le_mul_of_nonneg_left hqmR (by positivity : (0:ℝ) ≤ (8 : ℝ))
      _ = 16*(n : ℝ) := by ring
  have hw_le : Wc ≤ 9*(q*n) := worstCase_le hn
  have hWc_R : (Wc : ℝ) ≤ 9*((q : ℝ)*(n : ℝ)) := by simpa using nat_le_real hw_le
  have hcalcWc : (Wc : ℝ) * Lr ≤ 144 * (n : ℝ)^2 := by
    calc
      (Wc : ℝ) * Lr ≤ (9*((q : ℝ)*(n : ℝ))) * Lr :=
        mul_le_mul_of_nonneg_right hWc_R (le_of_lt hLr_pos)
      _ = (9*(n : ℝ)) * (Lr * (q : ℝ)) := by ring
      _ ≤ (9*(n : ℝ)) * (16*(n : ℝ)) :=
        mul_le_mul_of_nonneg_left hLq (by positivity : (0:ℝ) ≤ 9*(n : ℝ))
      _ = 144 * (n : ℝ)^2 := by ring
  have hWc_nonneg : (0:ℝ) ≤ (Wc : ℝ) := by positivity
  have hratio_nonneg : (0:ℝ) ≤ (n : ℝ)^2 / Lr := div_nonneg (by positivity : (0:ℝ) ≤ (n : ℝ)^2) (le_of_lt hLr_pos)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hWc_nonneg, abs_of_nonneg hratio_nonneg]
  have heqC : 144 * ((n : ℝ)^2 / Lr) = (144 * (n : ℝ)^2) / Lr := by ring
  rw [heqC]
  exact (le_div_iff₀ hLr_pos).mpr hcalcWc

theorem lower_bigO :
    (fun n : ℕ => (n : ℝ) ^ 2 / (Real.log (n : ℝ) / Real.log 2)) =O[Filter.atTop]
      (fun n : ℕ => (QatlibQuantumCircuits.LinearCnot03.WorstCase.worstCaseSynthesisLength n : ℝ)) := by
  refine Asymptotics.IsBigO.of_bound 48 ?_
  rw [Filter.eventually_atTop]
  refine ⟨16, ?_⟩
  intro n hn
  set Wc := QatlibQuantumCircuits.LinearCnot03.WorstCase.worstCaseSynthesisLength n with hWc_def
  set Lr := Real.log (n : ℝ) / Real.log 2 with hLr_def
  set K := (n/2)*(n/2) with hK_def
  change ‖(n : ℝ)^2 / Lr‖ ≤ 48 * ‖(Wc : ℝ)‖
  have hnR : (16:ℝ) ≤ (n : ℝ) := by simpa using nat_le_real hn
  have hn1 : (1:ℝ) < (n : ℝ) := by linarith
  have hn_pos : (0:ℝ) < (n : ℝ) := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hLr_pos : 0 < Lr := div_pos (Real.log_pos hn1) hlog2
  have hLr_eq : Lr * Real.log 2 = Real.log (n : ℝ) := by
    rw [hLr_def]
    exact div_mul_cancel₀ (Real.log (n : ℝ)) (ne_zero_of_pos_real hlog2)
  have hLwords : ∀ A : Matrix.GeneralLinearGroup (Fin n) (ZMod 2),
      ∃ gs : List (Cnot (Fin n)), gs.length ≤ Wc ∧ circuitParity gs = (↑A : BMat n) := by
    intro A
    exact exists_word_le_worstCase hn A
  have hlow_card := card_GL_lower (n := n)
  have hup_card := card_GL_upper (n := n) Wc hLwords
  have hpow : 2^K ≤ (n*n + 1)^Wc := le_trans hlow_card hup_card
  have hpowR0 := nat_le_real hpow
  have hpowR : (2:ℝ)^K ≤ ((n : ℝ)*(n : ℝ) + 1)^Wc := by simpa using hpowR0
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < (2:ℝ)^K) hpowR
  rw [Real.log_pow, Real.log_pow] at hlog
  have hnn_pos : (0:ℝ) < (n : ℝ)*(n : ℝ) := by nlinarith
  have h1nn : (1:ℝ) ≤ (n : ℝ)*(n : ℝ) := by nlinarith
  have hn2 : (2:ℝ) ≤ (n : ℝ) := by linarith
  have hnn0 : (0:ℝ) ≤ (n : ℝ)*(n : ℝ) := le_of_lt hnn_pos
  have hmul := mul_le_mul_of_nonneg_left hn2 hnn0
  have hprod_le : (n : ℝ)*(n : ℝ) + 1 ≤ (n : ℝ)*(n : ℝ)*(n : ℝ) := by
    calc
      (n : ℝ)*(n : ℝ) + 1 ≤ 2 * ((n : ℝ)*(n : ℝ)) := by linarith
      _ = ((n : ℝ)*(n : ℝ)) * 2 := by ring
      _ ≤ ((n : ℝ)*(n : ℝ)) * (n : ℝ) := hmul
  have hlog_ub : Real.log ((n : ℝ)*(n : ℝ) + 1) ≤ 3 * Lr * Real.log 2 := by
    have hlogx3 : Real.log ((n : ℝ)*(n : ℝ)*(n : ℝ)) =
        Real.log (n : ℝ) + Real.log (n : ℝ) + Real.log (n : ℝ) := by
      rw [Real.log_mul (ne_zero_of_pos_real hnn_pos) (ne_zero_of_pos_real hn_pos),
        Real.log_mul (ne_zero_of_pos_real hn_pos) (ne_zero_of_pos_real hn_pos)]
    calc
      Real.log ((n : ℝ)*(n : ℝ) + 1) ≤ Real.log ((n : ℝ)*(n : ℝ)*(n : ℝ)) :=
        Real.log_le_log (by linarith [hnn_pos]) hprod_le
      _ = Real.log (n : ℝ) + Real.log (n : ℝ) + Real.log (n : ℝ) := hlogx3
      _ = 3 * Real.log (n : ℝ) := by ring
      _ = 3 * Lr * Real.log 2 := by rw [← hLr_eq]; ring
  have hmul_logub := mul_le_mul_of_nonneg_left hlog_ub (by positivity : (0:ℝ) ≤ (Wc : ℝ))
  have hmain : (K : ℝ)*Real.log 2 ≤ (Wc : ℝ)*(3 * Lr * Real.log 2) := hlog.trans hmul_logub
  have hnr : (n : ℝ) ≤ 4 * ((n/2 : ℕ) : ℝ) := by
    have hnat : n ≤ 4*(n/2) := by omega
    have h1 := nat_le_real hnat
    simpa using h1
  have hmul1 : (n : ℝ)*(n : ℝ) ≤ (4*((n/2 : ℕ) : ℝ)) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right hnr (by positivity : (0:ℝ) ≤ (n : ℝ))
  have hmul2 : (4*((n/2 : ℕ) : ℝ)) * (n : ℝ) ≤
      (4*((n/2 : ℕ) : ℝ)) * (4*((n/2 : ℕ) : ℝ)) :=
    mul_le_mul_of_nonneg_left hnr (by positivity : (0:ℝ) ≤ 4*((n/2 : ℕ) : ℝ))
  have hKreal : (K : ℝ) = ((n/2 : ℕ) : ℝ) * ((n/2 : ℕ) : ℝ) := by
    rw [hK_def]
    simp
  have hn2_sq : (n : ℝ)^2 ≤ 16 * (K : ℝ) := by
    calc
      (n : ℝ)^2 = (n : ℝ)*(n : ℝ) := by ring
      _ ≤ (4*((n/2 : ℕ) : ℝ))*(4*((n/2 : ℕ) : ℝ)) := hmul1.trans hmul2
      _ = 16 * (((n/2 : ℕ) : ℝ) * ((n/2 : ℕ) : ℝ)) := by ring
      _ = 16 * (K : ℝ) := by rw [← hKreal]
  have hcancel_mul : (n : ℝ)^2 * Real.log 2 ≤ (48*((Wc : ℝ)*Lr)) * Real.log 2 := by
    calc
      (n : ℝ)^2 * Real.log 2 ≤ (16*(K : ℝ)) * Real.log 2 :=
        mul_le_mul_of_nonneg_right hn2_sq (le_of_lt hlog2)
      _ = 16 * ((K : ℝ)*Real.log 2) := by ring
      _ ≤ 16 * ((Wc : ℝ)*(3*Lr*Real.log 2)) :=
        mul_le_mul_of_nonneg_left hmain (by positivity : (0:ℝ) ≤ (16 : ℝ))
      _ = (48*((Wc : ℝ)*Lr)) * Real.log 2 := by ring
  have hn_sq_le : (n : ℝ)^2 ≤ 48*((Wc : ℝ)*Lr) := le_of_mul_le_mul_right hcancel_mul hlog2
  have hg_nonneg : (0:ℝ) ≤ (n : ℝ)^2 / Lr := div_nonneg (by positivity : (0:ℝ) ≤ (n : ℝ)^2) (le_of_lt hLr_pos)
  have hWc_nonneg : (0:ℝ) ≤ (Wc : ℝ) := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hg_nonneg, abs_of_nonneg hWc_nonneg]
  have hmul_bound : (n : ℝ)^2 ≤ (48*(Wc : ℝ)) * Lr := by
    have heqW : (48*(Wc : ℝ)) * Lr = 48*((Wc : ℝ)*Lr) := by ring
    rw [heqW]
    exact hn_sq_le
  exact (div_le_iff₀ hLr_pos).mpr hmul_bound

theorem candidate_proof : QatlibQuantumCircuits.LinearCnot03.WorstCase.Candidate := by
  unfold QatlibQuantumCircuits.LinearCnot03.WorstCase.Candidate Asymptotics.IsTheta
  exact ⟨upper_bigO, lower_bigO⟩

end QatlibQuantumCircuits.LinearCnot03.WorstCase.PMH

/-- Lemma 1 (p. 4) & Theorem 1 (p. 10): worst-case CNOT synthesis length over GL(n, F₂) is Θ(n² / log₂ n), proving both the information-theoretic Ω(n² / log n) lower bound (c002) and the block-elimination O(n² / log n) upper bound (c003). -/
public theorem QatlibQuantumCircuits.LinearCnot03.worst_case_cnot_theta_n2_div_log_n : QatlibQuantumCircuits.LinearCnot03.WorstCase.Candidate :=
  QatlibQuantumCircuits.LinearCnot03.WorstCase.PMH.candidate_proof

end C004
