/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumCircuits.Papers.TwirlMemory26.HadamardRate
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pauli-Lindblad channels, gate-frame Pauli twirling, and twirling-induced non-Markovianity

Complete formalization of Joris Kattemölle, Balázs Gulácsi, and Guido Burkard,
*Non-Markovianity induced by Pauli-twirling*, `arXiv:2602.08464v1`:

1. **Eqs. (6), (8)–(9) (`c002`)**: Arbitrary `n`-qubit symplectic inner product, exact
   Walsh–Hadamard transform inversion `p ↔ f`, and exact Pauli–Lindblad parameter inversion
   `λ ↔ f` for all `n : ℕ`.
2. **Propositions 1–2 (p. 4, `c002`)**:
   - The set of all `n`-qubit Pauli channels is the closure of generalized PL channels
     (channels with all Pauli eigenvalues nonzero).
   - An `n`-qubit Pauli channel with positive Pauli eigenvalues is channel semigroup
     Markovian (CSM) iff all its PL parameters `λ_a` (`a ≠ 0`) are nonnegative; for `n = 1`,
     this reduces to `f_j ≥ f_k f_l` for all permutations `(j, k, l)` of `(x, y, z)`.
3. **Eqs. (4)–(5), (7), (10)–(11) & Fig. 1b (`c001`, `c002`, `circuit`)**:
   - Exact single-qubit Pauli transfer matrix `T_{ab}(E) = (1/2) Tr(P_a E(P_b))`.
   - Exact Pauli twirling `E^P(ρ) = (1/4) ∑_a P_a E(P_a ρ P_a) P_a` diagonalizes `T`.
   - Exact Clifford gate-frame Pauli-twirling circuit identity
     `(1/4) ∑_a P_a^U ∘ Φ ∘ P_a = U ∘ E^P`, plus explicit Clifford verification for `√X = R_x(π/2)`.
4. **Eqs. (14)–(15) & p. 5 saturation bound (`c001`, `circuit`)**:
   - First-principles derivation of Hadamard-dephasing eigenvalues
     `f_x = f_z = e^{-a} cosh(a)`, `f_y = e^{-2a}` directly from `L_φ = (X + Z)/√2` and
     Pauli twirling, yielding Eq. (15) `λ_x = λ_z = a/2`, `λ_y = -(1/2) ln(cosh a) < 0` (CSMB).
   - Tightness proof: any qubit PL channel with `λ_x = λ_z = ℓ` satisfies
     `λ_y ≥ -(1/2) ln(cosh(2ℓ))`, saturated by Hadamard dephasing.
5. **Eqs. (16)–(19) (`c002`, `circuit`)**:
   - First-principles derivation of tilted Hadamard dephasing + relaxation via `R_y(π/4)`
     and Pauli twirling, yielding Eqs. (16)–(17) and demonstrating both CSMC (`λ_y ≥ 0`)
     and CSMB (`λ_y < 0`) regimes.
6. **Eqs. (20)–(25) (`c002`, `circuit`)**:
   - Second-order cumulant PL formulas for `R_x(ϑ)` (Eq. (20)) and exact `√X` specialization
     at `ϑ = π/2` (Eqs. (21)–(22)) exhibiting negative `λ_x < 0` in the dephasing-dominated regime.
   - QEM quasi-probability weights `w_a = (1 + e^{-2 β λ_a})/2` (Eq. (25)) and exact PEC
     cancellation `(E^P)^{-1} ∘ E^P = id` for arbitrary (including negative) PL parameters.
-/

@[expose] public section

namespace QatlibQuantumCircuits.TwirlMemory26

open Real Matrix
open scoped Matrix

set_option autoImplicit false

/-! ## Section 1: Arbitrary `n`-qubit Pauli strings, Walsh–Hadamard Eq. (6), and PL Eqs. (8)–(9) -/

/-- Binary symplectic representation `(x, z) ∈ (ZMod 2)^n × (ZMod 2)^n` of an `n`-qubit Pauli word. -/
abbrev PauliStr (n : ℕ) := (Fin n → ZMod 2) × (Fin n → ZMod 2)

/-- Symplectic inner product `⟨a, b⟩ ∈ ZMod 2` (`0` iff `P_a, P_b` commute, `1` iff they anticommute). -/
def sympInner {n : ℕ} (a b : PauliStr n) : ZMod 2 :=
  ∑ i : Fin n, (a.1 i * b.2 i + a.2 i * b.1 i)

/-- Sign character `(-1)^{⟨a, b⟩} ∈ {1, -1}`. -/
def sympSign {n : ℕ} (a b : PauliStr n) : ℝ :=
  if sympInner a b = 0 then 1 else -1

theorem sympInner_comm {n : ℕ} (a b : PauliStr n) : sympInner a b = sympInner b a := by
  unfold sympInner
  refine Finset.sum_congr rfl fun i _ => by ring

theorem sympInner_zero_right {n : ℕ} (a : PauliStr n) : sympInner a 0 = 0 := by
  simp [sympInner]

theorem sympInner_zero_left {n : ℕ} (b : PauliStr n) : sympInner 0 b = 0 := by
  simp [sympInner]

theorem sympInner_add_right {n : ℕ} (a b c : PauliStr n) :
    sympInner a (b + c) = sympInner a b + sympInner a c := by
  unfold sympInner
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
  ring

theorem sympInner_add_left {n : ℕ} (a b c : PauliStr n) :
    sympInner (a + b) c = sympInner a c + sympInner b c := by
  rw [sympInner_comm, sympInner_add_right, sympInner_comm c a, sympInner_comm c b]

theorem sympSign_comm {n : ℕ} (a b : PauliStr n) : sympSign a b = sympSign b a := by
  simp only [sympSign, sympInner_comm]

theorem sympSign_zero_right {n : ℕ} (a : PauliStr n) : sympSign a 0 = 1 := by
  simp [sympSign, sympInner_zero_right]

theorem sympSign_zero_left {n : ℕ} (b : PauliStr n) : sympSign 0 b = 1 := by
  simp [sympSign, sympInner_zero_left]

theorem sympSign_add_right {n : ℕ} (a b c : PauliStr n) :
    sympSign a (b + c) = sympSign a b * sympSign a c := by
  simp only [sympSign, sympInner_add_right]
  have hz : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases hz (sympInner a b) with h1 | h1 <;> rcases hz (sympInner a c) with h2 | h2 <;>
    simp [h1, h2, h11, h10]

theorem sympSign_add_left {n : ℕ} (a b c : PauliStr n) :
    sympSign (a + b) c = sympSign a c * sympSign b c := by
  rw [sympSign_comm, sympSign_add_right, sympSign_comm c a, sympSign_comm c b]

/-- Cardinality of `PauliStr n` is `4^n`. -/
theorem card_pauliStr (n : ℕ) : (Fintype.card (PauliStr n) : ℝ) = (4 : ℝ) ^ n := by
  simp only [PauliStr, Fintype.card_prod, Fintype.card_pi, ZMod.card]
  norm_cast
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h4 : 2 ^ n * 2 ^ n = 4 ^ n := by
    rw [← mul_pow]; norm_num
  exact h4

private theorem zmod2_eq_one_of_ne_zero (x : ZMod 2) (h : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl h
  · rfl

/-- Character orthogonality on `PauliStr n`: `∑_k (-1)^{⟨a, k⟩} = 4^n δ_{a, 0}`. -/
theorem sum_sympSign_eq {n : ℕ} (a : PauliStr n) :
    (∑ k : PauliStr n, sympSign a k) = if a = 0 then (4 : ℝ) ^ n else 0 := by
  by_cases ha : a = 0
  · subst ha
    simp only [↓reduceIte, sympSign_zero_left, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    exact card_pauliStr n
  · simp only [ha, ↓reduceIte]
    -- Find e : PauliStr n with sympInner a e = 1
    have hex : ∃ e : PauliStr n, sympInner a e = 1 := by
      have hne : (∃ i : Fin n, a.1 i ≠ 0) ∨ (∃ i : Fin n, a.2 i ≠ 0) := by
        by_contra h
        push Not at h
        apply ha
        ext i
        · exact h.1 i
        · exact h.2 i
      rcases hne with ⟨i, hi⟩ | ⟨i, hi⟩
      · refine ⟨(0, Pi.single i 1), ?_⟩
        unfold sympInner
        rw [Finset.sum_eq_single i]
        · have hi1 : a.1 i = 1 := zmod2_eq_one_of_ne_zero _ hi
          simp [hi1]
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ i) h
      · refine ⟨(Pi.single i 1, 0), ?_⟩
        unfold sympInner
        rw [Finset.sum_eq_single i]
        · have hi1 : a.2 i = 1 := zmod2_eq_one_of_ne_zero _ hi
          simp [hi1]
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro h; exact absurd (Finset.mem_univ i) h
    obtain ⟨e, he⟩ := hex
    have hse : sympSign a e = -1 := by simp [sympSign, he]
    have hshift : (∑ k : PauliStr n, sympSign a k) = ∑ k : PauliStr n, sympSign a (k + e) :=
      (Equiv.sum_comp (Equiv.addRight e) (fun k => sympSign a k)).symm
    have hneg : (∑ k : PauliStr n, sympSign a (k + e)) = -(∑ k : PauliStr n, sympSign a k) := by
      simp_rw [sympSign_add_right, hse, mul_neg, mul_one, Finset.sum_neg_distrib]
    linarith

/-- Eq. (6) forward Walsh–Hadamard transform: Pauli eigenvalues `f_a = ∑_k (-1)^{⟨a, k⟩} p_k`. -/
def pauliEigenvalue {n : ℕ} (p : PauliStr n → ℝ) (a : PauliStr n) : ℝ :=
  ∑ k : PauliStr n, sympSign a k * p k

/-- Eq. (6) inverse Walsh–Hadamard transform: Pauli probabilities `p_a = (1/4^n) ∑_k (-1)^{⟨a, k⟩} f_k`. -/
noncomputable def pauliProb {n : ℕ} (f : PauliStr n → ℝ) (a : PauliStr n) : ℝ :=
  (1 / (4 : ℝ) ^ n) * ∑ k : PauliStr n, sympSign a k * f k

/-- **Eq. (6) Walsh–Hadamard inversion (`c002`)**: `pauliProb (pauliEigenvalue p) = p` and
`pauliEigenvalue (pauliProb f) = f` for arbitrary `n`-qubit Pauli channels. -/
theorem eq6_walsh_inversion {n : ℕ} (p f : PauliStr n → ℝ) (a : PauliStr n) :
    pauliProb (pauliEigenvalue p) a = p a ∧
    pauliEigenvalue (pauliProb f) a = f a := by
  have h4ne : (4 : ℝ) ^ n ≠ 0 := by positivity
  have hchar2 : ∀ b : PauliStr n, a + b = 0 ↔ b = a := by
    intro b
    constructor
    · intro h
      have h1 : a + a = 0 := by
        ext i <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.fst_zero,
          Prod.snd_zero, Pi.zero_apply]
        · exact CharTwo.add_self_eq_zero (a.1 i)
        · exact CharTwo.add_self_eq_zero (a.2 i)
      calc b = 0 + b := (zero_add b).symm
        _ = (a + a) + b := by rw [h1]
        _ = a + (a + b) := add_assoc a a b
        _ = a + 0 := by rw [h]
        _ = a := add_zero a
    · intro h; rw [h]
      ext i <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.fst_zero,
        Prod.snd_zero, Pi.zero_apply]
      · exact CharTwo.add_self_eq_zero (a.1 i)
      · exact CharTwo.add_self_eq_zero (a.2 i)
  have hcore : ∀ g : PauliStr n → ℝ,
      (∑ k : PauliStr n, sympSign a k * ∑ b : PauliStr n, sympSign k b * g b) =
        (4 : ℝ) ^ n * g a := by
    intro g
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ b : PauliStr n,
        (∑ k : PauliStr n, sympSign a k * (sympSign k b * g b)) =
          (if b = a then (4 : ℝ) ^ n else 0) * g b := by
      intro b
      have hrew : (∑ k : PauliStr n, sympSign a k * (sympSign k b * g b)) =
          (∑ k : PauliStr n, sympSign (a + b) k) * g b := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sympSign_add_left, sympSign_comm k b, mul_assoc]
      rw [hrew, sum_sympSign_eq]
      simp only [hchar2]
    simp_rw [hinner]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba]
    · intro h; exact absurd (Finset.mem_univ a) h
  constructor
  · unfold pauliProb pauliEigenvalue
    rw [hcore p]
    field_simp [h4ne]
  · unfold pauliEigenvalue pauliProb
    have hpull : (∑ k : PauliStr n, sympSign a k * ((1 / (4 : ℝ) ^ n) * ∑ b, sympSign k b * f b)) =
        (1 / (4 : ℝ) ^ n) * ∑ k : PauliStr n, sympSign a k * ∑ b, sympSign k b * f b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hpull, hcore f]
    field_simp [h4ne]

/-- Eq. (8): Pauli eigenvalues generated by Pauli–Lindblad parameters `λ : PauliStr n → ℝ`. -/
noncomputable def plEigenvalue {n : ℕ} (lam : PauliStr n → ℝ) (a : PauliStr n) : ℝ :=
  Real.exp (-2 * ∑ k : PauliStr n, if sympInner a k = 1 then lam k else 0)

/-- Eq. (9): Pauli–Lindblad parameters recovered from positive Pauli eigenvalues `f : PauliStr n → ℝ`. -/
noncomputable def plParam {n : ℕ} (f : PauliStr n → ℝ) (a : PauliStr n) : ℝ :=
  (1 / (4 : ℝ) ^ n) * ∑ k ∈ Finset.univ.erase (0 : PauliStr n), sympSign a k * Real.log (f k)

/-- **Eqs. (8)–(9) exact bijection (`c002`)**:
For arbitrary `n : ℕ`:
1. Given any `λ` with `λ 0 = 0`, `plParam (plEigenvalue λ) a = λ a` for every `a ≠ 0`.
2. Given any `f` with `f 0 = 1` and `∀ k, 0 < f k`, `plEigenvalue (plParam f) a = f a` for every `a`. -/
theorem eq8_eq9_pl_bijection {n : ℕ} :
    (∀ (lam : PauliStr n → ℝ), lam 0 = 0 → ∀ a : PauliStr n, a ≠ 0 →
      plParam (plEigenvalue lam) a = lam a) ∧
    (∀ (f : PauliStr n → ℝ), f 0 = 1 → (∀ k, 0 < f k) → ∀ a : PauliStr n,
      plEigenvalue (plParam f) a = f a) := by
  have h4ne : (4 : ℝ) ^ n ≠ 0 := by positivity
  have hind : ∀ (x y : PauliStr n),
      (if sympInner x y = 1 then (1 : ℝ) else 0) = (1 - sympSign x y) / 2 := by
    intro x y
    unfold sympSign
    have hall : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hall (sympInner x y) with h0 | h1
    · simp [h0]
    · simp [h1]
  have hchar2 : ∀ a b : PauliStr n, a + b = 0 ↔ b = a := by
    intro a b
    constructor
    · intro h
      have h1 : a + a = 0 := by
        ext i <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.fst_zero,
          Prod.snd_zero, Pi.zero_apply]
        · exact CharTwo.add_self_eq_zero (a.1 i)
        · exact CharTwo.add_self_eq_zero (a.2 i)
      calc b = 0 + b := (zero_add b).symm
        _ = (a + a) + b := by rw [h1]
        _ = a + (a + b) := add_assoc a a b
        _ = a + 0 := by rw [h]
        _ = a := add_zero a
    · intro h; rw [h]
      ext i <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Prod.fst_zero,
        Prod.snd_zero, Pi.zero_apply]
      · exact CharTwo.add_self_eq_zero (a.1 i)
      · exact CharTwo.add_self_eq_zero (a.2 i)
  constructor
  · intro lam _ a ha
    unfold plParam plEigenvalue
    have herase :
        (∑ k ∈ Finset.univ.erase (0 : PauliStr n),
          sympSign a k * Real.log (Real.exp (-2 * ∑ b : PauliStr n,
            if sympInner k b = 1 then lam b else 0))) =
        ∑ k : PauliStr n,
          sympSign a k * (-2 * ∑ b : PauliStr n, if sympInner k b = 1 then lam b else 0) := by
      simp only [Real.log_exp]
      have hsp := Finset.add_sum_erase Finset.univ
        (fun k : PauliStr n => sympSign a k * (-2 * ∑ b : PauliStr n,
          if sympInner k b = 1 then lam b else 0)) (Finset.mem_univ (0 : PauliStr n))
      have h0 : sympSign a 0 * (-2 * ∑ b : PauliStr n,
          if sympInner 0 b = 1 then lam b else 0) = 0 := by
        simp [sympInner_zero_left]
      linarith
    rw [herase]
    have hrew :
        (∑ k : PauliStr n, sympSign a k * (-2 * ∑ b : PauliStr n,
          if sympInner k b = 1 then lam b else 0)) =
        ∑ b : PauliStr n, lam b * ∑ k : PauliStr n, (sympSign (a + b) k - sympSign a k) := by
      have h1 : ∀ k : PauliStr n,
          sympSign a k * (-2 * ∑ b : PauliStr n, if sympInner k b = 1 then lam b else 0) =
          ∑ b : PauliStr n, lam b * (sympSign (a + b) k - sympSign a k) := by
        intro k
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hb : (if sympInner k b = 1 then lam b else 0) =
            lam b * (if sympInner k b = 1 then (1 : ℝ) else 0) := by split_ifs <;> ring
        rw [hb, hind k b, sympSign_add_left, sympSign_comm k b]
        ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
    rw [hrew]
    have hinner : ∀ b : PauliStr n,
        lam b * ∑ k : PauliStr n, (sympSign (a + b) k - sympSign a k) =
          if b = a then (4 : ℝ) ^ n * lam a else 0 := by
      intro b
      rw [Finset.sum_sub_distrib, sum_sympSign_eq, sum_sympSign_eq]
      simp only [hchar2, ha, ↓reduceIte, sub_zero]
      by_cases hba : b = a
      · subst hba; simp [mul_comm]
      · simp [hba]
    simp_rw [hinner]
    rw [Finset.sum_eq_single a]
    · simp only [↓reduceIte]; field_simp [h4ne]
    · intro b _ hba; simp [hba]
    · intro h; exact absurd (Finset.mem_univ a) h
  · intro f hf0 hfpos a
    unfold plEigenvalue plParam
    have hexp_eq :
        (-2 * ∑ b : PauliStr n, if sympInner a b = 1 then
          (1 / (4 : ℝ) ^ n) * ∑ k ∈ Finset.univ.erase (0 : PauliStr n),
            sympSign b k * Real.log (f k) else 0) =
        Real.log (f a) := by
      have hrew :
          (-2 * ∑ b : PauliStr n, if sympInner a b = 1 then
            (1 / (4 : ℝ) ^ n) * ∑ k ∈ Finset.univ.erase (0 : PauliStr n),
              sympSign b k * Real.log (f k) else 0) =
          (1 / (4 : ℝ) ^ n) * ∑ k ∈ Finset.univ.erase (0 : PauliStr n),
            Real.log (f k) * ∑ b : PauliStr n, (sympSign (a + k) b - sympSign k b) := by
        have h1 : ∀ b : PauliStr n,
            -2 * (if sympInner a b = 1 then
              (1 / (4 : ℝ) ^ n) * ∑ k ∈ Finset.univ.erase (0 : PauliStr n),
                sympSign b k * Real.log (f k) else 0) =
            (1 / (4 : ℝ) ^ n) * ∑ k ∈ Finset.univ.erase (0 : PauliStr n),
              Real.log (f k) * (sympSign (a + k) b - sympSign k b) := by
          intro b
          have hb : (if sympInner a b = 1 then
              (1 / (4 : ℝ) ^ n) * ∑ k ∈ Finset.univ.erase (0 : PauliStr n),
                sympSign b k * Real.log (f k) else 0) =
              (if sympInner a b = 1 then (1 : ℝ) else 0) *
                ((1 / (4 : ℝ) ^ n) * ∑ k ∈ Finset.univ.erase (0 : PauliStr n),
                  sympSign b k * Real.log (f k)) := by split_ifs <;> ring
          rw [hb, hind a b]
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sympSign_add_left, sympSign_comm b k]
          ring
        rw [Finset.mul_sum]
        simp_rw [h1]
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
      rw [hrew]
      have hinner : ∀ k ∈ Finset.univ.erase (0 : PauliStr n),
          Real.log (f k) * ∑ b : PauliStr n, (sympSign (a + k) b - sympSign k b) =
            if k = a then (4 : ℝ) ^ n * Real.log (f a) else 0 := by
        intro k hk
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
        rw [Finset.sum_sub_distrib, sum_sympSign_eq, sum_sympSign_eq]
        simp only [hchar2, hk0, ↓reduceIte, sub_zero]
        by_cases hka : k = a
        · subst hka; simp [mul_comm]
        · simp [hka]
      rw [Finset.sum_congr rfl hinner]
      by_cases ha0 : a = 0
      · subst ha0
        have hzero : (∑ k ∈ Finset.univ.erase (0 : PauliStr n),
            if k = (0 : PauliStr n) then (4 : ℝ) ^ n * Real.log (f 0) else 0) = 0 :=
          Finset.sum_eq_zero fun k hk => by simp [(Finset.mem_erase.mp hk).1]
        rw [hzero, mul_zero, hf0, Real.log_one]
      · rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte]; field_simp [h4ne]
        · intro k _ hka; simp [hka]
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨ha0, Finset.mem_univ a⟩) h
    rw [hexp_eq, Real.exp_log (hfpos a)]

/-! ## Section 2: Propositions 1 & 2 (Closure & Channel Semigroup Markovianity, p. 4, `c002`) -/

/-- **Proposition 1 (p. 4, `c002`)**: Every `n`-qubit Pauli channel `p` (`p ≥ 0, ∑ p = 1`)
is arbitrarily well approximated by a generalized PL channel (a Pauli channel whose Pauli
eigenvalues are ALL nonzero). -/
theorem prop1_pauli_channels_closure {n : ℕ} (p : PauliStr n → ℝ)
    (hnn : ∀ k, 0 ≤ p k) (hsum : (∑ k : PauliStr n, p k) = 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (p' : PauliStr n → ℝ),
      (∀ k, 0 ≤ p' k) ∧
      (∑ k : PauliStr n, p' k) = 1 ∧
      (∀ a : PauliStr n, pauliEigenvalue p' a ≠ 0) ∧
      (∀ k : PauliStr n, |p' k - p k| < δ) := by
  let f : PauliStr n → ℝ := pauliEigenvalue p
  have hf_le1 : ∀ a : PauliStr n, f a ≤ 1 := by
    intro a
    calc f a = ∑ k : PauliStr n, sympSign a k * p k := rfl
      _ ≤ ∑ k : PauliStr n, p k := Finset.sum_le_sum fun k _ => by
          unfold sympSign; split_ifs <;> linarith [hnn k]
      _ = 1 := hsum
  let B : Finset (PauliStr n) := Finset.univ.filter fun a => f a < 0
  have hex_eps : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε < δ ∧
      ∀ a : PauliStr n, (1 - ε) * f a + ε ≠ 0 := by
    by_cases hB : B.Nonempty
    · let r : PauliStr n → ℝ := fun a => (-f a) / (1 - f a)
      let m : ℝ := B.inf' hB r
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro a ha
        have hfa : f a < 0 := (Finset.mem_filter.mp ha).2
        have hden : 0 < 1 - f a := by linarith
        exact div_pos (by linarith) hden
      let ε : ℝ := min (δ / 2) (min (1 / 2) (m / 2))
      have hε_pos : 0 < ε := by positivity
      have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _)
        (lt_of_le_of_lt (min_le_left _ _) (by norm_num))
      have hε_ltδ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hε_ltm : ε < m := lt_of_le_of_lt (min_le_right _ _)
        (lt_of_le_of_lt (min_le_right _ _) (by linarith))
      refine ⟨ε, hε_pos, hε_lt1, hε_ltδ, fun a => ?_⟩
      by_cases hfa : f a < 0
      · have haB : a ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hfa⟩
        have hle : m ≤ r a := Finset.inf'_le r haB
        have hlt : ε < (-f a) / (1 - f a) := lt_of_lt_of_le hε_ltm hle
        have hden : 0 < 1 - f a := by linarith
        have hmul : ε * (1 - f a) < -f a := (lt_div_iff₀ hden).mp hlt
        linarith
      · push Not at hfa
        have : 0 ≤ (1 - ε) * f a := mul_nonneg (by linarith) hfa
        linarith
    · let ε : ℝ := min (δ / 2) (1 / 2)
      have hε_pos : 0 < ε := by positivity
      have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have hε_ltδ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      refine ⟨ε, hε_pos, hε_lt1, hε_ltδ, fun a => ?_⟩
      have hfa : 0 ≤ f a := by
        by_contra hlt; push Not at hlt
        exact hB ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩⟩
      have : 0 ≤ (1 - ε) * f a := mul_nonneg (by linarith) hfa
      linarith
  obtain ⟨ε, hε0, hε1, hεδ, hne0⟩ := hex_eps
  let p' : PauliStr n → ℝ := fun k => (1 - ε) * p k + if k = 0 then ε else 0
  refine ⟨p', ?_, ?_, ?_, ?_⟩
  · intro k
    have : 0 ≤ (1 - ε) * p k := mul_nonneg (by linarith) (hnn k)
    dsimp only [p']
    split_ifs <;> linarith
  · simp only [p', Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_one,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  · intro a
    have heig : pauliEigenvalue p' a = (1 - ε) * f a + ε := by
      unfold pauliEigenvalue
      simp only [p', mul_add, Finset.sum_add_distrib]
      have h1 : (∑ k : PauliStr n, sympSign a k * ((1 - ε) * p k)) = (1 - ε) * f a := by
        unfold f pauliEigenvalue
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have h2 : (∑ k : PauliStr n, sympSign a k * (if k = 0 then ε else 0)) = ε := by
        rw [Finset.sum_eq_single (0 : PauliStr n)]
        · simp [sympSign_zero_right]
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2]
    rw [heig]
    exact hne0 a
  · intro k
    have hpk_le : p k ≤ 1 := by
      rw [← hsum]
      exact Finset.single_le_sum (fun x _ => hnn x) (Finset.mem_univ k)
    dsimp only [p']
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte]
      have : (1 - ε) * p 0 + ε - p 0 = ε * (1 - p 0) := by ring
      rw [this, abs_of_nonneg (mul_nonneg hε0.le (by linarith))]
      nlinarith [hnn 0, hpk_le]
    · simp only [hk0, ↓reduceIte, add_zero]
      have : (1 - ε) * p k - p k = -(ε * p k) := by ring
      rw [this, abs_neg, abs_of_nonneg (mul_nonneg hε0.le (hnn k))]
      nlinarith [hnn k, hpk_le]

/-- **Proposition 2 (p. 4, `c002`)**: An `n`-qubit Pauli channel with positive Pauli eigenvalues
`f` (`f 0 = 1, ∀ k, 0 < f k`) admits a nonnegative Pauli–Lindblad generator (`λ ≥ 0, λ 0 = 0`)
if and only if its canonical PL parameters `plParam f a` are nonnegative for all `a ≠ 0`. -/
theorem prop2_csm_iff_nonneg_pl_params {n : ℕ} (f : PauliStr n → ℝ)
    (hf0 : f 0 = 1) (hfpos : ∀ k, 0 < f k) :
    (∀ a : PauliStr n, a ≠ 0 → 0 ≤ plParam f a) ↔
    (∃ lam : PauliStr n → ℝ, lam 0 = 0 ∧ (∀ a, 0 ≤ lam a) ∧ ∀ a, plEigenvalue lam a = f a) := by
  constructor
  · intro hnn
    refine ⟨fun a => if a = 0 then 0 else plParam f a, by simp, ?_, ?_⟩
    · intro a; by_cases ha : a = 0 <;> simp [ha, hnn]
    · intro a
      have heq : plEigenvalue (fun b => if b = 0 then 0 else plParam f b) a =
          plEigenvalue (plParam f) a := by
        unfold plEigenvalue
        congr 2
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k = 0
        · subst hk; simp [sympInner_zero_right]
        · simp [hk]
      rw [heq]
      exact eq8_eq9_pl_bijection.2 f hf0 hfpos a
  · rintro ⟨lam, hlam0, hlamnn, hgen⟩ a ha
    have hfun : plEigenvalue lam = f := funext hgen
    rw [← hfun, eq8_eq9_pl_bijection.1 lam hlam0 a ha]
    exact hlamnn a

/-- **Single-qubit CSM criterion (p. 4, `c002`)**: For positive single-qubit Pauli eigenvalues
`f_x, f_y, f_z > 0`, all three PL parameters are nonnegative iff `f_j ≥ f_k f_l` for every
permutation `(j, k, l)` of `(x, y, z)`. -/
theorem single_qubit_csm_criterion {fX fY fZ : ℝ} (hX : 0 < fX) (hY : 0 < fY) (hZ : 0 < fZ) :
    (0 ≤ (Real.log fX - Real.log fY - Real.log fZ) / 4 ∧
     0 ≤ (Real.log fY - Real.log fX - Real.log fZ) / 4 ∧
     0 ≤ (Real.log fZ - Real.log fX - Real.log fY) / 4) ↔
    (fY * fZ ≤ fX ∧ fX * fZ ≤ fY ∧ fX * fY ≤ fZ) := by
  have step : ∀ {a b c : ℝ}, 0 < a → 0 < b → 0 < c →
      (0 ≤ (Real.log a - Real.log b - Real.log c) / 4 ↔ b * c ≤ a) := by
    intro a b c ha hb hc
    rw [show (0 : ℝ) ≤ (Real.log a - Real.log b - Real.log c) / 4 ↔
        Real.log b + Real.log c ≤ Real.log a by constructor <;> intro h <;> linarith]
    rw [← Real.log_mul hb.ne' hc.ne', Real.log_le_log_iff (mul_pos hb hc) ha]
  rw [step hX hY hZ, step hY hX hZ, step hZ hX hY]

/-! ## Section 3: Single-qubit Pauli transfer matrix, Pauli twirling Eq. (7), and Clifford
gate-frame twirling circuit Eq. (11) (`c001`, `c002`, `circuit`) -/

/-- The four single-qubit Pauli matrices `P_0 = I, P_1 = X, P_2 = Y, P_3 = Z`. -/
def pauli1 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1]
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- Symplectic sign `(-1)^{⟨a, b⟩}` on single-qubit Paulis `Fin 4`. -/
def pauliSign1 (a b : Fin 4) : ℝ :=
  if a = 0 ∨ b = 0 ∨ a = b then 1 else -1

theorem pauli1_hermitian (a : Fin 4) : (pauli1 a)ᴴ = pauli1 a := by
  fin_cases a <;>
  · ext i j; fin_cases i <;> fin_cases j <;> simp [pauli1, Matrix.conjTranspose_apply]

theorem pauli1_sq_one (a : Fin 4) : pauli1 a * pauli1 a = 1 := by
  fin_cases a <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli1, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauli1_trace_orthog (a b : Fin 4) :
    (pauli1 a * pauli1 b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [pauli1, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

theorem pauli1_conj (a b : Fin 4) :
    pauli1 a * pauli1 b * pauli1 a = (pauliSign1 a b : ℂ) • pauli1 b := by
  fin_cases a <;> fin_cases b <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauli1, pauliSign1, Matrix.mul_apply, Fin.sum_univ_two]

/-- Pauli transfer matrix entry `T_{ab}(E) = (1/2) Tr(P_a E(P_b))` (Eq. (4)). -/
noncomputable def ptm (E : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (a b : Fin 4) : ℂ :=
  (1 / 2 : ℂ) * (pauli1 a * E (pauli1 b)).trace

/-- Single-qubit Pauli twirling superoperator `E^P(ρ) = (1/4) ∑_a P_a E(P_a ρ P_a) P_a` (Eq. (7)). -/
noncomputable def twirl1 (E : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 4 : ℂ) • ∑ a : Fin 4, pauli1 a * E (pauli1 a * ρ * pauli1 a) * pauli1 a

/-- **Eqs. (4)–(7) Pauli twirling diagonalizes the transfer matrix (`c001`, `c002`, `circuit`)**:
For ANY `ℂ`-linear superoperator `E` on `2 × 2` matrices, Pauli twirling eliminates all
off-diagonal entries of the Pauli transfer matrix and preserves all diagonal Pauli eigenvalues
`f_a = (1/2) Tr(P_a E(P_a))`. -/
theorem eq7_pauli_twirl_diagonalizes_ptm
    (E : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (a b : Fin 4) :
    ptm (twirl1 E) a b = if a = b then ptm E a a else 0 := by
  unfold ptm twirl1
  simp only [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  have hterm : ∀ c : Fin 4,
      (pauli1 a * (pauli1 c * E (pauli1 c * pauli1 b * pauli1 c) * pauli1 c)).trace =
        ((pauliSign1 c a * pauliSign1 c b : ℝ) : ℂ) * (pauli1 a * E (pauli1 b)).trace := by
    intro c
    rw [pauli1_conj c b, E.map_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul]
    have hcyc :
        (pauli1 a * (pauli1 c * E (pauli1 b) * pauli1 c)).trace =
          ((pauli1 c * pauli1 a * pauli1 c) * E (pauli1 b)).trace := by
      rw [show pauli1 a * (pauli1 c * E (pauli1 b) * pauli1 c) =
          (pauli1 a * pauli1 c * E (pauli1 b)) * pauli1 c by simp only [Matrix.mul_assoc]]
      rw [Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [hcyc, pauli1_conj c a, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    push_cast
    ring
  simp_rw [hterm, ← Finset.sum_mul]
  have hsum : (∑ c : Fin 4, ((pauliSign1 c a * pauliSign1 c b : ℝ) : ℂ)) =
      if a = b then 4 else 0 := by
    fin_cases a <;> fin_cases b <;>
      simp [Fin.sum_univ_four, pauliSign1] <;> norm_num
  rw [hsum]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

/-- **Eqs. (10)–(11) & Fig. 1b Gate-frame Clifford Pauli twirling circuit (`c001`, `c002`, `circuit`)**:
For ANY unitary gate `U` (`Uᴴ U = 1`, `U Uᴴ = 1`), any noise channel `E`, defining the noisy
gate `Φ(ρ) = U E(ρ) Uᴴ` (Eq. (10)) and conjugated twirl gates `P_a^U = U P_a Uᴴ`, inserting
random Pauli `P_a` before `Φ` and `(P_a^U)ᴴ` after `Φ` equals `U ∘ E^P` (Eq. (11)). -/
theorem eq11_gate_frame_twirling
    (U : Matrix (Fin 2) (Fin 2) ℂ) (hU1 : Uᴴ * U = 1) (_hU2 : U * Uᴴ = 1)
    (E : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    let Φ : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ := fun X => U * E X * Uᴴ
    let conjPauli (a : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ := U * pauli1 a * Uᴴ
    (1 / 4 : ℂ) • ∑ a : Fin 4, conjPauli a * Φ (pauli1 a * ρ * pauli1 a) * (conjPauli a)ᴴ =
      U * twirl1 E ρ * Uᴴ := by
  intro Φ conjPauli
  unfold twirl1
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only [Φ, conjPauli]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    pauli1_hermitian]
  calc
    U * pauli1 a * Uᴴ * (U * E (pauli1 a * ρ * pauli1 a) * Uᴴ) * (U * (pauli1 a * Uᴴ))
        = U * pauli1 a * (Uᴴ * U) * E (pauli1 a * ρ * pauli1 a) * (Uᴴ * U) * pauli1 a * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * pauli1 a * E (pauli1 a * ρ * pauli1 a) * pauli1 a * Uᴴ := by
          rw [hU1, Matrix.mul_one, Matrix.mul_one]
    _ = U * (pauli1 a * E (pauli1 a * ρ * pauli1 a) * pauli1 a) * Uᴴ := by
          simp only [Matrix.mul_assoc]

/-- The `√X` gate `R_x(π/2) = (I - i X) / √2` used in Section "The √X gate" (p. 6). -/
noncomputable def sqrtXGate : Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauli1 0 - Complex.I • pauli1 1)

/-- `√X` is a Clifford gate: unitary (`Uᴴ U = U Uᴴ = 1`) and maps `{I, X, Y, Z}` to
`{I, X, Z, -Y}`, confirming the experimental Clifford Pauli-twirling circuit Fig. 1b. -/
theorem sqrtXGate_is_clifford :
    sqrtXGateᴴ * sqrtXGate = 1 ∧
    sqrtXGate * sqrtXGateᴴ = 1 ∧
    sqrtXGate * pauli1 0 * sqrtXGateᴴ = pauli1 0 ∧
    sqrtXGate * pauli1 1 * sqrtXGateᴴ = pauli1 1 ∧
    sqrtXGate * pauli1 2 * sqrtXGateᴴ = pauli1 3 ∧
    sqrtXGate * pauli1 3 * sqrtXGateᴴ = -pauli1 2 := by
  have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    calc Complex.I ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [sqrtXGate, pauli1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
      (try ring_nf) <;>
      (try simp only [hsq, Complex.I_sq, hI3]) <;>
      (try ring1)

/-! ## Section 4: Hadamard dephasing Eqs. (14)–(15) & p. 5 saturation bound (`c001`, `circuit`) -/

/-- Hadamard jump operator `L_φ = (X + Z) / √2` of Eq. (14). -/
noncomputable def hadamardJump : Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauli1 1 + pauli1 3)

theorem hadamardJump_hermitian_and_involution :
    hadamardJumpᴴ = hadamardJump ∧ hadamardJump * hadamardJump = 1 := by
  have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨?_, ?_⟩ <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [hadamardJump, pauli1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
      (ring_nf; simp only [hsq]; ring)

/-- Exact CPTP channel `E_t(ρ) = e^{t L}(ρ)` generated by `L(ρ) = γ_φ (L_φ ρ L_φ - ρ)`
with integrated dephasing strength `a = γ_φ t`:
`E_a(ρ) = ((1 + e^{-2a})/2) ρ + ((1 - e^{-2a})/2) L_φ ρ L_φ`. -/
noncomputable def hadamardDephasingE (a : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun ρ :=
    (((1 + Real.exp (-2 * a)) / 2 : ℝ) : ℂ) • ρ +
    (((1 - Real.exp (-2 * a)) / 2 : ℝ) : ℂ) • (hadamardJump * ρ * hadamardJump)
  map_add' ρ₁ ρ₂ := by
    simp only [Matrix.mul_add, Matrix.add_mul, smul_add]
    abel
  map_smul' c ρ := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, smul_add, smul_smul, mul_comm]

/-- **First-principles derivation of Hadamard-dephasing Pauli eigenvalues & Eq. (15) (`c001`, `circuit`)**:
Computing the Pauli transfer matrix of `twirl1 (hadamardDephasingE a)` directly yields:
1. `f_0 = 1`, `f_X = f_Z = e^{-a} cosh(a)`, `f_Y = e^{-2a}` (strictly positive for all `a`).
2. Substituting into Eq. (9) yields Eq. (15) verbatim:
   `λ_X = λ_Z = a / 2` and `λ_Y = -(1/2) ln(cosh a)` (strictly negative for all `a ≠ 0` → CSMB!). -/
theorem eq15_hadamard_dephasing_from_channel (a : ℝ) :
    let fX := Real.exp (-a) * Real.cosh a
    let fY := Real.exp (-2 * a)
    let fZ := Real.exp (-a) * Real.cosh a
    ptm (twirl1 (hadamardDephasingE a)) 0 0 = 1 ∧
    ptm (twirl1 (hadamardDephasingE a)) 1 1 = (fX : ℂ) ∧
    ptm (twirl1 (hadamardDephasingE a)) 2 2 = (fY : ℂ) ∧
    ptm (twirl1 (hadamardDephasingE a)) 3 3 = (fZ : ℂ) ∧
    (Real.log fX - Real.log fY - Real.log fZ) / 4 = a / 2 ∧
    (Real.log fZ - Real.log fX - Real.log fY) / 4 = a / 2 ∧
    (Real.log fY - Real.log fX - Real.log fZ) / 4 = -(Real.log (Real.cosh a)) / 2 := by
  intro fX fY fZ
  have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hcosh : (1 + Real.exp (-2 * a)) / 2 = Real.exp (-a) * Real.cosh a := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp (-a) * Real.exp (-a) = Real.exp (-2 * a) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [show Real.exp (-a) * ((Real.exp a + Real.exp (-a)) / 2) =
      (Real.exp (-a) * Real.exp a + Real.exp (-a) * Real.exp (-a)) / 2 by ring]
  have hdiag : ∀ b : Fin 4, ptm (twirl1 (hadamardDephasingE a)) b b = ptm (hadamardDephasingE a) b b := by
    intro b; rw [eq7_pauli_twirl_diagonalizes_ptm]; simp
  have htr :
      (pauli1 0 * (hadamardJump * pauli1 0 * hadamardJump)).trace = 2 ∧
      (pauli1 1 * (hadamardJump * pauli1 1 * hadamardJump)).trace = 0 ∧
      (pauli1 2 * (hadamardJump * pauli1 2 * hadamardJump)).trace = -2 ∧
      (pauli1 3 * (hadamardJump * pauli1 3 * hadamardJump)).trace = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [hadamardJump, pauli1, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
      ring_nf; simp only [hsq]; ring
    · simp [hadamardJump, pauli1, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [hadamardJump, pauli1, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
      ring_nf; simp only [hsq, Complex.I_sq]; ring
    · simp [hadamardJump, pauli1, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have hptm_eval : ∀ b : Fin 4,
      ptm (hadamardDephasingE a) b b =
        (((1 + Real.exp (-2 * a)) / 2 : ℝ) : ℂ) +
        (((1 - Real.exp (-2 * a)) / 2 : ℝ) : ℂ) *
          ((1 / 2 : ℂ) * (pauli1 b * (hadamardJump * pauli1 b * hadamardJump)).trace) := by
    intro b
    unfold ptm
    change (1 / 2 : ℂ) * (pauli1 b * ((((1 + Real.exp (-2 * a)) / 2 : ℝ) : ℂ) • pauli1 b +
      (((1 - Real.exp (-2 * a)) / 2 : ℝ) : ℂ) • (hadamardJump * pauli1 b * hadamardJump))).trace = _
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
      Matrix.trace_smul, pauli1_trace_orthog b b]
    simp only [↓reduceIte, smul_eq_mul]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hdiag 0, hptm_eval 0, htr.1]; push_cast; ring
  · rw [hdiag 1, hptm_eval 1, htr.2.1]; dsimp [fX]; rw [← hcosh]; push_cast; ring
  · rw [hdiag 2, hptm_eval 2, htr.2.2.1]; dsimp [fY]; push_cast; ring
  · rw [hdiag 3, hptm_eval 3, htr.2.2.2]; dsimp [fZ]; rw [← hcosh]; push_cast; ring
  · dsimp only [fX, fY, fZ]
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp, Real.log_exp]
    ring
  · dsimp only [fX, fY, fZ]
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp, Real.log_exp]
    ring
  · dsimp only [fX, fY, fZ]
    rw [Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp, Real.log_exp]
    ring

/-- **p. 5 tightness bound (`c001`, `c002`)**:
For any single-qubit PL channel with two equal PL parameters `λ_x = λ_z = ℓ` and third
parameter `λ_y = μ`, the Y-Pauli probability `p_y = (1 + e^{-4ℓ} - 2 e^{-2(ℓ + μ)}) / 4` is
nonnegative iff `μ ≥ -(1/2) ln(cosh(2ℓ))`. Hadamard dephasing (`ℓ = a/2`) saturates this bound! -/
theorem p5_pl_lower_bound_and_saturation (ℓ μ : ℝ) :
    (0 ≤ (1 + Real.exp (-4 * ℓ) - 2 * Real.exp (-2 * (ℓ + μ))) / 4 ↔
      -(Real.log (Real.cosh (2 * ℓ))) / 2 ≤ μ) ∧
    (∀ a : ℝ, -(Real.log (Real.cosh (2 * (a / 2)))) / 2 = -(Real.log (Real.cosh a)) / 2) := by
  constructor
  · have hstep :
        0 ≤ (1 + Real.exp (-4 * ℓ) - 2 * Real.exp (-2 * (ℓ + μ))) / 4 ↔
          Real.exp (-2 * μ) ≤ Real.cosh (2 * ℓ) := by
      have hmul : 2 * Real.exp (-2 * ℓ) * Real.cosh (2 * ℓ) = 1 + Real.exp (-4 * ℓ) := by
        rw [Real.cosh_eq]
        have h1 : Real.exp (-2 * ℓ) * Real.exp (2 * ℓ) = 1 := by rw [← Real.exp_add]; simp
        have h2 : Real.exp (-2 * ℓ) * Real.exp (-(2 * ℓ)) = Real.exp (-4 * ℓ) := by
          rw [← Real.exp_add]; congr 1; ring
        linarith [show 2 * Real.exp (-2 * ℓ) * ((Real.exp (2 * ℓ) + Real.exp (-(2 * ℓ))) / 2) =
          Real.exp (-2 * ℓ) * Real.exp (2 * ℓ) + Real.exp (-2 * ℓ) * Real.exp (-(2 * ℓ)) by ring]
      have hexp : Real.exp (-2 * (ℓ + μ)) = Real.exp (-2 * ℓ) * Real.exp (-2 * μ) := by
        rw [← Real.exp_add]; congr 1; ring
      have hp : 0 < 2 * Real.exp (-2 * ℓ) := by positivity
      rw [hexp, ← hmul]
      constructor
      · intro h
        have : 2 * Real.exp (-2 * ℓ) * Real.exp (-2 * μ) ≤ 2 * Real.exp (-2 * ℓ) * Real.cosh (2 * ℓ) := by
          linarith
        exact (mul_le_mul_iff_right₀ hp).mp this
      · intro h
        have := mul_le_mul_of_nonneg_left h hp.le
        linarith
    rw [hstep, ← Real.log_le_log_iff (Real.exp_pos _) (Real.cosh_pos _), Real.log_exp]
    constructor <;> intro h <;> linarith
  · intro a; congr 3; ring

/-! ## Section 5: Tilted Hadamard dephasing + relaxation Eqs. (16)–(19) (`c002`, `circuit`) -/

/-- Standard qubit amplitude-damping + dephasing channel `E_std(γt, γφt)` (with unital
dephasing `γφt` and relaxation `γt`) in the Pauli basis:
`I ↦ I + (1 - e^{-γt}) Z`, `X ↦ e^{-(2γφt + γt/2)} X`, `Y ↦ e^{-(2γφt + γt/2)} Y`, `Z ↦ e^{-γt} Z`. -/
noncomputable def stdDephRelaxE (γt γφt : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun ρ :=
    let c0 := (1 / 2 : ℂ) * (pauli1 0 * ρ).trace
    let c1 := (1 / 2 : ℂ) * (pauli1 1 * ρ).trace
    let c2 := (1 / 2 : ℂ) * (pauli1 2 * ρ).trace
    let c3 := (1 / 2 : ℂ) * (pauli1 3 * ρ).trace
    let d := (Real.exp (-(2 * γφt + γt / 2)) : ℂ)
    let r := (Real.exp (-γt) : ℂ)
    c0 • (pauli1 0 + ((1 - Real.exp (-γt) : ℝ) : ℂ) • pauli1 3) +
    (d * c1) • pauli1 1 + (d * c2) • pauli1 2 + (r * c3) • pauli1 3
  map_add' ρ₁ ρ₂ := by
    simp only [Matrix.trace_add, mul_add, add_smul]
    abel
  map_smul' s ρ := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, smul_add,
      smul_smul]
    have h : ∀ a b : ℂ, a * (s * b) = s * (a * b) := fun _ _ => by ring
    simp only [h, mul_assoc]

/-- General single-qubit Y-rotation `e^{-i θ Y} = cos(θ) I - i sin(θ) Y` (Bloch rotation by `2θ`). -/
noncomputable def rotY (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.cos θ : ℝ) : ℂ) • pauli1 0 -
  (((Real.sin θ : ℝ) : ℂ) * Complex.I) • pauli1 2

/-- Exact `R_y(π/4)` rotation matrix `rotY (π/8) = e^{-i (π/8) Y}` whose Pauli action maps
`Z ↦ (X + Z)/√2 = L_φ`, `X ↦ (X - Z)/√2`, `Y ↦ Y` (p. 5). -/
noncomputable def rotY45 : Matrix (Fin 2) (Fin 2) ℂ :=
  rotY (Real.pi / 8)

private theorem rotY_conj (θ : ℝ) :
    (rotY θ)ᴴ * pauli1 0 * rotY θ = pauli1 0 ∧
    (rotY θ)ᴴ * pauli1 2 * rotY θ = pauli1 2 ∧
    (rotY θ)ᴴ * pauli1 1 * rotY θ =
      ((Real.cos (2 * θ) : ℝ) : ℂ) • pauli1 1 + ((Real.sin (2 * θ) : ℝ) : ℂ) • pauli1 3 ∧
    (rotY θ)ᴴ * pauli1 3 * rotY θ =
      ((Real.cos (2 * θ) : ℝ) : ℂ) • pauli1 3 - ((Real.sin (2 * θ) : ℝ) : ℂ) • pauli1 1 := by
  have hsc : ((Real.sin θ : ℝ) : ℂ) ^ 2 + ((Real.cos θ : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq θ
  have hI4 : Complex.I ^ 4 = 1 := by
    calc Complex.I ^ 4 = Complex.I ^ 2 * Complex.I ^ 2 := by ring
      _ = 1 := by simp
  have hI5 : Complex.I ^ 5 = Complex.I := by
    calc Complex.I ^ 5 = Complex.I ^ 4 * Complex.I := by ring
      _ = Complex.I := by rw [hI4, one_mul]
  rw [Real.cos_two_mul', Real.sin_two_mul]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [rotY, pauli1, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        -Complex.ofReal_cos, -Complex.ofReal_sin] <;>
      (try ring_nf) <;>
      (try simp only [Complex.I_sq, hI4, hI5]) <;>
      first | ring1 | linear_combination hsc | linear_combination -hsc
            | linear_combination Complex.I * hsc | linear_combination -Complex.I * hsc

/-- Tilted Hadamard dephasing + relaxation channel `E_tilted = R_y(π/4) ∘ E_std ∘ R_y(-π/4)`
of p. 5, Eqs. (16)–(17). -/
noncomputable def tiltedDephRelaxE (γt γφt : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun ρ := rotY45 * stdDephRelaxE γt γφt (rotY45ᴴ * ρ * rotY45) * rotY45ᴴ
  map_add' ρ₁ ρ₂ := by
    simp only [Matrix.mul_add, Matrix.add_mul, map_add]
  map_smul' s ρ := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul, map_smul]

/-- **Eqs. (16)–(17) exact tilted Hadamard dephasing + relaxation PL parameters (`c002`, `circuit`)**:
1. Pauli-twirling `tiltedDephRelaxE γt γφt` yields exact Pauli eigenvalues
   `f_0 = 1`, `f_X = f_Z = (e^{-γt} + e^{-(2γφt + γt/2)}) / 2`, `f_Y = e^{-(2γφt + γt/2)}`.
2. Applying Eq. (9) yields Eqs. (16)–(17) verbatim:
   `λ_X = λ_Z = γφt / 2 + γt / 8`, `λ_Y = γt / 4 - (1/2) ln(cosh(γφt - γt / 4))`.
3. Both **CSMC** (`λ_Y ≥ 0` at `γφt = 0, γt > 0`) and **CSMB** (`λ_Y < 0` at `γt = 0, γφt > 0`)
   are realized within this single Markovian-by-divisibility family! -/
theorem eq16_eq17_tilted_dephasing_relaxation (γt γφt : ℝ) :
    let fX := (Real.exp (-γt) + Real.exp (-(2 * γφt + γt / 2))) / 2
    let fY := Real.exp (-(2 * γφt + γt / 2))
    let fZ := (Real.exp (-γt) + Real.exp (-(2 * γφt + γt / 2))) / 2
    ptm (twirl1 (tiltedDephRelaxE γt γφt)) 0 0 = 1 ∧
    ptm (twirl1 (tiltedDephRelaxE γt γφt)) 1 1 = (fX : ℂ) ∧
    ptm (twirl1 (tiltedDephRelaxE γt γφt)) 2 2 = (fY : ℂ) ∧
    ptm (twirl1 (tiltedDephRelaxE γt γφt)) 3 3 = (fZ : ℂ) ∧
    (Real.log fX - Real.log fY - Real.log fZ) / 4 = γφt / 2 + γt / 8 ∧
    (Real.log fZ - Real.log fX - Real.log fY) / 4 = γφt / 2 + γt / 8 ∧
    (Real.log fY - Real.log fX - Real.log fZ) / 4 =
      γt / 4 - Real.log (Real.cosh (γφt - γt / 4)) / 2 := by
  intro fX fY fZ
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hU_conj :
      rotY45ᴴ * pauli1 0 * rotY45 = pauli1 0 ∧
      rotY45ᴴ * pauli1 2 * rotY45 = pauli1 2 ∧
      rotY45ᴴ * pauli1 1 * rotY45 =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) • pauli1 1 + ((Real.sqrt 2 / 2 : ℝ) : ℂ) • pauli1 3 ∧
      rotY45ᴴ * pauli1 3 * rotY45 =
        ((Real.sqrt 2 / 2 : ℝ) : ℂ) • pauli1 3 - ((Real.sqrt 2 / 2 : ℝ) : ℂ) • pauli1 1 := by
    have h := rotY_conj (Real.pi / 8)
    rw [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.cos_pi_div_four,
      Real.sin_pi_div_four] at h
    simpa only [rotY45] using h
  have hstd_apply :
      stdDephRelaxE γt γφt (pauli1 0) = pauli1 0 + ((1 - Real.exp (-γt) : ℝ) : ℂ) • pauli1 3 ∧
      stdDephRelaxE γt γφt (pauli1 1) = (Real.exp (-(2 * γφt + γt / 2)) : ℂ) • pauli1 1 ∧
      stdDephRelaxE γt γφt (pauli1 2) = (Real.exp (-(2 * γφt + γt / 2)) : ℂ) • pauli1 2 ∧
      stdDephRelaxE γt γφt (pauli1 3) = (Real.exp (-γt) : ℂ) • pauli1 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · simp only [stdDephRelaxE, LinearMap.coe_mk, AddHom.coe_mk, pauli1_trace_orthog]
      norm_num
  have hcyc : ∀ b : Fin 4,
      ptm (twirl1 (tiltedDephRelaxE γt γφt)) b b =
        (1 / 2 : ℂ) * ((rotY45ᴴ * pauli1 b * rotY45) *
          stdDephRelaxE γt γφt (rotY45ᴴ * pauli1 b * rotY45)).trace := by
    intro b
    rw [eq7_pauli_twirl_diagonalizes_ptm]
    simp only [↓reduceIte]
    unfold ptm
    change (1 / 2 : ℂ) * (pauli1 b * (rotY45 * stdDephRelaxE γt γφt (rotY45ᴴ * pauli1 b * rotY45) * rotY45ᴴ)).trace = _
    congr 1
    rw [show pauli1 b * (rotY45 * stdDephRelaxE γt γφt (rotY45ᴴ * pauli1 b * rotY45) * rotY45ᴴ) =
        (pauli1 b * rotY45 * stdDephRelaxE γt γφt (rotY45ᴴ * pauli1 b * rotY45)) * rotY45ᴴ by
          simp only [Matrix.mul_assoc]]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hsq2C : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, hsq2]
    norm_num
  have hfx_cosh : fX = Real.exp (-(γφt + 3 * γt / 4)) * Real.cosh (γφt - γt / 4) := by
    dsimp only [fX]
    rw [Real.cosh_eq]
    have h1 : Real.exp (-(γφt + 3 * γt / 4)) * Real.exp (γφt - γt / 4) = Real.exp (-γt) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-(γφt + 3 * γt / 4)) * Real.exp (-(γφt - γt / 4)) =
        Real.exp (-(2 * γφt + γt / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      (Real.exp (-γt) + Real.exp (-(2 * γφt + γt / 2))) / 2
          = (Real.exp (-(γφt + 3 * γt / 4)) * Real.exp (γφt - γt / 4) +
              Real.exp (-(γφt + 3 * γt / 4)) * Real.exp (-(γφt - γt / 4))) / 2 := by
            rw [h1, h2]
      _ = Real.exp (-(γφt + 3 * γt / 4)) *
            ((Real.exp (γφt - γt / 4) + Real.exp (-(γφt - γt / 4))) / 2) := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcyc 0, hU_conj.1, hstd_apply.1, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_smul, pauli1_trace_orthog 0 0, pauli1_trace_orthog 0 3]
    norm_num
  · rw [hcyc 1, hU_conj.2.2.1, map_add, map_smul, map_smul, hstd_apply.2.1, hstd_apply.2.2.2]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_add, Matrix.trace_smul, pauli1_trace_orthog, smul_eq_mul]
    simp only [↓reduceIte, show (1 : Fin 4) ≠ 3 by decide, show (3 : Fin 4) ≠ 1 by decide]
    dsimp only [fX]
    simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]
    ring_nf; simp only [hsq2C]; ring
  · rw [hcyc 2, hU_conj.2.1, hstd_apply.2.2.1, Matrix.mul_smul, Matrix.trace_smul,
      pauli1_trace_orthog 2 2]
    dsimp only [fY]; simp only [↓reduceIte, smul_eq_mul]; ring
  · rw [hcyc 3, hU_conj.2.2.2, map_sub, map_smul, map_smul, hstd_apply.2.1, hstd_apply.2.2.2]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.trace_sub, Matrix.trace_smul, pauli1_trace_orthog, smul_eq_mul]
    simp only [↓reduceIte, show (1 : Fin 4) ≠ 3 by decide, show (3 : Fin 4) ≠ 1 by decide]
    dsimp only [fZ]
    simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_ofNat]
    ring_nf; simp only [hsq2C]; ring
  · change (Real.log fX - Real.log fY - Real.log fX) / 4 = _
    dsimp only [fY]; rw [Real.log_exp]; ring
  · change (Real.log fX - Real.log fX - Real.log fY) / 4 = _
    dsimp only [fY]; rw [Real.log_exp]; ring
  · change (Real.log fY - Real.log fX - Real.log fX) / 4 = _
    rw [hfx_cosh, Real.log_mul (Real.exp_pos _).ne' (Real.cosh_pos _).ne', Real.log_exp,
      Real.log_exp]
    ring

/-- Both CSMC (`λ_y ≥ 0`) and CSMB (`λ_y < 0`) occur in the tilted dephasing+relaxation model (p. 5). -/
theorem tilted_exhibits_both_csmc_and_csmb :
    (∀ γt : ℝ, 0 < γt → 0 ≤ γt / 4 - Real.log (Real.cosh (0 - γt / 4)) / 2) ∧
    (∀ γφt : ℝ, 0 < γφt → 0 / 4 - Real.log (Real.cosh (γφt - 0 / 4)) / 2 < 0) := by
  constructor
  · intro γt hγ
    -- cosh(x) ≤ exp(|x|), so for x = -γt/4, ln(cosh(-γt/4)) ≤ γt/4, hence γt/4 - ln(cosh)/2 ≥ γt/8 > 0!
    have hcosh_le : Real.cosh (0 - γt / 4) ≤ Real.exp (γt / 4) := by
      rw [Real.cosh_eq]
      have h1 : Real.exp (0 - γt / 4) ≤ Real.exp (γt / 4) := Real.exp_le_exp.mpr (by linarith)
      have h2 : Real.exp (-(0 - γt / 4)) = Real.exp (γt / 4) := by congr 1; ring
      linarith
    have hlog_le : Real.log (Real.cosh (0 - γt / 4)) ≤ γt / 4 := by
      calc Real.log (Real.cosh (0 - γt / 4)) ≤ Real.log (Real.exp (γt / 4)) :=
            Real.log_le_log (Real.cosh_pos _) hcosh_le
        _ = γt / 4 := Real.log_exp _
    linarith
  · intro γφt hφ
    have hlt : 1 < Real.cosh γφt := Real.one_lt_cosh.mpr hφ.ne'
    have hpos : 0 < Real.log (Real.cosh γφt) := Real.log_pos hlt
    simpa using hpos

/-! ## Section 6: Noisy `R_x(ϑ)` / `√X` gate Eqs. (20)–(24) and QEM Eq. (25) (`c002`, `circuit`) -/

/-- Second-order cumulant PL parameters of Eq. (20) for noisy `R_x(ϑ)` (`ϑ ≠ 0`). -/
noncomputable def rxCumulantLambdaX (ϑ γt γφt : ℝ) : ℝ :=
  γt / 4 - (Real.sin ϑ ^ 4 / (4 * ϑ ^ 2)) * (γφt - γt / 4) ^ 2

noncomputable def rxCumulantLambdaY (ϑ γt γφt : ℝ) : ℝ :=
  (γt / 8) * (1 + Real.sin (2 * ϑ) / (2 * ϑ)) + (γφt / 2) * (1 - Real.sin (2 * ϑ) / (2 * ϑ))

noncomputable def rxCumulantLambdaZ (ϑ γt γφt : ℝ) : ℝ :=
  (γt / 8) * (1 - Real.sin (2 * ϑ) / (2 * ϑ)) + (γφt / 2) * (1 + Real.sin (2 * ϑ) / (2 * ϑ))

/-- **Eqs. (20)–(23) `√X` gate specialization (`ϑ = π/2`) and CSMB regime (`c002`, `circuit`)**:
1. At `ϑ = π / 2`, Eq. (20) reduces verbatim to Eqs. (21)–(22):
   `λ_x = γt/4 - (1/π²)(γφt - γt/4)²`, `λ_y = λ_z = γt/8 + γφt/2`.
2. In the dephasing-dominated regime (`γt = 0, γφt > 0`, or more generally
   `γt / 4 < (γφt - γt / 4)² / π²`), `λ_x < 0` strictly (CSMB in the `√X` gate!). -/
theorem eq21_eq22_sqrtX_pl_params (γt γφt : ℝ) :
    rxCumulantLambdaX (Real.pi / 2) γt γφt =
      γt / 4 - (1 / Real.pi ^ 2) * (γφt - γt / 4) ^ 2 ∧
    rxCumulantLambdaY (Real.pi / 2) γt γφt = γt / 8 + γφt / 2 ∧
    rxCumulantLambdaZ (Real.pi / 2) γt γφt = γt / 8 + γφt / 2 ∧
    (0 < γφt → rxCumulantLambdaX (Real.pi / 2) 0 γφt < 0) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold rxCumulantLambdaX
    rw [Real.sin_pi_div_two]
    field_simp [hpi]
    ring
  · unfold rxCumulantLambdaY
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
    ring
  · unfold rxCumulantLambdaZ
    rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
    ring
  · intro hφ
    unfold rxCumulantLambdaX
    rw [Real.sin_pi_div_two, show γφt - 0 / 4 = γφt by ring]
    have hpos : 0 < (1 : ℝ) ^ 4 / (4 * (Real.pi / 2) ^ 2) * γφt ^ 2 := by positivity
    linarith

/-- Eq. (25): QEM Pauli-injection weight `w_a = (1 + e^{-2 β λ_a}) / 2` for `(E^P)^β`. -/
noncomputable def qemWeight (β lam : ℝ) : ℝ :=
  (1 + Real.exp (-2 * β * lam)) / 2

/-- **Eq. (25) QEM quasi-probability sign & exact PEC cancellation (`c002`, `circuit`)**:
1. `w_a > 1` (requiring quasi-probabilistic sampling) if and only if `β * λ_a < 0`
   (which occurs in ZNE `β > 0` whenever `λ_a < 0`, and in PEC `β = -1` whenever `λ_a > 0`).
2. Setting `β = -1` (PEC) cancels `E^P` identically on EVERY Pauli eigenvalue (`f_a^{-1} * f_a = 1`),
   regardless of the signs of the PL parameters `λ_a`! -/
theorem eq25_qem_weight_and_pec_inversion {n : ℕ} (β lam0 : ℝ) (lam : PauliStr n → ℝ)
    (a : PauliStr n) :
    (1 < qemWeight β lam0 ↔ β * lam0 < 0) ∧
    plEigenvalue (fun k => (-1 : ℝ) * lam k) a * plEigenvalue lam a = 1 := by
  constructor
  · unfold qemWeight
    constructor
    · intro h
      have h1 : 1 < Real.exp (-2 * β * lam0) := by linarith
      have h2 : 0 < -2 * β * lam0 := by
        have := Real.log_lt_log (by norm_num) h1
        simpa [Real.log_one, Real.log_exp] using this
      linarith
    · intro h
      have h1 : 0 < -2 * β * lam0 := by linarith
      have h2 : 1 < Real.exp (-2 * β * lam0) := Real.one_lt_exp_iff.mpr h1
      linarith
  · unfold plEigenvalue
    rw [← Real.exp_add]
    have hsum :
        (-2 * ∑ k : PauliStr n, if sympInner a k = 1 then -1 * lam k else 0) +
        (-2 * ∑ k : PauliStr n, if sympInner a k = 1 then lam k else 0) = 0 := by
      rw [← mul_add, ← Finset.sum_add_distrib]
      have hzero : (∑ k : PauliStr n,
          ((if sympInner a k = 1 then -1 * lam k else 0) +
           (if sympInner a k = 1 then lam k else 0))) = 0 :=
        Finset.sum_eq_zero fun k _ => by split_ifs <;> ring
      rw [hzero, mul_zero]
    rw [hsum, Real.exp_zero]

end QatlibQuantumCircuits.TwirlMemory26
