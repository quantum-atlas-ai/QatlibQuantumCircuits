/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Synthesis.CircuitImpl.MultiControl.BarencoSharp

@[expose] public section

/-!
# Unconditional Section 8 Hausdorff-dimension bounds for ElemGates95

This module removes the external Hausdorff-dimension hypothesis on `U(2^n)` in Section 8 of
[BarencoEtAl1995] via an elementary Cayley-transform bi-Lipschitz chart from the real space of
`2^n × 2^n` skew-Hermitian matrices into `U(2^n)`.

## Main statements

* `dimH_unitaryGroup_ge`: unconditionally `4^n ≤ dimH U(2^n)` for every `n : ℕ`.
* `section8_dimension_conjecture_lower_bound` (`c030`): exact real and integer parameter
  thresholds (`r ≥ 4^n / 9 - n / 3 - 1 / 9`), Hausdorff-dimension upper bound over the union of
  ALL wire architectures of length `≤ r`, and unconditional proof that for
  `r < (4^n - 3*n - 1 + 8) / 9` almost all unitaries in `U(2^n)` (a complement of full
  Hausdorff dimension `≥ 4^n`) lie outside every `≤ r`-gate 9-parameter KAK architecture.
* `section8_three_qubit_dim_progression` and `five_two_qubit_gates_insufficient_for_U8` (`c029`
  partial / necessity & `e003` boundary witness): exact 3-qubit parameter progression
  `16, 28, 37, 46, 55, 64 = 4^3` and unconditional proof that `≤ 5` two-qubit gates cannot cover
  `U(8)` (their union has `dimH ≤ 55 < 64 ≤ dimH U(8)`), while global surjectivity of 6
  two-qubit gates onto all of `U(8)` remains an open problem.

## References

* [Barenco et al., 1995][BarencoEtAl1995], Section 8, pp. 25–26.
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Concepts.CircuitImpl.MultiControl
open scoped BigOperators ENNReal

namespace QatlibQuantumCircuits.ElemGates95

/-- The set of `n`-qubit unitary entry functions in `(Fin n → Fin 2) → (Fin n → Fin 2) → ℂ`. -/
def unitaryEntrySet (n : ℕ) : Set ((Fin n → Fin 2) → (Fin n → Fin 2) → ℂ) :=
  {M | Matrix.of M ∈ Matrix.unitaryGroup (Fin n → Fin 2) ℂ}

/-- The union of the ranges of all 9-parameter KAK circuits on `n` qubits with at most `r`
two-qubit gates (arbitrary wire-pair placements). -/
def kakReachable (n r : ℕ) : Set ((Fin n → Fin 2) → (Fin n → Fin 2) → ℂ) :=
  ⋃ (w : {wires : List (Fin n × Fin n) // wires.length ≤ r}), Set.range (kakCircuitFn w.1)

/-! ## Cayley-transform chart on skew-Hermitian matrices -/

/-- Canonical `ℝ`-linear embedding of `Fin d → Fin d → ℝ` into `d × d` skew-Hermitian complex
matrices (`Aᴴ = -A`), indexed via `e : I ≃ Fin d`. -/
private def skewMatrix {I : Type*} {d : ℕ} (e : I ≃ Fin d) (x : Fin d → Fin d → ℝ) :
    Matrix I I ℂ :=
  Matrix.of fun i j =>
    let a := e i
    let b := e j
    if a = b then Complex.I * (x a a : ℂ)
    else if a < b then (x a b : ℂ) + Complex.I * (x b a : ℂ)
    else -(x b a : ℂ) + Complex.I * (x a b : ℂ)

private theorem skewMatrix_skew {I : Type*} {d : ℕ} (e : I ≃ Fin d) (x : Fin d → Fin d → ℝ) :
    (skewMatrix e x)ᴴ = -skewMatrix e x := by
  ext i j
  simp only [skewMatrix, Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.of_apply]
  set a := e i
  set b := e j
  by_cases hab : a = b
  · have hba : b = a := hab.symm
    rw [ite_eq_left hab, ite_eq_left hba, hab]
    simp
  · have hba : b ≠ a := Ne.symm hab
    by_cases hlt : a < b
    · have hgt : ¬ b < a := not_lt.mpr (le_of_lt hlt)
      simp only [ite_eq_right hab, ite_eq_right hba, ite_eq_left hlt, ite_eq_right hgt]
      simp only [star_add, star_neg, star_mul, Complex.star_def, Complex.conj_I,
        Complex.conj_ofReal]
      ring
    · have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) hba
      simp only [ite_eq_right hab, ite_eq_right hba, ite_eq_right hlt, ite_eq_left hgt]
      simp only [star_add, star_mul, Complex.star_def, Complex.conj_I,
        Complex.conj_ofReal]
      ring

private theorem skewMatrix_sub {I : Type*} {d : ℕ} (e : I ≃ Fin d)
    (x y : Fin d → Fin d → ℝ) :
    skewMatrix e (x - y) = skewMatrix e x - skewMatrix e y := by
  ext i j
  simp only [skewMatrix, Matrix.sub_apply, Matrix.of_apply, Pi.sub_apply]
  split_ifs <;> push_cast <;> ring

private theorem norm_le_skewMatrix {I : Type*} [Fintype I] {d : ℕ} (e : I ≃ Fin d)
    (x : Fin d → Fin d → ℝ) :
    ‖x‖ ≤ ‖(fun i j => skewMatrix e x i j : I → I → ℂ)‖ := by
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro a
  rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro b
  have hentry : ∀ i j : I,
      ‖skewMatrix e x i j‖ ≤ ‖(fun i j => skewMatrix e x i j : I → I → ℂ)‖ := fun i j =>
    (norm_le_pi_norm (fun j => skewMatrix e x i j) j).trans
      (norm_le_pi_norm (fun i j => skewMatrix e x i j) i)
  by_cases hab : a = b
  · subst hab
    have hval : skewMatrix e x (e.symm a) (e.symm a) = Complex.I * (x a a : ℂ) := by
      simp [skewMatrix]
    have hnorm : ‖x a a‖ = ‖skewMatrix e x (e.symm a) (e.symm a)‖ := by
      rw [hval, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    rw [hnorm]
    exact hentry (e.symm a) (e.symm a)
  · by_cases hlt : a < b
    · have hval : skewMatrix e x (e.symm a) (e.symm b) =
          (x a b : ℂ) + Complex.I * (x b a : ℂ) := by
        simp [skewMatrix, hab, hlt]
      have hre : (skewMatrix e x (e.symm a) (e.symm b)).re = x a b := by
        rw [hval]; simp
      calc ‖x a b‖ = |(skewMatrix e x (e.symm a) (e.symm b)).re| := by
              rw [hre, Real.norm_eq_abs]
        _ ≤ ‖skewMatrix e x (e.symm a) (e.symm b)‖ := Complex.abs_re_le_norm _
        _ ≤ ‖(fun i j => skewMatrix e x i j : I → I → ℂ)‖ := hentry _ _
    · have hgt : b < a := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hab)
      have hval : skewMatrix e x (e.symm b) (e.symm a) =
          (x b a : ℂ) + Complex.I * (x a b : ℂ) := by
        simp [skewMatrix, Ne.symm hab, hgt]
      have him : (skewMatrix e x (e.symm b) (e.symm a)).im = x a b := by
        rw [hval]; simp
      calc ‖x a b‖ = |(skewMatrix e x (e.symm b) (e.symm a)).im| := by
              rw [him, Real.norm_eq_abs]
        _ ≤ ‖skewMatrix e x (e.symm b) (e.symm a)‖ := Complex.abs_im_le_norm _
        _ ≤ ‖(fun i j => skewMatrix e x i j : I → I → ℂ)‖ := hentry _ _

private theorem skewMatrix_entry_norm_le {I : Type*} {d : ℕ} (e : I ≃ Fin d)
    (x : Fin d → Fin d → ℝ) (i j : I) :
    ‖skewMatrix e x i j‖ ≤ 2 * ‖x‖ := by
  have hx : ∀ a b : Fin d, ‖x a b‖ ≤ ‖x‖ := fun a b =>
    (norm_le_pi_norm (x a) b).trans (norm_le_pi_norm x a)
  simp only [skewMatrix, Matrix.of_apply]
  split_ifs
  · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    linarith [hx (e i) (e i), norm_nonneg x]
  · calc ‖(x (e i) (e j) : ℂ) + Complex.I * (x (e j) (e i) : ℂ)‖
        ≤ ‖(x (e i) (e j) : ℂ)‖ + ‖Complex.I * (x (e j) (e i) : ℂ)‖ := norm_add_le _ _
      _ = ‖x (e i) (e j)‖ + ‖x (e j) (e i)‖ := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
      _ ≤ ‖x‖ + ‖x‖ := add_le_add (hx _ _) (hx _ _)
      _ = 2 * ‖x‖ := by ring
  · calc ‖-(x (e j) (e i) : ℂ) + Complex.I * (x (e i) (e j) : ℂ)‖
        ≤ ‖-(x (e j) (e i) : ℂ)‖ + ‖Complex.I * (x (e i) (e j) : ℂ)‖ := norm_add_le _ _
      _ = ‖x (e j) (e i)‖ + ‖x (e i) (e j)‖ := by
          rw [norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
      _ ≤ ‖x‖ + ‖x‖ := add_le_add (hx _ _) (hx _ _)
      _ = 2 * ‖x‖ := by ring

private theorem skew_one_add_isUnit_det {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : Aᴴ = -A) :
    IsUnit (1 + A).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  have hsub : (1 + A) *ᵥ (v - w) = 0 := by
    rw [Matrix.mulVec_sub, hvw, sub_self]
  set u := v - w
  have hu : A *ᵥ u = -u := by
    have h1 : u + A *ᵥ u = 0 := by
      simpa only [Matrix.add_mulVec, Matrix.one_mulVec] using hsub
    exact eq_neg_of_add_eq_zero_right h1
  have hre0 : (dotProduct (star u) (A *ᵥ u)).re = 0 := by
    have hconj : star (dotProduct (star u) (A *ᵥ u)) = -dotProduct (star u) (A *ᵥ u) := by
      calc star (dotProduct (star u) (A *ᵥ u))
          = dotProduct (star (A *ᵥ u)) u := by
              simp only [dotProduct, star_sum, star_mul, star_star, Pi.star_apply]
        _ = dotProduct (star u ᵥ* Aᴴ) u := by
              rw [Matrix.star_mulVec]
        _ = dotProduct (star u) (Aᴴ *ᵥ u) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = dotProduct (star u) ((-A) *ᵥ u) := by rw [hA]
        _ = -dotProduct (star u) (A *ᵥ u) := by
              rw [Matrix.neg_mulVec, dotProduct_neg]
    have hre := congrArg Complex.re hconj
    simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
    linarith
  have hnorm : (∑ i : I, ‖u i‖ ^ 2) = 0 := by
    have hneg : (dotProduct (star u) (A *ᵥ u)).re = -(∑ i : I, ‖u i‖ ^ 2) := by
      rw [hu, dotProduct_neg, Complex.neg_re]
      congr 1
      simp only [dotProduct, Pi.star_apply, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
        Complex.normSq_eq_norm_sq]
    linarith
  have hu0 : u = 0 := by
    funext i
    have hi : ‖u i‖ ^ 2 = 0 := by
      have hge : ∀ j ∈ (Finset.univ : Finset I), (0 : ℝ) ≤ ‖u j‖ ^ 2 :=
        fun j _ => sq_nonneg _
      exact (Finset.sum_eq_zero_iff_of_nonneg hge).mp hnorm i (Finset.mem_univ i)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
  exact sub_eq_zero.mp hu0

private def cayleyMat {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) : Matrix I I ℂ :=
  (1 - A) * (1 + A)⁻¹

private theorem cayleyMat_mem_unitaryGroup {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : Aᴴ = -A) :
    cayleyMat A ∈ Matrix.unitaryGroup I ℂ := by
  have hunit : IsUnit (1 + A).det := skew_one_add_isUnit_det A hA
  have hmulL : (1 + A)⁻¹ * (1 + A) = 1 := Matrix.nonsing_inv_mul (1 + A) hunit
  have hmulR : (1 + A) * (1 + A)⁻¹ = 1 := Matrix.mul_nonsing_inv (1 + A) hunit
  have hH1 : (1 + A)ᴴ = 1 - A := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hA, sub_eq_add_neg]
  have hH2 : (1 - A)ᴴ = 1 + A := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA, sub_neg_eq_add]
  have hinvH : ((1 + A)⁻¹)ᴴ * (1 - A) = 1 := by
    calc ((1 + A)⁻¹)ᴴ * (1 - A)
        = ((1 + A)⁻¹)ᴴ * (1 + A)ᴴ := by rw [hH1]
      _ = ((1 + A) * (1 + A)⁻¹)ᴴ := (Matrix.conjTranspose_mul _ _).symm
      _ = 1 := by rw [hmulR, Matrix.conjTranspose_one]
  have hcomm : (1 + A) * (1 - A) = (1 - A) * (1 + A) := by
    simp only [mul_sub, mul_add, add_mul, sub_mul, Matrix.one_mul, Matrix.mul_one]
    abel
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, cayleyMat,
    Matrix.conjTranspose_mul, hH2]
  calc ((1 + A)⁻¹)ᴴ * (1 + A) * ((1 - A) * (1 + A)⁻¹)
      = ((1 + A)⁻¹)ᴴ * ((1 + A) * (1 - A)) * (1 + A)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = ((1 + A)⁻¹)ᴴ * ((1 - A) * (1 + A)) * (1 + A)⁻¹ := by rw [hcomm]
    _ = (((1 + A)⁻¹)ᴴ * (1 - A)) * ((1 + A) * (1 + A)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hinvH, hmulR, Matrix.one_mul]

private theorem cayleyMat_sub_identity {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (hA : Aᴴ = -A) (hB : Bᴴ = -B) :
    (2 : ℂ) • (B - A) = (1 + A) * (cayleyMat A - cayleyMat B) * (1 + B) := by
  have hmulA : (1 + A) * cayleyMat A = 1 - A := by
    have hcomm : (1 + A) * (1 - A) = (1 - A) * (1 + A) := by
      simp only [mul_sub, mul_add, add_mul, sub_mul, Matrix.one_mul, Matrix.mul_one]
      abel
    calc (1 + A) * ((1 - A) * (1 + A)⁻¹)
        = ((1 + A) * (1 - A)) * (1 + A)⁻¹ := (Matrix.mul_assoc _ _ _).symm
      _ = ((1 - A) * (1 + A)) * (1 + A)⁻¹ := by rw [hcomm]
      _ = (1 - A) * ((1 + A) * (1 + A)⁻¹) := Matrix.mul_assoc _ _ _
      _ = 1 - A := by rw [Matrix.mul_nonsing_inv _ (skew_one_add_isUnit_det A hA), Matrix.mul_one]
  have hmulB : cayleyMat B * (1 + B) = 1 - B := by
    calc ((1 - B) * (1 + B)⁻¹) * (1 + B)
        = (1 - B) * ((1 + B)⁻¹ * (1 + B)) := Matrix.mul_assoc _ _ _
      _ = 1 - B := by rw [Matrix.nonsing_inv_mul _ (skew_one_add_isUnit_det B hB), Matrix.mul_one]
  symm
  calc (1 + A) * (cayleyMat A - cayleyMat B) * (1 + B)
      = ((1 + A) * cayleyMat A) * (1 + B) - (1 + A) * (cayleyMat B * (1 + B)) := by
          rw [mul_sub, sub_mul, Matrix.mul_assoc (1 + A) (cayleyMat B) (1 + B)]
    _ = (1 - A) * (1 + B) - (1 + A) * (1 - B) := by rw [hmulA, hmulB]
    _ = (2 : ℂ) • (B - A) := by
          ext i j
          simp only [mul_add, sub_mul, add_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring

private theorem cayleyMat_antiLipschitz {I : Type*} [Fintype I] [DecidableEq I]
    (A B : Matrix I I ℂ) (hA : Aᴴ = -A) (hB : Bᴴ = -B)
    (hAn : ∀ i j, ‖A i j‖ ≤ 1) (hBn : ∀ i j, ‖B i j‖ ≤ 1) :
    ‖(fun i j => (A - B) i j : I → I → ℂ)‖ ≤
      (2 * (Fintype.card I : ℝ) ^ 2) *
        ‖(fun i j => (cayleyMat A - cayleyMat B) i j : I → I → ℂ)‖ := by
  let D : I → I → ℂ := fun i j => (cayleyMat A - cayleyMat B) i j
  have hD : ∀ k l : I, ‖(cayleyMat A - cayleyMat B) k l‖ ≤ ‖D‖ := fun k l =>
    (norm_le_pi_norm (D k) l).trans (norm_le_pi_norm D k)
  have h1A : ∀ i k : I, ‖(1 + A) i k‖ ≤ 2 := fun i k => by
    calc ‖(1 : Matrix I I ℂ) i k + A i k‖
        ≤ ‖(1 : Matrix I I ℂ) i k‖ + ‖A i k‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add (by by_cases h : i = k <;> simp [Matrix.one_apply, h]) (hAn i k)
      _ = 2 := by norm_num
  have h1B : ∀ l j : I, ‖(1 + B) l j‖ ≤ 2 := fun l j => by
    calc ‖(1 : Matrix I I ℂ) l j + B l j‖
        ≤ ‖(1 : Matrix I I ℂ) l j‖ + ‖B l j‖ := norm_add_le _ _
      _ ≤ 1 + 1 := add_le_add (by by_cases h : l = j <;> simp [Matrix.one_apply, h]) (hBn l j)
      _ = 2 := by norm_num
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  have hid := congrFun (congrFun (cayleyMat_sub_identity A B hA hB) i) j
  have h2 : 2 * ‖(A - B) i j‖ = ‖((1 + A) * (cayleyMat A - cayleyMat B) * (1 + B)) i j‖ := by
    rw [← hid, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_ofNat]
    have : ‖(B - A) i j‖ = ‖(A - B) i j‖ := by
      show ‖B i j - A i j‖ = ‖A i j - B i j‖
      exact norm_sub_rev _ _
    rw [this]
  have hbound : ‖((1 + A) * (cayleyMat A - cayleyMat B) * (1 + B)) i j‖ ≤
      4 * (Fintype.card I : ℝ) ^ 2 * ‖D‖ := by
    simp only [Matrix.mul_apply]
    calc ‖∑ l : I, (∑ k : I, (1 + A) i k * (cayleyMat A - cayleyMat B) k l) * (1 + B) l j‖
        ≤ ∑ l : I, ‖(∑ k : I, (1 + A) i k * (cayleyMat A - cayleyMat B) k l) * (1 + B) l j‖ :=
          norm_sum_le _ _
      _ ≤ ∑ l : I, (∑ k : I, 2 * ‖D‖) * 2 := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [norm_mul]
          refine mul_le_mul ?_ (h1B l j) (norm_nonneg _) (by positivity)
          calc ‖∑ k : I, (1 + A) i k * (cayleyMat A - cayleyMat B) k l‖
              ≤ ∑ k : I, ‖(1 + A) i k * (cayleyMat A - cayleyMat B) k l‖ := norm_sum_le _ _
            _ ≤ ∑ k : I, 2 * ‖D‖ := by
                refine Finset.sum_le_sum fun k _ => ?_
                rw [norm_mul]
                exact mul_le_mul (h1A i k) (hD k l) (norm_nonneg _) (by norm_num)
      _ = 4 * (Fintype.card I : ℝ) ^ 2 * ‖D‖ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  linarith

/-! ## Unconditional Hausdorff-dimension lower bound for `U(2^n)` -/

/-- Unconditional Hausdorff-dimension lower bound for `U(2^n)`: in the ambient matrix space
`(Fin n → Fin 2) → (Fin n → Fin 2) → ℂ`, the unitary group `unitaryEntrySet n` has Hausdorff
dimension at least `4 ^ n`. -/
theorem dimH_unitaryGroup_ge (n : ℕ) :
    ((4 ^ n : ℕ) : ℝ≥0∞) ≤ dimH (unitaryEntrySet n) := by
  let I := Fin n → Fin 2
  have hcardI : Fintype.card I = 2 ^ n := by simp [I]
  let d := 2 ^ n
  let e : I ≃ Fin d := (Fintype.equivFin I).trans (finCongr hcardI)
  let B : Set (Fin d → Fin d → ℝ) := Metric.ball (0 : Fin d → Fin d → ℝ) (1 / 2)
  let Φ : (Fin d → Fin d → ℝ) → (I → I → ℂ) :=
    fun x i j => cayleyMat (skewMatrix e x) i j
  have hΦ_mem : ∀ x, Φ x ∈ unitaryEntrySet n := fun x => by
    change Matrix.of (fun i j => cayleyMat (skewMatrix e x) i j) ∈ Matrix.unitaryGroup I ℂ
    exact cayleyMat_mem_unitaryGroup (skewMatrix e x) (skewMatrix_skew e x)
  have hK : ∀ x ∈ B, ∀ y ∈ B, ‖x - y‖ ≤ (2 * (d : ℝ) ^ 2) * ‖Φ x - Φ y‖ := by
    intro x hx y hy
    have hxn : ‖x‖ < 1 / 2 := by simpa [B, Metric.mem_ball, dist_zero_right] using hx
    have hyn : ‖y‖ < 1 / 2 := by simpa [B, Metric.mem_ball, dist_zero_right] using hy
    have hAx : ∀ i j, ‖skewMatrix e x i j‖ ≤ 1 := fun i j => by
      linarith [skewMatrix_entry_norm_le e x i j]
    have hAy : ∀ i j, ‖skewMatrix e y i j‖ ≤ 1 := fun i j => by
      linarith [skewMatrix_entry_norm_le e y i j]
    have h1 := norm_le_skewMatrix e (x - y)
    have h2 := cayleyMat_antiLipschitz (skewMatrix e x) (skewMatrix e y)
      (skewMatrix_skew e x) (skewMatrix_skew e y) hAx hAy
    rw [hcardI] at h2
    have hsub : (fun i j => skewMatrix e (x - y) i j : I → I → ℂ) =
        (fun i j => (skewMatrix e x - skewMatrix e y) i j) := by
      funext i j; rw [skewMatrix_sub]
    rw [hsub] at h1
    exact h1.trans h2
  have hBne : B.Nonempty := ⟨0, Metric.mem_ball_self (by norm_num)⟩
  let g : (I → I → ℂ) → (Fin d → Fin d → ℝ) := Function.invFunOn Φ B
  let K : NNReal := ⟨2 * (d : ℝ) ^ 2, by positivity⟩
  have hglip : LipschitzOnWith K g (Φ '' B) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    rintro u ⟨x, hx, rfl⟩ v ⟨y, hy, rfl⟩
    have hgx : g (Φ x) ∈ B ∧ Φ (g (Φ x)) = Φ x :=
      ⟨Function.invFunOn_mem ⟨x, hx, rfl⟩, Function.invFunOn_eq ⟨x, hx, rfl⟩⟩
    have hgy : g (Φ y) ∈ B ∧ Φ (g (Φ y)) = Φ y :=
      ⟨Function.invFunOn_mem ⟨y, hy, rfl⟩, Function.invFunOn_eq ⟨y, hy, rfl⟩⟩
    rw [dist_eq_norm, dist_eq_norm]
    have := hK (g (Φ x)) hgx.1 (g (Φ y)) hgy.1
    rw [hgx.2, hgy.2] at this
    exact this
  have hsubB : B ⊆ g '' (Φ '' B) := by
    intro x hx
    refine ⟨Φ x, ⟨x, hx, rfl⟩, ?_⟩
    have hgx : g (Φ x) ∈ B ∧ Φ (g (Φ x)) = Φ x :=
      ⟨Function.invFunOn_mem ⟨x, hx, rfl⟩, Function.invFunOn_eq ⟨x, hx, rfl⟩⟩
    have h0 := hK (g (Φ x)) hgx.1 x hx
    rw [hgx.2, sub_self, norm_zero, mul_zero] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)
  have hdimB : dimH B = ((4 ^ n : ℕ) : ℝ≥0∞) := by
    have hint : (interior B).Nonempty := by
      rw [Metric.isOpen_ball.interior_eq]
      exact hBne
    rw [Real.dimH_of_nonempty_interior hint]
    have hfr : Module.finrank ℝ (Fin d → Fin d → ℝ) = 4 ^ n := by
      simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, d]
      rw [← mul_pow]
      norm_num
    rw [hfr]
  calc ((4 ^ n : ℕ) : ℝ≥0∞)
      = dimH B := hdimB.symm
    _ ≤ dimH (g '' (Φ '' B)) := dimH_mono hsubB
    _ ≤ dimH (Φ '' B) := hglip.dimH_image_le
    _ ≤ dimH (unitaryEntrySet n) := dimH_mono (by rintro _ ⟨x, _, rfl⟩; exact hΦ_mem x)

/-! ## Section 8 gate-count lower bound (`c030`) and 3-qubit necessity (`c029` / `e003`) -/

private theorem dimH_kakReachable_le (n r : ℕ) :
    dimH (kakReachable n r) ≤ ((9 * r + 3 * n + 1 : ℕ) : ℝ≥0∞) := by
  unfold kakReachable
  rw [dimH_iUnion]
  refine iSup_le fun w => ?_
  calc dimH (Set.range (kakCircuitFn w.1))
      ≤ ((9 * w.1.length + 3 * n + 1 : ℕ) : ℝ≥0∞) := barenco_kakForm_dimH_le w.1
    _ ≤ ((9 * r + 3 * n + 1 : ℕ) : ℝ≥0∞) := by
        exact_mod_cast (by have := w.2; omega : 9 * w.1.length + 3 * n + 1 ≤ 9 * r + 3 * n + 1)

/-- Section 8 dimension-counting lower bound of [BarencoEtAl1995] (`c030`, p. 25):
for every `n ≥ 2` and every gate budget `r`:
1. The real-parameter inequality `9*r + 3*n + 1 ≥ 4^n` is equivalent to both
   `(r : ℝ) ≥ (4 : ℝ)^n / 9 - (n : ℝ) / 3 - 1 / 9` and `(4^n - 3*n - 1 + 8) / 9 ≤ r`.
2. The union `kakReachable n r` of all `≤ r`-gate 9-parameter KAK architectures (over all
   choices of wire pairs) has Hausdorff dimension at most `9 * r + 3 * n + 1`.
3. Whenever `r < (4^n - 3*n - 1 + 8) / 9` (equivalently
   `(r : ℝ) < (4 : ℝ)^n / 9 - (n : ℝ) / 3 - 1 / 9`), `dimH (kakReachable n r) < dimH (unitaryEntrySet n)`,
   the unreachable complement `unitaryEntrySet n \ kakReachable n r` retains full Hausdorff
   dimension `≥ 4^n`, and in particular there exists an `n`-qubit unitary unreachable by every
   `≤ r`-gate architecture. -/
theorem section8_dimension_conjecture_lower_bound (n r : ℕ) (hn : 2 ≤ n) :
    (4 ^ n ≤ 9 * r + 3 * n + 1 ↔ (4 : ℝ) ^ n / 9 - (n : ℝ) / 3 - 1 / 9 ≤ (r : ℝ)) ∧
      (4 ^ n ≤ 9 * r + 3 * n + 1 ↔ (4 ^ n - 3 * n - 1 + 8) / 9 ≤ r) ∧
      dimH (kakReachable n r) ≤ ((9 * r + 3 * n + 1 : ℕ) : ℝ≥0∞) ∧
      (r < (4 ^ n - 3 * n - 1 + 8) / 9 →
        dimH (kakReachable n r) < dimH (unitaryEntrySet n) ∧
        ((4 ^ n : ℕ) : ℝ≥0∞) ≤ dimH (unitaryEntrySet n \ kakReachable n r) ∧
        ∃ U, U ∈ unitaryEntrySet n ∧ U ∉ kakReachable n r) := by
  have hreal : 4 ^ n ≤ 9 * r + 3 * n + 1 ↔ (4 : ℝ) ^ n / 9 - (n : ℝ) / 3 - 1 / 9 ≤ (r : ℝ) := by
    constructor
    · intro h
      have hR : ((4 ^ n : ℕ) : ℝ) ≤ ((9 * r + 3 * n + 1 : ℕ) : ℝ) := Nat.cast_le.mpr h
      push_cast at hR
      linarith
    · intro h
      have hR : ((4 ^ n : ℕ) : ℝ) ≤ ((9 * r + 3 * n + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact Nat.cast_le.mp hR
  refine ⟨hreal, barenco_generic_length_threshold n r hn, dimH_kakReachable_le n r, ?_⟩
  intro hlt
  have hnat : 9 * r + 3 * n + 1 < 4 ^ n := (barenco_dimension_threshold n r hn).2 hlt
  have hstrict : ((9 * r + 3 * n + 1 : ℕ) : ℝ≥0∞) < ((4 ^ n : ℕ) : ℝ≥0∞) := by
    exact_mod_cast hnat
  have hU := dimH_unitaryGroup_ge n
  have hR := dimH_kakReachable_le n r
  have hlt_dim : dimH (kakReachable n r) < dimH (unitaryEntrySet n) :=
    lt_of_le_of_lt hR (lt_of_lt_of_le hstrict hU)
  have hcompl_dim : ((4 ^ n : ℕ) : ℝ≥0∞) ≤ dimH (unitaryEntrySet n \ kakReachable n r) := by
    have hcov : unitaryEntrySet n ⊆ (unitaryEntrySet n \ kakReachable n r) ∪ kakReachable n r :=
      fun x hx => by by_cases h : x ∈ kakReachable n r <;> simp [hx, h]
    have hmax : dimH (unitaryEntrySet n) ≤
        max (dimH (unitaryEntrySet n \ kakReachable n r)) (dimH (kakReachable n r)) := by
      calc dimH (unitaryEntrySet n)
          ≤ dimH ((unitaryEntrySet n \ kakReachable n r) ∪ kakReachable n r) := dimH_mono hcov
        _ = max (dimH (unitaryEntrySet n \ kakReachable n r)) (dimH (kakReachable n r)) :=
            dimH_union _ _
    have h4le : ((4 ^ n : ℕ) : ℝ≥0∞) ≤
        max (dimH (unitaryEntrySet n \ kakReachable n r)) (dimH (kakReachable n r)) :=
      hU.trans hmax
    rcases le_max_iff.mp h4le with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt (h.trans hR) hstrict) (lt_irrefl _)
  have hex : ∃ U, U ∈ unitaryEntrySet n ∧ U ∉ kakReachable n r := by
    by_contra hno
    push Not at hno
    have hsub : unitaryEntrySet n ⊆ kakReachable n r := fun U hU => hno U hU
    exact (lt_irrefl _ (lt_of_le_of_lt (dimH_mono hsub) hlt_dim)).elim
  exact ⟨hlt_dim, hcompl_dim, hex⟩

/-- Section 8 three-qubit parameter-count progression (`c029`, p. 26): for `n = 3` qubits,
`dim U(8) = 4^3 = 64`, one `U(4)` gate contributes `16` real parameters, and adding subsequent
two-qubit gates yields the exact progression `16, 28, 37, 46, 55, 64` (matching
`9 * r + 3 * 3 + 1` for `r = 2, 3, 4, 5, 6`), with `r = 6` the minimal gate count reaching `64`. -/
theorem section8_three_qubit_dim_progression :
    4 ^ 3 = 64 ∧
      15 + 1 = 16 ∧
      9 * 2 + 3 * 3 + 1 = 28 ∧
      9 * 3 + 3 * 3 + 1 = 37 ∧
      9 * 4 + 3 * 3 + 1 = 46 ∧
      9 * 5 + 3 * 3 + 1 = 55 ∧
      9 * 6 + 3 * 3 + 1 = 64 ∧
      (4 ^ 3 - 3 * 3 - 1 + 8) / 9 = 6 := by
  norm_num

/-- Unconditional necessity half of the Section 8 three-qubit claim (`c029` & boundary witness
`e003`, p. 26): the union of ALL 3-qubit circuits with `≤ 5` two-qubit `U(4)` gates (in
9-parameter KAK form with arbitrary initial local `SU(2)⊗³` layer and global phase) has
Hausdorff dimension at most `55 < 64 ≤ dimH U(8)`, so `≤ 5` two-qubit gates cannot cover
`U(8)` and `6` gates is strictly necessary. -/
theorem five_two_qubit_gates_insufficient_for_U8 :
    dimH (kakReachable 3 5) ≤ (55 : ℝ≥0∞) ∧
      (64 : ℝ≥0∞) ≤ dimH (unitaryEntrySet 3) ∧
      dimH (kakReachable 3 5) < dimH (unitaryEntrySet 3) ∧
      (64 : ℝ≥0∞) ≤ dimH (unitaryEntrySet 3 \ kakReachable 3 5) ∧
      ∃ U, U ∈ unitaryEntrySet 3 ∧ U ∉ kakReachable 3 5 := by
  obtain ⟨_, _, hR, hlt⟩ := section8_dimension_conjecture_lower_bound 3 5 (by decide)
  obtain ⟨hstrict, hcompl, hex⟩ := hlt (by norm_num)
  have hU : (64 : ℝ≥0∞) ≤ dimH (unitaryEntrySet 3) := by
    have h64 : ((4 ^ 3 : ℕ) : ℝ≥0∞) = 64 := by norm_num
    rw [← h64]
    exact dimH_unitaryGroup_ge 3
  have hR55 : dimH (kakReachable 3 5) ≤ (55 : ℝ≥0∞) := by
    have h55 : ((9 * 5 + 3 * 3 + 1 : ℕ) : ℝ≥0∞) = 55 := by norm_num
    rw [← h55]
    exact hR
  have hcompl64 : (64 : ℝ≥0∞) ≤ dimH (unitaryEntrySet 3 \ kakReachable 3 5) := by
    have h64 : ((4 ^ 3 : ℕ) : ℝ≥0∞) = 64 := by norm_num
    rw [← h64]
    exact hcompl
  exact ⟨hR55, hU, hstrict, hcompl64, hex⟩

end QatlibQuantumCircuits.ElemGates95
