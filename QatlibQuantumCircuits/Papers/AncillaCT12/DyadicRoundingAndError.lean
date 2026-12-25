module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import QatlibQuantumCircuits.Papers.AncillaCT12.ControlledError
public import QatlibQuantumCircuits.Papers.CliffordCoeff18.CliffordCoefficient

/-!
# Dyadic Rounding, Four-Square State Completion, and Controlled Phase Error

Kliuchnikov, Maslov, and Mosca, arXiv:1212.0822v2, §§2.1–2.2 (p. 3).
-/

@[expose] public section

section C004

/-!
# Dyadic phase preparation by a four-square completion

Kliuchnikov, Maslov and Mosca, arXiv:1212.0822v2, §2.1, p. 3.
The four-square equation and its induced two-qubit state are kept together.
-/

namespace QatlibQuantumCircuits.AncillaCT12.Target

/-- For `0 ≤ φ ≤ π/4` and `k ∈ ℕ`, dyadic rounding leaves a nonnegative
integer mass that can be completed to four integer squares.  The resulting
four-amplitude vector is normalized and has entries in `ℤ[i, 1/√2]`. -/
def Candidate : Prop :=
  ∀ φ : ℝ, 0 ≤ φ → φ ≤ Real.pi / 4 → ∀ k : ℕ,
    let D : ℝ := (2 ^ k : ℝ)
    let x : ℤ := ⌊D * Real.cos φ⌋
    let y : ℤ := ⌊D * Real.sin φ⌋
    ∃ a b c d : ℤ,
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (4 ^ k : ℤ) - x ^ 2 - y ^ 2 ∧
      ∃ v : Fin 4 → ℂ,
        v = ![(x + Complex.I * y) / D, 0, (a + Complex.I * b) / D,
          (c + Complex.I * d) / D] ∧
        (∑ i, ‖v i‖ ^ 2 = 1) ∧
        ∀ i, v i ∈ QatlibQuantumCircuits.CliffordCoeff18.coefficientRing

end QatlibQuantumCircuits.AncillaCT12.Target

/-
Copyright (c) 2019 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes

The four-square arguments are reproduced from Mathlib.NumberTheory.SumFourSquares
because that module has no object file in the pinned cache.
-/


open Finset Polynomial FiniteField Equiv

/-- **Euler's four-square identity**. -/
private theorem euler_four_squares {R : Type*} [CommRing R] (a b c d x y z w : R) :
    (a * x - b * y - c * z - d * w) ^ 2 + (a * y + b * x + c * w - d * z) ^ 2 +
      (a * z - b * w + c * x + d * y) ^ 2 + (a * w + b * z - c * y + d * x) ^ 2 =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by ring

/-- **Euler's four-square identity**, a version for natural numbers. -/
private theorem nat_euler_four_squares (a b c d x y z w : ℕ) :
    ((a : ℤ) * x - b * y - c * z - d * w).natAbs ^ 2 +
      ((a : ℤ) * y + b * x + c * w - d * z).natAbs ^ 2 +
      ((a : ℤ) * z - b * w + c * x + d * y).natAbs ^ 2 +
      ((a : ℤ) * w + b * z - c * y + d * x).natAbs ^ 2 =
      (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) := by
  rw [← Int.natCast_inj]
  push_cast
  simp only [sq_abs, _root_.euler_four_squares]

namespace FourSquaresAux

private theorem sq_add_sq_of_two_mul_sq_add_sq {m x y : ℤ} (h : 2 * m = x ^ 2 + y ^ 2) :
    m = ((x - y) / 2) ^ 2 + ((x + y) / 2) ^ 2 :=
  have : Even (x ^ 2 + y ^ 2) := by simp [← h]
  mul_right_injective₀ (show (2 * 2 : ℤ) ≠ 0 by decide) <|
    calc
      2 * 2 * m = (x - y) ^ 2 + (x + y) ^ 2 := by rw [mul_assoc, h]; ring
      _ = (2 * ((x - y) / 2)) ^ 2 + (2 * ((x + y) / 2)) ^ 2 := by
        rw [Int.mul_ediv_cancel' _, Int.mul_ediv_cancel' _] <;>
          simpa [sq, parity_simps, ← even_iff_two_dvd]
      _ = 2 * 2 * (((x - y) / 2) ^ 2 + ((x + y) / 2) ^ 2) := by nlinarith

private theorem lt_of_sum_four_squares_eq_mul {a b c d k m : ℕ}
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = k * m)
    (ha : 2 * a < m) (hb : 2 * b < m) (hc : 2 * c < m) (hd : 2 * d < m) :
    k < m := by nlinarith

private theorem exists_sq_add_sq_add_one_eq_mul (p : ℕ) [hp : Fact p.Prime] :
    ∃ (a b k : ℕ), 0 < k ∧ k < p ∧ a ^ 2 + b ^ 2 + 1 = k * p := by
  rcases hp.1.eq_two_or_odd' with (rfl | hodd)
  · use 1, 0, 1; simp
  rcases Nat.sq_add_sq_zmodEq p (-1) with ⟨a, b, ha, hb, hab⟩
  rcases Int.modEq_iff_dvd.1 hab.symm with ⟨k, hk⟩
  rw [sub_neg_eq_add, mul_comm] at hk
  have hk₀ : 0 < k := by
    refine pos_of_mul_pos_left ?_ (Nat.cast_nonneg p)
    rw [← hk]
    positivity
  lift k to ℕ using hk₀.le
  refine ⟨a, b, k, Nat.cast_pos.1 hk₀, ?_, mod_cast hk⟩
  replace hk : a ^ 2 + b ^ 2 + 1 ^ 2 + 0 ^ 2 = k * p := mod_cast hk
  refine lt_of_sum_four_squares_eq_mul hk ?_ ?_ ?_ ?_
  · exact (mul_le_mul' le_rfl ha).trans_lt (Nat.mul_div_lt_iff_not_dvd.2 hodd.not_two_dvd_nat)
  · exact (mul_le_mul' le_rfl hb).trans_lt (Nat.mul_div_lt_iff_not_dvd.2 hodd.not_two_dvd_nat)
  · exact lt_of_le_of_ne hp.1.two_le (hodd.ne_two_of_dvd_nat (dvd_refl _)).symm
  · exact hp.1.pos

end FourSquaresAux

namespace FourSquaresAux

private theorem sum_four_squares_of_two_mul_sum_four_squares {m a b c d : ℤ}
    (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 2 * m) :
    ∃ w x y z : ℤ, w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = m := by
  have : ∀ f : Fin 4 → ZMod 2, f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 + f 3 ^ 2 = 0 → ∃ i : Fin 4,
      f i ^ 2 + f (swap i 0 1) ^ 2 = 0 ∧ f (swap i 0 2) ^ 2 + f (swap i 0 3) ^ 2 = 0 := by
    decide
  set f : Fin 4 → ℤ := ![a, b, c, d]
  obtain ⟨i, hσ⟩ := this (fun x => ↑(f x)) <| by
    rw [← @zero_mul (ZMod 2) _ m, ← show ((2 : ℤ) : ZMod 2) = 0 from rfl, ← Int.cast_mul, ← h]
    simp only [Int.cast_add, Int.cast_pow]
    rfl
  set σ := swap i 0
  obtain ⟨x, hx⟩ : (2 : ℤ) ∣ f (σ 0) ^ 2 + f (σ 1) ^ 2 :=
    (CharP.intCast_eq_zero_iff (ZMod 2) 2 _).1 <| by
      simpa only [σ, Int.cast_pow, Int.cast_add, Equiv.swap_apply_right, ZMod.pow_card] using! hσ.1
  obtain ⟨y, hy⟩ : (2 : ℤ) ∣ f (σ 2) ^ 2 + f (σ 3) ^ 2 :=
    (CharP.intCast_eq_zero_iff (ZMod 2) 2 _).1 <| by
      simpa only [Int.cast_pow, Int.cast_add, ZMod.pow_card] using! hσ.2
  refine ⟨(f (σ 0) - f (σ 1)) / 2, (f (σ 0) + f (σ 1)) / 2, (f (σ 2) - f (σ 3)) / 2,
    (f (σ 2) + f (σ 3)) / 2, ?_⟩
  rw [← sq_add_sq_of_two_mul_sq_add_sq hx.symm, add_assoc,
    ← sq_add_sq_of_two_mul_sq_add_sq hy.symm, ← mul_right_inj' two_ne_zero, ← h, mul_add]
  have : (∑ x, f (σ x) ^ 2) = ∑ x, f x ^ 2 := Equiv.sum_comp σ (f · ^ 2)
  simpa only [← hx, ← hy, Fin.sum_univ_four, add_assoc] using! this

/-- Lagrange's **four squares theorem** for a prime number. Use `FourSquaresAux.sum_four_squares_nat` instead. -/
private theorem prime_sum_four_squares {p : ℕ} (hp : p.Prime) :
    ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = p := by
  classical
  have := Fact.mk hp
  have natAbs_iff {a b c d : ℤ} {k : ℕ} :
      a.natAbs ^ 2 + b.natAbs ^ 2 + c.natAbs ^ 2 + d.natAbs ^ 2 = k ↔
        a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = k := by
    rw [← @Nat.cast_inj ℤ]; push_cast [sq_abs]; rfl
  have hm : ∃ m < p, 0 < m ∧ ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = m * p := by
    obtain ⟨a, b, k, hk₀, hkp, hk⟩ := exists_sq_add_sq_add_one_eq_mul p
    refine ⟨k, hkp, hk₀, a, b, 1, 0, ?_⟩
    simpa
  rcases Nat.findX hm with ⟨m, ⟨hmp, hm₀, a, b, c, d, habcd⟩, hmin⟩
  rcases (Nat.one_le_iff_ne_zero.2 hm₀.ne').eq_or_lt with rfl | hm₁
  · use a, b, c, d; simpa using habcd
  exfalso
  have : NeZero m := ⟨hm₀.ne'⟩
  by_cases hm : 2 ∣ m
  · rcases hm with ⟨m, rfl⟩
    rw [mul_pos_iff_of_pos_left two_pos] at hm₀
    have hm₂ : m < 2 * m := by simpa [two_mul]
    apply_fun (Nat.cast : ℕ → ℤ) at habcd
    push_cast [mul_assoc] at habcd
    obtain ⟨_, _, _, _, h⟩ := sum_four_squares_of_two_mul_sum_four_squares habcd
    exact hmin m hm₂ ⟨hm₂.trans hmp, hm₀, _, _, _, _, natAbs_iff.2 h⟩
  · obtain ⟨f, hf_lt, hf_mod⟩ :
        ∃ f : ℕ → ℤ, (∀ x, 2 * (f x).natAbs < m) ∧ ∀ x, (f x : ZMod m) = x := by
      refine ⟨fun x ↦ (x : ZMod m).valMinAbs, fun x ↦ ?_, fun x ↦ (x : ZMod m).coe_valMinAbs⟩
      exact (mul_le_mul' le_rfl (x : ZMod m).natAbs_valMinAbs_le).trans_lt
        (Nat.mul_div_lt_iff_not_dvd.2 hm)
    obtain ⟨r, hr⟩ :
        m ∣ (f a).natAbs ^ 2 + (f b).natAbs ^ 2 + (f c).natAbs ^ 2 + (f d).natAbs ^ 2 := by
      simp only [← Int.natCast_dvd_natCast, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast [hf_mod, sq_abs]
      norm_cast
      simp [habcd]
    rcases (Nat.zero_le r).eq_or_lt with rfl | hr₀
    · replace hr : f a = 0 ∧ f b = 0 ∧ f c = 0 ∧ f d = 0 := by simpa [and_assoc] using hr
      obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨c, rfl⟩, ⟨d, rfl⟩⟩ : m ∣ a ∧ m ∣ b ∧ m ∣ c ∧ m ∣ d := by
        simp only [← ZMod.natCast_eq_zero_iff, ← hf_mod, hr, Int.cast_zero, and_self]
      have : m * m ∣ m * p := habcd ▸ ⟨a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2, by ring⟩
      rw [mul_dvd_mul_iff_left hm₀.ne'] at this
      exact (hp.eq_one_or_self_of_dvd _ this).elim hm₁.ne' hmp.ne
    have hrm : r < m := by
      rw [mul_comm] at hr
      apply lt_of_sum_four_squares_eq_mul hr <;> apply hf_lt
    rsuffices ⟨w, x, y, z, hw, hx, hy, hz, h⟩ : ∃ w x y z : ℤ, ↑m ∣ w ∧ ↑m ∣ x ∧ ↑m ∣ y ∧ ↑m ∣ z ∧
      w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = ↑(m * r) * ↑(m * p)
    · have : (w / m) ^ 2 + (x / m) ^ 2 + (y / m) ^ 2 + (z / m) ^ 2 = ↑(r * p) := by
        refine mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.2 hm₀.ne')) ?_
        conv_rhs => rw [← Nat.cast_pow, ← Nat.cast_mul, sq m, mul_mul_mul_comm, Nat.cast_mul, ← h]
        simp only [mul_add, ← mul_pow, Int.mul_ediv_cancel', *]
      rw [← natAbs_iff] at this
      exact hmin r hrm ⟨hrm.trans hmp, hr₀, _, _, _, _, this⟩
    replace hr : (f b) ^ 2 + (f a) ^ 2 + (f d) ^ 2 + (-f c) ^ 2 = ↑(m * r) := by
      rw [← natAbs_iff, Int.natAbs_neg, ← hr]
      ac_rfl
    have := congr($hr * $habcd)
    simp only [← _root_.euler_four_squares, Nat.cast_add, Nat.cast_pow] at this
    refine ⟨_, _, _, _, ?_, ?_, ?_, ?_, this⟩
    · simp [← ZMod.intCast_zmod_eq_zero_iff_dvd, hf_mod, mul_comm]
    · suffices ((a : ZMod m) ^ 2 + (b : ZMod m) ^ 2 + (c : ZMod m) ^ 2 + (d : ZMod m) ^ 2) = 0 by
        simpa [← ZMod.intCast_zmod_eq_zero_iff_dvd, hf_mod, sq, add_comm, add_assoc,
          add_left_comm] using this
      norm_cast
      simp [habcd]
    · simp [← ZMod.intCast_zmod_eq_zero_iff_dvd, hf_mod, mul_comm]
    · simp [← ZMod.intCast_zmod_eq_zero_iff_dvd, hf_mod, mul_comm]

/-- **Four squares theorem** -/
private theorem sum_four_squares_nat (n : ℕ) : ∃ a b c d : ℕ, a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = n := by
  induction n using Nat.recOnMul with
  | zero => exact ⟨0, 0, 0, 0, rfl⟩
  | one => exact ⟨1, 0, 0, 0, rfl⟩
  | prime p hp => exact prime_sum_four_squares hp
  | mul m n hm hn =>
    rcases hm with ⟨a, b, c, d, rfl⟩
    rcases hn with ⟨w, x, y, z, rfl⟩
    exact ⟨_, _, _, _, nat_euler_four_squares _ _ _ _ _ _ _ _⟩

end FourSquaresAux

/-- §2.1 (p. 3): for 0 ≤ φ ≤ π/4 and k ∈ ℕ, Lagrange four-square completion produces a normalized 2-qubit state |v⟩ over ℤ[i, 1/√2] with amplitude γ = (⌊2^k cos φ⌋ + i ⌊2^k sin φ⌋) / 2^k on |00⟩. -/
theorem QatlibQuantumCircuits.AncillaCT12.dyadic_four_square_completion : QatlibQuantumCircuits.AncillaCT12.Target.Candidate := by
  intro φ hφ0 hφ4 k
  dsimp only
  set D : ℝ := (2 ^ k : ℝ) with hDdef
  set x : ℤ := ⌊D * Real.cos φ⌋ with hxdef
  set y : ℤ := ⌊D * Real.sin φ⌋ with hydef
  have hDpos : 0 < D := by
    dsimp [D]
    exact pow_pos (by norm_num) k
  have hcos0 : 0 ≤ Real.cos φ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [hφ4, Real.pi_pos]⟩
  have hsin0 : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith [hφ4, Real.pi_pos])
  have hx0 : 0 ≤ x := Int.floor_nonneg.2 (mul_nonneg hDpos.le hcos0)
  have hy0 : 0 ≤ y := Int.floor_nonneg.2 (mul_nonneg hDpos.le hsin0)
  have hxle : (x : ℝ) ≤ D * Real.cos φ := Int.floor_le _
  have hyle : (y : ℝ) ≤ D * Real.sin φ := Int.floor_le _
  have hxsq : (x : ℝ) ^ 2 ≤ (D * Real.cos φ) ^ 2 :=
    (sq_le_sq₀ (Int.cast_nonneg hx0) (mul_nonneg hDpos.le hcos0)).mpr hxle
  have hysq : (y : ℝ) ^ 2 ≤ (D * Real.sin φ) ^ 2 :=
    (sq_le_sq₀ (Int.cast_nonneg hy0) (mul_nonneg hDpos.le hsin0)).mpr hyle
  have hsum : (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ≤ D ^ 2 := by
    calc
      (x : ℝ) ^ 2 + (y : ℝ) ^ 2 ≤ (D * Real.cos φ) ^ 2 + (D * Real.sin φ) ^ 2 :=
        add_le_add hxsq hysq
      _ = D ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
      _ = D ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hDsq : D ^ 2 = ((4 ^ k : ℕ) : ℝ) := by
    rw [hDdef]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
  have hres_nonneg : 0 ≤ ((4 ^ k : ℕ) : ℤ) - x ^ 2 - y ^ 2 := by
    have h : ((x ^ 2 + y ^ 2 : ℤ) : ℝ) ≤ ((4 ^ k : ℕ) : ℝ) := by
      calc
        ((x ^ 2 + y ^ 2 : ℤ) : ℝ) = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by push_cast; ring
        _ ≤ D ^ 2 := hsum
        _ = ((4 ^ k : ℕ) : ℝ) := hDsq
    norm_cast at h ⊢
    linarith
  obtain ⟨N, hNcast⟩ : ∃ N : ℕ, (N : ℤ) = ((4 ^ k : ℕ) : ℤ) - x ^ 2 - y ^ 2 :=
    ⟨_, Int.toNat_of_nonneg hres_nonneg⟩
  obtain ⟨a, b, c, d, hN⟩ := FourSquaresAux.sum_four_squares_nat N
  have hsquares : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 =
      ((4 ^ k : ℕ) : ℤ) - x ^ 2 - y ^ 2 := by
    calc
      (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2 = (N : ℤ) := by exact_mod_cast hN
      _ = ((4 ^ k : ℕ) : ℤ) - x ^ 2 - y ^ 2 := hNcast
  have htotal : (x ^ 2 + y ^ 2 : ℤ) +
      ((a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 + (d : ℤ) ^ 2) = ((4 ^ k : ℕ) : ℤ) := by
    linarith [hsquares]
  have hnorm (p q : ℤ) :
      ‖((p : ℂ) + Complex.I * (q : ℂ)) / D‖ ^ 2 =
        ((p : ℝ) ^ 2 + (q : ℝ) ^ 2) / D ^ 2 := by
    rw [show ((p : ℂ) + Complex.I * (q : ℂ)) = (p : ℝ) + (q : ℝ) * Complex.I by
        simp [mul_comm],
      Complex.norm_div, div_pow, Complex.norm_add_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hDpos, Real.sq_sqrt (by positivity)]
  have hroot : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ∈
      QatlibQuantumCircuits.CliffordCoeff18.coefficientRing := by
    exact Subring.subset_closure (by simp)
  have hreal : (Real.sqrt 2)⁻¹ ^ (2 * k) = (2 ^ k : ℝ)⁻¹ := by
    rw [inv_pow, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hden : ((2 ^ k : ℝ) : ℂ)⁻¹ ∈
      QatlibQuantumCircuits.CliffordCoeff18.coefficientRing := by
    have h := QatlibQuantumCircuits.CliffordCoeff18.coefficientRing.pow_mem hroot (2 * k)
    rw [← Complex.ofReal_pow, hreal, Complex.ofReal_inv] at h
    exact h
  have hmem (p q : ℤ) : ((p : ℂ) + Complex.I * (q : ℂ)) / D ∈
      QatlibQuantumCircuits.CliffordCoeff18.coefficientRing := by
    rw [div_eq_mul_inv]
    exact QatlibQuantumCircuits.CliffordCoeff18.coefficientRing.mul_mem
      (QatlibQuantumCircuits.CliffordCoeff18.coefficientRing.add_mem
        (intCast_mem _ p)
        (QatlibQuantumCircuits.CliffordCoeff18.coefficientRing.mul_mem
          (Subring.subset_closure (by simp)) (intCast_mem _ q))) hden
  refine ⟨a, b, c, d, hsquares,
    ![(x + Complex.I * y) / D, 0, ((a : ℤ) + Complex.I * (b : ℤ)) / D,
      ((c : ℤ) + Complex.I * (d : ℤ)) / D], rfl, ?_, ?_⟩
  · rw [Fin.sum_univ_four]
    change
      ‖((x + Complex.I * y) / D : ℂ)‖ ^ 2 +
      ‖(0 : ℂ)‖ ^ 2 +
      ‖(((a : ℤ) + Complex.I * (b : ℤ)) / D : ℂ)‖ ^ 2 +
      ‖(((c : ℤ) + Complex.I * (d : ℤ)) / D : ℂ)‖ ^ 2 = 1
    rw [norm_zero, show (0 : ℝ) ^ 2 = 0 by simp,
      hnorm x y, hnorm a b, hnorm c d]
    field_simp [hDpos.ne']
    have htotal_real : ((x : ℝ) ^ 2 + (y : ℝ) ^ 2 +
        ((((a : ℤ) : ℝ) ^ 2 + ((b : ℤ) : ℝ) ^ 2 + ((c : ℤ) : ℝ) ^ 2 +
          ((d : ℤ) : ℝ) ^ 2))) =
        ((4 ^ k : ℕ) : ℝ) := by
      calc
        _ = (((x ^ 2 + y ^ 2 : ℤ) +
          ((a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 : ℤ))) : ℝ) := by
          push_cast
          ring
        _ = (((4 ^ k : ℕ) : ℤ) : ℝ) := by exact_mod_cast htotal
        _ = ((4 ^ k : ℕ) : ℝ) := by
          push_cast
          rfl
    linarith [htotal_real, hDsq]
  · intro i
    fin_cases i
    · exact hmem x y
    · simp
    · exact hmem a b
    · exact hmem c d

end C004

section C005

/-!
# Size of the four-square residual

Kliuchnikov, Maslov and Mosca, arXiv:1212.0822v2, §2.1, p.3.
The residual in the four-square equation is linear in `2^k`, uniformly
for `0 ≤ φ ≤ π/4`.
-/


open Real

namespace QatlibQuantumCircuits.AncillaCT12.ResidualBound

def Candidate : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧
    (∀ k : ℕ, ∀ φ : ℝ, 0 ≤ φ → φ ≤ π / 4 →
      4 ^ k
        - ((⌊2 ^ k * cos φ⌋ : ℤ) : ℝ) ^ 2
        - ((⌊2 ^ k * sin φ⌋ : ℤ) : ℝ) ^ 2
        ≤ 4 * 2 ^ k + c) ∧
    (∀ k : ℕ, ∀ φ : ℝ, 0 ≤ φ → φ ≤ π / 4 →
      4 ^ k
        - ((⌊2 ^ k * cos φ⌋ : ℤ) : ℝ) ^ 2
        - ((⌊2 ^ k * sin φ⌋ : ℤ) : ℝ) ^ 2
        ≤ (4 + c) * 2 ^ k)

end QatlibQuantumCircuits.AncillaCT12.ResidualBound

open Real

/-- §2.1 (p. 3): the four-square integer residual M = 4^k − ⌊2^k cos φ⌋² − ⌊2^k sin φ⌋² satisfies M ≤ 4 · 2^k + C = O(2^k) uniformly on 0 ≤ φ ≤ π/4. -/
theorem QatlibQuantumCircuits.AncillaCT12.four_square_residual_linear_bound : QatlibQuantumCircuits.AncillaCT12.ResidualBound.Candidate := by
  have key : ∀ x m : ℝ, 0 ≤ m → m ≤ x → x < m + 1 → x ^ 2 - m ^ 2 ≤ 2 * x := by
    intro x m hm0 hmx hxm
    have h1 : 0 ≤ x - m := by linarith
    have h2 : 0 ≤ 2 - (x - m) := by linarith
    have h3 : 0 ≤ 1 - (x - m) := by linarith
    linarith [mul_nonneg h1 h2, mul_nonneg hm0 h3]
  have hmain : ∀ k : ℕ, ∀ φ : ℝ, 0 ≤ φ → φ ≤ π / 4 →
      4 ^ k - ((⌊2 ^ k * cos φ⌋ : ℤ) : ℝ) ^ 2 - ((⌊2 ^ k * sin φ⌋ : ℤ) : ℝ) ^ 2
        ≤ 4 * 2 ^ k + 2 := by
    intro k φ hφ0 hφ1
    have hpi := Real.pi_pos
    have hcos0 : 0 ≤ cos φ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hsin0 : 0 ≤ sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith)
    have hcos1 : cos φ ≤ 1 := Real.cos_le_one φ
    have hsin1 : sin φ ≤ 1 := Real.sin_le_one φ
    have h2k0 : (0:ℝ) < 2 ^ k := by positivity
    have hm0 : (0:ℝ) ≤ ((⌊2 ^ k * cos φ⌋ : ℤ) : ℝ) := by
      have h : (0:ℤ) ≤ ⌊2 ^ k * cos φ⌋ := Int.floor_nonneg.mpr (mul_nonneg (le_of_lt h2k0) hcos0)
      exact_mod_cast h
    have hn0 : (0:ℝ) ≤ ((⌊2 ^ k * sin φ⌋ : ℤ) : ℝ) := by
      have h : (0:ℤ) ≤ ⌊2 ^ k * sin φ⌋ := Int.floor_nonneg.mpr (mul_nonneg (le_of_lt h2k0) hsin0)
      exact_mod_cast h
    have hu_sq := key (2 ^ k * cos φ) ((⌊2 ^ k * cos φ⌋ : ℤ) : ℝ) hm0
      (Int.floor_le _) (Int.lt_floor_add_one _)
    have hv_sq := key (2 ^ k * sin φ) ((⌊2 ^ k * sin φ⌋ : ℤ) : ℝ) hn0
      (Int.floor_le _) (Int.lt_floor_add_one _)
    have hmu : 2 * (2 ^ k * cos φ) ≤ 2 * 2 ^ k := by
      have h := mul_le_mul_of_nonneg_left hcos1 (le_of_lt h2k0)
      linarith
    have hnv : 2 * (2 ^ k * sin φ) ≤ 2 * 2 ^ k := by
      have h := mul_le_mul_of_nonneg_left hsin1 (le_of_lt h2k0)
      linarith
    have h4 : (4:ℝ) ^ k = ((2:ℝ) ^ k) ^ 2 := by
      calc
        (4:ℝ) ^ k = ((2:ℝ) ^ 2) ^ k := by norm_num
        _ = (2:ℝ) ^ (2 * k) := (pow_mul 2 2 k).symm
        _ = (2:ℝ) ^ (k * 2) := by rw [Nat.mul_comm]
        _ = ((2:ℝ) ^ k) ^ 2 := pow_mul 2 k 2
    have huv : (2 ^ k * cos φ) ^ 2 + (2 ^ k * sin φ) ^ 2 = ((2:ℝ) ^ k) ^ 2 := by
      calc
        (2 ^ k * cos φ) ^ 2 + (2 ^ k * sin φ) ^ 2
            = ((2:ℝ) ^ k) ^ 2 * (cos φ ^ 2 + sin φ ^ 2) := by ring
        _ = ((2:ℝ) ^ k) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    linarith
  refine ⟨2, by norm_num, hmain, ?_⟩
  intro k φ hφ0 hφ1
  have h := hmain k φ hφ0 hφ1
  have h2k1 : (1:ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  linarith

end C005

section C008

/-!
# Rounding error of the dyadic phase amplitude (AncillaCT12, c008)

Kliuchnikov, Maslov and Mosca, arXiv:1212.0822v2, §2.1–§2.2, p. 3.
Under the WLOG range `0 ≤ φ ≤ π/4` (p3-7), the rounded amplitude is
`γ = (⌊2^k cos φ⌋ + i ⌊2^k sin φ⌋) / 2^k` (p3-13). The paper asserts
`|γ - e^{iφ}| ≤ √2 / 2^k`, hence the target-amplitude squared error term
`|β * (e^{iφ} - γ)|^2` in p3-18 is `O(1/2^{2k}) = O(4^{-k})` (p3-19) for
normalized input (`|β| ≤ 1`).
-/


namespace QatlibQuantumCircuits.AncillaCT12.RoundingC008

/-- The rounded dyadic amplitude `γ` from p3-13 at precision parameter `k`. -/
noncomputable def gamma (k : ℕ) (φ : ℝ) : ℂ :=
  (((⌊(2 : ℝ) ^ k * Real.cos φ⌋ : ℤ) : ℂ) +
      Complex.I * ((⌊(2 : ℝ) ^ k * Real.sin φ⌋ : ℤ) : ℂ)) / (2 : ℂ) ^ k

/-- Claim c008: the rounding bound `|γ - e^{iφ}| ≤ √2 / 2^k` and the direct
big-O magnitude `|β(e^{iφ} - γ)|² = O(1/2^{2k}) = O(4^{-k})` as `k → ∞`. -/
def Candidate : Prop :=
  ∀ (φ : ℝ) (β : ℂ), 0 ≤ φ → φ ≤ Real.pi / 4 → ‖β‖ ≤ 1 →
    (∀ k : ℕ, ‖gamma k φ - Complex.exp ((φ : ℂ) * Complex.I)‖ ≤ Real.sqrt 2 / (2 : ℝ) ^ k) ∧
      Asymptotics.IsBigO Filter.atTop
        (fun k : ℕ => ‖β * (Complex.exp ((φ : ℂ) * Complex.I) - gamma k φ)‖ ^ 2)
        (fun k : ℕ => (1 : ℝ) / (4 : ℝ) ^ k)

end QatlibQuantumCircuits.AncillaCT12.RoundingC008

open QatlibQuantumCircuits.AncillaCT12.RoundingC008 in
/-- §2.2 (p. 3): dyadic rounding satisfies |γ − e^{iφ}| ≤ √2 / 2^k and |β(e^{iφ} − γ)|² = O(4^{-k}). -/
theorem QatlibQuantumCircuits.AncillaCT12.dyadic_phase_rounding_error_bound :
    QatlibQuantumCircuits.AncillaCT12.RoundingC008.Candidate := by
  intro φ β _hφ0 _hφ4 hβ
  have hbound : ∀ k : ℕ,
      ‖gamma k φ - Complex.exp ((φ : ℂ) * Complex.I)‖ ≤ Real.sqrt 2 / (2 : ℝ) ^ k := by
    intro k
    have hd : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have h2k : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    set u : ℝ := ((⌊(2 : ℝ) ^ k * Real.cos φ⌋ : ℤ) : ℝ) - (2 : ℝ) ^ k * Real.cos φ with hu_def
    set v : ℝ := ((⌊(2 : ℝ) ^ k * Real.sin φ⌋ : ℤ) : ℝ) - (2 : ℝ) ^ k * Real.sin φ with hv_def
    have hg : gamma k φ =
        (Complex.ofReal (((⌊(2 : ℝ) ^ k * Real.cos φ⌋ : ℤ) : ℝ)) +
          Complex.ofReal (((⌊(2 : ℝ) ^ k * Real.sin φ⌋ : ℤ) : ℝ)) * Complex.I) / (2 : ℂ) ^ k := by
      unfold gamma
      push_cast
      ring
    have hdiff : gamma k φ - Complex.exp ((φ : ℂ) * Complex.I) =
        (Complex.ofReal u + Complex.ofReal v * Complex.I) / (2 : ℂ) ^ k := by
      rw [hg, Complex.exp_ofReal_mul_I, hu_def, hv_def]
      push_cast
      field_simp
      ring
    have hu_hi : u ≤ 0 := by
      rw [hu_def]
      have hf_le := Int.floor_le ((2 : ℝ) ^ k * Real.cos φ)
      linarith
    have hu_lo : -1 ≤ u := by
      rw [hu_def]
      have hf_lt := Int.lt_floor_add_one ((2 : ℝ) ^ k * Real.cos φ)
      linarith
    have hv_hi : v ≤ 0 := by
      rw [hv_def]
      have hf_le := Int.floor_le ((2 : ℝ) ^ k * Real.sin φ)
      linarith
    have hv_lo : -1 ≤ v := by
      rw [hv_def]
      have hf_lt := Int.lt_floor_add_one ((2 : ℝ) ^ k * Real.sin φ)
      linarith
    have hu2 : u ^ 2 ≤ 1 := by nlinarith
    have hv2 : v ^ 2 ≤ 1 := by nlinarith
    rw [hdiff, norm_div, Complex.norm_add_mul_I, norm_pow, Complex.norm_two]
    have hsqrt : Real.sqrt (u ^ 2 + v ^ 2) ≤ Real.sqrt 2 :=
      Real.sqrt_le_sqrt (by linarith)
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hsqrt (inv_nonneg.mpr (le_of_lt hd))
  refine ⟨hbound, ?_⟩
  apply Asymptotics.IsBigO.of_bound 2
  apply Filter.Eventually.of_forall
  intro k
  have hd : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hrev : ‖Complex.exp ((φ : ℂ) * Complex.I) - gamma k φ‖ ≤ Real.sqrt 2 / (2 : ℝ) ^ k := by
    rw [norm_sub_rev]
    exact hbound k
  have hmul : ‖β * (Complex.exp ((φ : ℂ) * Complex.I) - gamma k φ)‖ ≤
      Real.sqrt 2 / (2 : ℝ) ^ k := by
    rw [norm_mul]
    calc ‖β‖ * ‖Complex.exp ((φ : ℂ) * Complex.I) - gamma k φ‖
        ≤ 1 * (Real.sqrt 2 / (2 : ℝ) ^ k) :=
          mul_le_mul hβ hrev (norm_nonneg _) zero_le_one
      _ = Real.sqrt 2 / (2 : ℝ) ^ k := one_mul _
  have hsq : ‖β * (Complex.exp ((φ : ℂ) * Complex.I) - gamma k φ)‖ ^ 2 ≤
      (Real.sqrt 2 / (2 : ℝ) ^ k) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hmul 2
  have h4 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
    rw [← pow_mul, Nat.mul_comm k 2, pow_mul]
    norm_num
  have hrhs : (Real.sqrt 2 / (2 : ℝ) ^ k) ^ 2 = 2 * ((1 : ℝ) / (4 : ℝ) ^ k) := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), h4]
    ring
  rw [Real.norm_of_nonneg (sq_nonneg _),
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (4 : ℝ) ^ k)]
  rw [← hrhs]
  exact hsq

end C008

section C009

namespace QatlibQuantumCircuits.AncillaCT12.C009

/-- Rounded phase amplitude γ = (⌊2^k cos φ⌋ + i ⌊2^k sin φ⌋) / 2^k (p. 3, §2.2). -/
noncomputable def gamma (k : ℕ) (φ : ℝ) : ℂ :=
  (((⌊(2 : ℝ) ^ k * Real.cos φ⌋ : ℤ) : ℂ) + Complex.I * ((⌊(2 : ℝ) ^ k * Real.sin φ⌋ : ℤ) : ℂ)) /
    (2 : ℂ) ^ k

/-- Orthogonal ancilla component |g⟩ = ((a + ib) / 2^k, (c + id) / 2^k) so that
|v⟩ = γ|00⟩ + |1⟩ ⊗ |g⟩ for |v⟩ of p. 3, §2.1. -/
noncomputable def g (k : ℕ) (a b c d : ℤ) : EuclideanSpace ℂ (Fin 2) :=
  !₂[((a : ℂ) + Complex.I * (b : ℂ)) / (2 : ℂ) ^ k,
    ((c : ℂ) + Complex.I * (d : ℂ)) / (2 : ℂ) ^ k]

/-- Exact normalization of the orthogonal ancilla component, reverse triangle inequality,
and the explicit leakage bound witnessing O(1/2^k) (arXiv:1212.0822v2, p. 3, §2.2). -/
def Candidate : Prop :=
  ∀ (k : ℕ) (φ : ℝ) (a b c d : ℤ),
    (0 ≤ φ ∧ φ ≤ Real.pi / 4) →
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 =
      (4 : ℤ) ^ k - (⌊(2 : ℝ) ^ k * Real.cos φ⌋) ^ 2 - (⌊(2 : ℝ) ^ k * Real.sin φ⌋) ^ 2 →
    ‖gamma k φ - Complex.exp (Complex.I * (φ : ℂ))‖ ≤ Real.sqrt 2 / (2 : ℝ) ^ k →
    ‖g k a b c d‖ ^ 2 = 1 - ‖gamma k φ‖ ^ 2 ∧
      |‖gamma k φ‖ - ‖Complex.exp (Complex.I * (φ : ℂ))‖| ≤
        ‖gamma k φ - Complex.exp (Complex.I * (φ : ℂ))‖ ∧
      1 - ‖gamma k φ‖ ^ 2 ≤ 2 * Real.sqrt 2 / (2 : ℝ) ^ k

end QatlibQuantumCircuits.AncillaCT12.C009

namespace QatlibQuantumCircuits.AncillaCT12.C009

private lemma norm_div_two_pow_sq_aux (u v : ℤ) (k : ℕ) :
    ‖((u : ℂ) + Complex.I * (v : ℂ)) / (2 : ℂ) ^ k‖ ^ 2 =
      ((u : ℝ) ^ 2 + (v : ℝ) ^ 2) / ((2 : ℝ) ^ k) ^ 2 := by
  have hnum : ‖(u : ℂ) + Complex.I * (v : ℂ)‖ ^ 2 = (u : ℝ) ^ 2 + (v : ℝ) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [pow_two]
  have hden : ‖(2 : ℂ) ^ k‖ ^ 2 = ((2 : ℝ) ^ k) ^ 2 := by
    simp [norm_pow]
  rw [norm_div, div_pow, hnum, hden]

end QatlibQuantumCircuits.AncillaCT12.C009

open QatlibQuantumCircuits.AncillaCT12.C009 in
/-- §2.2 (p. 3): the orthogonal ancilla component |g⟩ in |v⟩ = γ|00⟩ + |1⟩ ⊗ |g⟩ satisfies ‖g‖² = 1 − |γ|² = O(2^{-k}). -/
theorem QatlibQuantumCircuits.AncillaCT12.orthogonal_ancilla_leakage_bound : QatlibQuantumCircuits.AncillaCT12.C009.Candidate := by
  intro k φ a b c d _hphi hsum herr
  have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have hsumR := congrArg (fun n : ℤ => (n : ℝ)) hsum
  push_cast at hsumR
  rw [h4] at hsumR
  have hg : ‖g k a b c d‖ ^ 2 = 1 - ‖gamma k φ‖ ^ 2 := by
    have h0 : g k a b c d 0 = ((a : ℂ) + Complex.I * (b : ℂ)) / (2 : ℂ) ^ k := rfl
    have h1 : g k a b c d 1 = ((c : ℂ) + Complex.I * (d : ℂ)) / (2 : ℂ) ^ k := rfl
    have hgw : ‖gamma k φ‖ ^ 2 =
        (((⌊(2 : ℝ) ^ k * Real.cos φ⌋ : ℤ) : ℝ) ^ 2 +
          ((⌊(2 : ℝ) ^ k * Real.sin φ⌋ : ℤ) : ℝ) ^ 2) / ((2 : ℝ) ^ k) ^ 2 := by
      simpa only [gamma] using
        norm_div_two_pow_sq_aux ⌊(2 : ℝ) ^ k * Real.cos φ⌋ ⌊(2 : ℝ) ^ k * Real.sin φ⌋ k
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, h0, h1,
      norm_div_two_pow_sq_aux, norm_div_two_pow_sq_aux, hgw]
    have hD : ((2 : ℝ) ^ k) ^ 2 ≠ 0 := by positivity
    field_simp
    ring_nf at hsumR ⊢
    linarith [hsumR]
  refine ⟨hg, abs_norm_sub_norm_le _ _, ?_⟩
  have hz : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
    simp [Complex.norm_exp]
  have hrev : |1 - ‖gamma k φ‖| ≤ ‖gamma k φ - Complex.exp (Complex.I * (φ : ℂ))‖ := by
    have h := abs_norm_sub_norm_le (Complex.exp (Complex.I * (φ : ℂ))) (gamma k φ)
    rwa [hz, norm_sub_rev] at h
  have hpos : (0 : ℝ) ≤ Real.sqrt 2 / (2 : ℝ) ^ k := by positivity
  have hle : 1 - ‖gamma k φ‖ ≤ Real.sqrt 2 / (2 : ℝ) ^ k :=
    (le_abs_self _).trans (hrev.trans herr)
  have hwn : (0 : ℝ) ≤ ‖gamma k φ‖ := norm_nonneg _
  by_cases hw : ‖gamma k φ‖ ≤ 1
  · calc 1 - ‖gamma k φ‖ ^ 2
        = (1 - ‖gamma k φ‖) * (1 + ‖gamma k φ‖) := by ring
      _ ≤ (Real.sqrt 2 / (2 : ℝ) ^ k) * 2 :=
          mul_le_mul hle (by linarith) (by linarith) hpos
      _ = 2 * Real.sqrt 2 / (2 : ℝ) ^ k := by ring
  · have hw' : 1 < ‖gamma k φ‖ := not_le.mp hw
    have hpos2 : (0 : ℝ) ≤ 2 * Real.sqrt 2 / (2 : ℝ) ^ k := by positivity
    nlinarith

end C009

section C010

/-!
# Squared distance for the controlled phase preparation

Kliuchnikov, Maslov and Mosca, arXiv:1212.0822v2, §2.2, p. 3.
The prepared vector is `γ |00⟩ + |1⟩ ⊗ |g⟩`. The controlled circuit acts on
the two clean ancillary qubits when the first qubit is one and acts trivially
when it is zero. The target is `α |000⟩ + β exp(iφ) |100⟩`.
-/


open Qatlib.Foundations.PureStateMath

namespace QatlibQuantumCircuits.AncillaCT12.ControlledDistance

/-- The two-qubit vector `γ |00⟩ + |1⟩ ⊗ |g⟩` from p. 3, (p3-14). -/
noncomputable def prepared (γ : ℂ) (g : QState Bool) :
    QState (Bool × Bool) :=
  fun x => γ * Ket (false, false) x + if x.1 then g x.2 else 0

/-- Apply `C` to the two ancillary qubits conditioned on the first qubit. -/
noncomputable def controlledApply
    (C : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (ψ : QState (Bool × Bool × Bool)) : QState (Bool × Bool × Bool) :=
  fun x => if x.1 then
    ApplyGate C (fun y => ψ (true, y)) (x.2.1, x.2.2)
  else ψ x

/-- The exact squared Euclidean distance from the controlled output to the
desired phase state. The squared distance is the target-amplitude error plus
the orthogonal leakage, both weighted by `|β|²`. -/
def Candidate : Prop :=
  ∀ (φ : ℝ) (α β γ : ℂ) (g : QState Bool)
    (C : Matrix (Bool × Bool) (Bool × Bool) ℂ),
    C ∈ Matrix.unitaryGroup (Bool × Bool) ℂ →
    ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 →
    Normalized (prepared γ g) →
    ApplyGate C (Ket (false, false)) = prepared γ g →
    let input : QState (Bool × Bool × Bool) :=
      fun x => (if x.1 then β else α) * Ket (false, false) x.2
    let desired : QState (Bool × Bool × Bool) :=
      fun x => (if x.1 then β * Complex.exp ((φ : ℂ) * Complex.I) else α) *
        Ket (false, false) x.2
    (∑ x, ‖(controlledApply C input - desired) x‖ ^ 2) =
      ‖β * (Complex.exp ((φ : ℂ) * Complex.I) - γ)‖ ^ 2 +
        ‖β‖ ^ 2 * (∑ b, ‖g b‖ ^ 2)

end QatlibQuantumCircuits.AncillaCT12.ControlledDistance

open Qatlib.Foundations.PureStateMath
open QatlibQuantumCircuits.AncillaCT12.ControlledDistance

/-- §2.2 (p. 3): the squared state distance between the controlled approximate preparation and target α|000⟩ + β e^{iφ}|100⟩ equals |β(e^{iφ} − γ)|² + |β|² ‖g‖². -/
theorem QatlibQuantumCircuits.AncillaCT12.controlled_phase_squared_distance : QatlibQuantumCircuits.AncillaCT12.ControlledDistance.Candidate := by
  intro φ α β γ g C _ _ _ hC
  dsimp only
  set inp : QState (Bool × Bool × Bool) :=
    fun x => (if x.1 then β else α) * Ket (false, false) x.2 with hinp
  set des : QState (Bool × Bool × Bool) :=
    fun x => (if x.1 then β * Complex.exp ((φ : ℂ) * Complex.I) else α) *
      Ket (false, false) x.2 with hdes
  have hctrlf : ∀ b1 b2 : Bool,
      controlledApply C inp (false, b1, b2) = inp (false, b1, b2) := by
    intro b1 b2
    simp [controlledApply]
  have hctrlt : ∀ b1 b2 : Bool,
      controlledApply C inp (true, b1, b2) = β * prepared γ g (b1, b2) := by
    intro b1 b2
    have hstep : controlledApply C inp (true, b1, b2) =
        ApplyGate C (fun y : Bool × Bool => inp (true, y)) (b1, b2) := by
      simp [controlledApply]
    have hfun : (fun y : Bool × Bool => inp (true, y)) =
        (fun y : Bool × Bool => β * Ket (false, false) y) := by
      funext y
      simp [hinp]
    rw [hstep, hfun, ← hC]
    simp only [ApplyGate, Matrix.mulVec, dotProduct, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h0 : ∀ b1 b2 : Bool,
      ‖(controlledApply C inp - des) (false, b1, b2)‖ ^ 2 = 0 := by
    intro b1 b2
    rw [Pi.sub_apply, hctrlf]
    simp [hinp, hdes]
  have ht : ∀ b1 b2 : Bool, (controlledApply C inp - des) (true, b1, b2) =
      β * prepared γ g (b1, b2) -
        (β * Complex.exp ((φ : ℂ) * Complex.I)) * Ket (false, false) (b1, b2) := by
    intro b1 b2
    rw [Pi.sub_apply, hctrlt]
    simp [hdes]
  have ht_ff : ‖(controlledApply C inp - des) (true, false, false)‖ ^ 2 =
      ‖β * (Complex.exp ((φ : ℂ) * Complex.I) - γ)‖ ^ 2 := by
    rw [ht]
    have hp : prepared γ g (false, false) = γ := by simp [prepared]
    have hk : Ket (false, false) ((false, false) : Bool × Bool) = 1 := ket_self _
    rw [hp, hk, mul_one]
    have he : β * γ - β * Complex.exp ((φ : ℂ) * Complex.I) =
        -(β * (Complex.exp ((φ : ℂ) * Complex.I) - γ)) := by ring
    rw [he, norm_neg]
  have ht_ft : ‖(controlledApply C inp - des) (true, false, true)‖ ^ 2 = 0 := by
    rw [ht]
    have hp : prepared γ g (false, true) = 0 := by simp [prepared, Ket]
    have hk : Ket (false, false) ((false, true) : Bool × Bool) = 0 := by simp [Ket]
    rw [hp, hk]
    simp
  have ht_tf : ‖(controlledApply C inp - des) (true, true, false)‖ ^ 2 =
      ‖β‖ ^ 2 * ‖g false‖ ^ 2 := by
    rw [ht]
    have hp : prepared γ g (true, false) = g false := by simp [prepared, Ket]
    have hk : Ket (false, false) ((true, false) : Bool × Bool) = 0 := by simp [Ket]
    rw [hp, hk]
    simp [mul_pow]
  have ht_tt : ‖(controlledApply C inp - des) (true, true, true)‖ ^ 2 =
      ‖β‖ ^ 2 * ‖g true‖ ^ 2 := by
    rw [ht]
    have hp : prepared γ g (true, true) = g true := by simp [prepared, Ket]
    have hk : Ket (false, false) ((true, true) : Bool × Bool) = 0 := by simp [Ket]
    rw [hp, hk]
    simp [mul_pow]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [h0, ht_ff, ht_ft, ht_tf, ht_tt]
  ring

end C010

section C001

/-!
# Total error of the controlled phase approximation

Kliuchnikov, Maslov and Mosca, arXiv:1212.0822v2, §2.2, p. 3.  The rounded amplitude
`γ` of (p3-13) is within `√2/2^k` of `e^{iφ}` (p3-19) and its leakage `1 - |γ|²`
is at most `2√2/2^k` (p3-21).  The squared error of the controlled preparation
splits into the target-amplitude error and the orthogonal leakage (p3-18), so the
output is within `√6 · 2^(-k/2)` of `α|000⟩ + βe^{iφ}|100⟩` for every normalized
input (p3-17, p3-21), and the same bound holds with a reference system (p3-22).
-/


open Qatlib.Foundations.PureStateMath

namespace QatlibQuantumCircuits.AncillaCT12.TotalError

/-- The rounded amplitude `γ = (⌊2^k cos φ⌋ + i⌊2^k sin φ⌋)/2^k`, p. 3 (p3-13). -/
noncomputable def gamma (k : ℕ) (φ : ℝ) : ℂ :=
  (((⌊(2 : ℝ) ^ k * Real.cos φ⌋ : ℤ) : ℂ)
    + Complex.I * ((⌊(2 : ℝ) ^ k * Real.sin φ⌋ : ℤ) : ℂ)) / (2 : ℂ) ^ k

/-- Squared Euclidean distance between two amplitude vectors. -/
noncomputable def sqDist {I : Type*} [Fintype I] (ψ χ : QState I) : ℝ :=
  ∑ i, ‖ψ i - χ i‖ ^ 2

/-- The two-qubit vector `γ|00⟩ + |1⟩ ⊗ |g⟩`, p. 3 (p3-14). -/
noncomputable def prepared (γ : ℂ) (g : QState Bool) : QState (Bool × Bool) :=
  fun x => γ * Ket (false, false) x + if x.1 then g x.2 else 0

/-- The output of the controlled preparation on `(α|0⟩ + β|1⟩) ⊗ |00⟩` (p3-15, p3-16):
the data qubit `|0⟩` leaves the ancillae in `|00⟩`, the data qubit `|1⟩` receives
`prepared γ g`, so the leakage `β|1⟩ ⊗ |1⟩ ⊗ |g⟩` lies in the `|1⟩` branch of the
control qubit. -/
noncomputable def controlledOutput (α β γ : ℂ) (g : QState Bool) :
    QState (Bool × Bool × Bool) :=
  fun x => if x.1 then β * prepared γ g x.2 else α * Ket (false, false) x.2

/-- The target state `α|000⟩ + βe^{iφ}|100⟩`, p. 3 (p3-17). -/
noncomputable def desired (α β : ℂ) (φ : ℝ) : QState (Bool × Bool × Bool) :=
  fun x => (if x.1 then β * Complex.exp ((φ : ℂ) * Complex.I) else α) *
    Ket (false, false) x.2

/-- The output of the controlled preparation on the reference-system input
`(α|φ₀⟩ ⊗ |0⟩ + β|φ₁⟩ ⊗ |1⟩) ⊗ |00⟩`, p. 3 (p3-22). -/
noncomputable def controlledOutputRef (S : Type*) (α β γ : ℂ) (φ₀ φ₁ : QState S)
    (g : QState Bool) : QState (S × Bool × Bool × Bool) :=
  fun p => if p.2.1 then β * φ₁ p.1 * prepared γ g p.2.2
    else α * φ₀ p.1 * Ket (false, false) p.2.2

/-- The target state `α|φ₀⟩ ⊗ |000⟩ + βe^{iφ}|φ₁⟩ ⊗ |100⟩` for p3-22. -/
noncomputable def desiredRef (S : Type*) (α β : ℂ) (φ : ℝ) (φ₀ φ₁ : QState S) :
    QState (S × Bool × Bool × Bool) :=
  fun p => (if p.2.1 then β * Complex.exp ((φ : ℂ) * Complex.I) * φ₁ p.1
    else α * φ₀ p.1) * Ket (false, false) p.2.2

/-- For `0 ≤ φ ≤ π/4` and `k ∈ ℕ`: (p3-19) `|γ - e^{iφ}| ≤ √2/2^k`; (p3-21)
`1 - |γ|² ≤ 2√2/2^k`; for every unit vector `γ|00⟩ + |1⟩ ⊗ |g⟩` and every
normalized `α|0⟩ + β|1⟩`, (p3-18) the squared distance from the controlled output
to `α|000⟩ + βe^{iφ}|100⟩` equals `|β(e^{iφ} - γ)|² + |β|²‖g‖²` and is at most
`6/2^k`, so the distance is at most `√6 · 2^(-k/2)`; the same distance bound holds
for every normalized `(α|φ₀⟩ ⊗ |0⟩ + β|φ₁⟩ ⊗ |1⟩) ⊗ |00⟩` with a finite reference
system (p3-22). -/
def Candidate : Prop :=
  ∀ (k : ℕ) (φ : ℝ), 0 ≤ φ → φ ≤ Real.pi / 4 →
    ‖Complex.exp ((φ : ℂ) * Complex.I) - gamma k φ‖ ≤ Real.sqrt 2 / (2 : ℝ) ^ k ∧
    1 - ‖gamma k φ‖ ^ 2 ≤ 2 * Real.sqrt 2 / (2 : ℝ) ^ k ∧
    ∀ g : QState Bool, Normalized (prepared (gamma k φ) g) →
      ((∀ α β : ℂ, ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 →
          sqDist (controlledOutput α β (gamma k φ) g) (desired α β φ)
            = ‖β * (Complex.exp ((φ : ℂ) * Complex.I) - gamma k φ)‖ ^ 2
              + ‖β‖ ^ 2 * (∑ b, ‖g b‖ ^ 2) ∧
          sqDist (controlledOutput α β (gamma k φ) g) (desired α β φ)
            ≤ 6 / (2 : ℝ) ^ k ∧
          Real.sqrt (sqDist (controlledOutput α β (gamma k φ) g) (desired α β φ))
            ≤ Real.sqrt (6 / (2 : ℝ) ^ k)) ∧
      (∀ (S : Type*) [Fintype S] (φ₀ φ₁ : QState S) (α β : ℂ),
          ‖α‖ ^ 2 * (∑ s, ‖φ₀ s‖ ^ 2) + ‖β‖ ^ 2 * (∑ s, ‖φ₁ s‖ ^ 2) = 1 →
          sqDist (controlledOutputRef S α β (gamma k φ) φ₀ φ₁ g)
              (desiredRef S α β φ φ₀ φ₁) ≤ 6 / (2 : ℝ) ^ k ∧
          Real.sqrt (sqDist (controlledOutputRef S α β (gamma k φ) φ₀ φ₁ g)
              (desiredRef S α β φ φ₀ φ₁)) ≤ Real.sqrt (6 / (2 : ℝ) ^ k)))

end QatlibQuantumCircuits.AncillaCT12.TotalError

open Qatlib.Foundations.PureStateMath

namespace QatlibQuantumCircuits.AncillaCT12.TotalError

private lemma gamma_bounds (k : ℕ) (φ : ℝ) :
    ‖Complex.exp ((φ : ℂ) * Complex.I) - gamma k φ‖ ≤ Real.sqrt 2 / (2 : ℝ) ^ k ∧
    1 - ‖gamma k φ‖ ^ 2 ≤ 2 * Real.sqrt 2 / (2 : ℝ) ^ k := by
  set N : ℝ := (2 : ℝ) ^ k with hNdef
  have hN : 0 < N := by positivity
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have h2C : (2 : ℂ) ^ k = (N : ℂ) := by
    rw [hNdef]
    norm_cast
  set aR : ℝ := ((⌊N * Real.cos φ⌋ : ℤ) : ℝ) with haR
  set bR : ℝ := ((⌊N * Real.sin φ⌋ : ℤ) : ℝ) with hbR
  have hfa1 : aR ≤ N * Real.cos φ := by
    rw [haR]
    exact Int.floor_le _
  have hfa2 : N * Real.cos φ < aR + 1 := by
    rw [haR]
    exact Int.lt_floor_add_one _
  have hfb1 : bR ≤ N * Real.sin φ := by
    rw [hbR]
    exact Int.floor_le _
  have hfb2 : N * Real.sin φ < bR + 1 := by
    rw [hbR]
    exact Int.lt_floor_add_one _
  have hγN : (N : ℂ) * gamma k φ = (aR : ℂ) + Complex.I * (bR : ℂ) := by
    unfold gamma
    rw [← hNdef, h2C, haR, hbR]
    push_cast
    field_simp [hNC]
  have hNdiff : (N : ℂ) * (Complex.exp ((φ : ℂ) * Complex.I) - gamma k φ)
      = ((N * Real.cos φ - aR : ℝ) : ℂ) + Complex.I * ((N * Real.sin φ - bR : ℝ) : ℂ) := by
    have hz : Complex.exp ((φ : ℂ) * Complex.I)
        = (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I :=
      Complex.exp_ofReal_mul_I φ
    rw [mul_sub, hγN, hz]
    push_cast
    ring
  have hnormsq : ‖(N : ℂ) * (Complex.exp ((φ : ℂ) * Complex.I) - gamma k φ)‖ ^ 2
      = (N * Real.cos φ - aR) ^ 2 + (N * Real.sin φ - bR) ^ 2 := by
    rw [hNdiff, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im, mul_zero, zero_mul, add_zero,
      sub_zero, zero_add]
    ring
  have hNnorm : ‖(N : ℂ)‖ = N := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
  have hNs : N ^ 2 * ‖Complex.exp ((φ : ℂ) * Complex.I) - gamma k φ‖ ^ 2 ≤ 2 := by
    have hmul : N ^ 2 * ‖Complex.exp ((φ : ℂ) * Complex.I) - gamma k φ‖ ^ 2
        = ‖(N : ℂ) * (Complex.exp ((φ : ℂ) * Complex.I) - gamma k φ)‖ ^ 2 := by
      rw [norm_mul, mul_pow, hNnorm]
    rw [hmul, hnormsq]
    nlinarith
  have h1 : ‖Complex.exp ((φ : ℂ) * Complex.I) - gamma k φ‖ ≤ Real.sqrt 2 / N := by
    have hsqbound : ‖Complex.exp ((φ : ℂ) * Complex.I) - gamma k φ‖ ^ 2 ≤ 2 / N ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hN)]
      linarith
    have hsqrt := Real.sqrt_le_sqrt hsqbound
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) (N ^ 2),
      Real.sqrt_sq hN.le] at hsqrt
    exact hsqrt
  refine ⟨h1, ?_⟩
  have hεpos : 0 < Real.sqrt 2 / N := by positivity
  have hzn : ‖Complex.exp ((φ : ℂ) * Complex.I)‖ = 1 :=
    Complex.norm_exp_ofReal_mul_I φ
  have hsub := norm_sub_norm_le (Complex.exp ((φ : ℂ) * Complex.I)) (gamma k φ)
  rw [hzn] at hsub
  have hdiff1 : 1 - ‖gamma k φ‖ ≤ Real.sqrt 2 / N := hsub.trans h1
  by_cases hγ : ‖gamma k φ‖ ≤ 1
  · calc
      1 - ‖gamma k φ‖ ^ 2 = (1 - ‖gamma k φ‖) * (1 + ‖gamma k φ‖) := by ring
      _ ≤ (Real.sqrt 2 / N) * (1 + ‖gamma k φ‖) :=
        mul_le_mul_of_nonneg_right hdiff1 (by linarith [norm_nonneg (gamma k φ)])
      _ ≤ (Real.sqrt 2 / N) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) hεpos.le
      _ = 2 * Real.sqrt 2 / N := by ring
  · have hγ' : 1 < ‖gamma k φ‖ := lt_of_not_ge hγ
    have hsq : 1 < ‖gamma k φ‖ ^ 2 := by nlinarith
    have hpos : 0 ≤ 2 * Real.sqrt 2 / N := by positivity
    linarith

private lemma prepared_norm_sum {γ : ℂ} {g : QState Bool}
    (hg : Normalized (prepared γ g)) :
    ‖γ‖ ^ 2 + (∑ b : Bool, ‖g b‖ ^ 2) = 1 := by
  unfold Normalized at hg
  have h : ∑ x : Bool × Bool, ‖prepared γ g x‖ ^ 2
      = ‖γ‖ ^ 2 + (‖g true‖ ^ 2 + ‖g false‖ ^ 2) := by
    simp [prepared, Ket, Fintype.sum_prod_type]
    ring
  rw [h] at hg
  rw [Fintype.sum_bool]
  linarith

private lemma nonref_sqDist_eq (α β γ : ℂ) (g : QState Bool) (φ : ℝ) :
    sqDist (controlledOutput α β γ g) (desired α β φ)
      = ‖β * (Complex.exp ((φ : ℂ) * Complex.I) - γ)‖ ^ 2
        + ‖β‖ ^ 2 * (∑ b : Bool, ‖g b‖ ^ 2) := by
  have hdiff : ‖β * γ - β * Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2
      = ‖β * (Complex.exp ((φ : ℂ) * Complex.I) - γ)‖ ^ 2 := by
    rw [show β * γ - β * Complex.exp ((φ : ℂ) * Complex.I)
      = -(β * (Complex.exp ((φ : ℂ) * Complex.I) - γ)) by ring, norm_neg]
  have hpt : ∀ x : Bool × Bool × Bool,
      ‖controlledOutput α β γ g x - desired α β φ x‖ ^ 2 =
        (if x.1 then (if x.2.1 then ‖β * g x.2.2‖ ^ 2
          else (if x.2.2 then 0 else ‖β * γ - β * Complex.exp ((φ : ℂ) * Complex.I)‖ ^ 2))
         else 0) := by
    rintro ⟨b1, b2, b3⟩
    cases b1 <;> cases b2 <;> cases b3 <;>
      simp [controlledOutput, desired, prepared, Ket]
  unfold sqDist
  simp_rw [hpt]
  simp [Fintype.sum_prod_type, hdiff, mul_pow]
  ring

private lemma ref_sqDist_eq {S : Type*} [Fintype S] (α β γ : ℂ) (φ : ℝ)
    (φ₀ φ₁ : QState S) (g : QState Bool) :
    sqDist (controlledOutputRef S α β γ φ₀ φ₁ g) (desiredRef S α β φ φ₀ φ₁)
      = (‖β * (Complex.exp ((φ : ℂ) * Complex.I) - γ)‖ ^ 2
          + ‖β‖ ^ 2 * (∑ b : Bool, ‖g b‖ ^ 2)) * (∑ s : S, ‖φ₁ s‖ ^ 2) := by
  have h2 : ∀ s : S,
      ‖β * φ₁ s * γ - β * Complex.exp ((φ : ℂ) * Complex.I) * φ₁ s‖ ^ 2
        = ‖β * (Complex.exp ((φ : ℂ) * Complex.I) - γ)‖ ^ 2 * ‖φ₁ s‖ ^ 2 := by
    intro s
    rw [show β * φ₁ s * γ - β * Complex.exp ((φ : ℂ) * Complex.I) * φ₁ s
      = -(β * (Complex.exp ((φ : ℂ) * Complex.I) - γ) * φ₁ s) by ring, norm_neg]
    simp only [norm_mul, mul_pow]
  have hpt : ∀ p : S × Bool × Bool × Bool,
      ‖controlledOutputRef S α β γ φ₀ φ₁ g p - desiredRef S α β φ φ₀ φ₁ p‖ ^ 2 =
        (if p.2.1 then (if p.2.2.1 then ‖β * φ₁ p.1 * g p.2.2.2‖ ^ 2
          else (if p.2.2.2 then 0
            else ‖β * φ₁ p.1 * γ - β * Complex.exp ((φ : ℂ) * Complex.I) * φ₁ p.1‖ ^ 2))
         else 0) := by
    rintro ⟨s, b1, b2, b3⟩
    cases b1 <;> cases b2 <;> cases b3 <;>
      simp [controlledOutputRef, desiredRef, prepared, Ket]
  unfold sqDist
  simp_rw [hpt]
  rw [Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  simp [Fintype.sum_prod_type, h2, mul_pow]
  ring

end QatlibQuantumCircuits.AncillaCT12.TotalError

open QatlibQuantumCircuits.AncillaCT12.TotalError

/-- §2.2 (p. 3): combining target-amplitude rounding and ancilla leakage gives total output state distance O(2^{-k/2}), both on a single data qubit and when embedded with an arbitrary reference register. -/
theorem QatlibQuantumCircuits.AncillaCT12.controlled_phase_total_error_with_reference.{u} : QatlibQuantumCircuits.AncillaCT12.TotalError.Candidate.{u} := by
  intro k φ _hφ0 _hφ1
  obtain ⟨hγerr, hleak⟩ := gamma_bounds k φ
  refine ⟨hγerr, hleak, ?_⟩
  intro g hg
  have hnorm : ‖gamma k φ‖ ^ 2 + (∑ b : Bool, ‖g b‖ ^ 2) = 1 := prepared_norm_sum hg
  have hG0 : 0 ≤ ∑ b : Bool, ‖g b‖ ^ 2 :=
    Finset.sum_nonneg (fun b _ => pow_nonneg (norm_nonneg (g b)) 2)
  have hNpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hN1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hsqerr : ‖Complex.exp ((φ : ℂ) * Complex.I) - gamma k φ‖ ^ 2
      ≤ 2 / ((2 : ℝ) ^ k) ^ 2 := by
    have hp := pow_le_pow_left₀ (norm_nonneg _) hγerr 2
    rwa [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hp
  have e1 : 2 / ((2 : ℝ) ^ k) ^ 2 ≤ 2 / (2 : ℝ) ^ k := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hNpos) hNpos]
    nlinarith [mul_le_mul_of_nonneg_right hN1 hNpos.le]
  have hs2 : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have e2 : 2 * Real.sqrt 2 / (2 : ℝ) ^ k ≤ 4 / (2 : ℝ) ^ k := by
    rw [div_le_div_iff₀ hNpos hNpos]
    have hm := mul_le_mul_of_nonneg_right hs2 hNpos.le
    linarith
  have hsum1 : ‖Complex.exp ((φ : ℂ) * Complex.I) - gamma k φ‖ ^ 2
      + (1 - ‖gamma k φ‖ ^ 2)
      ≤ 2 / ((2 : ℝ) ^ k) ^ 2 + 2 * Real.sqrt 2 / (2 : ℝ) ^ k :=
    add_le_add hsqerr hleak
  have hsum2 : 2 / ((2 : ℝ) ^ k) ^ 2 + 2 * Real.sqrt 2 / (2 : ℝ) ^ k
      ≤ 2 / (2 : ℝ) ^ k + 4 / (2 : ℝ) ^ k := add_le_add e1 e2
  have hsum3 : 2 / (2 : ℝ) ^ k + 4 / (2 : ℝ) ^ k = 6 / (2 : ℝ) ^ k := by ring
  have hcore : ‖Complex.exp ((φ : ℂ) * Complex.I) - gamma k φ‖ ^ 2
      + (1 - ‖gamma k φ‖ ^ 2) ≤ 6 / (2 : ℝ) ^ k :=
    le_trans hsum1 (le_trans hsum2 (le_of_eq hsum3))
  have hC0 : 0 ≤ ‖Complex.exp ((φ : ℂ) * Complex.I) - gamma k φ‖ ^ 2
      + (1 - ‖gamma k φ‖ ^ 2) := by
    have hleak0 : 0 ≤ 1 - ‖gamma k φ‖ ^ 2 := by linarith [hnorm, hG0]
    have hs0 : 0 ≤ ‖Complex.exp ((φ : ℂ) * Complex.I) - gamma k φ‖ ^ 2 :=
      pow_nonneg (norm_nonneg _) 2
    linarith
  have hG : (∑ b : Bool, ‖g b‖ ^ 2) = 1 - ‖gamma k φ‖ ^ 2 := by linarith
  constructor
  · intro α β hab
    have hsq := nonref_sqDist_eq α β (gamma k φ) g φ
    have ha0 : 0 ≤ ‖α‖ ^ 2 := pow_nonneg (norm_nonneg α) 2
    have hβsq : ‖β‖ ^ 2 ≤ 1 := by linarith
    have hsq' : sqDist (controlledOutput α β (gamma k φ) g) (desired α β φ)
        = ‖β‖ ^ 2 * (‖Complex.exp ((φ : ℂ) * Complex.I) - gamma k φ‖ ^ 2
          + (1 - ‖gamma k φ‖ ^ 2)) := by
      rw [hsq, norm_mul, mul_pow, hG]
      ring
    have h1 : sqDist (controlledOutput α β (gamma k φ) g) (desired α β φ)
        ≤ 6 / (2 : ℝ) ^ k := by
      rw [hsq']
      calc
        _ ≤ 1 * (‖Complex.exp ((φ : ℂ) * Complex.I) - gamma k φ‖ ^ 2
            + (1 - ‖gamma k φ‖ ^ 2)) := mul_le_mul_of_nonneg_right hβsq hC0
        _ ≤ 6 / (2 : ℝ) ^ k := by linarith [hcore]
    exact ⟨hsq, h1, Real.sqrt_le_sqrt h1⟩
  · intro S _inst φ₀ φ₁ α β hNab
    have hsq_ref := ref_sqDist_eq α β (gamma k φ) φ φ₀ φ₁ g
    have hφ₁sum : 0 ≤ ∑ s : S, ‖φ₁ s‖ ^ 2 :=
      Finset.sum_nonneg (fun s _ => pow_nonneg (norm_nonneg (φ₁ s)) 2)
    have hφ₀sum : 0 ≤ ∑ s : S, ‖φ₀ s‖ ^ 2 :=
      Finset.sum_nonneg (fun s _ => pow_nonneg (norm_nonneg (φ₀ s)) 2)
    have hα0 : 0 ≤ ‖α‖ ^ 2 * (∑ s : S, ‖φ₀ s‖ ^ 2) :=
      mul_nonneg (pow_nonneg (norm_nonneg α) 2) hφ₀sum
    have hB0 : 0 ≤ ‖β‖ ^ 2 * (∑ s : S, ‖φ₁ s‖ ^ 2) :=
      mul_nonneg (pow_nonneg (norm_nonneg β) 2) hφ₁sum
    have hB1 : ‖β‖ ^ 2 * (∑ s : S, ‖φ₁ s‖ ^ 2) ≤ 1 := by linarith
    have hsq' : sqDist (controlledOutputRef S α β (gamma k φ) φ₀ φ₁ g)
          (desiredRef S α β φ φ₀ φ₁)
        = (‖β‖ ^ 2 * (∑ s : S, ‖φ₁ s‖ ^ 2)) *
            (‖Complex.exp ((φ : ℂ) * Complex.I) - gamma k φ‖ ^ 2
              + (1 - ‖gamma k φ‖ ^ 2)) := by
      rw [hsq_ref, norm_mul, mul_pow, hG]
      ring
    have h1 : sqDist (controlledOutputRef S α β (gamma k φ) φ₀ φ₁ g)
          (desiredRef S α β φ φ₀ φ₁) ≤ 6 / (2 : ℝ) ^ k := by
      rw [hsq']
      calc
        _ ≤ 1 * (‖Complex.exp ((φ : ℂ) * Complex.I) - gamma k φ‖ ^ 2
            + (1 - ‖gamma k φ‖ ^ 2)) := mul_le_mul_of_nonneg_right hB1 hC0
        _ ≤ 6 / (2 : ℝ) ^ k := by linarith [hcore]
    exact ⟨h1, Real.sqrt_le_sqrt h1⟩

end C001
