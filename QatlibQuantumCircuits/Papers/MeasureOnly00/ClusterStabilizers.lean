/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import Qatlib.Concepts.Circuit.Measurement.ClusterPatterns.ResourceCompile.ClusterStabilizerResourceQuan
public import Qatlib.Concepts.Circuit.Measurement.ClusterPatterns.ClusterCompile.ClusterEigenvalueEquations
public import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Cluster-state stabilizer characterization, Z-measurement removal, and Ising equivalence

This module complements the Qatlib cluster-state stabilizer and Ising pulse theorems for
[RaussendorfBriegel2000]:

* `cluster_stabilizer_characterization`: Eq. (1) uniquely characterizes both `czResource` and
  `sourceResource` up to a global scalar (unit-modulus phase for normalized states).
* `cluster_single_qubit_z_random`: Measuring any individual qubit of a cluster state in the
  computational (`σ_z`) basis produces each outcome `0, 1` with probability `1 / 2`.
* `cluster_z_measurement_removal`: Measuring all qubits outside an induced subnetwork `N ⊆ V`
  in the `σ_z` basis yields each outcome `μ` with probability `2 ^ -(n - |N|)` and leaves the
  remaining qubits in a locally `σ_z`-equivalent cluster state satisfying Eq. (1) on `N` with
  signs determined by `μ`.
* `ising_hamiltonian_standard_equivalence`: Identifies `pulseHamiltonian` with the paper's
  exact projector sum `∑ ((1 + σ_z^(a))/2)((1 - σ_z^(b))/2)` and proves Footnote [7]'s
  equivalence between `sourcePulse` and the standard Ising evolution `-(1/4) ∑ σ_z^(a) σ_z^(b)`
  up to global phase and local `R_z` rotations.

## References

* [Raussendorf and Briegel, 2000][RaussendorfBriegel2000]
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.QspSimulation.Achievability
open Qatlib.Concepts.ClusterPatterns.ResourceCompile
open Qatlib.Concepts.ClusterPatterns.ClusterCompile

noncomputable section

namespace QatlibQuantumCircuits.MeasureOnly00

open Matrix
open scoped Classical BigOperators

/-- Each entry of `Uniform (Reg n)` equals `(√(2 ^ n) : ℂ)⁻¹`. -/
private lemma uniform_reg_apply {n : ℕ} (x : Reg n) :
    Uniform (Reg n) x = ((Real.sqrt (2 ^ n) : ℂ))⁻¹ := by
  simp only [Uniform, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  rfl

private lemma applyGate_smul_eq {I : Type*} [Fintype I] (M : Matrix I I ℂ) (c : ℂ) (ψ : QState I) :
    ApplyGate M (c • ψ) = c • ApplyGate M ψ := by
  exact Matrix.mulVec_smul M c ψ

/-- The uniform register state is nonzero at every bitstring. -/
private lemma uniform_reg_ne_zero {n : ℕ} (x : Reg n) : Uniform (Reg n) x ≠ 0 := by
  rw [uniform_reg_apply]
  have hpos : (0 : ℝ) < Real.sqrt (2 ^ n) := Real.sqrt_pos.mpr (by positivity)
  exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hpos))

/-- Pointwise evaluation of `czResource`. -/
lemma czResource_apply_eq {n : ℕ} (edges : Finset (Fin n × Fin n)) (x : Reg n) :
    czResource edges x = czPhase edges x * Uniform (Reg n) x := by
  exact Matrix.mulVec_diagonal _ _ _

/-- Pointwise evaluation of `sourceResource`. -/
lemma sourceResource_apply_eq {n : ℕ} (edges : Finset (Fin n × Fin n)) (x : Reg n) :
    sourceResource edges x = framePhase edges x * czPhase edges x * Uniform (Reg n) x := by
  rw [sourceResource, sourcePulse_eq_frame_cz, applyGate_mul]
  change ApplyGate (frameMatrix edges) (czResource edges) x = _
  rw [show ApplyGate (frameMatrix edges) (czResource edges) x =
      framePhase edges x * czResource edges x from Matrix.mulVec_diagonal _ _ _,
    czResource_apply_eq, mul_assoc]

/-- The `czPhase` of the all-false register is `1`. -/
lemma czPhase_zero {n : ℕ} (edges : Finset (Fin n × Fin n)) :
    czPhase edges (ZeroStr n) = 1 := by
  unfold czPhase ZeroStr
  apply Finset.prod_eq_one
  intro e _
  simp [bitPhase]

/-- The `framePhase` of the all-false register is `1`. -/
lemma framePhase_zero {n : ℕ} (edges : Finset (Fin n × Fin n)) :
    framePhase edges (ZeroStr n) = 1 := by
  unfold framePhase ZeroStr
  apply Finset.prod_eq_one
  intro v _
  simp [bitPhase]

/-- The Hamming support of a register `x : Reg n`. -/
private def truePositions {n : ℕ} (x : Reg n) : Finset (Fin n) :=
  Finset.univ.filter fun v => x v = true

/-- If `x v = true`, flipping `v` strictly decreases the number of `true` entries. -/
private lemma truePositions_flipBit_card {n : ℕ} (x : Reg n) (v : Fin n) (hv : x v = true) :
    (truePositions (flipBit v x)).card + 1 = (truePositions x).card := by
  have hsub : truePositions (flipBit v x) = (truePositions x).erase v := by
    ext w
    by_cases hw : w = v
    · subst hw; simp [truePositions, flipBit, hv]
    · simp [truePositions, flipBit, hw]
  rw [hsub]
  have hmem : v ∈ truePositions x := by simp [truePositions, hv]
  exact Finset.card_erase_add_one hmem

/-- A register with zero `true` entries is `ZeroStr n`. -/
private lemma eq_zeroStr_of_truePositions_empty {n : ℕ} (x : Reg n)
    (h : (truePositions x).card = 0) : x = ZeroStr n := by
  funext v
  have hempty : truePositions x = ∅ := Finset.card_eq_zero.mp h
  have hv : v ∉ truePositions x := by rw [hempty]; simp
  simp only [truePositions, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  cases hxv : x v
  · rfl
  · exact absurd hxv hv

/-- Any state fixed by every graph stabilizer has amplitudes proportional to `czPhase`. -/
private lemma cz_stabilizer_amplitude {n : ℕ} (edges : Finset (Fin n × Fin n))
    (horder : ∀ e ∈ edges, e.1 < e.2) (ψ : QState (Reg n))
    (hstab : ∀ v : Fin n, ApplyGate (stabilizer edges v) ψ = ψ) :
    ∀ x : Reg n, ψ x = czPhase edges x * ψ (ZeroStr n) := by
  have hgen : ∀ k : ℕ, ∀ x : Reg n, (truePositions x).card = k →
      ψ x = czPhase edges x * ψ (ZeroStr n) := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rw [eq_zeroStr_of_truePositions_empty x hx, czPhase_zero, one_mul]
    | succ k ih =>
      intro x hx
      have hne : (truePositions x).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hne
      have hxv : x v = true := (Finset.mem_filter.mp hv).2
      have hcard : (truePositions (flipBit v x)).card = k := by
        have := truePositions_flipBit_card x v hxv
        omega
      have hrec := ih (flipBit v x) hcard
      have heq := congrFun (hstab v) x
      rw [apply_stabilizer, neighborPhase_flip edges horder, hrec,
        czPhase_flip edges horder] at heq
      have hsimp : neighborPhase edges v x *
          (neighborPhase edges v x * czPhase edges x * ψ (ZeroStr n)) =
          czPhase edges x * ψ (ZeroStr n) := by
        calc
          _ = (neighborPhase edges v x * neighborPhase edges v x) *
              (czPhase edges x * ψ (ZeroStr n)) := by ring
          _ = _ := by rw [neighborPhase_sq, one_mul]
      rw [hsimp] at heq
      exact heq.symm
  intro x
  exact hgen (truePositions x).card x rfl

/-- Any state satisfying the signed source stabilizer equations has amplitudes proportional to
`framePhase * czPhase`. -/
private lemma source_stabilizer_amplitude {n : ℕ} (edges : Finset (Fin n × Fin n))
    (horder : ∀ e ∈ edges, e.1 < e.2) (ψ : QState (Reg n))
    (hstab : ∀ v : Fin n, ApplyGate (stabilizer edges v) ψ =
      bitPhase (incomingOdd edges v) • ψ) :
    ∀ x : Reg n, ψ x = framePhase edges x * czPhase edges x * ψ (ZeroStr n) := by
  have hgen : ∀ k : ℕ, ∀ x : Reg n, (truePositions x).card = k →
      ψ x = framePhase edges x * czPhase edges x * ψ (ZeroStr n) := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rw [eq_zeroStr_of_truePositions_empty x hx, framePhase_zero, czPhase_zero, one_mul, one_mul]
    | succ k ih =>
      intro x hx
      have hne : (truePositions x).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v, hv⟩ := hne
      have hxv : x v = true := (Finset.mem_filter.mp hv).2
      have hcard : (truePositions (flipBit v x)).card = k := by
        have := truePositions_flipBit_card x v hxv
        omega
      have hrec := ih (flipBit v x) hcard
      have heq := congrFun (hstab v) x
      rw [apply_stabilizer, neighborPhase_flip edges horder, hrec,
        framePhase_flip, czPhase_flip edges horder] at heq
      simp only [Pi.smul_apply, smul_eq_mul] at heq
      have hmul := congrArg (fun z : ℂ => bitPhase (incomingOdd edges v) * z) heq
      have hlhs : bitPhase (incomingOdd edges v) *
          (neighborPhase edges v x *
            (bitPhase (incomingOdd edges v) * framePhase edges x *
              (neighborPhase edges v x * czPhase edges x) * ψ (ZeroStr n))) =
          framePhase edges x * czPhase edges x * ψ (ZeroStr n) := by
        calc
          _ = (bitPhase (incomingOdd edges v) * bitPhase (incomingOdd edges v)) *
              ((neighborPhase edges v x * neighborPhase edges v x) *
                (framePhase edges x * czPhase edges x * ψ (ZeroStr n))) := by ring
          _ = _ := by rw [bitPhase_sq, neighborPhase_sq, one_mul, one_mul]
      have hrhs : bitPhase (incomingOdd edges v) *
          (bitPhase (incomingOdd edges v) * ψ x) = ψ x := by
        rw [← mul_assoc, bitPhase_sq, one_mul]
      rw [hlhs, hrhs] at hmul
      exact hmul.symm
  intro x
  exact hgen (truePositions x).card x rfl

/-- If `c • φ` and `φ` are both normalized, then `‖c‖ = 1`. -/
private lemma norm_eq_one_of_normalized_smul {I : Type*} [Fintype I]
    {φ : QState I} {c : ℂ} (hφ : Normalized φ) (hcφ : Normalized (c • φ)) :
    ‖c‖ = 1 := by
  have h1 : ∑ i : I, ‖(c • φ) i‖ ^ 2 = ‖c‖ ^ 2 * ∑ i : I, ‖φ i‖ ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [mul_pow]
  rw [Normalized] at hφ hcφ
  rw [h1, hφ, mul_one] at hcφ
  have hnn : 0 ≤ ‖c‖ := norm_nonneg c
  nlinarith

/-- Eq. (1) uniquely characterizes the cluster state up to a global scalar (unit-modulus global
phase for normalized states), both for the CZ cluster state `czResource` and for the Ising
source cluster state `sourceResource`; see [RaussendorfBriegel2000], Eq. (1). -/
theorem cluster_stabilizer_characterization (n : ℕ) (edges : Finset (Fin n × Fin n))
    (horder : ∀ e ∈ edges, e.1 < e.2) (ψ : QState (Reg n)) :
    ((∀ v : Fin n, ApplyGate (stabilizer edges v) ψ = ψ) ↔
      ∃ c : ℂ, ψ = c • czResource edges) ∧
    (Normalized ψ → (∀ v : Fin n, ApplyGate (stabilizer edges v) ψ = ψ) →
      ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = c • czResource edges) ∧
    ((∀ v : Fin n, ApplyGate (stabilizer edges v) ψ =
      bitPhase (incomingOdd edges v) • ψ) ↔
      ∃ c : ℂ, ψ = c • sourceResource edges) ∧
    (Normalized ψ →
      (∀ v : Fin n, ApplyGate (stabilizer edges v) ψ =
        bitPhase (incomingOdd edges v) • ψ) →
      ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = c • sourceResource edges) := by
  have hcz_norm : Normalized (czResource edges) :=
    (cluster_eigenvalue_equations n edges horder).2.2.2.1
  have hsrc_norm : Normalized (sourceResource edges) :=
    (cluster_eigenvalue_equations n edges horder).1
  have hcz_iff : (∀ v : Fin n, ApplyGate (stabilizer edges v) ψ = ψ) ↔
      ∃ c : ℂ, ψ = c • czResource edges := by
    constructor
    · intro hstab
      refine ⟨ψ (ZeroStr n) * (Uniform (Reg n) (ZeroStr n))⁻¹, ?_⟩
      funext x
      rw [cz_stabilizer_amplitude edges horder ψ hstab x]
      simp only [Pi.smul_apply, smul_eq_mul, czResource_apply_eq]
      have hu : Uniform (Reg n) x = Uniform (Reg n) (ZeroStr n) := by
        rw [uniform_reg_apply, uniform_reg_apply]
      rw [hu]
      have hnz := uniform_reg_ne_zero (n := n) (ZeroStr n)
      field_simp [hnz]
    · rintro ⟨c, rfl⟩ v
      rw [applyGate_smul_eq, czResource_stabilizer edges horder v]
  have hsrc_iff : (∀ v : Fin n, ApplyGate (stabilizer edges v) ψ =
      bitPhase (incomingOdd edges v) • ψ) ↔
      ∃ c : ℂ, ψ = c • sourceResource edges := by
    constructor
    · intro hstab
      refine ⟨ψ (ZeroStr n) * (Uniform (Reg n) (ZeroStr n))⁻¹, ?_⟩
      funext x
      rw [source_stabilizer_amplitude edges horder ψ hstab x]
      simp only [Pi.smul_apply, smul_eq_mul, sourceResource_apply_eq]
      have hu : Uniform (Reg n) x = Uniform (Reg n) (ZeroStr n) := by
        rw [uniform_reg_apply, uniform_reg_apply]
      rw [hu]
      have hnz := uniform_reg_ne_zero (n := n) (ZeroStr n)
      field_simp [hnz]
    · rintro ⟨c, rfl⟩ v
      rw [applyGate_smul_eq,
        show ApplyGate (stabilizer edges v) (sourceResource edges) =
          bitPhase (incomingOdd edges v) • sourceResource edges from
          cluster_stabilizer_eigenvalue n edges horder v,
        smul_comm]
  refine ⟨hcz_iff, ?_, hsrc_iff, ?_⟩
  · intro hnorm hstab
    obtain ⟨c, rfl⟩ := hcz_iff.mp hstab
    exact ⟨c, norm_eq_one_of_normalized_smul hcz_norm hnorm, rfl⟩
  · intro hnorm hstab
    obtain ⟨c, rfl⟩ := hsrc_iff.mp hstab
    exact ⟨c, norm_eq_one_of_normalized_smul hsrc_norm hnorm, rfl⟩

/-- The induced edge set on a vertex subset `N`. -/
def inducedEdges {n : ℕ} (edges : Finset (Fin n × Fin n)) (N : Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  edges.filter fun e => e.1 ∈ N ∧ e.2 ∈ N

/-- The edges with exactly one endpoint in `N` and one endpoint outside `N`. -/
def boundaryEdges {n : ℕ} (edges : Finset (Fin n × Fin n)) (N : Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  edges.filter fun e => (e.1 ∈ N ∧ e.2 ∉ N) ∨ (e.1 ∉ N ∧ e.2 ∈ N)

/-- The edges with both endpoints outside `N`. -/
def exteriorEdges {n : ℕ} (edges : Finset (Fin n × Fin n)) (N : Finset (Fin n)) :
    Finset (Fin n × Fin n) :=
  edges.filter fun e => e.1 ∉ N ∧ e.2 ∉ N

/-- The `σ_z` projection onto outcomes `μ` on all qubits outside `N`. -/
def zProjState {n : ℕ} (N : Finset (Fin n)) (μ : Reg n) (ψ : QState (Reg n)) : QState (Reg n) :=
  fun x => if ∀ v : Fin n, v ∉ N → x v = μ v then ψ x else 0

/-- The local `σ_z` boundary phase induced on `N` by measuring `V \ N` in `σ_z` with outcomes `μ`. -/
def boundaryZPhase {n : ℕ} (edges : Finset (Fin n × Fin n)) (N : Finset (Fin n))
    (μ x : Reg n) : ℂ :=
  ∏ e ∈ boundaryEdges edges N,
    if e.1 ∈ N then bitPhase (x e.1 && μ e.2) else bitPhase (μ e.1 && x e.2)

/-- The diagonal unitary matrix applying `boundaryZPhase`. -/
def boundaryZMatrix {n : ℕ} (edges : Finset (Fin n × Fin n)) (N : Finset (Fin n))
    (μ : Reg n) : Matrix (Reg n) (Reg n) ℂ :=
  Matrix.diagonal (boundaryZPhase edges N μ)

/-- The global sign contributed by edges entirely outside `N`. -/
def exteriorPhase {n : ℕ} (edges : Finset (Fin n × Fin n)) (N : Finset (Fin n))
    (μ : Reg n) : ℂ :=
  ∏ e ∈ exteriorEdges edges N, bitPhase (μ e.1 && μ e.2)

/-- The sign entering Eq. (1) at a kept vertex `a ∈ N` after measuring `V \ N` in `σ_z` with
outcomes `μ`. -/
def zRemovalSign {n : ℕ} (edges : Finset (Fin n × Fin n)) (N : Finset (Fin n))
    (μ : Reg n) (a : Fin n) : ℂ :=
  ∏ w ∈ Finset.univ.filter (fun w : Fin n => w ∉ N ∧ ((a, w) ∈ edges ∨ (w, a) ∈ edges)),
    bitPhase (μ w)

/-- The number of registers matching `μ` outside `N` is `2 ^ N.card`. -/
lemma card_agree_outside {n : ℕ} (N : Finset (Fin n)) (μ : Reg n) :
    (Finset.univ.filter fun x : Reg n => ∀ v : Fin n, v ∉ N → x v = μ v).card = 2 ^ N.card := by
  let S := Finset.univ.filter fun x : Reg n => ∀ v : Fin n, v ∉ N → x v = μ v
  let f : (N → Bool) → Reg n := fun g v => if hv : v ∈ N then g ⟨v, hv⟩ else μ v
  have hmap : S = Finset.univ.image f := by
    ext x
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hx
      refine ⟨fun v => x v.1, ?_⟩
      funext v
      by_cases hv : v ∈ N
      · simp [f, hv]
      · simp [f, hv, hx v hv]
    · rintro ⟨g, rfl⟩ v hv
      simp [f, hv]
  have hinj : Function.Injective f := by
    intro g₁ g₂ h
    funext ⟨v, hv⟩
    have hv' := congrFun h v
    simpa [f, hv] using hv'
  rw [show (Finset.univ.filter fun x : Reg n => ∀ v : Fin n, v ∉ N → x v = μ v) = S from rfl,
    hmap, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_coe]

/-- The squared norm of each entry of `czResource` is `(2 ^ n)⁻¹`. -/
lemma norm_sq_czResource {n : ℕ} (edges : Finset (Fin n × Fin n)) (x : Reg n) :
    ‖czResource edges x‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
  rw [czResource_apply_eq, uniform_reg_apply, norm_mul, norm_inv]
  have hcz : ‖czPhase edges x‖ = 1 := by
    unfold czPhase
    simp [norm_prod]
  rw [hcz, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt (by positivity)]

/-- The squared norm of each entry of `sourceResource` is `(2 ^ n)⁻¹`. -/
lemma norm_sq_sourceResource {n : ℕ} (edges : Finset (Fin n × Fin n)) (x : Reg n) :
    ‖sourceResource edges x‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹ := by
  rw [sourceResource_apply_eq, uniform_reg_apply, norm_mul, norm_mul, norm_inv]
  have hf : ‖framePhase edges x‖ = 1 := by
    unfold framePhase
    simp [norm_prod]
  have hcz : ‖czPhase edges x‖ = 1 := by
    unfold czPhase
    simp [norm_prod]
  rw [hf, hcz, one_mul, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    inv_pow, Real.sq_sqrt (by positivity)]

/-- Measuring any individual qubit of a cluster state in the computational (`σ_z`) basis yields
each outcome `0` or `1` with probability `1 / 2`; see [RaussendorfBriegel2000], p. 1. -/
theorem cluster_single_qubit_z_random (n : ℕ) (edges : Finset (Fin n × Fin n))
    (a : Fin n) (b : Bool) :
    (∑ x ∈ Finset.univ.filter (fun x : Reg n => x a = b), ‖czResource edges x‖ ^ 2) = 1 / 2 ∧
    (∑ x ∈ Finset.univ.filter (fun x : Reg n => x a = b), ‖sourceResource edges x‖ ^ 2) = 1 / 2 := by
  have hcard : (Finset.univ.filter fun x : Reg n => x a = b).card = 2 ^ (n - 1) := by
    let N : Finset (Fin n) := Finset.univ.erase a
    let μ : Reg n := fun _ => b
    have hfilt : (Finset.univ.filter fun x : Reg n => x a = b) =
        Finset.univ.filter (fun x : Reg n => ∀ v : Fin n, v ∉ N → x v = μ v) := by
      ext x
      simp only [N, μ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, not_and]
      constructor
      · intro h v hv
        have hva : v = a := by
          by_contra hne
          exact absurd trivial (hv hne)
        subst hva; exact h
      · intro h
        exact h a (by simp)
    rw [hfilt, card_agree_outside]
    have hNc : N.card = n - 1 := by
      simp [N, Finset.card_erase_of_mem (Finset.mem_univ a)]
    rw [hNc]
  have hn : 1 ≤ n := by have := a.isLt; omega
  have hpow : ((2 : ℝ) ^ (n - 1)) * ((2 : ℝ) ^ n)⁻¹ = 1 / 2 := by
    have h2 : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [h2, mul_inv]
    have hne : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    field_simp [hne]
  constructor
  · simp_rw [norm_sq_czResource]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_pow, Nat.cast_ofNat, hpow]
  · simp_rw [norm_sq_sourceResource]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, Nat.cast_pow, Nat.cast_ofNat, hpow]

/-- Partition `edges` into induced, boundary, and exterior edges with respect to `N`. -/
lemma czPhase_split {n : ℕ} (edges : Finset (Fin n × Fin n)) (N : Finset (Fin n))
    (μ x : Reg n) (hagree : ∀ v : Fin n, v ∉ N → x v = μ v) :
    czPhase edges x =
      exteriorPhase edges N μ * boundaryZPhase edges N μ x * czPhase (inducedEdges edges N) x := by
  have h12 : Disjoint (inducedEdges edges N) (boundaryEdges edges N) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [inducedEdges, boundaryEdges, Finset.mem_filter] at he1 he2
    rcases he2.2 with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2 he1.2.2
    · exact h1 he1.2.1
  have h123 : Disjoint (inducedEdges edges N ∪ boundaryEdges edges N) (exteriorEdges edges N) := by
    rw [Finset.disjoint_left]
    intro e he12 he3
    simp only [Finset.mem_union, inducedEdges, boundaryEdges, exteriorEdges,
      Finset.mem_filter] at he12 he3
    rcases he12 with he1 | he2
    · exact he3.2.1 he1.2.1
    · rcases he2.2 with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact he3.2.1 h1
      · exact he3.2.2 h2
  have hunion : edges = (inducedEdges edges N ∪ boundaryEdges edges N) ∪ exteriorEdges edges N := by
    ext e
    simp only [Finset.mem_union, inducedEdges, boundaryEdges, exteriorEdges, Finset.mem_filter]
    by_cases h1 : e.1 ∈ N <;> by_cases h2 : e.2 ∈ N <;> simp [h1, h2]
  have hcz : czPhase edges x =
      (∏ e ∈ inducedEdges edges N, bitPhase (x e.1 && x e.2)) *
      (∏ e ∈ boundaryEdges edges N, bitPhase (x e.1 && x e.2)) *
      (∏ e ∈ exteriorEdges edges N, bitPhase (x e.1 && x e.2)) := by
    unfold czPhase
    conv_lhs => rw [hunion]
    rw [Finset.prod_union h123, Finset.prod_union h12]
  have hbd : (∏ e ∈ boundaryEdges edges N, bitPhase (x e.1 && x e.2)) =
      boundaryZPhase edges N μ x := by
    unfold boundaryZPhase
    apply Finset.prod_congr rfl
    intro e he
    simp only [boundaryEdges, Finset.mem_filter] at he
    rcases he.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [h1, hagree e.2 h2]
    · simp [h1, hagree e.1 h1]
  have hext : (∏ e ∈ exteriorEdges edges N, bitPhase (x e.1 && x e.2)) =
      exteriorPhase edges N μ := by
    unfold exteriorPhase
    apply Finset.prod_congr rfl
    intro e he
    simp only [exteriorEdges, Finset.mem_filter] at he
    rw [hagree e.1 he.2.1, hagree e.2 he.2.2]
  rw [hcz, hbd, hext]
  change czPhase (inducedEdges edges N) x * boundaryZPhase edges N μ x * exteriorPhase edges N μ = _
  ring

/-- The boundary `σ_z` operator is unitary. -/
lemma boundaryZMatrix_unitary {n : ℕ} (edges : Finset (Fin n × Fin n)) (N : Finset (Fin n))
    (μ : Reg n) : boundaryZMatrix edges N μ ∈ Matrix.unitaryGroup (Reg n) ℂ := by
  apply diagonal_mem_unitaryGroup
  intro x
  unfold boundaryZPhase
  rw [norm_prod]
  apply Finset.prod_eq_one
  intro e _
  split_ifs <;> simp

/-- Measuring all qubits outside `N` in `σ_z` with outcomes `μ` occurs with exact probability
`(1 / 2) ^ (n - N.card)`, factors the post-measurement state through the local `σ_z` unitary
`boundaryZMatrix` acting on the induced cluster state `czResource (inducedEdges edges N)`, and
preserves the cluster stabilizer eigenvalue equations Eq. (1) on `N` with signs `zRemovalSign`;
see [RaussendorfBriegel2000], p. 1. -/
theorem cluster_z_measurement_removal (n : ℕ) (edges : Finset (Fin n × Fin n))
    (horder : ∀ e ∈ edges, e.1 < e.2) (N : Finset (Fin n)) (μ : Reg n) :
    (∑ x : Reg n, ‖zProjState N μ (czResource edges) x‖ ^ 2) = (1 / 2 : ℝ) ^ (n - N.card) ∧
    (∑ x : Reg n, ‖zProjState N μ (sourceResource edges) x‖ ^ 2) = (1 / 2 : ℝ) ^ (n - N.card) ∧
    boundaryZMatrix edges N μ ∈ Matrix.unitaryGroup (Reg n) ℂ ∧
    ‖exteriorPhase edges N μ‖ = 1 ∧
    zProjState N μ (czResource edges) =
      exteriorPhase edges N μ •
        zProjState N μ (ApplyGate (boundaryZMatrix edges N μ)
          (czResource (inducedEdges edges N))) ∧
    ∀ a ∈ N,
      ApplyGate (stabilizer (inducedEdges edges N) a) (zProjState N μ (czResource edges)) =
        zRemovalSign edges N μ a • zProjState N μ (czResource edges) := by
  have hle : N.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ N
  have hpow : ((2 : ℝ) ^ N.card) * ((2 : ℝ) ^ n)⁻¹ = (1 / 2 : ℝ) ^ (n - N.card) := by
    have h2 : (2 : ℝ) ^ n = (2 : ℝ) ^ N.card * (2 : ℝ) ^ (n - N.card) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [h2, mul_inv, one_div, inv_pow]
    have hne : (2 : ℝ) ^ N.card ≠ 0 := by positivity
    field_simp [hne]
  have hprob_cz : (∑ x : Reg n, ‖zProjState N μ (czResource edges) x‖ ^ 2) =
      (1 / 2 : ℝ) ^ (n - N.card) := by
    have hsum : (∑ x : Reg n, ‖zProjState N μ (czResource edges) x‖ ^ 2) =
        ∑ x ∈ Finset.univ.filter (fun x : Reg n => ∀ v : Fin n, v ∉ N → x v = μ v),
          ‖czResource edges x‖ ^ 2 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      unfold zProjState
      by_cases hx : ∀ v : Fin n, v ∉ N → x v = μ v
      · rw [ite_eq_left hx, ite_eq_left hx]
      · rw [ite_eq_right hx, ite_eq_right hx]; simp
    rw [hsum]
    simp_rw [norm_sq_czResource]
    rw [Finset.sum_const, nsmul_eq_mul, card_agree_outside, Nat.cast_pow, Nat.cast_ofNat, hpow]
  have hprob_src : (∑ x : Reg n, ‖zProjState N μ (sourceResource edges) x‖ ^ 2) =
      (1 / 2 : ℝ) ^ (n - N.card) := by
    have hsum : (∑ x : Reg n, ‖zProjState N μ (sourceResource edges) x‖ ^ 2) =
        ∑ x ∈ Finset.univ.filter (fun x : Reg n => ∀ v : Fin n, v ∉ N → x v = μ v),
          ‖sourceResource edges x‖ ^ 2 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      unfold zProjState
      by_cases hx : ∀ v : Fin n, v ∉ N → x v = μ v
      · rw [ite_eq_left hx, ite_eq_left hx]
      · rw [ite_eq_right hx, ite_eq_right hx]; simp
    rw [hsum]
    simp_rw [norm_sq_sourceResource]
    rw [Finset.sum_const, nsmul_eq_mul, card_agree_outside, Nat.cast_pow, Nat.cast_ofNat, hpow]
  have hext_norm : ‖exteriorPhase edges N μ‖ = 1 := by
    unfold exteriorPhase
    rw [norm_prod]
    exact Finset.prod_eq_one fun e _ => norm_bitPhase _
  have hfactor : zProjState N μ (czResource edges) =
      exteriorPhase edges N μ •
        zProjState N μ (ApplyGate (boundaryZMatrix edges N μ)
          (czResource (inducedEdges edges N))) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    unfold zProjState
    by_cases hx : ∀ v : Fin n, v ∉ N → x v = μ v
    · rw [ite_eq_left hx, ite_eq_left hx]
      rw [czResource_apply_eq, czPhase_split edges N μ x hx]
      rw [show ApplyGate (boundaryZMatrix edges N μ) (czResource (inducedEdges edges N)) x =
          boundaryZPhase edges N μ x * czResource (inducedEdges edges N) x from
            Matrix.mulVec_diagonal _ _ _,
        czResource_apply_eq]
      ring
    · rw [ite_eq_right hx, ite_eq_right hx, mul_zero]
  refine ⟨hprob_cz, hprob_src, boundaryZMatrix_unitary edges N μ, hext_norm, hfactor, ?_⟩
  intro a ha
  have hordN : ∀ e ∈ inducedEdges edges N, e.1 < e.2 :=
    fun e he => horder e (Finset.mem_filter.mp he).1
  funext x
  rw [apply_stabilizer, neighborPhase_flip (inducedEdges edges N) hordN a x]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hagree_iff : (∀ v : Fin n, v ∉ N → flipBit a x v = μ v) ↔
      (∀ v : Fin n, v ∉ N → x v = μ v) := by
    constructor <;> intro h v hv
    · have hva : v ≠ a := fun heq => hv (heq ▸ ha)
      simpa [flipBit, hva] using h v hv
    · have hva : v ≠ a := fun heq => hv (heq ▸ ha)
      simpa [flipBit, hva] using h v hv
  unfold zProjState
  by_cases hx : ∀ v : Fin n, v ∉ N → x v = μ v
  · have hfx : ∀ v : Fin n, v ∉ N → flipBit a x v = μ v := hagree_iff.mpr hx
    rw [ite_eq_left hfx, ite_eq_left hx]
    rw [czResource_apply_eq, czResource_apply_eq, czPhase_flip edges horder a x]
    have hnb_split : neighborPhase edges a x =
        neighborPhase (inducedEdges edges N) a x * zRemovalSign edges N μ a := by
      unfold neighborPhase zRemovalSign
      rw [Finset.prod_filter]
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro w _
      by_cases hw : w ∈ N
      · have hmem : ((a, w) ∈ inducedEdges edges N ∨ (w, a) ∈ inducedEdges edges N) ↔
            ((a, w) ∈ edges ∨ (w, a) ∈ edges) := by
          simp [inducedEdges, ha, hw]
        simp [hw, hmem]
      · have hnot : ¬ ((a, w) ∈ inducedEdges edges N ∨ (w, a) ∈ inducedEdges edges N) := by
          simp [inducedEdges, hw]
        have hxw : x w = μ w := hx w hw
        simp [hw, hnot, hxw]
    rw [hnb_split]
    have hu : Uniform (Reg n) (flipBit a x) = Uniform (Reg n) x := by
      rw [uniform_reg_apply, uniform_reg_apply]
    rw [hu]
    calc
      neighborPhase (inducedEdges edges N) a x *
          (neighborPhase (inducedEdges edges N) a x * zRemovalSign edges N μ a *
            czPhase edges x * Uniform (Reg n) x)
        = (neighborPhase (inducedEdges edges N) a x *
            neighborPhase (inducedEdges edges N) a x) *
            (zRemovalSign edges N μ a * (czPhase edges x * Uniform (Reg n) x)) := by ring
      _ = zRemovalSign edges N μ a * (czPhase edges x * Uniform (Reg n) x) := by
            rw [neighborPhase_sq, one_mul]
  · have hfx : ¬ ∀ v : Fin n, v ∉ N → flipBit a x v = μ v := fun h => hx (hagree_iff.mp h)
    rw [ite_eq_right hfx, ite_eq_right hx, mul_zero, mul_zero]

/-- Single-edge projector interaction `((1 + σ_z^(a))/2)((1 - σ_z^(b))/2)` from p. 1. -/
def isingProjectorTerm {n : ℕ} (a b : Fin n) : Matrix (Reg n) (Reg n) ℂ :=
  ((1 / 2 : ℂ) • ((1 : Matrix (Reg n) (Reg n) ℂ) + localZ a)) *
    ((1 / 2 : ℂ) • ((1 : Matrix (Reg n) (Reg n) ℂ) - localZ b))

/-- The standard Ising Hamiltonian `-(1/4) ∑_{<a,b>} σ_z^(a) σ_z^(b)` from p. 1 and Footnote [7]. -/
def standardIsingHamiltonian {n : ℕ} (edges : Finset (Fin n × Fin n)) :
    Matrix (Reg n) (Reg n) ℂ :=
  (-(1 / 4 : ℂ)) • ∑ e ∈ edges, localZ e.1 * localZ e.2

/-- Local `z`-rotation `exp(-i (θ / 2) σ_z^(v))` on qubit `v`. -/
def localRzGate {n : ℕ} (v : Fin n) (θ : ℝ) : Matrix (Reg n) (Reg n) ℂ :=
  Matrix.diagonal fun x => Complex.exp (-(Complex.I * (θ : ℂ) / 2) * bitPhase (x v))

/-- The local `z`-rotation angle at vertex `v` relating `H_int` and the standard Ising Hamiltonian. -/
def isingVertexAngle {n : ℕ} (edges : Finset (Fin n × Fin n)) (v : Fin n) : ℝ :=
  (Real.pi / 2) * (((edges.filter fun e => e.1 = v).card : ℝ) -
    ((edges.filter fun e => e.2 = v).card : ℝ))

/-- Every `localRzGate` is unitary. -/
lemma localRzGate_unitary {n : ℕ} (v : Fin n) (θ : ℝ) :
    localRzGate v θ ∈ Matrix.unitaryGroup (Reg n) ℂ := by
  apply diagonal_mem_unitaryGroup
  intro x
  cases x v
  · have h : -(Complex.I * (θ : ℂ) / 2) * bitPhase false = ((-θ / 2 : ℝ) : ℂ) * Complex.I := by
      simp [bitPhase]; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  · have h : -(Complex.I * (θ : ℂ) / 2) * bitPhase true = ((θ / 2 : ℝ) : ℂ) * Complex.I := by
      simp [bitPhase]; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Helper: a finite sum of diagonal matrices is diagonal with pointwise summed entries. -/
private lemma sum_diagonal_eq {α I : Type*} [DecidableEq I] (s : Finset α) (f : α → I → ℂ) :
    (∑ a ∈ s, Matrix.diagonal (f a)) = Matrix.diagonal (fun x => ∑ a ∈ s, f a x) := by
  ext x y
  by_cases h : x = y
  · subst h; simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply, h]

/-- Helper: a list product of diagonal matrices is diagonal with pointwise multiplied entries. -/
private lemma list_prod_diagonal_eq {α I : Type*} [Fintype I] [DecidableEq I]
    (l : List α) (f : α → I → ℂ) :
    (l.map fun a => Matrix.diagonal (f a)).prod =
      Matrix.diagonal (fun x => (l.map fun a => f a x).prod) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]

/-- Exact Ising projector-sum identity and Footnote [7] equivalence between the cluster pulse
Hamiltonian `H_int = ∑ ((1 + σ_z^(a))/2)((1 - σ_z^(b))/2)` and the standard Ising Hamiltonian
`-(1/4) ∑ σ_z^(a) σ_z^(b)`: their time-`π` evolutions agree up to a global phase and explicit
local `R_z` rotations on every vertex; see [RaussendorfBriegel2000], p. 1 and Footnote [7]. -/
theorem ising_hamiltonian_standard_equivalence (n : ℕ) (edges : Finset (Fin n × Fin n)) :
    pulseHamiltonian edges = ∑ e ∈ edges, isingProjectorTerm e.1 e.2 ∧
    (∀ v : Fin n, localRzGate v (isingVertexAngle edges v) ∈ Matrix.unitaryGroup (Reg n) ℂ) ∧
    ‖Complex.exp (-(Complex.I * (Real.pi : ℂ) * (edges.card : ℂ) / 4))‖ = 1 ∧
    sourcePulse edges =
      Complex.exp (-(Complex.I * (Real.pi : ℂ) * (edges.card : ℂ) / 4)) •
        (((List.finRange n).map fun v => localRzGate v (isingVertexAngle edges v)).prod *
          hamiltonianEvolution (standardIsingHamiltonian edges) Real.pi) := by
  have hterm : ∀ (a b : Fin n),
      isingProjectorTerm a b = Matrix.diagonal (fun x : Reg n =>
        if (!x a) && x b then (1 : ℂ) else 0) := by
    intro a b
    unfold isingProjectorTerm localZ
    ext x y
    by_cases h : x = y
    · subst h
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
      rw [Fintype.sum_eq_single x]
      · cases x a <;> cases x b <;> norm_num
      · intro z hz
        simp [hz, Ne.symm hz]
    · simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul, h, ite_false]
      apply Finset.sum_eq_zero
      intro z _
      by_cases hxz : x = z
      · subst hxz; simp [h]
      · simp [hxz]
  have hham : pulseHamiltonian edges = ∑ e ∈ edges, isingProjectorTerm e.1 e.2 := by
    simp_rw [hterm]
    unfold pulseHamiltonian
    rw [sum_diagonal_eq]
  have hphase_norm :
      ‖Complex.exp (-(Complex.I * (Real.pi : ℂ) * (edges.card : ℂ) / 4))‖ = 1 := by
    have h : -(Complex.I * (Real.pi : ℂ) * (edges.card : ℂ) / 4) =
        ((-(Real.pi * (edges.card : ℝ) / 4) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h, Complex.norm_exp_ofReal_mul_I]
  have hrz_prod :
      ((List.finRange n).map fun v => localRzGate v (isingVertexAngle edges v)).prod =
      Matrix.diagonal (fun x : Reg n =>
        ∏ v : Fin n, Complex.exp (-(Complex.I * (isingVertexAngle edges v : ℂ) / 2) *
          bitPhase (x v))) := by
    unfold localRzGate
    rw [list_prod_diagonal_eq]
    congr 1
  have hstd_diag : standardIsingHamiltonian edges =
      Matrix.diagonal (fun x : Reg n =>
        (-(1 / 4 : ℂ)) * ∑ e ∈ edges, bitPhase (x e.1) * bitPhase (x e.2)) := by
    unfold standardIsingHamiltonian localZ
    have he : ∀ e : Fin n × Fin n,
        Matrix.diagonal (fun x : Reg n => if x e.1 then (-1 : ℂ) else 1) *
          Matrix.diagonal (fun x : Reg n => if x e.2 then (-1 : ℂ) else 1) =
        Matrix.diagonal (fun x : Reg n => bitPhase (x e.1) * bitPhase (x e.2)) := by
      intro e
      rw [Matrix.diagonal_mul_diagonal]
      rfl
    simp_rw [he]
    rw [sum_diagonal_eq, ← Matrix.diagonal_smul]
    congr 1
  have hevol : sourcePulse edges =
      Complex.exp (-(Complex.I * (Real.pi : ℂ) * (edges.card : ℂ) / 4)) •
        (((List.finRange n).map fun v => localRzGate v (isingVertexAngle edges v)).prod *
          hamiltonianEvolution (standardIsingHamiltonian edges) Real.pi) := by
    unfold sourcePulse hamiltonianEvolution
    rw [hstd_diag, hrz_prod]
    unfold pulseHamiltonian
    rw [← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.exp_diagonal,
      Matrix.exp_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul]
    congr 1
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
    rw [← Complex.exp_sum, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hout : (∑ v : Fin n, ((edges.filter fun e => e.1 = v).card : ℂ) * bitPhase (x v)) =
        ∑ e ∈ edges, bitPhase (x e.1) := by
      rw [← Finset.sum_fiberwise' edges Prod.fst (fun v => bitPhase (x v))]
      apply Finset.sum_congr rfl
      intro v _
      simp [Finset.sum_const, nsmul_eq_mul]
    have hin : (∑ v : Fin n, ((edges.filter fun e => e.2 = v).card : ℂ) * bitPhase (x v)) =
        ∑ e ∈ edges, bitPhase (x e.2) := by
      rw [← Finset.sum_fiberwise' edges Prod.snd (fun v => bitPhase (x v))]
      apply Finset.sum_congr rfl
      intro v _
      simp [Finset.sum_const, nsmul_eq_mul]
    have hvertex_sum :
        (∑ v : Fin n, -(Complex.I * (isingVertexAngle edges v : ℂ) / 2) * bitPhase (x v)) =
        -(Complex.I * (Real.pi : ℂ) / 4) *
          ((∑ e ∈ edges, bitPhase (x e.1)) - (∑ e ∈ edges, bitPhase (x e.2))) := by
      rw [← hout, ← hin, ← Finset.sum_sub_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      unfold isingVertexAngle
      push_cast
      ring
    rw [hvertex_sum]
    have hedge_id : ∀ e : Fin n × Fin n,
        ((if (!x e.1) && x e.2 then (1 : ℂ) else 0) : ℂ) =
          (1 / 4 : ℂ) + (1 / 4 : ℂ) * bitPhase (x e.1) - (1 / 4 : ℂ) * bitPhase (x e.2) -
          (1 / 4 : ℂ) * (bitPhase (x e.1) * bitPhase (x e.2)) := by
      intro e
      cases x e.1 <;> cases x e.2 <;> norm_num [bitPhase]
    have hsum_id : (∑ e ∈ edges, if (!x e.1) && x e.2 then (1 : ℂ) else 0) =
        (edges.card : ℂ) / 4 +
        (1 / 4 : ℂ) * ((∑ e ∈ edges, bitPhase (x e.1)) - (∑ e ∈ edges, bitPhase (x e.2))) -
        (1 / 4 : ℂ) * (∑ e ∈ edges, bitPhase (x e.1) * bitPhase (x e.2)) := by
      simp_rw [hedge_id]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
        ← Finset.mul_sum]
      ring
    change (-Complex.I * (Real.pi : ℂ)) *
        (∑ e ∈ edges, if (!x e.1) && x e.2 then (1 : ℂ) else 0) =
      -(Complex.I * (Real.pi : ℂ) * (edges.card : ℂ) / 4) +
        (-(Complex.I * (Real.pi : ℂ) / 4) *
            ((∑ e ∈ edges, bitPhase (x e.1)) - (∑ e ∈ edges, bitPhase (x e.2))) +
          (-Complex.I * (Real.pi : ℂ)) *
            (-(1 / 4 : ℂ) * ∑ e ∈ edges, bitPhase (x e.1) * bitPhase (x e.2)))
    rw [hsum_id]
    ring
  exact ⟨hham, fun v => localRzGate_unitary v _, hphase_norm, hevol⟩

end QatlibQuantumCircuits.MeasureOnly00
