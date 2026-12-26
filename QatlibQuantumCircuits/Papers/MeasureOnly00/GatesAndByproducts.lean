/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumCircuits.Papers.MeasureOnly00.BellProjection
public import Qatlib.Concepts.Circuit.Measurement.ClusterPatterns.AdaptiveEuler.ClusterAdaptiveEuler
public import Qatlib.Concepts.Circuit.Measurement.ClusterPatterns.WireComposition.CountedClusterCNOT

@[expose] public section

/-!
# Even-length wires, Euler rotations, Ising CNOT byproducts, and Pauli propagation

This module completes the gate-level formalization of sections (a)–(d) in [RaussendorfBriegel2000]:

* `cluster_chain_even_wire_transport` and `cluster_wire_pauli_byproduct_set`: Section (a)
  propagation for an even number of qubits `n = 2k + 2` (`2k + 1` measurements, logical Hadamard)
  and explicit certification that the 2-bit online feedback determines `U_Σ ∈ {1, σ_x, σ_z, σ_x σ_z}`.
* `cluster_euler_exact_ux_uz_ux`: Section (b) identification of the 5-qubit adaptive cluster
  word `clusterAdaptiveEulerWord ξ η ζ` with the exact `SU(2)` Euler factorization
  `U_x(ζ) U_z(η) U_x(ξ)` up to explicit global phase `exp(i (ξ + η + ζ) / 2)`.
* `cluster_cnot_ising_exact_byproduct` and `cluster_cnot_fig2b_transferred_control`: Section (c)
  exact verification of the paper's Ising-pulse byproduct `U_Σ^(34) = (σ_z^(3))^(s₁+1) (σ_x^(3))^s₂ (σ_z^(4))^s₁`
  for Fig. 2a, plus a 6-qubit transferred-control CNOT corresponding to Fig. 2b.
* `cnot_pauli_propagation`, `euler_pauli_propagation`, and
  `euler_sigma_x_two_angle_flip_counterexample`: Section (d) exact Pauli commutation laws
  through CNOT and Euler rotations, together with a Lean witness for the p. 3 prose typo that
  attributed the two-angle sign reversal to `σ_x` instead of `σ_z`.

## References

* [Raussendorf and Briegel, 2000][RaussendorfBriegel2000]
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.ClusterPatterns.ChainFeedback
open Qatlib.Concepts.ClusterPatterns.Preentangled
open Qatlib.Concepts.ClusterPatterns.PauliNetwork
open Qatlib.Concepts.ClusterPatterns.WireComposition
open Qatlib.Concepts.ClusterPatterns.AdaptiveEuler

noncomputable section

namespace QatlibQuantumCircuits.MeasureOnly00

open Matrix
open scoped Classical BigOperators

private lemma sqrt2_inv_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  calc
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)
      = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ))⁻¹ := by rw [mul_inv]
    _ = (2 : ℂ)⁻¹ := by rw [h2]
    _ = 1 / 2 := by rw [one_div]

/-- An even-length cluster chain (`n = 2k + 2` qubits, `L = 2k + 1` `σ_x` measurements)
transports an arbitrary input operator via the logical Hadamard gate `networkWireGate 0 1`,
with uniform branch weight `(1 / 2) ^ (2 * k + 1)` and exact leaf measurement, gate, query,
and message counts; see [RaussendorfBriegel2000], section (a). -/
theorem cluster_chain_even_wire_transport (k : ℕ) (ρ : Operator 2)
    (h : GraphHistory (clusterChainWord (2 * k + 1))) :
    networkLogicalMatrix (List.ofFn (clusterChainWord (2 * k + 1))) =
      networkWireGate (n := 1) 0 (1 : ℂ) ∧
    (∑ h' : GraphHistory (clusterChainWord (2 * k + 1)),
        graphActualBranch true (clusterChainWord (2 * k + 1)) h' ρ) =
      networkWireGate (n := 1) 0 (1 : ℂ) * ρ * (networkWireGate (n := 1) 0 (1 : ℂ))ᴴ ∧
    graphActualBranch true (clusterChainWord (2 * k + 1)) h ρ =
      (1 / 2 : ℂ) ^ (2 * k + 1) •
        (networkWireGate (n := 1) 0 (1 : ℂ) * ρ * (networkWireGate (n := 1) 0 (1 : ℂ))ᴴ) ∧
    (graphProgramLeaf true (clusterChainWord (2 * k + 1)) h).accepted = true ∧
    (graphProgramLeaf true (clusterChainWord (2 * k + 1)) h).queries = 0 ∧
    (graphProgramLeaf true (clusterChainWord (2 * k + 1)) h).measurements = 2 * k + 1 ∧
    (graphProgramLeaf true (clusterChainWord (2 * k + 1)) h).gates =
      4 * (2 * k + 1) + frameCorrectionCost (graphFinalFrame (clusterChainWord (2 * k + 1)) h) ∧
    (graphMessage (clusterChainWord (2 * k + 1)) h).length = 2 * k + 1 := by
  have hmat : networkLogicalMatrix (List.ofFn (clusterChainWord (2 * k + 1))) =
      networkWireGate (n := 1) 0 (1 : ℂ) := by
    rw [cluster_chain_logical_matrix.1 (2 * k + 1)]
    have hpow : (networkWireGate (n := 1) 0 (1 : ℂ)) ^ (2 * k + 1) =
        (networkWireGate (n := 1) 0 (1 : ℂ)) ^ (2 * k) * networkWireGate (n := 1) 0 (1 : ℂ) :=
      pow_succ _ _
    rw [hpow, ← cluster_chain_logical_matrix.1 (2 * k), cluster_chain_logical_matrix.2 k, one_mul]
  have hforget := graphActualBranch_forget 1 (2 * k + 1) (clusterChainWord (2 * k + 1))
    (cluster_chain_legal (2 * k + 1)) ρ
  have hform := graphActualBranch_formula 1 (2 * k + 1) (clusterChainWord (2 * k + 1))
    (cluster_chain_legal (2 * k + 1)) h ρ
  obtain ⟨-, hacc, hq, hgates, hmeas, hmsglen, -, -, -⟩ :=
    preentangled_graph_actual_leaf_and_message_resources 1 (2 * k + 1)
      (clusterChainWord (2 * k + 1)) h
  refine ⟨hmat, ?_, ?_, hacc, hq, ?_, ?_, ?_⟩
  · rw [hforget, hmat]
  · rw [hform, cluster_chain_wire_count, hmat]
  · rw [hmeas, cluster_chain_wire_count]
  · rw [hgates, cluster_chain_wire_count]; omega
  · rw [hmsglen, cluster_chain_wire_count]

/-- The final Pauli frame gate of any cluster chain wire (of odd or even length) lies in the
four-element Pauli byproduct set `{1, σ_x, σ_z, σ_x σ_z}` and is determined by the two online
classical bits `wireFeedbackBits`; see [RaussendorfBriegel2000], section (a). -/
theorem cluster_wire_pauli_byproduct_set (L : ℕ) (h : GraphHistory (clusterChainWord L)) :
    let bits := wireFeedbackBits (List.ofFn h.1)
    let U_sig := pauliFrameGate 1 (graphFinalFrame (clusterChainWord L) h)
    U_sig = pauliXChoice bits.1 * pauliZChoice bits.2 ∧
    (U_sig = 1 ∨ U_sig = pauliXChoice true ∨ U_sig = pauliZChoice true ∨
      U_sig = pauliXChoice true * pauliZChoice true) := by
  intro bits U_sig
  have hfb := (cluster_chain_two_bit_parity_feedback L h).2.2.2
  have hbv : ∀ k : Fin 2, boolEquivFin2 ((bitVecEquiv 1).symm k 0) = k := by
    intro k
    have h0 : (bitVecEquiv 1).symm (0 : Fin (2 ^ 1)) 0 = false := by
      rw [bitVecEquiv_symm_zero]; rfl
    have h1 : (bitVecEquiv 1).symm (1 : Fin (2 ^ 1)) 0 = true := by
      by_contra h
      have hf : (bitVecEquiv 1).symm (1 : Fin (2 ^ 1)) 0 = false := Bool.eq_false_iff.mpr h
      have heq : (bitVecEquiv 1).symm (1 : Fin (2 ^ 1)) = (bitVecEquiv 1).symm (0 : Fin (2 ^ 1)) := by
        funext i; fin_cases i; exact hf.trans h0.symm
      exact one_ne_zero ((bitVecEquiv 1).symm.injective heq)
    fin_cases k
    · change boolEquivFin2 ((bitVecEquiv 1).symm (0 : Fin (2 ^ 1)) 0) = 0
      rw [h0]; rfl
    · change boolEquivFin2 ((bitVecEquiv 1).symm (1 : Fin (2 ^ 1)) 0) = 1
      rw [h1]; rfl
  have hrel_one : relabelGate boolEquivFin2 (1 : Matrix Bool Bool ℂ) = 1 := by
    ext a b; simp [relabelGate, Matrix.one_apply]
  have hrel_mul : ∀ A B : Matrix Bool Bool ℂ,
      relabelGate boolEquivFin2 (A * B) = relabelGate boolEquivFin2 A * relabelGate boolEquivFin2 B := by
    intro A B; ext a b
    simp only [relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp boolEquivFin2.symm _).symm
  have hgate : clusterWireByproductGate bits.1 bits.2 = pauliXChoice bits.1 * pauliZChoice bits.2 := by
    have hstep : clusterWireByproductGate bits.1 bits.2 =
        relabelGate boolEquivFin2
          ((if bits.1 then PauliX else 1) * (if bits.2 then PauliZ else 1)) := by
      ext i j
      simp only [clusterWireByproductGate, pauliFrameGate, pauliProductDensity, Fin.prod_univ_one]
      change (relabelGate boolEquivFin2
          ((if bits.1 then PauliX else 1) * (if bits.2 then PauliZ else 1)))
          (boolEquivFin2 ((bitVecEquiv 1).symm i 0)) (boolEquivFin2 ((bitVecEquiv 1).symm j 0)) = _
      rw [hbv i, hbv j]
    rw [hstep]
    cases bits.1 <;> cases bits.2 <;> simp [pauliXChoice, pauliZChoice, hrel_one, hrel_mul]
  have hEq : U_sig = pauliXChoice bits.1 * pauliZChoice bits.2 := hfb.trans hgate
  refine ⟨hEq, ?_⟩
  rw [hEq]
  cases bits.1 <;> cases bits.2 <;> simp [pauliXChoice, pauliZChoice]

/-- Single-qubit `z`-rotation `U_z(β) = exp(-i (β/2) σ_z) ∈ SU(2)` in `Fin 2` coordinates. -/
def eulerUz (β : ℝ) : Operator 2 :=
  Matrix.diagonal fun i : Fin 2 =>
    if i = 0 then Complex.exp (-(Complex.I * (β : ℂ) / 2))
    else Complex.exp (Complex.I * (β : ℂ) / 2)

/-- Single-qubit `x`-rotation `U_x(α) = exp(-i (α/2) σ_x) ∈ SU(2)` in `Fin 2` coordinates. -/
def eulerUx (α : ℝ) : Operator 2 :=
  !![Complex.cos ((α : ℂ) / 2), -Complex.I * Complex.sin ((α : ℂ) / 2);
     -Complex.I * Complex.sin ((α : ℂ) / 2), Complex.cos ((α : ℂ) / 2)]

/-- `H * U_z(α) * H = U_x(α)` in `Fin 2` coordinates. -/
private lemma hadamard_conj_eulerUz (α : ℝ) :
    clusterJ (1 : ℂ) * eulerUz α * clusterJ (1 : ℂ) = eulerUx α := by
  have hsq := sqrt2_inv_mul_self
  have hcos : (Complex.exp (-(Complex.I * (α : ℂ) / 2)) +
      Complex.exp (Complex.I * (α : ℂ) / 2)) / 2 = Complex.cos ((α : ℂ) / 2) := by
    rw [Complex.cos]
    congr 1
    ring_nf
  have hsin : (Complex.exp (-(Complex.I * (α : ℂ) / 2)) -
      Complex.exp (Complex.I * (α : ℂ) / 2)) / 2 = -Complex.I * Complex.sin ((α : ℂ) / 2) := by
    rw [Complex.sin]
    have hI2 : Complex.I ^ 2 = -1 := by rw [sq, Complex.I_mul_I]
    field_simp [Complex.I_ne_zero]
    ring_nf
    rw [hI2]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, clusterJ_entry, eulerUz, eulerUx,
      Matrix.diagonal_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, ite_true, ite_false,
      Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, mul_zero, add_zero, zero_add,
      mul_one, mul_neg]
  · calc
      _ = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
            (Complex.exp (-(Complex.I * (α : ℂ) / 2)) + Complex.exp (Complex.I * (α : ℂ) / 2)) := by ring
      _ = (Complex.exp (-(Complex.I * (α : ℂ) / 2)) + Complex.exp (Complex.I * (α : ℂ) / 2)) / 2 := by
            rw [hsq]; ring
      _ = Complex.cos ((α : ℂ) / 2) := hcos
  · calc
      _ = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
            (Complex.exp (-(Complex.I * (α : ℂ) / 2)) - Complex.exp (Complex.I * (α : ℂ) / 2)) := by ring
      _ = (Complex.exp (-(Complex.I * (α : ℂ) / 2)) - Complex.exp (Complex.I * (α : ℂ) / 2)) / 2 := by
            rw [hsq]; ring
      _ = -Complex.I * Complex.sin ((α : ℂ) / 2) := hsin
  · calc
      _ = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
            (Complex.exp (-(Complex.I * (α : ℂ) / 2)) - Complex.exp (Complex.I * (α : ℂ) / 2)) := by ring
      _ = (Complex.exp (-(Complex.I * (α : ℂ) / 2)) - Complex.exp (Complex.I * (α : ℂ) / 2)) / 2 := by
            rw [hsq]; ring
      _ = -Complex.I * Complex.sin ((α : ℂ) / 2) := hsin
  · calc
      _ = ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) *
            (Complex.exp (-(Complex.I * (α : ℂ) / 2)) + Complex.exp (Complex.I * (α : ℂ) / 2)) := by ring
      _ = (Complex.exp (-(Complex.I * (α : ℂ) / 2)) + Complex.exp (Complex.I * (α : ℂ) / 2)) / 2 := by
            rw [hsq]; ring
      _ = Complex.cos ((α : ℂ) / 2) := hcos

/-- `clusterJ (exp (i α))` equals `exp (i α / 2) • (clusterJ 1 * eulerUz α)`. -/
private lemma clusterJ_exp_eq (α : ℝ) :
    clusterJ (Complex.exp ((α : ℂ) * Complex.I)) =
      Complex.exp (Complex.I * (α : ℂ) / 2) • (clusterJ (1 : ℂ) * eulerUz α) := by
  have h0 : Complex.exp (Complex.I * (α : ℂ) / 2) * Complex.exp (-(Complex.I * (α : ℂ) / 2)) = 1 := by
    rw [← Complex.exp_add]; simp
  have h1 : Complex.exp (Complex.I * (α : ℂ) / 2) * Complex.exp (Complex.I * (α : ℂ) / 2) =
      Complex.exp ((α : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, clusterJ_entry,
      eulerUz, Matrix.diagonal_apply, Fin.isValue, ite_true, ite_false, Fin.zero_eta, Fin.mk_one,
      zero_ne_one, one_ne_zero, mul_zero, add_zero, zero_add, mul_one, mul_neg]
  · linear_combination -((Real.sqrt 2 : ℂ)⁻¹) * h0
  · linear_combination -((Real.sqrt 2 : ℂ)⁻¹) * h1
  · linear_combination -((Real.sqrt 2 : ℂ)⁻¹) * h0
  · linear_combination ((Real.sqrt 2 : ℂ)⁻¹) * h1

/-- The 5-qubit adaptive Euler cluster word `clusterAdaptiveEulerWord ξ η ζ` implements the
exact `SU(2)` Euler rotation `U_x(ζ) U_z(η) U_x(ξ)` up to the unit-modulus global phase
`exp(i (ξ + η + ζ) / 2)`, with both `U_x` and `U_z` in `SU(2)` and every adaptive Pauli frame
in `{1, σ_x, σ_z, σ_x σ_z}`; see [RaussendorfBriegel2000], section (b). -/
theorem cluster_euler_exact_ux_uz_ux (ξ η ζ : ℝ) :
    clusterSequenceUnitary (clusterAdaptiveEulerWord ξ η ζ) =
      Complex.exp (Complex.I * ((ξ + η + ζ : ℝ) : ℂ) / 2) •
        (eulerUx ζ * eulerUz η * eulerUx ξ) ∧
    (eulerUx ζ).det = 1 ∧ (eulerUz η).det = 1 ∧ (eulerUx ξ).det = 1 ∧
    ∀ F : Bool × Bool × ℂ,
      adaptiveFrameGate F = 1 ∨ adaptiveFrameGate F = pauliXChoice true ∨
        adaptiveFrameGate F = pauliZChoice true ∨
        adaptiveFrameGate F = pauliXChoice true * pauliZChoice true := by
  have hmain : clusterSequenceUnitary (clusterAdaptiveEulerWord ξ η ζ) =
      Complex.exp (Complex.I * ((ξ + η + ζ : ℝ) : ℂ) / 2) •
        (eulerUx ζ * eulerUz η * eulerUx ξ) := by
    simp only [clusterAdaptiveEulerWord, clusterSequenceUnitary, Matrix.one_mul]
    rw [clusterJ_exp_eq ζ, clusterJ_exp_eq η, clusterJ_exp_eq ξ]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hph : Complex.exp (Complex.I * (ξ : ℂ) / 2) *
        (Complex.exp (Complex.I * (η : ℂ) / 2) * Complex.exp (Complex.I * (ζ : ℂ) / 2)) =
        Complex.exp (Complex.I * ((ξ + η + ζ : ℝ) : ℂ) / 2) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hph]
    congr 1
    calc
      clusterJ 1 * eulerUz ζ * (clusterJ 1 * eulerUz η) * (clusterJ 1 * eulerUz ξ) * clusterJ 1
        = (clusterJ 1 * eulerUz ζ * clusterJ 1) * eulerUz η *
            (clusterJ 1 * eulerUz ξ * clusterJ 1) := by simp only [Matrix.mul_assoc]
      _ = eulerUx ζ * eulerUz η * eulerUx ξ := by
            rw [hadamard_conj_eulerUz ζ, hadamard_conj_eulerUz ξ]
  have hdetX : ∀ α : ℝ, (eulerUx α).det = 1 := by
    intro α
    rw [Matrix.det_fin_two]
    simp only [eulerUx, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hcs : Complex.cos ((α : ℂ) / 2) ^ 2 + Complex.sin ((α : ℂ) / 2) ^ 2 = 1 :=
      Complex.cos_sq_add_sin_sq _
    calc
      Complex.cos ((α : ℂ) / 2) * Complex.cos ((α : ℂ) / 2) -
          -Complex.I * Complex.sin ((α : ℂ) / 2) * (-Complex.I * Complex.sin ((α : ℂ) / 2))
        = Complex.cos ((α : ℂ) / 2) ^ 2 - (Complex.I * Complex.I) * Complex.sin ((α : ℂ) / 2) ^ 2 := by
            ring
      _ = Complex.cos ((α : ℂ) / 2) ^ 2 + Complex.sin ((α : ℂ) / 2) ^ 2 := by rw [hI2]; ring
      _ = 1 := hcs
  have hdetZ : ∀ β : ℝ, (eulerUz β).det = 1 := by
    intro β
    rw [Matrix.det_fin_two]
    simp only [eulerUz, Matrix.diagonal_apply, Fin.isValue, ite_true, ite_false,
      zero_ne_one, one_ne_zero, mul_zero, sub_zero]
    rw [← Complex.exp_add]; simp
  refine ⟨hmain, hdetX ζ, hdetZ η, hdetX ξ, ?_⟩
  intro ⟨x, z, _⟩
  cases x <;> cases z <;> simp [adaptiveFrameGate, pauliXChoice, pauliZChoice]

/-- Directed edges of the Fig. 2a minimal 4-qubit CNOT (`1 → 2`, `2 → 3`, `4 → 2` in 1-based
paper numbering, encoded on `Fin 4` as `(0, 1), (1, 2), (3, 1)`). -/
def cnotFig2aEdges : Finset (Fin 4 × Fin 4) := {(0, 1), (1, 2), (3, 1)}

/-- The paper's exact Fig. 2a CNOT byproduct `U_Σ^(34) = (σ_z^(3))^(s₁+1) (σ_x^(3))^s₂ (σ_z^(4))^s₁`
acting on output `(target = qubit 3, control = qubit 4)`. -/
def paperCnotByproduct (s1 s2 : Bool) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  TensorGate (pauliZBool (!s1) * pauliXBool s2) (pauliZBool s1)

/-- Post-measurement output amplitude on qubits `(3, 4)` (indices `2, 3`) after preparing
`|i₁⟩_{z,1} ⊗ |+⟩_2 ⊗ |+⟩_3 ⊗ |i₄⟩_{z,4}`, applying the paper's Ising entanglement `sourcePulse`,
and measuring `σ_x` on qubits `1` and `2` with outcomes `(s₁, s₂)`. -/
def cnotFig2aIsingOutput (i1 i4 s1 s2 : Bool) : QState (Bool × Bool) :=
  fun q =>
    ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 *
    ∑ x : Reg 4,
      if x 0 = i1 ∧ x 2 = q.1 ∧ x 3 = q.2 then
        bitPhase (s1 && x 0) * bitPhase (s2 && x 1) *
          (ApplyGate (sourcePulse cnotFig2aEdges)
            (fun y : Reg 4 =>
              if y 0 = i1 ∧ y 3 = i4 then ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 else 0) x)
      else 0

/-- Under the paper's exact Ising entanglement operation `S = sourcePulse cnotFig2aEdges` on the
4-qubit Fig. 2a cluster (`1 → 2`, `2 → 3`, `4 → 2`), measuring `σ_x` on qubits `1` and `2` with
outcomes `s₁, s₂` yields the exact CNOT output `U_Σ^(34) |i₁ ⊕ i₄⟩_3 |i₄⟩_4` (up to global sign
`(-1)^(s₁ s₂)` and normalization `1/2`), with the exact printed byproduct
`U_Σ^(34) = (σ_z^(3))^(s₁+1) (σ_x^(3))^s₂ (σ_z^(4))^s₁`; see [RaussendorfBriegel2000], section (c). -/
theorem cluster_cnot_ising_exact_byproduct (i1 i4 s1 s2 : Bool) :
    cnotFig2aIsingOutput i1 i4 s1 s2 =
      ((1 / 2 : ℂ) * bitPhase (s1 && s2)) •
        ApplyGate (paperCnotByproduct s1 s2)
          (Qatlib.Foundations.PureStateMath.Ket (i1 ^^ i4, i4)) ∧
    (∑ q : Bool × Bool, ‖cnotFig2aIsingOutput i1 i4 s1 s2 q‖ ^ 2) = 1 / 4 := by
  have hstep : ∀ (x : Reg 4),
      ApplyGate (sourcePulse cnotFig2aEdges)
        (fun y : Reg 4 => if y 0 = i1 ∧ y 3 = i4 then ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 else 0) x =
      framePhase cnotFig2aEdges x * czPhase cnotFig2aEdges x *
        (if x 0 = i1 ∧ x 3 = i4 then ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 else 0) := by
    intro x
    rw [sourcePulse_eq_frame_cz, applyGate_mul]
    rw [show ApplyGate (frameMatrix cnotFig2aEdges) _ x =
        framePhase cnotFig2aEdges x * _ from Matrix.mulVec_diagonal _ _ _,
      show ApplyGate (czMatrix cnotFig2aEdges) _ x =
        czPhase cnotFig2aEdges x * _ from Matrix.mulVec_diagonal _ _ _,
      mul_assoc]
  have hmain : cnotFig2aIsingOutput i1 i4 s1 s2 =
      ((1 / 2 : ℂ) * bitPhase (s1 && s2)) •
        ApplyGate (paperCnotByproduct s1 s2)
          (Qatlib.Foundations.PureStateMath.Ket (i1 ^^ i4, i4)) := by
    funext ⟨x2, x3⟩
    unfold cnotFig2aIsingOutput
    simp_rw [hstep]
    let mkReg : Bool → Reg 4 := fun b j =>
      match j with
      | ⟨0, _⟩ => i1
      | ⟨1, _⟩ => b
      | ⟨2, _⟩ => x2
      | ⟨3, _⟩ => x3
    have hsum2 :
        (∑ x : Reg 4,
          if x 0 = i1 ∧ x 2 = x2 ∧ x 3 = x3 then
            bitPhase (s1 && x 0) * bitPhase (s2 && x 1) *
              (framePhase cnotFig2aEdges x * czPhase cnotFig2aEdges x *
                (if x 0 = i1 ∧ x 3 = i4 then ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 else 0))
          else 0) =
        ∑ b : Bool,
          bitPhase (s1 && i1) * bitPhase (s2 && b) *
            (framePhase cnotFig2aEdges (mkReg b) * czPhase cnotFig2aEdges (mkReg b) *
              (if x3 = i4 then ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 else 0)) := by
      have hfilt : (∑ x : Reg 4,
            if x 0 = i1 ∧ x 2 = x2 ∧ x 3 = x3 then
              bitPhase (s1 && x 0) * bitPhase (s2 && x 1) *
                (framePhase cnotFig2aEdges x * czPhase cnotFig2aEdges x *
                  (if x 0 = i1 ∧ x 3 = i4 then ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 else 0))
            else 0) =
          ∑ x ∈ Finset.univ.filter (fun x : Reg 4 => x 0 = i1 ∧ x 2 = x2 ∧ x 3 = x3),
            bitPhase (s1 && x 0) * bitPhase (s2 && x 1) *
              (framePhase cnotFig2aEdges x * czPhase cnotFig2aEdges x *
                (if x 0 = i1 ∧ x 3 = i4 then ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 else 0)) := by
        rw [Finset.sum_filter]
      rw [hfilt]
      symm
      refine Finset.sum_bij (fun b _ => mkReg b) ?_ ?_ ?_ ?_
      · intro b _; simp [mkReg]
      · intro b₁ _ b₂ _ heq
        have h1 := congrFun heq 1
        simpa [mkReg] using h1
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨x 1, Finset.mem_univ _, ?_⟩
        funext j
        fin_cases j
        · exact hx.1.symm
        · rfl
        · exact hx.2.1.symm
        · exact hx.2.2.symm
      · intro b _
        simp [mkReg]
    rw [hsum2]
    have hphase_eval : ∀ b : Bool,
        framePhase cnotFig2aEdges (mkReg b) * czPhase cnotFig2aEdges (mkReg b) =
          bitPhase x2 * bitPhase (i1 && b) * bitPhase (b && x2) * bitPhase (x3 && b) := by
      intro b
      have hinc : ∀ v : Fin 4, incomingOdd cnotFig2aEdges v = (v == 2) := by
        intro v
        fin_cases v <;> decide
      have hf : framePhase cnotFig2aEdges (mkReg b) = bitPhase x2 := by
        unfold framePhase
        simp only [Fin.prod_univ_four, hinc]
        simp [mkReg, bitPhase]
      have hc : czPhase cnotFig2aEdges (mkReg b) =
          bitPhase (i1 && b) * bitPhase (b && x2) * bitPhase (x3 && b) := by
        unfold czPhase cnotFig2aEdges
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
        simp [mkReg, mul_assoc]
      rw [hf, hc]; ring
    simp_rw [hphase_eval]
    have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
      rw [sq, sqrt2_inv_mul_self]
    rw [hsq]
    cases i1 <;> cases i4 <;> cases s1 <;> cases s2 <;> cases x2 <;> cases x3 <;>
      simp [paperCnotByproduct, ApplyGate, TensorGate, Matrix.mulVec, dotProduct,
        pauliZBool, pauliXBool, bitPhase, Qatlib.Foundations.PureStateMath.Ket, Matrix.mul_apply] <;> norm_num
  refine ⟨hmain, ?_⟩
  rw [hmain]
  cases i1 <;> cases i4 <;> cases s1 <;> cases s2 <;>
    simp [Fintype.sum_prod_type, paperCnotByproduct, ApplyGate, TensorGate,
      Matrix.mulVec, dotProduct, pauliZBool, pauliXBool, bitPhase,
      Qatlib.Foundations.PureStateMath.Ket, Matrix.mul_apply] <;> norm_num

/-- Edges of the 6-qubit transferred-control CNOT (Fig. 2b): target wire `0 — 1 — 2`,
control wire `3 — 4 — 5`, and vertical bridge `1 — 3`. -/
def cnotFig2bEdges : Finset (Fin 6 × Fin 6) :=
  {(0, 1), (1, 2), (1, 3), (3, 4), (4, 5)}

/-- Post-measurement output on `(t_out = 2, c_out = 5)` for the 6-qubit Fig. 2b CNOT after
applying `czMatrix cnotFig2bEdges` to `|i_t⟩_0 |+⟩_1 |+⟩_2 |i_c⟩_3 |+⟩_4 |+⟩_5` and measuring
`σ_x` on the 4 qubits `{0, 1, 3, 4}` with outcomes `(s₀, s₁, s₃, s₄)`. -/
def cnotFig2bOutput (it ic s0 s1 s3 s4 : Bool) : QState (Bool × Bool) :=
  fun q =>
    ((Real.sqrt 2 : ℂ)⁻¹) ^ 4 *
    ∑ x : Reg 6,
      if x 0 = it ∧ x 2 = q.1 ∧ x 3 = ic ∧ x 5 = q.2 then
        bitPhase (s0 && x 0) * bitPhase (s1 && x 1) * bitPhase (s3 && x 3) * bitPhase (s4 && x 4) *
          (czPhase cnotFig2bEdges x * ((Real.sqrt 2 : ℂ)⁻¹) ^ 4)
      else 0

/-- The Fig. 2b 6-qubit cluster CNOT transfers BOTH the target (`0 → 2`) and control (`3 → 5`)
qubits to fresh sites via 4 single-qubit `σ_x` measurements, implementing exact CNOT modulo the
tracked Pauli byproduct `((σ_z^(t_out))^s₀ (σ_x^(t_out))^s₁) ⊗ ((σ_z^(c_out))^(s₀⊕s₃) (σ_x^(c_out))^s₄)`
with uniform outcome probability `1 / 16 = (1 / 2) ^ 4`; see [RaussendorfBriegel2000], Fig. 2b. -/
theorem cluster_cnot_fig2b_transferred_control (it ic s0 s1 s3 s4 : Bool) :
    let U_sig : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
      TensorGate (pauliZBool s0 * pauliXBool s1) (pauliZBool (s0 ^^ s3) * pauliXBool s4)
    let γ : ℂ := bitPhase (s0 && (s1 ^^ s4)) * bitPhase (s3 && s4)
    cnotFig2bOutput it ic s0 s1 s3 s4 =
      ((1 / 4 : ℂ) * γ) • ApplyGate U_sig (Qatlib.Foundations.PureStateMath.Ket (it ^^ ic, ic)) ∧
    (∑ q : Bool × Bool, ‖cnotFig2bOutput it ic s0 s1 s3 s4 q‖ ^ 2) = 1 / 16 := by
  intro U_sig γ
  have hmain : cnotFig2bOutput it ic s0 s1 s3 s4 =
      ((1 / 4 : ℂ) * γ) • ApplyGate U_sig (Qatlib.Foundations.PureStateMath.Ket (it ^^ ic, ic)) := by
    funext ⟨x2, x5⟩
    unfold cnotFig2bOutput
    let mkReg : Bool × Bool → Reg 6 := fun p j =>
      match j with
      | ⟨0, _⟩ => it
      | ⟨1, _⟩ => p.1
      | ⟨2, _⟩ => x2
      | ⟨3, _⟩ => ic
      | ⟨4, _⟩ => p.2
      | ⟨5, _⟩ => x5
    have hsum4 :
        (∑ x : Reg 6,
          if x 0 = it ∧ x 2 = x2 ∧ x 3 = ic ∧ x 5 = x5 then
            bitPhase (s0 && x 0) * bitPhase (s1 && x 1) * bitPhase (s3 && x 3) *
              bitPhase (s4 && x 4) * (czPhase cnotFig2bEdges x * ((Real.sqrt 2 : ℂ)⁻¹) ^ 4)
          else 0) =
        ∑ p : Bool × Bool,
          bitPhase (s0 && it) * bitPhase (s1 && p.1) * bitPhase (s3 && ic) * bitPhase (s4 && p.2) *
            (czPhase cnotFig2bEdges (mkReg p) * ((Real.sqrt 2 : ℂ)⁻¹) ^ 4) := by
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun p _ => mkReg p) ?_ ?_ ?_ ?_
      · intro p _; simp [mkReg]
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (by simpa [mkReg] using congrFun heq 1)
          (by simpa [mkReg] using congrFun heq 4)
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        refine ⟨(x 1, x 4), Finset.mem_univ _, ?_⟩
        funext j
        fin_cases j
        · exact hx.1.symm
        · rfl
        · exact hx.2.1.symm
        · exact hx.2.2.1.symm
        · rfl
        · exact hx.2.2.2.symm
      · intro p _; simp [mkReg]
    rw [hsum4]
    have hcz : ∀ p : Bool × Bool,
        czPhase cnotFig2bEdges (mkReg p) =
          bitPhase (it && p.1) * bitPhase (p.1 && x2) * bitPhase (p.1 && ic) *
            bitPhase (ic && p.2) * bitPhase (p.2 && x5) := by
      intro p
      unfold czPhase cnotFig2bEdges
      rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      simp [mkReg, mul_assoc]
    simp_rw [hcz]
    have hpow4 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 4 = (1 / 4 : ℂ) := by
      calc
        ((Real.sqrt 2 : ℂ)⁻¹) ^ 4
          = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) *
              (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) := by ring
        _ = (1 / 4 : ℂ) := by rw [sqrt2_inv_mul_self]; norm_num
    rw [hpow4]
    have hfactor :
        (∑ p : Bool × Bool,
          bitPhase (s0 && it) * bitPhase (s1 && p.1) * bitPhase (s3 && ic) * bitPhase (s4 && p.2) *
            (bitPhase (it && p.1) * bitPhase (p.1 && x2) * bitPhase (p.1 && ic) *
              bitPhase (ic && p.2) * bitPhase (p.2 && x5) * (1 / 4 : ℂ))) =
        (1 / 4 : ℂ) * bitPhase (s0 && it) * bitPhase (s3 && ic) *
          (∑ b1 : Bool, bitPhase ((s1 ^^ it ^^ x2 ^^ ic) && b1)) *
          (∑ b4 : Bool, bitPhase ((s4 ^^ ic ^^ x5) && b4)) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool]
      have h1 : ∀ b1 : Bool,
          bitPhase (s1 && b1) * bitPhase (it && b1) * bitPhase (b1 && x2) * bitPhase (b1 && ic) =
            bitPhase ((s1 ^^ it ^^ x2 ^^ ic) && b1) := by
        intro b1; cases b1 <;> cases s1 <;> cases it <;> cases x2 <;> cases ic <;> simp [bitPhase]
      have h4 : ∀ b4 : Bool,
          bitPhase (s4 && b4) * bitPhase (ic && b4) * bitPhase (b4 && x5) =
            bitPhase ((s4 ^^ ic ^^ x5) && b4) := by
        intro b4; cases b4 <;> cases s4 <;> cases ic <;> cases x5 <;> simp [bitPhase]
      calc
        _ = (1 / 4 : ℂ) * bitPhase (s0 && it) * bitPhase (s3 && ic) *
              ((bitPhase (s1 && true) * bitPhase (it && true) * bitPhase (true && x2) *
                  bitPhase (true && ic)) +
               (bitPhase (s1 && false) * bitPhase (it && false) * bitPhase (false && x2) *
                  bitPhase (false && ic))) *
              ((bitPhase (s4 && true) * bitPhase (ic && true) * bitPhase (true && x5)) +
               (bitPhase (s4 && false) * bitPhase (ic && false) * bitPhase (false && x5))) := by ring
        _ = _ := by rw [h1 true, h1 false, h4 true, h4 false]
    rw [hfactor]
    have hδ : ∀ b : Bool, (∑ y : Bool, bitPhase (b && y)) = if b = false then 2 else 0 := by
      intro b; cases b <;> simp [bitPhase]
    rw [hδ, hδ]
    have hrhs : ApplyGate U_sig (Qatlib.Foundations.PureStateMath.Ket (it ^^ ic, ic)) (x2, x5) =
        if x2 = (it ^^ ic ^^ s1) ∧ x5 = (ic ^^ s4) then
          bitPhase (s0 && x2) * bitPhase ((s0 ^^ s3) && x5)
        else 0 := by
      simp only [U_sig, ApplyGate, TensorGate, Matrix.mulVec, dotProduct,
        Qatlib.Foundations.PureStateMath.Ket, Fintype.sum_prod_type, Fintype.sum_bool,
        Matrix.kroneckerMap_apply, Matrix.mul_apply, pauliZBool, pauliXBool, Matrix.diagonal_apply]
      cases it <;> cases ic <;> cases s0 <;> cases s1 <;> cases s3 <;> cases s4 <;>
        cases x2 <;> cases x5 <;> simp [bitPhase]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hrhs]
    by_cases hx2 : x2 = (it ^^ ic ^^ s1) <;> by_cases hx5 : x5 = (ic ^^ s4)
    · subst hx2; subst hx5
      have hb1 : (s1 ^^ it ^^ (it ^^ ic ^^ s1) ^^ ic) = false := by
        cases it <;> cases ic <;> cases s1 <;> decide
      have hb4 : (s4 ^^ ic ^^ (ic ^^ s4)) = false := by
        cases ic <;> cases s4 <;> decide
      have hph : bitPhase (s0 && it) * bitPhase (s3 && ic) =
          γ * (bitPhase (s0 && (it ^^ ic ^^ s1)) * bitPhase ((s0 ^^ s3) && (ic ^^ s4))) := by
        dsimp only [γ]
        cases it <;> cases ic <;> cases s0 <;> cases s1 <;> cases s3 <;> cases s4 <;>
          simp [bitPhase]
      simp only [hb1, hb4, ite_true, and_self]
      calc
        (1 / 4 : ℂ) * ((1 / 4 : ℂ) * bitPhase (s0 && it) * bitPhase (s3 && ic) * 2 * 2)
          = (1 / 4 : ℂ) * (bitPhase (s0 && it) * bitPhase (s3 && ic)) := by ring
        _ = (1 / 4 : ℂ) * γ *
              (bitPhase (s0 && (it ^^ ic ^^ s1)) * bitPhase ((s0 ^^ s3) && (ic ^^ s4))) := by
            rw [hph]; ring
    · have hb4 : (s4 ^^ ic ^^ x5) ≠ false := by
        intro h; apply hx5
        cases ic <;> cases s4 <;> cases x5 <;> simp_all
      simp only [hx5, hb4, Bool.true_eq_false, and_false, ite_false, mul_zero]
    · have hb1 : (s1 ^^ it ^^ x2 ^^ ic) ≠ false := by
        intro h; apply hx2
        cases it <;> cases ic <;> cases s1 <;> cases x2 <;> simp_all
      simp only [hx2, hb1, Bool.true_eq_false, false_and, ite_false, mul_zero, zero_mul]
    · have hb1 : (s1 ^^ it ^^ x2 ^^ ic) ≠ false := by
        intro h; apply hx2
        cases it <;> cases ic <;> cases s1 <;> cases x2 <;> simp_all
      simp only [hx2, hb1, Bool.true_eq_false, false_and, ite_false, mul_zero, zero_mul]
  refine ⟨hmain, ?_⟩
  rw [hmain]
  have hnorm_γ : ‖γ‖ = 1 := by simp [γ]
  have hsum_norm : (∑ q : Bool × Bool,
      ‖ApplyGate U_sig (Qatlib.Foundations.PureStateMath.Ket (it ^^ ic, ic)) q‖ ^ 2) = 1 := by
    have hU_sig : U_sig ∈ Matrix.unitaryGroup (Bool × Bool) ℂ :=
      tensorGate_unitary
        ((Matrix.unitaryGroup Bool ℂ).mul_mem (pauliZBool_unitary s0) (pauliXBool_unitary s1))
        ((Matrix.unitaryGroup Bool ℂ).mul_mem (pauliZBool_unitary (s0 ^^ s3))
          (pauliXBool_unitary s4))
    exact normalized_applyGate hU_sig (normalized_ket (it ^^ ic, ic))
  have hscale : ∀ q : Bool × Bool,
      ‖(((1 / 4 : ℂ) * γ) •
          ApplyGate U_sig (Qatlib.Foundations.PureStateMath.Ket (it ^^ ic, ic))) q‖ ^ 2 =
      (1 / 16 : ℝ) * ‖ApplyGate U_sig (Qatlib.Foundations.PureStateMath.Ket (it ^^ ic, ic)) q‖ ^ 2 := by
    intro q
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, hnorm_γ, mul_one]
    rw [mul_pow]
    norm_num
  simp_rw [hscale]
  rw [← Finset.mul_sum, hsum_norm, mul_one]

/-- Exact Pauli propagation rules through `CNOT(c, t)` (with first qubit target, second qubit
control, matching `clusterCNOTb`), including the paper's displayed relation
`CNOT(c, t) σ_z^(t) = σ_z^(c) σ_z^(t) CNOT(c, t)`; see [RaussendorfBriegel2000], section (d). -/
theorem cnot_pauli_propagation :
    clusterCNOTb * TensorGate PauliZ (1 : Matrix Bool Bool ℂ) =
      TensorGate PauliZ PauliZ * clusterCNOTb ∧
    clusterCNOTb * TensorGate PauliX (1 : Matrix Bool Bool ℂ) =
      TensorGate PauliX (1 : Matrix Bool Bool ℂ) * clusterCNOTb ∧
    clusterCNOTb * TensorGate (1 : Matrix Bool Bool ℂ) PauliZ =
      TensorGate (1 : Matrix Bool Bool ℂ) PauliZ * clusterCNOTb ∧
    clusterCNOTb * TensorGate (1 : Matrix Bool Bool ℂ) PauliX =
      TensorGate PauliX PauliX * clusterCNOTb := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext ⟨x, y⟩ ⟨u, v⟩
    cases x <;> cases y <;> cases u <;> cases v <;>
      simp [Matrix.mul_apply, clusterCNOTb, clusterCNOTFlip, permMatrix, TensorGate,
        PauliX, PauliZ, Fintype.sum_prod_type]

/-- Exact Pauli propagation rules through an arbitrary `SU(2)` Euler rotation
`U_R(ξ, η, ζ) = U_x(ζ) U_z(η) U_x(ξ)`:
* `σ_z` reverses the two `x`-rotation angles `ξ, ζ` (paper's displayed formula on p. 3);
* `σ_x` reverses only the middle `z`-rotation angle `η`;
see [RaussendorfBriegel2000], section (d). -/
theorem euler_pauli_propagation (ξ η ζ : ℝ) :
    (eulerUx ζ * eulerUz η * eulerUx ξ) * pauliZChoice true =
      pauliZChoice true * (eulerUx (-ζ) * eulerUz η * eulerUx (-ξ)) ∧
    (eulerUx ζ * eulerUz η * eulerUx ξ) * pauliXChoice true =
      pauliXChoice true * (eulerUx ζ * eulerUz (-η) * eulerUx ξ) := by
  have hXz : ∀ β : ℝ, eulerUz β * pauliXChoice true = pauliXChoice true * eulerUz (-β) := by
    intro β
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, eulerUz, pauliXChoice, relabelGate, PauliX,
        permMatrix, boolEquivFin2, neg_div]
  have hZz : ∀ β : ℝ, eulerUz β * pauliZChoice true = pauliZChoice true * eulerUz β := by
    intro β
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, eulerUz, pauliZChoice, relabelGate, PauliZ,
        boolEquivFin2]
  have hXx : ∀ α : ℝ, eulerUx α * pauliXChoice true = pauliXChoice true * eulerUx α := by
    intro α
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, eulerUx, pauliXChoice, relabelGate, PauliX,
        permMatrix, boolEquivFin2]
  have hZx : ∀ α : ℝ, eulerUx α * pauliZChoice true = pauliZChoice true * eulerUx (-α) := by
    intro α
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, eulerUx, pauliZChoice, relabelGate, PauliZ,
        boolEquivFin2, neg_div]
  constructor
  · calc
      (eulerUx ζ * eulerUz η * eulerUx ξ) * pauliZChoice true
        = eulerUx ζ * eulerUz η * (eulerUx ξ * pauliZChoice true) := by simp only [Matrix.mul_assoc]
      _ = eulerUx ζ * (eulerUz η * pauliZChoice true) * eulerUx (-ξ) := by
            rw [hZx ξ]; simp only [Matrix.mul_assoc]
      _ = (eulerUx ζ * pauliZChoice true) * eulerUz η * eulerUx (-ξ) := by
            rw [hZz η]; simp only [Matrix.mul_assoc]
      _ = pauliZChoice true * (eulerUx (-ζ) * eulerUz η * eulerUx (-ξ)) := by
            rw [hZx ζ]; simp only [Matrix.mul_assoc]
  · calc
      (eulerUx ζ * eulerUz η * eulerUx ξ) * pauliXChoice true
        = eulerUx ζ * eulerUz η * (eulerUx ξ * pauliXChoice true) := by simp only [Matrix.mul_assoc]
      _ = eulerUx ζ * (eulerUz η * pauliXChoice true) * eulerUx ξ := by
            rw [hXx ξ]; simp only [Matrix.mul_assoc]
      _ = (eulerUx ζ * pauliXChoice true) * eulerUz (-η) * eulerUx ξ := by
            rw [hXz η]; simp only [Matrix.mul_assoc]
      _ = pauliXChoice true * (eulerUx ζ * eulerUz (-η) * eulerUx ξ) := by
            rw [hXx ζ]; simp only [Matrix.mul_assoc]

/-- Witness for the p. 3 prose typo (`e001`): the displayed equation on p. 3 correctly shows that
commuting `σ_z` past `U_x(ζ) U_z(η) U_x(ξ)` reverses two Euler angles (`ξ, ζ`), whereas the
subsequent prose inadvertently refers to "a spin flip `σ_x`" reversing two Euler angles. At
`(ξ, η, ζ) = (π/2, 0, 0)`, commuting `σ_x` leaves `ξ` unchanged rather than reversing its sign;
see [RaussendorfBriegel2000], p. 3, left column. -/
theorem euler_sigma_x_two_angle_flip_counterexample :
    (eulerUx 0 * eulerUz 0 * eulerUx (Real.pi / 2)) * pauliXChoice true ≠
      pauliXChoice true * (eulerUx (-0) * eulerUz 0 * eulerUx (-(Real.pi / 2))) := by
  intro heq
  have h00 := congrFun (congrFun heq 0) 0
  have h1 : eulerUx 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [eulerUx]
  have h2 : eulerUz 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [eulerUz]
  rw [neg_zero, h1, h2, Matrix.one_mul, Matrix.one_mul] at h00
  have hsin_ne : Real.sin (Real.pi / 4) ≠ 0 := by
    rw [Real.sin_pi_div_four]
    positivity
  have hsin_c : Complex.sin ((Real.pi / 2 : ℝ) / 2 : ℂ) ≠ 0 := by
    have : ((Real.pi / 2 : ℝ) / 2 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr hsin_ne
  simp only [Matrix.mul_apply, Fin.sum_univ_two, eulerUx, pauliXChoice, relabelGate, PauliX,
    permMatrix, boolEquivFin2, Matrix.reindex_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h00
  have hsimp : -Complex.I * Complex.sin ((Real.pi / 2 : ℝ) / 2 : ℂ) =
      Complex.I * Complex.sin ((Real.pi / 2 : ℝ) / 2 : ℂ) := by
    simpa [neg_div, Complex.sin_neg] using h00
  have h2sin : (2 : ℂ) * Complex.I * Complex.sin ((Real.pi / 2 : ℝ) / 2 : ℂ) = 0 := by
    linear_combination -hsimp
  have hprod : ((2 : ℂ) * Complex.I) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  exact hsin_c ((mul_eq_zero.mp h2sin).resolve_left hprod)

end QatlibQuantumCircuits.MeasureOnly00
