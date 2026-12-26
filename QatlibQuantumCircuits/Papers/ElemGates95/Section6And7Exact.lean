/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumCircuits.Papers.ElemGates95.ThreeQubit
public import QatlibQuantumCircuits.Papers.ElemGates95.Universality
public import QatlibQuantumCircuits.Papers.ElemGates95.MultiControl.Section7.GrayParity
public import Qatlib.Concepts.Circuit.Synthesis.CircuitImpl.MultiControl.BarencoSharpCount
public import Qatlib.Concepts.Linear.Spectrum.SpectralReadout.PhaseReadout.BornPerturbation

@[expose] public section

/-!
# Exact Section 6, Section 7, and Section 2/8 results for ElemGates95

This module closes the remaining exact-circuit, sharp-constant, and probability-perturbation
claims of [BarencoEtAl1995]:

* `lemma6_1_five_gate_circuit` (`c010`): explicit 5-gate two-qubit macro network (3 controlled
  `V`/`V†` gates and 2 CNOTs) implementing `∧₂(U)` on arbitrary distinct wires.
* `section6_2_diagram1_literal`, `section6_2_diagram2_literal`, `section6_2_diagram2_neg_angle`,
  and `section6_2_literal_phase_discrepancy` (`c026` & confirmed typo erratum `e001`): both §6.2
  relative-phase Toffoli diagrams under the paper's p. 8 left-to-right order and p. 9 `Ry`
  convention, plus the sign-corrected `B = Ry(-3π/4)` CZ network matching Diagram 1's `-|101⟩`
  phase table identically.
* `lemma7_2_paper` (`c013`): Lemma 7.2 for general `n ≥ 5` and `m ∈ {3, ..., ⌈n/2⌉}` on `Reg n`
  using `4 * (m - 2)` Toffoli gates (`60 * (m - 2)` elementary gates).
* `corollary7_4_proof_toffoli_count_typo` (`e002`): arithmetic witness for the p. 20 proof typo
  writing `8n - 36` instead of `8(n - 5) - 4 = 8n - 44`.
* `corollary7_6_sharp` (`c017`), `corollary7_10_sharp` (`c021`), `corollary7_12_sharp` (`c023`),
  and `section8_universality_sharp` (`c025`): sharp `48n² + O(n)`, `96n`, and `O(n³4^n)`
  elementary gate bounds directly from `BarencoSharp`.
* `section2_universality` & `classical_not_cnot_affine_obstruction` (`c027`): universality of
  `{∧₀(U)} ∪ {∧₁(σx)}` contrasted with the `F₂`-affine obstruction of classical `NOT`+`CNOT`.
* `section2_workspace_free_and_ancilla_speedup` (`c028`): workspace-free `O(m²)` vs 1-ancilla
  `O(m)` exact `∧_m(U)` synthesis.
* `section7_3_approx_probability_bound` (`c031`): `‖U - V‖ ≤ ε ⇒ |Pr_U(E) - Pr_V(E)| ≤ 2ε`.
* `section6_1_two_bit_identity` (`c032`): explicit 2-variable Boolean identity.
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section

open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Foundations.InstrumentCore.Measurement
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.MatrixAccess.KnownFrameSynth
open Qatlib.Concepts.CircuitImpl.MultiControl
open Qatlib.Concepts.CircuitImpl.MultiControl.BarencoSharpCount
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.SpectralReadout.PhaseReadout
open Qatlib.Papers.ElemGates95.QubitControl.Section4
open Qatlib.Papers.ElemGates95.QubitControl.Section5
open Qatlib.Papers.ElemGates95.BorrowedAnd.Section7
open Qatlib.Papers.ElemGates95.MultiControl.Section7
open scoped Matrix.Norms.L2Operator

namespace QatlibQuantumCircuits.ElemGates95

/-! ## Section 6.1: Lemma 6.1 five-gate two-qubit macro circuit (`c010`) -/

/-- A two-qubit macro gate on an `N`-wire register: either a CNOT `∧₁(σx)` or a singly
controlled one-qubit unitary `∧₁(W)`. -/
inductive TwoQubitCtrlGate (N : ℕ) where
  | cnot (c t : Fin N)
  | ctrl (c t : Fin N) (W : Matrix Bool Bool ℂ)

/-- Matrix semantics of a `TwoQubitCtrlGate` on `Reg N`. -/
def twoQubitCtrlMatrix {N : ℕ} : TwoQubitCtrlGate N → Matrix (Reg N) (Reg N) ℂ
  | .cnot c t => cnotGate N c t
  | .ctrl c t W =>
      fun x y =>
        if ∀ k : Fin N, k ≠ t → x k = y k then
          (if x c then W (x t) (y t) else (1 : Matrix Bool Bool ℂ) (x t) (y t))
        else 0

/-- Compile a list of two-qubit macro gates into a `Circuit (Reg N)` in left-to-right order. -/
def compileTwoQubitCtrl {N : ℕ} (gs : List (TwoQubitCtrlGate N)) : Circuit (Reg N) :=
  gs.map (fun g => Step.gate (twoQubitCtrlMatrix g))

private theorem multiWireState_ctrl {N : ℕ} (c t : Fin N) (hct : c ≠ t)
    (W : Matrix Bool Bool ℂ) (x : Reg N) (φ : QState Bool) :
    ApplyGate (twoQubitCtrlMatrix (.ctrl c t W)) (multiWireState t x φ) =
      multiWireState t x (ApplyGate (if x c then W else 1) φ) := by
  funext y
  simp only [ApplyGate, Matrix.mulVec, dotProduct, multiWireState, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, ket_apply, twoQubitCtrlMatrix]
  by_cases hxy : ∀ k : Fin N, k ≠ t → y k = x k
  · have hyc : y c = x c := hxy c hct
    have hupd : ∀ b : Bool, (∀ k : Fin N, k ≠ t → y k = Function.update x t b k) := by
      intro b k hk
      rw [Function.update_of_ne hk]
      exact hxy k hk
    have hne : Function.update x t false ≠ Function.update x t true := by
      intro h
      have := congrFun h t
      simp at this
    have hsum : (∑ z : Reg N,
        (if ∀ k : Fin N, k ≠ t → y k = z k then
          if y c then W (y t) (z t) else (1 : Matrix Bool Bool ℂ) (y t) (z t)
        else 0) *
        (φ false * (if z = Function.update x t false then 1 else 0) +
         φ true * (if z = Function.update x t true then 1 else 0))) =
        (if x c then W (y t) false else (1 : Matrix Bool Bool ℂ) (y t) false) * φ false +
        (if x c then W (y t) true else (1 : Matrix Bool Bool ℂ) (y t) true) * φ true := by
      rw [Finset.sum_eq_add (Function.update x t false) (Function.update x t true) hne]
      · rw [ite_eq_left (hupd false), ite_eq_left (hupd true)]
        simp only [hyc, hne, hne.symm, ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add]
        rw [Function.update_self, Function.update_self]
      · rintro z _ ⟨hz0, hz1⟩
        simp [hz0, hz1]
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    have hyt : y = Function.update x t (y t) := by
      funext k
      by_cases hk : k = t
      · subst hk; simp
      · rw [Function.update_of_ne hk]; exact hxy k hk
    cases hy : y t
    · have heq : y = Function.update x t false := by simpa [hy] using hyt
      rw [heq]
      simp only [ite_true, ite_false, hne, mul_one, mul_zero, add_zero, Fintype.sum_bool]
      cases hxc : x c <;> simp [add_comm]
    · have heq : y = Function.update x t true := by simpa [hy] using hyt
      rw [heq]
      simp only [ite_true, ite_false, hne.symm, mul_one, mul_zero, zero_add, Fintype.sum_bool]
      cases hxc : x c <;> simp [add_comm]
  · have hno : ∀ b : Bool, y ≠ Function.update x t b := by
      intro b h
      apply hxy
      intro k hk
      rw [h, Function.update_of_ne hk]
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

private theorem multiWireState_cnot_control {N : ℕ} (a b t : Fin N)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (x : Reg N) (φ : QState Bool) :
    ApplyGate (cnotGate N a b) (multiWireState t x φ) =
      multiWireState t (Function.update x b (x b ^^ x a)) φ := by
  have hcb : ∀ v : Bool,
      ApplyGate (cnotGate N a b) (Qatlib.Foundations.PureStateMath.Ket (Function.update x t v)) =
        Qatlib.Foundations.PureStateMath.Ket
          (Function.update (Function.update x b (x b ^^ x a)) t v) := by
    intro v
    have h1 := applyGate_cnotGate_ket (n := N) a b hab (Function.update x t v)
    rw [h1]
    congr 1
    funext k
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

/-- Lemma 6.1 of [BarencoEtAl1995] as an explicit 5-gate two-qubit macro network: for any
unitary `U ∈ U(2)` and distinct wires `c0, c1, t`, choosing unitary `V` with `V * V = U`
gives a 5-gate word (3 controlled-`V`/`V†` gates and 2 CNOTs) implementing `∧₂(U)` exactly
on every target state. -/
theorem lemma6_1_five_gate_circuit {N : ℕ} (c0 c1 t : Fin N)
    (h01 : c0 ≠ c1) (h0t : c0 ≠ t) (h1t : c1 ≠ t)
    (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    ∃ V : Matrix Bool Bool ℂ, V ∈ Matrix.unitaryGroup Bool ℂ ∧ V * V = U ∧
      let gs : List (TwoQubitCtrlGate N) :=
        [.ctrl c1 t V, .cnot c0 c1, .ctrl c1 t Vᴴ, .cnot c0 c1, .ctrl c0 t V]
      gs.length = 5 ∧
      GateCount (compileTwoQubitCtrl gs) = 5 ∧
      QueryCount (compileTwoQubitCtrl gs) = 0 ∧
      ∀ (x : Reg N) (φ : QState Bool),
        Run (1 : Matrix (Reg N) (Reg N) ℂ) (compileTwoQubitCtrl gs) (multiWireState t x φ) =
          multiWireState t x (ApplyGate (if x c0 && x c1 then U else 1) φ) := by
  obtain ⟨V, hV, hVV⟩ := noWork_unitary_square_root U hU
  have hVL : Vᴴ * V = 1 := (Matrix.mem_unitaryGroup_iff').mp hV
  have hVR : V * Vᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hV
  refine ⟨V, hV, hVV, rfl, by simp [compileTwoQubitCtrl, GateCount],
    by simp [compileTwoQubitCtrl, QueryCount], ?_⟩
  intro x φ
  simp only [compileTwoQubitCtrl, List.map_cons, List.map_nil, run_gate, run_nil]
  rw [multiWireState_ctrl c1 t h1t V x φ]
  change ApplyGate (twoQubitCtrlMatrix (.ctrl c0 t V))
      (ApplyGate (cnotGate N c0 c1)
        (ApplyGate (twoQubitCtrlMatrix (.ctrl c1 t Vᴴ))
          (ApplyGate (cnotGate N c0 c1) _))) = _
  rw [multiWireState_cnot_control c0 c1 t h01 h0t h1t x]
  rw [multiWireState_ctrl c1 t h1t Vᴴ]
  rw [multiWireState_cnot_control c0 c1 t h01 h0t h1t]
  have hrestore :
      Function.update (Function.update x c1 (x c1 ^^ x c0)) c1
        (Function.update x c1 (x c1 ^^ x c0) c1 ^^
          Function.update x c1 (x c1 ^^ x c0) c0) = x := by
    funext k
    by_cases hk : k = c1
    · subst hk; simp [h01]
    · simp [hk]
  rw [hrestore, multiWireState_ctrl c0 t h0t V]
  simp only [Function.update_self, ← applyGate_mul]
  cases hc0 : x c0 <;> cases hc1 : x c1 <;>
    simp [hVL, hVR, hVV, applyGate_one]

/-! ## Section 6.2: Both relative-phase Toffoli diagrams & confirmed erratum `e001` (`c026`) -/

/-- The literal §6.2 Diagram 1 gate list using the paper's p. 9 `paperRy (π / 4)` definition
in p. 8 left-to-right execution order. -/
def section62Diagram1Literal {N : ℕ} (a b t : Fin N) : List (ReflectionGate N) :=
  let A := paperRy (Real.pi / 4);
  [.inl (t, A), .inr (b, t), .inl (t, A), .inr (a, t),
    .inl (t, Aᴴ), .inr (b, t), .inl (t, Aᴴ)]

private theorem rotation_x_rotation_loc (θ : ℝ) :
    paperRy θ * PauliX * paperRy θ = PauliX := by
  calc
    _ = paperRy θ * (PauliX * paperRy θ * PauliX) * PauliX := by
      simp only [Matrix.mul_assoc, pauliX_mul_self, Matrix.mul_one]
    _ = PauliX := by
      rw [pauliX_mul_qubitEulerRotation, qubitEulerRotation_mul,
        add_neg_cancel, qubitEulerRotation_zero, Matrix.one_mul]

private theorem diagram1_factor_loc (θ : ℝ) (a b : Bool) :
    (paperRy θ)ᴴ * (if b then PauliX else 1) *
      (paperRy θ)ᴴ * (if a then PauliX else 1) *
      paperRy θ * (if b then PauliX else 1) * paperRy θ =
    if a && b then PauliX else if a then paperRy (-4 * θ) * PauliX else 1 := by
  rw [qubitEulerRotation_conjTranspose]
  cases a <;> cases b <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true,
    ite_true, ite_false, Matrix.mul_one]
  · rw [qubitEulerRotation_mul, qubitEulerRotation_mul, qubitEulerRotation_mul,
      show -θ + -θ + θ + θ = 0 by ring, qubitEulerRotation_zero]
  · rw [rotation_x_rotation_loc, pauliX_mul_qubitEulerRotation,
      qubitEulerRotation_mul, neg_add_cancel, qubitEulerRotation_zero]
  · have hXR : PauliX * paperRy (θ + θ) = paperRy (-(θ + θ)) * PauliX := by
      calc
        _ = (PauliX * paperRy (θ + θ) * PauliX) * PauliX := by
          rw [Matrix.mul_assoc, pauliX_mul_self, Matrix.mul_one]
        _ = _ := by rw [pauliX_mul_qubitEulerRotation]
    calc
      _ = (paperRy (-θ) * paperRy (-θ)) * PauliX * (paperRy θ * paperRy θ) := by
            simp only [Matrix.mul_assoc]
      _ = paperRy (-4 * θ) * PauliX := by
        rw [qubitEulerRotation_mul, qubitEulerRotation_mul, Matrix.mul_assoc, hXR,
          ← Matrix.mul_assoc, qubitEulerRotation_mul]
        congr 2; ring
  · rw [rotation_x_rotation_loc, pauliX_mul_self, Matrix.one_mul, rotation_x_rotation_loc]

private theorem paperRy_neg_pi_mul_X : paperRy (-Real.pi) * PauliX = -PauliZ := by
  have hcos : Complex.cos ((-(Real.pi : ℂ)) / 2) = 0 := by
    rw [neg_div, Complex.cos_neg, Complex.cos_pi_div_two]
  have hsin : Complex.sin ((-(Real.pi : ℂ)) / 2) = -1 := by
    rw [neg_div, Complex.sin_neg, Complex.sin_pi_div_two]
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply, qubitEulerRotation_apply, PauliX, PauliZ, permMatrix, hcos, hsin]

private theorem paperRy_pi_mul_Z : paperRy Real.pi * PauliZ = -PauliX := by
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply, qubitEulerRotation_apply, PauliX, PauliZ, permMatrix]

private theorem paperRy_neg_pi_mul_Z : paperRy (-Real.pi) * PauliZ = PauliX := by
  have hcos : Complex.cos ((-(Real.pi : ℂ)) / 2) = 0 := by
    rw [neg_div, Complex.cos_neg, Complex.cos_pi_div_two]
  have hsin : Complex.sin ((-(Real.pi : ℂ)) / 2) = -1 := by
    rw [neg_div, Complex.sin_neg, Complex.sin_pi_div_two]
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply, qubitEulerRotation_apply, PauliX, PauliZ, permMatrix, hcos, hsin]

private theorem pauliZ_mul_paperRy_mul_pauliZ (θ : ℝ) :
    PauliZ * paperRy θ * PauliZ = paperRy (-θ) := by
  have hcos : Complex.cos (-(θ : ℂ) / 2) = Complex.cos ((θ : ℂ) / 2) := by
    rw [neg_div, Complex.cos_neg]
  have hsin : Complex.sin (-(θ : ℂ) / 2) = -Complex.sin ((θ : ℂ) / 2) := by
    rw [neg_div, Complex.sin_neg]
  ext i j
  cases i <;> cases j <;>
    simp [Matrix.mul_apply, qubitEulerRotation_apply, PauliZ, hcos, hsin]

private theorem diagram2_factor_loc (θ : ℝ) (a b : Bool) :
    (paperRy θ)ᴴ * (if b then PauliZ else 1) *
      paperRy θ * (if a then PauliZ else 1) *
      (paperRy θ)ᴴ * (if b then PauliZ else 1) * paperRy θ =
    if a && b then paperRy (-4 * θ) * PauliZ else if a then PauliZ else 1 := by
  rw [qubitEulerRotation_conjTranspose]
  have hZR : ∀ α : ℝ, PauliZ * paperRy α = paperRy (-α) * PauliZ := by
    intro α
    calc PauliZ * paperRy α
        = (PauliZ * paperRy α * PauliZ) * PauliZ := by
            rw [Matrix.mul_assoc, pauliZ_mul_self, Matrix.mul_one]
      _ = paperRy (-α) * PauliZ := by rw [pauliZ_mul_paperRy_mul_pauliZ]
  cases a <;> cases b <;> simp only [Bool.false_and, Bool.true_and, Bool.false_eq_true,
    ite_true, ite_false, Matrix.mul_one]
  · rw [qubitEulerRotation_mul, qubitEulerRotation_mul, qubitEulerRotation_mul,
      show -θ + θ + -θ + θ = 0 by ring, qubitEulerRotation_zero]
  · rw [show paperRy (-θ) * PauliZ * paperRy θ * paperRy (-θ) * PauliZ * paperRy θ =
        paperRy (-θ) * PauliZ * (paperRy θ * paperRy (-θ)) * PauliZ * paperRy θ by
          simp only [Matrix.mul_assoc]]
    rw [qubitEulerRotation_mul, add_neg_cancel, qubitEulerRotation_zero, Matrix.mul_one]
    rw [Matrix.mul_assoc (paperRy (-θ)), pauliZ_mul_self, Matrix.mul_one,
      qubitEulerRotation_mul, neg_add_cancel, qubitEulerRotation_zero]
  · rw [show paperRy (-θ) * paperRy θ * PauliZ * paperRy (-θ) * paperRy θ =
        (paperRy (-θ) * paperRy θ) * PauliZ * (paperRy (-θ) * paperRy θ) by
          simp only [Matrix.mul_assoc]]
    rw [qubitEulerRotation_mul, neg_add_cancel, qubitEulerRotation_zero,
      Matrix.one_mul, Matrix.mul_one]
  · calc
      paperRy (-θ) * PauliZ * paperRy θ * PauliZ * paperRy (-θ) * PauliZ * paperRy θ
          = paperRy (-θ) * (PauliZ * paperRy θ) * (PauliZ * paperRy (-θ)) * (PauliZ * paperRy θ) := by
              simp only [Matrix.mul_assoc]
      _ = paperRy (-θ) * (paperRy (-θ) * PauliZ) * (paperRy θ * PauliZ) * (paperRy (-θ) * PauliZ) := by
              rw [hZR θ, hZR (-θ), neg_neg]
      _ = paperRy (-θ) * paperRy (-θ) * (PauliZ * paperRy θ) * (PauliZ * paperRy (-θ)) * PauliZ := by
              simp only [Matrix.mul_assoc]
      _ = paperRy (-θ) * paperRy (-θ) * (paperRy (-θ) * PauliZ) * (paperRy θ * PauliZ) * PauliZ := by
              rw [hZR θ, hZR (-θ), neg_neg]
      _ = paperRy (-θ) * paperRy (-θ) * paperRy (-θ) * (PauliZ * paperRy θ) * (PauliZ * PauliZ) := by
              simp only [Matrix.mul_assoc]
      _ = paperRy (-θ) * paperRy (-θ) * paperRy (-θ) * (paperRy (-θ) * PauliZ) * 1 := by
              rw [hZR θ, pauliZ_mul_self]
      _ = paperRy (-4 * θ) * PauliZ := by
              simp only [Matrix.mul_one, ← Matrix.mul_assoc, qubitEulerRotation_mul]
              congr 2; ring

/-- Section 6.2 Diagram 1 evaluated literally with `A = paperRy (π / 4)` under the paper's p. 8
left-to-right convention and p. 9 `Ry` definition: legal 7-gate circuit (4 single-qubit + 3
CNOTs) congruent to `∧₂(σx)` modulo `±1` phases, flipping the phase of `|100⟩` (not `|101⟩`). -/
theorem section6_2_diagram1_literal {N : ℕ} (a b t : Fin N)
    (hat : a ≠ t) (hbt : b ≠ t) :
    reflectionLegal (section62Diagram1Literal a b t) ∧
      (section62Diagram1Literal a b t).length = 7 ∧
      ((section62Diagram1Literal a b t).filter Sum.isLeft).length = 4 ∧
      ((section62Diagram1Literal a b t).filter Sum.isRight).length = 3 ∧
      QueryCount (reflectionCompile (section62Diagram1Literal a b t)) = 0 ∧
      GateCount (reflectionCompile (section62Diagram1Literal a b t)) = 7 ∧
      ∀ x : Reg N, Run (1 : Matrix (Reg N) (Reg N) ℂ)
        (reflectionCompile (section62Diagram1Literal a b t)) (Ket x) =
        (if x a && !x b && !x t then (-1 : ℂ) else 1) •
          Ket (Function.update x t (x t ^^ (x a && x b))) := by
  have hleg : reflectionLegal (section62Diagram1Literal a b t) := by
    intro g hg
    simp only [section62Diagram1Literal, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact qubitEulerRotation_unitary _
    · exact hbt
    · exact qubitEulerRotation_unitary _
    · exact hat
    · rw [qubitEulerRotation_conjTranspose]; exact qubitEulerRotation_unitary _
    · exact hbt
    · rw [qubitEulerRotation_conjTranspose]; exact qubitEulerRotation_unitary _
  refine ⟨hleg, rfl, rfl, rfl, queryCount_reflectionCompile _, by
      rw [gateCount_reflectionCompile]; rfl, ?_⟩
  intro x
  have hfibre : ∀ φ : QState Bool,
      Run (1 : Matrix (Reg N) (Reg N) ℂ)
        (reflectionCompile (section62Diagram1Literal a b t)) (multiWireState t x φ) =
        multiWireState t x
          (ApplyGate (if x a && x b then PauliX else if x a then -PauliZ else 1) φ) := by
    intro φ
    simp only [section62Diagram1Literal, reflectionCompile, List.map_cons, List.map_nil,
      run_gate, run_nil, reflectionGateMatrix, multiWireState_single,
      multiWireState_cnot a t hat, multiWireState_cnot b t hbt, ← applyGate_mul]
    simp only [← Matrix.mul_assoc]
    rw [diagram1_factor_loc, show -4 * (Real.pi / 4) = -Real.pi by ring, paperRy_neg_pi_mul_X]
  have h := hfibre (Ket (x t))
  rw [multiWireState_ket] at h
  rw [h]
  have hnegZ : ∀ v : Bool,
      ApplyGate (-PauliZ) (Qatlib.Foundations.PureStateMath.Ket v) =
        (if !v then (-1 : ℂ) else 1) • Qatlib.Foundations.PureStateMath.Ket v := by
    intro v; ext q; cases v <;> cases q <;>
      simp [ApplyGate, Matrix.mulVec, dotProduct, PauliZ, ket_apply]
  have hfb : ∀ v : Bool,
      multiWireState t x (Qatlib.Foundations.PureStateMath.Ket v) =
        Qatlib.Foundations.PureStateMath.Ket (Function.update x t v) := by
    intro v; funext y; cases v <;> simp [multiWireState, ket_apply]
  cases ha : x a <;> cases hb : x b <;>
    simp only [Bool.false_and, Bool.true_and, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ite_true, ite_false, applyGate_one,
      applyGate_pauliX_ket, hnegZ, multiWireState_smul, hfb,
      Bool.xor_false, Bool.xor_true, Function.update_eq_self, one_smul]

/-- The 7-gate §6.2 Diagram 2 circuit with angle `θ` (`B = paperRy θ` and three hollow-square
`CZ = ∧₁(σz)` gates), expressed as an explicit `Circuit (Reg N)` of 4 single-qubit `paperRy`
gates and 3 `∧₁(σz)` gates. -/
def section62Diagram2Circuit {N : ℕ} (a b t : Fin N) (θ : ℝ) : Circuit (Reg N) :=
  let B := paperRy θ;
  let cz := fun c => twoQubitCtrlMatrix (.ctrl c t PauliZ);
  [.gate (wireGate N t B), .gate (cz b), .gate (wireGate N t Bᴴ), .gate (cz a),
    .gate (wireGate N t B), .gate (cz b), .gate (wireGate N t Bᴴ)]

private theorem section62Diagram2_fibre {N : ℕ} (a b t : Fin N)
    (hat : a ≠ t) (hbt : b ≠ t) (θ : ℝ) (x : Reg N) (φ : QState Bool) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ) (section62Diagram2Circuit a b t θ) (multiWireState t x φ) =
      multiWireState t x
        (ApplyGate (if x a && x b then paperRy (-4 * θ) * PauliZ
          else if x a then PauliZ else 1) φ) := by
  simp only [section62Diagram2Circuit, run_gate, run_nil, multiWireState_single,
    multiWireState_ctrl a t hat, multiWireState_ctrl b t hbt, ← applyGate_mul]
  simp only [← Matrix.mul_assoc]
  rw [diagram2_factor_loc]

private theorem paperRy_neg3pi_mul_Z : paperRy (-(3 * Real.pi)) * PauliZ = -PauliX := by
  have h : paperRy (-(3 * Real.pi)) = paperRy Real.pi := by
    have harg : (-(3 * (Real.pi : ℂ)) / 2) = ((Real.pi : ℂ) / 2) - 2 * Real.pi := by ring
    have hcos : Complex.cos (-(3 * (Real.pi : ℂ)) / 2) = 0 := by
      rw [harg, Complex.cos_sub_two_pi, Complex.cos_pi_div_two]
    have hsin : Complex.sin (-(3 * (Real.pi : ℂ)) / 2) = 1 := by
      rw [harg, Complex.sin_sub_two_pi, Complex.sin_pi_div_two]
    ext i j
    cases i <;> cases j <;> simp [qubitEulerRotation_apply, hcos, hsin]
  rw [h, paperRy_pi_mul_Z]

private theorem paperRy_3pi_mul_Z : paperRy (3 * Real.pi) * PauliZ = PauliX := by
  have h : paperRy (3 * Real.pi) = paperRy (-Real.pi) := by
    have harg : (3 * (Real.pi : ℂ) / 2) = (-(Real.pi : ℂ) / 2) + 2 * Real.pi := by ring
    have hcos : Complex.cos (3 * (Real.pi : ℂ) / 2) = Complex.cos (-(Real.pi : ℂ) / 2) := by
      rw [harg, Complex.cos_add_two_pi]
    have hsin : Complex.sin (3 * (Real.pi : ℂ) / 2) = Complex.sin (-(Real.pi : ℂ) / 2) := by
      rw [harg, Complex.sin_add_two_pi]
    ext i j
    cases i <;> cases j <;> simp [qubitEulerRotation_apply, hcos, hsin]
  rw [h, paperRy_neg_pi_mul_Z]

/-- Section 6.2 Diagram 2 evaluated literally with `B = paperRy (3π / 4)` and 3 `CZ = ∧₁(σz)`
gates (7 gates, 0 queries): congruent to `∧₂(σx)` modulo `±1` phases, flipping the phases of
`|101⟩`, `|110⟩`, and `|111⟩`. -/
theorem section6_2_diagram2_literal {N : ℕ} (a b t : Fin N)
    (hat : a ≠ t) (hbt : b ≠ t) :
    GateCount (section62Diagram2Circuit a b t (3 * Real.pi / 4)) = 7 ∧
      QueryCount (section62Diagram2Circuit a b t (3 * Real.pi / 4)) = 0 ∧
      ∀ x : Reg N, Run (1 : Matrix (Reg N) (Reg N) ℂ)
        (section62Diagram2Circuit a b t (3 * Real.pi / 4)) (Ket x) =
        (if (x a && !x b && x t) || (x a && x b) then (-1 : ℂ) else 1) •
          Ket (Function.update x t (x t ^^ (x a && x b))) := by
  refine ⟨rfl, rfl, ?_⟩
  intro x
  have h := section62Diagram2_fibre a b t hat hbt (3 * Real.pi / 4) x (Ket (x t))
  rw [multiWireState_ket, show -4 * (3 * Real.pi / 4) = -(3 * Real.pi) by ring,
    paperRy_neg3pi_mul_Z] at h
  rw [h]
  have hZ : ∀ v : Bool,
      ApplyGate PauliZ (Qatlib.Foundations.PureStateMath.Ket v) =
        (if v then (-1 : ℂ) else 1) • Qatlib.Foundations.PureStateMath.Ket v := by
    intro v; ext q; cases v <;> cases q <;>
      simp [ApplyGate, Matrix.mulVec, dotProduct, PauliZ, ket_apply]
  have hnegX : ∀ v : Bool,
      ApplyGate (-PauliX) (Qatlib.Foundations.PureStateMath.Ket v) =
        (-1 : ℂ) • Qatlib.Foundations.PureStateMath.Ket (!v) := by
    intro v; ext q; cases v <;> cases q <;>
      simp [ApplyGate, Matrix.mulVec, dotProduct, PauliX, permMatrix, ket_apply]
  have hfb : ∀ v : Bool,
      multiWireState t x (Qatlib.Foundations.PureStateMath.Ket v) =
        Qatlib.Foundations.PureStateMath.Ket (Function.update x t v) := by
    intro v; funext y; cases v <;> simp [multiWireState, ket_apply]
  cases ha : x a <;> cases hb : x b <;>
    simp only [Bool.false_and, Bool.true_and, Bool.not_true, Bool.not_false,
      Bool.or_true, Bool.or_false, Bool.false_eq_true,
      ite_true, ite_false, applyGate_one, hZ, hnegX, multiWireState_smul, hfb,
      Bool.xor_false, Bool.xor_true, Function.update_eq_self, one_smul]

/-- Section 6.2 Diagram 2 with the negated angle `B = paperRy (-3π / 4)` and 3 `CZ = ∧₁(σz)`
gates (7 gates, 0 queries): matches `section6_2_relative_toffoli` (`A = paperRy (-π / 4)`)
with identical phase shifts (sign `-1` solely on `|101⟩`). -/
theorem section6_2_diagram2_neg_angle {N : ℕ} (a b t : Fin N)
    (hat : a ≠ t) (hbt : b ≠ t) :
    GateCount (section62Diagram2Circuit a b t (-(3 * Real.pi / 4))) = 7 ∧
      QueryCount (section62Diagram2Circuit a b t (-(3 * Real.pi / 4))) = 0 ∧
      ∀ x : Reg N, Run (1 : Matrix (Reg N) (Reg N) ℂ)
        (section62Diagram2Circuit a b t (-(3 * Real.pi / 4))) (Ket x) =
        (if x a && !x b && x t then (-1 : ℂ) else 1) •
          Ket (Function.update x t (x t ^^ (x a && x b))) := by
  refine ⟨rfl, rfl, ?_⟩
  intro x
  have h := section62Diagram2_fibre a b t hat hbt (-(3 * Real.pi / 4)) x (Ket (x t))
  rw [multiWireState_ket, show -4 * -(3 * Real.pi / 4) = 3 * Real.pi by ring,
    paperRy_3pi_mul_Z] at h
  rw [h]
  have hZ : ∀ v : Bool,
      ApplyGate PauliZ (Qatlib.Foundations.PureStateMath.Ket v) =
        (if v then (-1 : ℂ) else 1) • Qatlib.Foundations.PureStateMath.Ket v := by
    intro v; ext q; cases v <;> cases q <;>
      simp [ApplyGate, Matrix.mulVec, dotProduct, PauliZ, ket_apply]
  have hfb : ∀ v : Bool,
      multiWireState t x (Qatlib.Foundations.PureStateMath.Ket v) =
        Qatlib.Foundations.PureStateMath.Ket (Function.update x t v) := by
    intro v; funext y; cases v <;> simp [multiWireState, ket_apply]
  cases ha : x a <;> cases hb : x b <;>
    simp only [Bool.false_and, Bool.true_and, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ite_true, ite_false, applyGate_one, hZ,
      applyGate_pauliX_ket, multiWireState_smul, hfb,
      Bool.xor_false, Bool.xor_true, Function.update_eq_self, one_smul]

/-- Lean erratum witness for confirmed typo `e001` (§6.2, p. 16): under Barenco et al.'s own
p. 8 left-to-right gate order and p. 9 `paperRy` definition, literal Diagram 1
(`A = paperRy (π / 4)`) reverses the phase of `|100⟩` while leaving `|101⟩` with `+1`, whereas
literal Diagram 2 (`B = paperRy (3π / 4)` with `CZ`) reverses the phases of `|101⟩`, `|110⟩`,
and `|111⟩`, so the two printed diagrams do not share identical phase shifts. -/
theorem section6_2_literal_phase_discrepancy :
    let x100 : Reg 3 := ![true, false, false]
    let x101 : Reg 3 := ![true, false, true]
    let x110 : Reg 3 := ![true, true, false]
    let d1 := reflectionCompile (section62Diagram1Literal (0 : Fin 3) 1 2)
    let d2 := section62Diagram2Circuit (0 : Fin 3) 1 2 (3 * Real.pi / 4)
    Run 1 d1 (Ket x100) = (-1 : ℂ) • Ket x100 ∧
      Run 1 d1 (Ket x101) = Ket x101 ∧
      Run 1 d2 (Ket x100) = Ket x100 ∧
      Run 1 d2 (Ket x101) = (-1 : ℂ) • Ket x101 ∧
      Run 1 d2 (Ket x110) = (-1 : ℂ) • Ket (Function.update x110 2 true) ∧
      Run 1 d1 (Ket x101) ≠ Run 1 d2 (Ket x101) ∧
      Run 1 d1 (Ket x110) ≠ Run 1 d2 (Ket x110) := by
  intro x100 x101 x110 d1 d2
  have h1 := (section6_2_diagram1_literal (0 : Fin 3) 1 2 (by decide) (by decide)).2.2.2.2.2.2
  have h2 := (section6_2_diagram2_literal (0 : Fin 3) 1 2 (by decide) (by decide)).2.2
  have h1_100 : Run 1 d1 (Qatlib.Foundations.PureStateMath.Ket x100) =
      (-1 : ℂ) • Qatlib.Foundations.PureStateMath.Ket x100 := by
    have hupd : Function.update x100 2 false = x100 := by funext i; fin_cases i <;> rfl
    have := h1 x100
    simpa [d1, x100, hupd] using this
  have h1_101 : Run 1 d1 (Qatlib.Foundations.PureStateMath.Ket x101) =
      Qatlib.Foundations.PureStateMath.Ket x101 := by
    have hupd : Function.update x101 2 true = x101 := by funext i; fin_cases i <;> rfl
    have := h1 x101
    simpa [d1, x101, hupd] using this
  have h1_110 : Run 1 d1 (Qatlib.Foundations.PureStateMath.Ket x110) =
      Qatlib.Foundations.PureStateMath.Ket (Function.update x110 2 true) := by
    have := h1 x110
    simpa [d1, x110] using this
  have h2_100 : Run 1 d2 (Qatlib.Foundations.PureStateMath.Ket x100) =
      Qatlib.Foundations.PureStateMath.Ket x100 := by
    have hupd : Function.update x100 2 false = x100 := by funext i; fin_cases i <;> rfl
    have := h2 x100
    simpa [d2, x100, hupd] using this
  have h2_101 : Run 1 d2 (Qatlib.Foundations.PureStateMath.Ket x101) =
      (-1 : ℂ) • Qatlib.Foundations.PureStateMath.Ket x101 := by
    have hupd : Function.update x101 2 true = x101 := by funext i; fin_cases i <;> rfl
    have := h2 x101
    simpa [d2, x101, hupd] using this
  have h2_110 : Run 1 d2 (Qatlib.Foundations.PureStateMath.Ket x110) =
      (-1 : ℂ) • Qatlib.Foundations.PureStateMath.Ket (Function.update x110 2 true) := by
    have := h2 x110
    simpa [d2, x110] using this
  refine ⟨h1_100, h1_101, h2_100, h2_101, h2_110, ?_, ?_⟩
  · rw [h1_101, h2_101]
    intro heq
    have hval : (1 : ℂ) = -1 := by simpa [ket_self] using congrFun heq x101
    norm_num at hval
  · rw [h1_110, h2_110]
    intro heq
    have hval : (1 : ℂ) = -1 := by
      simpa [ket_self] using congrFun heq (Function.update x110 2 true)
    norm_num at hval

/-! ## Section 7.1–7.5: Exact general Lemma 7.2, Cor 7.4 typo `e002`, and sharp Cor 7.6/7.10/7.12 -/

/-- Lemma 7.2 of [BarencoEtAl1995] in the paper's exact parameter range: for every `n ≥ 5` and
`m ∈ {3, ..., ⌈n/2⌉}` (expressed as `3 ≤ m` and `m ≤ (n + 1) / 2`), an `n`-qubit network of
`4 * (m - 2)` Toffoli gates (`60 * (m - 2)` elementary gates, 0 queries) implements `∧_m(σx)`
on controls `0..m-1` and target `n - 1`, leaving all `m - 2` dirty borrowed wires restored to
their arbitrary initial values. -/
theorem lemma7_2_paper (n m : ℕ) (hn : 5 ≤ n) (hm3 : 3 ≤ m) (hm_ceil : m ≤ (n + 1) / 2) :
    let c : ℕ → Fin n := fun i => ⟨i % n, Nat.mod_lt _ (by omega)⟩
    let t : Fin n := ⟨n - 1, by omega⟩
    ∃ word : List (ToffoliCall n),
      word.length = 4 * (m - 2) ∧
      reflectionLegal (expandToffolis word) ∧
      (expandToffolis word).length = 60 * (m - 2) ∧
      QueryCount (reflectionCompile (expandToffolis word)) = 0 ∧
      GateCount (reflectionCompile (expandToffolis word)) = 60 * (m - 2) ∧
      ∀ x : Reg n,
        Run (1 : Matrix (Reg n) (Reg n) ℂ) (reflectionCompile (expandToffolis word)) (Ket x) =
          Ket (Function.update x t (x t ^^ noWorkPrefixAnd (fun i => x (c i)) m)) := by
  intro c t
  have h2m : 2 * m - 2 ≤ n - 1 := by omega
  let r : ℕ := m - 2
  have hr : 1 ≤ r := by omega
  have hrm : r + 2 = m := by omega
  let w : ℕ → Fin n := fun j => ⟨(m + j) % n, Nat.mod_lt _ (by omega)⟩
  have hcval : ∀ i < m, (c i).val = i := fun i hi => Nat.mod_eq_of_lt (by omega)
  have hwval : ∀ j < r, (w j).val = m + j := fun j hj => Nat.mod_eq_of_lt (by omega)
  have hlayout : noWorkDirtyPrefixLayout c w r := by
    refine ⟨?_, ?_, ?_⟩
    · intro i hi j hj heq
      have h1 : i < m := by change i < r + 1 at hi; omega
      have h2 : j < m := by change j < r + 1 at hj; omega
      have hv := congrArg Fin.val heq
      rw [hcval i h1, hcval j h2] at hv
      exact hv
    · intro i hi j hj heq
      have h1 : i < r := hi
      have h2 : j < r := hj
      have hv := congrArg Fin.val heq
      rw [hwval i h1, hwval j h2] at hv
      omega
    · intro i hi j hj heq
      have hv := congrArg Fin.val heq
      rw [hcval i (by omega), hwval j hj] at hv
      omega
  have hlast : ∀ j < r, c (r + 1) ≠ w j := by
    intro j hj heq
    have hv := congrArg Fin.val heq
    rw [hcval (r + 1) (by omega), hwval j hj] at hv
    omega
  have hct : ∀ i < r + 2, c i ≠ t := by
    intro i hi heq
    have hv := congrArg Fin.val heq
    rw [hcval i (by omega)] at hv
    dsimp only [t] at hv
    omega
  have hwt : ∀ j < r, w j ≠ t := by
    intro j hj heq
    have hv := congrArg Fin.val heq
    rw [hwval j hj] at hv
    dsimp only [t] at hv
    omega
  obtain ⟨word, hwlen, hleg, hexplen, hrun⟩ :=
    lemma7_2 c w t r hr hlayout hlast hct hwt
  refine ⟨word, hwlen, hleg, hexplen, queryCount_reflectionCompile _, ?_, ?_⟩
  · rw [gateCount_reflectionCompile, hexplen]
  · intro x
    simpa only [hrm] using hrun x

/-- Lean erratum witness for confirmed typo `e002` (§7.1, p. 20, proof of Corollary 7.4):
the total Toffoli count is `8 * (n - 5) = 8n - 40`, so after accounting for the 4 exact
Toffoli gates, the remaining relative-phase Toffoli gates number `8n - 44`, not `8n - 36`
as printed in the proof text (`4 + (8n - 36) = 8n - 32 ≠ 8(n - 5)`, and `4*16 + (8n - 36)*6
= 48n - 152 > 48n - 204`). -/
theorem corollary7_4_proof_toffoli_count_typo (n : ℕ) (hn : 7 ≤ n) :
    8 * (n - 5) - 4 = 8 * n - 44 ∧
      8 * (n - 5) - 4 ≠ 8 * n - 36 ∧
      4 + (8 * n - 36) ≠ 8 * (n - 5) ∧
      4 * 16 + (8 * n - 36) * 6 > 48 * n - 204 ∧
      4 * 16 + (8 * n - 44) * 6 - 4 = 48 * n - 204 := by
  omega

/-- Sharp Corollary 7.6 of [BarencoEtAl1995] (`c017`): for any `n ≥ 2` and arbitrary unitary
`U ∈ U(2)`, a legal, query-free elementary circuit on `n` wires (no workspace) implements
`∧_{n-1}(U)` with at most `48 * n^2 + 3701` gates (and `gs.length + 350 * n ≤ 48 * n^2 + 4073`
for `n ≥ 6`), matching the paper's `48 n^2 + O(n)` leading constant. -/
theorem corollary7_6_sharp {N : ℕ} (n : ℕ) (hn : 2 ≤ n) (c : ℕ → Fin N) (t : Fin N)
    (hc : Set.InjOn c (Set.Iio (n - 1))) (hct : ∀ i < n - 1, c i ≠ t)
    (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    ∃ gs : List (ReflectionGate N), reflectionLegal gs ∧
      gs.length ≤ 48 * n * n + 3701 ∧
      (6 ≤ n → gs.length + 350 * n ≤ 48 * n * n + 4073) ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) = gs.length ∧
      ∀ (x : Reg N) (φ : QState Bool),
        Run 1 (reflectionCompile gs) (multiWireState t x φ) =
          multiWireState t x
            (ApplyGate (if noWorkPrefixAnd (fun i => x (c i)) (n - 1) then U else 1) φ) := by
  have hn1 : (n - 1) + 1 = n := by omega
  by_cases h6 : 6 ≤ n
  · obtain ⟨gs, hleg, hsharp, hq, hg, hrun⟩ :=
      cor76_sharp_control_table (n - 1) (by omega) c t hc hct U hU
    rw [hn1] at hsharp
    refine ⟨gs, hleg, by omega, fun _ => hsharp, hq, hg, hrun⟩
  · obtain ⟨gs, hleg, hlen, hq, hg, hrun⟩ :=
      cor76_control_table (n - 1) c t hc hct U hU
    rw [hn1] at hlen
    refine ⟨gs, hleg, hlen, fun h => absurd h h6, hq, hg, hrun⟩

private theorem and_target_fibre {N : ℕ} (c : ℕ → Fin N) (m : ℕ) (t : Fin N)
    (hct : ∀ i < m, c i ≠ t) (gs : List (ReflectionGate N))
    (hgs : ∀ x : Reg N, Run 1 (reflectionCompile gs) (Ket x) =
      Ket (Function.update x t (x t ^^ noWorkPrefixAnd (fun i => x (c i)) m)))
    (x : Reg N) (φ : QState Bool) :
    Run (1 : Matrix (Reg N) (Reg N) ℂ) (reflectionCompile gs) (multiWireState t x φ) =
      multiWireState t x (ApplyGate
        (if noWorkPrefixAnd (fun i => x (c i)) m then PauliX else 1) φ) := by
  have he : ∀ v : Bool,
      noWorkPrefixAnd (fun i => Function.update x t v (c i)) m =
        noWorkPrefixAnd (fun i => x (c i)) m := by
    intro v
    apply Bool.eq_iff_iff.mpr
    simp only [noWorkPrefixAnd, List.all_eq_true, List.mem_range]
    exact ⟨fun hh i hi => by simpa [Function.update_of_ne (hct i hi)] using! hh i hi,
      fun hh i hi => by simpa [Function.update_of_ne (hct i hi)] using! hh i hi⟩
  have hk : ∀ v : Bool, Run (1 : Matrix (Reg N) (Reg N) ℂ) (reflectionCompile gs)
      (Ket (Function.update x t v)) =
        Ket (Function.update x t (v ^^ noWorkPrefixAnd (fun i => x (c i)) m)) := by
    intro v
    rw [hgs, Function.update_self, he, Function.update_idem]
  have hadd : ∀ ψ₁ ψ₂ : QState (Reg N),
      Run 1 (reflectionCompile gs) (ψ₁ + ψ₂) =
        Run 1 (reflectionCompile gs) ψ₁ + Run 1 (reflectionCompile gs) ψ₂ := fun ψ₁ ψ₂ => by
    simp only [run_reflectionCompile, ApplyGate, Matrix.mulVec_add]
  simp only [multiWireState, hadd, run_reflectionCompile_smul, hk]
  have hflip : ∀ b : Bool, ApplyGate PauliX φ b = φ (!b) :=
    fun b => applyGate_permMatrix Bool.not_not φ b
  cases ha : noWorkPrefixAnd (fun i => x (c i)) m <;>
    simp [applyGate_one, hflip, add_comm]

/-- Sharp Corollary 7.10 of [BarencoEtAl1995] (`c021`): for `W ∈ SU(2)` and `m = n - 2`
controls with one dirty borrowed wire `s` (restored without initialization assumptions), a
legal query-free circuit implements `∧_{n-2}(W)` in at most `96 * n - 392` elementary gates
for `n ≥ 8` (and at most `240 * n` for all `n ≥ 2`). -/
theorem corollary7_10_sharp {N : ℕ} (n : ℕ) (hn : 2 ≤ n) (c : ℕ → Fin N) (s t : Fin N)
    (hc : Set.InjOn c (Set.Iio (n - 2))) (hcs : ∀ i < n - 2, c i ≠ s)
    (hct : ∀ i < n - 2, c i ≠ t) (hst : s ≠ t)
    (W : Matrix Bool Bool ℂ) (hW : W ∈ Matrix.unitaryGroup Bool ℂ) (hdet : W.det = 1) :
    ∃ gs : List (ReflectionGate N), reflectionLegal gs ∧
      gs.length ≤ 240 * n ∧
      (8 ≤ n → gs.length ≤ 96 * n - 392) ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) = gs.length ∧
      ∀ (x : Reg N) (φ : QState Bool),
        Run 1 (reflectionCompile gs) (multiWireState t x φ) =
          multiWireState t x
            (ApplyGate (if noWorkPrefixAnd (fun i => x (c i)) (n - 2) then W else 1) φ) := by
  by_cases h8 : 8 ≤ n
  · let m := n - 3
    have hm5 : 5 ≤ m := by omega
    have hm1 : m + 1 = n - 2 := by omega
    let p := knownQubitAnglesOfUnitary W
    have hp : knownQubitUnitary p = W := (knownQubitEuler_explicit_angles_cover_unitaries W hW).1
    have hd : p.delta = 0 := by simp [p, knownQubitAnglesOfUnitary, hdet, Complex.arg_one]
    let A := knownQubitUnitary (knownControlA p)
    let B := knownQubitUnitary (knownControlB p)
    let C := knownQubitUnitary (knownControlC p)
    have hABC : A * B * C = 1 := (knownQubitControl_ABC_phase_factorization p).1
    have hAXBXC : A * PauliX * B * PauliX * C = W := by
      have h := (knownQubitControl_ABC_phase_factorization p).2.1
      simpa only [hd, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul, hp] using! h
    have hcm : Set.InjOn c (Set.Iio m) := fun i hi j hj he =>
      hc (show i < n - 2 by change i < m at hi; omega)
        (show j < n - 2 by change j < m at hj; omega) he
    have hcs' : ∀ i < m, c i ≠ s := fun i hi => hcs i (by omega)
    have hct' : ∀ i < m, c i ≠ t := fun i hi => hct i (by omega)
    have hlast : c m ≠ t := hct m (by omega)
    let xs := cor74Word m c s t
    have hxs : reflectionLegal xs := cor74Word_legal m c s t hm5 hcm hcs' hct' hst
    have hxlen : xs.length = 48 * m - 109 := cor74Word_length m c s t hm5
    have hx := cor74Word_semantics m c s t hm5 hcm hcs' hct' hst
    let pa := knownQubitAnglesOfUnitary A
    let pb := knownQubitAnglesOfUnitary B
    let pc := knownQubitAnglesOfUnitary C
    have hpa : knownQubitUnitary pa = A :=
      (knownQubitEuler_explicit_angles_cover_unitaries A (knownQubitUnitary_unitary _)).1
    have hpb : knownQubitUnitary pb = B :=
      (knownQubitEuler_explicit_angles_cover_unitaries B (knownQubitUnitary_unitary _)).1
    have hpc : knownQubitUnitary pc = C :=
      (knownQubitEuler_explicit_angles_cover_unitaries C (knownQubitUnitary_unitary _)).1
    let as := multiKnownPairSteps (c m) t pa
    let bs := multiKnownPairSteps (c m) t pb
    let cs := multiKnownPairSteps (c m) t pc
    refine ⟨cs ++ xs ++ bs ++ xs ++ as, ?_, ?_, ?_,
      queryCount_reflectionCompile _, gateCount_reflectionCompile _, ?_⟩
    · simp only [reflectionLegal_append]
      exact ⟨⟨⟨⟨multiKnownPairSteps_legal _ _ hlast pc, hxs⟩,
        multiKnownPairSteps_legal _ _ hlast pb⟩, hxs⟩,
        multiKnownPairSteps_legal _ _ hlast pa⟩
    · simp only [List.length_append, hxlen]
      have ha : as.length = 6 := rfl
      have hb : bs.length = 6 := rfl
      have hcc : cs.length = 6 := rfl
      omega
    · intro _
      simp only [List.length_append, hxlen]
      have ha : as.length = 6 := rfl
      have hb : bs.length = 6 := rfl
      have hcc : cs.length = 6 := rfl
      omega
    · intro x φ
      rw [← hm1]
      simp only [reflectionCompile_append, run_append]
      rw [multiKnownPairSteps_action (c m) t hlast pc, hpc,
        and_target_fibre c m t hct' xs hx,
        multiKnownPairSteps_action (c m) t hlast pb, hpb,
        and_target_fibre c m t hct' xs hx,
        multiKnownPairSteps_action (c m) t hlast pa, hpa, noWorkPrefixAnd_succ]
      cases ha : noWorkPrefixAnd (fun i => x (c i)) m <;> cases hb : x (c m) <;>
        simp only [Bool.false_and, Bool.true_and, ite_true, ite_false,
          Bool.false_eq_true, applyGate_one, ← applyGate_mul, Matrix.one_mul]
      · rw [← Matrix.mul_assoc, hABC, applyGate_one]
      · rw [pauliX_mul_self, applyGate_one]
      · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hAXBXC]
  · obtain ⟨gs, hleg, hlen, hq, hg, hrun⟩ :=
      corollary7_10 N (n - 2) c s t hc hcs hct hst W hW hdet
    refine ⟨gs, hleg, by omega, fun h => absurd h h8, hq, hg, hrun⟩

/-- Sharp Corollary 7.12 of [BarencoEtAl1995] (`c023`): for any unitary `U ∈ U(2)` and `n ≥ 3`
with `n - 2` controls, target `t`, and one zero-initialized ancilla `s` (restored to `false`),
a legal query-free circuit implements `∧_{n-2}(U)` in at most `96 * n - 402` elementary gates
for `n ≥ 7` (and at most `240 * n + 14` for all `n ≥ 3`). -/
theorem corollary7_12_sharp {N : ℕ} (n : ℕ) (hn : 3 ≤ n) (c : ℕ → Fin N) (s t : Fin N)
    (hc : Set.InjOn c (Set.Iio (n - 2))) (hcs : ∀ i < n - 2, c i ≠ s)
    (hct : ∀ i < n - 2, c i ≠ t) (hst : s ≠ t)
    (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    ∃ gs : List (ReflectionGate N), reflectionLegal gs ∧
      gs.length ≤ 240 * n + 14 ∧
      (7 ≤ n → gs.length ≤ 96 * n - 402) ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) = gs.length ∧
      ∀ (x : Reg N), x s = false → ∀ φ : QState Bool,
        Run 1 (reflectionCompile gs) (multiWireState t x φ) =
          multiWireState t x
            (ApplyGate (if noWorkPrefixAnd (fun i => x (c i)) (n - 2) then U else 1) φ) := by
  let p := knownQubitAnglesOfUnitary U
  have hp : knownQubitUnitary p = U := (knownQubitEuler_explicit_angles_cover_unitaries U hU).1
  let bs := multiKnownPairSteps s t p
  have hbs : reflectionLegal bs := multiKnownPairSteps_legal s t hst p
  have hblen : bs.length = 6 := rfl
  have hwrap : ∀ (as : List (ReflectionGate N)), reflectionLegal as →
      (∀ x : Reg N, Run 1 (reflectionCompile as) (Ket x) =
        Ket (Function.update x s (x s ^^ noWorkPrefixAnd (fun i => x (c i)) (n - 2)))) →
      reflectionLegal (as ++ bs ++ as) ∧
      (as ++ bs ++ as).length = 2 * as.length + 6 ∧
      ∀ (x : Reg N), x s = false → ∀ φ : QState Bool,
        Run 1 (reflectionCompile (as ++ bs ++ as)) (multiWireState t x φ) =
          multiWireState t x
            (ApplyGate (if noWorkPrefixAnd (fun i => x (c i)) (n - 2) then U else 1) φ) := by
    intro as has ha
    refine ⟨by simp only [reflectionLegal_append]; exact ⟨⟨has, hbs⟩, has⟩,
      by simp only [List.length_append, hblen]; omega, ?_⟩
    intro x hxs φ
    let a := noWorkPrefixAnd (fun i => x (c i)) (n - 2)
    let q := Function.update x s (x s ^^ a)
    have hPrefix : ∀ v : Bool,
        noWorkPrefixAnd (fun i => Function.update x s v (c i)) (n - 2) = a := by
      intro v
      apply Bool.eq_iff_iff.mpr
      simp only [a, noWorkPrefixAnd, List.all_eq_true, List.mem_range]
      exact ⟨fun hh i hi => by simpa [Function.update_of_ne (hcs i hi)] using! hh i hi,
        fun hh i hi => by simpa [Function.update_of_ne (hcs i hi)] using! hh i hi⟩
    have hq : q s = a := by simp [q, hxs]
    have hA : noWorkPrefixAnd (fun i => q (c i)) (n - 2) = a := by
      simpa only [q] using hPrefix (x s ^^ a)
    have hrestore : Function.update q s (q s ^^ noWorkPrefixAnd (fun i => q (c i)) (n - 2)) = x := by
      rw [hA, hq]; simp only [Bool.xor_self]; dsimp only [q]
      rw [Function.update_idem, ← hxs, Function.update_eq_self]
    simp only [reflectionCompile_append, run_append]
    rw [noWork_and_table_wireState c (n - 2) s t hst hct as ha,
      multiKnownPairSteps_action s t hst p]
    change Run 1 (reflectionCompile as)
      (multiWireState t q (ApplyGate (if q s then knownQubitUnitary p else 1) φ)) = _
    rw [noWork_and_table_wireState c (n - 2) s t hst hct as ha, hrestore, hq, hp]
  by_cases h7 : 7 ≤ n
  · have hm5 : 5 ≤ n - 2 := by omega
    let as := cor74Word (n - 2) c t s
    obtain ⟨hleg, hlen, hrun⟩ :=
      hwrap as (cor74Word_legal (n - 2) c t s hm5 hc hct hcs hst.symm)
        (cor74Word_semantics (n - 2) c t s hm5 hc hct hcs hst.symm)
    have haslen : as.length = 48 * (n - 2) - 109 := cor74Word_length (n - 2) c t s hm5
    refine ⟨as ++ bs ++ as, hleg, by omega, fun _ => by omega,
      queryCount_reflectionCompile _, gateCount_reflectionCompile _, hrun⟩
  · obtain ⟨as, has, haslen, ha⟩ :=
      noWork_single_dirty_and_table c t s (n - 2) hc hct hcs hst.symm
    obtain ⟨hleg, hlen, hrun⟩ := hwrap as has ha
    refine ⟨as ++ bs ++ as, hleg, by omega, fun h => absurd h h7,
      queryCount_reflectionCompile _, gateCount_reflectionCompile _, hrun⟩

/-- Sharp Section 8 universality bound (`c025`): exact synthesis of any `n`-qubit unitary
(`n ≥ 1`) on `n` wires without workspace using at most
`2^(n-1) * (2^n + 1) * ((2*n - 1) * (48*n^2 + 2*n + 3699))` elementary gates. -/
theorem section8_universality_sharp (n : ℕ) (hn : 1 ≤ n)
    (U : Matrix (Reg n) (Reg n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Reg n) ℂ) :
    ∃ gs : List (ReflectionGate n), reflectionLegal gs ∧
      gs.length ≤ 2 ^ (n - 1) * (2 ^ n + 1) * ((2 * n - 1) * (48 * n * n + 2 * n + 3699)) ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      GateCount (reflectionCompile gs) = gs.length ∧
      ∀ ψ : QState (Reg n), Run 1 (reflectionCompile gs) ψ = U *ᵥ ψ :=
  cor76_section8_gray_universality n hn U hU

/-! ## Section 2: Universality, classical contrast (`c027`), and workspace speedup (`c028`) -/

/-- Classical reversible primitives generated by 1-bit `NOT` (`∧₀(σx)`) and 2-bit `CNOT`
(`∧₁(σx)`). -/
inductive ClassicalLinearGate (n : ℕ) where
  | not (w : Fin n)
  | cnot (c t : Fin n)

/-- Action of a single classical linear gate on `Reg n`. -/
def classicalLinearEval {n : ℕ} : ClassicalLinearGate n → Reg n → Reg n
  | .not w, x => Function.update x w (!x w)
  | .cnot c t, x => Function.update x t (x t ^^ x c)

/-- Action of a finite list of classical `NOT` and `CNOT` gates. -/
def classicalLinearWordEval {n : ℕ} : List (ClassicalLinearGate n) → Reg n → Reg n
  | [], x => x
  | g :: gs, x => classicalLinearWordEval gs (classicalLinearEval g x)

/-- Abstract and Section 2 universality (`c027`): every `n`-qubit unitary `U ∈ U(2^n)` is
exactly realized by a finite legal circuit of one-qubit `∧₀(U)` and two-qubit `CNOT` gates. -/
theorem section2_universality (n : ℕ) (hn : 1 ≤ n)
    (U : Matrix (Reg n) (Reg n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Reg n) ℂ) :
    ∃ gs : List (ReflectionGate n), reflectionLegal gs ∧
      QueryCount (reflectionCompile gs) = 0 ∧
      ∀ ψ : QState (Reg n), Run 1 (reflectionCompile gs) ψ = U *ᵥ ψ := by
  obtain ⟨gs, hleg, _, hq, _, hrun⟩ := section8_universality_sharp n hn U hU
  exact ⟨gs, hleg, hq, hrun⟩

private theorem bool_xor_triple (a b c : Bool) : (!(a ^^ b ^^ c)) = (!a ^^ !b ^^ !c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_xor_distrib_triple (a₁ a₂ a₃ b₁ b₂ b₃ : Bool) :
    ((a₁ ^^ a₂ ^^ a₃) ^^ (b₁ ^^ b₂ ^^ b₃)) = ((a₁ ^^ b₁) ^^ (a₂ ^^ b₂) ^^ (a₃ ^^ b₃)) := by
  cases a₁ <;> cases a₂ <;> cases a₃ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> rfl

/-- Section 2 classical contrast (`c027`, p. 7): every finite composition of classical `NOT` and
`CNOT` gates is `F₂`-affine (`f (x ⊕ y ⊕ z) = f x ⊕ f y ⊕ f z`), so for `n ≥ 3` no finite
circuit of classical `NOT` and `CNOT` gates can implement the classical 3-bit Toffoli gate. -/
theorem classical_not_cnot_affine_obstruction (n : ℕ) (hn : 3 ≤ n) :
    (∀ (gs : List (ClassicalLinearGate n)) (x y z : Reg n) (i : Fin n),
      classicalLinearWordEval gs (fun k => x k ^^ y k ^^ z k) i =
        (classicalLinearWordEval gs x i ^^ classicalLinearWordEval gs y i ^^
          classicalLinearWordEval gs z i)) ∧
    ¬ ∃ gs : List (ClassicalLinearGate n), ∀ x : Reg n,
        classicalLinearWordEval gs x =
          Function.update x ⟨2, by omega⟩
            (x ⟨2, by omega⟩ ^^ (x ⟨0, by omega⟩ && x ⟨1, by omega⟩)) := by
  have hstep : ∀ (g : ClassicalLinearGate n) (x y z : Reg n),
      classicalLinearEval g (fun k => x k ^^ y k ^^ z k) =
        fun k => classicalLinearEval g x k ^^ classicalLinearEval g y k ^^
          classicalLinearEval g z k := by
    intro g x y z
    funext k
    cases g with
    | not w =>
      simp only [classicalLinearEval]
      by_cases hk : k = w
      · subst hk; simp only [Function.update_self]; exact bool_xor_triple _ _ _
      · simp [hk]
    | cnot c t =>
      simp only [classicalLinearEval]
      by_cases hk : k = t
      · subst hk; simp only [Function.update_self]; exact bool_xor_distrib_triple _ _ _ _ _ _
      · simp [hk]
  have haff : ∀ (gs : List (ClassicalLinearGate n)) (x y z : Reg n) (i : Fin n),
      classicalLinearWordEval gs (fun k => x k ^^ y k ^^ z k) i =
        (classicalLinearWordEval gs x i ^^ classicalLinearWordEval gs y i ^^
          classicalLinearWordEval gs z i) := by
    intro gs
    induction gs with
    | nil => intro x y z i; rfl
    | cons g gs ih =>
      intro x y z i
      simp only [classicalLinearWordEval, hstep]
      exact ih (classicalLinearEval g x) (classicalLinearEval g y) (classicalLinearEval g z) i
  refine ⟨haff, ?_⟩
  rintro ⟨gs, hgs⟩
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let x : Reg n := fun k => decide (k = i0)
  let y : Reg n := fun k => decide (k = i1)
  let z : Reg n := fun _ => false
  have h01 : i0 ≠ i1 := fun h => by have := congrArg Fin.val h; simp [i0, i1] at this
  have h02 : i0 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i0, i2] at this
  have h12 : i1 ≠ i2 := fun h => by have := congrArg Fin.val h; simp [i1, i2] at this
  have hgs' : ∀ w : Reg n, classicalLinearWordEval gs w i2 = (w i2 ^^ (w i0 && w i1)) := by
    intro w
    have := congrFun (hgs w) i2
    simpa only [i0, i1, i2, Function.update_self] using this
  have h1 := haff gs x y z i2
  rw [hgs', hgs', hgs', hgs'] at h1
  simp [x, y, z, h01, h01.symm, h02.symm, h12.symm] at h1

/-- Section 2 workspace-free polynomial `∧_m(U)` and single-ancilla `O(m²) → O(m)` reduction
(`c028`): for every `m ≥ 1` and unitary `U ∈ U(2)`:
1. Without any workspace (`m + 1` wires), `∧_m(U)` is exactly realized in at most
   `48 * (m + 1)^2 + 3701` elementary gates;
2. With one zero-initialized ancilla wire (`m + 2` wires, restored to `false`), `∧_m(U)` is
   exactly realized in at most `240 * (m + 2) + 14` gates (and `≤ 96 * (m + 2) - 402` for
   `m ≥ 5`). -/
theorem section2_workspace_free_and_ancilla_speedup (m : ℕ) (hm : 1 ≤ m)
    (U : Matrix Bool Bool ℂ) (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    (let c : ℕ → Fin (m + 1) := fun i => ⟨i % (m + 1), Nat.mod_lt _ (by omega)⟩
     let t : Fin (m + 1) := ⟨m, by omega⟩
     ∃ gs : List (ReflectionGate (m + 1)), reflectionLegal gs ∧
       gs.length ≤ 48 * (m + 1) * (m + 1) + 3701 ∧
       QueryCount (reflectionCompile gs) = 0 ∧
       GateCount (reflectionCompile gs) = gs.length ∧
       ∀ (x : Reg (m + 1)) (φ : QState Bool),
         Run 1 (reflectionCompile gs) (multiWireState t x φ) =
           multiWireState t x
             (ApplyGate (if noWorkPrefixAnd (fun i => x (c i)) m then U else 1) φ)) ∧
    (let c : ℕ → Fin (m + 2) := fun i => ⟨i % (m + 2), Nat.mod_lt _ (by omega)⟩
     let s : Fin (m + 2) := ⟨m, by omega⟩
     let t : Fin (m + 2) := ⟨m + 1, by omega⟩
     ∃ gs : List (ReflectionGate (m + 2)), reflectionLegal gs ∧
       gs.length ≤ 240 * (m + 2) + 14 ∧
       (5 ≤ m → gs.length ≤ 96 * (m + 2) - 402) ∧
       QueryCount (reflectionCompile gs) = 0 ∧
       GateCount (reflectionCompile gs) = gs.length ∧
       ∀ (x : Reg (m + 2)), x s = false → ∀ φ : QState Bool,
         Run 1 (reflectionCompile gs) (multiWireState t x φ) =
           multiWireState t x
             (ApplyGate (if noWorkPrefixAnd (fun i => x (c i)) m then U else 1) φ)) := by
  constructor
  · intro c t
    have hc : Set.InjOn c (Set.Iio ((m + 1) - 1)) := by
      intro i hi j hj he
      have hv := congrArg Fin.val he
      have h1 : i < m := hi; have h2 : j < m := hj
      simp only [c, Nat.mod_eq_of_lt (show i < m + 1 by omega),
        Nat.mod_eq_of_lt (show j < m + 1 by omega)] at hv
      exact hv
    have hct : ∀ i < (m + 1) - 1, c i ≠ t := by
      intro i hi he
      have hv := congrArg Fin.val he
      simp only [c, t, Nat.mod_eq_of_lt (show i < m + 1 by omega)] at hv
      omega
    obtain ⟨gs, hleg, hlen, _, hq, hg, hrun⟩ :=
      corollary7_6_sharp (m + 1) (by omega) c t hc hct U hU
    exact ⟨gs, hleg, hlen, hq, hg, by simpa using hrun⟩
  · intro c s t
    have hc : Set.InjOn c (Set.Iio ((m + 2) - 2)) := by
      intro i hi j hj he
      have hv := congrArg Fin.val he
      have h1 : i < m := hi; have h2 : j < m := hj
      simp only [c, Nat.mod_eq_of_lt (show i < m + 2 by omega),
        Nat.mod_eq_of_lt (show j < m + 2 by omega)] at hv
      exact hv
    have hcs : ∀ i < (m + 2) - 2, c i ≠ s := by
      intro i hi he
      have hv := congrArg Fin.val he
      simp only [c, s, Nat.mod_eq_of_lt (show i < m + 2 by omega)] at hv
      omega
    have hct : ∀ i < (m + 2) - 2, c i ≠ t := by
      intro i hi he
      have hv := congrArg Fin.val he
      simp only [c, t, Nat.mod_eq_of_lt (show i < m + 2 by omega)] at hv
      omega
    have hst : s ≠ t := by intro he; have := congrArg Fin.val he; simp [s, t] at this
    obtain ⟨gs, hleg, hlen, hsharp, hq, hg, hrun⟩ :=
      corollary7_12_sharp (m + 2) (by omega) c s t hc hcs hct hst U hU
    exact ⟨gs, hleg, hlen, fun h => hsharp (by omega), hq, hg, by simpa using hrun⟩

/-! ## Section 7.3 (`c031`) and Section 6.1 (`c032`) -/

/-- Section 7.3 of [BarencoEtAl1995] (`c031`, pp. 22–23): if two unitary network operators
`U, V ∈ U(2^n)` satisfy `‖U - V‖ ≤ ε` in the operator norm induced by the Euclidean vector
norm, then on any normalized input state `ψ` and any measurement event `S`, the outcome
probabilities differ by at most `2 * ε`. -/
theorem section7_3_approx_probability_bound {I : Type*} [Fintype I] [DecidableEq I]
    (U V : Matrix I I ℂ) (hU : U ∈ Matrix.unitaryGroup I ℂ) (hV : V ∈ Matrix.unitaryGroup I ℂ)
    (ε : ℝ) (hUV : ‖U - V‖ ≤ ε) (ψ : QState I) (hψ : Normalized ψ) (S : Finset I) :
    |MeasureProb (ApplyGate U ψ) S - MeasureProb (ApplyGate V ψ) S| ≤ 2 * ε := by
  have hprob := measureProb_sub_le_two_mul_l2 (ApplyGate U ψ) (ApplyGate V ψ) S
    (normalized_applyGate hU hψ) (normalized_applyGate hV hψ)
  have hsub : ApplyGate U ψ - ApplyGate V ψ = ApplyGate (U - V) ψ := by
    funext i
    simp only [ApplyGate, Matrix.mulVec, dotProduct, Pi.sub_apply, Matrix.sub_apply]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => (sub_mul _ _ _).symm
  have hnorm : ‖toEuclidean_fromVec (ApplyGate U ψ - ApplyGate V ψ)‖ ≤ ε := by
    rw [hsub, ← toEuclideanCLM_applyGate]
    let f := (Matrix.toEuclideanCLM (𝕜 := ℂ) :
      Matrix I I ℂ ≃⋆ₐ[ℂ] (EuclideanSpace ℂ I →L[ℂ] EuclideanSpace ℂ I)) (U - V)
    calc ‖f (toEuclidean_fromVec ψ)‖
        ≤ ‖f‖ * ‖toEuclidean_fromVec ψ‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖U - V‖ * 1 := by
          rw [(normalized_iff_norm_toEuclidean_fromVec ψ).mp hψ, Matrix.l2_opNorm_def]
          rfl
      _ ≤ ε := by linarith
  linarith

/-- Section 6.1 two-bit Boolean identity (`c032`, p. 15): for ordinary arithmetic on
`x₁, x₂ ∈ {0, 1}`, `x₁ + x₂ - (x₁ ⊕ x₂) = 2 * (x₁ ∧ x₂)`. -/
theorem section6_1_two_bit_identity (x₁ x₂ : Bool) :
    ((if x₁ then (1 : ℚ) else 0) + (if x₂ then 1 else 0) -
      (if x₁ ^^ x₂ then 1 else 0)) = 2 * (if x₁ && x₂ then 1 else 0) := by
  cases x₁ <;> cases x₂ <;> norm_num

end QatlibQuantumCircuits.ElemGates95
