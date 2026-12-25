module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Qatlib.Concepts.Circuit.Gates.GateVocabulary.FiniteGateDescription
public import Qatlib.Concepts.Circuit.Words.CircuitLang.QueryWords
public import Qatlib.Foundations.Circuit.Words.QueryWordCore.Circuit
public import Qatlib.Foundations.Information.States.PureStateMath.Qubit
public import QatlibQuantumCircuits.Papers.CliffordCoeff18.CliffordCoefficient

/-!
# Two-Ancilla Controlled Two-Level Reduction and Classical Synthesis Runtime

Kliuchnikov, Maslov, and Mosca, arXiv:1212.0822v2, §§2.1–2.3 (pp. 2–4).
-/

@[expose] public section

section C012

/-!
# Two clean ancillae suffice for the controlled preparation

Kliuchnikov, Maslov and Mosca, arXiv:1212.0822v2, p. 2 §2 (`p2-13`), p. 3 (`p3-1`),
and p. 4 §2.3 (`p4-2`). General controlization via [9] would add a third ancilla
initialized to `|0⟩` and returned unchanged. Instead, the circuit `C` from
[8] Lemma 20 is viewed as a sequence of two-level unitaries with blocks `iX`,
`T^(-m)(iH)T^m`, and `W`. Controlling such a two-level unitary gives again a
two-level unitary of the same block type on the three-qubit register (one data
wire and two ancilla wires), and the cited [8] Lemma 24 implements each of them
with no extra ancillae. Composing these implementations yields a Clifford+T
circuit on the same three wires realizing controlled `C`, so at most two ancillae,
both initialized to `|0⟩`, are used.
-/


open Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitLang.QueryWords

namespace QatlibQuantumCircuits.AncillaCT12.TwoAncilla

/-- The `iX` two-level block: off-diagonal entries `i` and diagonal entries `0`. -/
noncomputable def iXBlock : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a = b then 0 else Complex.I

/-- The phase power `T^m` with `T = Rz (π/4)` (the Clifford+T convention of `c011`). -/
noncomputable def tPower (m : ℤ) : Matrix Bool Bool ℂ :=
  Rz ((m : ℝ) * (Real.pi / 4))

/-- The two-level block `T^(-m) (iH) T^m` with `iH = Complex.I • Hadamard`. -/
noncomputable def tConjBlock (m : ℤ) : Matrix Bool Bool ℂ :=
  tPower (-m) * (Complex.I • Hadamard) * tPower m

/-- The three two-level block types listed in `p4-2`; `W` is the block defined in [8]. -/
def IsGSBlock (W : Matrix Bool Bool ℂ) (B : Matrix Bool Bool ℂ) : Prop :=
  B = iXBlock ∨ (∃ m : ℤ, B = tConjBlock m) ∨ B = W

/-- The unitary block matrix on basis indices `{r, s}` with `2 × 2` block `B`, identity elsewhere. -/
noncomputable def blockMatrix {I : Type*} [DecidableEq I]
    (r s : I) (B : Matrix Bool Bool ℂ) : Matrix I I ℂ :=
  Matrix.of fun x y =>
    if x = r then
      (if y = r then B false false
        else if y = s then B false true else 0)
    else if x = s then
      (if y = r then B true false
        else if y = s then B true true else 0)
    else if y = r ∨ y = s then 0
    else if x = y then (1 : ℂ) else 0

/-- Two-level unitaries of the [8] Lemma 20 types (`iX`, `T^(-m)(iH)T^m`, `W`). -/
def IsGSTwoLevel {I : Type*} [Fintype I] [DecidableEq I]
    (W : Matrix Bool Bool ℂ) (U : Matrix I I ℂ) : Prop :=
  ∃ (r s : I) (B : Matrix Bool Bool ℂ), r ≠ s ∧ IsGSBlock W B ∧
    U = blockMatrix r s B ∧ U ∈ Matrix.unitaryGroup I ℂ

/-- Controlled `U` on wire `0` (control) plus `n` target qubits (wires `j.succ`):
identity on the control-`false` branch and `U` on the target qubits on the control-`true` branch. -/
noncomputable def controlMatrix {n : ℕ}
    (U : Matrix (Reg n) (Reg n) ℂ) : Matrix (Reg (n + 1)) (Reg (n + 1)) ℂ :=
  Matrix.of fun p q =>
    if p 0 = true then
      (if q 0 = true then U (fun j => p j.succ) (fun j => q j.succ) else 0)
    else
      (if q 0 = true then 0
        else (1 : Matrix (Reg n) (Reg n) ℂ) (fun j => p j.succ) (fun j => q j.succ))

/-- Single-qubit matrix `G` placed on wire `w` of an `n`-wire register. -/
noncomputable def placeSingle {n : ℕ} (w : Fin n) (G : Matrix Bool Bool ℂ) :
    Matrix (Reg n) (Reg n) ℂ :=
  Matrix.of fun x y => if (∀ j : Fin n, j ≠ w → x j = y j) then G (x w) (y w) else 0

/-- Clifford+T instructions `H`, `T = Rz(π/4)`, and CNOT with distinct control and target. -/
inductive CTGate (n : ℕ) where
  | h (w : Fin n)
  | t (w : Fin n)
  | cnot (c t : Fin n) (hc : c ≠ t)

/-- Matrix of a Clifford+T instruction on an `n`-wire register. -/
noncomputable def gateMat {n : ℕ} (g : CTGate n) : Matrix (Reg n) (Reg n) ℂ :=
  match g with
  | .h w => placeSingle w Hadamard
  | .t w => placeSingle w (Rz (Real.pi / 4))
  | .cnot c t _ => permMatrix (fun x => Function.update x t (x t ^^ x c))

/-- A query-free circuit word on `Reg n` compiled from Clifford+T instructions. -/
def IsCTWord {n : ℕ} (w : Circuit (Reg n)) : Prop :=
  ∃ gs : List (CTGate n), w = gs.map (fun g => Step.gate (gateMat g))

/-- Cited interface of [8] Lemma 24 as used in `p4-2`: every two-level unitary on the
three-qubit register with block of type `iX`, `T^(-m)(iH)T^m`, or `W` is implemented
exactly by a unitary, query-free Clifford+T circuit on those same three wires,
using no extra ancilla wire. -/
def Lemma24Interface (W : Matrix Bool Bool ℂ) : Prop :=
  ∀ U : Matrix (Reg 3) (Reg 3) ℂ, IsGSTwoLevel W U →
    ∃ w : Circuit (Reg 3),
      IsCTWord w ∧ IsUnitaryCircuit w ∧ QueryCount w = 0 ∧ Denote 1 w = U

/-- Ancilla-reduction claim `c012` (`p2-13`, `p3-1`, `p4-2`). Given the cited
Lemma 24 interface on three-qubit two-level unitaries of the listed types, any
normalized two-qubit state `v` with denominator `2^k` ring entries that is prepared
from `|00⟩` by a sequence `us` of two-level unitaries of those types of length `O(k)`
also has its controlled version (controlled on wire `0` of `Reg 3`, acting on the
two ancilla wires `1, 2`) implemented exactly by a unitary, query-free Clifford+T
word `w` on the same three wires. Hence controlled `C` needs no third ancilla and
only two ancillae initialized to `|00⟩` are used. -/
def Candidate : Prop :=
  ∀ (W : Matrix Bool Bool ℂ),
    W ∈ Matrix.unitaryGroup Bool ℂ →
    (∀ a b, W a b ∈ QatlibQuantumCircuits.CliffordCoeff18.coefficientRing) →
    Lemma24Interface W →
    ∀ (k : ℕ) (v : QState (Reg 2)),
      Normalized v →
      (∀ i, (2 : ℂ) ^ k * v i ∈ QatlibQuantumCircuits.CliffordCoeff18.coefficientRing) →
      ∀ (us : List (Matrix (Reg 2) (Reg 2) ℂ)),
        (∀ u ∈ us, IsGSTwoLevel W u) →
        (∃ L N : ℕ, us.length ≤ L * k + N) →
        Run 1 (us.map (fun u => Step.gate u)) (Ket (ZeroStr 2)) = v →
        ∃ w : Circuit (Reg 3),
          IsCTWord w ∧ IsUnitaryCircuit w ∧ QueryCount w = 0 ∧
            Denote 1 w = controlMatrix (Denote 1 (us.map (fun u => Step.gate u)))

end QatlibQuantumCircuits.AncillaCT12.TwoAncilla

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CircuitLang.QueryWords
open QatlibQuantumCircuits.AncillaCT12.TwoAncilla

namespace QatlibQuantumCircuits.AncillaCT12.TwoAncillaProof

private lemma reg_eq_iff {n : ℕ} (p q : Reg (n + 1)) :
    p = q ↔ p 0 = q 0 ∧ (fun j : Fin n => p j.succ) = (fun j : Fin n => q j.succ) := by
  constructor
  · intro h
    exact ⟨by rw [h], by rw [h]⟩
  · rintro ⟨h0, ht⟩
    funext j
    refine Fin.cases (motive := fun j => p j = q j) h0 (fun i => ?_) j
    exact congrFun ht i

private def regSuccEquiv (n : ℕ) : Bool × Reg n ≃ Reg (n + 1) :=
  { toFun := fun bc => Fin.cons bc.1 bc.2
    invFun := fun p => (p 0, fun j => p j.succ)
    left_inv := by
      rintro ⟨b, x⟩
      simp
    right_inv := by
      intro p
      exact Fin.cons_self_tail p }

private lemma regSuccEquiv_apply (n : ℕ) (b : Bool) (x : Reg n) :
    regSuccEquiv n (b, x) = Fin.cons b x := rfl

private lemma controlMatrix_apply_tail {n : ℕ} (U : Matrix (Reg n) (Reg n) ℂ) (p q : Reg (n + 1)) :
    controlMatrix U p q =
      (if p 0 = true then
        (if q 0 = true then U (fun j : Fin n => p j.succ) (fun j : Fin n => q j.succ) else 0)
       else
        (if q 0 = true then 0 else
          (1 : Matrix (Reg n) (Reg n) ℂ) (fun j : Fin n => p j.succ) (fun j : Fin n => q j.succ))) :=
  rfl

private lemma controlMatrix_cons_snd {n : ℕ} (U : Matrix (Reg n) (Reg n) ℂ) (p : Reg (n + 1))
    (c : Bool) (y : Reg n) :
    controlMatrix U p (Fin.cons c y) =
      (if p 0 = true then
        (if c = true then U (fun j : Fin n => p j.succ) y else 0)
       else
        (if c = true then 0 else
          (1 : Matrix (Reg n) (Reg n) ℂ) (fun j : Fin n => p j.succ) y)) := by
  have hy : (fun j : Fin n => (Fin.cons c y : Reg (n + 1)) j.succ) = y := by
    funext j
    simp
  rw [controlMatrix_apply_tail, Fin.cons_zero, hy]

private lemma controlMatrix_cons_fst {n : ℕ} (U : Matrix (Reg n) (Reg n) ℂ)
    (b : Bool) (x : Reg n) (q : Reg (n + 1)) :
    controlMatrix U (Fin.cons b x) q =
      (if b = true then
        (if q 0 = true then U x (fun j : Fin n => q j.succ) else 0)
       else
        (if q 0 = true then 0 else
          (1 : Matrix (Reg n) (Reg n) ℂ) x (fun j : Fin n => q j.succ))) := by
  have hx : (fun j : Fin n => (Fin.cons b x : Reg (n + 1)) j.succ) = x := by
    funext j
    simp
  rw [controlMatrix_apply_tail, Fin.cons_zero, hx]

private lemma controlMatrix_one {n : ℕ} :
    controlMatrix (1 : Matrix (Reg n) (Reg n) ℂ) = 1 := by
  ext p q
  cases hpv : p 0 <;> cases hqv : q 0 <;>
    simp [controlMatrix, Matrix.one_apply, reg_eq_iff, hpv, hqv]

private lemma controlMatrix_star {n : ℕ} (U : Matrix (Reg n) (Reg n) ℂ) :
    star (controlMatrix U) = controlMatrix (star U) := by
  ext p q
  rw [Matrix.star_apply, controlMatrix_apply_tail U q p, controlMatrix_apply_tail (star U) p q]
  simp only [Matrix.one_apply, Matrix.star_apply]
  split_ifs <;> simp_all

private lemma controlMatrix_mul {n : ℕ} (A B : Matrix (Reg n) (Reg n) ℂ) :
    controlMatrix (A * B) = controlMatrix A * controlMatrix B := by
  ext p q
  rw [Matrix.mul_apply (M := controlMatrix A) (N := controlMatrix B)]
  rw [← (regSuccEquiv n).sum_comp (fun x => controlMatrix A p x * controlMatrix B x q)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [regSuccEquiv_apply]
  simp only [controlMatrix_cons_snd, controlMatrix_cons_fst]
  rw [controlMatrix_apply_tail]
  by_cases hp : p 0 = true <;> by_cases hq : q 0 = true <;>
    simp [hp, hq, Matrix.mul_apply, Matrix.one_apply, mul_ite]

private lemma controlMatrix_unitary {n : ℕ} {U : Matrix (Reg n) (Reg n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Reg n) ℂ) :
    controlMatrix U ∈ Matrix.unitaryGroup (Reg (n + 1)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU ⊢
  rw [controlMatrix_star, ← controlMatrix_mul, hU, controlMatrix_one]

private lemma controlMatrix_blockMatrix {n : ℕ} (r s : Reg n) (B : Matrix Bool Bool ℂ) :
    controlMatrix (blockMatrix r s B) =
      blockMatrix (Fin.cons true r) (Fin.cons true s) B := by
  ext p q
  cases hpv : p 0 <;> cases hqv : q 0 <;>
    simp [controlMatrix, blockMatrix, reg_eq_iff, Matrix.one_apply, hpv, hqv]

private lemma isGSTwoLevel_controlMatrix {W : Matrix Bool Bool ℂ}
    {u : Matrix (Reg 2) (Reg 2) ℂ} (hu : IsGSTwoLevel W u) :
    IsGSTwoLevel W (controlMatrix u) := by
  rcases hu with ⟨r, s, B, hrs, hB, rfl, hU⟩
  refine ⟨Fin.cons true r, Fin.cons true s, B, ?_, hB,
    controlMatrix_blockMatrix r s B, controlMatrix_unitary hU⟩
  intro h
  apply hrs
  funext j
  have hj := congrFun h j.succ
  simp only [Fin.cons_succ] at hj
  exact hj

private lemma exists_ct_word_control {W : Matrix Bool Bool ℂ} (hL24 : Lemma24Interface W)
    (us : List (Matrix (Reg 2) (Reg 2) ℂ)) :
    (∀ u ∈ us, IsGSTwoLevel W u) →
    ∃ w : Circuit (Reg 3),
      IsCTWord w ∧ IsUnitaryCircuit w ∧ QueryCount w = 0 ∧
        Denote 1 w = controlMatrix (Denote 1 (us.map (fun u => Step.gate u))) := by
  induction us with
  | nil =>
    intro _
    refine ⟨[], ⟨[], rfl⟩, isUnitaryCircuit_nil, rfl, ?_⟩
    simp only [List.map_nil, denote_nil, controlMatrix_one]
  | cons u rest ih =>
    intro hus
    have hu : IsGSTwoLevel W u := hus u List.mem_cons_self
    have hrest : ∀ v ∈ rest, IsGSTwoLevel W v :=
      fun v hv => hus v (List.mem_cons_of_mem _ hv)
    obtain ⟨wu, hwu_ct, hwu_unit, hwu_q, hwu_den⟩ :=
      hL24 (controlMatrix u) (isGSTwoLevel_controlMatrix hu)
    obtain ⟨wr, hwr_ct, hwr_unit, hwr_q, hwr_den⟩ := ih hrest
    refine ⟨wu ++ wr, ?_, ?_, ?_, ?_⟩
    · obtain ⟨gsu, hgu⟩ := hwu_ct
      obtain ⟨gsr, hgr⟩ := hwr_ct
      exact ⟨gsu ++ gsr, by rw [List.map_append, ← hgu, ← hgr]⟩
    · exact (isUnitaryCircuit_append wu wr).mpr ⟨hwu_unit, hwr_unit⟩
    · rw [queryCount_append, hwu_q, hwr_q]
    · rw [denote_append, hwr_den, hwu_den, ← controlMatrix_mul, List.map_cons, denote_gate]

end QatlibQuantumCircuits.AncillaCT12.TwoAncillaProof

/-- §2.3 (p. 4): controlling the Giles–Selinger Lemma 20 two-level unitary sequence yields two-level unitaries requiring no third ancilla, keeping the total ancilla count at two. -/
theorem QatlibQuantumCircuits.AncillaCT12.two_ancilla_controlled_two_level_reduction : QatlibQuantumCircuits.AncillaCT12.TwoAncilla.Candidate := by
  intro W _ _ hL24 _ _ _ _ us hus _ _
  exact QatlibQuantumCircuits.AncillaCT12.TwoAncillaProof.exists_ct_word_control hL24 us hus

end C012

section C006

namespace QatlibQuantumCircuits.AncillaCT12.C006

open Qatlib.Foundations.PureStateMath (Reg QState Ket)
open Qatlib.Foundations.QueryWordCore.Circuit (Run GateCount)
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
  (FiniteGateCode finiteCodeCircuit finiteWordLegal)

noncomputable section

/-- The four-square right-hand side from p.3 (p3-8):
`M_rhs = 4^k - floor(2^k cos φ)^2 - floor(2^k sin φ)^2` as an integer. -/
def rhs (k : ℕ) (φ : ℝ) : ℤ :=
  (4 : ℤ) ^ k - (⌊(2 : ℝ) ^ k * Real.cos φ⌋ : ℤ) ^ 2 -
    (⌊(2 : ℝ) ^ k * Real.sin φ⌋ : ℤ) ^ 2

/-- The nonnegative integer right-hand side `M` passed to the four-square solver.
On `0 ≤ φ ≤ π/4` one has `rhs k φ ≥ 0`, so this is exact. -/
def fourSquareM (k : ℕ) (φ : ℝ) : ℕ :=
  (rhs k φ).toNat

/-- The rounded complex amplitude `γ = (floor(2^k cos φ) + i floor(2^k sin φ)) / 2^k` (p3-13). -/
def gamma (k : ℕ) (φ : ℝ) : ℂ :=
  (((⌊(2 : ℝ) ^ k * Real.cos φ⌋ : ℤ) : ℂ) +
      Complex.I * ((⌊(2 : ℝ) ^ k * Real.sin φ⌋ : ℤ) : ℂ)) / ((2 : ℂ) ^ k)

/-- Auxiliary entry `(x + i y) / 2^k` of the residual amplitudes in `|v⟩` (p3-6). -/
def gCoeff (x y : ℤ) (k : ℕ) : ℂ :=
  ((x : ℂ) + Complex.I * (y : ℂ)) / ((2 : ℂ) ^ k)

/-- Clean-ancilla input state `(α|0⟩ + β|1⟩) ⊗ |00⟩` with data qubit on wire 0 and two ancillae on wires 1 and 2. -/
def inputState (α β : ℂ) : QState (Reg 3) :=
  α • Ket ![false, false, false] + β • Ket ![true, false, false]

/-- Desired target state `α|000⟩ + β e^{iφ}|100⟩` (p2-12, p3-17). -/
def targetState (φ : ℝ) (α β : ℂ) : QState (Reg 3) :=
  α • Ket ![false, false, false] +
    (β * Complex.exp (Complex.I * (φ : ℂ))) • Ket ![true, false, false]

/-- Exact controlled-preparation output on clean ancillae for ancilla state
`|v⟩ = γ|00⟩ + |1⟩⊗|g⟩` with `g₀ = (a+ib)/2^k`, `g₁ = (c+id)/2^k` (p3-6, p3-14, p3-15).
Ancilla basis states `|00⟩, |10⟩, |11⟩` sit at positions `00, 10, 11` of `(wire 1, wire 2)`. -/
def controlledOutput (k : ℕ) (φ : ℝ) (a b c d : ℤ) (α β : ℂ) : QState (Reg 3) :=
  α • Ket ![false, false, false] +
    β • (gamma k φ • Ket ![true, false, false] +
      gCoeff a b k • Ket ![true, true, false] +
      gCoeff c d k • Ket ![true, true, true])

/-- Squared Euclidean distance between two three-qubit state vectors (square of the p3-18 distance). -/
def sqDist (ψ χ : QState (Reg 3)) : ℝ :=
  ∑ s : Reg 3, ‖ψ s - χ s‖ ^ 2

/-- One terminating run of a randomized four-square solver on right-hand side `M : ℕ`.
Each entry of `trace` records the integer operands handled by one elementary unit-cost operation,
so the run's operation count is `trace.length` and all handled integer operands satisfy `|x| < M`
for `M ≥ 2` (p3-9: "operations with integers smaller than `M`"). -/
structure FourSquareOutcome (M : ℕ) where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  trace : List (List ℤ)
  valid : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = (M : ℤ)
  operand_bound : 2 ≤ M → ∀ op ∈ trace, ∀ x ∈ op, |x| < (M : ℤ)

/-- Expected value of a real operation-count variable under a discrete distribution `PMF`. -/
def expectedTraceOps {M : ℕ} (p : PMF (FourSquareOutcome M)) : ℝ :=
  tsum (fun r : FourSquareOutcome M => (p r).toReal * (r.trace.length : ℝ))

/-- Cited Rabin–Shallit four-square solver interface (p3-9, [10] Theorem 2.2).
The output distribution is supported on valid four-square decompositions of `M`; `avg_bound`
states the average `O(log² M log log M)` bound (threshold `M ≥ 4` where `log log M > 0`, finite
small-`M` constant `C` absorbing the remaining finite prefix), and `ops_summable` ensures the
expectation is the genuine series sum rather than `tsum`'s non-summable default. -/
structure FourSquareSolver where
  dist : (M : ℕ) → PMF (FourSquareOutcome M)
  ops_summable : ∀ M : ℕ,
    Summable (fun r : FourSquareOutcome M =>
      ((dist M) r).toReal * (r.trace.length : ℝ))
  avg_bound : ∃ C : ℝ, 0 < C ∧
    (∀ M : ℕ, 4 ≤ M →
      expectedTraceOps (dist M) ≤
        C * (Real.log (M : ℝ)) ^ 2 * Real.log (Real.log (M : ℝ))) ∧
    (∀ M : ℕ, M < 4 → expectedTraceOps (dist M) ≤ C)

/-- Cited exact-synthesis and controlled-construction interface producing the three-wire
Clifford+T circuit (`H, X, T, T†, CNOT` codes) controlled on wire 0 (p2-11, p3-23;
[8] Lemma 20 and [9] Theorem 1).
`prepOps` and `controlOps` count unit-cost classical integer operations for constructing the
preparation circuit and its controlled version; each has an `O(k)` bound written uniformly as
`C(k + 1)` on all `k : ℕ`. -/
structure ClassicalCircuitBuilder where
  circuit : (k : ℕ) → (φ : ℝ) → (a b c d : ℤ) → List FiniteGateCode
  prepOps : (k : ℕ) → (φ : ℝ) → (a b c d : ℤ) → ℕ
  controlOps : (k : ℕ) → (φ : ℝ) → (a b c d : ℤ) → ℕ
  legal : ∀ (k : ℕ) (φ : ℝ) (a b c d : ℤ),
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = rhs k φ →
      finiteWordLegal 3 (circuit k φ a b c d) = true
  gate_bound : ∃ Cg : ℕ, 0 < Cg ∧ ∀ (k : ℕ) (φ : ℝ) (a b c d : ℤ),
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = rhs k φ →
      GateCount (finiteCodeCircuit 3 (circuit k φ a b c d)) ≤ Cg * (k + 1)
  prep_ops_bound : ∃ Cp : ℝ, 0 < Cp ∧ ∀ (k : ℕ) (φ : ℝ) (a b c d : ℤ),
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = rhs k φ →
      (prepOps k φ a b c d : ℝ) ≤ Cp * ((k : ℝ) + 1)
  control_ops_bound : ∃ Cc : ℝ, 0 < Cc ∧ ∀ (k : ℕ) (φ : ℝ) (a b c d : ℤ),
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = rhs k φ →
      (controlOps k φ a b c d : ℝ) ≤ Cc * ((k : ℝ) + 1)
  run_eq : ∀ (k : ℕ) (φ : ℝ) (a b c d : ℤ) (α β : ℂ),
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = rhs k φ →
      Run (1 : Matrix (Reg 3) (Reg 3) ℂ)
          (finiteCodeCircuit 3 (circuit k φ a b c d)) (inputState α β) =
        controlledOutput k φ a b c d α β

/-- Average classical non-solver construction operations over the four-square solver distribution. -/
def nonSolverAvgOps (S : FourSquareSolver) (B : ClassicalCircuitBuilder)
    (k : ℕ) (φ : ℝ) : ℝ :=
  tsum (fun r : FourSquareOutcome (fourSquareM k φ) =>
    ((S.dist (fourSquareM k φ)) r).toReal *
      ((B.prepOps k φ r.a r.b r.c r.d : ℝ) +
        (B.controlOps k φ r.a r.b r.c r.d : ℝ)))

/-- Average total classical construction operations: expected four-square solver operations plus
expected non-solver construction operations (linearity of expectation for the additive run cost). -/
def totalAvgOps (S : FourSquareSolver) (B : ClassicalCircuitBuilder)
    (k : ℕ) (φ : ℝ) : ℝ :=
  expectedTraceOps (S.dist (fourSquareM k φ)) + nonSolverAvgOps S B k φ

/-- Envelope `log²(1/ε) · log log(1/ε)` (natural logarithm; log base absorbed into `O` constants). -/
def envelope (ε : ℝ) : ℝ :=
  (Real.log (1 / ε)) ^ 2 * Real.log (Real.log (1 / ε))

/-- Original aggregate classical-complexity claim of c006 (abstract p1-12; p.3 §2.1 p3-9, p3-11 and
§2.2 p3-23):
for every four-square solver and classical circuit builder satisfying the cited contracts, there are
uniform constants `C, K, ε₀` such that for all phases `φ ∈ [0, π/4]` and all `0 < ε ≤ ε₀`, a denominator
exponent `k` with `k = O(log(1/ε))` (`k ≤ K log(1/ε)`) satisfies:
(1) `fourSquareM k φ` equals the integer right-hand side `rhs k φ` (hence `rhs k φ ≥ 0` and the sampled
decompositions solve p3-8) and `M ≤ 4·2^k + 4` (the explicit `O(2^k)` bound of p3-11);
(2) every solver outcome yields a three-wire circuit whose actual execution on clean ancillae
approximates `Λ(e^{iφ})` within Euclidean distance `ε` (squared Euclidean distance `≤ ε²`) on every
normalized input `|α|² + |β|² = 1`;
(3) the average total classical construction operation count is bounded by `C log²(1/ε) log log(1/ε)`;
and (4) the non-Diophantine classical work is `o(log²(1/ε) log log(1/ε))` uniformly in `φ` and in all
parameter choices `k ≤ K log(1/ε)`, so the `log²(1/ε) log log(1/ε)` cost scale is governed by the
four-square Diophantine solve. -/
def Candidate : Prop :=
  ∀ (S : FourSquareSolver) (B : ClassicalCircuitBuilder),
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      (∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ (φ : ℝ), 0 ≤ φ → φ ≤ Real.pi / 4 →
          ∀ (ε : ℝ), 0 < ε → ε ≤ ε₀ →
            ∃ k : ℕ,
              (k : ℝ) ≤ K * Real.log (1 / ε) ∧
              (fourSquareM k φ : ℤ) = rhs k φ ∧
              fourSquareM k φ ≤ 4 * 2 ^ k + 4 ∧
              (∀ (r : FourSquareOutcome (fourSquareM k φ)) (α β : ℂ),
                ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 →
                  sqDist
                      (Run (1 : Matrix (Reg 3) (Reg 3) ℂ)
                        (finiteCodeCircuit 3 (B.circuit k φ r.a r.b r.c r.d))
                        (inputState α β))
                      (targetState φ α β) ≤ ε ^ 2) ∧
              totalAvgOps S B k φ ≤ C * envelope ε) ∧
      (∀ η : ℝ, 0 < η →
        ∃ ε₁ : ℝ, 0 < ε₁ ∧
          ∀ (φ : ℝ), 0 ≤ φ → φ ≤ Real.pi / 4 →
            ∀ (ε : ℝ), 0 < ε → ε ≤ ε₁ →
              ∀ (k : ℕ), (k : ℝ) ≤ K * Real.log (1 / ε) →
                nonSolverAvgOps S B k φ ≤ η * envelope ε)

end

end QatlibQuantumCircuits.AncillaCT12.C006

namespace QatlibQuantumCircuits.AncillaCT12.C006

open Qatlib.Foundations.PureStateMath (Reg QState Ket)
open Qatlib.Foundations.QueryWordCore.Circuit (Run GateCount)
open Qatlib.Concepts.GateVocabulary.FiniteGateDescription
  (FiniteGateCode finiteCodeCircuit finiteWordLegal)

noncomputable section

set_option maxHeartbeats 1000000

private lemma log_two_lower : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
  have hinv2 : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
  rw [hinv2] at h
  linarith

private lemma floor_bounds (u : ℝ) (hu : 0 ≤ u) :
    (0 : ℝ) ≤ ((⌊u⌋ : ℤ) : ℝ) ∧
    ((⌊u⌋ : ℤ) : ℝ) ≤ u ∧
    u - ((⌊u⌋ : ℤ) : ℝ) < 1 ∧
    ((⌊u⌋ : ℤ) : ℝ) ^ 2 ≤ u ^ 2 ∧
    u ^ 2 - ((⌊u⌋ : ℤ) : ℝ) ^ 2 ≤ 2 * u := by
  have hA0 : (0 : ℝ) ≤ ((⌊u⌋ : ℤ) : ℝ) := by
    exact_mod_cast Int.floor_nonneg.mpr hu
  have hAle : ((⌊u⌋ : ℤ) : ℝ) ≤ u := Int.floor_le u
  have hAlt : u < ((⌊u⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one u
  have hpow : ((⌊u⌋ : ℤ) : ℝ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hA0 hAle 2
  have hdiff : u ^ 2 - ((⌊u⌋ : ℤ) : ℝ) ^ 2 ≤ 2 * u := by
    have h1 : u ^ 2 - ((⌊u⌋ : ℤ) : ℝ) ^ 2 =
        (u - ((⌊u⌋ : ℤ) : ℝ)) * (u + ((⌊u⌋ : ℤ) : ℝ)) := by ring
    have h2 : (u - ((⌊u⌋ : ℤ) : ℝ)) * (u + ((⌊u⌋ : ℤ) : ℝ)) ≤
        1 * (u + ((⌊u⌋ : ℤ) : ℝ)) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  exact ⟨hA0, hAle, by linarith, hpow, hdiff⟩

private lemma rhs_basic {k : ℕ} {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ Real.pi / 4) :
    0 ≤ rhs k φ ∧
    (fourSquareM k φ : ℤ) = rhs k φ ∧
    fourSquareM k φ ≤ 4 * 2 ^ k + 4 := by
  have hcos0 : 0 ≤ Real.cos φ := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  have hsin0 : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hRpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  obtain ⟨_, _, _, hAu_sq, hAu_diff⟩ :=
    floor_bounds ((2 : ℝ) ^ k * Real.cos φ) (mul_nonneg (le_of_lt hRpos) hcos0)
  obtain ⟨_, _, _, hBv_sq, hBv_diff⟩ :=
    floor_bounds ((2 : ℝ) ^ k * Real.sin φ) (mul_nonneg (le_of_lt hRpos) hsin0)
  have hR2 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
    rw [← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  have huv : ((2 : ℝ) ^ k * Real.cos φ) ^ 2 + ((2 : ℝ) ^ k * Real.sin φ) ^ 2 = (4 : ℝ) ^ k := by
    linear_combination ((2 : ℝ) ^ k) ^ 2 * Real.cos_sq_add_sin_sq φ + hR2
  have hu_le_R : (2 : ℝ) ^ k * Real.cos φ ≤ (2 : ℝ) ^ k := by
    have h := mul_le_mul_of_nonneg_left (Real.cos_le_one φ) (le_of_lt hRpos)
    linarith
  have hv_le_R : (2 : ℝ) ^ k * Real.sin φ ≤ (2 : ℝ) ^ k := by
    have h := mul_le_mul_of_nonneg_left (Real.sin_le_one φ) (le_of_lt hRpos)
    linarith
  have hrhs_real_nn : (0 : ℝ) ≤
      (4 : ℝ) ^ k - ((⌊(2 : ℝ) ^ k * Real.cos φ⌋ : ℤ) : ℝ) ^ 2 -
        ((⌊(2 : ℝ) ^ k * Real.sin φ⌋ : ℤ) : ℝ) ^ 2 := by
    linarith
  have hrhs_nn : 0 ≤ rhs k φ := by
    unfold rhs
    exact_mod_cast hrhs_real_nn
  have hrhs_real_le : (rhs k φ : ℝ) ≤ 4 * (2 : ℝ) ^ k := by
    unfold rhs
    push_cast
    linarith
  have hrhs_leZ : rhs k φ ≤ 4 * (2 : ℤ) ^ k := by
    exact_mod_cast hrhs_real_le
  have hM_int : (fourSquareM k φ : ℤ) = rhs k φ := by
    unfold fourSquareM
    exact Int.toNat_of_nonneg hrhs_nn
  have hM_leZ : (fourSquareM k φ : ℤ) ≤ 4 * (2 : ℤ) ^ k := by
    rw [hM_int]
    exact hrhs_leZ
  have hM_leN : fourSquareM k φ ≤ 4 * 2 ^ k := by
    exact_mod_cast hM_leZ
  exact ⟨hrhs_nn, hM_int, by omega⟩

private lemma gCoeff_sq_norm (x y : ℤ) (k : ℕ) :
    ‖gCoeff x y k‖ ^ 2 = ((x : ℝ) ^ 2 + (y : ℝ) ^ 2) / ((2 : ℝ) ^ k) ^ 2 := by
  have hnum : ‖((x : ℂ) + Complex.I * (y : ℂ))‖ ^ 2 = (x : ℝ) ^ 2 + (y : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im]
    ring
  have h2 : ‖(2 : ℂ)‖ = (2 : ℝ) := by norm_num
  show ‖(((x : ℂ) + Complex.I * (y : ℂ)) / ((2 : ℂ) ^ k))‖ ^ 2 = _
  rw [norm_div, div_pow, hnum, norm_pow, h2]

private lemma gCoeff_re (x y : ℤ) (k : ℕ) :
    (gCoeff x y k).re = (x : ℝ) / (2 : ℝ) ^ k := by
  show ((((x : ℂ) + Complex.I * (y : ℂ)) / ((2 : ℂ) ^ k)).re) = _
  rw [show ((2 : ℂ) ^ k) = ((((2 : ℝ) ^ k : ℝ)) : ℂ) by
      push_cast
      rfl,
    Complex.div_ofReal_re]
  simp

private lemma gCoeff_im (x y : ℤ) (k : ℕ) :
    (gCoeff x y k).im = (y : ℝ) / (2 : ℝ) ^ k := by
  show ((((x : ℂ) + Complex.I * (y : ℂ)) / ((2 : ℂ) ^ k)).im) = _
  rw [show ((2 : ℂ) ^ k) = ((((2 : ℝ) ^ k : ℝ)) : ℂ) by
      push_cast
      rfl,
    Complex.div_ofReal_im]
  simp

private lemma exp_I_mul_re (φ : ℝ) :
    (Complex.exp (Complex.I * (φ : ℂ))).re = Real.cos φ := by
  rw [mul_comm Complex.I (φ : ℂ), Complex.exp_ofReal_mul_I_re]

private lemma exp_I_mul_im (φ : ℝ) :
    (Complex.exp (Complex.I * (φ : ℂ))).im = Real.sin φ := by
  rw [mul_comm Complex.I (φ : ℂ), Complex.exp_ofReal_mul_I_im]

private lemma residual_identity {R c s A B S : ℝ} (hR : R ≠ 0)
    (hS : S = R ^ 2 - (A ^ 2 + B ^ 2)) (hcs : c ^ 2 + s ^ 2 = 1) :
    (A / R - c) * (A / R - c) + (B / R - s) * (B / R - s) + S / R ^ 2 =
      2 * (R - A * c - B * s) / R := by
  have h1 : (A / R - c) * (A / R - c) = (A - c * R) ^ 2 / R ^ 2 := by
    field_simp [hR]
  have h2 : (B / R - s) * (B / R - s) = (B - s * R) ^ 2 / R ^ 2 := by
    field_simp [hR]
  have h3 : 2 * (R - A * c - B * s) / R =
      (2 * R * (R - A * c - B * s)) / R ^ 2 := by
    field_simp [hR]
  rw [h1, h2, h3, ← add_div, ← add_div]
  congr 1
  rw [hS]
  linear_combination R ^ 2 * hcs

private lemma sqDist_controlledOutput_le {k : ℕ} {φ : ℝ}
    (h0 : 0 ≤ φ) (h1 : φ ≤ Real.pi / 4)
    {a b c d : ℤ} (hvalid : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = rhs k φ)
    {α β : ℂ} (hαβ : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    sqDist (controlledOutput k φ a b c d α β) (targetState φ α β) ≤
      4 / (2 : ℝ) ^ k := by
  have hcos0 : 0 ≤ Real.cos φ := by
    apply Real.cos_nonneg_of_mem_Icc
    constructor
    · linarith [Real.pi_pos]
    · linarith [Real.pi_pos]
  have hsin0 : 0 ≤ Real.sin φ :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos])
  have hRpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hRne : (2 : ℝ) ^ k ≠ 0 := ne_of_gt hRpos
  have hdiff : ∀ s : Reg 3,
      controlledOutput k φ a b c d α β s - targetState φ α β s =
        (if s = (![true, false, false] : Reg 3) then
          β * (gamma k φ - Complex.exp (Complex.I * (φ : ℂ))) else 0) +
        (if s = (![true, true, false] : Reg 3) then β * gCoeff a b k else 0) +
        (if s = (![true, true, true] : Reg 3) then β * gCoeff c d k else 0) := by
    intro s
    by_cases hs1 : s = (![true, false, false] : Reg 3)
    · subst s
      simp [controlledOutput, targetState, Qatlib.Foundations.PureStateMath.Ket]
      ring
    · by_cases hs2 : s = (![true, true, false] : Reg 3)
      · subst s
        simp [controlledOutput, targetState, Qatlib.Foundations.PureStateMath.Ket]
      · by_cases hs3 : s = (![true, true, true] : Reg 3)
        · subst s
          simp [controlledOutput, targetState, Qatlib.Foundations.PureStateMath.Ket]
        · simp [controlledOutput, targetState, Qatlib.Foundations.PureStateMath.Ket, hs1, hs2, hs3]
  have hpt : ∀ s : Reg 3,
      ‖controlledOutput k φ a b c d α β s - targetState φ α β s‖ ^ 2 =
        (if s = (![true, false, false] : Reg 3) then
          ‖β * (gamma k φ - Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2 else 0) +
        (if s = (![true, true, false] : Reg 3) then ‖β * gCoeff a b k‖ ^ 2 else 0) +
        (if s = (![true, true, true] : Reg 3) then ‖β * gCoeff c d k‖ ^ 2 else 0) := by
    intro s
    rw [hdiff s]
    split_ifs <;> simp_all
  have hsq : sqDist (controlledOutput k φ a b c d α β) (targetState φ α β) =
      ‖β * (gamma k φ - Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2 +
      ‖β * gCoeff a b k‖ ^ 2 + ‖β * gCoeff c d k‖ ^ 2 := by
    unfold sqDist
    simp_rw [hpt]
    simp only [Finset.sum_add_distrib, Fintype.sum_ite_eq']
  have hgamma_eq : gamma k φ =
      gCoeff (⌊(2 : ℝ) ^ k * Real.cos φ⌋ : ℤ) (⌊(2 : ℝ) ^ k * Real.sin φ⌋ : ℤ) k := rfl
  have hgam_re : (gamma k φ).re =
      ((⌊(2 : ℝ) ^ k * Real.cos φ⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k := by
    rw [hgamma_eq]
    exact gCoeff_re _ _ _
  have hgam_im : (gamma k φ).im =
      ((⌊(2 : ℝ) ^ k * Real.sin φ⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k := by
    rw [hgamma_eq]
    exact gCoeff_im _ _ _
  have hγz_sq : ‖gamma k φ - Complex.exp (Complex.I * (φ : ℂ))‖ ^ 2 =
      (((⌊(2 : ℝ) ^ k * Real.cos φ⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k - Real.cos φ) *
          (((⌊(2 : ℝ) ^ k * Real.cos φ⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k - Real.cos φ) +
      (((⌊(2 : ℝ) ^ k * Real.sin φ⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k - Real.sin φ) *
          (((⌊(2 : ℝ) ^ k * Real.sin φ⌋ : ℤ) : ℝ) / (2 : ℝ) ^ k - Real.sin φ) := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      hgam_re, hgam_im, exp_I_mul_re, exp_I_mul_im]
  have hvalid' := hvalid
  unfold rhs at hvalid'
  have hvalidR := congrArg (fun t : ℤ => (t : ℝ)) hvalid'
  push_cast at hvalidR
  have hR2 : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
    rw [← pow_mul, mul_comm k 2, pow_mul]
    norm_num
  have hS_eq : ‖gCoeff a b k‖ ^ 2 + ‖gCoeff c d k‖ ^ 2 =
      (((2 : ℝ) ^ k) ^ 2 -
        (((⌊(2 : ℝ) ^ k * Real.cos φ⌋ : ℤ) : ℝ) ^ 2 +
          ((⌊(2 : ℝ) ^ k * Real.sin φ⌋ : ℤ) : ℝ) ^ 2)) / ((2 : ℝ) ^ k) ^ 2 := by
    rw [gCoeff_sq_norm, gCoeff_sq_norm, ← add_div]
    congr 1
    rw [hR2]
    linarith
  have hS_norm : ‖gamma k φ - Complex.exp (Complex.I * (φ : ℂ))‖ ^ 2 +
      ‖gCoeff a b k‖ ^ 2 + ‖gCoeff c d k‖ ^ 2 =
      2 * ((2 : ℝ) ^ k -
        ((⌊(2 : ℝ) ^ k * Real.cos φ⌋ : ℤ) : ℝ) * Real.cos φ -
        ((⌊(2 : ℝ) ^ k * Real.sin φ⌋ : ℤ) : ℝ) * Real.sin φ) / (2 : ℝ) ^ k := by
    rw [add_assoc, hγz_sq, hS_eq]
    exact residual_identity hRne rfl (Real.cos_sq_add_sin_sq φ)
  obtain ⟨_, hAu_le, _, _, _⟩ :=
    floor_bounds ((2 : ℝ) ^ k * Real.cos φ)
      (mul_nonneg (le_of_lt hRpos) hcos0)
  obtain ⟨_, hBv_le, _, _, _⟩ :=
    floor_bounds ((2 : ℝ) ^ k * Real.sin φ)
      (mul_nonneg (le_of_lt hRpos) hsin0)
  have hAu_nn : (0 : ℝ) ≤ (2 : ℝ) ^ k * Real.cos φ -
      ((⌊(2 : ℝ) ^ k * Real.cos φ⌋ : ℤ) : ℝ) := by linarith
  have hBv_nn : (0 : ℝ) ≤ (2 : ℝ) ^ k * Real.sin φ -
      ((⌊(2 : ℝ) ^ k * Real.sin φ⌋ : ℤ) : ℝ) := by linarith
  have hAu_lt1 : (2 : ℝ) ^ k * Real.cos φ -
      ((⌊(2 : ℝ) ^ k * Real.cos φ⌋ : ℤ) : ℝ) < 1 := by
    have h := Int.lt_floor_add_one ((2 : ℝ) ^ k * Real.cos φ)
    linarith
  have hBv_lt1 : (2 : ℝ) ^ k * Real.sin φ -
      ((⌊(2 : ℝ) ^ k * Real.sin φ⌋ : ℤ) : ℝ) < 1 := by
    have h := Int.lt_floor_add_one ((2 : ℝ) ^ k * Real.sin φ)
    linarith
  have hN_eq : ((2 : ℝ) ^ k * Real.cos φ -
        ((⌊(2 : ℝ) ^ k * Real.cos φ⌋ : ℤ) : ℝ)) * Real.cos φ +
      ((2 : ℝ) ^ k * Real.sin φ -
        ((⌊(2 : ℝ) ^ k * Real.sin φ⌋ : ℤ) : ℝ)) * Real.sin φ =
      (2 : ℝ) ^ k -
        ((⌊(2 : ℝ) ^ k * Real.cos φ⌋ : ℤ) : ℝ) * Real.cos φ -
        ((⌊(2 : ℝ) ^ k * Real.sin φ⌋ : ℤ) : ℝ) * Real.sin φ := by
    linear_combination ((2 : ℝ) ^ k) * Real.cos_sq_add_sin_sq φ
  have hexpr_nn : (0 : ℝ) ≤ (2 : ℝ) ^ k -
      ((⌊(2 : ℝ) ^ k * Real.cos φ⌋ : ℤ) : ℝ) * Real.cos φ -
      ((⌊(2 : ℝ) ^ k * Real.sin φ⌋ : ℤ) : ℝ) * Real.sin φ := by
    rw [← hN_eq]
    exact add_nonneg (mul_nonneg hAu_nn hcos0) (mul_nonneg hBv_nn hsin0)
  have hexpr_le : (2 : ℝ) ^ k -
      ((⌊(2 : ℝ) ^ k * Real.cos φ⌋ : ℤ) : ℝ) * Real.cos φ -
      ((⌊(2 : ℝ) ^ k * Real.sin φ⌋ : ℤ) : ℝ) * Real.sin φ ≤ 2 := by
    have h1 : ((2 : ℝ) ^ k * Real.cos φ -
        ((⌊(2 : ℝ) ^ k * Real.cos φ⌋ : ℤ) : ℝ)) * Real.cos φ ≤
        1 * Real.cos φ :=
      mul_le_mul_of_nonneg_right (by linarith) hcos0
    have h2 : ((2 : ℝ) ^ k * Real.sin φ -
        ((⌊(2 : ℝ) ^ k * Real.sin φ⌋ : ℤ) : ℝ)) * Real.sin φ ≤
        1 * Real.sin φ :=
      mul_le_mul_of_nonneg_right (by linarith) hsin0
    have hc1 := Real.cos_le_one φ
    have hs1 := Real.sin_le_one φ
    linarith [hN_eq]
  have hβsq : ‖β‖ ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg ‖α‖]
  have hsq2 : sqDist (controlledOutput k φ a b c d α β) (targetState φ α β) =
      ‖β‖ ^ 2 * (2 * ((2 : ℝ) ^ k -
        ((⌊(2 : ℝ) ^ k * Real.cos φ⌋ : ℤ) : ℝ) * Real.cos φ -
        ((⌊(2 : ℝ) ^ k * Real.sin φ⌋ : ℤ) : ℝ) * Real.sin φ) / (2 : ℝ) ^ k) := by
    have hV1 : ‖β * (gamma k φ - Complex.exp (Complex.I * (φ : ℂ)))‖ ^ 2 =
        ‖β‖ ^ 2 * ‖gamma k φ - Complex.exp (Complex.I * (φ : ℂ))‖ ^ 2 := by
      rw [norm_mul, mul_pow]
    have hV2 : ‖β * gCoeff a b k‖ ^ 2 = ‖β‖ ^ 2 * ‖gCoeff a b k‖ ^ 2 := by
      rw [norm_mul, mul_pow]
    have hV3 : ‖β * gCoeff c d k‖ ^ 2 = ‖β‖ ^ 2 * ‖gCoeff c d k‖ ^ 2 := by
      rw [norm_mul, mul_pow]
    rw [hsq, hV1, hV2, hV3, ← mul_add, ← mul_add, hS_norm]
  rw [hsq2]
  have hS_nonneg : 0 ≤ (2 * ((2 : ℝ) ^ k -
      ((⌊(2 : ℝ) ^ k * Real.cos φ⌋ : ℤ) : ℝ) * Real.cos φ -
      ((⌊(2 : ℝ) ^ k * Real.sin φ⌋ : ℤ) : ℝ) * Real.sin φ) / (2 : ℝ) ^ k) := by
    apply div_nonneg
    · linarith
    · linarith
  have hS_le : (2 * ((2 : ℝ) ^ k -
      ((⌊(2 : ℝ) ^ k * Real.cos φ⌋ : ℤ) : ℝ) * Real.cos φ -
      ((⌊(2 : ℝ) ^ k * Real.sin φ⌋ : ℤ) : ℝ) * Real.sin φ) / (2 : ℝ) ^ k) ≤
      4 / (2 : ℝ) ^ k := by
    rw [div_le_iff₀ hRpos]
    have hcancel : (4 / (2 : ℝ) ^ k) * (2 : ℝ) ^ k = 4 := div_mul_cancel₀ _ (ne_of_gt hRpos)
    rw [hcancel]
    linarith
  calc
    ‖β‖ ^ 2 * (2 * ((2 : ℝ) ^ k -
        ((⌊(2 : ℝ) ^ k * Real.cos φ⌋ : ℤ) : ℝ) * Real.cos φ -
        ((⌊(2 : ℝ) ^ k * Real.sin φ⌋ : ℤ) : ℝ) * Real.sin φ) / (2 : ℝ) ^ k) ≤
      1 * (2 * ((2 : ℝ) ^ k -
        ((⌊(2 : ℝ) ^ k * Real.cos φ⌋ : ℤ) : ℝ) * Real.cos φ -
        ((⌊(2 : ℝ) ^ k * Real.sin φ⌋ : ℤ) : ℝ) * Real.sin φ) / (2 : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_right hβsq hS_nonneg
    _ ≤ 4 / (2 : ℝ) ^ k := by
      rw [one_mul]
      exact hS_le

private lemma nonSolverAvgOps_le
    (S : FourSquareSolver) (B : ClassicalCircuitBuilder)
    {Cp Cc : ℝ} (hCp : 0 < Cp) (hCc : 0 < Cc)
    (hprep : ∀ (k : ℕ) (φ : ℝ) (a b c d : ℤ),
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = rhs k φ →
        (B.prepOps k φ a b c d : ℝ) ≤ Cp * ((k : ℝ) + 1))
    (hcontrol : ∀ (k : ℕ) (φ : ℝ) (a b c d : ℤ),
      a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = rhs k φ →
        (B.controlOps k φ a b c d : ℝ) ≤ Cc * ((k : ℝ) + 1))
    {k : ℕ} {φ : ℝ} (hM : (fourSquareM k φ : ℤ) = rhs k φ) :
    nonSolverAvgOps S B k φ ≤ (Cp + Cc) * ((k : ℝ) + 1) := by
  unfold nonSolverAvgOps
  have hB0 : 0 ≤ (Cp + Cc) * ((k : ℝ) + 1) := by positivity
  refine Real.tsum_le_of_sum_le (fun r => ?_) (fun u => ?_)
  · exact mul_nonneg ENNReal.toReal_nonneg (by positivity)
  · have hterm : ∀ r : FourSquareOutcome (fourSquareM k φ),
        ((S.dist (fourSquareM k φ)) r).toReal *
            ((B.prepOps k φ r.a r.b r.c r.d : ℝ) +
              (B.controlOps k φ r.a r.b r.c r.d : ℝ)) ≤
          ((S.dist (fourSquareM k φ)) r).toReal * ((Cp + Cc) * ((k : ℝ) + 1)) := by
      intro r
      apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
      have hr_valid : r.a ^ 2 + r.b ^ 2 + r.c ^ 2 + r.d ^ 2 = rhs k φ := by
        rw [← hM]
        exact r.valid
      have h1 := hprep k φ r.a r.b r.c r.d hr_valid
      have h2 := hcontrol k φ r.a r.b r.c r.d hr_valid
      linarith
    have hsum_enn : ∑ r ∈ u, S.dist (fourSquareM k φ) r ≤ 1 := by
      rw [← (S.dist (fourSquareM k φ)).tsum_coe]
      exact ENNReal.sum_le_tsum u
    have hne : (∑ r ∈ u, S.dist (fourSquareM k φ) r) ≠ ⊤ := by
      apply ne_of_lt
      exact lt_of_le_of_lt hsum_enn ENNReal.one_lt_top
    have hreal := (ENNReal.toReal_le_toReal hne ENNReal.one_ne_top).mpr hsum_enn
    rw [ENNReal.toReal_sum (fun r _ => (S.dist (fourSquareM k φ)).apply_ne_top r)] at hreal
    have hsum_le_one : ∑ r ∈ u, ((S.dist (fourSquareM k φ)) r).toReal ≤ 1 := by
      simpa using hreal
    calc
      ∑ r ∈ u, ((S.dist (fourSquareM k φ)) r).toReal *
          ((B.prepOps k φ r.a r.b r.c r.d : ℝ) +
            (B.controlOps k φ r.a r.b r.c r.d : ℝ)) ≤
        ∑ r ∈ u, ((S.dist (fourSquareM k φ)) r).toReal * ((Cp + Cc) * ((k : ℝ) + 1)) :=
        Finset.sum_le_sum (fun r _ => hterm r)
      _ = (∑ r ∈ u, ((S.dist (fourSquareM k φ)) r).toReal) * ((Cp + Cc) * ((k : ℝ) + 1)) := by
        rw [← Finset.sum_mul]
      _ ≤ 1 * ((Cp + Cc) * ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_right hsum_le_one hB0
      _ = (Cp + Cc) * ((k : ℝ) + 1) := one_mul _

private lemma log_L_bounds {L : ℝ} (hL : 16 ≤ L) :
    2 ≤ Real.log L ∧ Real.log 8 ≤ Real.log L := by
  have hlog2 := log_two_lower
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    have h16 : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
    rw [h16, Real.log_pow]
    norm_num
  have hlog8 : Real.log 8 = 3 * Real.log 2 := by
    have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
    rw [h8, Real.log_pow]
    norm_num
  have h16L : Real.log 16 ≤ Real.log L := Real.log_le_log (by norm_num) hL
  constructor <;> linarith

private lemma envelope_ge_self {ε : ℝ} (hL : 16 ≤ Real.log (1 / ε)) :
    Real.log (1 / ε) ≤ envelope ε := by
  have hlogL := (log_L_bounds hL).1
  unfold envelope
  calc
    Real.log (1 / ε) = Real.log (1 / ε) * 1 := (mul_one _).symm
    _ ≤ (Real.log (1 / ε)) ^ 2 * Real.log (Real.log (1 / ε)) := by
      apply mul_le_mul
      · nlinarith
      · linarith
      · norm_num
      · exact sq_nonneg _

private lemma envelope_ge_sq {ε : ℝ} (hL : 16 ≤ Real.log (1 / ε)) :
    (Real.log (1 / ε)) ^ 2 ≤ envelope ε := by
  have hlogL := (log_L_bounds hL).1
  unfold envelope
  calc
    (Real.log (1 / ε)) ^ 2 = (Real.log (1 / ε)) ^ 2 * 1 := (mul_one _).symm
    _ ≤ (Real.log (1 / ε)) ^ 2 * Real.log (Real.log (1 / ε)) :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

private lemma log_term_le_envelope {L lm : ℝ} (hL : 16 ≤ L) (hlm1 : 1 ≤ lm) (hlmU : lm ≤ 8 * L) :
    lm ^ 2 * Real.log lm ≤ 128 * (L ^ 2 * Real.log L) := by
  have hlm0 : 0 < lm := by linarith
  have hLpos : 0 < L := by linarith
  obtain ⟨hlogL2, hlog8_le⟩ := log_L_bounds hL
  have h1 : Real.log lm ≤ Real.log (8 * L) := Real.log_le_log hlm0 hlmU
  have h2 : Real.log (8 * L) = Real.log 8 + Real.log L :=
    Real.log_mul (by norm_num) (ne_of_gt hLpos)
  have hllm : Real.log lm ≤ 2 * Real.log L := by linarith
  have hllm0 : 0 ≤ Real.log lm := Real.log_nonneg hlm1
  have hpow : lm ^ 2 ≤ (8 * L) ^ 2 := pow_le_pow_left₀ (by linarith) hlmU 2
  have hprod : lm ^ 2 * Real.log lm ≤ (8 * L) ^ 2 * (2 * Real.log L) :=
    mul_le_mul hpow hllm hllm0 (by positivity)
  calc
    lm ^ 2 * Real.log lm ≤ (8 * L) ^ 2 * (2 * Real.log L) := hprod
    _ = 128 * (L ^ 2 * Real.log L) := by ring

private lemma expectedTraceOps_le
    (S : FourSquareSolver) {CS : ℝ} (hCS : 0 < CS)
    (havg4 : ∀ M : ℕ, 4 ≤ M → expectedTraceOps (S.dist M) ≤
      CS * (Real.log (M : ℝ)) ^ 2 * Real.log (Real.log (M : ℝ)))
    (havg_lt4 : ∀ M : ℕ, M < 4 → expectedTraceOps (S.dist M) ≤ CS)
    {k : ℕ} {φ : ℝ} {ε : ℝ} (hM_le : fourSquareM k φ ≤ 4 * 2 ^ k + 4)
    (hL : 16 ≤ Real.log (1 / ε)) (hkL : (k : ℝ) ≤ 6 * Real.log (1 / ε)) :
    expectedTraceOps (S.dist (fourSquareM k φ)) ≤ (129 * CS) * envelope ε := by
  have henv_self := envelope_ge_self hL
  have henv_nonneg : 0 ≤ envelope ε := by linarith
  have henv_one : 1 ≤ envelope ε := by linarith
  by_cases hM4 : 4 ≤ fourSquareM k φ
  · have hMpos : (0 : ℝ) < (fourSquareM k φ : ℝ) := by
      exact_mod_cast (show 0 < fourSquareM k φ by omega)
    have hM_ge4r : (4 : ℝ) ≤ (fourSquareM k φ : ℝ) := by exact_mod_cast hM4
    have hlog2 := log_two_lower
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
      linarith
    have hlog2_pos : 0 < Real.log 2 := by linarith
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [h4, Real.log_pow]
      norm_num
    have hlogM_ge1 : (1 : ℝ) ≤ Real.log (fourSquareM k φ : ℝ) := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4) hM_ge4r
      linarith
    have hM_le8 : (fourSquareM k φ : ℝ) ≤ 8 * (2 : ℝ) ^ k := by
      have hM_real : (fourSquareM k φ : ℝ) ≤ 4 * (2 : ℝ) ^ k + 4 := by
        exact_mod_cast hM_le
      have hpow1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := by
        simpa using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2) k
      linarith
    have hlog8 : Real.log 8 = 3 * Real.log 2 := by
      have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
      rw [h8, Real.log_pow]
      norm_num
    have hlogM_upper : Real.log (fourSquareM k φ : ℝ) ≤ 8 * Real.log (1 / ε) := by
      have h1 : Real.log (fourSquareM k φ : ℝ) ≤ Real.log (8 * (2 : ℝ) ^ k) :=
        Real.log_le_log hMpos hM_le8
      have h2 : Real.log (8 * (2 : ℝ) ^ k) = 3 * Real.log 2 + (k : ℝ) * Real.log 2 := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, hlog8]
      have hprod_le : (k : ℝ) * Real.log 2 ≤ 6 * Real.log (1 / ε) := by
        calc
          (k : ℝ) * Real.log 2 ≤ (6 * Real.log (1 / ε)) * Real.log 2 :=
            mul_le_mul_of_nonneg_right hkL (le_of_lt hlog2_pos)
          _ ≤ (6 * Real.log (1 / ε)) * 1 :=
            mul_le_mul_of_nonneg_left hlog2_le1 (by linarith)
          _ = 6 * Real.log (1 / ε) := mul_one _
      linarith
    have hlogterm := log_term_le_envelope hL hlogM_ge1 hlogM_upper
    have hmul := mul_le_mul_of_nonneg_left hlogterm (le_of_lt hCS)
    calc
      expectedTraceOps (S.dist (fourSquareM k φ)) ≤
          CS * (Real.log (fourSquareM k φ : ℝ)) ^ 2 *
            Real.log (Real.log (fourSquareM k φ : ℝ)) := havg4 _ hM4
      _ = CS * ((Real.log (fourSquareM k φ : ℝ)) ^ 2 *
            Real.log (Real.log (fourSquareM k φ : ℝ))) := by ring
      _ ≤ CS * (128 * envelope ε) := by
        have heq : (128 : ℝ) * (Real.log (1 / ε) ^ 2 * Real.log (Real.log (1 / ε))) =
            128 * envelope ε := by unfold envelope; ring
        rw [heq] at hmul
        exact hmul
      _ ≤ (129 * CS) * envelope ε := by
        have hstep : CS * (128 * envelope ε) = (128 * CS) * envelope ε := by ring
        rw [hstep]
        exact mul_le_mul_of_nonneg_right (by linarith) henv_nonneg
  · have hMlt : fourSquareM k φ < 4 := by omega
    have h1 := havg_lt4 _ hMlt
    have hCS_le : CS ≤ (129 * CS) * envelope ε := by
      calc
        CS ≤ 129 * CS := by linarith
        _ = (129 * CS) * 1 := (mul_one _).symm
        _ ≤ (129 * CS) * envelope ε :=
          mul_le_mul_of_nonneg_left henv_one (by linarith)
    exact le_trans h1 hCS_le

private lemma k_choice_bounds {ε L : ℝ} (hε : 0 < ε)
    (hL : L = Real.log (1 / ε)) (hL16 : 16 ≤ L)
    {k : ℕ} (hk : k = ⌈2 * L / Real.log 2 + 2⌉₊) :
    (k : ℝ) ≤ 6 * L ∧ 4 / ε ^ 2 ≤ (2 : ℝ) ^ k := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ge := log_two_lower
  have hLpos : 0 < L := by linarith
  have hlog2_div : 2 * L / Real.log 2 ≤ 4 * L := by
    rw [div_le_iff₀ hlog2_pos]
    have hm := mul_le_mul_of_nonneg_left hlog2_ge (by positivity : (0 : ℝ) ≤ 4 * L)
    linarith
  have hk_lt : (k : ℝ) < 2 * L / Real.log 2 + 2 + 1 := by
    rw [hk]
    exact Nat.ceil_lt_add_one (by positivity)
  refine ⟨by linarith, ?_⟩
  have ht_le : 2 * L / Real.log 2 + 2 ≤ (k : ℝ) := by
    rw [hk]
    exact Nat.le_ceil _
  have hrpow_le : (2 : ℝ) ^ (2 * L / Real.log 2 + 2) ≤ (2 : ℝ) ^ (k : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) ht_le
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hinvpos : (0 : ℝ) < 1 / ε := by positivity
  have harg : Real.log 2 * (2 * L / Real.log 2 + 2) =
      (L + L) + (Real.log 2 + Real.log 2) := by
    field_simp [ne_of_gt hlog2_pos]
    ring
  have hpow_eq : (2 : ℝ) ^ (2 * L / Real.log 2 + 2) = 4 / ε ^ 2 := by
    rw [Real.rpow_def_of_pos h2pos, harg]
    simp only [Real.exp_add]
    rw [show Real.exp L = 1 / ε by rw [hL, Real.exp_log hinvpos], Real.exp_log h2pos]
    field_simp
    norm_num
  rw [hpow_eq, Real.rpow_natCast] at hrpow_le
  exact hrpow_le

private lemma log_inv_ge_of_le_exp {L ε : ℝ} (hε : 0 < ε) (h : ε ≤ Real.exp (-L)) :
    L ≤ Real.log (1 / ε) := by
  have hinv : Real.exp L ≤ 1 / ε := by
    calc
      Real.exp L = 1 / Real.exp (-L) := by simp [Real.exp_neg]
      _ ≤ 1 / ε := one_div_le_one_div_of_le hε h
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < Real.exp L) hinv
  rw [Real.log_exp] at hlog
  exact hlog

end

end QatlibQuantumCircuits.AncillaCT12.C006

open QatlibQuantumCircuits.AncillaCT12.C006 in
/-- Abstract & §§2.1–2.2 (pp. 1, 3): combining M = O(2^k) with Rabin–Shallit four-square runtime O(log² M · log log M) and O(k) circuit synthesis yields expected classical work O(log²(1/ε) log log(1/ε)). -/
theorem QatlibQuantumCircuits.AncillaCT12.rabin_shallit_classical_runtime_bound : QatlibQuantumCircuits.AncillaCT12.C006.Candidate := by
  intro S B
  obtain ⟨Cp, hCp, hprep⟩ := B.prep_ops_bound
  obtain ⟨Cc, hCc, hcontrol⟩ := B.control_ops_bound
  obtain ⟨CS, hCS, havg4, havg_lt4⟩ := S.avg_bound
  have hKpos : (0 : ℝ) < 6 := by norm_num
  have hCpos : (0 : ℝ) < 129 * CS + 7 * (Cp + Cc) := by nlinarith
  refine ⟨129 * CS + 7 * (Cp + Cc), 6, hCpos, hKpos, ?_, ?_⟩
  · refine ⟨Real.exp (-16), Real.exp_pos _, ?_⟩
    intro φ hφ0 hφ1 ε hε hε_le
    have hL16 : 16 ≤ Real.log (1 / ε) := log_inv_ge_of_le_exp hε hε_le
    obtain ⟨_, hM_int, hM_le⟩ :=
      rhs_basic (k := ⌈2 * Real.log (1 / ε) / Real.log 2 + 2⌉₊) hφ0 hφ1
    obtain ⟨hkK, hk2k⟩ := k_choice_bounds hε rfl hL16 rfl
    refine ⟨⌈2 * Real.log (1 / ε) / Real.log 2 + 2⌉₊, hkK, hM_int, hM_le, ?_, ?_⟩
    · intro r α β hαβ
      have hvalid : r.a ^ 2 + r.b ^ 2 + r.c ^ 2 + r.d ^ 2 = rhs ⌈2 * Real.log (1 / ε) / Real.log 2 + 2⌉₊ φ := by
        rw [← hM_int]
        exact r.valid
      rw [B.run_eq _ φ r.a r.b r.c r.d α β hvalid]
      have hdist := sqDist_controlledOutput_le hφ0 hφ1 hvalid hαβ
      have hεsq : 0 < ε ^ 2 := by positivity
      have hRpos : (0 : ℝ) < (2 : ℝ) ^ ⌈2 * Real.log (1 / ε) / Real.log 2 + 2⌉₊ := by positivity
      have hε2 : 4 / (2 : ℝ) ^ ⌈2 * Real.log (1 / ε) / Real.log 2 + 2⌉₊ ≤ ε ^ 2 := by
        rw [div_le_iff₀ hRpos]
        rw [div_le_iff₀ hεsq] at hk2k
        linarith
      exact le_trans hdist hε2
    · have hexp := expectedTraceOps_le S hCS havg4 havg_lt4 hM_le hL16 hkK
      have hns0 := nonSolverAvgOps_le S B hCp hCc hprep hcontrol hM_int
      have henv_self := envelope_ge_self hL16
      have hk_le : (⌈2 * Real.log (1 / ε) / Real.log 2 + 2⌉₊ : ℝ) ≤ 6 * Real.log (1 / ε) := hkK
      have hns : nonSolverAvgOps S B ⌈2 * Real.log (1 / ε) / Real.log 2 + 2⌉₊ φ ≤
          (7 * (Cp + Cc)) * envelope ε := by
        have hstep1 : (Cp + Cc) *
            ((⌈2 * Real.log (1 / ε) / Real.log 2 + 2⌉₊ : ℝ) + 1) ≤
            (Cp + Cc) * (7 * Real.log (1 / ε)) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          linarith
        calc
          nonSolverAvgOps S B ⌈2 * Real.log (1 / ε) / Real.log 2 + 2⌉₊ φ ≤
              (Cp + Cc) * ((⌈2 * Real.log (1 / ε) / Real.log 2 + 2⌉₊ : ℝ) + 1) := hns0
          _ ≤ (Cp + Cc) * (7 * Real.log (1 / ε)) := hstep1
          _ = (7 * (Cp + Cc)) * Real.log (1 / ε) := by ring
          _ ≤ (7 * (Cp + Cc)) * envelope ε :=
            mul_le_mul_of_nonneg_left henv_self (by linarith)
      unfold totalAvgOps
      calc
        expectedTraceOps (S.dist (fourSquareM ⌈2 * Real.log (1 / ε) / Real.log 2 + 2⌉₊ φ)) +
            nonSolverAvgOps S B ⌈2 * Real.log (1 / ε) / Real.log 2 + 2⌉₊ φ ≤
          (129 * CS) * envelope ε + (7 * (Cp + Cc)) * envelope ε :=
          add_le_add hexp hns
        _ = (129 * CS + 7 * (Cp + Cc)) * envelope ε := by ring
  · intro η hη
    have hDpos : (0 : ℝ) < 7 * (Cp + Cc) := by linarith
    have hLmin_ge16 : (16 : ℝ) ≤ max 16 ((7 * (Cp + Cc)) / η) := le_max_left _ _
    have hLmin_geD : (7 * (Cp + Cc)) / η ≤ max 16 ((7 * (Cp + Cc)) / η) := le_max_right _ _
    refine ⟨Real.exp (-max 16 ((7 * (Cp + Cc)) / η)), Real.exp_pos _, ?_⟩
    intro φ hφ0 hφ1 ε hε hε_le k hk_le
    have hLmin : max 16 ((7 * (Cp + Cc)) / η) ≤ Real.log (1 / ε) :=
      log_inv_ge_of_le_exp hε hε_le
    have hL16 : 16 ≤ Real.log (1 / ε) := le_trans hLmin_ge16 hLmin
    have hLD : (7 * (Cp + Cc)) / η ≤ Real.log (1 / ε) := le_trans hLmin_geD hLmin
    have hLpos : 0 < Real.log (1 / ε) := by linarith
    obtain ⟨_, hM_int, _⟩ := rhs_basic (k := k) hφ0 hφ1
    have hns0 := nonSolverAvgOps_le S B hCp hCc hprep hcontrol hM_int
    have hkL : (k : ℝ) ≤ 6 * Real.log (1 / ε) := hk_le
    have henv_sq := envelope_ge_sq hL16
    have hD_le : 7 * (Cp + Cc) ≤ Real.log (1 / ε) * η := (div_le_iff₀ hη).mp hLD
    calc
      nonSolverAvgOps S B k φ ≤ (Cp + Cc) * ((k : ℝ) + 1) := hns0
      _ ≤ (7 * (Cp + Cc)) * Real.log (1 / ε) := by
        have hstep : (Cp + Cc) * ((k : ℝ) + 1) ≤ (Cp + Cc) * (7 * Real.log (1 / ε)) := by
          apply mul_le_mul_of_nonneg_left _ (by linarith)
          linarith
        calc
          (Cp + Cc) * ((k : ℝ) + 1) ≤ (Cp + Cc) * (7 * Real.log (1 / ε)) := hstep
          _ = (7 * (Cp + Cc)) * Real.log (1 / ε) := by ring
      _ ≤ (Real.log (1 / ε) * η) * Real.log (1 / ε) :=
        mul_le_mul_of_nonneg_right hD_le (le_of_lt hLpos)
      _ = η * (Real.log (1 / ε)) ^ 2 := by ring
      _ ≤ η * envelope ε := mul_le_mul_of_nonneg_left henv_sq (le_of_lt hη)

end C006
