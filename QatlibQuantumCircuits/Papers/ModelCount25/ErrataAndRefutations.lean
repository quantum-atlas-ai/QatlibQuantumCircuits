module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QatlibQuantumCircuits.Papers.ModelCount25.CyclicTrace
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Ring

/-!
# Confirmed Errata and Refutations for Zak et al. (2025)

Zak, Mei, Lagniez, and Laarman, arXiv:2508.00416v2, pp. 3, 8–11, 13.
Five non-degenerate counterexamples/refutations verified against the fixed PDF:
- `e001` (p. 3 & §7.2 p. 13): printed T = diag(1, i) = S contradicts S = T².
- `e002` (p. 10, Example 9): printed Max#SAT weights 0.854 and 1 vs exact 1 + 1/√2 and 2.
- `e003` (p. 11, Prop. 11): computational-basis threshold |c|/2ⁿ > 1 − ε omits square & uses strict >.
- `e004` (p. 11, after Thm. 10): printed Fid_J(C1, C2) = Tr(C1† C2) omits normalization 1/4ⁿ and |·|².
- `e005` (pp. 8–10, Eqs. (7)/(13)): unconstrained auxiliary variable u with W(r)+W(¬r) = -1+1 = 0 collapses LC-PB WMC to 0.
-/

section E001

@[expose] public section

/-!
# Literal T-gate assertion for erratum e001

Zak, Mei, Lagniez and Laarman, arXiv:2508.00416v2, page 3, Eq. on p. 3,
and page 13, Section 7.2. Page 3 prints both `S` and `T` as `diag(1, i)`,
while page 13 states `S = TT`. The candidate substitutes the literal page-3
matrices into that identity. Table 2's `diag(1, exp(iπ/4))` is evidence for
a possible correction, not part of this frozen original assertion.
-/


namespace QatlibQuantumCircuits.ModelCount25.ErratumE001

/-- The page-3 matrices together with page-13's literal identity `S = TT`. -/
def Candidate : Prop :=
  (Matrix.diagonal (![1, Complex.I]) : Matrix (Fin 2) (Fin 2) ℂ) *
      Matrix.diagonal (![1, Complex.I]) =
    Matrix.diagonal (![1, Complex.I])

end QatlibQuantumCircuits.ModelCount25.ErratumE001

end

/- The (1,1) entry of the left-hand side is `-1`, while the right-hand side has entry `i`. -/
/-- Confirmed erratum e001 (p. 3 & §7.2 p. 13): refutes the literal p. 3 printing T = diag(1, i) = S against p. 13's identity S = TT. -/
public theorem QatlibQuantumCircuits.ModelCount25.t_gate_matrix_typo_refutation : ¬ QatlibQuantumCircuits.ModelCount25.ErratumE001.Candidate := by
  intro h
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) h
  norm_num [Matrix.mul_apply, Matrix.diagonal_apply, Complex.I_sq, Complex.ext_iff] at h11

end E001

section E002

@[expose] public section

/-! # Example 9 linear-cyclic MWMC assertions (erratum candidate e002)

Zak, Mei, Lagniez and Laarman, arXiv:2508.00416v2, Example 9 on p. 10
(anchors p10-7 and p10-8), with layer encoding Eq. (7)-(10) and p10-5,
Pauli basis (PB) variables and weights from Section 2.3 and Tables 1-2,
and linear-cyclic synthesis encoding from Eq. (12)-(13) (p9-12, p9-14).

For C1 = (S), n = 1 and G = {CX, H, T}, G(1) = {H, T, I} and n = 1 leaves no
two-qubit gate slots (p8-15, p10-5). In PB the Pauli labels q = (x0, z0) and
q^t = (x^t, z^t) are unbiased Boolean variables, and the PB closure
F_{I^{⊗n}}(q, q^d) is (x <-> x^d) ∧ (z <-> z^d) (p8-3).
-/


namespace ModelCount25E002

open scoped BigOperators

/-- Gate-selector variables `(p_{H,0}, p_{T,0}, p_{I,0})` of one layer on one qubit. -/
abbrev LayerSel : Type := Bool × Bool × Bool

/-- All gate-selector variables `P` for `d` layers, indexed by `t ∈ [d] = Fin d`. -/
abbrev GateSel (d : ℕ) : Type := Fin d → LayerSel

/-- Auxiliary variables `(r_H, s_T, r_T)` of `F_H` and `F_T` in one layer. -/
abbrev LayerAux : Type := Bool × Bool × Bool

/-- State variables `q` and `q^t` (`t = 0, ..., d`) as `(x, z)` Pauli labels. -/
abbrev StateVars (d : ℕ) : Type := (Bool × Bool) × (Fin (d + 1) → (Bool × Bool))

/-- Auxiliary variables `u` of `F_{U_{C1}†}` (`rSd` for `S†`) and of each layer `t`. -/
abbrev AuxVars (d : ℕ) : Type := Bool × (Fin d → LayerAux)

/-- All summation variables `Q` from Eq. (12): state variables and auxiliary variables. -/
abbrev QVars (d : ℕ) : Type := StateVars d × AuxVars d

/-- Single-qubit gate labels for reading off the synthesized circuit `C2`. -/
inductive Gate1 where
  | H
  | T
  | I
deriving DecidableEq

/-- PB encoding `F_H` from Table 2: `(r ⇔ xz) ∧ (z' ⇔ x) ∧ (x' ⇔ z)`. -/
def fH (x z xp zp r : Bool) : Bool :=
  (r == (x && z)) && (zp == x) && (xp == z)

/-- PB encoding `F_T` (cited to [38] in Table 2) with branch-weight variable `s` and sign
variable `r`: `x' ⇔ x`, `s ⇔ x`, `x = false → z' = z`, and `r ⇔ (x ∧ z ∧ ¬z')`.
For fixed `(x, z, x', z')` there is at most one satisfying `(s, r)` and its weight is
`(1/2) Tr(P_out T P_in T†)` for `T = diag(1, e^{iπ/4})`. -/
def fT (x z xp zp s r : Bool) : Bool :=
  (xp == x) && (s == x) && (x || (zp == z)) && (r == (x && z && !zp))

/-- PB encoding of `F_{U_{C1}†}` for `C1 = (S)`, i.e. `U_{C1}† = S† = diag(1, -i)`:
`x' ⇔ x`, `z' ⇔ (if x then ¬z else z)`, and `r ⇔ (x ∧ ¬z)` with weight `-1` on `r`.
Transition weights equal `(1/2) Tr(P_out S† P_in S)`. -/
def fSd (x z xp zp r : Bool) : Bool :=
  (xp == x) && (zp == (if x = true then !z else z)) && (r == (x && !z))

/-- PB encoding of identity gate `I`: `x' ⇔ x` and `z' ⇔ z`. -/
def fI (x z xp zp : Bool) : Bool :=
  (xp == x) && (zp == z)

/-- Pauli label formula `F_X` (`xz̄ ≡ X`, Section 2.3), unbiased variables. -/
def fX (x z : Bool) : Bool :=
  x && !z

/-- Pauli label formula `F_Z` (`x̄z ≡ Z`, Section 2.3), unbiased variables. -/
def fZ (x z : Bool) : Bool :=
  !x && z

/-- `EXO` constraint over `{p_{H,0}, p_{T,0}, p_{I,0}}` (exactly one variable true, p8-16). -/
def exoLayer (p : LayerSel) : Bool :=
  let (pH, pT, pI) := p
  (pH && !pT && !pI) || (!pH && pT && !pI) || (!pH && !pT && pI)

/-- Single-qubit layer encoding `F_{D,G}` for `G(1) = {H, T, I}` from Example 9 (p10-5)
and Eqs. (7), (9), (10). Auxiliary variables of an unselected gate take their
weight-1 default `false`, contributing factor `1` to `W(τ)` and no state constraints. -/
def layerFormula (p : LayerSel) (q q' : Bool × Bool) (la : LayerAux) : Bool :=
  let (pH, pT, pI) := p
  let (x, z) := q
  let (xp, zp) := q'
  let (rH, sT, rT) := la
  exoLayer p &&
    (!pH || fH x z xp zp rH) && (pH || (rH == false)) &&
    (!pT || fT x z xp zp sT rT) && (pT || ((sT == false) && (rT == false))) &&
    (!pI || fI x z xp zp)

/-- Cyclic synthesis encoding `Syn_{C,PB,G,C1,d}` from Eq. (12) for `C1 = (S)`:
`F_{S†}(q, q^0) ∧ ⋀_{t ∈ [d]} F_{D,G}(q^t, q^{t+1}, p^t) ∧ (q ⇔ q^d)` with PB closure. -/
def synC (d : ℕ) (p : GateSel d) (q : QVars d) : Bool :=
  let qInit := q.1.1
  let qs := q.1.2
  let rSd := q.2.1
  let las := q.2.2
  fSd qInit.1 qInit.2 (qs ⟨0, Nat.zero_lt_succ d⟩).1 (qs ⟨0, Nat.zero_lt_succ d⟩).2 rSd &&
    ((List.finRange d).all (fun t => layerFormula (p t) (qs t.castSucc) (qs t.succ) (las t))) &&
    (qInit.1 == (qs (Fin.last d)).1) && (qInit.2 == (qs (Fin.last d)).2)

/-- Linear-cyclic synthesis encoding `Syn_{LC,PB,G,C1,d}` from Eq. (13) for `n = 1`:
`F_{X}(q) ∨ F_{Z}(q)` conjoined with `Syn_{C,PB,G,C1,d}` (cf. Example 6 `(F_X ∨ F_Z) ∧ F_C ∧ F_I`). -/
def synLC (d : ℕ) (p : GateSel d) (q : QVars d) : Bool :=
  let qInit := q.1.1
  (fX qInit.1 qInit.2 || fZ qInit.1 qInit.2) && synC d p q

/-- Weight of a sign auxiliary literal from Table 1: `W(r, 1) = -1`, `W(r, 0) = 1` (p4 default). -/
noncomputable def weightR (b : Bool) : ℝ := if b = true then -1 else 1

/-- Weight of the `T` branch variable: `W(s, 1) = 1/√2`, `W(s, 0) = 1` (cf. `W(h) = 1/√2` in Table 1). -/
noncomputable def weightS (b : Bool) : ℝ := if b = true then (Real.sqrt 2)⁻¹ else 1

/-- Assignment weight `W(τ) = ∏_{a ∈ Q} W(a, τ(a))` over the `Q` variables. All Pauli label
variables `x, z` are unbiased (`W(a, 0) = W(a, 1) = 1`, p5), contributing unit factors. -/
noncomputable def weightQ {d : ℕ} (q : QVars d) : ℝ :=
  let rSd := q.2.1
  let las := q.2.2
  weightR rSd * (∏ t : Fin d, weightR (las t).1 * weightS (las t).2.1 * weightR (las t).2.2)

/-- Weighted model count `#SAT_W` over all Boolean assignments to `Q` for fixed gate-selector
assignment `p` to `P`: sum of `W(τ)` over satisfying assignments (Definition 1 and p4). -/
noncomputable def wmc (d : ℕ) (F : GateSel d → QVars d → Bool) (p : GateSel d) : ℝ :=
  ∑ q : QVars d, if F p q = true then weightQ q else 0

/-- `Max#SAT_W(F(P, Q))` specification in the `(w_max, τ(P))` pair order used in Prop. 8 and
Example 9 (p10-1, p10-7): `res.1` is the maximal weighted model count over all assignments
to `P` and the returned assignment `res.2` achieves it (Definition 1 and p4). -/
def IsMaxWMC (d : ℕ) (F : GateSel d → QVars d → Bool) (res : ℝ × GateSel d) : Prop :=
  wmc d F res.2 = res.1 ∧ ∀ p' : GateSel d, wmc d F p' ≤ res.1

/-- Claimed `τ1 = {p^0_{H,0} ← 0, p^0_{T,0} ← 1, p^0_{I,0} ← 0}` from Example 9 (p10-7). -/
def tau1 : GateSel 1 := fun _ => (false, true, false)

/-- Claimed `τ2` from Example 9 (p10-7): both layers set `(p_{H,0}, p_{T,0}, p_{I,0}) = (0, 1, 0)`. -/
def tau2 : GateSel 2 := fun _ => (false, true, false)

/-- Decode one layer's selector assignment to its single gate when EXO holds. -/
def decodeLayer (s : LayerSel) : Option Gate1 :=
  let (pH, pT, pI) := s
  if pH = true ∧ pT = false ∧ pI = false then some Gate1.H
  else if pH = false ∧ pT = true ∧ pI = false then some Gate1.T
  else if pH = false ∧ pT = false ∧ pI = true then some Gate1.I
  else none

/-- Decode a list of layer selector assignments in layer order. -/
def decodeGateList : List LayerSel → Option (List Gate1)
  | [] => some []
  | s :: l =>
      match decodeLayer s, decodeGateList l with
      | some g, some gs => some (g :: gs)
      | _, _ => none

/-- Decode a `d`-layer selector assignment to circuit `C2 = (D^0, ..., D^{d-1})` as its
ordered list of layer gates (p10-8). -/
def decodeCircuit (d : ℕ) (p : GateSel d) : Option (List Gate1) :=
  decodeGateList (List.ofFn p)

/-- Literal assertions of Example 9 for `C1 = (S)`, `n = 1`, `G = {CX, H, T}`:
`Max#SAT_W(Syn_{LC,PB,G,C1,1}) = (0.854, τ1)`, `Max#SAT_W(Syn_{LC,PB,G,C1,2}) = (1, τ2)`,
and from `τ2` the synthesized circuit `C2 = (T, T)`. -/
def Candidate : Prop :=
  IsMaxWMC 1 (synLC 1) (0.854, tau1) ∧
    IsMaxWMC 2 (synLC 2) (1, tau2) ∧
    decodeCircuit 2 tau2 = some [Gate1.T, Gate1.T]

end ModelCount25E002

end

namespace ModelCount25E002Proof

open ModelCount25E002

private def qA : QVars 1 :=
  (((true, false), fun t => if t = 0 then (true, true) else (true, false)),
    (true, fun _ => (false, true, true)))

private def qB : QVars 1 :=
  (((false, true), fun _ => (false, true)),
    (false, fun _ => (false, false, false)))

private lemma syn_qA : synLC 1 tau1 qA = true := by decide

private lemma syn_qB : synLC 1 tau1 qB = true := by decide

private lemma qA_ne_qB : qA ≠ qB := by
  intro h
  have h' := congrArg (fun q => q.1.1) h
  simp [qA, qB] at h'

private lemma syn_iff (q : QVars 1) : synLC 1 tau1 q = true ↔ q = qA ∨ q = qB := by
  have hfr : List.finRange 1 = [0] := rfl
  constructor
  · intro hq
    obtain ⟨⟨⟨xI, zI⟩, qs⟩, ⟨rSd, las⟩⟩ := q
    cases xI <;> cases zI <;>
      simp [synLC, synC, layerFormula, fX, fZ, fSd, fT, fH, fI, exoLayer, tau1, hfr,
        Prod.ext_iff, funext_iff, Fin.forall_fin_two, Fin.forall_fin_one, qA, qB] at hq ⊢ <;> simp_all
  · rintro (rfl | rfl)
    · exact syn_qA
    · exact syn_qB

private lemma weight_qA : weightQ qA = (Real.sqrt 2)⁻¹ := by
  simp [weightQ, weightR, weightS, qA]

private lemma weight_qB : weightQ qB = 1 := by
  simp [weightQ, weightR, weightS, qB]

private lemma wmc_tau1 : wmc 1 (synLC 1) tau1 = (Real.sqrt 2)⁻¹ + 1 := by
  classical
  have hsum : (∑ q : QVars 1, if synLC 1 tau1 q = true then weightQ q else 0)
      = weightQ qA + weightQ qB := by
    calc
      (∑ q : QVars 1, if synLC 1 tau1 q = true then weightQ q else 0)
          = ∑ q : QVars 1, ((if q = qA then weightQ qA else 0)
              + (if q = qB then weightQ qB else 0)) := by
            apply Finset.sum_congr rfl
            intro q _
            by_cases hA : q = qA
            · subst hA
              simp [syn_qA, qA_ne_qB]
            · by_cases hB : q = qB
              · subst hB
                simp [syn_qB, hA]
              · have hsyn : synLC 1 tau1 q ≠ true := by
                  intro h
                  rcases (syn_iff q).mp h with h' | h'
                  · exact hA h'
                  · exact hB h'
                simp [hA, hB, hsyn]
      _ = weightQ qA + weightQ qB := by
            rw [Finset.sum_add_distrib]
            simp
  unfold wmc
  rw [hsum, weight_qA, weight_qB]

private lemma sqrt_ne : (Real.sqrt 2)⁻¹ + 1 ≠ (0.854 : ℝ) := by
  intro h
  have h0 : (0 : ℝ) < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hneg : (Real.sqrt 2)⁻¹ = (0.854 : ℝ) - 1 := by
    rw [← h]
    ring
  rw [hneg] at h0
  norm_num at h0

end ModelCount25E002Proof

/-- Confirmed erratum e002 (§4, p. 10, Example 9): refutes the printed Max#SAT counts (0.854 for C₁, 1 for C₂) against the exact values 1 + 1/√2 and 2. -/
public theorem QatlibQuantumCircuits.ModelCount25.example9_maxwmc_arithmetic_refutation : ¬ ModelCount25E002.Candidate := by
  intro hc
  exact ModelCount25E002Proof.sqrt_ne (by
    rw [← ModelCount25E002Proof.wmc_tau1]
    exact hc.1.1)

end E002

section E004

@[expose] public section

/-! # Erratum target e004: CB threshold of Proposition 11 vs Theorem 10

Zak, Mei, Lagniez and Laarman, arXiv:2508.00416v2.
Proposition 11 (p11-10), CB branch: existence of a d-depth circuit C₂ with
U_{C₂} ≃_ε U_{C₁} (Definition 3, Fid_J ≥ 1 - ε) iff the CB cyclic Max#SAT count c
satisfies (1/2^n)|c| > 1 - ε. Theorem 10 CB branch (p10-14) gives
Fid_J(U_{C₁}, U_{C₂}) = (1/4^n)|c|² = ((1/2^n)|c|)².

`Candidate` states the erratum proposition that Proposition 11's CB criterion is
not equivalent to the Definition 3 criterion on Proposition 11's parameter domain
(i.e. the printed biconditional fails for some legal input). The printed threshold
is kept verbatim inside the biconditional; the proposed repaired threshold is not
part of `Candidate`.
-/


noncomputable section

open Classical

namespace ModelCount25E004

open QatlibQuantumCircuits.ModelCount25

/-- Basis states of `n` qubits as length-`n` bit strings. -/
abbrev QState (n : ℕ) : Type := Fin n → Fin 2

/-- A single-qubit gate matrix. -/
abbrev Gate1 : Type := Matrix (Fin 2) (Fin 2) ℂ

/-- A two-qubit gate matrix with row/column index `(qubit_i, qubit_j)`. -/
abbrev Gate2 : Type := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

/-- `n`-qubit complex matrices. -/
abbrev MatOn (n : ℕ) : Type := Matrix (QState n) (QState n) ℂ

/-- Matrix of single-qubit gate `g` acting on qubit `i` (row = output, column = input). -/
def embed1 {n : ℕ} (g : Gate1) (i : Fin n) : MatOn n :=
  fun q q' => if (∀ j : Fin n, j ≠ i → q j = q' j) then g (q i) (q' i) else 0

/-- Matrix of two-qubit gate `g` acting on ordered qubit pair `(i, j)`. -/
def embed2 {n : ℕ} (g : Gate2) (i j : Fin n) : MatOn n :=
  fun q q' => if (∀ k : Fin n, k ≠ i → k ≠ j → q k = q' k) then g (q i, q j) (q' i, q' j) else 0

/-- Gate-selecting variables `p_{G,i}` and `p_{G,i,j}` (`i ≠ j`) of Eq. (7)-(9). -/
abbrev SelType (n : ℕ) (G1 : Finset Gate1) (G2 : Finset Gate2) : Type :=
  (↥G1 × Fin n) ⊕ (↥G2 × {p : Fin n × Fin n // p.1 ≠ p.2})

/-- Whether a selector variable belongs to the variable set `p⃗_i` of Eq. (9). -/
def touches {n : ℕ} {G1 : Finset Gate1} {G2 : Finset Gate2} (v : SelType n G1 G2) (i : Fin n) : Prop :=
  match v with
  | Sum.inl (_, j) => j = i
  | Sum.inr (_, p) => p.1.1 = i ∨ p.1.2 = i

/-- The variable set `p⃗_i` in Eq. (9). -/
def touchingVars (n : ℕ) (G1 : Finset Gate1) (G2 : Finset Gate2) (i : Fin n) :
    Finset (SelType n G1 G2) :=
  Finset.univ.filter (fun v => touches v i)

/-- `F_EXO` constraint of Eq. (9): exactly one variable in `p⃗_i` is true for each qubit `i`. -/
def EXO {n : ℕ} {G1 : Finset Gate1} {G2 : Finset Gate2} (τL : SelType n G1 G2 → Bool) : Prop :=
  ∀ i : Fin n, Finset.sum (touchingVars n G1 G2 i) (fun v => (τL v).toNat) = 1

/-- Transition matrix contributed by one selector variable. -/
def unitFactor {n : ℕ} {G1 : Finset Gate1} {G2 : Finset Gate2} (v : SelType n G1 G2) : MatOn n :=
  match v with
  | Sum.inl (g, i) => embed1 g.1 i
  | Sum.inr (g, p) => embed2 g.1 p.1.1 p.1.2

/-- Layer unitary determined by selected gates (`F_{G(1)}`, `F_{G(2)}`, parallel composition). -/
def layerUnitary {n : ℕ} {G1 : Finset Gate1} {G2 : Finset Gate2}
    (τL : SelType n G1 G2 → Bool) : MatOn n :=
  (Finset.univ.filter (fun v => τL v = true)).toList.foldl
    (fun acc v => acc * unitFactor (n := n) (G1 := G1) (G2 := G2) v) (1 : MatOn n)

/-- Circuit unitary `U_{D^{d-1}} ⋯ U_{D^0}` from chronological layer list `[L_0, ..., L_{d-1}]` (p4-1). -/
def circuitU2 {n : ℕ} (Ls : List (MatOn n)) : MatOn n :=
  Ls.foldl (fun acc u => u * acc) (1 : MatOn n)

/-- Unitary `U_{C₂}` decoded from `d` layer selector assignments `τP` (`t ∈ [d]`). -/
def candidateUnitary {n : ℕ} {G1 : Finset Gate1} {G2 : Finset Gate2} {d : ℕ}
    (τP : Fin d → (SelType n G1 G2 → Bool)) : MatOn n :=
  circuitU2 (n := n) (List.ofFn (fun t : Fin d => layerUnitary (n := n) (τP t)))

/-- Jamiolkowski fidelity `Fid_J(U, V) = (1/4^n)|tr(U† V)|²` (Theorem 10 CB, p10-14; Eq. (2), p4-3). -/
def fidJ {n : ℕ} (U V : MatOn n) : ℝ :=
  (1 / (4 : ℝ) ^ n) * ‖Matrix.trace (star U * V)‖ ^ 2

/--
Weighted model count of `Syn_{C,CB,G,C₁,d}` after fixing selector assignment `τP` on `P`
(Definition 1 on `F(A,B)`): `0` when `F_EXO` makes the formula unsatisfiable, and the closed
CB basis-path sum `closedWeight U_{C₂} U_{C₁}†` (Lemma 2, Eq. (12), Theorem 10 proof) otherwise.
-/
def cbWMC {n : ℕ} {G1 : Finset Gate1} {G2 : Finset Gate2} {d : ℕ}
    (U1 : MatOn n) (τP : Fin d → (SelType n G1 G2 → Bool)) : ℂ :=
  if (∀ t : Fin d, EXO (τP t)) then
    closedWeight (candidateUnitary (d := d) τP) (star U1)
  else
    0

/-- Left side of Proposition 11: existence of a `d`-layer circuit `C₂` over `G` with `Fid_J(U_{C₁}, U_{C₂}) ≥ 1 - ε`. -/
def approxSynthesisExists {n : ℕ} {G1 : Finset Gate1} {G2 : Finset Gate2} {d : ℕ}
    (U1 : MatOn n) (ε : ℝ) : Prop :=
  ∃ τP : Fin d → (SelType n G1 G2 → Bool),
    (∀ t : Fin d, EXO (τP t)) ∧ fidJ U1 (candidateUnitary (d := d) τP) ≥ 1 - ε

/--
Right side of Proposition 11 for `B = CB`: the `Max#SAT` maximizer's count `c` satisfies
`(1/2^n)|c| > 1 - ε`, with `Max#SAT` maximizing complex-weight counts by modulus `‖c‖`
(quantifying over maximizing `τP` is invariant for the modulus threshold).
-/
def prop11CBThreshold {n : ℕ} {G1 : Finset Gate1} {G2 : Finset Gate2} {d : ℕ}
    (U1 : MatOn n) (ε : ℝ) : Prop :=
  ∃ τP : Fin d → (SelType n G1 G2 → Bool),
    (∀ τP' : Fin d → (SelType n G1 G2 → Bool), ‖cbWMC U1 τP'‖ ≤ ‖cbWMC U1 τP‖) ∧
    (1 / (2 : ℝ) ^ n) * ‖cbWMC U1 τP‖ > 1 - ε

/-- Premises of Proposition 11 and Section 2.1/4: unitary gates and `U_{C₁}`, `I ∈ G(1)`, `ε ∈ (0,1]`. -/
def Prop11CBDomain {n : ℕ} (G1 : Finset Gate1) (G2 : Finset Gate2) (U1 : MatOn n) (ε : ℝ) : Prop :=
  (1 : Gate1) ∈ G1 ∧
  (∀ g ∈ G1, star g * g = 1 ∧ g * star g = 1) ∧
  (∀ g ∈ G2, star g * g = 1 ∧ g * star g = 1) ∧
  star U1 * U1 = 1 ∧ U1 * star U1 = 1 ∧
  0 < ε ∧ ε ≤ 1

/-- Erratum obligation e004: Proposition 11's CB biconditional fails on its stated domain. -/
def Candidate : Prop :=
  ∃ (n : ℕ) (G1 : Finset Gate1) (G2 : Finset Gate2) (U1 : MatOn n) (d : ℕ) (ε : ℝ),
    Prop11CBDomain G1 G2 U1 ε ∧
    ¬ (approxSynthesisExists (G1 := G1) (G2 := G2) (d := d) U1 ε ↔
       prop11CBThreshold (G1 := G1) (G2 := G2) (d := d) U1 ε)

end ModelCount25E004

end
end

namespace ModelCount25E004

open Classical
open scoped BigOperators
open QatlibQuantumCircuits.ModelCount25

noncomputable section

abbrev wG1 : Finset Gate1 := {1}
abbrev wG2 : Finset Gate2 := ∅
abbrev wSel : Type := SelType 2 wG1 wG2

def wQ0 : QState 2 := fun _ => 0
def wF : QState 2 → ℂ := fun q => if q = wQ0 then -1 else 1
def wU1 : MatOn 2 := Matrix.diagonal wF

abbrev wV (i : Fin 2) : wSel :=
  Sum.inl (⟨(1 : Gate1), Finset.mem_singleton_self (1 : Gate1)⟩, i)

def wTau0 : Fin 1 → (wSel → Bool) := fun _ _ => true

lemma embed1_one (i : Fin 2) : embed1 (1 : Gate1) i = (1 : MatOn 2) := by
  ext q q'
  simp only [embed1, Matrix.one_apply]
  by_cases hcond : ∀ j : Fin 2, j ≠ i → q j = q' j
  · rw [ite_eq_left hcond]
    by_cases hi : q i = q' i
    · have hfun : q = q' := by
        funext j
        by_cases hj : j = i
        · subst hj
          exact hi
        · exact hcond j hj
      rw [ite_eq_left hi, ite_eq_left hfun]
    · rw [ite_eq_right hi, ite_eq_right (fun h => hi (congrFun h i))]
  · rw [ite_eq_right hcond, ite_eq_right (fun h => hcond (fun j _ => congrFun h j))]

lemma unitFactor_one (v : wSel) : unitFactor v = (1 : MatOn 2) := by
  cases v with
  | inl p =>
      obtain ⟨g, i⟩ := p
      have hg : g.1 = 1 := Finset.mem_singleton.mp g.2
      show embed1 g.1 i = (1 : MatOn 2)
      rw [hg]
      exact embed1_one i
  | inr p =>
      obtain ⟨g, _⟩ := p
      exact absurd g.2 (Finset.notMem_empty _)

lemma layerUnitary_one (τL : wSel → Bool) : layerUnitary τL = (1 : MatOn 2) := by
  simp only [layerUnitary, unitFactor_one, mul_one]
  generalize ((Finset.univ.filter (fun v => τL v = true)).toList : List wSel) = l
  induction l with
  | nil => rfl
  | cons _x _xs ih => exact ih

lemma candidateUnitary_one (τP : Fin 1 → (wSel → Bool)) :
    candidateUnitary (d := 1) τP = (1 : MatOn 2) := by
  simp only [candidateUnitary, circuitU2, layerUnitary_one]
  have hof : List.ofFn (fun _ : Fin 1 => (1 : MatOn 2)) = [1] := by
    rw [List.ofFn_succ (n := 0), List.ofFn_zero]
  rw [hof]
  simp

lemma wF_star : ∀ q, star (wF q) = wF q := by
  intro q
  dsimp only [wF]
  by_cases h : q = wQ0
  · rw [ite_eq_left h, star_neg, star_one]
  · rw [ite_eq_right h, star_one]

lemma wF_sq : ∀ q, wF q * wF q = 1 := by
  intro q
  by_cases h : q = wQ0
  · norm_num [wF, h]
  · norm_num [wF, h]

lemma wU1_star : star wU1 = wU1 := by
  ext i j
  simp only [wU1, Matrix.star_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h
    rw [ite_eq_left rfl]
    exact wF_star _
  · rw [ite_eq_right (Ne.symm h), ite_eq_right h, star_zero]

lemma wU1_unitary : star wU1 * wU1 = 1 ∧ wU1 * star wU1 = 1 := by
  have hmul : wU1 * wU1 = 1 := by
    simp only [wU1, Matrix.diagonal_mul_diagonal]
    have hfun : (fun i => wF i * wF i) = (fun _ => (1 : ℂ)) := funext wF_sq
    rw [hfun]
    exact Matrix.diagonal_one
  rw [wU1_star]
  exact ⟨hmul, hmul⟩

lemma wF_sum : ∑ q : QState 2, wF q = 2 := by
  have hfeq : ∀ q : QState 2, wF q = 1 - (if q = wQ0 then (2 : ℂ) else 0) := by
    intro q
    by_cases h : q = wQ0
    · norm_num [wF, h]
    · norm_num [wF, h]
  have h1 : (∑ _q : QState 2, (1 : ℂ)) = (Fintype.card (QState 2) : ℂ) := by simp
  have h2 : (∑ q : QState 2, (if q = wQ0 then (2 : ℂ) else 0)) = (2 : ℂ) := by simp
  have hcard : Fintype.card (QState 2) = 4 := by decide
  calc
    ∑ q : QState 2, wF q = ∑ q : QState 2, (1 - (if q = wQ0 then (2 : ℂ) else 0)) :=
      Finset.sum_congr rfl (fun q _ => hfeq q)
    _ = 2 := by
      rw [Finset.sum_sub_distrib, h1, h2, hcard]
      norm_num

lemma wU1_trace : Matrix.trace wU1 = (2 : ℂ) := by
  simp only [wU1, Matrix.trace_diagonal]
  exact wF_sum

lemma fidJ_wU1_one : fidJ wU1 (1 : MatOn 2) = (1 / 4 : ℝ) := by
  simp only [fidJ, mul_one, wU1_star, wU1_trace]
  norm_num

lemma cbWMC_w (τP : Fin 1 → (wSel → Bool)) :
    cbWMC wU1 τP = if (∀ t : Fin 1, EXO (τP t)) then (2 : ℂ) else 0 := by
  simp only [cbWMC, candidateUnitary_one, closedWeight_eq_trace, one_mul, wU1_star, wU1_trace]

lemma norm_cbWMC_w (τP : Fin 1 → (wSel → Bool)) :
    ‖cbWMC wU1 τP‖ = if (∀ t : Fin 1, EXO (τP t)) then (2 : ℝ) else 0 := by
  rw [cbWMC_w]
  by_cases h : ∀ t : Fin 1, EXO (τP t)
  · simp [h]
  · simp [h]

lemma wTouchingVars (i : Fin 2) : touchingVars 2 wG1 wG2 i = {wV i} := by
  ext v
  simp only [touchingVars, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro ht
    cases v with
    | inl p =>
        obtain ⟨g, j⟩ := p
        have hj : j = i := ht
        have hg : g = (⟨(1 : Gate1), Finset.mem_singleton_self (1 : Gate1)⟩ : ↥wG1) :=
          Subtype.ext (Finset.mem_singleton.mp g.2)
        have hpair : (g, j) = (⟨(1 : Gate1), Finset.mem_singleton_self (1 : Gate1)⟩, i) :=
          Prod.ext hg hj
        exact congrArg Sum.inl hpair
    | inr p =>
        obtain ⟨g, _⟩ := p
        exact absurd g.2 (Finset.notMem_empty _)
  · intro hv
    rw [hv]
    rfl

lemma wEXO {τL : wSel → Bool} : EXO τL ↔ ∀ i : Fin 2, τL (wV i) = true := by
  simp only [EXO, wTouchingVars, Finset.sum_singleton, Bool.toNat_eq_one]

lemma wTau0_exo : ∀ t : Fin 1, EXO (wTau0 t) := by
  intro t
  rw [wEXO]
  intro i
  rfl

lemma domain_w : Prop11CBDomain wG1 wG2 wU1 (2 / 3) := by
  refine ⟨?_, ?_, ?_, wU1_unitary.1, wU1_unitary.2, ?_, ?_⟩
  · exact Finset.mem_singleton_self (1 : Gate1)
  · intro g hg
    have hg' : g = 1 := Finset.mem_singleton.mp hg
    subst hg'
    simp
  · intro g hg
    exact absurd hg (Finset.notMem_empty _)
  · norm_num
  · norm_num

lemma not_approx : ¬ approxSynthesisExists (G1 := wG1) (G2 := wG2) (d := 1) wU1 (2 / 3) := by
  intro hex
  obtain ⟨τP, _, hfid⟩ := hex
  rw [candidateUnitary_one, fidJ_wU1_one] at hfid
  norm_num at hfid

lemma threshold_w : prop11CBThreshold (G1 := wG1) (G2 := wG2) (d := 1) wU1 (2 / 3) := by
  refine ⟨wTau0, ?_, ?_⟩
  · intro τP'
    rw [norm_cbWMC_w, norm_cbWMC_w, ite_eq_left wTau0_exo]
    by_cases h : ∀ t : Fin 1, EXO (τP' t)
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]
      norm_num
  · rw [norm_cbWMC_w, ite_eq_left wTau0_exo]
    norm_num

end

end ModelCount25E004

/-- Confirmed erratum e003 (§5, p. 11, Proposition 11): proves the computational-basis threshold |c|/2ⁿ > 1 − ε is not equivalent to the fidelity threshold Fid_J ≥ 1 − ε (missing square and strict inequality). -/
public theorem QatlibQuantumCircuits.ModelCount25.prop11_cb_threshold_inequivalence : ModelCount25E004.Candidate := by
  refine ⟨2, ModelCount25E004.wG1, ModelCount25E004.wG2, ModelCount25E004.wU1, 1, 2 / 3,
    ModelCount25E004.domain_w, ?_⟩
  intro hiff
  exact ModelCount25E004.not_approx (hiff.mpr ModelCount25E004.threshold_w)

end E004

section C011

@[expose] public section

/-!
# The unnormalized circuit-fidelity chain after Theorem 10

Zak, Mei, Lagniez and Laarman, arXiv:2508.00416v2, p. 11,
paragraph after the proof of Theorem 10, read using Eq. (2) on p. 4.
The original equalities are retained without restoring normalization.
-/


namespace QatlibQuantumCircuits.ModelCount25.CircuitFidelityChain

open scoped BigOperators
open Matrix

/-- The entries of `(U ⊗ I) |Ψₙ⟩` in the computational basis. -/
noncomputable def jamiołkowskiState (n : ℕ)
    (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    Matrix (Fin (2 ^ n) × Fin (2 ^ n)) (Fin 1) ℂ :=
  Matrix.of fun x _ =>
    ((Real.sqrt (2 ^ n) : ℝ) : ℂ)⁻¹ * U x.1 x.2

/-- The squared overlap from Eq. (2), `Fid_J(U,V) = |⟨φ_U|φ_V⟩|²`. -/
noncomputable def jamiołkowskiFidelity (n : ℕ)
    (U V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) : ℝ :=
  Complex.normSq (∑ x : Fin (2 ^ n) × Fin (2 ^ n),
    star (jamiołkowskiState n U x 0) * jamiołkowskiState n V x 0)

/-- The complete chain asserted on p. 11, with the real fidelity embedded
into `ℂ` only to make its proposed equality with the complex trace typed. -/
def Candidate : Prop :=
  ∀ (n : ℕ)
    (U : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ),
    Uᴴ * U = 1 → U * Uᴴ = 1 →
    Vᴴ * V = 1 → V * Vᴴ = 1 →
    ((jamiołkowskiFidelity n U V : ℝ) : ℂ) =
        Matrix.trace (Uᴴ * V) ∧
    Matrix.trace (Uᴴ * V) = Matrix.trace (V * Uᴴ) ∧
    Matrix.trace (V * Uᴴ) =
      ((jamiołkowskiFidelity n 1 (V * Uᴴ) : ℝ) : ℂ)

end QatlibQuantumCircuits.ModelCount25.CircuitFidelityChain

end

/-- Confirmed erratum e004 (§5, p. 11, paragraph after Theorem 10): refutes the unnormalized equality Fid_J(U, V) = Tr(U† V) = Fid_J(I, V U†) (missing 1/4ⁿ and |·|²). -/
public theorem QatlibQuantumCircuits.ModelCount25.circuit_fidelity_unnormalized_trace_refutation :
    ¬ QatlibQuantumCircuits.ModelCount25.CircuitFidelityChain.Candidate := by
  intro h
  have hchain :=
    h 2 1 1 (by simp) (by simp) (by simp) (by simp)
  have hfirst := hchain.1
  norm_num [QatlibQuantumCircuits.ModelCount25.CircuitFidelityChain.jamiołkowskiFidelity,
    QatlibQuantumCircuits.ModelCount25.CircuitFidelityChain.jamiołkowskiState,
    Complex.normSq, Matrix.trace, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, Fin.sum_univ_succ, Fintype.sum_prod_type] at hfirst

end C011

section C008

@[expose] public section

/-!
# Exact synthesis with the linear-cyclic PB encoding (Proposition 8, E = LC, B = PB)

Zak, Mei, Lagniez and Laarman, arXiv:2508.00416v2.
Target claim c008: Equations (7)-(13), Definition 1, Section 2.1/2.3, and Proposition 8
specialized to E = LC and B = PB, where the constant is c = 2 * n.
-/


namespace ModelCount25C008

open scoped BigOperators

/-- Per-qubit Pauli label bits `(x, z)` in the PB basis: `(0,0) = I`, `(1,0) = X`,
`(1,1) = Y`, `(0,1) = Z` (Section 2.3, page 5). -/
abbrev PBPair : Type := Bool × Bool

/-- Single-qubit Pauli matrix indexed by its PB bits `(x, z)`. -/
def pauli1Mat (xz : PBPair) : Matrix Bool Bool ℂ :=
  match xz.1, xz.2 with
  | false, false => fun r c => if r = c then (1 : ℂ) else 0
  | true, false => fun r c => if r = c then (0 : ℂ) else 1
  | true, true => fun r c => if r = c then (0 : ℂ) else if r then Complex.I else -Complex.I
  | false, true => fun r c => if r = c then (if r then (-1 : ℂ) else 1) else 0

/-- n-qubit Pauli matrix with per-qubit PB bits `l`. -/
def pauliMatN {n : ℕ} (l : Fin n → PBPair) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun r c => ∏ i : Fin n, pauli1Mat (l i) (r i) (c i)

/-- Two-qubit Pauli matrix on ordered wires, indexed by `(bits wire 1, bits wire 2)`. -/
def pauli2Mat (l : PBPair × PBPair) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  fun r c => pauli1Mat l.1 r.1 c.1 * pauli1Mat l.2 r.2 c.2

/-- Pauli expansion coefficient of `P_b` in `U P_a U†` for an n-qubit unitary `U`. -/
noncomputable def pauliCoeffN {n : ℕ} (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (b a : Fin n → PBPair) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ *
    (Matrix.trace (pauliMatN b * U * pauliMatN a * Matrix.conjTranspose U)).re

/-- Pauli expansion coefficient of `P_b` in `U P_a U†` for a one-qubit unitary `U`. -/
noncomputable def pauliCoeff1 (U : Matrix Bool Bool ℂ) (b a : PBPair) : ℝ :=
  (1 / 2 : ℝ) * (Matrix.trace (pauli1Mat b * U * pauli1Mat a * Matrix.conjTranspose U)).re

/-- Pauli expansion coefficient of `P_b` in `U P_a U†` for a two-qubit unitary `U`. -/
noncomputable def pauliCoeff2 (U : Matrix (Bool × Bool) (Bool × Bool) ℂ) (b a : PBPair × PBPair) : ℝ :=
  (1 / 4 : ℝ) *
    (Matrix.trace (pauli2Mat b * U * pauli2Mat a * Matrix.conjTranspose U)).re

/-- A PB unitary-encoding package (Section 2.3): for the input inverse `U_{C1}^†`
and for each local gate unitary, a Boolean gate formula `f` on input/output PB bits
and private auxiliary variables, together with per-variable real weights `w`.
The PB basis variables `x_i, z_i` are unbiased and gate selectors have weight 1. -/
structure PBPack (n : ℕ) where
  AuxIn : Type
  Aux1 : Matrix Bool Bool ℂ → Type
  Aux2 : Matrix (Bool × Bool) (Bool × Bool) ℂ → Type
  fIn : (Fin n → PBPair) → (Fin n → PBPair) → (AuxIn → Bool) → Prop
  wIn : AuxIn → Bool → ℝ
  f1 : (g : Matrix Bool Bool ℂ) → PBPair → PBPair → (Aux1 g → Bool) → Prop
  w1 : (g : Matrix Bool Bool ℂ) → Aux1 g → Bool → ℝ
  f2 : (g : Matrix (Bool × Bool) (Bool × Bool) ℂ) →
    (PBPair × PBPair) → (PBPair × PBPair) → (Aux2 g → Bool) → Prop
  w2 : (g : Matrix (Bool × Bool) (Bool × Bool) ℂ) → Aux2 g → Bool → ℝ

/-- Local PB strong-simulation specification (Lemma 2 applied to Pauli basis inputs):
for fixed input bits `a` and output bits `b`, the weighted sum over auxiliary
assignments of `f` equals the Pauli coefficient of `b` in `U P_a U†`. -/
noncomputable def PBSpec (n : ℕ) (P : PBPack n)
    (G1 : Finset (Matrix Bool Bool ℂ))
    (G2 : Finset (Matrix (Bool × Bool) (Bool × Bool) ℂ))
    [Fintype P.AuxIn] [∀ g, Fintype (P.Aux1 g)] [∀ g, Fintype (P.Aux2 g)]
    (U1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop := by
  classical
  exact
    (∀ (a b : Fin n → PBPair),
      (∑ u : P.AuxIn → Bool,
        if P.fIn a b u then ∏ v : P.AuxIn, P.wIn v (u v) else (0 : ℝ)) =
        pauliCoeffN (Matrix.conjTranspose U1) b a) ∧
    (∀ (g : ↥G1) (a b : PBPair),
      (∑ u : P.Aux1 g.1 → Bool,
        if P.f1 g.1 a b u then ∏ v : P.Aux1 g.1, P.w1 g.1 v (u v) else (0 : ℝ)) =
        pauliCoeff1 g.1 b a) ∧
    (∀ (g : ↥G2) (a b : PBPair × PBPair),
      (∑ u : P.Aux2 g.1 → Bool,
        if P.f2 g.1 a b u then ∏ v : P.Aux2 g.1, P.w2 g.1 v (u v) else (0 : ℝ)) =
        pauliCoeff2 g.1 b a)

/-- Ordered two-qubit wire pairs `(i, j)` with `i ≠ j` for `p⃗(2)` (Eq. 8). -/
abbrev PairIdx (n : ℕ) : Type := {ij : Fin n × Fin n // ij.1 ≠ ij.2}

/-- First wire of an ordered pair index. -/
def pairFst {n : ℕ} (ij : PairIdx n) : Fin n := (ij.1).1

/-- Second wire of an ordered pair index. -/
def pairSnd {n : ℕ} (ij : PairIdx n) : Fin n := (ij.1).2

/-- Gate-selecting variable identifiers of one layer:
`p_{G,i}` for `G ∈ G(1)`, and `p_{G,i,j}` for `G ∈ G(2)` and `i ≠ j` (page 8). -/
abbrev SelIdx (G1 : Finset (Matrix Bool Bool ℂ))
    (G2 : Finset (Matrix (Bool × Bool) (Bool × Bool) ℂ)) (n : ℕ) : Type :=
  (↥G1 × Fin n) ⊕ (↥G2 × PairIdx n)

/-- Whether selector variable `v` belongs to `p⃗_i` in Eq. (9):
unary `p_{G,i}` belongs to `p⃗_i`; binary `p_{G,a,b}` belongs to both `p⃗_a` and `p⃗_b`
(see `p⃗_i` on page 9 and Example 7). -/
def touches {n : ℕ} {G1 : Finset (Matrix Bool Bool ℂ)}
    {G2 : Finset (Matrix (Bool × Bool) (Bool × Bool) ℂ)}
    (v : SelIdx G1 G2 n) (i : Fin n) : Prop :=
  match v with
  | Sum.inl gi => gi.2 = i
  | Sum.inr gp => pairFst gp.2 = i ∨ pairSnd gp.2 = i

/-- Exactly one selector variable in `p⃗_i` is true (`EXO` on page 8, Eq. 9). -/
def exoAt {n : ℕ} {G1 : Finset (Matrix Bool Bool ℂ)}
    {G2 : Finset (Matrix (Bool × Bool) (Bool × Bool) ℂ)}
    (sel : SelIdx G1 G2 n → Bool) (i : Fin n) : Prop :=
  (∃ v : SelIdx G1 G2 n, touches v i ∧ sel v = true) ∧
    ∀ u v : SelIdx G1 G2 n, touches u i → touches v i → sel u = true → sel v = true → u = v

/-- `F_EXO` (Eq. 9). -/
def exoFormula {n : ℕ} {G1 : Finset (Matrix Bool Bool ℂ)}
    {G2 : Finset (Matrix (Bool × Bool) (Bool × Bool) ℂ)}
    (sel : SelIdx G1 G2 n → Bool) : Prop :=
  ∀ i : Fin n, exoAt sel i

/-- Layer encoding `F_{D,G}` of Eq. (10): conjunction of Eq. (7), Eq. (8), and Eq. (9). -/
def layerFormula (n : ℕ) (G1 : Finset (Matrix Bool Bool ℂ))
    (G2 : Finset (Matrix (Bool × Bool) (Bool × Bool) ℂ)) (P : PBPack n)
    (sel : SelIdx G1 G2 n → Bool) (q q' : Fin n → PBPair)
    (u1 : ∀ (g : ↥G1) (_i : Fin n), P.Aux1 g.1 → Bool)
    (u2 : ∀ (g : ↥G2) (_ij : PairIdx n), P.Aux2 g.1 → Bool) : Prop :=
  (∀ (g : ↥G1) (i : Fin n), sel (Sum.inl (g, i)) = true →
    P.f1 g.1 (q i) (q' i) (u1 g i)) ∧
  (∀ (g : ↥G2) (ij : PairIdx n), sel (Sum.inr (g, ij)) = true →
    P.f2 g.1 (q (pairFst ij), q (pairSnd ij)) (q' (pairFst ij), q' (pairSnd ij)) (u2 g ij)) ∧
  exoFormula sel

/-- Gate-selector assignment `τ` on `P = ⋃_{t ∈ [d]} p⃗^t` (page 9). -/
abbrev PVars (n d : ℕ) (G1 : Finset (Matrix Bool Bool ℂ))
    (G2 : Finset (Matrix (Bool × Bool) (Bool × Bool) ℂ)) : Type :=
  Fin d → (SelIdx G1 G2 n → Bool)

/-- `Syn_{C,PB,G,C1,d}(P,Q)` of Eq. (12) in PB:
`F_{U_{C1}^†}(q⃗, q⃗^0) ∧ ⋀_{t ∈ [d]} F_{D,G}(q⃗^t, q⃗^{t+1}, p⃗^t) ∧ (q⃗ ⇔ q⃗^d)`,
where `(q⃗ ⇔ q⃗^d)` in PB is `⋀_i (x_i ⇔ x'_i) ∧ (z_i ⇔ z'_i)` (page 8). -/
def synCFormula (n d : ℕ) (G1 : Finset (Matrix Bool Bool ℂ))
    (G2 : Finset (Matrix (Bool × Bool) (Bool × Bool) ℂ)) (P : PBPack n)
    (τP : PVars n d G1 G2) (qInit : Fin n → PBPair)
    (qs : Fin (d + 1) → (Fin n → PBPair)) (uIn : P.AuxIn → Bool)
    (us1 : ∀ (_t : Fin d) (g : ↥G1) (_i : Fin n), P.Aux1 g.1 → Bool)
    (us2 : ∀ (_t : Fin d) (g : ↥G2) (_ij : PairIdx n), P.Aux2 g.1 → Bool) : Prop :=
  P.fIn qInit (qs 0) uIn ∧
  (∀ t : Fin d, layerFormula n G1 G2 P (τP t) (qs t.castSucc) (qs t.succ) (us1 t) (us2 t)) ∧
  (∀ i : Fin n, qInit i = qs (Fin.last d) i)

/-- `F_{X_j}(q⃗)` bit assignment for `X_j` (`xz̄` at qubit `j`, `x̄z̄` elsewhere). -/
def xPauli (n : ℕ) (j : Fin n) : Fin n → PBPair :=
  fun k => if k = j then (true, false) else (false, false)

/-- `F_{Z_j}(q⃗)` bit assignment for `Z_j` (`x̄z` at qubit `j`, `x̄z̄` elsewhere). -/
def zPauli (n : ℕ) (j : Fin n) : Fin n → PBPair :=
  fun k => if k = j then (false, true) else (false, false)

/-- `⋁_{𝒫 ∈ {X_j, Z_j | j ∈ [n]}} F_𝒫(q⃗)` on the PB basis variables `q⃗`. -/
def lcInitialConstraint {n : ℕ} (qInit : Fin n → PBPair) : Prop :=
  (∃ j : Fin n, qInit = xPauli n j) ∨ (∃ j : Fin n, qInit = zPauli n j)

/-- `Syn_{LC,PB,G,C1,d}(P,Q)` of Eq. (13):
`(⋁_{𝒫 ∈ {X_j, Z_j | j ∈ [n]}} F_𝒫(q⃗)) ∧ Syn_{C,PB,G,C1,d}(P,Q)`. -/
def synLCFormula (n d : ℕ) (G1 : Finset (Matrix Bool Bool ℂ))
    (G2 : Finset (Matrix (Bool × Bool) (Bool × Bool) ℂ)) (P : PBPack n)
    (τP : PVars n d G1 G2) (qInit : Fin n → PBPair)
    (qs : Fin (d + 1) → (Fin n → PBPair)) (uIn : P.AuxIn → Bool)
    (us1 : ∀ (_t : Fin d) (g : ↥G1) (_i : Fin n), P.Aux1 g.1 → Bool)
    (us2 : ∀ (_t : Fin d) (g : ↥G2) (_ij : PairIdx n), P.Aux2 g.1 → Bool) : Prop :=
  lcInitialConstraint qInit ∧ synCFormula n d G1 G2 P τP qInit qs uIn us1 us2

/-- Assignments to `Q = q⃗ ∪ ⋃_{t ∈ [d+1]} q⃗^t ∪ u⃗^t` (page 9):
boundary bits `q⃗`, state bits `q⃗^0, ..., q⃗^d`, and all auxiliary variables. -/
abbrev QVars (n d : ℕ) (G1 : Finset (Matrix Bool Bool ℂ))
    (G2 : Finset (Matrix (Bool × Bool) (Bool × Bool) ℂ)) (P : PBPack n) : Type :=
  (Fin n → PBPair) ×
  (Fin (d + 1) → (Fin n → PBPair)) ×
  (P.AuxIn → Bool) ×
  (∀ (_t : Fin d) (g : ↥G1) (_i : Fin n), P.Aux1 g.1 → Bool) ×
  (∀ (_t : Fin d) (g : ↥G2) (_ij : PairIdx n), P.Aux2 g.1 → Bool)

/-- Product weight `W(assignment)` over all auxiliary variables in `Q`
(all `q` and `p` variables are unbiased with weight 1). -/
noncomputable def weightOf (n d : ℕ) (G1 : Finset (Matrix Bool Bool ℂ))
    (G2 : Finset (Matrix (Bool × Bool) (Bool × Bool) ℂ)) (P : PBPack n)
    [Fintype P.AuxIn] [∀ g, Fintype (P.Aux1 g)] [∀ g, Fintype (P.Aux2 g)]
    (uIn : P.AuxIn → Bool)
    (us1 : ∀ (_t : Fin d) (g : ↥G1) (_i : Fin n), P.Aux1 g.1 → Bool)
    (us2 : ∀ (_t : Fin d) (g : ↥G2) (_ij : PairIdx n), P.Aux2 g.1 → Bool) : ℝ :=
  (∏ v : P.AuxIn, P.wIn v (uIn v)) *
    (∏ t : Fin d, ∏ g : ↥G1, ∏ i : Fin n, ∏ a : P.Aux1 g.1,
      P.w1 g.1 a (us1 t g i a)) *
    (∏ t : Fin d, ∏ g : ↥G2, ∏ ij : PairIdx n, ∏ a : P.Aux2 g.1,
      P.w2 g.1 a (us2 t g ij a))

/-- Weighted model count `#SAT_W(Syn_{LC,PB,G,C1,d}(P,Q))` with `P` fixed to `τP`,
summing weights over all satisfying assignments to `Q` (Section 2.2, Definition 1). -/
noncomputable def wmc (n d : ℕ) (G1 : Finset (Matrix Bool Bool ℂ))
    (G2 : Finset (Matrix (Bool × Bool) (Bool × Bool) ℂ)) (P : PBPack n)
    [hIn : Fintype P.AuxIn] [hA1 : ∀ g, Fintype (P.Aux1 g)] [hA2 : ∀ g, Fintype (P.Aux2 g)]
    (τP : PVars n d G1 G2) : ℝ := by
  classical
  let fPair : Fintype PBPair := inferInstance
  let fQLabel : Fintype (Fin n → PBPair) :=
    @Pi.instFintype (Fin n) (fun _ => PBPair) inferInstance inferInstance (fun _ => fPair)
  let fQs : Fintype (Fin (d + 1) → (Fin n → PBPair)) :=
    @Pi.instFintype (Fin (d + 1)) (fun _ => Fin n → PBPair) inferInstance inferInstance
      (fun _ => fQLabel)
  let fIn : Fintype (P.AuxIn → Bool) :=
    @Pi.instFintype P.AuxIn (fun _ => Bool) (Classical.typeDecidableEq _) hIn
      (fun _ => inferInstance)
  let fUs1 : Fintype (∀ (_t : Fin d) (g : ↥G1) (_i : Fin n), P.Aux1 g.1 → Bool) :=
    @Pi.instFintype (Fin d) (fun _t => ∀ (g : ↥G1) (_i : Fin n), P.Aux1 g.1 → Bool)
      inferInstance inferInstance
      (fun _t => @Pi.instFintype ↥G1 (fun g => ∀ (_i : Fin n), P.Aux1 g.1 → Bool)
        (Classical.typeDecidableEq _) inferInstance
        (fun g => @Pi.instFintype (Fin n) (fun _i => P.Aux1 g.1 → Bool) inferInstance inferInstance
          (fun _i => @Pi.instFintype (P.Aux1 g.1) (fun _ => Bool) (Classical.typeDecidableEq _)
            (hA1 g.1) (fun _ => inferInstance))))
  let fUs2 : Fintype (∀ (_t : Fin d) (g : ↥G2) (_ij : PairIdx n), P.Aux2 g.1 → Bool) :=
    @Pi.instFintype (Fin d) (fun _t => ∀ (g : ↥G2) (_ij : PairIdx n), P.Aux2 g.1 → Bool)
      inferInstance inferInstance
      (fun _t => @Pi.instFintype ↥G2 (fun g => ∀ (_ij : PairIdx n), P.Aux2 g.1 → Bool)
        (Classical.typeDecidableEq _) inferInstance
        (fun g => @Pi.instFintype (PairIdx n) (fun _ij => P.Aux2 g.1 → Bool)
          (Classical.typeDecidableEq _) inferInstance
          (fun _ij => @Pi.instFintype (P.Aux2 g.1) (fun _ => Bool) (Classical.typeDecidableEq _)
            (hA2 g.1) (fun _ => inferInstance))))
  letI fq : Fintype (QVars n d G1 G2 P) :=
    @instFintypeProd _ _ fQLabel
      (@instFintypeProd _ _ fQs (@instFintypeProd _ _ fIn (@instFintypeProd _ _ fUs1 fUs2)))
  exact ∑ qv : QVars n d G1 G2 P,
    if synLCFormula n d G1 G2 P τP qv.1 qv.2.1 qv.2.2.1 qv.2.2.2.1 qv.2.2.2.2 then
      weightOf n d G1 G2 P qv.2.2.1 qv.2.2.2.1 qv.2.2.2.2
    else 0

/-- Proposition 8's oracle output equation `Max#SAT_W(Syn) = (c, τ(P))` with `c = 2n`:
`τP` attains weighted model count `2n` and no assignment to `P` exceeds `2n`
(tuple written in Proposition 8's order `(c, τ(P))`, with `τ(P)` a maximizer). -/
def AtMaxLC (n d : ℕ) (G1 : Finset (Matrix Bool Bool ℂ))
    (G2 : Finset (Matrix (Bool × Bool) (Bool × Bool) ℂ)) (P : PBPack n)
    [Fintype P.AuxIn] [∀ g, Fintype (P.Aux1 g)] [∀ g, Fintype (P.Aux2 g)]
    (τP : PVars n d G1 G2) : Prop :=
  wmc n d G1 G2 P τP = (2 * (n : ℝ)) ∧
    ∀ τP' : PVars n d G1 G2, wmc n d G1 G2 P τP' ≤ (2 * (n : ℝ))

/-- A placed gate in a layer over the target gate set `G = G(1) ∪ G(2)`:
either a one-qubit gate on qubit `i` or a two-qubit gate on ordered wires `(i, j)`. -/
inductive PlacedGate (G1 : Finset (Matrix Bool Bool ℂ))
    (G2 : Finset (Matrix (Bool × Bool) (Bool × Bool) ℂ)) (n : ℕ) where
  | unary (g : ↥G1) (i : Fin n)
  | binary (g : ↥G2) (i j : Fin n)

/-- Qubits acted on by a placed gate. -/
def placedSupport {n : ℕ} {G1 : Finset (Matrix Bool Bool ℂ)}
    {G2 : Finset (Matrix (Bool × Bool) (Bool × Bool) ℂ)} :
    PlacedGate G1 G2 n → Finset (Fin n)
  | .unary _ i => {i}
  | .binary _ i j => {i, j}

/-- Valid layer in `D_n` over `G` (page 3 and page 8): gates in `G`, distinct wires in
each two-qubit gate, and pairwise disjoint supports (each qubit has at most one gate). -/
def ValidLayer {n : ℕ} {G1 : Finset (Matrix Bool Bool ℂ)}
    {G2 : Finset (Matrix (Bool × Bool) (Bool × Bool) ℂ)}
    (D : Finset (PlacedGate G1 G2 n)) : Prop :=
  (∀ p ∈ D, match p with
    | PlacedGate.unary _ _ => True
    | PlacedGate.binary _ i j => i ≠ j) ∧
  (∀ p ∈ D, ∀ q ∈ D, p ≠ q → Disjoint (placedSupport p) (placedSupport q))

/-- Local matrix entry of a placed gate between full basis labels `r` and `c`. -/
def localEntry {n : ℕ} {G1 : Finset (Matrix Bool Bool ℂ)}
    {G2 : Finset (Matrix (Bool × Bool) (Bool × Bool) ℂ)}
    (p : PlacedGate G1 G2 n) (r c : Fin n → Bool) : ℂ :=
  match p with
  | .unary g i => g.1 (r i) (c i)
  | .binary g i j => g.1 (r i, r j) (c i, c j)

/-- Unitary matrix `U_D` of a layer: local gate entries on their supports and identity
outside the layer's total support (equals the product of local gate matrices on valid layers). -/
noncomputable def layerMat {n : ℕ} {G1 : Finset (Matrix Bool Bool ℂ)}
    {G2 : Finset (Matrix (Bool × Bool) (Bool × Bool) ℂ)}
    (D : Finset (PlacedGate G1 G2 n)) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := by
  classical
  exact fun r c =>
    if (∀ k : Fin n, (∀ p ∈ D, k ∉ placedSupport p) → r k = c k) then
      ∏ p ∈ D, localEntry p r c
    else 0

/-- Circuit unitary `U_C = U_{D^{d-1}} ⋯ U_{D^0}` for `C = (D^0, ..., D^{d-1})` (page 4). -/
noncomputable def circuitUnitary {n : ℕ} {G1 : Finset (Matrix Bool Bool ℂ)}
    {G2 : Finset (Matrix (Bool × Bool) (Bool × Bool) ℂ)} :
    (d : ℕ) → (Fin d → Finset (PlacedGate G1 G2 n)) →
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | 0, _ => 1
  | d + 1, L => layerMat (L (Fin.last d)) * circuitUnitary d (fun t : Fin d => L t.castSucc)

/-- Decode a layer from its gate-selector assignment: the set of placed gates whose
selectors are true under `sel`. -/
noncomputable def decodeLayer {n : ℕ} {G1 : Finset (Matrix Bool Bool ℂ)}
    {G2 : Finset (Matrix (Bool × Bool) (Bool × Bool) ℂ)}
    (sel : SelIdx G1 G2 n → Bool) : Finset (PlacedGate G1 G2 n) := by
  classical
  exact
    ((Finset.univ : Finset (↥G1 × Fin n)).filter (fun gi => sel (Sum.inl gi) = true)).image
      (fun gi => PlacedGate.unary gi.1 gi.2) ∪
    ((Finset.univ : Finset (↥G2 × PairIdx n)).filter (fun gp => sel (Sum.inr gp) = true)).image
      (fun gp => PlacedGate.binary gp.1 (pairFst gp.2) (pairSnd gp.2))

/-- Decode `d` layers from `τ(P)`. -/
noncomputable def decodeCircuit {n d : ℕ} {G1 : Finset (Matrix Bool Bool ℂ)}
    {G2 : Finset (Matrix (Bool × Bool) (Bool × Bool) ℂ)}
    (τP : PVars n d G1 G2) : Fin d → Finset (PlacedGate G1 G2 n) :=
  fun t => decodeLayer (τP t)

/-- Exact unitary equivalence `U ≡ V` up to global phase `λ` with `|λ|^2 = 1` (Eq. 2 context, page 6). -/
def UEquiv {n : ℕ} (U V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  ∃ lam : ℂ, Complex.normSq lam = 1 ∧ U = lam • V

/-- Left-hand side of Proposition 8 at depth `d`: there exists a circuit `C2 = (D^0, ..., D^{d-1})`
of `d` valid layers over the target gate set `G` with `U_{C1} ≡ U_{C2}` (Eq. 3 and Prop. 8). -/
def ExistsDepthCircuit {n : ℕ} (G1 : Finset (Matrix Bool Bool ℂ))
    (G2 : Finset (Matrix (Bool × Bool) (Bool × Bool) ℂ))
    (U1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (d : ℕ) : Prop :=
  ∃ C2 : Fin d → Finset (PlacedGate G1 G2 n),
    (∀ t : Fin d, ValidLayer (C2 t)) ∧ UEquiv U1 (circuitUnitary d C2)

/-- Fixed-depth content of Proposition 8 for `E = LC, B = PB`: the synthesis `iff` at
`c = 2n`, together with the statement that any maximizing assignment `τ(P)` attaining
`c = 2n` directly determines an exact valid `d`-layer output circuit via gate selectors. -/
def FixedDepthClaim (n d : ℕ) (G1 : Finset (Matrix Bool Bool ℂ))
    (G2 : Finset (Matrix (Bool × Bool) (Bool × Bool) ℂ)) (P : PBPack n)
    [Fintype P.AuxIn] [∀ g, Fintype (P.Aux1 g)] [∀ g, Fintype (P.Aux2 g)]
    (U1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  (ExistsDepthCircuit G1 G2 U1 d ↔
    ∃ τP : PVars n d G1 G2, AtMaxLC n d G1 G2 P τP) ∧
  (∀ τP : PVars n d G1 G2, AtMaxLC n d G1 G2 P τP →
    (∀ t : Fin d, ValidLayer (decodeLayer (τP t))) ∧
    UEquiv U1 (circuitUnitary d (decodeCircuit τP)))

/-- Incremental depth search (page 7 Eq. 3, page 9 "Encoding exact synthesis", claim c008):
if an exact synthesis circuit over `G` exists at some finite depth, the first depth `dmin`
at which MWMC reports `(2n, τ(P))` has no MWMC success at any smaller depth and no exact
synthesis circuit over `G` with fewer layers `d < dmin` (so the decoded `C2` is depth-optimal). -/
def DepthOptClaim (n : ℕ) (G1 : Finset (Matrix Bool Bool ℂ))
    (G2 : Finset (Matrix (Bool × Bool) (Bool × Bool) ℂ)) (P : PBPack n)
    [Fintype P.AuxIn] [∀ g, Fintype (P.Aux1 g)] [∀ g, Fintype (P.Aux2 g)]
    (U1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  (∃ d0 : ℕ, ExistsDepthCircuit G1 G2 U1 d0) →
    ∃ dmin : ℕ,
      (∃ τP : PVars n dmin G1 G2, AtMaxLC n dmin G1 G2 P τP) ∧
      (∀ d : ℕ, d < dmin → ¬ ∃ τP : PVars n d G1 G2, AtMaxLC n d G1 G2 P τP) ∧
      (∀ d : ℕ, d < dmin → ¬ ExistsDepthCircuit G1 G2 U1 d)

/-- Claim c008: Proposition 8 for linear-cyclic (`E = LC`) PB (`B = PB`) exact synthesis,
with `Syn` from Eq. (12)-(13), `c = 2n`, output decoded from `τ(P)`, and depth optimality
by increasing `d`. -/
def Candidate : Prop :=
  ∀ (n : ℕ) (G1 : Finset (Matrix Bool Bool ℂ))
    (G2 : Finset (Matrix (Bool × Bool) (Bool × Bool) ℂ))
    (U1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
    (1 : Matrix Bool Bool ℂ) ∈ G1 →
    (∀ g ∈ G1, Matrix.conjTranspose g * g = 1 ∧ g * Matrix.conjTranspose g = 1) →
    (∀ g ∈ G2, Matrix.conjTranspose g * g = 1 ∧ g * Matrix.conjTranspose g = 1) →
    (Matrix.conjTranspose U1 * U1 = 1 ∧ U1 * Matrix.conjTranspose U1 = 1) →
    ∀ (P : PBPack n), ∀ [Fintype P.AuxIn] [∀ g, Fintype (P.Aux1 g)] [∀ g, Fintype (P.Aux2 g)],
      PBSpec n P G1 G2 U1 →
      (∀ d : ℕ, FixedDepthClaim n d G1 G2 P U1) ∧ DepthOptClaim n G1 G2 P U1

end ModelCount25C008

end

namespace ModelCount25C008Refute

open scoped BigOperators Classical
open ModelCount25C008

lemma sum_equiv_bridge {α β M : Type*} [AddCommMonoid M] (iα : Fintype α) (iβ : Fintype β)
    (e : α ≃ β) (f : α → M) (g : β → M) (h : ∀ x, f x = g (e x)) :
    (∑ x ∈ (@Finset.univ α iα), f x) = ∑ y ∈ (@Finset.univ β iβ), g y := by
  let _ := iα
  let _ := iβ
  exact Fintype.sum_equiv e f g h

lemma sum_bool_add {M : Type*} [AddCommMonoid M] (iB : Fintype Bool) (f : Bool → M) :
    (∑ b ∈ (@Finset.univ Bool iB), f b) = f false + f true := by
  have h : (@Finset.univ Bool iB) = {false, true} := by
    apply Finset.ext
    intro b
    cases b <;> simp
  rw [h, Finset.sum_insert (by simp), Finset.sum_singleton]

lemma sum_unit_bool {M : Type*} [AddCommMonoid M] (iU : Fintype (Unit → Bool))
    (f : (Unit → Bool) → M) :
    (∑ u ∈ (@Finset.univ (Unit → Bool) iU), f u) = f (fun _ => false) + f (fun _ => true) := by
  have h1 : (∑ u ∈ (@Finset.univ (Unit → Bool) iU), f u) = ∑ b : Bool, f (fun _ => b) := by
    apply sum_equiv_bridge iU (inferInstance : Fintype Bool)
      (Equiv.funUnique Unit Bool) f (fun b => f (fun _ => b))
    intro u
    apply congrArg f
    funext i
    show u i = u default
    exact congrArg u (Subsingleton.elim i default)
  rw [h1]
  exact sum_bool_add _ _

lemma sum_fin1bool {M : Type*} [AddCommMonoid M] (iF : Fintype (Fin 1 → Bool))
    (f : (Fin 1 → Bool) → M) :
    (∑ r ∈ (@Finset.univ (Fin 1 → Bool) iF), f r) = f (fun _ => false) + f (fun _ => true) := by
  have h1 : (∑ r ∈ (@Finset.univ (Fin 1 → Bool) iF), f r) = ∑ b : Bool, f (fun _ => b) := by
    apply sum_equiv_bridge iF (inferInstance : Fintype Bool)
      (Equiv.funUnique (Fin 1) Bool) f (fun b => f (fun _ => b))
    intro u
    apply congrArg f
    funext i
    show u i = u default
    exact congrArg u (Subsingleton.elim i default)
  rw [h1]
  exact sum_bool_add _ _

lemma prod_unit {M : Type*} [CommMonoid M] [Fintype Unit] (f : Unit → M) :
    ∏ a : Unit, f a = f () := by
  apply Finset.prod_eq_single_of_mem ()
  · exact Finset.mem_univ ()
  · intro b _ hb
    exact absurd (Subsingleton.elim b ()) hb

lemma prod_fin1 {M : Type*} [CommMonoid M] (iF : Fintype (Fin 1)) (f : Fin 1 → M) :
    (∏ i ∈ (@Finset.univ (Fin 1) iF), f i) = f 0 := by
  apply Finset.prod_eq_single_of_mem 0
  · exact Finset.mem_univ 0
  · intro b _ hb
    exact absurd (Subsingleton.elim b 0) hb

lemma prod_univ_split {α : Type*} (iA : Fintype α) [DecidableEq α] (a : α) (f : α → ℝ) :
    (∏ x ∈ (@Finset.univ α iA), f x) = f a * ∏ x ∈ (@Finset.univ α iA).erase a, f x := by
  let _ := iA
  exact (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ a)).symm

abbrev piSplitFam {ι : Type*} (i₀ : ι) (β : ι → Type*) [DecidableEq ι] :=
  ∀ j : {j // j ≠ i₀}, β j

lemma sum_pi_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ i, Fintype (β i)] (i₀ : ι)
    (F : (∀ i, β i) → ℝ)
    (h : ∀ rest : piSplitFam i₀ β,
        ∑ v : β i₀, F ((Equiv.piSplitAt i₀ β).symm (v, rest)) = 0) :
    ∑ g : ∀ i, β i, F g = 0 := by
  have e1 : (∑ g : ∀ i, β i, F g) =
      ∑ p : β i₀ × piSplitFam i₀ β, F ((Equiv.piSplitAt i₀ β).symm p) :=
    ((Equiv.piSplitAt i₀ β).symm.sum_comp F).symm
  rw [e1, Fintype.sum_prod_type_right]
  exact Finset.sum_eq_zero fun rest _ => h rest

lemma piSplitAt_symm_at {ι : Type*} [DecidableEq ι] {β : ι → Type*} (i₀ : ι)
    (v : β i₀) (rest : piSplitFam i₀ β) :
    (Equiv.piSplitAt i₀ β).symm (v, rest) i₀ = v :=
  dite_eq_left rfl

lemma piSplitAt_symm_off {ι : Type*} [DecidableEq ι] {β : ι → Type*} (i₀ : ι)
    (v v' : β i₀) (rest : piSplitFam i₀ β) {j : ι} (hj : j ≠ i₀) :
    (Equiv.piSplitAt i₀ β).symm (v, rest) j =
      (Equiv.piSplitAt i₀ β).symm (v', rest) j := by
  simp [Equiv.piSplitAt, hj]

lemma pbUnitSum (iU : Fintype (Unit → Bool)) (c : ℝ) (hc : c = 1 ∨ c = -1 ∨ c = 0) :
    (∑ u ∈ (@Finset.univ (Unit → Bool) iU),
      if (c = 1 ∧ u () = false) ∨ (c = -1 ∧ u () = true) then
        (if u () = true then (-1 : ℝ) else 1)
      else 0) = c := by
  rw [sum_unit_bool]
  rcases hc with h | h | h <;> norm_num [h]

abbrev wZ1 : Matrix Bool Bool ℂ := pauli1Mat (false, true)

abbrev wU1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  fun r c => pauli1Mat (false, true) (r 0) (c 0)

noncomputable abbrev wG1 : Finset (Matrix Bool Bool ℂ) := {1, wZ1}

abbrev wG2 : Finset (Matrix (Bool × Bool) (Bool × Bool) ℂ) := ∅

abbrev wGI : ↥wG1 := ⟨1, Finset.mem_insert_self _ _⟩

abbrev wGZ : ↥wG1 := ⟨wZ1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

abbrev wSI : SelIdx wG1 wG2 1 := Sum.inl (wGI, (0 : Fin 1))

abbrev wSZ : SelIdx wG1 wG2 1 := Sum.inl (wGZ, (0 : Fin 1))

abbrev wUGZ : PlacedGate wG1 wG2 1 := PlacedGate.unary wGZ (0 : Fin 1)

lemma wOne_ne_Z1 : (1 : Matrix Bool Bool ℂ) ≠ wZ1 := by
  intro h
  have h' := congrFun (congrFun h true) true
  norm_num [wZ1, pauli1Mat, Matrix.one_apply] at h'

lemma wGI_ne_wGZ : wGI ≠ wGZ := by
  intro h
  apply wOne_ne_Z1
  exact congrArg Subtype.val h

lemma fin1bool_eq_iff (r c : Fin 1 → Bool) : r = c ↔ r 0 = c 0 := by
  constructor
  · intro h
    rw [h]
  · intro h
    funext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact h

lemma wZ1_conj : Matrix.conjTranspose wZ1 = wZ1 := by
  apply Matrix.ext
  intro r c
  rw [Matrix.conjTranspose_apply]
  change star (pauli1Mat (false, true) c r) = pauli1Mat (false, true) r c
  cases r <;> cases c <;> simp [pauli1Mat]

lemma wZ1_sq : wZ1 * wZ1 = 1 := by
  apply Matrix.ext
  intro r c
  cases r <;> cases c <;>
    simp only [Matrix.mul_apply, Matrix.one_apply, sum_bool_add] <;>
    norm_num [wZ1, pauli1Mat]

lemma wZ1_unit :
    Matrix.conjTranspose wZ1 * wZ1 = 1 ∧ wZ1 * Matrix.conjTranspose wZ1 = 1 := by
  constructor
  · rw [wZ1_conj]
    exact wZ1_sq
  · rw [wZ1_conj]
    exact wZ1_sq

lemma wU1_conj : Matrix.conjTranspose wU1 = wU1 := by
  apply Matrix.ext
  intro r c
  rw [Matrix.conjTranspose_apply]
  change star (pauli1Mat (false, true) (c 0) (r 0)) = pauli1Mat (false, true) (r 0) (c 0)
  cases r 0 <;> cases c 0 <;> simp [pauli1Mat]

lemma wU1_sq : wU1 * wU1 = 1 := by
  apply Matrix.ext
  intro r c
  simp only [Matrix.mul_apply, Matrix.one_apply, fin1bool_eq_iff, wU1, sum_fin1bool]
  cases r 0 <;> cases c 0 <;> norm_num [pauli1Mat]

lemma wU1_unit :
    Matrix.conjTranspose wU1 * wU1 = 1 ∧ wU1 * Matrix.conjTranspose wU1 = 1 := by
  constructor
  · rw [wU1_conj]
    exact wU1_sq
  · rw [wU1_conj]
    exact wU1_sq

lemma coeff1_one_vals (a b : PBPair) :
    pauliCoeff1 (1 : Matrix Bool Bool ℂ) b a = 1 ∨
      pauliCoeff1 (1 : Matrix Bool Bool ℂ) b a = -1 ∨
      pauliCoeff1 (1 : Matrix Bool Bool ℂ) b a = 0 := by
  rcases a with ⟨x1, z1⟩
  rcases b with ⟨x2, z2⟩
  cases x1 <;> cases z1 <;> cases x2 <;> cases z2 <;>
    simp only [pauliCoeff1, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.one_apply, sum_bool_add]
  all_goals norm_num [pauli1Mat]

lemma coeff1_Z1_vals (a b : PBPair) :
    pauliCoeff1 wZ1 b a = 1 ∨ pauliCoeff1 wZ1 b a = -1 ∨ pauliCoeff1 wZ1 b a = 0 := by
  rcases a with ⟨x1, z1⟩
  rcases b with ⟨x2, z2⟩
  cases x1 <;> cases z1 <;> cases x2 <;> cases z2 <;>
    simp only [pauliCoeff1, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, sum_bool_add]
  all_goals norm_num [wZ1, pauli1Mat]

lemma coeffN_wU1_vals (a b : Fin 1 → PBPair) :
    pauliCoeffN (Matrix.conjTranspose wU1) b a = 1 ∨
      pauliCoeffN (Matrix.conjTranspose wU1) b a = -1 ∨
      pauliCoeffN (Matrix.conjTranspose wU1) b a = 0 := by
  have ha : ∃ a0 : PBPair, a = fun _ => a0 :=
    ⟨a 0, by
      funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rfl⟩
  have hb : ∃ b0 : PBPair, b = fun _ => b0 :=
    ⟨b 0, by
      funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rfl⟩
  obtain ⟨a0, rfl⟩ := ha
  obtain ⟨b0, rfl⟩ := hb
  rcases a0 with ⟨x1, z1⟩
  rcases b0 with ⟨x2, z2⟩
  cases x1 <;> cases z1 <;> cases x2 <;> cases z2 <;>
    simp only [pauliCoeffN, pauliMatN, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, prod_fin1, sum_fin1bool]
  all_goals norm_num [wU1, pauli1Mat]

noncomputable abbrev witnessP : PBPack 1 where
  AuxIn := Unit
  Aux1 := fun _ => Unit
  Aux2 := fun _ => Unit
  fIn := fun (a b : Fin 1 → PBPair) (u : Unit → Bool) =>
    (pauliCoeffN (Matrix.conjTranspose wU1) b a = 1 ∧ u () = false) ∨
      (pauliCoeffN (Matrix.conjTranspose wU1) b a = -1 ∧ u () = true)
  wIn := fun (_ : Unit) (b : Bool) => if b = true then (-1 : ℝ) else 1
  f1 := fun (g : Matrix Bool Bool ℂ) (a b : PBPair) (u : Unit → Bool) =>
    (pauliCoeff1 g b a = 1 ∧ u () = false) ∨ (pauliCoeff1 g b a = -1 ∧ u () = true)
  w1 := fun (_ : Matrix Bool Bool ℂ) (_ : Unit) (b : Bool) => if b = true then (-1 : ℝ) else 1
  f2 := fun (_g : Matrix (Bool × Bool) (Bool × Bool) ℂ)
    (_a : PBPair × PBPair) (_b : PBPair × PBPair) (_u : Unit → Bool) => True
  w2 := fun (_g : Matrix (Bool × Bool) (Bool × Bool) ℂ) (_a : Unit) (_b : Bool) => (0 : ℝ)

noncomputable abbrev unitBoolClasFin : Fintype (Unit → Bool) :=
  @Pi.instFintype Unit (fun _ => Bool) (fun a b => Classical.propDecidable (a = b))
    PUnit.fintype (fun _ => Bool.fintype)

lemma witnessPBSpec : PBSpec 1 witnessP wG1 wG2 wU1 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    simp only [witnessP, prod_unit]
    exact pbUnitSum unitBoolClasFin _ (coeffN_wU1_vals a b)
  · intro g a b
    have hg : g.1 = (1 : Matrix Bool Bool ℂ) ∨ g.1 = wZ1 := by
      have hgmem := g.2
      simp only [wG1, Finset.mem_insert, Finset.mem_singleton] at hgmem
      exact hgmem
    simp only [witnessP, prod_unit]
    rcases hg with h | h
    · rw [h]
      exact pbUnitSum unitBoolClasFin _ (coeff1_one_vals a b)
    · rw [h]
      exact pbUnitSum unitBoolClasFin _ (coeff1_Z1_vals a b)
  · intro g
    exact (Finset.notMem_empty g.1 g.2).elim

lemma witnessLayerMat :
    layerMat ({wUGZ} : Finset (PlacedGate wG1 wG2 1)) = wU1 := by
  classical
  apply Matrix.ext
  intro r c
  simp only [layerMat]
  have hcond : ∀ k : Fin 1,
      (∀ p ∈ ({wUGZ} : Finset (PlacedGate wG1 wG2 1)), k ∉ placedSupport p) → r k = c k := by
    intro k hk
    exfalso
    have h1 := hk wUGZ (Finset.mem_singleton_self _)
    apply h1
    have hk0 : k ∈ placedSupport wUGZ := by
      simp only [placedSupport, Finset.mem_singleton]
      exact Subsingleton.elim k 0
    exact hk0
  rw [ite_eq_left hcond, Finset.prod_singleton]
  rfl

lemma witnessExistsDepth : ExistsDepthCircuit wG1 wG2 wU1 1 := by
  classical
  refine ⟨fun _ => {wUGZ}, ?_, ?_⟩
  · intro _t
    simp [ValidLayer, placedSupport]
  · refine ⟨1, by norm_num [Complex.normSq], ?_⟩
    have hc : circuitUnitary 1 (fun _ : Fin 1 => ({wUGZ} : Finset (PlacedGate wG1 wG2 1))) =
        layerMat {wUGZ} * 1 := rfl
    rw [hc, witnessLayerMat]
    simp

abbrev USIdx (G1 : Finset (Matrix Bool Bool ℂ)) : Type := Fin 1 × ↥G1 × Fin 1

abbrev USFam {G1 : Finset (Matrix Bool Bool ℂ)} (P : PBPack 1) (x : USIdx G1) : Type :=
  P.Aux1 x.2.1.1 → Bool

abbrev RestUS {G1 : Finset (Matrix Bool Bool ℂ)} (P : PBPack 1) (g₀ : ↥G1) : Type :=
  piSplitFam ((0 : Fin 1), g₀, (0 : Fin 1)) (USFam P)

noncomputable abbrev spFun {G1 : Finset (Matrix Bool Bool ℂ)} (P : PBPack 1) (g₀ : ↥G1)
    (rest : RestUS P g₀) (v : P.Aux1 g₀.1 → Bool) : ∀ x : USIdx G1, USFam P x :=
  (@Equiv.piSplitAt (USIdx G1) (Classical.typeDecidableEq _) ((0 : Fin 1), g₀, (0 : Fin 1))
    (USFam P)).symm (v, rest)

abbrev curApply {G1 : Finset (Matrix Bool Bool ℂ)} {P : PBPack 1}
    (u : ∀ x : USIdx G1, USFam P x) :
    ∀ (_t : Fin 1) (g : ↥G1) (_i : Fin 1), P.Aux1 g.1 → Bool :=
  fun t g i => u (t, g, i)

def usUncurry (G1 : Finset (Matrix Bool Bool ℂ)) (P : PBPack 1) :
    (∀ x : USIdx G1, USFam P x) ≃ (∀ (_t : Fin 1) (g : ↥G1) (_i : Fin 1), P.Aux1 g.1 → Bool) where
  toFun := curApply
  invFun s x := s x.1 x.2.1 x.2.2
  left_inv := by intro u; rfl
  right_inv := by intro s; rfl

noncomputable abbrev usPiFintype : Fintype (∀ x : USIdx wG1, USFam witnessP x) :=
  @Pi.instFintype (USIdx wG1) (USFam witnessP) (Classical.typeDecidableEq (USIdx wG1))
    (inferInstance : Fintype (USIdx wG1))
    (fun _x => (inferInstance : Fintype (USFam witnessP _x)))

lemma wmc_witness_zero (τP : PVars 1 1 wG1 wG2) :
    wmc 1 1 wG1 wG2 witnessP τP = 0 := by
  classical
  let vF : Fintype (Unit → Bool) := inferInstance
  unfold wmc
  dsimp only
  by_cases hexo : exoFormula (τP (0 : Fin 1))
  · have hexo0 : exoAt (τP (0 : Fin 1)) (0 : Fin 1) := hexo (0 : Fin 1)
    have htI : touches wSI (0 : Fin 1) := rfl
    have htZ : touches wSZ (0 : Fin 1) := rfl
    have hne : wSI ≠ wSZ := by
      intro h
      apply wGI_ne_wGZ
      have h' : (wGI, (0 : Fin 1)) = (wGZ, (0 : Fin 1)) := Sum.inl.inj h
      exact (Prod.mk.inj h').1
    obtain ⟨g₀, hg₀⟩ : ∃ g₀ : ↥wG1, τP (0 : Fin 1) (Sum.inl (g₀, (0 : Fin 1))) = false := by
      by_cases hI : τP (0 : Fin 1) wSI = true
      · have hZne : ¬ τP (0 : Fin 1) wSZ = true := fun hZ => hne (hexo0.2 _ _ htI htZ hI hZ)
        refine ⟨wGZ, ?_⟩
        cases h : τP (0 : Fin 1) wSZ
        · rfl
        · exact absurd h hZne
      · refine ⟨wGI, ?_⟩
        cases h : τP (0 : Fin 1) wSI
        · rfl
        · exact absurd h hI
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_eq_zero
    intro qInit _
    apply Finset.sum_eq_zero
    intro qs _
    apply Finset.sum_eq_zero
    intro uIn _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro us2 _
    refine (sum_equiv_bridge _ usPiFintype (usUncurry wG1 witnessP).symm
      (fun us1 => (if synLCFormula 1 1 wG1 wG2 witnessP τP qInit qs uIn us1 us2 then
        weightOf 1 1 wG1 wG2 witnessP uIn us1 us2 else 0))
      (fun u => (if synLCFormula 1 1 wG1 wG2 witnessP τP qInit qs uIn (curApply u) us2 then
        weightOf 1 1 wG1 wG2 witnessP uIn (curApply u) us2 else 0))
      (fun _x => rfl)).trans ?_
    have hsum_unc :
        (∑ u ∈ (@Finset.univ _ usPiFintype),
          (if synLCFormula 1 1 wG1 wG2 witnessP τP qInit qs uIn (curApply u) us2 then
            weightOf 1 1 wG1 wG2 witnessP uIn (curApply u) us2
          else 0)) = 0 := by
      refine @sum_pi_eq_zero (USIdx wG1) (inferInstance : Fintype (USIdx wG1))
        (Classical.typeDecidableEq (USIdx wG1)) (USFam witnessP)
        (fun _x => (inferInstance : Fintype (USFam witnessP _x)))
        ((0 : Fin 1), g₀, (0 : Fin 1)) _ ?_
      intro rest
      have hU_at (v : Unit → Bool) :
          curApply (spFun witnessP g₀ rest v) 0 g₀ 0 = v :=
        @piSplitAt_symm_at (USIdx wG1) (Classical.typeDecidableEq (USIdx wG1)) (USFam witnessP)
          ((0 : Fin 1), g₀, (0 : Fin 1)) v rest
      have hU_off (v v' : Unit → Bool) {t : Fin 1} {g : ↥wG1} {i : Fin 1} (hg : g ≠ g₀) :
          curApply (spFun witnessP g₀ rest v) t g i =
            curApply (spFun witnessP g₀ rest v') t g i := by
        have hjne : ((t, g, i) : USIdx wG1) ≠ ((0 : Fin 1), g₀, (0 : Fin 1)) :=
          fun heq => hg (congrArg (fun p : USIdx wG1 => p.2.1) heq)
        exact @piSplitAt_symm_off (USIdx wG1) (Classical.typeDecidableEq (USIdx wG1)) (USFam witnessP)
          ((0 : Fin 1), g₀, (0 : Fin 1)) v v' rest ((t, g, i) : USIdx wG1) hjne
      have hiff (v : Unit → Bool) :
          synLCFormula 1 1 wG1 wG2 witnessP τP qInit qs uIn (curApply (spFun witnessP g₀ rest v)) us2 ↔
          synLCFormula 1 1 wG1 wG2 witnessP τP qInit qs uIn
            (curApply (spFun witnessP g₀ rest (fun _ => false))) us2 := by
        have hkey : ∀ (x y : Unit → Bool),
            synLCFormula 1 1 wG1 wG2 witnessP τP qInit qs uIn (curApply (spFun witnessP g₀ rest x)) us2 →
            synLCFormula 1 1 wG1 wG2 witnessP τP qInit qs uIn (curApply (spFun witnessP g₀ rest y)) us2 := by
          intro x y hsyn
          simp only [synLCFormula, synCFormula, layerFormula] at hsyn ⊢
          obtain ⟨hlc, hin, hlayers, hq⟩ := hsyn
          refine ⟨hlc, hin, ?_, hq⟩
          intro t
          obtain ⟨ha, hb, hc⟩ := hlayers t
          refine ⟨?_, hb, hc⟩
          intro g i hselg
          by_cases hg : g = g₀
          · subst hg
            have ht0 : t = 0 := Subsingleton.elim t 0
            have hi0 : i = 0 := Subsingleton.elim i 0
            subst ht0
            subst hi0
            rw [hg₀] at hselg
            simp at hselg
          · have ht0 : t = 0 := Subsingleton.elim t 0
            subst ht0
            rw [← hU_off x y hg]
            exact ha g i hselg
        exact ⟨hkey v _, hkey _ v⟩
      have hW1 (v : Unit → Bool) :
          (∏ t : Fin 1, ∏ g : ↥wG1, ∏ i : Fin 1, ∏ a : witnessP.Aux1 g.1,
            witnessP.w1 g.1 a (curApply (spFun witnessP g₀ rest v) t g i a)) =
          (∏ a : Unit, witnessP.w1 g₀.1 a (v a)) *
            (∏ g ∈ (Finset.univ.erase g₀), ∏ a : witnessP.Aux1 g.1,
              witnessP.w1 g.1 a (curApply (spFun witnessP g₀ rest (fun _ => false)) 0 g 0 a)) := by
        simp only [prod_fin1]
        rw [prod_univ_split _ g₀ (fun g => ∏ a : witnessP.Aux1 g.1,
          witnessP.w1 g.1 a (curApply (spFun witnessP g₀ rest v) 0 g 0 a))]
        refine congrArg₂ (fun a b : ℝ => a * b) ?_ ?_
        · simp only [hU_at v]
        · apply Finset.prod_congr (Finset.ext (fun _x => by simp))
          intro g hgmem
          have hg : g ≠ g₀ := Finset.ne_of_mem_erase hgmem
          rw [hU_off v (fun _ => false) hg]
      have hfact_f : (∏ a : Unit, witnessP.w1 g₀.1 a ((fun _ => false) a)) = (1 : ℝ) := by
        simp
      have hfact_t : (∏ a : Unit, witnessP.w1 g₀.1 a ((fun _ => true) a)) = (-1 : ℝ) := by
        simp
      have hwadd :
          weightOf 1 1 wG1 wG2 witnessP uIn (curApply (spFun witnessP g₀ rest (fun _ => false))) us2 +
          weightOf 1 1 wG1 wG2 witnessP uIn (curApply (spFun witnessP g₀ rest (fun _ => true))) us2 = 0 := by
        simp only [weightOf]
        rw [hW1 (fun _ => false), hW1 (fun _ => true), hfact_f, hfact_t]
        ring
      change (∑ v ∈ (@Finset.univ (Unit → Bool) vF),
        if synLCFormula 1 1 wG1 wG2 witnessP τP qInit qs uIn (curApply (spFun witnessP g₀ rest v)) us2 then
          weightOf 1 1 wG1 wG2 witnessP uIn (curApply (spFun witnessP g₀ rest v)) us2
        else 0) = 0
      have hcongr :
          (∑ v ∈ (@Finset.univ (Unit → Bool) vF),
            if synLCFormula 1 1 wG1 wG2 witnessP τP qInit qs uIn (curApply (spFun witnessP g₀ rest v)) us2 then
              weightOf 1 1 wG1 wG2 witnessP uIn (curApply (spFun witnessP g₀ rest v)) us2
            else 0) =
          (∑ v ∈ (@Finset.univ (Unit → Bool) vF),
            if synLCFormula 1 1 wG1 wG2 witnessP τP qInit qs uIn
                (curApply (spFun witnessP g₀ rest (fun _ => false))) us2 then
              weightOf 1 1 wG1 wG2 witnessP uIn (curApply (spFun witnessP g₀ rest v)) us2
            else 0) := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv :
            synLCFormula 1 1 wG1 wG2 witnessP τP qInit qs uIn (curApply (spFun witnessP g₀ rest v)) us2
        · rw [ite_eq_left hv, ite_eq_left ((hiff v).mp hv)]
        · rw [ite_eq_right hv, ite_eq_right (fun h => hv ((hiff v).mpr h))]
      rw [hcongr, sum_unit_bool vF]
      by_cases hR : synLCFormula 1 1 wG1 wG2 witnessP τP qInit qs uIn
          (curApply (spFun witnessP g₀ rest (fun _ => false))) us2
      · simp only [ite_eq_left hR]
        exact hwadd
      · simp only [ite_eq_right hR, zero_add]
    exact hsum_unc
  · apply Finset.sum_eq_zero
    intro _qv _
    exact ite_eq_right (fun hsyn => hexo ((hsyn.2.2.1 (0 : Fin 1)).2.2))

lemma witnessAtMaxFalse : ¬ ∃ τP : PVars 1 1 wG1 wG2, AtMaxLC 1 1 wG1 wG2 witnessP τP := by
  rintro ⟨τP, hτ⟩
  have h1 := hτ.1
  rw [wmc_witness_zero] at h1
  norm_num at h1

end ModelCount25C008Refute

open ModelCount25C008Refute in
/-- Confirmed erratum e005 (§4, pp. 8–10, Eqs. (7) and (13)): refutes Proposition 8 for the literal LC-PB encoding because an unconstrained auxiliary variable u with W(r)+W(¬r) = −1 + 1 = 0 collapses the WMC to 0 (witnessed at n = 1, G₁ = {I, Z}, U₁ = Z). -/
public theorem QatlibQuantumCircuits.ModelCount25.lcpb_unconstrained_aux_var_collapse_refutation : ¬ ModelCount25C008.Candidate := by
  intro hC
  have hfix := (hC 1 wG1 wG2 wU1
    (by exact Finset.mem_insert_self _ _)
    (by
      intro g hg
      have hg' : g = 1 ∨ g = wZ1 := by simpa [wG1] using hg
      rcases hg' with rfl | rfl
      · constructor <;> simp
      · exact wZ1_unit)
    (by
      intro g hg
      simp at hg)
    wU1_unit witnessP witnessPBSpec).1 1
  exact witnessAtMaxFalse (hfix.1.mp witnessExistsDepth)

end C008
