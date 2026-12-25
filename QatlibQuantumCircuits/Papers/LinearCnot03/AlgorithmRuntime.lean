module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Range
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# Block-Elimination Execution Time O(n³ / log n) and Θ(log n) Speedup

Patel, Markov, and Hayes, arXiv:quant-ph/0302002v1, Abstract & §3 (pp. 1, 10).
-/

section C005

@[expose] public section

namespace QatlibQuantumCircuits.LinearCnot03.RuntimeC005

open Classical

/-- Positive integer unit-cost weights for elementary steps in Algorithm 1 and Gaussian elimination.
A row addition on `n` matrix entries is charged `n * rowOpEntry`, so `rowOpEntry` is an arbitrary
positive constant factor rather than a fixed unit cost per row operation. -/
structure CostModel where
  /-- Cost per matrix entry in one row addition `row_t += row_s`. -/
  rowOpEntry : ℕ
  /-- Cost of initializing one `patt[i] = -1` table slot. -/
  pattInit : ℕ
  /-- Cost of reading one matrix entry and testing its value. -/
  entryRead : ℕ
  /-- Cost of one direct table lookup `patt[key]` and comparison with the `-1` marker. -/
  pattLookup : ℕ
  /-- Cost of one table write `patt[key] = row_ind`. -/
  pattStore : ℕ
  /-- Cost of prepending one C-NOT pair to `circuit`. -/
  gateEmit : ℕ
  /-- Cost of initializing `diag_one` and per-column loop bookkeeping. -/
  colSetup : ℕ
  /-- Cost per matrix entry copied by `transpose`. -/
  transposeEntry : ℕ
  /-- Cost per gate visited by control/target switch, list reversal, or list append. -/
  circuitOp : ℕ

/-- Non-degenerate machine-independent cost model: no elementary unit cost is zeroed out. -/
def CostModel.Pos (cm : CostModel) : Prop :=
  0 < cm.rowOpEntry ∧ 0 < cm.pattInit ∧ 0 < cm.entryRead ∧ 0 < cm.pattLookup ∧
    0 < cm.pattStore ∧ 0 < cm.gateEmit ∧ 0 < cm.colSetup ∧ 0 < cm.transposeEntry ∧
    0 < cm.circuitOp

/-- Execution state of `Lwr_CNOT_Synth` or standard Gaussian elimination:
current matrix, newest-first C-NOT `(control, target)` list, and accumulated cost. -/
structure SynthState (n : ℕ) where
  mat : Matrix (Fin n) (Fin n) (ZMod 2)
  circ : List (ℕ × ℕ)
  cost : ℕ

/-- Bounds-safe entry read `A[r, c]` over `ZMod 2`; out-of-range indices yield `0`. -/
def matEntry {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (r c : ℕ) : ZMod 2 :=
  if hr : r < n then
    if hc : c < n then A ⟨r, hr⟩ ⟨c, hc⟩ else 0
  else 0

/-- Row operation `A[target, :] += A[src, :]` (`+=` on bits is XOR = addition in `ZMod 2`). -/
def rowAdd {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (target src : ℕ) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => if i.val = target then A i j + matEntry A src j.val else A i j

/-- Integer key in `[0, 2^m)` of the `m`-bit sub-row `A[row, s0 .. s0 + m - 1]` via Horner's rule. -/
def subRowKey {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (row s0 m : ℕ) : ℕ :=
  List.foldl (fun (acc : ℕ) (k : ℕ) =>
    2 * acc + (if matEntry A row (s0 + k) = 1 then (1 : ℕ) else 0)) 0 (List.range m)

/-- Number of sections `ceil(n/m)` for `m > 0`, and `0` for `m = 0` so all definitions are total. -/
def numSections (n m : ℕ) : ℕ :=
  if m = 0 then 0 else (n + m - 1) / m

/-- Step A body for one `row_ind` (`none` in the table is the paper's `-1` marker). -/
def stepARow {n : ℕ} (cm : CostModel) (m s0 : ℕ)
    (patt : ℕ → Option ℕ) (st : SynthState n) (row : ℕ) : (ℕ → Option ℕ) × SynthState n :=
  let key := subRowKey st.mat row s0 m
  let readCost := m * cm.entryRead + cm.pattLookup
  match patt key with
  | none =>
      (Function.update patt key (some row),
        ({ st with cost := st.cost + readCost + cm.pattStore } : SynthState n))
  | some src =>
      (patt,
        ({ st with
            mat := rowAdd st.mat row src
            circ := (src, row) :: st.circ
            cost := st.cost + readCost + n * cm.rowOpEntry + cm.gateEmit } : SynthState n))

/-- Steps B and C body for one `row_ind` below `col`, carrying `diag_one` as a `Bool`. -/
def stepBCRow {n : ℕ} (cm : CostModel) (col : ℕ) (diagOne : Bool)
    (st : SynthState n) (row : ℕ) : Bool × SynthState n :=
  if matEntry st.mat row col = 1 then
    if diagOne then
      (true,
        ({ mat := rowAdd st.mat row col,
            circ := (col, row) :: st.circ,
            cost := st.cost + cm.entryRead + n * cm.rowOpEntry + cm.gateEmit } : SynthState n))
    else
      let matB := rowAdd st.mat col row
      let matC := rowAdd matB row col
      (true,
        ({ mat := matC,
            circ := (col, row) :: (row, col) :: st.circ,
            cost := st.cost + cm.entryRead +
              (n * cm.rowOpEntry + cm.gateEmit) + (n * cm.rowOpEntry + cm.gateEmit) } : SynthState n))
  else
    (diagOne, ({ st with cost := st.cost + cm.entryRead } : SynthState n))

/-- One `col_ind` iteration of Steps B and C (`diag_one` initialization plus inner row loop). -/
def stepBCCol {n : ℕ} (cm : CostModel) (col : ℕ) (st : SynthState n) : SynthState n :=
  let diagOne : Bool := if matEntry st.mat col col = 0 then false else true
  let st0 : SynthState n := { st with cost := st.cost + cm.colSetup + cm.entryRead }
  let final : Bool × SynthState n :=
    List.foldl (fun (acc : Bool × SynthState n) (row : ℕ) => stepBCRow cm col acc.1 acc.2 row)
      (diagOne, st0) (List.range' (col + 1) (n - (col + 1)))
  final.2

/-- One section `sec = k + 1` (`s0 = k * m = (sec - 1) * m`) of `Lwr_CNOT_Synth`.
Follows `p6-1` literally: `2^m` table writes, Step A over `row_ind` in `[s0, n)`,
and Steps B/C over `col_ind` in `[s0, s0 + m - 1)` (paper's `col_ind < sec*m - 1`). -/
def lwrSection {n : ℕ} (cm : CostModel) (m : ℕ) (st : SynthState n) (k : ℕ) : SynthState n :=
  let s0 := k * m
  let patt0 : ℕ → Option ℕ := fun _ => none
  let stInit : SynthState n := { st with cost := st.cost + (2 : ℕ) ^ m * cm.pattInit }
  let afterA : (ℕ → Option ℕ) × SynthState n :=
    List.foldl (fun (acc : (ℕ → Option ℕ) × SynthState n) (row : ℕ) =>
      stepARow cm m s0 acc.1 acc.2 row) (patt0, stInit) (List.range' s0 (n - s0))
  List.foldl (fun (s : SynthState n) (col : ℕ) => stepBCCol cm col s)
    afterA.2 (List.range' s0 (m - 1))

/-- `Lwr_CNOT_Synth(A, n, m)` from `p6-1` (`sec` from `1` to `ceil(n/m)`). -/
def lwrCnotSynth {n : ℕ} (cm : CostModel) (m : ℕ)
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) : SynthState n :=
  List.foldl (lwrSection cm m)
    ({ mat := A, circ := [], cost := 0 } : SynthState n)
    (List.range (numSections n m))

/-- `CNOT_Synth(A, n, m)` from `p6-1`: two `Lwr_CNOT_Synth` calls with transpose in between,
control/target switch on `circuit_u`, and `circuit = reverse(circuit_u) ++ circuit_l`. -/
def cnotSynth {n : ℕ} (cm : CostModel) (m : ℕ)
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) : SynthState n :=
  let r1 := lwrCnotSynth cm m A
  let aT := Matrix.transpose r1.mat
  let r2 := lwrCnotSynth cm m aT
  let uSwapped := List.map (fun (g : ℕ × ℕ) => (g.2, g.1)) r2.circ
  let finalCirc := List.append (List.reverse uSwapped) r1.circ
  ({ mat := r2.mat,
      circ := finalCirc,
      cost := r1.cost + n * n * cm.transposeEntry + r2.cost + 3 * r2.circ.length * cm.circuitOp } :
    SynthState n)

/-- One pass of standard Gaussian elimination: Steps B and C over all columns `0` to `n - 1`
(no Step A pattern table), matching the paper's description in §3. -/
def gePass {n : ℕ} (cm : CostModel)
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) : SynthState n :=
  List.foldl (fun (st : SynthState n) (col : ℕ) => stepBCCol cm col st)
    ({ mat := A, circ := [], cost := 0 } : SynthState n) (List.range n)

/-- Standard Gaussian elimination as described in §3 of the paper: two elimination passes
reducing to upper triangular form, transposing, and reducing again to the identity. -/
def gaussianElim {n : ℕ} (cm : CostModel)
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) : SynthState n :=
  let r1 := gePass cm A
  let aT := Matrix.transpose r1.mat
  let r2 := gePass cm aT
  let uSwapped := List.map (fun (g : ℕ × ℕ) => (g.2, g.1)) r2.circ
  let finalCirc := List.append (List.reverse uSwapped) r1.circ
  ({ mat := r2.mat,
      circ := finalCirc,
      cost := r1.cost + n * n * cm.transposeEntry + r2.cost + 3 * r2.circ.length * cm.circuitOp } :
    SynthState n)

/-- Non-singular `n × n` binary matrices (bijective linear maps `Ax = y`, §2). -/
noncomputable def nonsingularMats (n : ℕ) : Finset (Matrix (Fin n) (Fin n) (ZMod 2)) :=
  Finset.univ.filter (fun A : Matrix (Fin n) (Fin n) (ZMod 2) => Function.Bijective (Matrix.mulVec A))

/-- Worst-case execution cost of Algorithm 1 (`CNOT_Synth` with section width `m`)
over non-singular `n × n` binary matrices. -/
noncomputable def worstAlgTime (cm : CostModel) (m n : ℕ) : ℕ :=
  (nonsingularMats n).sup (fun A => (cnotSynth cm m A).cost)

/-- Worst-case execution cost of standard Gaussian elimination over non-singular `n × n` matrices. -/
noncomputable def worstGETime (cm : CostModel) (n : ℕ) : ℕ :=
  (nonsingularMats n).sup (fun A => (gaussianElim cm A).cost)

/-- Integer section width `m = floor(α log_2 n)` for `log_2 n = Real.log n / Real.log 2` (`p10-4`). -/
noncomputable def mParam (α : ℝ) (n : ℕ) : ℕ :=
  ⌊α * (Real.log (n : ℝ) / Real.log 2)⌋₊

/-- Claim `c005` (Patel-Markov-Hayes, arXiv:quant-ph/0302002v1):
(1) worst-case execution time of Algorithm 1 with `m = floor(α log_2 n)` for any `0 < α < 1`
is `O(n^3 / log n)` under its full operation cost (row ops at `O(n)` each plus table init/lookup/store,
row scans, transpose, and circuit combination);
(2) worst-case execution time of standard Gaussian elimination on the same cost model is `O(n^3)`;
(3) abstract's `Θ(log n)` times faster claim (`p1-5`), also implying the `asymptotically faster`
restatements (`p2-5`, `p11-4`), expressed as a two-sided `Θ` comparison of worst-case runtimes. -/
def Candidate : Prop :=
  (∀ cm : CostModel, cm.Pos →
    ∀ α : ℝ, 0 < α → α < 1 →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ((worstAlgTime cm (mParam α n) n : ℝ)) ≤ C * ((n : ℝ) ^ 3 / Real.log (n : ℝ))) ∧
  (∀ cm : CostModel, cm.Pos →
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ((worstGETime cm n : ℝ)) ≤ C * (n : ℝ) ^ 3) ∧
  (∀ cm : CostModel, cm.Pos →
    ∀ α : ℝ, 0 < α → α < 1 →
      ∃ c1 : ℝ, ∃ c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        c1 * Real.log (n : ℝ) * ((worstAlgTime cm (mParam α n) n : ℝ)) ≤
            ((worstGETime cm n : ℝ)) ∧
          ((worstGETime cm n : ℝ)) ≤
            c2 * Real.log (n : ℝ) * ((worstAlgTime cm (mParam α n) n : ℝ)))

end QatlibQuantumCircuits.LinearCnot03.RuntimeC005

end

open scoped Topology BigOperators

namespace QatlibQuantumCircuits.LinearCnot03.RuntimeC005

open Classical

namespace Aux

theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have h : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  exact h x

theorem zmod2_xx (x : ZMod 2) : x + x = 0 := by
  have h : ∀ y : ZMod 2, y + y = 0 := by decide
  exact h x

theorem zmod2_zero_ne_one : (0 : ZMod 2) ≠ 1 := by decide

theorem matEntry_eq_of_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) {r c : ℕ}
    (hr : r < n) (hc : c < n) : matEntry A r c = A ⟨r, hr⟩ ⟨c, hc⟩ := by
  simp [matEntry, hr, hc]

theorem matEntry_left_ge {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (r c : ℕ)
    (hr : n ≤ r) : matEntry A r c = 0 := by
  by_cases hr' : r < n
  · omega
  · simp [matEntry, hr']

theorem matEntry_right_ge {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (r c : ℕ)
    (hc : n ≤ c) : matEntry A r c = 0 := by
  have hc' : ¬ c < n := by omega
  by_cases hr : r < n <;> simp [matEntry, hr, hc']

theorem matEntry_rowAdd_all {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (target src r c : ℕ) :
    matEntry (rowAdd A target src) r c =
      if r < n then (if r = target then matEntry A r c + matEntry A src c else matEntry A r c)
      else 0 := by
  by_cases hr : r < n
  · by_cases hc : c < n
    · have hL : matEntry (rowAdd A target src) r c =
          (if r = target then A ⟨r, hr⟩ ⟨c, hc⟩ + matEntry A src c else A ⟨r, hr⟩ ⟨c, hc⟩) := by
        rw [matEntry_eq_of_lt (rowAdd A target src) hr hc]
        simp [rowAdd]
      rw [hL, ite_eq_left hr, matEntry_eq_of_lt A hr hc]
    · have hnc : n ≤ c := by omega
      rw [matEntry_right_ge (rowAdd A target src) r c hnc, matEntry_right_ge A r c hnc,
        matEntry_right_ge A src c hnc]
      simp [hr]
  · have hnr : n ≤ r := by omega
    rw [matEntry_left_ge (rowAdd A target src) r c hnr]
    simp [hr]

theorem matEntry_rowAdd_ne {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (target src r c : ℕ)
    (hrt : r ≠ target) : matEntry (rowAdd A target src) r c = matEntry A r c := by
  rw [matEntry_rowAdd_all]
  by_cases hr : r < n
  · rw [ite_eq_left hr]
    by_cases hrt' : r = target
    · exact absurd hrt' hrt
    · rw [ite_eq_right hrt']
  · rw [ite_eq_right hr, matEntry_left_ge A r c (by omega)]

def bitVal (x : ZMod 2) : ℕ := if x = 1 then 1 else 0

theorem bitVal_eq_zero_iff (x : ZMod 2) : bitVal x = 0 ↔ x = 0 := by
  have hc := zmod2_cases x
  by_cases h : x = 1 <;> simp_all [bitVal]

theorem bitVal_eq_imp {x y : ZMod 2} (h : bitVal x = bitVal y) : x = y := by
  have hx := zmod2_cases x
  have hy := zmod2_cases y
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp_all [bitVal]

theorem bitVal_zero_of_zero {x : ZMod 2} (h : x = 0) : bitVal x = 0 := by
  simp [bitVal, h]

def hornerFold (f : ℕ → ℕ) (m : ℕ) : ℕ :=
  List.foldl (fun (acc : ℕ) (k : ℕ) => 2 * acc + f k) 0 (List.range m)

theorem hornerFold_succ (f : ℕ → ℕ) (m : ℕ) :
    hornerFold f (m + 1) = 2 * hornerFold f m + f m := by
  simp [hornerFold, List.range_succ, List.foldl_append]

theorem hornerFold_lt (f : ℕ → ℕ) (hf : ∀ k, f k = 0 ∨ f k = 1) (m : ℕ) :
    hornerFold f m < 2 ^ m := by
  induction m with
  | zero => simp [hornerFold]
  | succ m ih =>
      rw [hornerFold_succ, Nat.pow_succ]
      rcases hf m with h | h <;> rw [h] <;> omega

theorem hornerFold_congr (f g : ℕ → ℕ) (m : ℕ) (h : ∀ k, k < m → f k = g k) :
    hornerFold f m = hornerFold g m := by
  revert h
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
      intro h
      rw [hornerFold_succ, hornerFold_succ, ih (fun k hk => h k (by omega)), h m (by omega)]

theorem hornerFold_zero_fn (m : ℕ) : hornerFold (fun _ => (0 : ℕ)) m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [hornerFold_succ, ih]

theorem hornerFold_inj (f g : ℕ → ℕ) (hf : ∀ k, f k = 0 ∨ f k = 1) (hg : ∀ k, g k = 0 ∨ g k = 1) :
    ∀ m, hornerFold f m = hornerFold g m → ∀ k, k < m → f k = g k := by
  intro m
  induction m with
  | zero => intro _ k hk; omega
  | succ m ih =>
      intro heq k hk
      rw [hornerFold_succ, hornerFold_succ] at heq
      have h1 : f m = g m := by
        rcases hf m with a | a <;> rcases hg m with b | b <;> omega
      have h2 : hornerFold f m = hornerFold g m := by omega
      by_cases hkm : k = m
      · subst hkm; exact h1
      · exact ih h2 k (by omega)

theorem subRowKey_eq_hornerFold {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (r s0 m : ℕ) :
    subRowKey A r s0 m = hornerFold (fun k => bitVal (matEntry A r (s0 + k))) m := rfl

theorem subRowKey_lt {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (r s0 m : ℕ) :
    subRowKey A r s0 m < 2 ^ m := by
  have h := hornerFold_lt (fun k => bitVal (matEntry A r (s0 + k)))
    (fun k => by
      by_cases h1 : matEntry A r (s0 + k) = 1
      · simp [bitVal, h1]
      · simp [bitVal, h1]) m
  exact h

theorem subRowKey_congr {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) (r r' s0 m : ℕ)
    (h : ∀ k, k < m → matEntry A r (s0 + k) = matEntry B r' (s0 + k)) :
    subRowKey A r s0 m = subRowKey B r' s0 m := by
  rw [subRowKey_eq_hornerFold, subRowKey_eq_hornerFold]
  apply hornerFold_congr
  intro k hk
  rw [h k hk]

theorem subRowKey_eq_zero_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (r s0 m : ℕ) :
    subRowKey A r s0 m = 0 ↔ ∀ j, s0 ≤ j → j < s0 + m → matEntry A r j = 0 := by
  constructor
  · intro hkey j hj1 hj2
    have hzero : hornerFold (fun k => bitVal (matEntry A r (s0 + k))) m =
        hornerFold (fun _ => (0 : ℕ)) m := by
      rw [← subRowKey_eq_hornerFold, hkey, hornerFold_zero_fn]
    have hinj := hornerFold_inj _ _ (fun k => by
        by_cases h1 : matEntry A r (s0 + k) = 1
        · simp [bitVal, h1]
        · simp [bitVal, h1]) (fun k => by simp) m hzero (j - s0) (by omega)
    have hsj : s0 + (j - s0) = j := by omega
    rw [hsj] at hinj
    have hb0 : bitVal (matEntry A r j) = 0 := by simpa using hinj
    exact (bitVal_eq_zero_iff _).mp hb0
  · intro hbits
    have hcongr : subRowKey A r s0 m = hornerFold (fun _ => (0 : ℕ)) m := by
      rw [subRowKey_eq_hornerFold]
      apply hornerFold_congr
      intro k hk
      have hb : matEntry A r (s0 + k) = 0 := hbits (s0 + k) (by omega) (by omega)
      exact bitVal_zero_of_zero hb
    exact hcongr.trans (hornerFold_zero_fn m)

theorem subRowKey_eq_imp {n : ℕ} (A B : Matrix (Fin n) (Fin n) (ZMod 2)) (r src s0 m k : ℕ)
    (hkey : subRowKey A r s0 m = subRowKey B src s0 m) (hk : k < m) :
    matEntry A r (s0 + k) = matEntry B src (s0 + k) := by
  have h1 : hornerFold (fun k => bitVal (matEntry A r (s0 + k))) m =
      hornerFold (fun k => bitVal (matEntry B src (s0 + k))) m := by
    rw [← subRowKey_eq_hornerFold, ← subRowKey_eq_hornerFold]
    exact hkey
  have hb := hornerFold_inj _ _ (fun k => by
      by_cases h1 : matEntry A r (s0 + k) = 1 <;> simp [bitVal, h1]) (fun k => by
      by_cases h2 : matEntry B src (s0 + k) = 1 <;> simp [bitVal, h2]) m h1 k hk
  exact bitVal_eq_imp hb

theorem subRowKey_rowAdd_of_ne {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (target src r s0 m : ℕ)
    (hrt : r ≠ target) : subRowKey (rowAdd A target src) r s0 m = subRowKey A r s0 m := by
  apply subRowKey_congr
  intro k _
  exact matEntry_rowAdd_ne A target src r (s0 + k) hrt

theorem rowAdd_subRowKey_self {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (row src s0 m : ℕ)
    (hrow : row < n) (hkey : subRowKey A row s0 m = subRowKey A src s0 m) :
    subRowKey (rowAdd A row src) row s0 m = 0 := by
  apply (subRowKey_eq_zero_iff _ _ _ _).mpr
  intro j hj1 hj2
  by_cases hjn : j < n
  · rw [matEntry_rowAdd_all, ite_eq_left hrow, ite_eq_left (Eq.refl row)]
    have hbit : matEntry A row (s0 + (j - s0)) = matEntry A src (s0 + (j - s0)) :=
      subRowKey_eq_imp A A row src s0 m (j - s0) hkey (by omega)
    have hsj : s0 + (j - s0) = j := by omega
    rw [hsj] at hbit
    rw [hbit]
    exact zmod2_xx _
  · exact matEntry_right_ge (rowAdd A row src) row j (by omega)

def lowTriM (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => if j.val ≤ i.val then 1 else 0

theorem lowTriM_nonsing (n : ℕ) : Function.Bijective (Matrix.mulVec (lowTriM n)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hlow : (lowTriM n).IsLowerTriangular := by
    intro i j hij
    have hlt : i.val < j.val := by exact hij
    simp [lowTriM, show ¬ j.val ≤ i.val by omega]
  have hdet : (lowTriM n).det ≠ 0 := by
    apply (Matrix.IsLowerTriangular.det_ne_zero_iff hlow).mpr
    intro i
    simp [Matrix.diag, lowTriM]
  have hinj : Function.Injective (Matrix.mulVec (lowTriM n)) :=
    Matrix.mulVec_injective_of_det_ne_zero hdet
  exact hinj.bijective_of_finite

theorem list_map_congr_mem {f g : ℕ → ℕ} (l : List ℕ) (h : ∀ x ∈ l, f x = g x) :
    l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
      simp only [List.map_cons]
      rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem map_sum_ite_le (e C : ℕ) (l : List ℕ) (U : Finset ℕ) :
    l.Nodup → (l.map (fun x => e + if x ∈ U then C else 0)).sum ≤ l.length * e + U.card * C := by
  induction l generalizing U with
  | nil => intro _; simp
  | cons a l ih =>
      intro hl
      have hl' : a ∉ l ∧ l.Nodup := List.nodup_cons.mp hl
      have hal := hl'.1
      have hln := hl'.2
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      by_cases haU : a ∈ U
      · have hhead : (e + if a ∈ U then C else 0) ≤ e + C := by simp [haU]
        have hmaps' : (l.map (fun x => e + if x ∈ U.erase a then C else 0)) =
            (l.map (fun x => e + if x ∈ U then C else 0)) := by
          apply list_map_congr_mem
          intro x hx
          have hxa : x ≠ a := by
            intro h
            exact hal (h ▸ hx)
          by_cases hxU : x ∈ U
          · rw [ite_eq_left (Finset.mem_erase.mpr ⟨hxa, hxU⟩), ite_eq_left hxU]
          · rw [ite_eq_right (show x ∉ U.erase a by simp [hxU]), ite_eq_right hxU]
        have htail : (l.map (fun x => e + if x ∈ U.erase a then C else 0)).sum ≤
            l.length * e + (U.erase a).card * C := ih (U.erase a) hln
        rw [hmaps'] at htail
        have hcard : (U.erase a).card + 1 = U.card := by
          have hce := Finset.card_erase_of_mem haU
          have hpos : 0 < U.card := Finset.card_pos.mpr ⟨a, haU⟩
          omega
        have hmul : U.card * C = (U.erase a).card * C + C := by
          rw [← hcard]
          ring
        have hadd := Nat.add_le_add hhead htail
        have heq : (e + C) + (l.length * e + (U.erase a).card * C) =
            (l.length + 1) * e + U.card * C := by
          rw [hmul]
          ring
        rw [heq] at hadd
        exact hadd
      · have hhead : (e + if a ∈ U then C else 0) ≤ e := by simp [haU]
        have htail := ih U hln
        have hadd := Nat.add_le_add hhead htail
        have heq : e + (l.length * e + U.card * C) = (l.length + 1) * e + U.card * C := by ring
        rw [heq] at hadd
        exact hadd

theorem foldl_le_const {α : Type*} (proj : α → ℕ) (f : α → ℕ → α) (B : ℕ) (l : List ℕ) (init : α) :
    (∀ s x, proj (f s x) ≤ proj s + B) →
      proj (List.foldl f init l) ≤ proj init + l.length * B := by
  induction l generalizing init with
  | nil => intro _; simp
  | cons x l ih =>
      intro h
      simp only [List.foldl_cons, List.length_cons]
      have h1 := h init x
      have h2 := ih (f init x) h
      have h3 : (l.length + 1) * B = l.length * B + B := by ring
      rw [h3]
      omega

theorem foldl_ge_sum_real {α : Type*} (proj : α → ℝ) (f : α → ℕ → α) (g : ℕ → ℝ) (l : List ℕ)
    (init : α) (h : ∀ s x, x ∈ l → proj s + g x ≤ proj (f s x)) :
    proj init + (l.map g).sum ≤ proj (List.foldl f init l) := by
  induction l generalizing init with
  | nil => simp
  | cons x l ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have h1 := h init x (by simp)
      have h2 := ih (f init x) (fun s y hy => h s y (by simp [hy]))
      linarith

theorem foldl_range'_P {α : Type*} (f : α → ℕ → α) (P : ℕ → α → Prop)
    (len start : ℕ) (init : α) :
    P start init →
    (∀ k s, start ≤ k → k < start + len → P k s → P (k + 1) (f s k)) →
    P (start + len) (List.foldl f init (List.range' start len)) := by
  induction len generalizing start init with
  | zero =>
      intro hP0 _
      simpa using hP0
  | succ L ih =>
      intro hP0 hstep
      have hst := hstep start init (by omega) (by omega) hP0
      have ih' := ih (start + 1) (f init start) hst
        (fun k s hk1 hk2 hPk => hstep k s (by omega) (by omega) hPk)
      have hidx : start + 1 + L = start + (L + 1) := by omega
      rw [hidx] at ih'
      rw [List.range'_succ, List.foldl_cons]
      exact ih'

theorem foldl_range'_all {α : Type*} (proj : α → ℕ) (f : α → ℕ → α) (P : ℕ → α → Prop) (g : ℕ → ℕ)
    (len start : ℕ) (init : α) :
    P start init →
    (∀ k s, start ≤ k → k < start + len → P k s →
      P (k + 1) (f s k) ∧ proj (f s k) ≤ proj s + g k) →
    P (start + len) (List.foldl f init (List.range' start len)) ∧
      proj (List.foldl f init (List.range' start len)) ≤
        proj init + ((List.range' start len).map g).sum := by
  induction len generalizing start init with
  | zero =>
      intro hP0 _
      exact ⟨by simpa using hP0, by simp⟩
  | succ L ih =>
      intro hP0 hstep
      have hst := hstep start init (by omega) (by omega) hP0
      have hst2 := hst.2
      have ih' := ih (start + 1) (f init start) hst.1
        (fun k s hk1 hk2 hPk => hstep k s (by omega) (by omega) hPk)
      have hidx : start + 1 + L = start + (L + 1) := by omega
      rw [hidx] at ih'
      have ih2 := ih'.2
      simp only [List.range'_succ, List.foldl_cons, List.map_cons, List.sum_cons]
      exact ⟨ih'.1, by omega⟩


theorem stepARow_mat_none {n : ℕ} (cm : CostModel) (m s0 : ℕ) (patt : ℕ → Option ℕ)
    (st : SynthState n) (row : ℕ) (hp : patt (subRowKey st.mat row s0 m) = none) :
    (stepARow cm m s0 patt st row).2.mat = st.mat := by
  simp only [stepARow, hp]

theorem stepARow_patt_none {n : ℕ} (cm : CostModel) (m s0 : ℕ) (patt : ℕ → Option ℕ)
    (st : SynthState n) (row : ℕ) (hp : patt (subRowKey st.mat row s0 m) = none) :
    (stepARow cm m s0 patt st row).1 =
      Function.update patt (subRowKey st.mat row s0 m) (some row) := by
  simp only [stepARow, hp]

theorem stepARow_cost_none {n : ℕ} (cm : CostModel) (m s0 : ℕ) (patt : ℕ → Option ℕ)
    (st : SynthState n) (row : ℕ) (hp : patt (subRowKey st.mat row s0 m) = none) :
    (stepARow cm m s0 patt st row).2.cost =
      st.cost + (m * cm.entryRead + cm.pattLookup) + cm.pattStore := by
  simp only [stepARow, hp]

theorem stepARow_circ_none {n : ℕ} (cm : CostModel) (m s0 : ℕ) (patt : ℕ → Option ℕ)
    (st : SynthState n) (row : ℕ) (hp : patt (subRowKey st.mat row s0 m) = none) :
    (stepARow cm m s0 patt st row).2.circ = st.circ := by
  simp only [stepARow, hp]

theorem stepARow_mat_some {n : ℕ} (cm : CostModel) (m s0 : ℕ) (patt : ℕ → Option ℕ)
    (st : SynthState n) (row src : ℕ) (hp : patt (subRowKey st.mat row s0 m) = some src) :
    (stepARow cm m s0 patt st row).2.mat = rowAdd st.mat row src := by
  simp only [stepARow, hp]

theorem stepARow_patt_some {n : ℕ} (cm : CostModel) (m s0 : ℕ) (patt : ℕ → Option ℕ)
    (st : SynthState n) (row src : ℕ) (hp : patt (subRowKey st.mat row s0 m) = some src) :
    (stepARow cm m s0 patt st row).1 = patt := by
  simp only [stepARow, hp]

theorem stepARow_cost_some {n : ℕ} (cm : CostModel) (m s0 : ℕ) (patt : ℕ → Option ℕ)
    (st : SynthState n) (row src : ℕ) (hp : patt (subRowKey st.mat row s0 m) = some src) :
    (stepARow cm m s0 patt st row).2.cost =
      st.cost + (m * cm.entryRead + cm.pattLookup) + n * cm.rowOpEntry + cm.gateEmit := by
  simp only [stepARow, hp]

theorem stepARow_circ_some {n : ℕ} (cm : CostModel) (m s0 : ℕ) (patt : ℕ → Option ℕ)
    (st : SynthState n) (row src : ℕ) (hp : patt (subRowKey st.mat row s0 m) = some src) :
    (stepARow cm m s0 patt st row).2.circ = (src, row) :: st.circ := by
  simp only [stepARow, hp]

def aBound (cm : CostModel) (n m : ℕ) : ℕ :=
  m * cm.entryRead + cm.pattLookup + cm.pattStore + n * cm.rowOpEntry + cm.gateEmit

theorem stepARow_cost_le {n : ℕ} (cm : CostModel) (m s0 : ℕ) (patt : ℕ → Option ℕ)
    (st : SynthState n) (row : ℕ) :
    (stepARow cm m s0 patt st row).2.cost ≤ st.cost + aBound cm n m := by
  simp only [aBound]
  simp only [stepARow]
  split
  · dsimp only
    omega
  · dsimp only
    omega

theorem stepARow_circ_le {n : ℕ} (cm : CostModel) (m s0 : ℕ) (patt : ℕ → Option ℕ)
    (st : SynthState n) (row : ℕ) :
    (stepARow cm m s0 patt st row).2.circ.length ≤ st.circ.length + 1 := by
  by_cases hp : patt (subRowKey st.mat row s0 m) = none
  · rw [stepARow_circ_none cm m s0 patt st row hp]
    omega
  · cases hsrc : patt (subRowKey st.mat row s0 m) with
    | none => exact absurd hsrc hp
    | some src =>
        rw [stepARow_circ_some cm m s0 patt st row src hsrc]
        simp only [List.length_cons]
        omega

def StepAProp {n : ℕ} (s0 m k : ℕ) (patt : ℕ → Option ℕ)
    (mat : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  ∀ r, s0 ≤ r → r < k → subRowKey mat r s0 m ≠ 0 → patt (subRowKey mat r s0 m) = some r

def stepAInit {n : ℕ} (cm : CostModel) (m : ℕ) (st : SynthState n) : SynthState n :=
  { st with cost := st.cost + (2 : ℕ) ^ m * cm.pattInit }

def stepAFold {n : ℕ} (cm : CostModel) (m s0 : ℕ) (stInit : SynthState n) :
    (ℕ → Option ℕ) × SynthState n :=
  List.foldl (fun (acc : (ℕ → Option ℕ) × SynthState n) (row : ℕ) => stepARow cm m s0 acc.1 acc.2 row)
    ((fun _ => none), stInit) (List.range' s0 (n - s0))

theorem stepA_fold_main {n : ℕ} (cm : CostModel) (m s0 : ℕ) (st : SynthState n) :
    StepAProp s0 m (s0 + (n - s0)) (stepAFold cm m s0 (stepAInit cm m st)).1
        (stepAFold cm m s0 (stepAInit cm m st)).2.mat ∧
      (stepAFold cm m s0 (stepAInit cm m st)).2.cost + (2 : ℕ) ^ m * (n * cm.rowOpEntry) ≥
        (stepAInit cm m st).cost + (n - s0) * (n * cm.rowOpEntry) := by
  have hfold := foldl_range'_P
    (fun (acc : (ℕ → Option ℕ) × SynthState n) (row : ℕ) => stepARow cm m s0 acc.1 acc.2 row)
    (fun k acc => StepAProp s0 m k acc.1 acc.2.mat ∧
      (∀ key src, acc.1 key = some src → src < k ∧ subRowKey acc.2.mat src s0 m = key) ∧
      ∃ S : Finset ℕ, S ⊆ Finset.range (2 ^ m) ∧
        (∀ key, acc.1 key = none ↔ key ∉ S) ∧
        (stepAInit cm m st).cost + (k - s0) * (n * cm.rowOpEntry) ≤
          acc.2.cost + S.card * (n * cm.rowOpEntry))
    (n - s0) s0 ((fun _ => none), stepAInit cm m st)
    (by
      refine ⟨?_, ?_, ?_⟩
      · intro r hr1 hr2
        omega
      · intro key src h
        simp at h
      · refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
        · intro key
          simp
        · simp [stepAInit]) (by
      intro k acc hk1 hk2 hPk
      rcases hPk with ⟨hProp, hPp, S, hSsub, hSiff, hScost⟩
      have hkn : k < n := by omega
      simp only [StepAProp] at hProp ⊢
      cases hp : acc.1 (subRowKey acc.2.mat k s0 m) with
      | none =>
          rw [stepARow_mat_none cm m s0 acc.1 acc.2 k hp,
            stepARow_patt_none cm m s0 acc.1 acc.2 k hp,
            stepARow_cost_none cm m s0 acc.1 acc.2 k hp]
          refine ⟨?_, ?_, ?_⟩
          · intro r hr1 hr2 hne
            by_cases hrk : r = k
            · subst r
              rw [Function.update_self]
            · have hrk' : r < k := by omega
              have hpk := hProp r hr1 hrk' hne
              have hneq : subRowKey acc.2.mat r s0 m ≠ subRowKey acc.2.mat k s0 m := by
                intro heqk
                rw [heqk, hp] at hpk
                simp at hpk
              rw [Function.update_of_ne hneq]
              exact hpk
          · intro key' src' hupd
            by_cases hkk : key' = subRowKey acc.2.mat k s0 m
            · subst key'
              rw [Function.update_self] at hupd
              have hks : k = src' := Option.some.inj hupd
              subst src'
              exact ⟨by omega, rfl⟩
            · rw [Function.update_of_ne hkk] at hupd
              have hold := hPp key' src' hupd
              exact ⟨by omega, hold.2⟩
          · refine ⟨insert (subRowKey acc.2.mat k s0 m) S, ?_, ?_, ?_⟩
            · exact Finset.insert_subset
                (Finset.mem_range.mpr (subRowKey_lt acc.2.mat k s0 m)) hSsub
            · intro key'
              by_cases hkey' : key' = subRowKey acc.2.mat k s0 m
              · subst key'
                simp
              · rw [Function.update_of_ne hkey']
                simp [hkey', hSiff key']
            · have hkeyS : subRowKey acc.2.mat k s0 m ∉ S := (hSiff _).mp hp
              have hcard : (insert (subRowKey acc.2.mat k s0 m) S).card = S.card + 1 :=
                Finset.card_insert_of_notMem hkeyS
              have hksub : k + 1 - s0 = (k - s0) + 1 := by omega
              rw [hcard, hksub]
              have hmul : (S.card + 1) * (n * cm.rowOpEntry) =
                  S.card * (n * cm.rowOpEntry) + n * cm.rowOpEntry := by ring
              have hmul2 : ((k - s0) + 1) * (n * cm.rowOpEntry) =
                  (k - s0) * (n * cm.rowOpEntry) + n * cm.rowOpEntry := by ring
              rw [hmul, hmul2]
              omega
      | some src =>
          rw [stepARow_mat_some cm m s0 acc.1 acc.2 k src hp,
            stepARow_patt_some cm m s0 acc.1 acc.2 k src hp,
            stepARow_cost_some cm m s0 acc.1 acc.2 k src hp]
          refine ⟨?_, ?_, ?_⟩
          · intro r hr1 hr2 hne
            by_cases hrk : r = k
            · subst r
              have hkey_src := hPp (subRowKey acc.2.mat k s0 m) src hp
              have hzero := rowAdd_subRowKey_self acc.2.mat k src s0 m hkn hkey_src.2.symm
              exact absurd hzero hne
            · have hkeyeq := subRowKey_rowAdd_of_ne acc.2.mat k src r s0 m hrk
              rw [hkeyeq] at hne ⊢
              exact hProp r hr1 (by omega) hne
          · intro key' src' hsome
            have hold := hPp key' src' hsome
            have hne_row : src' ≠ k := by omega
            have hmat_eq := subRowKey_rowAdd_of_ne acc.2.mat k src src' s0 m hne_row
            exact ⟨by omega, hmat_eq.trans hold.2⟩
          · refine ⟨S, hSsub, hSiff, ?_⟩
            have hksub : k + 1 - s0 = (k - s0) + 1 := by omega
            rw [hksub]
            have hmul : ((k - s0) + 1) * (n * cm.rowOpEntry) =
                (k - s0) * (n * cm.rowOpEntry) + n * cm.rowOpEntry := by ring
            rw [hmul]
            omega)
  refine ⟨hfold.1, ?_⟩
  obtain ⟨S, hSsub, hSiff, hScost⟩ := hfold.2.2
  have hScard : S.card ≤ (2 : ℕ) ^ m := by
    have h1 := Finset.card_le_card hSsub
    rw [Finset.card_range] at h1
    exact h1
  have hmul : S.card * (n * cm.rowOpEntry) ≤ (2 : ℕ) ^ m * (n * cm.rowOpEntry) :=
    Nat.mul_le_mul hScard (le_refl _)
  have hksimp : s0 + (n - s0) - s0 = n - s0 := by omega
  rw [hksimp] at hScost
  unfold stepAFold
  omega

theorem stepA_fold_cost_le {n : ℕ} (cm : CostModel) (m s0 : ℕ) (st : SynthState n) :
    (stepAFold cm m s0 (stepAInit cm m st)).2.cost ≤
      (stepAInit cm m st).cost + n * aBound cm n m ∧
    (stepAFold cm m s0 (stepAInit cm m st)).2.circ.length ≤ st.circ.length + n := by
  have hc := foldl_le_const
    (fun p : (ℕ → Option ℕ) × SynthState n => p.2.cost)
    (fun (acc : (ℕ → Option ℕ) × SynthState n) (row : ℕ) => stepARow cm m s0 acc.1 acc.2 row)
    (aBound cm n m) (List.range' s0 (n - s0)) ((fun _ => none), stepAInit cm m st)
    (fun s x => stepARow_cost_le cm m s0 s.1 s.2 x)
  have hg := foldl_le_const
    (fun p : (ℕ → Option ℕ) × SynthState n => p.2.circ.length)
    (fun (acc : (ℕ → Option ℕ) × SynthState n) (row : ℕ) => stepARow cm m s0 acc.1 acc.2 row)
    1 (List.range' s0 (n - s0)) ((fun _ => none), stepAInit cm m st)
    (fun s x => stepARow_circ_le cm m s0 s.1 s.2 x)
  dsimp only at hc hg
  rw [List.length_range'] at hc hg
  have hInitC : (stepAInit cm m st).circ.length = st.circ.length := rfl
  rw [hInitC] at hg
  constructor
  · unfold stepAFold
    have hm1 : (n - s0) * aBound cm n m ≤ n * aBound cm n m :=
      Nat.mul_le_mul (Nat.sub_le _ _) (le_refl _)
    omega
  · unfold stepAFold
    omega

def nonZRows {n : ℕ} (matA : Matrix (Fin n) (Fin n) (ZMod 2)) (s0 m : ℕ) : Finset ℕ :=
  (Finset.range n).filter (fun r => s0 ≤ r ∧ subRowKey matA r s0 m ≠ 0)

theorem nonZRows_card_le {n : ℕ} (matA : Matrix (Fin n) (Fin n) (ZMod 2)) (patt : ℕ → Option ℕ)
    (s0 m : ℕ)
    (hProp : ∀ r, s0 ≤ r → r < n → subRowKey matA r s0 m ≠ 0 →
      patt (subRowKey matA r s0 m) = some r) :
    (nonZRows matA s0 m).card ≤ 2 ^ m := by
  have hmap : (nonZRows matA s0 m).card ≤ (Finset.range (2 ^ m)).card := by
    apply Finset.card_le_card_of_injOn (fun r => subRowKey matA r s0 m)
    · intro r hr
      simp only [nonZRows, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr
      simp only [Finset.mem_coe, Finset.mem_range]
      exact subRowKey_lt matA r s0 m
    · intro r1 hr1 r2 hr2 heq
      simp only [nonZRows, Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hr1 hr2
      have h1 := hProp r1 hr1.2.1 hr1.1 hr1.2.2
      have h2 := hProp r2 hr2.2.1 hr2.1 hr2.2.2
      dsimp only at heq
      have hsome : some r1 = some r2 := by
        rw [← h1, ← h2, heq]
      exact Option.some.inj hsome
  rwa [Finset.card_range] at hmap

def dVar (cm : CostModel) (n : ℕ) : ℕ := 2 * (n * cm.rowOpEntry + cm.gateEmit)

def bcFix (cm : CostModel) (n : ℕ) : ℕ := cm.colSetup + cm.entryRead + n * cm.entryRead

theorem stepBCRow_bool_tt {n : ℕ} (cm : CostModel) (col : ℕ) (diagOne : Bool)
    (st : SynthState n) (row : ℕ) (h : matEntry st.mat row col = 1) (hd : diagOne = true) :
    (stepBCRow cm col diagOne st row).1 = true := by
  simp [stepBCRow, h, hd]

theorem stepBCRow_mat_tt {n : ℕ} (cm : CostModel) (col : ℕ) (diagOne : Bool)
    (st : SynthState n) (row : ℕ) (h : matEntry st.mat row col = 1) (hd : diagOne = true) :
    (stepBCRow cm col diagOne st row).2.mat = rowAdd st.mat row col := by
  simp [stepBCRow, h, hd]

theorem stepBCRow_cost_tt {n : ℕ} (cm : CostModel) (col : ℕ) (diagOne : Bool)
    (st : SynthState n) (row : ℕ) (h : matEntry st.mat row col = 1) (hd : diagOne = true) :
    (stepBCRow cm col diagOne st row).2.cost =
      st.cost + cm.entryRead + n * cm.rowOpEntry + cm.gateEmit := by
  simp [stepBCRow, h, hd]

theorem stepBCRow_circ_tt {n : ℕ} (cm : CostModel) (col : ℕ) (diagOne : Bool)
    (st : SynthState n) (row : ℕ) (h : matEntry st.mat row col = 1) (hd : diagOne = true) :
    (stepBCRow cm col diagOne st row).2.circ.length = st.circ.length + 1 := by
  simp [stepBCRow, h, hd]

theorem stepBCRow_mat_tf {n : ℕ} (cm : CostModel) (col : ℕ) (diagOne : Bool)
    (st : SynthState n) (row : ℕ) (h : matEntry st.mat row col = 1) (hd : diagOne = false) :
    (stepBCRow cm col diagOne st row).2.mat = rowAdd (rowAdd st.mat col row) row col := by
  simp [stepBCRow, h, hd]

theorem stepBCRow_cost_tf {n : ℕ} (cm : CostModel) (col : ℕ) (diagOne : Bool)
    (st : SynthState n) (row : ℕ) (h : matEntry st.mat row col = 1) (hd : diagOne = false) :
    (stepBCRow cm col diagOne st row).2.cost =
      st.cost + cm.entryRead + (n * cm.rowOpEntry + cm.gateEmit) +
        (n * cm.rowOpEntry + cm.gateEmit) := by
  simp [stepBCRow, h, hd]

theorem stepBCRow_circ_tf {n : ℕ} (cm : CostModel) (col : ℕ) (diagOne : Bool)
    (st : SynthState n) (row : ℕ) (h : matEntry st.mat row col = 1) (hd : diagOne = false) :
    (stepBCRow cm col diagOne st row).2.circ.length = st.circ.length + 1 + 1 := by
  simp [stepBCRow, h, hd]

theorem stepBCRow_mat_eq_of_ne_one {n : ℕ} (cm : CostModel) (col : ℕ) (diagOne : Bool)
    (st : SynthState n) (row : ℕ) (h : matEntry st.mat row col ≠ 1) :
    (stepBCRow cm col diagOne st row).2.mat = st.mat := by
  simp [stepBCRow, h]

theorem stepBCRow_cost_of_ne_one {n : ℕ} (cm : CostModel) (col : ℕ) (diagOne : Bool)
    (st : SynthState n) (row : ℕ) (h : matEntry st.mat row col ≠ 1) :
    (stepBCRow cm col diagOne st row).2.cost = st.cost + cm.entryRead := by
  simp [stepBCRow, h]

theorem stepBCRow_circ_of_ne_one {n : ℕ} (cm : CostModel) (col : ℕ) (diagOne : Bool)
    (st : SynthState n) (row : ℕ) (h : matEntry st.mat row col ≠ 1) :
    (stepBCRow cm col diagOne st row).2.circ.length = st.circ.length := by
  simp [stepBCRow, h]

theorem stepBCRow_cost_le {n : ℕ} (cm : CostModel) (col : ℕ) (diagOne : Bool)
    (st : SynthState n) (row : ℕ) :
    (stepBCRow cm col diagOne st row).2.cost ≤ st.cost + (cm.entryRead + dVar cm n) := by
  by_cases h : matEntry st.mat row col = 1
  · by_cases hd : diagOne = true
    · rw [stepBCRow_cost_tt cm col diagOne st row h hd]
      unfold dVar
      omega
    · have hd' : diagOne = false := by
        cases diagOne
        · rfl
        · simp at hd
      rw [stepBCRow_cost_tf cm col diagOne st row h hd']
      unfold dVar
      omega
  · rw [stepBCRow_cost_of_ne_one cm col diagOne st row h]
    unfold dVar
    omega

theorem stepBCRow_cost_ge {n : ℕ} (cm : CostModel) (col : ℕ) (diagOne : Bool)
    (st : SynthState n) (row : ℕ) :
    st.cost + cm.entryRead ≤ (stepBCRow cm col diagOne st row).2.cost := by
  by_cases h : matEntry st.mat row col = 1
  · by_cases hd : diagOne = true
    · rw [stepBCRow_cost_tt cm col diagOne st row h hd]
      omega
    · have hd' : diagOne = false := by
        cases diagOne
        · rfl
        · simp at hd
      rw [stepBCRow_cost_tf cm col diagOne st row h hd']
      omega
  · rw [stepBCRow_cost_of_ne_one cm col diagOne st row h]

theorem stepBCRow_circ_le {n : ℕ} (cm : CostModel) (col : ℕ) (diagOne : Bool)
    (st : SynthState n) (row : ℕ) :
    (stepBCRow cm col diagOne st row).2.circ.length ≤ st.circ.length + 2 := by
  by_cases h : matEntry st.mat row col = 1
  · by_cases hd : diagOne = true
    · rw [stepBCRow_circ_tt cm col diagOne st row h hd]
      omega
    · have hd' : diagOne = false := by
        cases diagOne
        · rfl
        · simp at hd
      rw [stepBCRow_circ_tf cm col diagOne st row h hd']
  · rw [stepBCRow_circ_of_ne_one cm col diagOne st row h]
    omega

theorem stepBCRow_matEntry_of_ne {n : ℕ} (cm : CostModel) (col : ℕ) (diagOne : Bool)
    (st : SynthState n) (row r j : ℕ) (hcol : r ≠ col) (hrow : r ≠ row) :
    matEntry (stepBCRow cm col diagOne st row).2.mat r j = matEntry st.mat r j := by
  simp only [stepBCRow]
  split
  · split
    · exact matEntry_rowAdd_ne st.mat row col r j hrow
    · rw [matEntry_rowAdd_ne _ row col r j hrow, matEntry_rowAdd_ne st.mat col row r j hcol]
  · rfl

def colInv {n : ℕ} (matA : Matrix (Fin n) (Fin n) (ZMod 2)) (s0 m col : ℕ)
    (mat : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  ∀ r, r < n → s0 ≤ r → subRowKey matA r s0 m = 0 → col < r →
    ∀ j, col ≤ j → j < s0 + m → matEntry mat r j = 0

theorem stepBCCol_spec {n : ℕ} (cm : CostModel) (matA : Matrix (Fin n) (Fin n) (ZMod 2))
    (s0 m col : ℕ) (st : SynthState n) (hs0col : s0 ≤ col) (hcol : col < s0 + m)
    (hInv : colInv matA s0 m col st.mat) :
    colInv matA s0 m (col + 1) (stepBCCol cm col st).mat ∧
      (stepBCCol cm col st).cost ≤ st.cost + (bcFix cm n + (nonZRows matA s0 m).card * dVar cm n) ∧
      (stepBCCol cm col st).circ.length ≤ st.circ.length + (nonZRows matA s0 m).card * 2 := by
  have hPinner : ∀ (k : ℕ) (s : Bool × SynthState n), col + 1 ≤ k →
      k < col + 1 + (n - (col + 1)) → colInv matA s0 m col s.2.mat →
      colInv matA s0 m col (stepBCRow cm col s.1 s.2 k).2.mat := by
    intro k s hk1 hk2 hPs r hrn hsr hZ hkr j hj1 hj2
    have hzcol : matEntry s.2.mat r col = 0 := hPs r hrn hsr hZ hkr col (le_refl col) hcol
    by_cases hrk : r = k
    · have hne1 : matEntry s.2.mat k col ≠ 1 := by
        rw [← hrk, hzcol]
        exact zmod2_zero_ne_one
      rw [stepBCRow_mat_eq_of_ne_one cm col s.1 s.2 k hne1]
      exact hPs r hrn hsr hZ hkr j hj1 hj2
    · have hcolne : r ≠ col := by omega
      rw [stepBCRow_matEntry_of_ne cm col s.1 s.2 k r j hcolne hrk]
      exact hPs r hrn hsr hZ hkr j hj1 hj2
  have hP0 : colInv matA s0 m col
      ((if matEntry st.mat col col = 0 then false else true),
        ({ st with cost := st.cost + cm.colSetup + cm.entryRead } : SynthState n)).2.mat := hInv
  have hcostF := foldl_range'_all
    (fun p : Bool × SynthState n => p.2.cost)
    (fun (acc : Bool × SynthState n) (row : ℕ) => stepBCRow cm col acc.1 acc.2 row)
    (fun _ s => colInv matA s0 m col s.2.mat)
    (fun x => cm.entryRead + if x ∈ nonZRows matA s0 m then dVar cm n else 0)
    (n - (col + 1)) (col + 1)
    ((if matEntry st.mat col col = 0 then false else true),
      ({ st with cost := st.cost + cm.colSetup + cm.entryRead } : SynthState n))
    hP0 (by
      intro k s hk1 hk2 hPs
      have hck : col < k := by omega
      have hkns : k < n := by omega
      have hsk : s0 ≤ k := by omega
      refine ⟨hPinner k s hk1 hk2 hPs, ?_⟩
      by_cases hkU : k ∈ nonZRows matA s0 m
      · rw [ite_eq_left hkU]
        exact stepBCRow_cost_le cm col s.1 s.2 k
      · rw [ite_eq_right hkU]
        have hZ : subRowKey matA k s0 m = 0 := by
          simpa [nonZRows, hkns, hsk] using hkU
        have hzero : matEntry s.2.mat k col = 0 := hPs k hkns hsk hZ hck col (le_refl col) hcol
        have hne1 : matEntry s.2.mat k col ≠ 1 := by
          rw [hzero]
          exact zmod2_zero_ne_one
        rw [stepBCRow_cost_of_ne_one cm col s.1 s.2 k hne1]
        omega)
  have hcircF := foldl_range'_all
    (fun p : Bool × SynthState n => p.2.circ.length)
    (fun (acc : Bool × SynthState n) (row : ℕ) => stepBCRow cm col acc.1 acc.2 row)
    (fun _ s => colInv matA s0 m col s.2.mat)
    (fun x => 0 + (if x ∈ nonZRows matA s0 m then 2 else 0))
    (n - (col + 1)) (col + 1)
    ((if matEntry st.mat col col = 0 then false else true),
      ({ st with cost := st.cost + cm.colSetup + cm.entryRead } : SynthState n))
    hP0 (by
      intro k s hk1 hk2 hPs
      have hck : col < k := by omega
      have hkns : k < n := by omega
      have hsk : s0 ≤ k := by omega
      refine ⟨hPinner k s hk1 hk2 hPs, ?_⟩
      by_cases hkU : k ∈ nonZRows matA s0 m
      · rw [ite_eq_left hkU]
        have h := stepBCRow_circ_le cm col s.1 s.2 k
        omega
      · rw [ite_eq_right hkU]
        have hZ : subRowKey matA k s0 m = 0 := by
          simpa [nonZRows, hkns, hsk] using hkU
        have hzero : matEntry s.2.mat k col = 0 := hPs k hkns hsk hZ hck col (le_refl col) hcol
        have hne1 : matEntry s.2.mat k col ≠ 1 := by
          rw [hzero]
          exact zmod2_zero_ne_one
        rw [stepBCRow_circ_of_ne_one cm col s.1 s.2 k hne1]
        omega)
  dsimp only at hcostF hcircF
  have hsumC := map_sum_ite_le cm.entryRead (dVar cm n)
    (List.range' (col + 1) (n - (col + 1))) (nonZRows matA s0 m) (List.nodup_range')
  have hsumG := map_sum_ite_le 0 2
    (List.range' (col + 1) (n - (col + 1))) (nonZRows matA s0 m) (List.nodup_range')
  have hc2 := hcostF.2
  have hg2 := hcircF.2
  have hlen : (List.range' (col + 1) (n - (col + 1))).length ≤ n := by
    rw [List.length_range']
    omega
  have hmulle : (List.range' (col + 1) (n - (col + 1))).length * cm.entryRead ≤ n * cm.entryRead :=
    Nat.mul_le_mul hlen (le_refl _)
  refine ⟨?_, ?_, ?_⟩
  · simp only [stepBCCol]
    have hendP := hcostF.1
    intro r hrn hsr hZ hcr j hj1 hj2
    exact hendP r hrn hsr hZ (by omega) j (by omega) hj2
  · simp only [stepBCCol]
    unfold bcFix
    omega
  · simp only [stepBCCol]
    omega

theorem foldl_ge_const {α : Type*} (proj : α → ℕ) (f : α → ℕ → α) (B : ℕ) (l : List ℕ) (init : α) :
    (∀ s x, proj s + B ≤ proj (f s x)) →
      proj init + l.length * B ≤ proj (List.foldl f init l) := by
  induction l generalizing init with
  | nil => intro _; simp
  | cons x l ih =>
      intro h
      simp only [List.foldl_cons, List.length_cons]
      have h1 := h init x
      have h2 := ih (f init x) h
      have h3 : (l.length + 1) * B = l.length * B + B := by ring
      rw [h3]
      omega

theorem stepBCCol_cost_ge {n : ℕ} (cm : CostModel) (col : ℕ) (st : SynthState n) :
    st.cost ≤ (stepBCCol cm col st).cost := by
  have hf := foldl_ge_const (fun p : Bool × SynthState n => p.2.cost)
    (fun (acc : Bool × SynthState n) (row : ℕ) => stepBCRow cm col acc.1 acc.2 row)
    cm.entryRead (List.range' (col + 1) (n - (col + 1)))
    ((if matEntry st.mat col col = 0 then false else true),
      ({ st with cost := st.cost + cm.colSetup + cm.entryRead } : SynthState n))
    (fun s x => stepBCRow_cost_ge cm col s.1 s.2 x)
  simp only [stepBCCol]
  dsimp only at hf
  omega


theorem list_map_const_sum (l : List ℕ) (B : ℕ) : (l.map (fun _ => B)).sum = l.length * B := by
  induction l with
  | nil => simp
  | cons x l ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons, ih]
      ring

theorem list_map_sum_range {M : Type*} [AddCommMonoid M] (S : ℕ) (g : ℕ → M) :
    ((List.range S).map g).sum = ∑ k ∈ Finset.range S, g k := by
  induction S with
  | zero => simp
  | succ S ih =>
      simp only [List.range_succ]
      rw [List.map_append, List.sum_append, List.map_singleton, List.sum_cons, List.sum_nil, add_zero, ih,
        Finset.sum_range_succ]

theorem foldl_range'_geg {α : Type*} (proj : α → ℕ) (f : α → ℕ → α) (P : ℕ → α → Prop) (g : ℕ → ℕ)
    (len start : ℕ) (init : α) :
    P start init →
    (∀ k s, start ≤ k → k < start + len → P k s →
      P (k + 1) (f s k) ∧ proj s + g k ≤ proj (f s k)) →
    P (start + len) (List.foldl f init (List.range' start len)) ∧
      proj init + ((List.range' start len).map g).sum ≤
        proj (List.foldl f init (List.range' start len)) := by
  induction len generalizing start init with
  | zero =>
      intro hP0 _
      exact ⟨by simpa using hP0, by simp⟩
  | succ L ih =>
      intro hP0 hstep
      have hst := hstep start init (by omega) (by omega) hP0
      have hst2 := hst.2
      have ih' := ih (start + 1) (f init start) hst.1
        (fun k s hk1 hk2 hPk => hstep k s (by omega) (by omega) hPk)
      have hidx : start + 1 + L = start + (L + 1) := by omega
      rw [hidx] at ih'
      have ih2 := ih'.2
      simp only [List.range'_succ, List.foldl_cons, List.map_cons, List.sum_cons]
      exact ⟨ih'.1, by omega⟩

def stepBCFold {n : ℕ} (cm : CostModel) (m s0 : ℕ) (stA : SynthState n) : SynthState n :=
  List.foldl (fun (s : SynthState n) (col : ℕ) => stepBCCol cm col s) stA (List.range' s0 (m - 1))

theorem stepBCFold_spec {n : ℕ} (cm : CostModel) (m s0 : ℕ) (stA : SynthState n)
    (pattA : ℕ → Option ℕ)
    (hAprop : ∀ r, s0 ≤ r → r < n → subRowKey stA.mat r s0 m ≠ 0 →
      pattA (subRowKey stA.mat r s0 m) = some r) :
    (stepBCFold cm m s0 stA).cost ≤
        stA.cost + m * (bcFix cm n + (2 : ℕ) ^ m * dVar cm n) ∧
      (stepBCFold cm m s0 stA).circ.length ≤
        stA.circ.length + m * ((2 : ℕ) ^ m * 2) := by
  have hUcard : (nonZRows stA.mat s0 m).card ≤ 2 ^ m :=
    nonZRows_card_le stA.mat pattA s0 m hAprop
  have hP0 : colInv stA.mat s0 m s0 stA.mat := by
    intro r hrn hsr hZ hcr j hj1 hj2
    exact (subRowKey_eq_zero_iff stA.mat r s0 m).mp hZ j hj1 hj2
  have hcostF := foldl_range'_all
    (fun s : SynthState n => s.cost)
    (fun (s : SynthState n) (col : ℕ) => stepBCCol cm col s)
    (fun col s => colInv stA.mat s0 m col s.mat)
    (fun _ => bcFix cm n + (2 : ℕ) ^ m * dVar cm n)
    (m - 1) s0 stA hP0 (by
      intro col s hk1 hk2 hPs
      have hcol : col < s0 + m := by omega
      have hspec := stepBCCol_spec cm stA.mat s0 m col s hk1 hcol hPs
      refine ⟨hspec.1, ?_⟩
      have hmulU : (nonZRows stA.mat s0 m).card * dVar cm n ≤
          (2 : ℕ) ^ m * dVar cm n := Nat.mul_le_mul hUcard (le_refl _)
      omega)
  have hcircF := foldl_range'_all
    (fun s : SynthState n => s.circ.length)
    (fun (s : SynthState n) (col : ℕ) => stepBCCol cm col s)
    (fun col s => colInv stA.mat s0 m col s.mat)
    (fun _ => (2 : ℕ) ^ m * 2)
    (m - 1) s0 stA hP0 (by
      intro col s hk1 hk2 hPs
      have hcol : col < s0 + m := by omega
      have hspec := stepBCCol_spec cm stA.mat s0 m col s hk1 hcol hPs
      refine ⟨hspec.1, ?_⟩
      have hmulU : (nonZRows stA.mat s0 m).card * 2 ≤ (2 : ℕ) ^ m * 2 :=
        Nat.mul_le_mul hUcard (le_refl _)
      omega)
  have hsum1 := list_map_const_sum (List.range' s0 (m - 1))
    (bcFix cm n + (2 : ℕ) ^ m * dVar cm n)
  have hsum2 := list_map_const_sum (List.range' s0 (m - 1)) ((2 : ℕ) ^ m * 2)
  have hc2 := hcostF.2
  have hg2 := hcircF.2
  rw [hsum1, List.length_range'] at hc2
  rw [hsum2, List.length_range'] at hg2
  unfold stepBCFold
  constructor
  · have hm1 : (m - 1) * (bcFix cm n + (2 : ℕ) ^ m * dVar cm n) ≤
        m * (bcFix cm n + (2 : ℕ) ^ m * dVar cm n) :=
      Nat.mul_le_mul (Nat.sub_le _ _) (le_refl _)
    omega
  · have hm2 : (m - 1) * ((2 : ℕ) ^ m * 2) ≤ m * ((2 : ℕ) ^ m * 2) :=
      Nat.mul_le_mul (Nat.sub_le _ _) (le_refl _)
    omega

theorem stepBCFold_cost_ge {n : ℕ} (cm : CostModel) (m s0 : ℕ) (stA : SynthState n) :
    stA.cost ≤ (stepBCFold cm m s0 stA).cost := by
  have hf := foldl_ge_const (fun s : SynthState n => s.cost)
    (fun (s : SynthState n) (col : ℕ) => stepBCCol cm col s) 0
    (List.range' s0 (m - 1)) stA
    (fun s x => by
      have h := stepBCCol_cost_ge cm x s
      omega)
  unfold stepBCFold
  omega

theorem lwrSection_eq {n : ℕ} (cm : CostModel) (m k : ℕ) (st : SynthState n) :
    lwrSection cm m st k =
      stepBCFold cm m (k * m)
        (stepAFold cm m (k * m) (stepAInit cm m st)).2 := by
  rfl

def secCostBound (cm : CostModel) (n m : ℕ) : ℕ :=
  (2 : ℕ) ^ m * cm.pattInit + n * aBound cm n m + m * (bcFix cm n + (2 : ℕ) ^ m * dVar cm n)

def secCircBound (_cm : CostModel) (n m : ℕ) : ℕ :=
  n + m * ((2 : ℕ) ^ m * 2)

theorem lwrSection_spec {n : ℕ} (cm : CostModel) (m k : ℕ) (st : SynthState n) :
    (lwrSection cm m st k).cost ≤ st.cost + secCostBound cm n m ∧
      (lwrSection cm m st k).circ.length ≤ st.circ.length + secCircBound cm n m ∧
      st.cost + (n - k * m) * (n * cm.rowOpEntry) ≤
        (lwrSection cm m st k).cost + (2 : ℕ) ^ m * (n * cm.rowOpEntry) := by
  have hA := stepA_fold_main cm m (k * m) st
  have hAub := stepA_fold_cost_le cm m (k * m) st
  have hAprop : ∀ r, k * m ≤ r → r < n →
      subRowKey (stepAFold cm m (k * m) (stepAInit cm m st)).2.mat r (k * m) m ≠ 0 →
      (stepAFold cm m (k * m) (stepAInit cm m st)).1
        (subRowKey (stepAFold cm m (k * m) (stepAInit cm m st)).2.mat r (k * m) m) = some r := by
    intro r hr1 hr2 hne
    exact hA.1 r hr1 (by omega) hne
  have hBC := stepBCFold_spec cm m (k * m)
    (stepAFold cm m (k * m) (stepAInit cm m st)).2
    (stepAFold cm m (k * m) (stepAInit cm m st)).1 hAprop
  have hBCge := stepBCFold_cost_ge cm m (k * m)
    (stepAFold cm m (k * m) (stepAInit cm m st)).2
  have hInitCost : (stepAInit cm m st).cost = st.cost + (2 : ℕ) ^ m * cm.pattInit := rfl
  rw [lwrSection_eq]
  refine ⟨?_, ?_, ?_⟩
  · unfold secCostBound
    omega
  · unfold secCircBound
    omega
  · omega

theorem numSections_facts {n m : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    n ≤ numSections n m * m ∧ numSections n m * m + 1 ≤ n + m ∧
      numSections n m ≤ n ∧ ∀ k, k < numSections n m → k * m < n := by
  have hne : m ≠ 0 := by omega
  have hnum : numSections n m = (n + m - 1) / m := by
    simp [numSections, hne]
  have hdiv1 : numSections n m * m ≤ n + m - 1 := by
    rw [hnum]
    exact Nat.div_mul_le_self (n + m - 1) m
  have hadd := Nat.div_add_mod' (n + m - 1) m
  have hmod := Nat.mod_lt (n + m - 1) (by omega : 0 < m)
  rw [← hnum] at hadd
  have hge : n ≤ numSections n m * m := by omega
  have hSle : numSections n m ≤ n := by
    have hnm : n ≤ n * m := by
      have h := Nat.mul_le_mul (le_refl n) hm
      rwa [Nat.mul_one] at h
    have hexp : (n + 1) * m = n * m + m := by ring
    have hlt : (n + m - 1) < (n + 1) * m := by omega
    have hd : (n + m - 1) / m < n + 1 := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr hlt
    rw [← hnum] at hd
    omega
  refine ⟨hge, by omega, hSle, ?_⟩
  intro k hk
  have hkm : (k + 1) * m ≤ numSections n m * m := Nat.mul_le_mul (by omega) (le_refl m)
  have hexp : (k + 1) * m = k * m + m := by ring
  rw [hexp] at hkm
  omega

theorem lwrCnotSynth_cost_le {n : ℕ} (cm : CostModel) (m : ℕ)
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (lwrCnotSynth cm m A).cost ≤ (numSections n m) * secCostBound cm n m := by
  have h := foldl_le_const (fun s : SynthState n => s.cost) (lwrSection cm m)
    (secCostBound cm n m) (List.range (numSections n m))
    ({ mat := A, circ := [], cost := 0 } : SynthState n)
    (fun s x => (lwrSection_spec cm m x s).1)
  dsimp only at h
  have hlen : (List.range (numSections n m)).length = numSections n m := List.length_range
  rw [hlen] at h
  unfold lwrCnotSynth
  omega

theorem lwrCnotSynth_circ_le {n : ℕ} (cm : CostModel) (m : ℕ)
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (lwrCnotSynth cm m A).circ.length ≤ (numSections n m) * secCircBound cm n m := by
  have h := foldl_le_const (fun s : SynthState n => s.circ.length) (lwrSection cm m)
    (secCircBound cm n m) (List.range (numSections n m))
    ({ mat := A, circ := [], cost := 0 } : SynthState n)
    (fun s x => (lwrSection_spec cm m x s).2.1)
  dsimp only at h
  have hlen : (List.range (numSections n m)).length = numSections n m := List.length_range
  have hnil : ([] : List (ℕ × ℕ)).length = 0 := rfl
  rw [hlen, hnil] at h
  unfold lwrCnotSynth
  omega

theorem sum_g_closed (S n m : ℕ) (B D : ℝ) :
    2 * (∑ k ∈ Finset.range S, (((n : ℝ) - (k : ℝ) * (m : ℝ)) * B - D)) =
      (S : ℝ) * ((2 * (n : ℝ) - (m : ℝ) * ((S : ℝ) - 1)) * B - 2 * D) := by
  induction S with
  | zero => simp
  | succ S ih =>
      rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]
      ring

theorem lwrCnotSynth_stepA_lower {n : ℕ} (cm : CostModel) (m : ℕ)
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((numSections n m : ℕ) : ℝ) *
        ((n : ℝ) * ((n : ℝ) * (cm.rowOpEntry : ℝ)) -
          2 * ((2 : ℝ) ^ m * ((n : ℝ) * (cm.rowOpEntry : ℝ)))) ≤
      2 * ((lwrCnotSynth cm m A).cost : ℝ) := by
  have hnsec := numSections_facts hm hn
  have hsum := foldl_ge_sum_real
    (fun st : SynthState n => (st.cost : ℝ))
    (lwrSection cm m)
    (fun k => (((n : ℝ) - (k : ℝ) * (m : ℝ)) * ((n : ℝ) * (cm.rowOpEntry : ℝ)) -
      ((2 : ℝ) ^ m * ((n : ℝ) * (cm.rowOpEntry : ℝ)))))
    (List.range (numSections n m))
    ({ mat := A, circ := [], cost := 0 } : SynthState n)
    (by
      intro s x hx
      rw [List.mem_range] at hx
      have hxm : x * m < n := hnsec.2.2.2 x hx
      have hcastN : ((n - x * m : ℕ) : ℝ) = (n : ℝ) - (x : ℝ) * (m : ℝ) := by
        rw [Nat.cast_sub (by omega : x * m ≤ n), Nat.cast_mul]
      have hleN := (lwrSection_spec cm m x s).2.2
      have hleR : (s.cost : ℝ) + (((n - x * m : ℕ) : ℝ) * ((n * cm.rowOpEntry : ℕ) : ℝ)) ≤
          ((lwrSection cm m s x).cost : ℝ) +
            (((2 : ℕ) ^ m * (n * cm.rowOpEntry) : ℕ) : ℝ) := by
        exact_mod_cast hleN
      rw [hcastN] at hleR
      push_cast at hleR
      linarith)
  rw [list_map_sum_range] at hsum
  simp only [] at hsum
  have hclosed := sum_g_closed (numSections n m) n m
    ((n : ℝ) * (cm.rowOpEntry : ℝ)) ((2 : ℝ) ^ m * ((n : ℝ) * (cm.rowOpEntry : ℝ)))
  have hSm : (numSections n m : ℝ) * (m : ℝ) + 1 ≤ (n : ℝ) + (m : ℝ) := by
    have h := hnsec.2.1
    have hR : ((numSections n m * m + 1 : ℕ) : ℝ) ≤ ((n + m : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hR
    exact hR
  have hBnonneg : (0 : ℝ) ≤ (n : ℝ) * (cm.rowOpEntry : ℝ) := by positivity
  have hX : (n : ℝ) ≤ 2 * (n : ℝ) - (m : ℝ) * ((numSections n m : ℝ) - 1) := by
    linarith
  have hXB := mul_le_mul_of_nonneg_right hX hBnonneg
  have hSnonneg : (0 : ℝ) ≤ (numSections n m : ℝ) := by positivity
  have hsmall : (n : ℝ) * ((n : ℝ) * (cm.rowOpEntry : ℝ)) -
      2 * ((2 : ℝ) ^ m * ((n : ℝ) * (cm.rowOpEntry : ℝ))) ≤
      (2 * (n : ℝ) - (m : ℝ) * ((numSections n m : ℝ) - 1)) * ((n : ℝ) * (cm.rowOpEntry : ℝ)) -
      2 * ((2 : ℝ) ^ m * ((n : ℝ) * (cm.rowOpEntry : ℝ))) := by
    linarith
  have hmulS := mul_le_mul_of_nonneg_left hsmall hSnonneg
  unfold lwrCnotSynth at *
  linarith


def geLVal (n k r c : ℕ) : ZMod 2 :=
  if r < n ∧ c < n ∧ ((r < k ∧ c = r) ∨ (k ≤ r ∧ k ≤ c ∧ c ≤ r)) then (1 : ZMod 2) else 0

def geLMat (n k : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => geLVal n k i.val j.val

theorem matEntry_geLVal_all {n : ℕ} (k r c : ℕ) :
    matEntry (geLMat n k) r c = geLVal n k r c := by
  by_cases hr : r < n
  · by_cases hc : c < n
    · rw [matEntry_eq_of_lt (geLMat n k) hr hc]
      rfl
    · rw [matEntry_right_ge (geLMat n k) r c (by omega)]
      unfold geLVal
      rw [ite_eq_right (show ¬ (r < n ∧ c < n ∧ ((r < k ∧ c = r) ∨ (k ≤ r ∧ k ≤ c ∧ c ≤ r))) from fun hh => hc hh.2.1)]
  · rw [matEntry_left_ge (geLMat n k) r c (by omega)]
    unfold geLVal
    rw [ite_eq_right (show ¬ (r < n ∧ c < n ∧ ((r < k ∧ c = r) ∨ (k ≤ r ∧ k ≤ c ∧ c ≤ r))) from fun hh => hr hh.1)]

theorem geLMat_zero (n : ℕ) : geLMat n 0 = lowTriM n := by
  funext i j
  simp [geLMat, geLVal, lowTriM, i.isLt, j.isLt]

theorem geLVal_row_lt (n k r c : ℕ) (hr : r < k + 1) :
    geLVal n k r c = geLVal n (k + 1) r c := by
  unfold geLVal
  split_ifs
  all_goals first | rfl | omega

theorem geLVal_self_add (n k row c : ℕ) (h : k < row) (hrow : row < n) :
    geLVal n k row c + geLVal n (k + 1) k c = geLVal n (k + 1) row c := by
  unfold geLVal
  split_ifs
  all_goals first | rfl | omega

theorem geLVal_left_ge (n k r c : ℕ) (hr : n ≤ r) : geLVal n k r c = 0 := by
  unfold geLVal
  split_ifs
  all_goals first | rfl | omega

theorem geLVal_entry_col (n k row : ℕ) (hkn : k < n) (hrn : row < n) (hkr : k < row) :
    geLVal n k row k = 1 := by
  unfold geLVal
  split_ifs
  all_goals first | rfl | omega

theorem geLVal_diag (n k : ℕ) (hkn : k < n) : geLVal n k k k = 1 := by
  unfold geLVal
  split_ifs
  all_goals first | rfl | omega

theorem foldl_range'_ge {α : Type*} (proj : α → ℕ) (f : α → ℕ → α) (P : ℕ → α → Prop) (B : ℕ)
    (len start : ℕ) (init : α) :
    P start init →
    (∀ k s, start ≤ k → k < start + len → P k s →
      P (k + 1) (f s k) ∧ proj s + B ≤ proj (f s k)) →
    P (start + len) (List.foldl f init (List.range' start len)) ∧
      proj init + len * B ≤ proj (List.foldl f init (List.range' start len)) := by
  induction len generalizing start init with
  | zero =>
      intro hP0 _
      exact ⟨by simpa using hP0, by simp⟩
  | succ L ih =>
      intro hP0 hstep
      have hst := hstep start init (by omega) (by omega) hP0
      have hst2 := hst.2
      have ih' := ih (start + 1) (f init start) hst.1
        (fun k s hk1 hk2 hPk => hstep k s (by omega) (by omega) hPk)
      have hidx : start + 1 + L = start + (L + 1) := by omega
      rw [hidx] at ih'
      have ih2 := ih'.2
      rw [List.range'_succ, List.foldl_cons]
      constructor
      · exact ih'.1
      · have hLB : (L + 1) * B = L * B + B := by ring
        rw [hLB]
        omega

def cInner (cm : CostModel) (n : ℕ) : ℕ :=
  cm.entryRead + n * cm.rowOpEntry + cm.gateEmit

theorem stepBCCol_geLMat {n : ℕ} (cm : CostModel) (st : SynthState n) (col : ℕ)
    (hcoln : col < n) (hstmat : st.mat = geLMat n col) :
    (stepBCCol cm col st).mat = geLMat n (col + 1) ∧
      st.cost + (n - (col + 1)) * cInner cm n ≤ (stepBCCol cm col st).cost := by
  have hdiag : matEntry st.mat col col = 1 := by
    rw [hstmat, matEntry_geLVal_all, geLVal_diag n col hcoln]
  have hinit_bool : (if matEntry st.mat col col = 0 then false else true) = true := by
    rw [hdiag]
    simp
  have hPinner := foldl_range'_ge
    (fun p : Bool × SynthState n => p.2.cost)
    (fun (acc : Bool × SynthState n) (row : ℕ) => stepBCRow cm col acc.1 acc.2 row)
    (fun row acc => acc.1 = true ∧
      ∀ r c, matEntry acc.2.mat r c =
        if r < row then geLVal n (col + 1) r c else geLVal n col r c)
    (cInner cm n) (n - (col + 1)) (col + 1)
    ((if matEntry st.mat col col = 0 then false else true),
      ({ st with cost := st.cost + cm.colSetup + cm.entryRead } : SynthState n))
    (by
      constructor
      · exact hinit_bool
      · intro r c
        change matEntry st.mat r c = _
        rw [hstmat, matEntry_geLVal_all]
        by_cases hr : r < col + 1
        · rw [ite_eq_left hr, geLVal_row_lt n col r c hr]
        · rw [ite_eq_right hr])
    (by
      intro k s hk1 hk2 hPs
      have hk_col : col < k := by omega
      have hk_n : k < n := by omega
      have hmk1 : matEntry s.2.mat k col = 1 := by
        rw [hPs.2 k col, ite_eq_right (show ¬ k < k by omega),
          geLVal_entry_col n col k hcoln hk_n hk_col]
      have hb_tt := stepBCRow_bool_tt cm col s.1 s.2 k hmk1 hPs.1
      have hmat_tt := stepBCRow_mat_tt cm col s.1 s.2 k hmk1 hPs.1
      have hcost_tt := stepBCRow_cost_tt cm col s.1 s.2 k hmk1 hPs.1
      constructor
      · refine ⟨by rw [hb_tt], ?_⟩
        intro r c
        rw [hmat_tt]
        by_cases hrn : r < n
        · rw [matEntry_rowAdd_all, ite_eq_left hrn]
          by_cases hrk : r = k
          · subst r
            rw [ite_eq_left (Eq.refl k), hPs.2 k c, hPs.2 col c,
              ite_eq_right (show ¬ k < k by omega), ite_eq_left hk_col,
              ite_eq_left (show k < k + 1 by omega)]
            exact geLVal_self_add n col k c hk_col hk_n
          · rw [ite_eq_right hrk, hPs.2 r c]
            by_cases hrr : r < k
            · rw [ite_eq_left hrr, ite_eq_left (show r < k + 1 by omega)]
            · rw [ite_eq_right hrr, ite_eq_right (show ¬ r < k + 1 by omega)]
        · rw [matEntry_rowAdd_all, ite_eq_right hrn]
          by_cases hrr : r < k + 1
          · rw [ite_eq_left hrr, geLVal_left_ge n (col + 1) r c (by omega)]
          · rw [ite_eq_right hrr, geLVal_left_ge n col r c (by omega)]
      · have hcost_step : s.2.cost + cInner cm n ≤ (stepBCRow cm col s.1 s.2 k).2.cost := by
          rw [hcost_tt]
          unfold cInner
          omega
        exact hcost_step)
  have hidx : col + 1 + (n - (col + 1)) = n := by omega
  rw [hidx] at hPinner
  have hmat_end := hPinner.1.2
  have hcost_clean :
      (st.cost + cm.colSetup + cm.entryRead) + (n - (col + 1)) * cInner cm n ≤
        (List.foldl (fun (acc : Bool × SynthState n) (row : ℕ) => stepBCRow cm col acc.1 acc.2 row)
          ((if matEntry st.mat col col = 0 then false else true),
            ({ st with cost := st.cost + cm.colSetup + cm.entryRead } : SynthState n))
          (List.range' (col + 1) (n - (col + 1)))).2.cost := hPinner.2
  constructor
  · simp only [stepBCCol]
    apply Matrix.ext
    intro i j
    have h := hmat_end i.val j.val
    rw [ite_eq_left i.isLt] at h
    rw [matEntry_eq_of_lt _ i.isLt j.isLt] at h
    rw [← matEntry_geLVal_all (col + 1) i.val j.val] at h
    rw [matEntry_eq_of_lt _ i.isLt j.isLt] at h
    exact h
  · simp only [stepBCCol]
    omega

theorem gePass_lowTri_cost_ge {n : ℕ} (cm : CostModel) :
    n * (n - 1) * cInner cm n ≤ 2 * (gePass cm (lowTriM n)).cost := by
  have hP0 : ({ mat := lowTriM n, circ := [], cost := 0 } : SynthState n).mat = geLMat n 0 := by
    rw [geLMat_zero]
  have hfold := foldl_range'_geg
    (fun s : SynthState n => s.cost)
    (fun (st : SynthState n) (col : ℕ) => stepBCCol cm col st)
    (fun col s => s.mat = geLMat n col)
    (fun col => (n - (col + 1)) * cInner cm n)
    n 0 ({ mat := lowTriM n, circ := [], cost := 0 } : SynthState n)
    hP0 (by
      intro k s hk1 hk2 hPs
      have hkn : k < n := by omega
      have hs := stepBCCol_geLMat cm s k hkn hPs
      refine ⟨hs.1, ?_⟩
      omega)
  have hmat_zero : ({ mat := lowTriM n, circ := [], cost := 0 } : SynthState n).cost = 0 := rfl
  dsimp only at hfold
  rw [← List.range_eq_range'] at hfold
  have hsum := hfold.2
  rw [list_map_sum_range] at hsum
  rw [← Finset.sum_mul] at hsum
  have hS1 : (∑ col ∈ Finset.range n, (n - (col + 1))) = ∑ col ∈ Finset.range n, (n - 1 - col) := by
    apply Finset.sum_congr rfl
    intro col hcol
    rw [Finset.mem_range] at hcol
    omega
  have hS3 := Finset.sum_range_reflect (fun i : ℕ => i) n
  have hS4 := Finset.sum_range_id_mul_two n
  have hS2 : (∑ col ∈ Finset.range n, (n - (col + 1))) * 2 = n * (n - 1) := by
    rw [hS1]
    omega
  have hid : n * (n - 1) * cInner cm n =
      2 * ((∑ col ∈ Finset.range n, (n - (col + 1))) * cInner cm n) := by
    rw [← hS2]
    ring
  rw [hid]
  simp only [gePass]
  omega

theorem nat_lt_two_pow (m : ℕ) : m < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.pow_succ]
      omega

theorem mParam_cast_bounds {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    ((mParam α n : ℕ) : ℝ) ≤ α * (Real.log (n : ℝ) / Real.log 2) ∧
      α * (Real.log (n : ℝ) / Real.log 2) - 1 < ((mParam α n : ℕ) : ℝ) := by
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hLnonneg : 0 ≤ Real.log (n : ℝ) / Real.log 2 := div_nonneg hlogn (le_of_lt hlog2)
  have h1 : ((mParam α n : ℕ) : ℝ) ≤ α * (Real.log (n : ℝ) / Real.log 2) := by
    unfold mParam
    exact Nat.floor_le (mul_nonneg (le_of_lt hα) hLnonneg)
  have h2 := Nat.lt_floor_add_one (α * (Real.log (n : ℝ) / Real.log 2))
  have h2' : α * (Real.log (n : ℝ) / Real.log 2) - 1 < ((mParam α n : ℕ) : ℝ) := by
    unfold mParam
    linarith
  exact ⟨h1, h2'⟩

theorem mParam_two_pow_le_rpow {α : ℝ} (hα : 0 < α) {n : ℕ} (hn : 1 ≤ n) :
    ((2 ^ mParam α n : ℕ) : ℝ) ≤ (n : ℝ) ^ α := by
  have hmn := mParam_cast_bounds hα hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog2ne : Real.log 2 ≠ 0 := ne_of_gt hlog2
  have h1 := mul_le_mul_of_nonneg_right hmn.1 (le_of_lt hlog2)
  have h2 : (α * (Real.log (n : ℝ) / Real.log 2)) * Real.log 2 = Real.log (n : ℝ) * α := by
    field_simp
  rw [h2] at h1
  have h3 : Real.exp (Real.log 2 * ((mParam α n : ℕ) : ℝ)) ≤ Real.exp (Real.log (n : ℝ) * α) := by
    apply Real.exp_le_exp.mpr
    linarith
  have h4 : Real.exp (Real.log 2 * ((mParam α n : ℕ) : ℝ)) = ((2 ^ mParam α n : ℕ) : ℝ) := by
    rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    exact (Nat.cast_pow 2 (mParam α n)).symm
  rw [h4] at h3
  rw [Real.rpow_def_of_pos hnpos α]
  exact h3

theorem mParam_two_pow_le_self {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {n : ℕ} (hn : 1 ≤ n) :
    2 ^ mParam α n ≤ n := by
  have hmn := mParam_cast_bounds hα hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog2ne : Real.log 2 ≠ 0 := ne_of_gt hlog2
  have h1 := mul_le_mul_of_nonneg_right hmn.1 (le_of_lt hlog2)
  have h2 : (α * (Real.log (n : ℝ) / Real.log 2)) * Real.log 2 = α * Real.log (n : ℝ) := by
    field_simp
  rw [h2] at h1
  have h4 : Real.exp (Real.log 2 * ((mParam α n : ℕ) : ℝ)) = ((2 ^ mParam α n : ℕ) : ℝ) := by
    rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    exact (Nat.cast_pow 2 (mParam α n)).symm
  have hR : ((2 ^ mParam α n : ℕ) : ℝ) ≤ (n : ℝ) := by
    rw [← h4]
    calc
      Real.exp (Real.log 2 * ((mParam α n : ℕ) : ℝ)) ≤
          Real.exp (Real.log (n : ℝ) * 1) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      _ = (n : ℝ) := by rw [mul_one, Real.exp_log hnpos]
  exact_mod_cast hR

theorem mParam_ev_ge_one_le_self {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ mParam α n ∧ mParam α n ≤ n := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have htend : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ n : ℕ in Filter.atTop, 2 * Real.log 2 / α ≤ Real.log (n : ℝ) :=
    htend.eventually (Filter.eventually_ge_atTop _)
  have hev2 : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℕ) ≤ n := Filter.eventually_ge_atTop 2
  filter_upwards [hev1, hev2] with n hn1 hn2
  have hx : (2 : ℝ) ≤ α * (Real.log (n : ℝ) / Real.log 2) := by
    rw [← mul_div_assoc]
    rw [le_div_iff₀ hlog2]
    have hmul := (div_le_iff₀ hα).mp hn1
    linarith
  have hm1 : 1 ≤ mParam α n := by
    unfold mParam
    have hfl : ((1 : ℕ) : ℝ) ≤ α * (Real.log (n : ℝ) / Real.log 2) := by
      simp only [Nat.cast_one]
      linarith
    exact Nat.le_floor hfl
  have h2n : 2 ^ mParam α n ≤ n :=
    mParam_two_pow_le_self hα (le_of_lt hα1) (by omega : 1 ≤ n)
  have hlt2 := nat_lt_two_pow (mParam α n)
  exact ⟨hm1, by omega⟩

theorem eventually_rpow_le_div {r c : ℝ} (hr : r < 3) (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (n : ℝ) ^ r ≤ c * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) := by
  have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ (3 - r)) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop (sub_pos.mpr hr)).tendsto_div_nhds_zero
  have h2 : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ (3 - r)) Filter.atTop (nhds 0) := by
    have hcast : Filter.Tendsto (fun n : ℕ => (n : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop
    exact h1.comp hcast
  have h3 : ∀ᶠ n : ℕ in Filter.atTop, Real.log (n : ℝ) / (n : ℝ) ^ (3 - r) < c :=
    h2.eventually_lt_const hc
  have h4 : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℕ) ≤ n := Filter.eventually_ge_atTop 2
  have h5 := h3.and h4
  rcases Filter.eventually_atTop.mp h5 with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hpair := hN n hn
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hpair.2)
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpair.2
    linarith
  have hpow : (0 : ℝ) < (n : ℝ) ^ (3 - r) := Real.rpow_pos_of_pos hnpos _
  have hratio := hpair.1
  rw [div_lt_iff₀ hpow] at hratio
  have hmul := mul_le_mul_of_nonneg_left (le_of_lt hratio) (le_of_lt (Real.rpow_pos_of_pos hnpos r))
  have hpowmul : (n : ℝ) ^ r * (n : ℝ) ^ (3 - r) = (n : ℝ) ^ 3 := by
    have h0 := (Real.rpow_add hnpos r (3 - r)).symm
    have h3' : r + (3 - r) = ((3 : ℕ) : ℝ) := by ring
    rw [h3'] at h0
    rw [Real.rpow_natCast] at h0
    exact h0
  rw [← mul_div_assoc, le_div_iff₀ hlog]
  have hgoal1 : (n : ℝ) ^ r * Real.log (n : ℝ) ≤ c * (n : ℝ) ^ 3 := by
    calc
      (n : ℝ) ^ r * Real.log (n : ℝ) ≤ (n : ℝ) ^ r * (c * (n : ℝ) ^ (3 - r)) := hmul
      _ = c * ((n : ℝ) ^ r * (n : ℝ) ^ (3 - r)) := by ring
      _ = c * (n : ℝ) ^ 3 := by rw [hpowmul]
  exact hgoal1

def colCostB (cm : CostModel) (n : ℕ) : ℕ :=
  cm.colSetup + cm.entryRead + n * (cm.entryRead + dVar cm n)

theorem stepBCCol_cost_crude {n : ℕ} (cm : CostModel) (col : ℕ) (st : SynthState n) :
    (stepBCCol cm col st).cost ≤ st.cost + colCostB cm n := by
  have hclean :
      (List.foldl (fun (acc : Bool × SynthState n) (row : ℕ) => stepBCRow cm col acc.1 acc.2 row)
          ((if matEntry st.mat col col = 0 then false else true),
            ({ st with cost := st.cost + cm.colSetup + cm.entryRead } : SynthState n))
          (List.range' (col + 1) (n - (col + 1)))).2.cost ≤
        (st.cost + cm.colSetup + cm.entryRead) + (n - (col + 1)) * (cm.entryRead + dVar cm n) := by
    have h0 := foldl_le_const
      (fun p : Bool × SynthState n => p.2.cost)
      (fun (acc : Bool × SynthState n) (row : ℕ) => stepBCRow cm col acc.1 acc.2 row)
      (cm.entryRead + dVar cm n) (List.range' (col + 1) (n - (col + 1)))
      ((if matEntry st.mat col col = 0 then false else true),
        ({ st with cost := st.cost + cm.colSetup + cm.entryRead } : SynthState n))
      (fun s x => stepBCRow_cost_le cm col s.1 s.2 x)
    rw [List.length_range'] at h0
    exact h0
  have hmul : (n - (col + 1)) * (cm.entryRead + dVar cm n) ≤
      n * (cm.entryRead + dVar cm n) := Nat.mul_le_mul (Nat.sub_le _ _) (le_refl _)
  simp only [stepBCCol]
  unfold colCostB
  omega

theorem stepBCCol_circ_crude {n : ℕ} (cm : CostModel) (col : ℕ) (st : SynthState n) :
    (stepBCCol cm col st).circ.length ≤ st.circ.length + 2 * n := by
  have hclean :
      (List.foldl (fun (acc : Bool × SynthState n) (row : ℕ) => stepBCRow cm col acc.1 acc.2 row)
          ((if matEntry st.mat col col = 0 then false else true),
            ({ st with cost := st.cost + cm.colSetup + cm.entryRead } : SynthState n))
          (List.range' (col + 1) (n - (col + 1)))).2.circ.length ≤
        st.circ.length + (n - (col + 1)) * 2 := by
    have h0 := foldl_le_const
      (fun p : Bool × SynthState n => p.2.circ.length)
      (fun (acc : Bool × SynthState n) (row : ℕ) => stepBCRow cm col acc.1 acc.2 row)
      2 (List.range' (col + 1) (n - (col + 1)))
      ((if matEntry st.mat col col = 0 then false else true),
        ({ st with cost := st.cost + cm.colSetup + cm.entryRead } : SynthState n))
      (fun s x => stepBCRow_circ_le cm col s.1 s.2 x)
    rw [List.length_range'] at h0
    exact h0
  have hmul : (n - (col + 1)) * 2 ≤ n * 2 := Nat.mul_le_mul (Nat.sub_le _ _) (le_refl _)
  simp only [stepBCCol]
  omega

def geBoundN (cm : CostModel) (n : ℕ) : ℕ :=
  2 * (n * colCostB cm n) + n * n * cm.transposeEntry + 3 * (n * (2 * n)) * cm.circuitOp

theorem gePass_bounds {n : ℕ} (cm : CostModel) (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (gePass cm A).cost ≤ n * colCostB cm n ∧ (gePass cm A).circ.length ≤ n * (2 * n) := by
  have hc : (gePass cm A).cost ≤ 0 + n * colCostB cm n := by
    have h0 := foldl_le_const (fun s : SynthState n => s.cost) (fun s col => stepBCCol cm col s)
      (colCostB cm n) (List.range n) ({ mat := A, circ := [], cost := 0 } : SynthState n)
      (fun s x => stepBCCol_cost_crude cm x s)
    rw [List.length_range] at h0
    exact h0
  have hg : (gePass cm A).circ.length ≤ 0 + n * (2 * n) := by
    have h0 := foldl_le_const (fun s : SynthState n => s.circ.length) (fun s col => stepBCCol cm col s)
      (2 * n) (List.range n) ({ mat := A, circ := [], cost := 0 } : SynthState n)
      (fun s x => stepBCCol_circ_crude cm x s)
    rw [List.length_range] at h0
    exact h0
  omega

theorem gaussianElim_cost_le {n : ℕ} (cm : CostModel) (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    (gaussianElim cm A).cost ≤ geBoundN cm n := by
  have h1 := gePass_bounds cm A
  have h2 := gePass_bounds cm (Matrix.transpose (gePass cm A).mat)
  have hcirc :
      3 * (gePass cm (Matrix.transpose (gePass cm A).mat)).circ.length * cm.circuitOp ≤
        3 * (n * (2 * n)) * cm.circuitOp :=
    Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) h2.2) (le_refl cm.circuitOp)
  have hcost : (gaussianElim cm A).cost =
      (gePass cm A).cost + n * n * cm.transposeEntry +
        (gePass cm (Matrix.transpose (gePass cm A).mat)).cost +
        3 * (gePass cm (Matrix.transpose (gePass cm A).mat)).circ.length * cm.circuitOp := rfl
  rw [hcost]
  unfold geBoundN
  omega

theorem worstGETime_le_nat (cm : CostModel) (n : ℕ) :
    worstGETime cm n ≤ geBoundN cm n := by
  unfold worstGETime
  exact Finset.sup_le (fun A _ => gaussianElim_cost_le cm A)

def C_GE_nat (cm : CostModel) : ℕ :=
  (2 * cm.colSetup + 2 * cm.entryRead) +
    (2 * cm.entryRead + 4 * cm.gateEmit + cm.transposeEntry + 6 * cm.circuitOp) +
    4 * cm.rowOpEntry

theorem geBoundN_le (cm : CostModel) {n : ℕ} (hn1 : 1 ≤ n) :
    geBoundN cm n ≤ C_GE_nat cm * n ^ 3 := by
  have hnpos : 0 < n := by omega
  have hn1p : n ^ 1 ≤ n ^ 3 := Nat.pow_le_pow_right hnpos (by norm_num : (1 : ℕ) ≤ 3)
  rw [Nat.pow_one] at hn1p
  have hn2p : n ^ 2 ≤ n ^ 3 := Nat.pow_le_pow_right hnpos (by norm_num : (2 : ℕ) ≤ 3)
  have hid : geBoundN cm n =
      (2 * cm.colSetup + 2 * cm.entryRead) * n +
        (2 * cm.entryRead + 4 * cm.gateEmit + cm.transposeEntry + 6 * cm.circuitOp) * n ^ 2 +
        (4 * cm.rowOpEntry) * n ^ 3 := by
    unfold geBoundN colCostB dVar
    ring
  have h1 := Nat.mul_le_mul (le_refl (2 * cm.colSetup + 2 * cm.entryRead)) hn1p
  have h2 := Nat.mul_le_mul
    (le_refl (2 * cm.entryRead + 4 * cm.gateEmit + cm.transposeEntry + 6 * cm.circuitOp)) hn2p
  have hid2 : C_GE_nat cm * n ^ 3 =
      (2 * cm.colSetup + 2 * cm.entryRead) * n ^ 3 +
        (2 * cm.entryRead + 4 * cm.gateEmit + cm.transposeEntry + 6 * cm.circuitOp) * n ^ 3 +
        (4 * cm.rowOpEntry) * n ^ 3 := by
    unfold C_GE_nat
    ring
  rw [hid, hid2]
  omega

theorem part2_proof : ∀ cm : CostModel, cm.Pos →
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ((worstGETime cm n : ℝ)) ≤ C * (n : ℝ) ^ 3 := by
  intro cm hcm
  refine ⟨((C_GE_nat cm : ℕ) : ℝ), ?_, 1, ?_⟩
  · have hposN : 0 < C_GE_nat cm := by
      unfold CostModel.Pos at hcm
      rcases hcm with ⟨h1, _, _, _, _, _, h7, _, _⟩
      unfold C_GE_nat
      omega
    exact_mod_cast hposN
  · intro n hn
    have h1 := worstGETime_le_nat cm n
    have h2 := geBoundN_le cm (by omega : 1 ≤ n)
    have h3 : worstGETime cm n ≤ C_GE_nat cm * n ^ 3 := by omega
    have hR : ((worstGETime cm n : ℕ) : ℝ) ≤ ((C_GE_nat cm * n ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast h3
    push_cast at hR
    exact hR

def kA (cm : CostModel) : ℕ :=
  cm.entryRead + cm.pattLookup + cm.pattStore + cm.rowOpEntry + cm.gateEmit

def kC (cm : CostModel) : ℕ := cm.colSetup + 2 * cm.entryRead

def kD (cm : CostModel) : ℕ := 2 * cm.rowOpEntry + 2 * cm.gateEmit

theorem aBound_le (cm : CostModel) {n m : ℕ} (hm : m ≤ n) (hn : 1 ≤ n) :
    aBound cm n m ≤ n * kA cm := by
  have h1 : m * cm.entryRead ≤ n * cm.entryRead := Nat.mul_le_mul hm (le_refl _)
  have h2 : cm.pattLookup ≤ n * cm.pattLookup := by
    have h := Nat.mul_le_mul hn (le_refl cm.pattLookup)
    rwa [Nat.one_mul] at h
  have h3 : cm.pattStore ≤ n * cm.pattStore := by
    have h := Nat.mul_le_mul hn (le_refl cm.pattStore)
    rwa [Nat.one_mul] at h
  have h4 : cm.gateEmit ≤ n * cm.gateEmit := by
    have h := Nat.mul_le_mul hn (le_refl cm.gateEmit)
    rwa [Nat.one_mul] at h
  have heq : n * kA cm =
      n * cm.entryRead + n * cm.pattLookup + n * cm.pattStore +
        n * cm.rowOpEntry + n * cm.gateEmit := by
    unfold kA
    ring
  unfold aBound
  rw [heq]
  omega

theorem bcFix_le (cm : CostModel) {n : ℕ} (hn : 1 ≤ n) :
    bcFix cm n ≤ n * kC cm := by
  have h1 : cm.colSetup ≤ n * cm.colSetup := by
    have h := Nat.mul_le_mul hn (le_refl cm.colSetup)
    rwa [Nat.one_mul] at h
  have h2 : cm.entryRead ≤ n * cm.entryRead := by
    have h := Nat.mul_le_mul hn (le_refl cm.entryRead)
    rwa [Nat.one_mul] at h
  have heq : n * kC cm = n * cm.colSetup + 2 * (n * cm.entryRead) := by
    unfold kC
    ring
  unfold bcFix
  rw [heq]
  omega

theorem dVar_le (cm : CostModel) {n : ℕ} (hn : 1 ≤ n) :
    dVar cm n ≤ n * kD cm := by
  have h2 : cm.gateEmit ≤ n * cm.gateEmit := by
    have h := Nat.mul_le_mul hn (le_refl cm.gateEmit)
    rwa [Nat.one_mul] at h
  have heq : n * kD cm = 2 * (n * cm.rowOpEntry) + 2 * (n * cm.gateEmit) := by
    unfold kD
    ring
  unfold dVar
  rw [heq]
  omega

def secSimple (cm : CostModel) (n m : ℕ) : ℕ :=
  (2 : ℕ) ^ m * cm.pattInit + n * (n * kA cm) + m * (n * kC cm) +
    m * ((2 : ℕ) ^ m * (n * kD cm))

theorem secCostBound_le {n m : ℕ} (cm : CostModel) (_hm : 1 ≤ m) (hmn : m ≤ n) (hn : 1 ≤ n) :
    secCostBound cm n m ≤ secSimple cm n m := by
  have hA := aBound_le cm hmn hn
  have hBC := bcFix_le cm hn
  have hD := dVar_le cm hn
  have hsplit : secCostBound cm n m =
      (2 : ℕ) ^ m * cm.pattInit + n * aBound cm n m + m * bcFix cm n +
        m * ((2 : ℕ) ^ m * dVar cm n) := by
    unfold secCostBound
    ring
  have h1 : n * aBound cm n m ≤ n * (n * kA cm) := Nat.mul_le_mul (le_refl n) hA
  have h2 : m * bcFix cm n ≤ m * (n * kC cm) := Nat.mul_le_mul (le_refl m) hBC
  have h3 : m * ((2 : ℕ) ^ m * dVar cm n) ≤ m * ((2 : ℕ) ^ m * (n * kD cm)) :=
    Nat.mul_le_mul (le_refl m) (Nat.mul_le_mul (le_refl _) hD)
  rw [hsplit]
  unfold secSimple
  omega

def algBoundN (cm : CostModel) (n m : ℕ) : ℕ :=
  2 * (numSections n m * secSimple cm n m) + n * n * cm.transposeEntry +
    3 * (numSections n m * secCircBound cm n m) * cm.circuitOp

theorem cnotSynth_cost_le_algBound {n m : ℕ} (cm : CostModel)
    (A : Matrix (Fin n) (Fin n) (ZMod 2)) (hm : 1 ≤ m) (hmn : m ≤ n) (hn : 1 ≤ n) :
    (cnotSynth cm m A).cost ≤ algBoundN cm n m := by
  have h1 : (lwrCnotSynth cm m A).cost ≤ numSections n m * secSimple cm n m := by
    have a1 := lwrCnotSynth_cost_le cm m A
    have a2 := Nat.mul_le_mul (le_refl (numSections n m)) (secCostBound_le cm hm hmn hn)
    omega
  have h2 : (lwrCnotSynth cm m (Matrix.transpose (lwrCnotSynth cm m A).mat)).cost ≤
      numSections n m * secSimple cm n m := by
    have a1 := lwrCnotSynth_cost_le cm m (Matrix.transpose (lwrCnotSynth cm m A).mat)
    have a2 := Nat.mul_le_mul (le_refl (numSections n m)) (secCostBound_le cm hm hmn hn)
    omega
  have hg := lwrCnotSynth_circ_le cm m (Matrix.transpose (lwrCnotSynth cm m A).mat)
  have hcirc :
      3 * (lwrCnotSynth cm m (Matrix.transpose (lwrCnotSynth cm m A).mat)).circ.length *
        cm.circuitOp ≤ 3 * (numSections n m * secCircBound cm n m) * cm.circuitOp :=
    Nat.mul_le_mul (Nat.mul_le_mul (le_refl 3) hg) (le_refl cm.circuitOp)
  have hcost : (cnotSynth cm m A).cost =
      (lwrCnotSynth cm m A).cost + n * n * cm.transposeEntry +
        (lwrCnotSynth cm m (Matrix.transpose (lwrCnotSynth cm m A).mat)).cost +
        3 * (lwrCnotSynth cm m (Matrix.transpose (lwrCnotSynth cm m A).mat)).circ.length *
          cm.circuitOp := rfl
  rw [hcost]
  unfold algBoundN
  omega

noncomputable def betaParam (α : ℝ) : ℝ := α / (2 * Real.log 2)

theorem betaParam_pos {α : ℝ} (hα : 0 < α) : 0 < betaParam α := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  unfold betaParam
  exact div_pos hα (mul_pos (by norm_num : (0 : ℝ) < 2) hlog2)

noncomputable def algC (cm : CostModel) (α : ℝ) : ℝ :=
  (4 * (kD cm : ℝ)) + ((4 * (kA cm : ℝ)) / (betaParam α)) + (4 * (kC cm : ℝ)) + (12 * (cm.circuitOp : ℝ)) + ((4 * (cm.pattInit : ℝ)) / (betaParam α)) + (cm.transposeEntry : ℝ) + ((6 * (cm.circuitOp : ℝ)) / (betaParam α))

theorem algC_pos (cm : CostModel) (hcm : cm.Pos) {α : ℝ} (hα : 0 < α) : 0 < algC cm α := by
  have hβpos : 0 < betaParam α := betaParam_pos hα
  have hβnn : (0 : ℝ) ≤ betaParam α := le_of_lt hβpos
  unfold CostModel.Pos at hcm
  rcases hcm with ⟨_, _, _, _, _, _, _, h8, _⟩
  have h8R : (0 : ℝ) < (cm.transposeEntry : ℝ) := by exact_mod_cast h8
  have hK1nn : (0 : ℝ) ≤ (4 * (kD cm : ℝ)) := by positivity
  have hK2nn : (0 : ℝ) ≤ ((4 * (kA cm : ℝ)) / (betaParam α)) := div_nonneg (by positivity) hβnn
  have hK3nn : (0 : ℝ) ≤ (4 * (kC cm : ℝ)) := by positivity
  have hK4nn : (0 : ℝ) ≤ (12 * (cm.circuitOp : ℝ)) := by positivity
  have hK5nn : (0 : ℝ) ≤ ((4 * (cm.pattInit : ℝ)) / (betaParam α)) := div_nonneg (by positivity) hβnn
  have hK7nn : (0 : ℝ) ≤ ((6 * (cm.circuitOp : ℝ)) / (betaParam α)) := div_nonneg (by positivity) hβnn
  unfold algC
  linarith

theorem cnotSynth_bound_of_params {α : ℝ} (hα : 0 < α) (hα1 : α < 1) (cm : CostModel)
    {n m : ℕ} (hn2 : 2 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    (hPα : (2 : ℝ) ^ m ≤ (n : ℝ) ^ α)
    (hS_ub : (numSections n m : ℝ) ≤ 2 * (n : ℝ) / (m : ℝ))
    (hSm : (numSections n m : ℝ) * (m : ℝ) ≤ (n : ℝ) + (m : ℝ))
    (hmβ : betaParam α * Real.log (n : ℝ) ≤ (m : ℝ))
    (hN3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 / Real.log (n : ℝ))
    (hN4 : (n : ℝ) ^ (1 + α) ≤ (n : ℝ) ^ 3 / Real.log (n : ℝ))
    (hN5 : (n : ℝ) ^ (2 + α) ≤ (n : ℝ) ^ 3 / Real.log (n : ℝ)) :
    ((algBoundN cm n m : ℕ) : ℝ) ≤ algC cm α * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) := by
  have hnRpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnR0 : (0 : ℝ) ≤ (n : ℝ) := le_of_lt hnRpos
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hmRpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmR_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
  have hLpos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by
    have h : (1 : ℕ) < n := by omega
    exact_mod_cast h)
  have hL2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog2ne : Real.log 2 ≠ 0 := ne_of_gt hL2pos
  have hβpos : 0 < betaParam α := betaParam_pos hα
  have hβnn : (0 : ℝ) ≤ betaParam α := le_of_lt hβpos
  have hβne : betaParam α ≠ 0 := ne_of_gt hβpos
  have hP0 : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
  have hP_le : (2 : ℝ) ^ m ≤ (n : ℝ) := by
    have h1 : (n : ℝ) ^ α ≤ (n : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hnR1 (le_of_lt hα1)
    rw [Real.rpow_one] at h1
    exact le_trans hPα h1
  have hrpow1 : (n : ℝ) * (n : ℝ) ^ α = (n : ℝ) ^ (1 + α) := by
    have h := Real.rpow_add hnRpos (1 : ℝ) α
    rw [Real.rpow_one] at h
    exact h.symm
  have hrpow2 : (n : ℝ) ^ 2 * (n : ℝ) ^ α = (n : ℝ) ^ (2 + α) := by
    have h := Real.rpow_add hnRpos (2 : ℝ) α
    rw [Real.rpow_two] at h
    exact h.symm
  have hSm2 : (numSections n m : ℝ) * (m : ℝ) ≤ 2 * (n : ℝ) := by linarith only [hSm, hmR_le]
  have hF1 : 2 * ((numSections n m : ℝ) * (m : ℝ)) ≤ 4 * (n : ℝ) := by linarith only [hSm2]
  have hF4 : 6 * ((numSections n m : ℝ) * (m : ℝ)) ≤ 12 * (n : ℝ) := by linarith only [hSm2]
  have hF2 : 2 * (numSections n m : ℝ) ≤ 2 * (2 * (n : ℝ) / (m : ℝ)) := by linarith only [hS_ub]
  have hF7 : 3 * (numSections n m : ℝ) ≤ 3 * (2 * (n : ℝ) / (m : ℝ)) := by linarith only [hS_ub]
  have hM : ((algBoundN cm n m : ℕ) : ℝ) =
      (2 * ((numSections n m : ℝ) * (m : ℝ))) * (((2 : ℝ) ^ m) * ((n : ℝ) * (kD cm : ℝ))) + (2 * (numSections n m : ℝ)) * ((n : ℝ) * ((n : ℝ) * (kA cm : ℝ))) + (2 * ((numSections n m : ℝ) * (m : ℝ))) * ((n : ℝ) * (kC cm : ℝ)) + (6 * ((numSections n m : ℝ) * (m : ℝ))) * (((2 : ℝ) ^ m) * (cm.circuitOp : ℝ)) + (2 * (numSections n m : ℝ)) * (((2 : ℝ) ^ m) * (cm.pattInit : ℝ)) + (n : ℝ) * ((n : ℝ) * (cm.transposeEntry : ℝ)) + (3 * (numSections n m : ℝ)) * ((n : ℝ) * (cm.circuitOp : ℝ)) := by
    unfold algBoundN secSimple secCircBound
    push_cast
    ring
  have hM1 : (2 * ((numSections n m : ℝ) * (m : ℝ))) * (((2 : ℝ) ^ m) * ((n : ℝ) * (kD cm : ℝ))) ≤ (4 * (kD cm : ℝ)) * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) := by
    calc (2 * ((numSections n m : ℝ) * (m : ℝ))) * (((2 : ℝ) ^ m) * ((n : ℝ) * (kD cm : ℝ))) ≤ (4 * (n : ℝ)) * (((2 : ℝ) ^ m) * ((n : ℝ) * (kD cm : ℝ))) :=
          mul_le_mul_of_nonneg_right hF1 (by positivity)
      _ = (4 * (kD cm : ℝ)) * ((n : ℝ) ^ 2 * ((2 : ℝ) ^ m)) := by ring
      _ ≤ (4 * (kD cm : ℝ)) * ((n : ℝ) ^ 2 * (n : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPα (by positivity)) (by positivity)
      _ = (4 * (kD cm : ℝ)) * (n : ℝ) ^ (2 + α) := by rw [hrpow2]
      _ ≤ (4 * (kD cm : ℝ)) * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hN5 (by positivity)
  have hM2 : (2 * (numSections n m : ℝ)) * ((n : ℝ) * ((n : ℝ) * (kA cm : ℝ))) ≤ ((4 * (kA cm : ℝ)) / (betaParam α)) * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) := by
    have heq2 : ((4 * (kA cm : ℝ)) * (n : ℝ) ^ 3) / (m : ℝ) = (2 * (2 * (n : ℝ) / (m : ℝ))) * ((n : ℝ) * ((n : ℝ) * (kA cm : ℝ))) := by ring
    have hM2a : (2 * (numSections n m : ℝ)) * ((n : ℝ) * ((n : ℝ) * (kA cm : ℝ))) ≤ ((4 * (kA cm : ℝ)) * (n : ℝ) ^ 3) / (m : ℝ) := by
      rw [heq2]
      exact mul_le_mul_of_nonneg_right hF2 (by positivity)
    have hK2n3 : (0 : ℝ) ≤ ((4 * (kA cm : ℝ)) / (betaParam α)) * (n : ℝ) ^ 3 :=
      mul_nonneg (div_nonneg (by positivity) hβnn) (pow_nonneg hnR0 3)
    have hmul := mul_le_mul_of_nonneg_left hmβ hK2n3
    have heqL2 : (((4 * (kA cm : ℝ)) / (betaParam α)) * (n : ℝ) ^ 3) * ((betaParam α) * Real.log (n : ℝ)) = ((4 * (kA cm : ℝ)) * (n : ℝ) ^ 3) * Real.log (n : ℝ) := by field_simp
    have ht2 : ((4 * (kA cm : ℝ)) * (n : ℝ) ^ 3) / (m : ℝ) ≤ ((4 * (kA cm : ℝ)) / (betaParam α)) * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) := by
      have heqK2 : ((4 * (kA cm : ℝ)) / (betaParam α)) * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) = (((4 * (kA cm : ℝ)) / (betaParam α)) * (n : ℝ) ^ 3) / Real.log (n : ℝ) := by ring
      rw [heqK2, div_le_div_iff₀ hmRpos hLpos]
      calc ((4 * (kA cm : ℝ)) * (n : ℝ) ^ 3) * Real.log (n : ℝ) = (((4 * (kA cm : ℝ)) / (betaParam α)) * (n : ℝ) ^ 3) * ((betaParam α) * Real.log (n : ℝ)) := heqL2.symm
        _ ≤ (((4 * (kA cm : ℝ)) / (betaParam α)) * (n : ℝ) ^ 3) * (m : ℝ) := hmul
    exact le_trans hM2a ht2
  have hM3 : (2 * ((numSections n m : ℝ) * (m : ℝ))) * ((n : ℝ) * (kC cm : ℝ)) ≤ (4 * (kC cm : ℝ)) * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) := by
    calc (2 * ((numSections n m : ℝ) * (m : ℝ))) * ((n : ℝ) * (kC cm : ℝ)) ≤ (4 * (n : ℝ)) * ((n : ℝ) * (kC cm : ℝ)) :=
          mul_le_mul_of_nonneg_right hF1 (by positivity)
      _ = (4 * (kC cm : ℝ)) * (n : ℝ) ^ 2 := by ring
      _ ≤ (4 * (kC cm : ℝ)) * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hN3 (by positivity)
  have hM4 : (6 * ((numSections n m : ℝ) * (m : ℝ))) * (((2 : ℝ) ^ m) * (cm.circuitOp : ℝ)) ≤ (12 * (cm.circuitOp : ℝ)) * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) := by
    calc (6 * ((numSections n m : ℝ) * (m : ℝ))) * (((2 : ℝ) ^ m) * (cm.circuitOp : ℝ)) ≤ (12 * (n : ℝ)) * (((2 : ℝ) ^ m) * (cm.circuitOp : ℝ)) :=
          mul_le_mul_of_nonneg_right hF4 (by positivity)
      _ = (12 * (cm.circuitOp : ℝ)) * ((n : ℝ) * ((2 : ℝ) ^ m)) := by ring
      _ ≤ (12 * (cm.circuitOp : ℝ)) * ((n : ℝ) * (n : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPα hnR0) (by positivity)
      _ = (12 * (cm.circuitOp : ℝ)) * (n : ℝ) ^ (1 + α) := by rw [hrpow1]
      _ ≤ (12 * (cm.circuitOp : ℝ)) * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hN4 (by positivity)
  have hM5 : (2 * (numSections n m : ℝ)) * (((2 : ℝ) ^ m) * (cm.pattInit : ℝ)) ≤ ((4 * (cm.pattInit : ℝ)) / (betaParam α)) * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) := by
    have heq5 : ((4 * (cm.pattInit : ℝ)) * ((n : ℝ) * ((2 : ℝ) ^ m))) / (m : ℝ) = (2 * (2 * (n : ℝ) / (m : ℝ))) * (((2 : ℝ) ^ m) * (cm.pattInit : ℝ)) := by ring
    have hM5a : (2 * (numSections n m : ℝ)) * (((2 : ℝ) ^ m) * (cm.pattInit : ℝ)) ≤ ((4 * (cm.pattInit : ℝ)) * ((n : ℝ) * ((2 : ℝ) ^ m))) / (m : ℝ) := by
      rw [heq5]
      exact mul_le_mul_of_nonneg_right hF2 (by positivity)
    have hnPP : (n : ℝ) * ((2 : ℝ) ^ m) ≤ (n : ℝ) ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left hP_le hnR0
    have hX5p : ((4 * (cm.pattInit : ℝ)) * ((n : ℝ) * ((2 : ℝ) ^ m))) ≤ (4 * (cm.pattInit : ℝ)) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hnPP (by positivity)
    have hpow23 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
      have hm := mul_le_mul_of_nonneg_left hnR1 (pow_nonneg hnR0 2)
      rw [mul_one, ← pow_succ] at hm
      exact hm
    have hpow23m : (4 * (cm.pattInit : ℝ)) * (n : ℝ) ^ 2 ≤ (4 * (cm.pattInit : ℝ)) * (n : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left hpow23 (by positivity)
    have hK5n3 : (0 : ℝ) ≤ ((4 * (cm.pattInit : ℝ)) / (betaParam α)) * (n : ℝ) ^ 3 :=
      mul_nonneg (div_nonneg (by positivity) hβnn) (pow_nonneg hnR0 3)
    have hmul := mul_le_mul_of_nonneg_left hmβ hK5n3
    have heqL5 : (((4 * (cm.pattInit : ℝ)) / (betaParam α)) * (n : ℝ) ^ 3) * ((betaParam α) * Real.log (n : ℝ)) = ((4 * (cm.pattInit : ℝ)) * (n : ℝ) ^ 3) * Real.log (n : ℝ) := by
      field_simp
    have ht5 : ((4 * (cm.pattInit : ℝ)) * ((n : ℝ) * ((2 : ℝ) ^ m))) / (m : ℝ) ≤ ((4 * (cm.pattInit : ℝ)) / (betaParam α)) * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) := by
      have heqK5 : ((4 * (cm.pattInit : ℝ)) / (betaParam α)) * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) = (((4 * (cm.pattInit : ℝ)) / (betaParam α)) * (n : ℝ) ^ 3) / Real.log (n : ℝ) := by ring
      rw [heqK5, div_le_div_iff₀ hmRpos hLpos]
      calc ((4 * (cm.pattInit : ℝ)) * ((n : ℝ) * ((2 : ℝ) ^ m))) * Real.log (n : ℝ) ≤ ((4 * (cm.pattInit : ℝ)) * (n : ℝ) ^ 2) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right hX5p (le_of_lt hLpos)
        _ ≤ ((4 * (cm.pattInit : ℝ)) * (n : ℝ) ^ 3) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right hpow23m (le_of_lt hLpos)
        _ = (((4 * (cm.pattInit : ℝ)) / (betaParam α)) * (n : ℝ) ^ 3) * ((betaParam α) * Real.log (n : ℝ)) := heqL5.symm
        _ ≤ (((4 * (cm.pattInit : ℝ)) / (betaParam α)) * (n : ℝ) ^ 3) * (m : ℝ) := hmul
    exact le_trans hM5a ht5
  have hM6 : (n : ℝ) * ((n : ℝ) * (cm.transposeEntry : ℝ)) ≤ (cm.transposeEntry : ℝ) * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) := by
    calc (n : ℝ) * ((n : ℝ) * (cm.transposeEntry : ℝ)) = (cm.transposeEntry : ℝ) * (n : ℝ) ^ 2 := by ring
      _ ≤ (cm.transposeEntry : ℝ) * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left hN3 (by positivity)
  have hM7 : (3 * (numSections n m : ℝ)) * ((n : ℝ) * (cm.circuitOp : ℝ)) ≤ ((6 * (cm.circuitOp : ℝ)) / (betaParam α)) * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) := by
    have heq7 : ((6 * (cm.circuitOp : ℝ)) * (n : ℝ) ^ 2) / (m : ℝ) = (3 * (2 * (n : ℝ) / (m : ℝ))) * ((n : ℝ) * (cm.circuitOp : ℝ)) := by ring
    have hM7a : (3 * (numSections n m : ℝ)) * ((n : ℝ) * (cm.circuitOp : ℝ)) ≤ ((6 * (cm.circuitOp : ℝ)) * (n : ℝ) ^ 2) / (m : ℝ) := by
      rw [heq7]
      exact mul_le_mul_of_nonneg_right hF7 (by positivity)
    have hpow23 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
      have hm := mul_le_mul_of_nonneg_left hnR1 (pow_nonneg hnR0 2)
      rw [mul_one, ← pow_succ] at hm
      exact hm
    have hpow23m : ((6 * (cm.circuitOp : ℝ)) * (n : ℝ) ^ 2) ≤ (6 * (cm.circuitOp : ℝ)) * (n : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_left hpow23 (by positivity)
    have hK7n3 : (0 : ℝ) ≤ ((6 * (cm.circuitOp : ℝ)) / (betaParam α)) * (n : ℝ) ^ 3 :=
      mul_nonneg (div_nonneg (by positivity) hβnn) (pow_nonneg hnR0 3)
    have hmul := mul_le_mul_of_nonneg_left hmβ hK7n3
    have heqL7 : (((6 * (cm.circuitOp : ℝ)) / (betaParam α)) * (n : ℝ) ^ 3) * ((betaParam α) * Real.log (n : ℝ)) = ((6 * (cm.circuitOp : ℝ)) * (n : ℝ) ^ 3) * Real.log (n : ℝ) := by field_simp
    have ht7 : ((6 * (cm.circuitOp : ℝ)) * (n : ℝ) ^ 2) / (m : ℝ) ≤ ((6 * (cm.circuitOp : ℝ)) / (betaParam α)) * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) := by
      have heqK7 : ((6 * (cm.circuitOp : ℝ)) / (betaParam α)) * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) = (((6 * (cm.circuitOp : ℝ)) / (betaParam α)) * (n : ℝ) ^ 3) / Real.log (n : ℝ) := by ring
      rw [heqK7, div_le_div_iff₀ hmRpos hLpos]
      calc ((6 * (cm.circuitOp : ℝ)) * (n : ℝ) ^ 2) * Real.log (n : ℝ) ≤ ((6 * (cm.circuitOp : ℝ)) * (n : ℝ) ^ 3) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right hpow23m (le_of_lt hLpos)
        _ = (((6 * (cm.circuitOp : ℝ)) / (betaParam α)) * (n : ℝ) ^ 3) * ((betaParam α) * Real.log (n : ℝ)) := heqL7.symm
        _ ≤ (((6 * (cm.circuitOp : ℝ)) / (betaParam α)) * (n : ℝ) ^ 3) * (m : ℝ) := hmul
    exact le_trans hM7a ht7
  calc ((algBoundN cm n m : ℕ) : ℝ)
      = (2 * ((numSections n m : ℝ) * (m : ℝ))) * (((2 : ℝ) ^ m) * ((n : ℝ) * (kD cm : ℝ))) + (2 * (numSections n m : ℝ)) * ((n : ℝ) * ((n : ℝ) * (kA cm : ℝ))) + (2 * ((numSections n m : ℝ) * (m : ℝ))) * ((n : ℝ) * (kC cm : ℝ)) + (6 * ((numSections n m : ℝ) * (m : ℝ))) * (((2 : ℝ) ^ m) * (cm.circuitOp : ℝ)) + (2 * (numSections n m : ℝ)) * (((2 : ℝ) ^ m) * (cm.pattInit : ℝ)) + (n : ℝ) * ((n : ℝ) * (cm.transposeEntry : ℝ)) + (3 * (numSections n m : ℝ)) * ((n : ℝ) * (cm.circuitOp : ℝ)) := hM
    _ ≤ (4 * (kD cm : ℝ)) * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) + ((4 * (kA cm : ℝ)) / (betaParam α)) * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) +
          (4 * (kC cm : ℝ)) * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) + (12 * (cm.circuitOp : ℝ)) * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) +
          ((4 * (cm.pattInit : ℝ)) / (betaParam α)) * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) + (cm.transposeEntry : ℝ) * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) +
          ((6 * (cm.circuitOp : ℝ)) / (betaParam α)) * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) := by
        linarith only [hM1, hM2, hM3, hM4, hM5, hM6, hM7]
    _ = algC cm α * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) := by unfold algC; ring

theorem part1_proof : ∀ cm : CostModel, cm.Pos →
    ∀ α : ℝ, 0 < α → α < 1 →
      ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        ((worstAlgTime cm (mParam α n) n : ℝ)) ≤ C * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) := by
  intro cm hcm α hα hα1
  refine ⟨algC cm α, algC_pos cm hcm hα, ?_⟩
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp (mParam_ev_ge_one_le_self hα hα1)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have htend : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ n : ℕ in Filter.atTop, 2 * Real.log 2 / α ≤ Real.log (n : ℝ) :=
    htend.eventually (Filter.eventually_ge_atTop _)
  obtain ⟨N2, hN2⟩ := Filter.eventually_atTop.mp hev1
  obtain ⟨N3, hN3all⟩ := eventually_rpow_le_div (r := 2) (c := 1) (by norm_num) (by norm_num)
  obtain ⟨N4, hN4all⟩ := eventually_rpow_le_div (r := 1 + α) (c := 1) (by linarith) (by norm_num)
  obtain ⟨N5, hN5all⟩ := eventually_rpow_le_div (r := 2 + α) (c := 1) (by linarith) (by norm_num)
  refine ⟨N1 + N2 + N3 + N4 + N5 + 2, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hm := hN1 n (by omega)
  have hx : (2 : ℝ) ≤ α * (Real.log (n : ℝ) / Real.log 2) := by
    have hn1log := hN2 n (by omega)
    rw [← mul_div_assoc]
    rw [le_div_iff₀ hlog2]
    have hmul := (div_le_iff₀ hα).mp hn1log
    linarith
  have hPα : (2 : ℝ) ^ mParam α n ≤ (n : ℝ) ^ α := by
    have h := mParam_two_pow_le_rpow hα hn1
    rw [Nat.cast_pow] at h
    exact h
  have hSmR :
      ((numSections n (mParam α n) : ℕ) : ℝ) * ((mParam α n : ℕ) : ℝ) + 1 ≤
        (n : ℝ) + (mParam α n : ℝ) := by
    have hnsec := numSections_facts hm.1 hn1
    have hSmN := hnsec.2.1
    have hR : ((numSections n (mParam α n) * mParam α n + 1 : ℕ) : ℝ) ≤
        ((n + mParam α n : ℕ) : ℝ) := by exact_mod_cast hSmN
    push_cast at hR
    exact hR
  have hmRpos : (0 : ℝ) < ((mParam α n : ℕ) : ℝ) := by
    have h : (0 : ℕ) < mParam α n := by omega
    exact_mod_cast h
  have hmR_le : ((mParam α n : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm.2
  have hS_ub : ((numSections n (mParam α n) : ℕ) : ℝ) ≤
      2 * (n : ℝ) / (mParam α n : ℝ) := by
    rw [le_div_iff₀ hmRpos]
    linarith only [hSmR, hmR_le]
  have hSm : ((numSections n (mParam α n) : ℕ) : ℝ) * ((mParam α n : ℕ) : ℝ) ≤
      (n : ℝ) + (mParam α n : ℝ) := by linarith only [hSmR]
  have hmβ : betaParam α * Real.log (n : ℝ) ≤ ((mParam α n : ℕ) : ℝ) := by
    have hmn' := (mParam_cast_bounds hα hn1).2
    have hhalf : α * (Real.log (n : ℝ) / Real.log 2) / 2 < ((mParam α n : ℕ) : ℝ) := by
      linarith only [hx, hmn']
    have heq : α * (Real.log (n : ℝ) / Real.log 2) / 2 = betaParam α * Real.log (n : ℝ) := by
      unfold betaParam
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    rw [heq] at hhalf
    exact le_of_lt hhalf
  have hN3 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 / Real.log (n : ℝ) := by
    have h := hN3all n (by omega)
    rwa [one_mul, Real.rpow_ofNat] at h
  have hN4 : (n : ℝ) ^ (1 + α) ≤ (n : ℝ) ^ 3 / Real.log (n : ℝ) := by
    have h := hN4all n (by omega)
    rwa [one_mul] at h
  have hN5 : (n : ℝ) ^ (2 + α) ≤ (n : ℝ) ^ 3 / Real.log (n : ℝ) := by
    have h := hN5all n (by omega)
    rwa [one_mul] at h
  have hwn : worstAlgTime cm (mParam α n) n ≤ algBoundN cm n (mParam α n) := by
    unfold worstAlgTime
    exact Finset.sup_le (fun A _ => cnotSynth_cost_le_algBound cm A hm.1 hm.2 hn1)
  have hworstR : ((worstAlgTime cm (mParam α n) n : ℕ) : ℝ) ≤
      ((algBoundN cm n (mParam α n) : ℕ) : ℝ) := by exact_mod_cast hwn
  have hAlgB := cnotSynth_bound_of_params hα hα1 cm hn2 hm.1 hm.2
    hPα hS_ub hSm hmβ hN3 hN4 hN5
  exact le_trans hworstR hAlgB

theorem lowTriM_mem (n : ℕ) : lowTriM n ∈ nonsingularMats n := by
  simp only [nonsingularMats, Finset.mem_filter, Finset.mem_univ, true_and]
  exact lowTriM_nonsing n

theorem worstGETime_lower_real (cm : CostModel) (hcm : cm.Pos) {n : ℕ} (hn2 : 2 ≤ n) :
    ((cm.rowOpEntry : ℝ) / 4) * (n : ℝ) ^ 3 ≤ (worstGETime cm n : ℝ) := by
  unfold CostModel.Pos at hcm
  rcases hcm with ⟨h1, _, _, _, _, _, _, _, _⟩
  have hrR : (0 : ℝ) < (cm.rowOpEntry : ℝ) := by exact_mod_cast h1
  have hnR0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hgR : ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) * (cInner cm n : ℝ) ≤
      2 * ((gePass cm (lowTriM n)).cost : ℝ) := by
    exact_mod_cast gePass_lowTri_cost_ge cm
  have hA : n * cm.rowOpEntry ≤ cInner cm n := by
    unfold cInner
    omega
  have hInnerR : (n : ℝ) * (cm.rowOpEntry : ℝ) ≤ (cInner cm n : ℝ) := by
    exact_mod_cast hA
  have hB : n ≤ 2 * (n - 1) := by omega
  have hnm1R : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hB
  have hInner_mul := mul_le_mul_of_nonneg_left hInnerR (mul_nonneg hnR0 (Nat.cast_nonneg (n - 1)))
  have hnm1_mul := mul_le_mul_of_nonneg_left hnm1R
    (show (0 : ℝ) ≤ (n : ℝ) ^ 2 * (cm.rowOpEntry : ℝ) by positivity)
  have h3 : (n : ℝ) ^ 3 * (cm.rowOpEntry : ℝ) ≤
      4 * ((gePass cm (lowTriM n)).cost : ℝ) := by
    linarith only [hInner_mul, hnm1_mul, hgR]
  have hgeq : (gaussianElim cm (lowTriM n)).cost =
      (gePass cm (lowTriM n)).cost + n * n * cm.transposeEntry +
        (gePass cm (Matrix.transpose (gePass cm (lowTriM n)).mat)).cost +
        3 * (gePass cm (Matrix.transpose (gePass cm (lowTriM n)).mat)).circ.length *
          cm.circuitOp := rfl
  have hge1 : (gePass cm (lowTriM n)).cost ≤ (gaussianElim cm (lowTriM n)).cost := by
    rw [hgeq]
    omega
  have hge2 : (gaussianElim cm (lowTriM n)).cost ≤ worstGETime cm n :=
    Finset.le_sup (f := fun A : Matrix (Fin n) (Fin n) (ZMod 2) => (gaussianElim cm A).cost)
      (lowTriM_mem n)
  have hworstN : (gePass cm (lowTriM n)).cost ≤ worstGETime cm n := by omega
  have hworstR : ((gePass cm (lowTriM n)).cost : ℝ) ≤ (worstGETime cm n : ℝ) := by
    exact_mod_cast hworstN
  have h4 : (n : ℝ) ^ 3 * (cm.rowOpEntry : ℝ) ≤ 4 * (worstGETime cm n : ℝ) := by
    linarith only [h3, hworstR]
  have heq : ((cm.rowOpEntry : ℝ) / 4) * (n : ℝ) ^ 3 =
      ((n : ℝ) ^ 3 * (cm.rowOpEntry : ℝ)) / 4 := by ring
  rw [heq, div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
  linarith only [h4]

noncomputable def algKLow (cm : CostModel) (α : ℝ) : ℝ :=
  ((cm.rowOpEntry : ℝ) * Real.log 2) / (4 * α)

theorem algKLow_pos (cm : CostModel) (hcm : cm.Pos) {α : ℝ} (hα : 0 < α) :
    0 < algKLow cm α := by
  unfold CostModel.Pos at hcm
  rcases hcm with ⟨h1, _, _, _, _, _, _, _, _⟩
  have hrR : (0 : ℝ) < (cm.rowOpEntry : ℝ) := by exact_mod_cast h1
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  unfold algKLow
  exact div_pos (mul_pos hrR hlog2) (mul_pos (by norm_num : (0 : ℝ) < 4) hα)

theorem worstAlgTime_lower_real (cm : CostModel) (hcm : cm.Pos) {α : ℝ} (hα : 0 < α)
    (hα1 : α < 1) {n : ℕ} (hn2 : 2 ≤ n) (hm : 1 ≤ mParam α n)
    (hL4 : Real.log 4 / (1 - α) ≤ Real.log (n : ℝ)) :
    algKLow cm α * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) ≤
      (worstAlgTime cm (mParam α n) n : ℝ) := by
  unfold CostModel.Pos at hcm
  rcases hcm with ⟨h1, _, _, _, _, _, _, _, _⟩
  have hrR : (0 : ℝ) < (cm.rowOpEntry : ℝ) := by exact_mod_cast h1
  have hn1 : 1 ≤ n := by omega
  have hnRpos : (0 : ℝ) < (n : ℝ) := by
    have h : (0 : ℕ) < n := by omega
    exact_mod_cast h
  have hLpos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by
    have h : (1 : ℕ) < n := by omega
    exact_mod_cast h)
  have hL2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog2ne : Real.log 2 ≠ 0 := ne_of_gt hL2pos
  have hαne : α ≠ 0 := ne_of_gt hα
  have hmRpos : (0 : ℝ) < ((mParam α n : ℕ) : ℝ) := by
    have h : (0 : ℕ) < mParam α n := by omega
    exact_mod_cast h
  have hmR0 : (0 : ℝ) ≤ ((mParam α n : ℕ) : ℝ) := le_of_lt hmRpos
  have hmn := mParam_cast_bounds hα hn1
  have h1mul := mul_le_mul_of_nonneg_right hmn.1 (le_of_lt hL2pos)
  have h2eq : (α * (Real.log (n : ℝ) / Real.log 2)) * Real.log 2 =
      Real.log (n : ℝ) * α := by field_simp
  rw [h2eq] at h1mul
  have hmR_le : Real.log 2 * ((mParam α n : ℕ) : ℝ) ≤ Real.log (n : ℝ) * α := by
    linarith only [h1mul]
  have hL4m := (div_le_iff₀ (sub_pos.mpr hα1)).mp hL4
  have hexp_le : Real.log 2 * ((mParam α n : ℕ) : ℝ) + Real.log 4 ≤ Real.log (n : ℝ) := by
    linarith only [hmR_le, hL4m]
  have hP4 : 4 * (2 : ℝ) ^ mParam α n ≤ (n : ℝ) := by
    have hexp4 : (4 : ℝ) * Real.exp (Real.log 2 * ((mParam α n : ℕ) : ℝ)) =
        Real.exp (Real.log 2 * ((mParam α n : ℕ) : ℝ) + Real.log 4) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      ring
    have hexp2 : Real.exp (Real.log 2 * ((mParam α n : ℕ) : ℝ)) =
        (2 : ℝ) ^ mParam α n := by
      rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_natCast]
    rw [hexp2] at hexp4
    rw [hexp4]
    calc Real.exp (Real.log 2 * ((mParam α n : ℕ) : ℝ) + Real.log 4)
        ≤ Real.exp (Real.log (n : ℝ)) := by
          apply Real.exp_le_exp.mpr
          linarith only [hexp_le]
      _ = (n : ℝ) := Real.exp_log hnRpos
  have hLow := lwrCnotSynth_stepA_lower cm (mParam α n) (lowTriM n) hm hn1
  have hmul4 := mul_le_mul_of_nonneg_right hP4
    (show (0 : ℝ) ≤ (n : ℝ) * ((cm.rowOpEntry : ℝ)) by positivity)
  have hB2 : (n : ℝ) * ((n : ℝ) * (cm.rowOpEntry : ℝ)) ≤
      2 * ((n : ℝ) * ((n : ℝ) * (cm.rowOpEntry : ℝ)) -
        2 * ((2 : ℝ) ^ mParam α n * ((n : ℝ) * (cm.rowOpEntry : ℝ)))) := by
    linarith only [hmul4]
  have hS1 := mul_le_mul_of_nonneg_left hB2
    (Nat.cast_nonneg (numSections n (mParam α n)))
  have hLS : ((numSections n (mParam α n) : ℕ) : ℝ) *
      ((n : ℝ) * ((n : ℝ) * (cm.rowOpEntry : ℝ))) ≤
        4 * ((lwrCnotSynth cm (mParam α n) (lowTriM n)).cost : ℝ) := by
    linarith only [hS1, hLow]
  have hnsec := numSections_facts hm hn1
  have hSr : (n : ℝ) ≤ ((numSections n (mParam α n) : ℕ) : ℝ) * ((mParam α n : ℕ) : ℝ) := by
    have h0 := hnsec.1
    exact_mod_cast h0
  have hXnn : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) * (cm.rowOpEntry : ℝ)) := by positivity
  have hh1 := mul_le_mul_of_nonneg_right hSr hXnn
  have hh2 := mul_le_mul_of_nonneg_right hLS hmR0
  have hPoly : (n : ℝ) * ((n : ℝ) * ((n : ℝ) * (cm.rowOpEntry : ℝ))) ≤
      (4 * ((lwrCnotSynth cm (mParam α n) (lowTriM n)).cost : ℝ)) * ((mParam α n : ℕ) : ℝ) := by
    linarith only [hh1, hh2]
  have h3mul := mul_le_mul_of_nonneg_left hmn.1
    (show (0 : ℝ) ≤ 4 * ((lwrCnotSynth cm (mParam α n) (lowTriM n)).cost : ℝ) by positivity)
  have h4 : ((n : ℝ) * ((n : ℝ) * ((n : ℝ) * (cm.rowOpEntry : ℝ)))) ≤
      (4 * ((lwrCnotSynth cm (mParam α n) (lowTriM n)).cost : ℝ)) *
        (α * (Real.log (n : ℝ) / Real.log 2)) := by
    linarith only [hPoly, h3mul]
  have heq4 : (4 * ((lwrCnotSynth cm (mParam α n) (lowTriM n)).cost : ℝ)) *
      (α * (Real.log (n : ℝ) / Real.log 2)) =
      (((lwrCnotSynth cm (mParam α n) (lowTriM n)).cost : ℝ) * (4 * α)) *
        Real.log (n : ℝ) / Real.log 2 := by ring
  rw [heq4, le_div_iff₀ hL2pos] at h4
  have hKLlow : algKLow cm α * ((n : ℝ) ^ 3 / Real.log (n : ℝ)) ≤
      ((lwrCnotSynth cm (mParam α n) (lowTriM n)).cost : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ hLpos]
    refine le_of_mul_le_mul_right ?_ (mul_pos (by norm_num : (0 : ℝ) < 4) hα)
    have heqL1 : (algKLow cm α * (n : ℝ) ^ 3) * (4 * α) =
        ((n : ℝ) * ((n : ℝ) * ((n : ℝ) * (cm.rowOpEntry : ℝ)))) * Real.log 2 := by
      unfold algKLow
      field_simp
    have heqL2 : (((lwrCnotSynth cm (mParam α n) (lowTriM n)).cost : ℝ) * Real.log (n : ℝ)) *
        (4 * α) = ((lwrCnotSynth cm (mParam α n) (lowTriM n)).cost : ℝ) * (4 * α) *
          Real.log (n : ℝ) := by ring
    rw [heqL1, heqL2]
    exact h4
  have hceq : (cnotSynth cm (mParam α n) (lowTriM n)).cost =
      (lwrCnotSynth cm (mParam α n) (lowTriM n)).cost + n * n * cm.transposeEntry +
        (lwrCnotSynth cm (mParam α n)
          (Matrix.transpose (lwrCnotSynth cm (mParam α n) (lowTriM n)).mat)).cost +
        3 * (lwrCnotSynth cm (mParam α n)
          (Matrix.transpose (lwrCnotSynth cm (mParam α n) (lowTriM n)).mat)).circ.length *
          cm.circuitOp := rfl
  have hL1 : (lwrCnotSynth cm (mParam α n) (lowTriM n)).cost ≤
      (cnotSynth cm (mParam α n) (lowTriM n)).cost := by
    rw [hceq]
    omega
  have hL2 : (cnotSynth cm (mParam α n) (lowTriM n)).cost ≤
      worstAlgTime cm (mParam α n) n :=
    Finset.le_sup (f := fun A : Matrix (Fin n) (Fin n) (ZMod 2) =>
      (cnotSynth cm (mParam α n) A).cost) (lowTriM_mem n)
  have hL12N : (lwrCnotSynth cm (mParam α n) (lowTriM n)).cost ≤
      worstAlgTime cm (mParam α n) n := by omega
  have hL12R : ((lwrCnotSynth cm (mParam α n) (lowTriM n)).cost : ℝ) ≤
      (worstAlgTime cm (mParam α n) n : ℝ) := by exact_mod_cast hL12N
  exact le_trans hKLlow hL12R

theorem part3_proof : ∀ cm : CostModel, cm.Pos →
    ∀ α : ℝ, 0 < α → α < 1 →
      ∃ c1 : ℝ, ∃ c2 : ℝ, 0 < c1 ∧ 0 < c2 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        c1 * Real.log (n : ℝ) * ((worstAlgTime cm (mParam α n) n : ℝ)) ≤
            ((worstGETime cm n : ℝ)) ∧
          ((worstGETime cm n : ℝ)) ≤
            c2 * Real.log (n : ℝ) * ((worstAlgTime cm (mParam α n) n : ℝ)) := by
  intro cm hcm α hα hα1
  obtain ⟨C1, hC1pos, N1, hN1⟩ := part1_proof cm hcm α hα hα1
  obtain ⟨Cge, hCgepos, N2, hN2⟩ := part2_proof cm hcm
  obtain ⟨N3, hN3⟩ := Filter.eventually_atTop.mp (mParam_ev_ge_one_le_self hα hα1)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have htend : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ n : ℕ in Filter.atTop, 2 * Real.log 2 / α ≤ Real.log (n : ℝ) :=
    htend.eventually (Filter.eventually_ge_atTop _)
  obtain ⟨N4, hN4⟩ := Filter.eventually_atTop.mp hev1
  have hevL4 : ∀ᶠ n : ℕ in Filter.atTop, Real.log 4 / (1 - α) ≤ Real.log (n : ℝ) :=
    htend.eventually (Filter.eventually_ge_atTop _)
  obtain ⟨N5, hN5⟩ := Filter.eventually_atTop.mp hevL4
  have hrRpos : (0 : ℝ) < (cm.rowOpEntry : ℝ) / 4 := by
    unfold CostModel.Pos at hcm
    rcases hcm with ⟨h1, _, _, _, _, _, _, _, _⟩
    have hrR : (0 : ℝ) < (cm.rowOpEntry : ℝ) := by exact_mod_cast h1
    linarith only [hrR]
  have hKLpos : 0 < algKLow cm α := algKLow_pos cm hcm hα
  refine ⟨((cm.rowOpEntry : ℝ) / 4) / C1, Cge / algKLow cm α, div_pos hrRpos hC1pos,
    div_pos hCgepos hKLpos, N1 + N2 + N3 + N4 + N5 + 2, fun n hn => ?_⟩
  have hn2 : 2 ≤ n := by omega
  have hLpos : (0 : ℝ) < Real.log (n : ℝ) := Real.log_pos (by
    have h : (1 : ℕ) < n := by omega
    exact_mod_cast h)
  have hLne : Real.log (n : ℝ) ≠ 0 := ne_of_gt hLpos
  have hC1ne : C1 ≠ 0 := ne_of_gt hC1pos
  have hKLne : algKLow cm α ≠ 0 := ne_of_gt hKLpos
  constructor
  · have hAlgUp := hN1 n (by omega)
    have hGeLow := worstGETime_lower_real cm hcm hn2
    have hc1L : (0 : ℝ) ≤ (((cm.rowOpEntry : ℝ) / 4) / C1) * Real.log (n : ℝ) :=
      mul_nonneg (le_of_lt (div_pos hrRpos hC1pos)) (le_of_lt hLpos)
    calc (((cm.rowOpEntry : ℝ) / 4) / C1) * Real.log (n : ℝ) *
          ((worstAlgTime cm (mParam α n) n : ℝ)) ≤
        ((((cm.rowOpEntry : ℝ) / 4) / C1) * Real.log (n : ℝ)) *
          (C1 * ((n : ℝ) ^ 3 / Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hAlgUp hc1L
      _ = ((cm.rowOpEntry : ℝ) / 4) * (n : ℝ) ^ 3 := by field_simp
      _ ≤ (worstGETime cm n : ℝ) := hGeLow
  · have hGeUp := hN2 n (by omega)
    have hm := hN3 n (by omega)
    have hL4 := hN5 n (by omega)
    have hAlgLow := worstAlgTime_lower_real cm hcm hα hα1 hn2 hm.1 hL4
    have hc2L : (0 : ℝ) ≤ (Cge / algKLow cm α) * Real.log (n : ℝ) :=
      mul_nonneg (le_of_lt (div_pos hCgepos hKLpos)) (le_of_lt hLpos)
    calc ((worstGETime cm n : ℝ)) ≤ Cge * (n : ℝ) ^ 3 := hGeUp
      _ = ((Cge / algKLow cm α) * Real.log (n : ℝ)) *
          (algKLow cm α * ((n : ℝ) ^ 3 / Real.log (n : ℝ))) := by field_simp
      _ ≤ ((Cge / algKLow cm α) * Real.log (n : ℝ)) *
          ((worstAlgTime cm (mParam α n) n : ℝ)) :=
          mul_le_mul_of_nonneg_left hAlgLow hc2L

theorem candidate_proof : Candidate := by
  refine ⟨?_, ?_, ?_⟩
  · exact part1_proof
  · exact part2_proof
  · exact part3_proof

end Aux

end QatlibQuantumCircuits.LinearCnot03.RuntimeC005

/-- Abstract (p. 1) & §3 (p. 10): Algorithm 1 runs in O(n³ / log n) worst-case time vs O(n³) for standard Gaussian elimination, achieving a Θ(log n) asymptotic speedup. -/
public theorem QatlibQuantumCircuits.LinearCnot03.block_elimination_runtime_o_n3_div_log_n : QatlibQuantumCircuits.LinearCnot03.RuntimeC005.Candidate :=
  QatlibQuantumCircuits.LinearCnot03.RuntimeC005.Aux.candidate_proof

end C005
