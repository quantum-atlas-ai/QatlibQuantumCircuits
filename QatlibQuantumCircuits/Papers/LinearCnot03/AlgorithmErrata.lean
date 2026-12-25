module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.Order.Interval.Finset.Nat
public import QatlibQuantumCircuits.Concepts.BinaryCircuit.Cnot
import Mathlib.Data.Fin.VecNotation

/-!
# Confirmed Errata in Algorithm 1 Pseudocode and Per-Section Step A Count

Patel, Markov, and Hayes, arXiv:quant-ph/0302002v1, §3 Algorithm 1 (p. 6) & p. 9.
-/

section E001

@[expose] public section

/-! # Literal-behavior target for erratum e001 of LinearCnot03

Patel, Markov and Hayes, "Efficient Synthesis of Linear Reversible Circuits",
arXiv:quant-ph/0302002v1, Algorithm 1 (p. 6) and worked example (pp. 5–9).

The inner column loop of `Lwr_CNOT_Synth` is printed as
`for (col_ind=(sec-1)*m; col_ind<sec*m-1; col_ind++)`, which skips the last column
of every full section. This file models the printed pseudocode literally and
states its failure on the paper's own 6-wire example with `m = 2`.
-/


namespace LinearCnot03E001

/-- Entry `A[i,j]` for natural-number indices, defaulting to `0` outside range. -/
def entry {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (i j : ℕ) : ZMod 2 :=
  if hi : i < n then
    if hj : j < n then A ⟨i, hi⟩ ⟨j, hj⟩ else 0
  else 0

/-- Row operation `A[dst,:] += A[src,:]` over `F_2`, matching the right-hand side of
    `QatlibQuantumCircuits.BinaryCircuit.Cnot.parity_mul` for in-range indices. -/
def rowAdd {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (dst src : ℕ) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  if hdst : dst < n then
    if hsrc : src < n then
      A.updateRow ⟨dst, hdst⟩ (A ⟨dst, hdst⟩ + A ⟨src, hsrc⟩)
    else A
  else A

/-- The sub-row pattern in section `sec` (0-based start column `(sec-1)*m`) read as `m` bits.
    Reading `m` entries matches the `2^m`-entry `patt` table on p. 6 and the
    `2^m m-bit words` and `m × m` sub-matrix statements on p. 10. -/
def subRow {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (row startCol len : ℕ) :
    List (ZMod 2) :=
  (List.range len).map fun k => entry A row (startCol + k)

/-- 1-based section indices `sec` with `sec ≤ ceil(n/m)`, i.e. `1 ≤ sec` and `(sec-1)*m < n`. -/
def sections (n m : ℕ) : List ℕ :=
  ((List.range n).map fun k => k + 1).filter fun sec => decide ((sec - 1) * m < n)

/-- Steps B and C for one value of `col_ind` in the inner column loop:
    `diag_one` flag, Step B when `diag_one = 0` and `A[row_ind, col_ind] = 1`,
    then Step C, for `row_ind = col_ind+1, ..., n-1`.
    Gates are recorded as `(control, target)` and prepended (`[g | circuit]`),
    so each list is most-recent-first as in the pseudocode. -/
def clearColumn {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (circuit : List (ℕ × ℕ))
    (colInd : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) × List (ℕ × ℕ) :=
  let diagOne0 : Bool := if entry A colInd colInd = 0 then false else true
  let out :=
    ((List.range n).drop (colInd + 1)).foldl (fun s rowInd =>
      let A' := s.1
      let circuit' := s.2.1
      let diagOne := s.2.2
      if entry A' rowInd colInd = 1 then
        if diagOne then
          (rowAdd A' rowInd colInd, (colInd, rowInd) :: circuit', diagOne)
        else
          let A'' := rowAdd A' colInd rowInd
          (rowAdd A'' rowInd colInd, (colInd, rowInd) :: (rowInd, colInd) :: circuit', true)
      else
        (A', circuit', diagOne)
    ) (A, circuit, diagOne0)
  (out.1, out.2.1)

/-- Literal `Lwr_CNOT_Synth(A, n, m)` returning `(A, circuit)` as in `[A,circuit] = Lwr_CNOT_Synth`.
    Uses the printed inner column bound `col_ind < sec*m - 1` (0-based indices), with no
    added `col_ind < n` guard. Step A visits `row_ind` from `(sec-1)*m` to `n-1`, keeps the
    first row of each pattern (`patt[i] = -1` initially, never overwritten once set),
    and on a repeat adds the first row to the current row and emits `C-NOT(firstRow, row_ind)`. -/
def lwrCnotSynth {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (m : ℕ) :
    Matrix (Fin n) (Fin n) (ZMod 2) × List (ℕ × ℕ) :=
  (sections n m).foldl (fun st sec =>
    let startCol := (sec - 1) * m
    let afterA :=
      ((List.range n).drop startCol).foldl (fun s rowInd =>
        let A' := s.1
        let circuit' := s.2.1
        let patt := s.2.2
        let p := subRow A' rowInd startCol m
        match patt.find? (fun e => e.1 == p) with
        | none => (A', circuit', (p, rowInd) :: patt)
        | some found =>
          let firstRow := found.2
          (rowAdd A' rowInd firstRow, (firstRow, rowInd) :: circuit', patt)
      ) (st.1, st.2, [])
    let cols := (List.range (sec * m - 1)).drop startCol
    (cols.foldl (fun s colInd => clearColumn s.1 s.2 colInd) (afterA.1, afterA.2.1))
  ) (A, [])

/-- Literal `CNOT_Synth(A, n, m)` returning `(A, circuit)` with the final matrix `A` and
    output gate list `circuit = [reverse(circuit_u) | circuit_l]` after switching
    control/target in `circuit_u`. Gate pairs remain `(control, target)`. -/
def cnotSynth {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) (m : ℕ) :
    Matrix (Fin n) (Fin n) (ZMod 2) × List (ℕ × ℕ) :=
  let (A1, circL) := lwrCnotSynth A m
  let At := A1.transpose
  let (A2, circU) := lwrCnotSynth At m
  let circUSw := circU.map (fun p => (p.2, p.1))
  (A2, circUSw.reverse ++ circL)

/-- The paper's 6×6 example matrix at step 1 (p. 5, `m = 2`). -/
def exampleMatrix : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  !![1, 1, 0, 0, 0, 0;
     1, 0, 0, 1, 1, 0;
     0, 1, 0, 0, 1, 0;
     1, 1, 1, 1, 1, 1;
     1, 1, 0, 1, 1, 1;
     0, 0, 1, 1, 1, 0]

/-- Boolean upper-triangularity check: all entries strictly below the diagonal are `0`.
    For `i` in `List.range n` and `j` in `List.range i` we have `0 ≤ j < i < n`, so `entry`
    never uses its out-of-range branch; `isUpperTri A = false` iff some `j < i` has `A i j ≠ 0`. -/
def isUpperTri {n : ℕ} (A : Matrix (Fin n) (Fin n) (ZMod 2)) : Bool :=
  (List.range n).all fun i => (List.range i).all fun j => entry A i j == 0

/-- Matrix after the first `Lwr_CNOT_Synth` pass on the example under the printed loop. -/
def passOne : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  (lwrCnotSynth exampleMatrix 2).1

/-- Final matrix after both `Lwr_CNOT_Synth` passes and transpose in `CNOT_Synth` under
    the printed loop (`CNOT_Synth` does not modify `A` after the second pass). -/
def passTwo : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  (cnotSynth exampleMatrix 2).1

/-- Literal printed pseudocode fails on the paper's non-singular 6×6 example (`m = 2`):
    the input is non-singular, phase one does not leave an upper triangular matrix
    (contradicting step 8, p. 7), and two phases do not reduce it to the identity
    (contradicting step 16, p. 9, and the two-stage reduction on p. 5). -/
def Candidate : Prop :=
  IsUnit exampleMatrix ∧
    (isUpperTri passOne = false) ∧
      passTwo ≠ 1

end LinearCnot03E001

end

/-- Explicit inverse over `ZMod 2` of the paper's 6×6 example matrix. -/
private def invExample : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  !![0, 1, 0, 1, 1, 1;
     1, 1, 0, 1, 1, 1;
     0, 0, 0, 1, 1, 0;
     1, 1, 1, 0, 0, 0;
     1, 1, 1, 1, 1, 1;
     1, 0, 0, 1, 0, 1]

/-- Confirmed erratum e001 (§3, Algorithm 1, p. 6): the printed column loop `col_ind < sec*m - 1` skips the last column of each section, leaving pass 1 non-upper-triangular and pass 2 unequal to the identity on an explicit invertible binary matrix. -/
public theorem QatlibQuantumCircuits.LinearCnot03.alg1_column_loop_off_by_one_erratum : LinearCnot03E001.Candidate := by
  refine ⟨⟨⟨LinearCnot03E001.exampleMatrix, invExample, ?_, ?_⟩, rfl⟩, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide

end E001

section E002

@[expose] public section

namespace LinearCnot03E002

/-- Matrix entry at natural-number indices, returning `0` outside the `n × n` bounds. -/
def entry {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (r c : ℕ) : ZMod 2 :=
  if hr : r < n then
    if hc : c < n then M ⟨r, hr⟩ ⟨c, hc⟩ else 0
  else 0

/-- Full row addition `A[dst,:] += A[src,:]` over `F_2`, the row operation of one C-NOT gate. -/
def addRow {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (dst src : ℕ) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  if hd : dst < n then
    if hs : src < n then
      M.updateRow ⟨dst, hd⟩ (M ⟨dst, hd⟩ + M ⟨src, hs⟩)
    else M
  else M

/-- Columns of the 1-based section `sec`: `(sec-1)*m` through `sec*m - 1` present in `A`. -/
def sectionColumns (n m sec : ℕ) : List ℕ :=
  (List.range' ((sec - 1) * m) m).filter (fun c => c < n)

/-- First row index saved for a sub-row pattern, mirroring the `patt` marker table. -/
def findPatternRow (seen : List (List (ZMod 2) × ℕ)) (pat : List (ZMod 2)) : Option ℕ :=
  match seen with
  | [] => none
  | (p, r) :: rest => if p = pat then some r else findPatternRow rest pat

/-- Working state of Step A in one section. -/
structure StepAState (n : ℕ) where
  matrix : Matrix (Fin n) (Fin n) (ZMod 2)
  seen : List (List (ZMod 2) × ℕ)
  count : ℕ

/-- Literal Step A loop over `row_ind` in increasing order; each duplicate emits one Step A call. -/
def runStepA {n : ℕ} (cols rows : List ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Fin n) (Fin n) (ZMod 2) × ℕ :=
  let init : StepAState n := { matrix := M, seen := [], count := 0 }
  let out := rows.foldl (fun (st : StepAState n) (r : ℕ) =>
    let pat := cols.map (entry st.matrix r)
    match findPatternRow st.seen pat with
    | some p =>
        { st with matrix := addRow st.matrix r p, count := st.count + 1 }
    | none =>
        { st with seen := (pat, r) :: st.seen }) init
  (out.matrix, out.count)

/-- Working state of Steps B and C for one column. -/
structure GaussState (n : ℕ) where
  matrix : Matrix (Fin n) (Fin n) (ZMod 2)
  diagOne : Bool

/-- Literal inner Gaussian loop for one `col_ind`: optional Step B, then Step C below `col_ind`. -/
def gaussianColumn {n : ℕ} (col : ℕ) (rows : List ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  let init : GaussState n := { matrix := M, diagOne := !(entry M col col == 0) }
  let out := rows.foldl (fun (st : GaussState n) (r : ℕ) =>
    if entry st.matrix r col == 1 then
      let M1 := if st.diagOne then st.matrix else addRow st.matrix col r
      { matrix := addRow M1 r col, diagOne := true }
    else st) init
  out.matrix

/-- Literal loop range `for (col_ind=(sec-1)*m; col_ind<sec*m-1; col_ind++)`. -/
def gaussianColumns (m sec : ℕ) : List ℕ :=
  (List.range' ((sec - 1) * m) (sec * m - (sec - 1) * m)).filter (fun c => c < sec * m - 1)

/-- Literal row range `for (row_ind=col_ind+1; row_ind<n; row_ind++)`. -/
def rowsBelow (n col : ℕ) : List ℕ :=
  List.range' (col + 1) (n - (col + 1))

/-- Gaussian elimination over the literal `col_ind` loop of section `sec`. -/
def gaussianSection {n : ℕ} (m sec : ℕ) (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Matrix (Fin n) (Fin n) (ZMod 2) :=
  (gaussianColumns m sec).foldl (fun (cur : Matrix (Fin n) (Fin n) (ZMod 2)) (col : ℕ) =>
    gaussianColumn col (rowsBelow n col) cur) M

/-- Result of `Lwr_CNOT_Synth`: final matrix and Step A calls per 1-based section index. -/
structure LwrState (n : ℕ) where
  matrix : Matrix (Fin n) (Fin n) (ZMod 2)
  stepA : ℕ → ℕ

/-- One section of `Lwr_CNOT_Synth`: duplicate elimination (Step A), then Steps B and C. -/
def lwrSection {n : ℕ} (m sec : ℕ) (st : LwrState n) : LwrState n :=
  let (M1, cA) := runStepA (sectionColumns n m sec)
    (List.range' ((sec - 1) * m) (n - (sec - 1) * m)) st.matrix
  { matrix := gaussianSection m sec M1
    stepA := Function.update st.stepA sec cA }

/-- `Lwr_CNOT_Synth(A, n, m)` over `sec = 1, …, ceil(n/m)`; for `0 < m`, `(n+m-1)/m = ceil(n/m)`. -/
def lowerRun (n m : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod 2)) : LwrState n :=
  (List.range' 1 ((n + m - 1) / m)).foldl (fun (st : LwrState n) (sec : ℕ) =>
    lwrSection m sec st) { matrix := A, stepA := fun _ => 0 }

/-- Original per-section Step A claim (`p9-7`): for every `n`, `m > 0`, and nonsingular binary
`n × n` matrix `A`, each section `sec = 1, …, ⌈n/m⌉` uses strictly fewer than `n + m` Step A
calls combined across the first `Lwr_CNOT_Synth` pass and the second pass on its transpose. -/
def Candidate : Prop :=
  ∀ (n m : ℕ) (A : Matrix (Fin n) (Fin n) (ZMod 2)), 0 < m → IsUnit A →
    ∀ sec ∈ Finset.Icc 1 ((n + m - 1) / m),
      (lowerRun n m A).stepA sec +
          (lowerRun n m (lowerRun n m A).matrix.transpose).stepA sec < n + m

end LinearCnot03E002

end

namespace LinearCnot03E002Refutation

/-- Symmetric nonsingular binary matrix over `F_2` with unit diagonal refuting the bound at `n = 3`, `m = 1`. -/
def witMatrix : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of ![![1, 1, 1], ![1, 1, 0], ![1, 0, 1]]

/-- Explicit two-sided inverse of `witMatrix` over `ZMod 2`. -/
def witInv : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of ![![1, 1, 1], ![1, 0, 1], ![1, 1, 0]]

/-- The witness is a unit of the matrix ring (`IsUnit`). -/
lemma witMatrix_isUnit : IsUnit witMatrix :=
  ⟨⟨witMatrix, witInv, by decide, by decide⟩, rfl⟩

end LinearCnot03E002Refutation

/-- Confirmed erratum e002 (§3, p. 9): refutes the intermediate claim that Step A executes fewer than n + m times per section across both passes, witnessed at n = 3, m = 1 (4 ≮ 3 + 1). -/
public theorem QatlibQuantumCircuits.LinearCnot03.stepA_per_section_bound_counterexample : ¬ LinearCnot03E002.Candidate := by
  intro h
  have hs := h 3 1 LinearCnot03E002Refutation.witMatrix (by decide)
    LinearCnot03E002Refutation.witMatrix_isUnit 1 (by decide)
  have heq : (LinearCnot03E002.lowerRun 3 1 LinearCnot03E002Refutation.witMatrix).stepA 1 +
      (LinearCnot03E002.lowerRun 3 1
        (LinearCnot03E002.lowerRun 3 1 LinearCnot03E002Refutation.witMatrix).matrix.transpose).stepA 1 = 4 := by
    rfl
  rw [heq] at hs
  exact Nat.lt_irrefl 4 hs

end E002
