module

public import QatlibQuantumCircuits.Papers.GreedyCnot22.CompiledGreedy
public import QatlibQuantumCircuits.Papers.GreedyCnot22.Work

/-!
# Concrete §4.2 pivot heuristics and end-to-end classical work bounds

Goubault de Brugière et al., arXiv:2201.06508v1, §§3.1–3.2 and §4.2.
Formalizes both concrete §4.2 pivot-selection heuristics ("sparse" and
"minimizing cost"), the explicit conjugated-factor identity
`A = P₁⁻¹ P₂⁻¹ L' U'`, end-to-end compiled two-pass synthesis for both
heuristics, and complete O(n³) classical work bounds for `FastRun` and
`fast_general` alongside the O(n⁴) polynomial bound for `GreedyGE`.
-/

@[expose] public section

open scoped Matrix
open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.QueryWordCore.Circuit
open Qatlib.Concepts.CostModels.Reflection

namespace QatlibQuantumCircuits.GreedyCnot22

open BinaryCircuit GraphCnot23 Finset

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) (ZMod 2)
local notation "Perm" => Equiv.Perm (Fin n)
local notation "Word" => List (Cnot (Fin n))

/-! ## Concrete §4.2 pivot-selection strategies and conjugated factorization -/

/-- The §4.2 "sparse" pivot score: sum of the active row Hamming weight (entries
in columns `≥ q`) and the active column Hamming weight (entries in rows `≥ q`).
Minimizing this score selects the pivot yielding the sparsest new `U`-row and
`L`-column at stage `q`. -/
def sparseScore (B : Mat) (q : Fin n) (p : Fin n × Fin n) : ℕ :=
  (univ.filter fun j => q ≤ j ∧ B p.1 j = 1).card +
  (univ.filter fun i => q ≤ i ∧ B i p.2 = 1).card

/-- The §4.2 "minimizing cost" pivot score: number of ones remaining in the
updated active submatrix `(q+1..n-1) × (q+1..n-1)` after swapping pivot
`p = (r, c)` to `(q, q)` and eliminating column `q`. -/
def minCostScore (B : Mat) (q : Fin n) (p : Fin n × Fin n) : ℕ :=
  let M := pivotBlock B q p.1 p.2
  let A' := pivotFactor M q * M
  (univ.filter fun x : Fin n × Fin n => q < x.1 ∧ q < x.2 ∧ A' x.1 x.2 = 1).card

private theorem swap_preserves_ge {q a i : Fin n} (qa : q ≤ a) :
    q ≤ Equiv.swap q a i ↔ q ≤ i := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> omega

/-- For any valid active pivot `(r, c)`, `sparseScore B q (r, c)` equals the
active Hamming weight of row `q` of the post-swap matrix `M = pivotBlock B q r c`
plus the active Hamming weight of column `q` of the new lower factor
`pivotFactor M q`. -/
theorem sparseScore_eq_factor_weights (B : Mat) (q r c : Fin n)
    (valid : (r, c) ∈ pivots B q) :
    let M := pivotBlock B q r c
    sparseScore B q (r, c) =
      (univ.filter fun j => q ≤ j ∧ M q j = 1).card +
      (univ.filter fun i => q ≤ i ∧ pivotFactor M q i q = 1).card := by
  obtain ⟨qr, qc, bit⟩ := (mem_filter.mp valid).2
  intro M
  have hM : ∀ i j : Fin n, M i j = B (Equiv.swap q r i) (Equiv.swap q c j) := by
    intro i j
    simp only [M, pivotBlock, mul_perm, perm_mul]
    rfl
  have hrow :
      (univ.filter fun j => q ≤ j ∧ B r j = 1).card =
      (univ.filter fun j => q ≤ j ∧ M q j = 1).card := by
    refine card_bij (fun j _ => Equiv.swap q c j) ?_ ?_ ?_
    · intro j hj
      obtain ⟨qj, hbj⟩ := (mem_filter.mp hj).2
      refine mem_filter.mpr ⟨mem_univ _, (swap_preserves_ge qc).mpr qj, ?_⟩
      rw [hM, Equiv.swap_apply_left, Equiv.swap_apply_self, hbj]
    · intro j₁ _ j₂ _ h
      exact (Equiv.swap q c).injective h
    · intro j hj
      obtain ⟨qj, hmj⟩ := (mem_filter.mp hj).2
      refine ⟨Equiv.swap q c j, mem_filter.mpr ⟨mem_univ _, (swap_preserves_ge qc).mpr qj, ?_⟩,
        Equiv.swap_apply_self _ _ _⟩
      rw [hM, Equiv.swap_apply_left] at hmj
      exact hmj
  have hcol :
      (univ.filter fun i => q ≤ i ∧ B i c = 1).card =
      (univ.filter fun i => q ≤ i ∧ pivotFactor M q i q = 1).card := by
    have hpf : ∀ i : Fin n, q ≤ i → pivotFactor M q i q = M i q := by
      intro i qi
      rcases qi.eq_or_lt with rfl | lt
      · simp [pivotFactor, hM, bit]
      · simp [pivotFactor, ne_of_gt lt, lt]
    refine card_bij (fun i _ => Equiv.swap q r i) ?_ ?_ ?_
    · intro i hi
      obtain ⟨qi, hbi⟩ := (mem_filter.mp hi).2
      have hqi' : q ≤ Equiv.swap q r i := (swap_preserves_ge qr).mpr qi
      refine mem_filter.mpr ⟨mem_univ _, hqi', ?_⟩
      rw [hpf _ hqi', hM, Equiv.swap_apply_self, Equiv.swap_apply_left, hbi]
    · intro i₁ _ i₂ _ h
      exact (Equiv.swap q r).injective h
    · intro i hi
      obtain ⟨qi, hpfi⟩ := (mem_filter.mp hi).2
      rw [hpf i qi, hM, Equiv.swap_apply_left] at hpfi
      exact ⟨Equiv.swap q r i,
        mem_filter.mpr ⟨mem_univ _, (swap_preserves_ge qr).mpr qi, hpfi⟩,
        Equiv.swap_apply_self _ _ _⟩
  exact congrArg₂ (· + ·) hrow hcol

/-- Explicit §4.2 conjugated-factor identity: from `P₁ A P₂ = L U`, conjugating
both triangular factors by `P₂` gives `A = P₁⁻¹ P₂⁻¹ L' U'` where
`L' = P₂ L P₂⁻¹` and `U' = P₂ U P₂⁻¹`. -/
theorem conjugate_lu_factors (σ τ : Perm) (A L U : Mat)
    (factor : perm σ * A * perm τ = L * U) :
    let L' := perm τ * L * perm τ.symm
    let U' := perm τ * U * perm τ.symm
    A = perm σ.symm * perm τ.symm * L' * U' ∧
      A = perm (σ.symm.trans τ.symm) * (L' * U') := by
  intro L' U'
  have h1 : perm σ.symm * perm σ = 1 := perm_cancel σ.symm
  have h2 : perm τ.symm * perm τ = 1 := perm_cancel τ.symm
  have h3 : perm τ * perm τ.symm = 1 := perm_cancel τ
  have hLU : L' * U' = perm τ * (L * U) * perm τ.symm := by
    simp only [L', U', mul_assoc]
    rw [← mul_assoc (perm τ.symm) (perm τ), h2, one_mul]
  have hmain : A = perm (σ.symm.trans τ.symm) * (L' * U') := by
    rw [hLU, ← factor, ← perm_comp]
    simp only [mul_assoc, h3, mul_one]
    rw [← mul_assoc (perm τ.symm) (perm τ), h2, one_mul,
      ← mul_assoc (perm σ.symm) (perm σ), h1, one_mul]
  refine ⟨?_, hmain⟩
  rw [hmain, ← perm_comp]
  simp only [mul_assoc]

/-- End-to-end compiled tuned LU synthesis for any invertible binary matrix and
any pivot score: produces `P₁ A P₂ = L U`, two fast triangular runs, and a
compiled unitary CNOT circuit of length `us.length + ls.length` with zero queries
and explicit deferred output permutation `perm (σ.symm.trans τ.symm)`. -/
theorem compiled_tuned_synthesis {A : Mat} (inv : IsUnit A) (score : PivotScore n) :
    ∃ σ τ L U ls us ws, LUTrace score A n σ τ L U ∧
      perm σ * A * perm τ = L * U ∧ Lower L ∧ Through U n ∧
      FastRun 0 L ls 0 1 ∧ FastRun 0 Uᵀ us 0 1 ∧
      ws.length = us.length + ls.length ∧
      A = perm (σ.symm.trans τ.symm) * circuitParity ws ∧
      (∀ r : Reg n, Run 1 (compile ws) (Ket r) =
        Ket (decode (perm (σ.symm.trans τ.symm).symm *ᵥ (A *ᵥ encode r)))) ∧
      IsUnitaryCircuit (compile ws) ∧ QueryCount (compile ws) = 0 ∧
      GateCount (compile ws) = us.length + ls.length ∧
      count pair (gates ws) = us.length + ls.length := by
  obtain ⟨σ, τ, L, U, ls, us, ws, tr, hl, hu, size, eq⟩ := tuned_synthesis inv score
  obtain ⟨fact, lower, upper, _⟩ := tr.correct inv
  obtain ⟨unit, free, len, two⟩ := resources ws
  refine ⟨σ, τ, L, U, ls, us, ws, tr, fact, lower.lower, upper, hl, hu, size, eq, ?_,
    unit, free, len.trans size, two.trans size⟩
  intro r
  let ρ := σ.symm.trans τ.symm
  have cancel : perm ρ.symm * perm ρ = 1 := perm_cancel ρ.symm
  rw [execute, permute, eq, Matrix.mulVec_mulVec, ← mul_assoc, cancel, one_mul]

/-- Instantiation of §4.2 tuned LU synthesis with the concrete "sparse"
(minimum row+column Hamming weight) pivot heuristic. -/
theorem compiled_tuned_synthesis_sparse {A : Mat} (inv : IsUnit A) :
    ∃ σ τ L U ls us ws, LUTrace sparseScore A n σ τ L U ∧
      perm σ * A * perm τ = L * U ∧ Lower L ∧ Through U n ∧
      FastRun 0 L ls 0 1 ∧ FastRun 0 Uᵀ us 0 1 ∧
      ws.length = us.length + ls.length ∧
      A = perm (σ.symm.trans τ.symm) * circuitParity ws ∧
      (∀ r : Reg n, Run 1 (compile ws) (Ket r) =
        Ket (decode (perm (σ.symm.trans τ.symm).symm *ᵥ (A *ᵥ encode r)))) ∧
      IsUnitaryCircuit (compile ws) ∧ QueryCount (compile ws) = 0 ∧
      GateCount (compile ws) = us.length + ls.length ∧
      count pair (gates ws) = us.length + ls.length :=
  compiled_tuned_synthesis inv sparseScore

/-- Instantiation of §4.2 tuned LU synthesis with the concrete "minimizing cost"
(minimum remaining ones in the updated submatrix `A'`) pivot heuristic. -/
theorem compiled_tuned_synthesis_minCost {A : Mat} (inv : IsUnit A) :
    ∃ σ τ L U ls us ws, LUTrace minCostScore A n σ τ L U ∧
      perm σ * A * perm τ = L * U ∧ Lower L ∧ Through U n ∧
      FastRun 0 L ls 0 1 ∧ FastRun 0 Uᵀ us 0 1 ∧
      ws.length = us.length + ls.length ∧
      A = perm (σ.symm.trans τ.symm) * circuitParity ws ∧
      (∀ r : Reg n, Run 1 (compile ws) (Ket r) =
        Ket (decode (perm (σ.symm.trans τ.symm).symm *ᵥ (A *ᵥ encode r)))) ∧
      IsUnitaryCircuit (compile ws) ∧ QueryCount (compile ws) = 0 ∧
      GateCount (compile ws) = us.length + ls.length ∧
      count pair (gates ws) = us.length + ls.length :=
  compiled_tuned_synthesis inv minCostScore

/-- The `(1 + ε) n² / log₂ n` worst-case CNOT count bound instantiated on the
§4.2 "sparse" pivot strategy. -/
theorem compiled_asymptotic_sparse (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ m ≥ N, ∀ M : Matrix (Fin m) (Fin m) (ZMod 2), IsUnit M →
      ∃ σ τ L U ws, LUTrace sparseScore M m σ τ L U ∧
        (∀ r : Reg m, Run 1 (compile ws) (Ket r) =
          Ket (decode (perm (σ.symm.trans τ.symm).symm *ᵥ (M *ᵥ encode r)))) ∧
        IsUnitaryCircuit (compile ws) ∧ QueryCount (compile ws) = 0 ∧
        GateCount (compile ws) = count pair (gates ws) ∧
        (count pair (gates ws) : ℝ) ≤ (1 + ε) * (m : ℝ)^2 / logTwo m := by
  obtain ⟨N, hN, h⟩ := compiled_asymptotic ε hε
  exact ⟨N, hN, fun m hm M inv => h m hm M inv sparseScore⟩

/-- The `(1 + ε) n² / log₂ n` worst-case CNOT count bound instantiated on the
§4.2 "minimizing cost" pivot strategy. -/
theorem compiled_asymptotic_minCost (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ m ≥ N, ∀ M : Matrix (Fin m) (Fin m) (ZMod 2), IsUnit M →
      ∃ σ τ L U ws, LUTrace minCostScore M m σ τ L U ∧
        (∀ r : Reg m, Run 1 (compile ws) (Ket r) =
          Ket (decode (perm (σ.symm.trans τ.symm).symm *ᵥ (M *ᵥ encode r)))) ∧
        IsUnitaryCircuit (compile ws) ∧ QueryCount (compile ws) = 0 ∧
        GateCount (compile ws) = count pair (gates ws) ∧
        (count pair (gates ws) : ℝ) ≤ (1 + ε) * (m : ℝ)^2 / logTwo m := by
  obtain ⟨N, hN, h⟩ := compiled_asymptotic ε hε
  exact ⟨N, hN, fun m hm M inv => h m hm M inv minCostScore⟩

/-! ## Complete classical work accounting for FastGreedyGE (O(n³)) vs GreedyGE (O(n⁴)) -/

/-- Complete classical entry-operation work for one column pass `q` of `FastRun`:
1. pivot check (`1`) plus, when an adjustment is needed, scanning all candidate
   rows across `n` columns to maximize `clearedOnRight` and executing the single
   adjustment row XOR (`(oneRows A q).card * n + n`);
2. scanning column `q` to collect `oneRows` (`n`);
3. the recursive partition traversal `treeReads` of `SelectAllRowOperations`;
4. executing all `gs.length` emitted row XORs (`gs.length * n`). -/
def fastPassWork (A : Mat) (q : Fin n) (adj gs : Word) : ℕ :=
  (1 + if adj.isEmpty then 0 else (oneRows A q).card * n + n) +
  n +
  treeReads (circuitParity adj * A) (suffixCols q) (oneRows (circuitParity adj * A) q) +
  gs.length * n

/-- A `FastRun` execution paired with its exact accumulated classical work across
all processed columns (pivot checks/repairs, column scans, recursive partition
reads, and row XOR updates). -/
inductive FastRunWithWork : ℕ → Mat → Word → ℕ → Mat → ℕ → Prop
  | done (A : Mat) : FastRunWithWork n A [] 0 A 0
  | pass {A U : Mat} {q : Fin n} {adj gs ws : Word} {r : Finset (Fin n)} {extra w : ℕ}
      (pivot : Adjust A q adj)
      (plan : SelectAll (circuitParity adj * A) (suffixCols q)
        (oneRows (circuitParity adj * A) q) gs r)
      (next : FastRunWithWork (q.val + 1) (circuitParity gs * (circuitParity adj * A)) ws extra U w) :
      FastRunWithWork q.val A (adj ++ gs ++ ws) (adj.length + extra) U
        (fastPassWork A q adj gs + w)

/-- Every `FastRun` execution admits an exact classical work accounting. -/
theorem FastRun.exists_work {k e : ℕ} {A U : Mat} {gs : Word}
    (run : FastRun k A gs e U) :
    ∃ w : ℕ, FastRunWithWork k A gs e U w := by
  induction run with
  | done A => exact ⟨0, .done A⟩
  | pass pivot plan _ ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨_, .pass pivot plan hw⟩

/-- Forgetting the classical work count recovers the underlying `FastRun`. -/
theorem FastRunWithWork.toFastRun {k e w : ℕ} {A U : Mat} {gs : Word}
    (run : FastRunWithWork k A gs e U w) : FastRun k A gs e U := by
  induction run with
  | done A => exact .done A
  | pass pivot plan _ ih => exact .pass pivot plan ih

private theorem suffixCols_length_le (q : Fin n) :
    (suffixCols q).length ≤ n - 1 - q.val := by
  have hsub : (univ.filter fun c : Fin n => q < c) ⊆
      univ.filter fun c : Fin n => q.val + 1 ≤ c.val := by
    intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    exact hc
  have hcard : (univ.filter fun c : Fin n => q.val + 1 ≤ c.val).card = n - (q.val + 1) := by
    have hbij : (univ.filter fun c : Fin n => q.val + 1 ≤ c.val).card =
        (Finset.Ico (q.val + 1) n).card := by
      refine card_bij (fun c _ => c.val) ?_ ?_ ?_
      · intro c hc
        simp only [mem_filter, mem_univ, true_and] at hc
        exact Finset.mem_Ico.mpr ⟨hc, c.isLt⟩
      · intro c₁ _ c₂ _ h
        exact Fin.ext h
      · intro m hm
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hm
        exact ⟨⟨m, hhi⟩, mem_filter.mpr ⟨mem_univ _, hlo⟩, rfl⟩
    rw [hbij, Nat.card_Ico]
  calc
    (suffixCols q).length = (univ.filter fun c : Fin n => q < c).card := by
      simp [suffixCols]
    _ ≤ (univ.filter fun c : Fin n => q.val + 1 ≤ c.val).card := card_le_card hsub
    _ = n - 1 - q.val := by rw [hcard]; omega

private theorem fastPassWork_bound {A : Mat} {q : Fin n} {adj gs : Word}
    {r : Finset (Fin n)} (pre : Through A q.val) (pivot : Adjust A q adj)
    (plan : SelectAll (circuitParity adj * A) (suffixCols q)
      (oneRows (circuitParity adj * A) q) gs r) :
    fastPassWork A q adj gs ≤ 3 * n^2 + 2 * n + 1 ∧
      (adj = [] → fastPassWork A q adj gs ≤ 2 * n^2 + n + 1) := by
  obtain ⟨old, one, _, _⟩ := pivot.correct pre
  obtain ⟨_, hlen, _⟩ := plan.clear old one
  have honesA : (oneRows A q).card ≤ n := by simpa using card_le_univ (oneRows A q)
  have honesM : (oneRows (circuitParity adj * A) q).card ≤ n := by
    simpa using card_le_univ (oneRows (circuitParity adj * A) q)
  have hgs : gs.length ≤ n := by omega
  have htree : treeReads (circuitParity adj * A) (suffixCols q)
      (oneRows (circuitParity adj * A) q) ≤ n^2 := by
    calc
      _ ≤ (suffixCols q).length * (oneRows (circuitParity adj * A) q).card :=
        tree_reads_bound _ _ _
      _ ≤ n * n := Nat.mul_le_mul ((suffixCols_length_le q).trans (by omega)) honesM
      _ = n^2 := by ring
  have hmul1 : (oneRows A q).card * n ≤ n^2 := by
    calc (oneRows A q).card * n ≤ n * n := Nat.mul_le_mul_right n honesA
      _ = n^2 := by ring
  have hmul2 : gs.length * n ≤ n^2 := by
    calc gs.length * n ≤ n * n := Nat.mul_le_mul_right n hgs
      _ = n^2 := by ring
  unfold fastPassWork
  refine ⟨?_, ?_⟩
  · split_ifs <;> omega
  · intro hadj
    subst hadj
    simp only [List.isEmpty_nil, ↓reduceIte]
    omega

/-- Complete O(n³) classical work bound for any `FastRun` execution (including
pivot checks, pivot-repair scans, column scans, recursive partition `treeReads`,
and all row XOR updates). -/
theorem FastRunWithWork.work_bound {k e w : ℕ} {A U : Mat} {gs : Word}
    (run : FastRunWithWork k A gs e U w) (pre : Through A k) :
    w ≤ (n - k) * (3 * n^2 + 2 * n + 1) := by
  induction run with
  | done A => simp
  | @pass A U q adj gs ws r extra w pivot plan next ih =>
    obtain ⟨old, one, _, _⟩ := pivot.correct pre
    have hstep := (fastPassWork_bound pre pivot plan).1
    have hnext := ih (plan.clear old one).1
    have hq : n - q.val = (n - (q.val + 1)) + 1 := by omega
    rw [hq, Nat.add_mul, Nat.one_mul]
    omega

/-- Tighter O(n³) classical work bound for `FastRun` on unit lower triangular
inputs (where no pivot repair ever triggers): total work is at most
`(n - k) * (2 n² + n + 1) ≤ 2 n³ + n² + n`. -/
theorem FastRunWithWork.triangular_work_bound {k e w : ℕ} {A U : Mat} {gs : Word}
    (run : FastRunWithWork k A gs e U w) (pre : Through A k) (ht : Lower A) :
    w ≤ (n - k) * (2 * n^2 + n + 1) := by
  induction run with
  | done A => simp
  | @pass A U q adj gs ws r extra w pivot plan next ih =>
    obtain ⟨old, one, _, htri⟩ := pivot.correct pre
    have hadj : adj = [] := htri ht
    have hstep := (fastPassWork_bound pre pivot plan).2 hadj
    have hnextL : Lower (circuitParity gs * (circuitParity adj * A)) := by
      rw [hadj]
      exact plan.valid.1.lower (by simpa [circuitParity] using ht)
    have hnext := ih (plan.clear old one).1 hnextL
    have hq : n - q.val = (n - (q.val + 1)) + 1 := by omega
    rw [hq, Nat.add_mul, Nat.one_mul]
    omega

/-- End-to-end two-pass `FastGreedyGE` synthesis of any invertible `n × n`
binary matrix runs in total O(n³) classical entry operations: at most
`5 n³ + 3 n² + 2 n` operations (and at most `10 n³` for `1 ≤ n`), combining
both passes' pivot repairs, column scans, recursive partition traversals, and
row XORs. -/
theorem fast_general_cubic_work {A : Mat} (inv : IsUnit A) :
    ∃ gs e U us w₁ w₂,
      FastRunWithWork 0 A gs e U w₁ ∧ FastRunWithWork 0 Uᵀ us 0 1 w₂ ∧
      e ≤ n ∧ circuitParity (us.map dual ++ gs.reverse) = A ∧
      w₁ + w₂ ≤ 5 * n^3 + 3 * n^2 + 2 * n ∧
      (1 ≤ n → w₁ + w₂ ≤ 10 * n^3) := by
  obtain ⟨gs, e, U, us, r1, he, shape, r2, eq, _⟩ := fast_general inv
  obtain ⟨w₁, hw₁⟩ := r1.exists_work
  obtain ⟨w₂, hw₂⟩ := r2.exists_work
  have h1 : w₁ ≤ n * (3 * n^2 + 2 * n + 1) := by
    simpa using hw₁.work_bound (by simp [Through])
  have hUt : Lower Uᵀ := ⟨fun i j lt => (shape i i.isLt).2 j lt,
    fun i => (shape i i.isLt).1⟩
  have h2 : w₂ ≤ n * (2 * n^2 + n + 1) := by
    simpa using hw₂.triangular_work_bound (by simp [Through]) hUt
  have hsum : w₁ + w₂ ≤ 5 * n^3 + 3 * n^2 + 2 * n := by
    have h1' : w₁ ≤ 3 * n^3 + 2 * n^2 + n := by
      calc w₁ ≤ n * (3 * n^2 + 2 * n + 1) := h1
        _ = 3 * n^3 + 2 * n^2 + n := by ring
    have h2' : w₂ ≤ 2 * n^3 + n^2 + n := by
      calc w₂ ≤ n * (2 * n^2 + n + 1) := h2
        _ = 2 * n^3 + n^2 + n := by ring
    omega
  refine ⟨gs, e, U, us, w₁, w₂, hw₁, hw₂, he, eq, hsum, ?_⟩
  intro hn
  have hsq : n^2 ≤ n^3 := by
    calc n^2 = 1 * n^2 := (one_mul _).symm
      _ ≤ n * n^2 := Nat.mul_le_mul_right (n^2) hn
      _ = n^3 := by ring
  have hlin : n ≤ n^3 := by
    calc n = 1 * n := (one_mul _).symm
      _ ≤ n * n := Nat.mul_le_mul_right n hn
      _ = n^2 := by ring
      _ ≤ n^3 := hsq
  omega

/-- Explicit polynomial O(n⁴) classical work bound for `GreedyGE` (Algorithm 1):
every terminating trace on an `n × n` unit lower triangular matrix uses at most
`2 n⁴ + n³ + n²` entry operations (at most `4 n⁴` for `1 ≤ n`). -/
theorem greedyGE_quartic_work {A : Mat} {ops : List (Fin n × Cnot (Fin n))}
    (tr : Trace A ops) :
    scanWork A ops ≤ 2 * n^4 + n^3 + n^2 ∧ (1 ≤ n → scanWork A ops ≤ 4 * n^4) := by
  have hb : scanWork A ops ≤ 2 * n^4 + n^3 + n^2 := by
    calc scanWork A ops ≤ n^2 + (n^2 + n^2 + n) * n^2 := tr.work_bound
      _ = 2 * n^4 + n^3 + n^2 := by ring
  refine ⟨hb, ?_⟩
  intro hn
  have h3 : n^3 ≤ n^4 := by
    calc n^3 = 1 * n^3 := (one_mul _).symm
      _ ≤ n * n^3 := Nat.mul_le_mul_right (n^3) hn
      _ = n^4 := by ring
  have h2 : n^2 ≤ n^4 := by
    calc n^2 = 1 * n^2 := (one_mul _).symm
      _ ≤ n * n^2 := Nat.mul_le_mul_right (n^2) hn
      _ = n^3 := by ring
      _ ≤ n^4 := h3
  omega

/-- Single-traversal precomputation property of Algorithm 2 (§3.2): at any
column `q` with unit pivot, one recursive partition traversal `SelectAll`
precomputes all `|oneRows A q| - 1` row operations that completely clear column
`q` below the diagonal, using at most `(n - 1 - q) * |oneRows A q| ≤ n²` entry
reads without re-running `SelectRowOperation` after each gate. -/
theorem fast_selector_single_pass_clear {A : Mat} {q : Fin n}
    (pre : Through A q.val) (inv : IsUnit A) (pivot : A q q = 1) :
    ∃ gs r, SelectAll A (suffixCols q) (oneRows A q) gs r ∧
      Through (circuitParity gs * A) (q.val + 1) ∧
      gs.length + 1 = (oneRows A q).card ∧
      treeReads A (suffixCols q) (oneRows A q) ≤ (n - 1 - q.val) * (oneRows A q).card ∧
      treeReads A (suffixCols q) (oneRows A q) ≤ n^2 := by
  obtain ⟨gs, r, plan⟩ := column_plan pre inv
  obtain ⟨hclear, hlen, _⟩ := plan.clear pre pivot
  have htr : treeReads A (suffixCols q) (oneRows A q) ≤
      (n - 1 - q.val) * (oneRows A q).card :=
    (tree_reads_bound _ _ _).trans (Nat.mul_le_mul_right _ (suffixCols_length_le q))
  have hones : (oneRows A q).card ≤ n := by simpa using card_le_univ (oneRows A q)
  have hsq : treeReads A (suffixCols q) (oneRows A q) ≤ n^2 := by
    calc treeReads A (suffixCols q) (oneRows A q)
        ≤ (n - 1 - q.val) * (oneRows A q).card := htr
      _ ≤ n * n := Nat.mul_le_mul (by omega) hones
      _ = n^2 := by ring
  exact ⟨gs, r, plan, hclear, hlen, htr, hsq⟩

end QatlibQuantumCircuits.GreedyCnot22
