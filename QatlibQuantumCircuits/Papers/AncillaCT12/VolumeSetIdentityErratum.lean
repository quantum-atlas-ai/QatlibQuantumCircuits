module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Erratum e002: Printed Set Identity in Lemma 1 Volume Argument

Kliuchnikov, Maslov, and Mosca, arXiv:1212.0822v2, §3 (p. 4).
-/

@[expose] public section

section E002

/-!
# Printed set identity in the volume argument of Lemma 1

Kliuchnikov, Maslov and Mosca, arXiv:1212.0822v2, §3, p. 4 (erratum obligation e002).
The identity printed right after "The distance ρ is unitarily invariant" is kept exactly
as written: `{V | ρ(U₀, V) < ε} = {V | ρ(V_min† U₀, V) < ε}`.
-/


namespace QatlibQuantumCircuits.AncillaCT12.E002

open scoped Matrix.Norms.Frobenius

/-- The ancilla-`|0⟩` block `U₀` of p. 4: for a unitary `U` on `m` ancillary qubits followed
by `n` system qubits (the ordering of `U(|0⟩ ⊗ |φ⟩)` in the definition of `M_V`),
`U₀ i j = U (0, i) (0, j)`. -/
def compression (m n : ℕ)
    (U : Matrix (Fin (2^m) × Fin (2^n)) (Fin (2^m) × Fin (2^n)) ℂ) :
    Matrix (Fin (2^n)) (Fin (2^n)) ℂ :=
  fun i j => U (0, i) (0, j)

/-- Erratum obligation e002, p. 4, the step of the proof of Lemma 1 that follows
"The distance ρ is unitarily invariant". With `ρ` the distance induced by the Frobenius norm
(`dist` under `Matrix.Norms.Frobenius`), `V` ranging over the unitary group `U(2ⁿ)`,
`U₀ = compression m n U` the ancilla-`|0⟩` block of a unitary `U`, and `V_min` a unitary
closest to `U₀`, the paper prints, in the case `ρ(U₀, V_min) < ε`,
`{V | ρ(U₀, V) < ε} = {V | ρ(V_min† U₀, V) < ε}`. -/
def Candidate : Prop :=
  ∀ (m n : ℕ)
    (U : Matrix (Fin (2^m) × Fin (2^n)) (Fin (2^m) × Fin (2^n)) ℂ),
    U ∈ Matrix.unitaryGroup (Fin (2^m) × Fin (2^n)) ℂ →
    ∀ Vmin : Matrix.unitaryGroup (Fin (2^n)) ℂ,
      (∀ W : Matrix.unitaryGroup (Fin (2^n)) ℂ,
        dist (compression m n U) ↑Vmin ≤ dist (compression m n U) ↑W) →
      ∀ ε : ℝ, dist (compression m n U) ↑Vmin < ε →
      {V : Matrix.unitaryGroup (Fin (2^n)) ℂ | dist (compression m n U) ↑V < ε}
        = {V : Matrix.unitaryGroup (Fin (2^n)) ℂ |
            dist (star (Vmin : Matrix (Fin (2^n)) (Fin (2^n)) ℂ) * compression m n U) ↑V < ε}

end QatlibQuantumCircuits.AncillaCT12.E002

open scoped Matrix.Norms.Frobenius
open QatlibQuantumCircuits.AncillaCT12.E002

/-- Confirmed erratum e002 (§3, p. 4): refutes the printed set equality {V | ρ(U₀, V) < ε} = {V | ρ(V_min† U₀, V) < ε} (unitary invariance requires V_min† V on the right-hand side; only Haar measures agree). -/
theorem QatlibQuantumCircuits.AncillaCT12.volume_lemma_set_identity_counterexample : ¬ QatlibQuantumCircuits.AncillaCT12.E002.Candidate := by
  intro h
  let U : Matrix (Fin (2^0) × Fin (2^1)) (Fin (2^0) × Fin (2^1)) ℂ :=
    (-1 : ℂ) • 1
  have hU : U ∈ Matrix.unitaryGroup (Fin (2^0) × Fin (2^1)) ℂ := by
    dsimp [U]
    rw [Matrix.mem_unitaryGroup_iff]
    simp
  have hcomp : compression 0 1 U =
      (-1 : ℂ) • (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ) := by
    dsimp [U]
    ext i j
    simp [compression, Matrix.one_apply, Prod.ext_iff]
  let A : Matrix.unitaryGroup (Fin (2^1)) ℂ :=
    ⟨(-1 : ℂ) • 1, by rw [Matrix.mem_unitaryGroup_iff]; simp⟩
  have hd : 0 < dist ((-1 : ℂ) • (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ))
      (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ) := by
    apply dist_pos.mpr
    intro heq
    have h00 := congrFun (congrFun heq 0) 0
    norm_num at h00
  have hmin : ∀ W : Matrix.unitaryGroup (Fin (2^1)) ℂ,
      dist (compression 0 1 U) ↑A ≤ dist (compression 0 1 U) ↑W := by
    intro W
    rw [hcomp]
    dsimp [A]
    simp only [dist_self]
    exact dist_nonneg
  have hEq := h 0 1 U hU A hmin
    (dist ((-1 : ℂ) • (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ))
      (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ)) (by
        rw [hcomp]
        dsimp [A]
        simpa using hd)
  have hmemright : (⟨(1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ),
      by rw [Matrix.mem_unitaryGroup_iff]; simp⟩ :
        Matrix.unitaryGroup (Fin (2^1)) ℂ) ∈
      {V : Matrix.unitaryGroup (Fin (2^1)) ℂ |
        dist (star (A : Matrix (Fin (2^1)) (Fin (2^1)) ℂ) * compression 0 1 U) ↑V <
          dist ((-1 : ℂ) • (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ))
            (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ)} := by
    simp only [Set.mem_ofPred_eq]
    rw [hcomp]
    dsimp [A]
    simpa using hd
  have hmemleft : (⟨(1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ),
      by rw [Matrix.mem_unitaryGroup_iff]; simp⟩ :
        Matrix.unitaryGroup (Fin (2^1)) ℂ) ∈
      {V : Matrix.unitaryGroup (Fin (2^1)) ℂ |
        dist (compression 0 1 U) ↑V <
          dist ((-1 : ℂ) • (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ))
            (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ)} := by
    rw [hEq]
    exact hmemright
  have hbad : dist ((-1 : ℂ) • (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ))
      (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ) <
      dist ((-1 : ℂ) • (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ))
        (1 : Matrix (Fin (2^1)) (Fin (2^1)) ℂ) := by
    simp only [Set.mem_ofPred_eq, hcomp] at hmemleft
    exact hmemleft
  exact lt_irrefl _ hbad

end E002
