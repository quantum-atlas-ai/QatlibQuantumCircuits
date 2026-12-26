/-
Copyright (c) 2026 Qatlib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qatlib Contributors
-/

module

public import QatlibQuantumCircuits.Papers.MeasureOnly00.GatesAndByproducts
public import Qatlib.Concepts.Circuit.Measurement.ClusterPatterns.ClusterCompile.Universality

@[expose] public section

/-!
# Circuit strategy equivalence, irregular clusters, wire stretching, and cluster recycling

This module completes the circuit-level and resource-level formalization of section (d) and
the finite-cluster recycling discussion in [RaussendorfBriegel2000]:

* `cluster_strategy_equivalence`: Strategy (i) (entangle the whole network `N = N₁ ∪ N₂` at the
  beginning, then measure `N₁ \ O`) is mathematically identical to Strategy (ii) (entangle `N₁`,
  measure `N₁ \ O`, then entangle `N₂`), both for `czMatrix` and for the Ising `sourcePulse`,
  because single-qubit operators on `N₁ \ O` commute with entanglement restricted to `N₂`.
* `irregular_cluster_carving`: Given any ambient irregular cluster `(Fin M, E)` containing an
  induced copy `ι : Fin n ↪ Fin M` of a target circuit graph `(Fin n, E₀)`, measuring the
  `M - n` unused qubits in `σ_z` succeeds with probability `(1 / 2) ^ (M - n)` per outcome and
  carves out the target cluster state up to known local `σ_z` boundary unitaries while preserving
  Eq. (1) on every embedded site.
* `cluster_wire_stretch_invariance`: Bending or stretching any wire in a `ClusterNetworkGate`
  circuit by inserting `2k` `σ_x`-measured wire steps preserves legality and the exact logical
  unitary while adding `2k` wire measurements and `0` CZ gates.
* `cluster_recycling_segmented_execution`: Splitting any legal reflection circuit into
  consecutive chunks `chunks` and sequentially executing each chunk on a fresh bounded cluster
  realizes the exact full circuit channel (with arbitrary reference system `R`), with per-stage
  cluster size bounded by the chunk size and total measurements additive across chunks.

## References

* [Raussendorf and Briegel, 2000][RaussendorfBriegel2000]
-/

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

open Qatlib.Foundations.PureStateMath
open Qatlib.Foundations.PureStateMath.BornBridge
open Qatlib.Concepts.PauliClifford.ExactRank
open Qatlib.Concepts.ShadowModels.ShadowChannel
open Qatlib.Concepts.MbqcFlow.FlowDecision
open Qatlib.Concepts.GateVocabulary.LocalReflectionGates
open Qatlib.Concepts.InstrumentCore.PatternCompile
open Qatlib.Concepts.ClusterPatterns.Preentangled
open Qatlib.Concepts.ClusterPatterns.ClusterCompile
open Qatlib.Concepts.ClusterPatterns.PauliNetwork
open Qatlib.Concepts.ClusterPatterns.WireComposition

noncomputable section

namespace QatlibQuantumCircuits.MeasureOnly00

open Matrix
open scoped Classical BigOperators

/-- A single-qubit linear operator (unitary or projective measurement `|r⟩⟨r|`) acting on qubit
`v` of an `n`-qubit register and as the identity on all other qubits. -/
def singleQubitOp {n : ℕ} (v : Fin n) (A : Matrix Bool Bool ℂ) :
    Matrix (Reg n) (Reg n) ℂ :=
  Matrix.of fun x y => if ∀ w : Fin n, w ≠ v → x w = y w then A (x v) (y v) else 0

/-- Any single-qubit operator on a site `v` commutes with any diagonal matrix whose entries do
not depend on bit `v`. -/
private lemma singleQubitOp_comm_diagonal {n : ℕ} (v : Fin n) (A : Matrix Bool Bool ℂ)
    (d : Reg n → ℂ) (hd : ∀ x y : Reg n, (∀ w : Fin n, w ≠ v → x w = y w) → d x = d y) :
    singleQubitOp v A * Matrix.diagonal d = Matrix.diagonal d * singleQubitOp v A := by
  ext x y
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, singleQubitOp, Matrix.of_apply]
  by_cases h : ∀ w : Fin n, w ≠ v → x w = y w
  · rw [hd x y h, mul_comm]
  · simp [h]

/-- Disjoint edge sets have multiplicative `czMatrix`. -/
private lemma czMatrix_union {n : ℕ} {E₁ E₂ : Finset (Fin n × Fin n)} (hdisj : Disjoint E₁ E₂) :
    czMatrix (E₁ ∪ E₂) = czMatrix E₂ * czMatrix E₁ := by
  unfold czMatrix
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  rw [Finset.prod_union hdisj, mul_comm]

/-- Disjoint edge sets have multiplicative `frameMatrix`. -/
private lemma frameMatrix_union {n : ℕ} {E₁ E₂ : Finset (Fin n × Fin n)}
    (hdisj : Disjoint E₁ E₂) :
    frameMatrix (E₁ ∪ E₂) = frameMatrix E₂ * frameMatrix E₁ := by
  unfold frameMatrix
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  have hfilt : (E₁ ∪ E₂).filter (fun e => e.2 = v) =
      E₁.filter (fun e => e.2 = v) ∪ E₂.filter (fun e => e.2 = v) := Finset.filter_union _ _ _
  have hd : Disjoint (E₁.filter (fun e => e.2 = v)) (E₂.filter (fun e => e.2 = v)) :=
    Finset.disjoint_filter_filter hdisj
  have hcard : ((E₁ ∪ E₂).filter (fun e => e.2 = v)).card =
      (E₁.filter (fun e => e.2 = v)).card + (E₂.filter (fun e => e.2 = v)).card := by
    rw [hfilt, Finset.card_union_of_disjoint hd]
  have hinc : incomingOdd (E₁ ∪ E₂) v = (incomingOdd E₂ v ^^ incomingOdd E₁ v) := by
    unfold incomingOdd
    rw [hcard]
    have h1 := Nat.mod_two_eq_zero_or_one (E₁.filter (fun e => e.2 = v)).card
    have h2 := Nat.mod_two_eq_zero_or_one (E₂.filter (fun e => e.2 = v)).card
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp [Nat.add_mod, h1, h2]
  rw [hinc]
  cases incomingOdd E₂ v <;> cases incomingOdd E₁ v <;> cases x v <;> simp

/-- Disjoint edge sets have multiplicative `sourcePulse`. -/
private lemma sourcePulse_union {n : ℕ} {E₁ E₂ : Finset (Fin n × Fin n)} (hdisj : Disjoint E₁ E₂) :
    sourcePulse (E₁ ∪ E₂) = sourcePulse E₂ * sourcePulse E₁ := by
  rw [sourcePulse_eq_frame_cz, sourcePulse_eq_frame_cz, sourcePulse_eq_frame_cz,
    frameMatrix_union hdisj, czMatrix_union hdisj]
  have hcomm : frameMatrix E₁ * czMatrix E₂ = czMatrix E₂ * frameMatrix E₁ := by
    unfold frameMatrix czMatrix
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; funext x; ring
  calc
    frameMatrix E₂ * frameMatrix E₁ * (czMatrix E₂ * czMatrix E₁)
      = frameMatrix E₂ * (frameMatrix E₁ * czMatrix E₂) * czMatrix E₁ := by
          simp only [Matrix.mul_assoc]
    _ = frameMatrix E₂ * (czMatrix E₂ * frameMatrix E₁) * czMatrix E₁ := by rw [hcomm]
    _ = frameMatrix E₂ * czMatrix E₂ * (frameMatrix E₁ * czMatrix E₁) := by
          simp only [Matrix.mul_assoc]

/-- Equivalence of Strategy (i) and Strategy (ii) from section (d): for any network
`N = N₁ ∪ N₂` with overlap `O = N₁ ∩ N₂`, disjoint edge sets `E₁` (on `N₁`) and `E₂` (on `N₂`),
and any sequence of single-qubit measurement operators `ops` acting only on `N₁ \ O`, entangling
the entire network `E₁ ∪ E₂` first and then measuring `N₁ \ O` produces the exact same operator
as entangling `E₁`, measuring `N₁ \ O`, and then entangling `E₂`, both for `czMatrix` and for
`sourcePulse`; see [RaussendorfBriegel2000], section (d). -/
theorem cluster_strategy_equivalence {n : ℕ} (N₁ N₂ : Finset (Fin n))
    (E₁ E₂ : Finset (Fin n × Fin n)) (hdisj : Disjoint E₁ E₂)
    (hE₂ : ∀ e ∈ E₂, e.1 ∈ N₂ ∧ e.2 ∈ N₂)
    (ops : List (Fin n × Matrix Bool Bool ℂ))
    (hops : ∀ p ∈ ops, p.1 ∈ N₁ \ (N₁ ∩ N₂)) :
    let M : Matrix (Reg n) (Reg n) ℂ := (ops.map fun p => singleQubitOp p.1 p.2).prod
    M * czMatrix (E₁ ∪ E₂) = czMatrix E₂ * M * czMatrix E₁ ∧
    M * sourcePulse (E₁ ∪ E₂) = sourcePulse E₂ * M * sourcePulse E₁ := by
  intro M
  have hv_not_N₂ : ∀ p ∈ ops, p.1 ∉ N₂ := by
    intro p hp
    have hmem := hops p hp
    simp only [Finset.mem_sdiff, Finset.mem_inter] at hmem
    exact fun h2 => hmem.2 ⟨hmem.1, h2⟩
  have hcomm_cz : ∀ p ∈ ops, singleQubitOp p.1 p.2 * czMatrix E₂ =
      czMatrix E₂ * singleQubitOp p.1 p.2 := by
    intro p hp
    apply singleQubitOp_comm_diagonal
    intro x y hxy
    apply Finset.prod_congr rfl
    intro e he
    have h1 : e.1 ≠ p.1 := fun h => hv_not_N₂ p hp (h ▸ (hE₂ e he).1)
    have h2 : e.2 ≠ p.1 := fun h => hv_not_N₂ p hp (h ▸ (hE₂ e he).2)
    rw [hxy e.1 h1, hxy e.2 h2]
  have hcomm_src : ∀ p ∈ ops, singleQubitOp p.1 p.2 * sourcePulse E₂ =
      sourcePulse E₂ * singleQubitOp p.1 p.2 := by
    intro p hp
    rw [sourcePulse_eq_frame_cz]
    have hcomm_frame : singleQubitOp p.1 p.2 * frameMatrix E₂ =
        frameMatrix E₂ * singleQubitOp p.1 p.2 := by
      apply singleQubitOp_comm_diagonal
      intro x y hxy
      apply Finset.prod_congr rfl
      intro v _
      by_cases hv : v = p.1
      · subst hv
        have hempty : E₂.filter (fun e => e.2 = p.1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro e he h2
          exact hv_not_N₂ p hp (h2 ▸ (hE₂ e he).2)
        have hinc : incomingOdd E₂ p.1 = false := by
          unfold incomingOdd; rw [hempty]; simp
        simp [hinc]
      · rw [hxy v hv]
    calc
      singleQubitOp p.1 p.2 * (frameMatrix E₂ * czMatrix E₂)
        = (singleQubitOp p.1 p.2 * frameMatrix E₂) * czMatrix E₂ := by rw [Matrix.mul_assoc]
      _ = frameMatrix E₂ * (singleQubitOp p.1 p.2 * czMatrix E₂) := by
            rw [hcomm_frame, Matrix.mul_assoc]
      _ = frameMatrix E₂ * czMatrix E₂ * singleQubitOp p.1 p.2 := by
            rw [hcomm_cz p hp, Matrix.mul_assoc]
  have hprod_comm : ∀ (D : Matrix (Reg n) (Reg n) ℂ) (l : List (Fin n × Matrix Bool Bool ℂ)),
      (∀ p ∈ l, singleQubitOp p.1 p.2 * D = D * singleQubitOp p.1 p.2) →
      (l.map fun p => singleQubitOp p.1 p.2).prod * D =
        D * (l.map fun p => singleQubitOp p.1 p.2).prod := by
    intro D l hl
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.prod_cons]
      have h1 := hl p List.mem_cons_self
      have h2 := ih (fun q hq => hl q (List.mem_cons_of_mem p hq))
      calc
        singleQubitOp p.1 p.2 * (ps.map fun q => singleQubitOp q.1 q.2).prod * D
          = singleQubitOp p.1 p.2 * ((ps.map fun q => singleQubitOp q.1 q.2).prod * D) := by
              rw [Matrix.mul_assoc]
        _ = singleQubitOp p.1 p.2 * (D * (ps.map fun q => singleQubitOp q.1 q.2).prod) := by
              rw [h2]
        _ = (singleQubitOp p.1 p.2 * D) * (ps.map fun q => singleQubitOp q.1 q.2).prod := by
              rw [Matrix.mul_assoc]
        _ = D * (singleQubitOp p.1 p.2 * (ps.map fun q => singleQubitOp q.1 q.2).prod) := by
              rw [h1, Matrix.mul_assoc]
  constructor
  · rw [czMatrix_union hdisj, ← Matrix.mul_assoc, hprod_comm (czMatrix E₂) ops hcomm_cz]
  · rw [sourcePulse_union hdisj, ← Matrix.mul_assoc, hprod_comm (sourcePulse E₂) ops hcomm_src]

/-- Irregular-cluster carving: given any ambient irregular cluster `(Fin M, E)` and any
injective graph embedding `ι : Fin n → Fin M` whose image `N = range ι` induces a target circuit
graph `(Fin n, E₀)`, measuring the `M - n` unused qubits in `σ_z` with arbitrary outcomes `μ`:
1. requires `M - n` single-qubit `σ_z` measurements and occurs with exact probability
   `(1 / 2) ^ (M - n)`;
2. factors the post-measurement amplitudes on the `μ`-fiber into the global sign `exteriorPhase`,
   the local `σ_z` boundary unitary `boundaryZPhase`, and `((√2)⁻¹)^(M - n) * czResource E₀ (x ∘ ι)`;
3. preserves the Eq. (1) stabilizer equations on every embedded site `ι u` with signs
   `zRemovalSign`;
see [RaussendorfBriegel2000], section (d) (irregular clusters). -/
theorem irregular_cluster_carving {M n : ℕ} (E : Finset (Fin M × Fin M))
    (hE : ∀ e ∈ E, e.1 < e.2) (E₀ : Finset (Fin n × Fin n))
    (hE₀ : ∀ e ∈ E₀, e.1 < e.2) (ι : Fin n → Fin M) (hinj : Function.Injective ι)
    (hinduced : ∀ u v : Fin n, graphAdj E (ι u) (ι v) ↔ graphAdj E₀ u v) (μ : Reg M) :
    let N : Finset (Fin M) := Finset.univ.image ι
    (Finset.univ \ N).card = M - n ∧
    (∑ x : Reg M, ‖zProjState N μ (czResource E) x‖ ^ 2) = (1 / 2 : ℝ) ^ (M - n) ∧
    (∀ x : Reg M, (∀ v : Fin M, v ∉ N → x v = μ v) →
      zProjState N μ (czResource E) x =
        exteriorPhase E N μ * boundaryZPhase E N μ x *
          ((Real.sqrt 2 : ℂ)⁻¹) ^ (M - n) * czResource E₀ (fun u => x (ι u))) ∧
    ∀ u : Fin n,
      ApplyGate (stabilizer (inducedEdges E N) (ι u)) (zProjState N μ (czResource E)) =
        zRemovalSign E N μ (ι u) • zProjState N μ (czResource E) := by
  intro N
  have hNcard : N.card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hle : n ≤ M := by
    have := Finset.card_le_univ N
    simpa [hNcard, Fintype.card_fin] using this
  have hrem_card : (Finset.univ \ N).card = M - n := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hNcard]
  obtain ⟨hprob, _, _, _, _, hstab⟩ := cluster_z_measurement_removal M E hE N μ
  rw [hNcard] at hprob
  have hcz_iso : ∀ x : Reg M, czPhase (inducedEdges E N) x = czPhase E₀ (fun u => x (ι u)) := by
    intro x
    let mapEdge : Fin n × Fin n → Fin M × Fin M := fun e =>
      if (ι e.1, ι e.2) ∈ E then (ι e.1, ι e.2) else (ι e.2, ι e.1)
    unfold czPhase
    symm
    refine Finset.prod_bij (fun e _ => mapEdge e) ?_ ?_ ?_ ?_
    · intro e he
      have hadj : graphAdj E (ι e.1) (ι e.2) := (hinduced e.1 e.2).mpr (Or.inl he)
      have h1 : ι e.1 ∈ N := Finset.mem_image_of_mem ι (Finset.mem_univ _)
      have h2 : ι e.2 ∈ N := Finset.mem_image_of_mem ι (Finset.mem_univ _)
      by_cases hdir : (ι e.1, ι e.2) ∈ E
      · simp [mapEdge, inducedEdges, hdir, h1, h2]
      · have hrev := hadj.resolve_left hdir
        simp [mapEdge, inducedEdges, hdir, hrev, h1, h2]
    · intro e₁ he₁ e₂ he₂ heq
      have hord1 := hE₀ e₁ he₁
      have hord2 := hE₀ e₂ he₂
      have hcase : (ι e₁.1 = ι e₂.1 ∧ ι e₁.2 = ι e₂.2) ∨ (ι e₁.1 = ι e₂.2 ∧ ι e₁.2 = ι e₂.1) := by
        unfold mapEdge at heq
        split_ifs at heq
        · exact Or.inl (Prod.mk.inj heq)
        · exact Or.inr (Prod.mk.inj heq)
        · exact Or.inr ⟨(Prod.mk.inj heq).2, (Prod.mk.inj heq).1⟩
        · exact Or.inl ⟨(Prod.mk.inj heq).2, (Prod.mk.inj heq).1⟩
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext (hinj h1) (hinj h2)
      · have he1 : e₁.1 = e₂.2 := hinj h1
        have he2 : e₁.2 = e₂.1 := hinj h2
        omega
    · intro e he
      simp only [inducedEdges, Finset.mem_filter, N, Finset.mem_image, Finset.mem_univ,
        true_and] at he
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := he.2
      have hadj0 : graphAdj E₀ u v := (hinduced u v).mp (by rw [hu, hv]; exact Or.inl he.1)
      rcases hadj0 with huv | hvu
      · refine ⟨(u, v), huv, ?_⟩
        dsimp only [mapEdge]
        rw [hu, hv]
        simp [he.1]
      · refine ⟨(v, u), hvu, ?_⟩
        have hnot : (e.2, e.1) ∉ E := fun hbad =>
          lt_asymm (hE e he.1) (hE _ hbad)
        dsimp only [mapEdge]
        rw [hu, hv]
        simp [hnot]
    · intro e _
      unfold mapEdge
      split_ifs
      · rfl
      · simp [Bool.and_comm]
  have hunif_ratio : ∀ (x : Reg M),
      Uniform (Reg M) x = ((Real.sqrt 2 : ℂ)⁻¹) ^ (M - n) * Uniform (Reg n) (fun u => x (ι u)) := by
    intro x
    have hpow : ∀ k : ℕ, Real.sqrt (2 ^ k) = (Real.sqrt 2) ^ k := by
      intro k
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      have : ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) = ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
      exact this
    simp only [Uniform, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    push_cast
    rw [hpow M, hpow n, Complex.ofReal_pow, Complex.ofReal_pow, ← inv_pow, ← inv_pow,
      ← pow_add, Nat.sub_add_cancel hle]
  refine ⟨hrem_card, hprob, ?_, ?_⟩
  · intro x hx
    rw [zProjState, ite_eq_left hx, czResource_apply_eq, czPhase_split E N μ x hx, hcz_iso x,
      hunif_ratio x, czResource_apply_eq]
    ring
  · intro u
    exact hstab (ι u) (Finset.mem_image_of_mem ι (Finset.mem_univ u))

/-- Stretching a logical wire `w` by `2 * k` `σ_x`-measured steps (bending/stretching around
missing sites in an irregular cluster). -/
def wireStretchSteps {n : ℕ} (w : Fin n) (k : ℕ) : List (ClusterNetworkGate n) :=
  List.replicate (2 * k) (Sum.inl (w, (1 : ℂ)))

/-- Inserting `2 * k` `σ_x`-measured wire steps on any logical wire `w` between two circuit
segments `gs₁` and `gs₂` preserves network legality and the exact logical unitary while adding
exactly `2 * k` wire measurements (`0` CZ gates); see [RaussendorfBriegel2000], section (d). -/
theorem cluster_wire_stretch_invariance {n : ℕ} (w : Fin n) (k : ℕ)
    (gs₁ gs₂ : List (ClusterNetworkGate n))
    (h1 : networkLegal gs₁) (h2 : networkLegal gs₂) :
    networkLegal (gs₁ ++ wireStretchSteps w k ++ gs₂) ∧
    networkLogicalMatrix (gs₁ ++ wireStretchSteps w k ++ gs₂) =
      networkLogicalMatrix (gs₁ ++ gs₂) ∧
    (networkCounts (gs₁ ++ wireStretchSteps w k ++ gs₂)).1 =
      (networkCounts (gs₁ ++ gs₂)).1 + 2 * k ∧
    (networkCounts (gs₁ ++ wireStretchSteps w k ++ gs₂)).2 =
      (networkCounts (gs₁ ++ gs₂)).2 := by
  have hstretch_legal : networkLegal (wireStretchSteps w k) := by
    intro g hg
    simp only [wireStretchSteps, List.mem_replicate] at hg
    rw [hg.2]
    exact norm_one
  have hrep_mat : ∀ m : ℕ,
      networkLogicalMatrix (List.replicate m (Sum.inl (w, (1 : ℂ)) : ClusterNetworkGate n)) =
        (networkWireGate w (1 : ℂ)) ^ m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ]
      change networkLogicalMatrix (List.replicate m _) * networkWireGate w 1 = _
      rw [ih, pow_succ]
  have hwire_sq : (networkWireGate w (1 : ℂ)) ^ 2 = 1 := by
    rw [pow_two]
    simp only [networkWireGate]
    have hJ1 : clusterJ (1 : ℂ) * clusterJ (1 : ℂ) = 1 := by
      have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have h12 : (2 : ℂ)⁻¹ + (2 : ℂ)⁻¹ = 1 := by norm_num
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, clusterJ_entry, hsq, h12]
    rw [tensorPauliWireGate_mul, hJ1]
    rw [tensorPauliWireGate]
    have hfac : (fun j : Fin n => if j = w then (1 : Operator 2) else 1) =
        (fun _ => (1 : Operator 2)) := by
      funext j; by_cases h : j = w <;> simp [h]
    rw [hfac, tensorPauliProduct_one]
  have hstretch_mat : networkLogicalMatrix (wireStretchSteps w k) = 1 := by
    unfold wireStretchSteps
    rw [hrep_mat (2 * k), pow_mul, hwire_sq, one_pow]
  have hstretch_counts : networkCounts (wireStretchSteps w k) = (2 * k, 0) := by
    unfold wireStretchSteps
    have hgen : ∀ m : ℕ,
        networkCounts (List.replicate m (Sum.inl (w, (1 : ℂ)) : ClusterNetworkGate n)) = (m, 0) := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [List.replicate_succ]
        simp only [networkCounts, ih]
    exact hgen (2 * k)
  refine ⟨networkLegal_append (gs₁ ++ wireStretchSteps w k) gs₂
      (networkLegal_append gs₁ (wireStretchSteps w k) h1 hstretch_legal) h2, ?_, ?_, ?_⟩
  · rw [networkLogicalMatrix_append, networkLogicalMatrix_append, networkLogicalMatrix_append,
      hstretch_mat, Matrix.one_mul]
  · simp only [networkCounts_append, hstretch_counts]
    omega
  · simp only [networkCounts_append, hstretch_counts]
    omega

/-- The reference-extended quantum channel realized by one recycled cluster stage compiling a
circuit chunk `c`. -/
def mbqcStageChannel {n R : ℕ} (c : List (ReflectionGate n))
    (X : Matrix (Fin (2 ^ n) × Fin R) (Fin (2 ^ n) × Fin R) ℂ) :
    Matrix (Fin (2 ^ n) × Fin R) (Fin (2 ^ n) × Fin R) ℂ :=
  ∑ h : GraphHistory (mbqcGraphWord c), graphActualReference true (mbqcGraphWord c) h R X

/-- Sequential cluster recycling: splitting any legal circuit into consecutive chunks `chunks`
and executing each chunk on a freshly entangled cluster of `n + (mbqcCompiledWord c).length`
qubits (carrying the `n`-qubit intermediate state across stages) implements the exact full
circuit unitary channel `mbqcLogicalMatrix chunks.flatten` on arbitrary inputs and reference
systems `R`, with total measurement count equal to the sum of stage measurement counts and
each stage using only its local cluster size; see [RaussendorfBriegel2000], p. 3 (recycling). -/
theorem cluster_recycling_segmented_execution {n R : ℕ}
    (chunks : List (List (ReflectionGate n)))
    (hlegal : ∀ c ∈ chunks, reflectionLegal c) (B : ℕ)
    (hbound : ∀ c ∈ chunks, n + (mbqcCompiledWord c).length ≤ B)
    (X : Matrix (Fin (2 ^ n) × Fin R) (Fin (2 ^ n) × Fin R) ℂ) :
    reflectionLegal chunks.flatten ∧
    chunks.foldl (fun Y c => mbqcStageChannel c Y) X =
      TensorGate (mbqcLogicalMatrix chunks.flatten) (1 : Operator R) * X *
        (TensorGate (mbqcLogicalMatrix chunks.flatten) (1 : Operator R))ᴴ ∧
    (chunks.map fun c => graphWireCount (mbqcGraphWord c)).sum =
      graphWireCount (mbqcGraphWord chunks.flatten) ∧
    ∀ c ∈ chunks, n + (mbqcCompiledWord c).length ≤ B := by
  have hstage : ∀ (c : List (ReflectionGate n)), reflectionLegal c →
      ∀ (Y : Matrix (Fin (2 ^ n) × Fin R) (Fin (2 ^ n) × Fin R) ℂ),
        mbqcStageChannel c Y =
          TensorGate (mbqcLogicalMatrix c) (1 : Operator R) * Y *
            (TensorGate (mbqcLogicalMatrix c) (1 : Operator R))ᴴ := by
    intro c hc Y
    obtain ⟨hlegG, hmatG, href⟩ := universality_per_circuit n c hc
    have hcard : Fintype.card (GraphHistory (mbqcGraphWord c)) =
        2 ^ graphWireCount (mbqcGraphWord c) :=
      (preentangled_graph_actual_layout_and_history n _ (mbqcGraphWord c) hlegG).2.2.2.2.2
    have hwc : graphWireCount (mbqcGraphWord c) =
        4 * (mbqcLocalCounts c).1 + 2 * (mbqcLocalCounts c).2 := by
      change (networkCounts (List.ofFn (mbqcGraphWord c))).1 = _
      have hof : List.ofFn (mbqcGraphWord c) = mbqcCompiledWord c := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2; simp [mbqcGraphWord]
      rw [hof]
      have hcnt : ∀ gs : List (ReflectionGate n),
          (networkCounts (mbqcCompiledWord gs)).1 =
            4 * (mbqcLocalCounts gs).1 + 2 * (mbqcLocalCounts gs).2 := by
        intro gs
        induction gs with
        | nil => rfl
        | cons g gs ih =>
          rcases g with ⟨q, U⟩ | ⟨q, r⟩
          · rw [mbqcCompiledWord, List.flatMap_cons, networkCounts_append, ← mbqcCompiledWord,
              mbqcLocalCounts, ih]
            have h1 : (networkCounts (mbqcLocalExpansion (Sum.inl (q, U)))).1 = 4 := by
              simp [mbqcLocalExpansion, mbqcQubitWord, clusterEulerWord, networkCounts]
            rw [h1]; omega
          · rw [mbqcCompiledWord, List.flatMap_cons, networkCounts_append, ← mbqcCompiledWord,
              mbqcLocalCounts, ih]
            have h2 : (networkCounts (mbqcLocalExpansion (Sum.inr (q, r)))).1 = 2 := by
              simp [mbqcLocalExpansion, networkCounts]
            rw [h2]; omega
      exact hcnt c
    unfold mbqcStageChannel
    simp_rw [href R _ Y]
    rw [Finset.sum_const, Finset.card_univ, hcard, hwc, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    have h1 : ((2 ^ (4 * (mbqcLocalCounts c).1 + 2 * (mbqcLocalCounts c).2) : ℕ) : ℂ) *
        (1 / 2 : ℂ) ^ (4 * (mbqcLocalCounts c).1 + 2 * (mbqcLocalCounts c).2) = 1 := by
      push_cast
      rw [← mul_pow]
      norm_num
    rw [h1, one_smul]
  have hflat_legal : reflectionLegal chunks.flatten := by
    induction chunks with
    | nil => intro g hg; simp at hg
    | cons c cs ih =>
      simp only [List.flatten_cons]
      intro g hg
      rw [List.mem_append] at hg
      rcases hg with hg | hg
      · exact hlegal c List.mem_cons_self g hg
      · exact ih (fun d hd => hlegal d (List.mem_cons_of_mem c hd))
          (fun d hd => hbound d (List.mem_cons_of_mem c hd)) g hg
  have hrel_one : relabelGate (bitVecEquiv n) (1 : Matrix (Reg n) (Reg n) ℂ) = 1 := by
    ext a b; simp [relabelGate, Matrix.one_apply]
  have hrel_mul : ∀ A B : Matrix (Reg n) (Reg n) ℂ,
      relabelGate (bitVecEquiv n) (A * B) =
        relabelGate (bitVecEquiv n) A * relabelGate (bitVecEquiv n) B := by
    intro A B; ext a b
    simp only [relabelGate, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply]
    exact (Equiv.sum_comp (bitVecEquiv n).symm _).symm
  have hfold : ∀ (cs : List (List (ReflectionGate n))),
      (∀ c ∈ cs, reflectionLegal c) →
      ∀ (Y : Matrix (Fin (2 ^ n) × Fin R) (Fin (2 ^ n) × Fin R) ℂ),
        cs.foldl (fun Z c => mbqcStageChannel c Z) Y =
          TensorGate (mbqcLogicalMatrix cs.flatten) (1 : Operator R) * Y *
            (TensorGate (mbqcLogicalMatrix cs.flatten) (1 : Operator R))ᴴ := by
    intro cs
    induction cs with
    | nil =>
      intro _ Y
      simp [mbqcLogicalMatrix, reflectionProgramMatrix, hrel_one, tensorGate_one]
    | cons c cs ih =>
      intro hcs Y
      simp only [List.foldl_cons, List.flatten_cons]
      rw [ih (fun d hd => hcs d (List.mem_cons_of_mem c hd)),
        hstage c (hcs c List.mem_cons_self) Y]
      have hmat_app : mbqcLogicalMatrix (c ++ cs.flatten) =
          mbqcLogicalMatrix cs.flatten * mbqcLogicalMatrix c := by
        unfold mbqcLogicalMatrix
        rw [reflectionProgramMatrix_append, hrel_mul]
      rw [hmat_app]
      have ht_mul : TensorGate (mbqcLogicalMatrix cs.flatten * mbqcLogicalMatrix c)
          (1 : Operator R) =
          TensorGate (mbqcLogicalMatrix cs.flatten) (1 : Operator R) *
            TensorGate (mbqcLogicalMatrix c) (1 : Operator R) := by
        simp only [TensorGate, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
      rw [ht_mul, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
  have hmeas_sum : ∀ (cs : List (List (ReflectionGate n))),
      (cs.map fun c => graphWireCount (mbqcGraphWord c)).sum =
        graphWireCount (mbqcGraphWord cs.flatten) := by
    have hof : ∀ gs : List (ReflectionGate n),
        graphWireCount (mbqcGraphWord gs) = (networkCounts (mbqcCompiledWord gs)).1 := by
      intro gs
      change (networkCounts (List.ofFn (mbqcGraphWord gs))).1 = _
      congr 1; congr 1
      apply List.ext_getElem
      · simp
      · intro i h1 h2; simp [mbqcGraphWord]
    intro cs
    induction cs with
    | nil =>
      simp [hof, mbqcCompiledWord, networkCounts]
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, ih]
      simp only [hof, mbqcCompiledWord, List.flatMap_append, networkCounts_append]
  exact ⟨hflat_legal, hfold chunks hlegal X, hmeas_sum chunks, hbound⟩

end QatlibQuantumCircuits.MeasureOnly00
