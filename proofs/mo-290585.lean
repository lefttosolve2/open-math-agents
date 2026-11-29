import OMAStatements.S_mo_290585
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Real.Lemmas

/-!
Proof of MathOverflow 290585: characterizing when the sum over paths of positive diagonal
scalings of the path matrices has non-negative quadratic form for all vectors, showing this
holds if and only if each symmetrized path matrix is positive semidefinite.
-/

open Matrix Topology Filter
open OMA.S_mo_290585

private lemma dotProduct_add_conjTranspose_mulVec {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    star x ⬝ᵥ ((M + Mᴴ) *ᵥ x) = 2 * (x ⬝ᵥ (M *ᵥ x)) := by
  have h1 : x ⬝ᵥ (Mᴴ *ᵥ x) = x ⬝ᵥ (M *ᵥ x) := by
    rw [conjTranspose_eq_transpose_of_trivial, dotProduct_mulVec, vecMul_transpose,
      dotProduct_comm]
  simp only [star_trivial, add_mulVec, dotProduct_add, h1]
  ring

private lemma posSemidef_add_conjTranspose_iff {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) :
    (M + Mᴴ).PosSemidef ↔ ∀ x : Fin n → ℝ, 0 ≤ x ⬝ᵥ (M *ᵥ x) := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hH : (M + Mᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm]
  constructor
  · intro ⟨_, hpsd⟩ x
    have h := hpsd x
    rw [dotProduct_add_conjTranspose_mulVec] at h
    linarith
  · intro h
    refine ⟨hH, fun x ↦ ?_⟩
    rw [dotProduct_add_conjTranspose_mulVec]
    linarith [h x]

theorem OMA.solution : type_of% @OMA.S_mo_290585.main := by
  intro n k d U W C
  constructor
  · intro h p₀
    rw [posSemidef_add_conjTranspose_iff]
    intro x
    let D : ℝ → (j : Fin (k + 1)) → Fin (d j) → ℝ :=
      fun ε j i ↦ if i = p₀ j then 1 else ε
    let g : ℝ → ℝ :=
      fun ε ↦ ∑ p : Path d, (∏ j, D ε j (p j)) * (x ⬝ᵥ (pathMatrix U W C p *ᵥ x))
    have hg_cont : Continuous g := by
      refine continuous_finsetSum _ fun p _ ↦ Continuous.mul ?_ continuous_const
      refine continuous_finsetProd _ fun j _ ↦ ?_
      by_cases hp : p j = p₀ j
      · simp only [D, hp, ↓reduceIte]
        exact continuous_const
      · simp only [D, hp, ↓reduceIte]
        exact continuous_id
    have hg0 : g 0 = x ⬝ᵥ (pathMatrix U W C p₀ *ᵥ x) := by
      have hprod : ∀ p : Path d, (∏ j, D 0 j (p j)) = if p = p₀ then 1 else 0 := by
        intro p
        by_cases hp : p = p₀
        · subst hp
          simp [D]
        · rw [if_neg hp]
          rcases Function.ne_iff.mp hp with ⟨j, hj⟩
          exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [D, hj])
      simp [g, hprod]
    have hge : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ g ε := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      refine h (D ε) (fun j i ↦ ?_) x
      by_cases hi : i = p₀ j
      · simp [D, hi]
      · simp [D, hi, hε]
    have htend : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
      hg_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [← hg0]
    exact ge_of_tendsto htend hge
  · intro h D hD x
    refine Finset.sum_nonneg fun p _ ↦ mul_nonneg ?_ ?_
    · exact Finset.prod_nonneg fun j _ ↦ (hD j (p j)).le
    · exact (posSemidef_add_conjTranspose_iff _).mp (h p) x
