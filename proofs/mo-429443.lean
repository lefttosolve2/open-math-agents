import OMAStatements.S_mo_429443
import Mathlib

/-!
# Proof of MathOverflow 429443 (Exponential uniformity on ℝ)

Proves `OMA.S_mo_429443.main`: pulling back the standard uniformity on `ℝ` along
`Real.exp` yields the same topology (`IsInducing.induced` from `Real.isOpenEmbedding_exp`)
but a strictly distinct uniformity (since `Real.exp` is not uniformly continuous).
-/

namespace OMA.P_mo_429443

open scoped Uniformity

private lemma main_proof :
    let ordinary : UniformSpace ℝ := inferInstance
    let exponential := UniformSpace.comap Real.exp ordinary
    exponential.toTopologicalSpace = ordinary.toTopologicalSpace ∧
      exponential ≠ ordinary := by
  dsimp only
  refine ⟨?_, ?_⟩
  · change TopologicalSpace.induced Real.exp (inferInstance : TopologicalSpace ℝ) =
      (inferInstance : TopologicalSpace ℝ)
    ext s
    rw [isOpen_induced_iff]
    constructor
    · rintro ⟨U, hU, rfl⟩
      exact hU.preimage Real.continuous_exp
    · intro hs
      exact ⟨Real.exp '' s, Real.isOpenEmbedding_exp.isOpenMap s hs,
        Real.exp_injective.preimage_image s⟩
  · intro heq
    have h𝓤 : Filter.comap (Prod.map Real.exp Real.exp) (𝓤 ℝ) = 𝓤 ℝ := by
      have h := congrArg (@uniformity ℝ) heq
      rwa [@uniformity_comap ℝ ℝ inferInstance Real.exp] at h
    have hexp_uc : UniformContinuous Real.exp := by
      change Filter.Tendsto (Prod.map Real.exp Real.exp) (𝓤 ℝ) (𝓤 ℝ)
      have ht : Filter.Tendsto (Prod.map Real.exp Real.exp)
          (Filter.comap (Prod.map Real.exp Real.exp) (𝓤 ℝ)) (𝓤 ℝ) := Filter.tendsto_comap
      rwa [h𝓤] at ht
    rcases Metric.uniformContinuous_iff.1 hexp_uc 1 (by norm_num) with ⟨δ, hδ_pos, hδ⟩
    let d := min δ 1 / 2
    have hd_pos : 0 < d := by positivity
    have hd_lt : d < δ := by
      have : min δ 1 ≤ δ := min_le_left _ _
      dsimp [d]
      linarith
    have hexp_d : 1 < Real.exp d := Real.one_lt_exp_iff.2 hd_pos
    have hc_pos : 0 < Real.exp d - 1 := sub_pos.2 hexp_d
    obtain ⟨n : ℕ, hn⟩ := exists_nat_gt (1 / (Real.exp d - 1))
    have hexp_n : (n : ℝ) ≤ Real.exp (n : ℝ) := by
      have := Real.add_one_le_exp (n : ℝ)
      linarith
    have hdist : dist ((n : ℝ) + d) (n : ℝ) < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd_pos]
      exact hd_lt
    have hlt := hδ hdist
    rw [Real.dist_eq, Real.exp_add, show Real.exp (n : ℝ) * Real.exp d - Real.exp (n : ℝ) =
      Real.exp (n : ℝ) * (Real.exp d - 1) by ring, abs_of_nonneg (by positivity)] at hlt
    have h1 : 1 < (n : ℝ) * (Real.exp d - 1) := (div_lt_iff₀ hc_pos).1 hn
    have h2 : (n : ℝ) * (Real.exp d - 1) ≤ Real.exp (n : ℝ) * (Real.exp d - 1) := by gcongr
    linarith

end OMA.P_mo_429443

/-- Affirmative proof of `OMA.S_mo_429443.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_429443.main := OMA.P_mo_429443.main_proof
