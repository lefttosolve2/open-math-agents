import OMAStatements.S_arxiv_2502_16673
import Mathlib

open OMA.S_arxiv_2502_16673

namespace OMA.P_arxiv_2502_16673
end OMA.P_arxiv_2502_16673

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2502_16673.main := by
  intro ψ γ hcont hlim hmono ζ
  set a := γ (ζ - 1) with ha
  set b := γ (ζ + 1) with hb
  have hab : a ≤ b := hmono (by linarith)
  have h1 : ∀ᶠ η in 𝓝[≠] (0 : ℝ), ψ a η < ζ :=
    (hlim (ζ - 1)).eventually (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ η in 𝓝[≠] (0 : ℝ), ζ < ψ b η :=
    (hlim (ζ + 1)).eventually (lt_mem_nhds (by linarith))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp (h1.and h2))
  let ηs : ℕ → ℝ := fun t => ε / 2 * (1 / ((t : ℝ) + 1))
  have hηpos : ∀ t, 0 < ηs t := fun t => by positivity
  have hηlt : ∀ t, ηs t < ε := by
    intro t
    have h0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have : 1 / ((t : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc ηs t ≤ ε / 2 * 1 := by
          exact mul_le_mul_of_nonneg_left this (by positivity)
      _ < ε := by linarith
  have hex : ∀ t, ∃ g ∈ Set.Icc a b, ψ g (ηs t) = ζ := by
    intro t
    have hd : dist (ηs t) 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (hηpos t)]; exact hηlt t
    obtain ⟨hA, hB⟩ := hball hd (ne_of_gt (hηpos t))
    have hc : ContinuousOn (fun g => ψ g (ηs t)) (Set.Icc a b) := by
      have : ContinuousOn (fun g : ℝ => Function.uncurry ψ (g, ηs t)) Set.univ := by
        refine hcont.comp (Continuous.continuousOn (by fun_prop)) ?_
        intro g _
        exact ⟨Set.mem_univ _, ne_of_gt (hηpos t)⟩
      exact this.mono (Set.subset_univ _)
    obtain ⟨g, hg, hgz⟩ := intermediate_value_Icc hab hc ⟨hA.le, hB.le⟩
    exact ⟨g, hg, hgz⟩
  choose γs hγs using hex
  refine ⟨γs, ηs, ⟨|a| + |b|, fun t => ?_⟩, fun t => ne_of_gt (hηpos t), ?_, fun t => (hγs t).2⟩
  · obtain ⟨hl, hu⟩ := (hγs t).1
    rw [abs_le]
    constructor
    · linarith [neg_abs_le a, abs_nonneg b]
    · linarith [le_abs_self b, abs_nonneg a]
  · have := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ε / 2)
    rw [mul_zero] at this
    exact this
