import OMAStatements.S_arxiv_2610_33897

open Filter MeasureTheory
open scoped ENNReal Topology
open OMA.S_arxiv_2610_33897
namespace D7Occupation

lemma almost_sure_lower {α : Type*} [MeasurableSpace α]
    (ν : ℕ → ProbabilityMeasure α) (F : ℕ → α → ℝ≥0∞) (L : ℝ≥0∞)
    (h : ∀ ε : ℝ≥0∞, 0 < ε →
      Tendsto (fun K : ℕ => ⨆ m, (ν m : Measure α)
        {ξ | ∃ k ≥ K, F k ξ < L - ε}) atTop (𝓝 0)) :
    ∀ᵐ ξ ∂(ν 0 : Measure α), L ≤ liminf (fun k => F k ξ) atTop := by
  have hgood (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∀ᵐ ξ ∂(ν 0 : Measure α), ∀ᶠ k in atTop, L - ε ≤ F k ξ := by
    apply ae_iff.mpr
    have hb (K : ℕ) : (ν 0 : Measure α)
        {ξ | ¬ ∀ᶠ k in atTop, L - ε ≤ F k ξ} ≤
        ⨆ m, (ν m : Measure α) {ξ | ∃ k ≥ K, F k ξ < L - ε} := by
      have hs : {ξ | ¬ ∀ᶠ k in atTop, L - ε ≤ F k ξ} ⊆
          {ξ | ∃ k ≥ K, F k ξ < L - ε} := by
        intro ξ hξ
        by_contra hn
        apply hξ
        refine eventually_atTop.2 ⟨K, ?_⟩
        intro k hk
        exact le_of_not_gt (fun hlt => hn ⟨k, hk, hlt⟩)
      exact (measure_mono hs).trans (le_iSup (fun m =>
        (ν m : Measure α) {ξ | ∃ k ≥ K, F k ξ < L - ε}) 0)
    exact le_antisymm (ge_of_tendsto (h ε hε) (Eventually.of_forall hb)) bot_le
  have hseq (n : ℕ) := hgood (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) (by simp)
  filter_upwards [ae_all_iff.mpr hseq] with ξ hξ
  have hlo (n : ℕ) : L - (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤
      liminf (fun k => F k ξ) atTop := le_liminf_of_le (by isBoundedDefault) (hξ n)
  have heps : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
  have hlim : Tendsto (fun n : ℕ => liminf (fun k => F k ξ) atTop +
      (((n + 1 : ℕ) : ℝ≥0∞)⁻¹)) atTop (𝓝 (liminf (fun k => F k ξ) atTop + 0)) :=
    tendsto_const_nhds.add heps
  have hh := ge_of_tendsto hlim (Eventually.of_forall (fun n =>
    tsub_le_iff_right.mp (hlo n)))
  simpa only [add_zero] using hh

theorem whole : type_of% @OMA.S_arxiv_2610_33897.main := by
  intro Ray _ _ _ _ position _ ν h
  have ha := almost_sure_lower ν (fun k ξ => occupation position k ξ) (optimum position) h
  obtain ⟨ξ, hξ⟩ := ha.exists
  refine ⟨ξ, le_antisymm ?_ hξ⟩
  exact le_iSup (fun ζ => liminf (fun k => occupation position k ζ) atTop) ξ

end D7Occupation

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_33897.main := D7Occupation.whole
