import OMAStatements.S_arxiv_2111_11970
import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise symmDiff

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_11970.main := by
  intro G V _ _ _ _ _ _ _ _ _ _ _ _ μ _ π hcont hsq F hopen hcompact hmono hone hcover
  obtain ⟨v₀, hv0⟩ := exists_norm_eq V zero_le_one
  have hin : Continuous fun g => inner ℂ (π g v₀) v₀ := (hcont v₀).inner continuous_const
  have hdc : Continuous (OMA.S_arxiv_2111_11970.density π v₀ v₀) := by
    unfold OMA.S_arxiv_2111_11970.density
    exact ENNReal.continuous_ofReal.comp (hin.norm.pow 2)
  have hd1 : OMA.S_arxiv_2111_11970.density π v₀ v₀ 1 ≠ 0 := by
    have e : π 1 v₀ = v₀ := by
      rw [map_one]
      rfl
    simp [OMA.S_arxiv_2111_11970.density, e, inner_self_eq_norm_sq_to_K, hv0]
  have hd0 : OMA.S_arxiv_2111_11970.mass μ π v₀ v₀ (F 0) ≠ 0 := by
    intro h0
    unfold OMA.S_arxiv_2111_11970.mass at h0
    rw [withDensity_apply_eq_zero' hdc.measurable.aemeasurable] at h0
    exact (IsOpen.measure_pos μ ((isOpen_ne_fun hdc continuous_const).inter (hopen 0))
      ⟨1, hd1, hone⟩).ne' h0
  have hge : ∀ n, OMA.S_arxiv_2111_11970.mass μ π v₀ v₀ (F 0) ≤
      OMA.S_arxiv_2111_11970.mass μ π v₀ v₀ (F n) :=
    fun n => measure_mono (hmono (Nat.zero_le n))
  refine ⟨v₀, hv0, ?_, ?_⟩
  · intro v w
    refine ⟨OMA.S_arxiv_2111_11970.mass μ π v w univ /
      OMA.S_arxiv_2111_11970.mass μ π v₀ v₀ (F 0), ENNReal.div_ne_top (hsq v w) hd0, fun n => ?_⟩
    exact ENNReal.div_le_div (measure_mono (subset_univ _)) (hge n)
  · intro v w K hK ε hε
    have hδ : 0 < ε * OMA.S_arxiv_2111_11970.mass μ π v₀ v₀ (F 0) := ENNReal.mul_pos hε.ne' hd0
    have htend : Tendsto (OMA.S_arxiv_2111_11970.mass μ π v w ∘ fun n => (F n)ᶜ) atTop
        (𝓝 (OMA.S_arxiv_2111_11970.mass μ π v w (⋂ n, (F n)ᶜ))) :=
      tendsto_measure_iInter_atTop (fun n => (hopen n).measurableSet.compl.nullMeasurableSet)
        (fun i j hij => compl_subset_compl.2 (hmono hij))
        ⟨0, ne_top_of_le_ne_top (hsq v w) (measure_mono (subset_univ _))⟩
    have hint : (⋂ n, (F n)ᶜ) = (∅ : Set G) := by
      rw [← compl_iUnion, hcover, compl_univ]
    rw [hint, measure_empty] at htend
    obtain ⟨N, hN⟩ := ((tendsto_order.1 htend).2 _ hδ).exists
    have hNle : OMA.S_arxiv_2111_11970.mass μ π v w (F N)ᶜ ≤
        ε * OMA.S_arxiv_2111_11970.mass μ π v₀ v₀ (F 0) := hN.le
    have hL : IsCompact (K * closure (F N) * K⁻¹) := (hK.mul (hcompact N)).mul hK.inv
    obtain ⟨M, hM⟩ := hL.elim_directed_cover F hopen (by rw [hcover]; exact subset_univ _)
      hmono.directed_le
    filter_upwards [eventually_ge_atTop (max N M)] with n hn a ha b hb
    have hNn : N ≤ n := le_trans (le_max_left _ _) hn
    have hMn : M ≤ n := le_trans (le_max_right _ _) hn
    have hsub : F n ∆ OMA.S_arxiv_2111_11970.shifted (F n) a b ⊆ (F N)ᶜ := by
      intro g hg hgN
      have h1 : g ∈ F n := hmono hNn hgN
      have h2 : g ∈ OMA.S_arxiv_2111_11970.shifted (F n) a b :=
        hmono hMn (hM (Set.mul_mem_mul (Set.mul_mem_mul hb (subset_closure hgN))
          (Set.inv_mem_inv.2 ha)))
      rcases Set.mem_symmDiff.1 hg with ⟨_, h⟩ | ⟨_, h⟩
      · exact h h2
      · exact h h1
    refine ENNReal.div_le_of_le_mul ?_
    calc OMA.S_arxiv_2111_11970.mass μ π v w (F n ∆ OMA.S_arxiv_2111_11970.shifted (F n) a b)
        ≤ OMA.S_arxiv_2111_11970.mass μ π v w (F N)ᶜ := measure_mono hsub
      _ ≤ ε * OMA.S_arxiv_2111_11970.mass μ π v₀ v₀ (F 0) := hNle
      _ ≤ ε * OMA.S_arxiv_2111_11970.mass μ π v₀ v₀ (F n) := mul_le_mul_right (hge n) ε
