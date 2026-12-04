import OMAStatements.S_arxiv_2111_11970
import Mathlib

open Set Filter MeasureTheory
open scoped ENNReal symmDiff

namespace OMA.X_arxiv_2111_11970
open OMA.S_arxiv_2111_11970

theorem density_cont {G V : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G →* (V ≃ₗᵢ[ℂ] V))
    (hcont : ∀ v : V, Continuous fun g => π g v) (v w : V) : Continuous (density π v w) := by
  unfold density
  exact ENNReal.continuous_ofReal.comp
    (((hcont v).inner continuous_const).norm.pow 2)

theorem density_one {G V : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G →* (V ≃ₗᵢ[ℂ] V)) (v : V)
    (hv : ‖v‖ = 1) : density π v v 1 = 1 := by
  unfold density
  rw [map_one]
  simp [inner_self_eq_norm_sq_to_K, hv]

end OMA.X_arxiv_2111_11970

open OMA.S_arxiv_2111_11970 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_11970.main := by
  intro G V _ _ _ _ _ _ _ _ _ _ _ _ μ _ π hcont hsq F hopen hcompact hmono hone hcover
  obtain ⟨v₀, hv₀⟩ := exists_norm_eq V (c := 1) zero_le_one
  have hmeas : ∀ v w, Measurable (density π v w) := fun v w =>
    (OMA.X_arxiv_2111_11970.density_cont π hcont v w).measurable
  set D : ℕ → ℝ≥0∞ := fun n => mass μ π v₀ v₀ (F n) with hD
  have hD0 : D 0 ≠ 0 := by
    intro h0
    have := (withDensity_apply_eq_zero' (hmeas v₀ v₀).aemeasurable).1 h0
    have hU : IsOpen ({x | density π v₀ v₀ x ≠ 0} ∩ F 0) :=
      (isOpen_ne_fun (OMA.X_arxiv_2111_11970.density_cont π hcont v₀ v₀) continuous_const).inter (hopen 0)
    have hne : ({x | density π v₀ v₀ x ≠ 0} ∩ F 0).Nonempty :=
      ⟨1, by simp [OMA.X_arxiv_2111_11970.density_one π v₀ hv₀], hone⟩
    exact (hU.measure_pos μ hne).ne' this
  have hDmono : ∀ n, D 0 ≤ D n := fun n => measure_mono (hmono (Nat.zero_le n))
  refine ⟨v₀, hv₀, ?_, ?_⟩
  · intro v w
    refine ⟨mass μ π v w univ / D 0, ENNReal.div_ne_top (hsq v w) hD0, fun n => ?_⟩
    exact ENNReal.div_le_div (measure_mono (subset_univ _)) (hDmono n)
  · intro v w K hK ε hε
    set ν := mass μ π v w with hν
    have htend : Tendsto (fun m => ν (F m)ᶜ) atTop (nhds 0) := by
      have := tendsto_measure_iInter_atTop (μ := ν) (s := fun m => (F m)ᶜ)
        (fun i => (hopen i).measurableSet.compl.nullMeasurableSet)
        (fun i j hij => compl_subset_compl.2 (hmono hij))
        ⟨0, measure_ne_top_of_subset (subset_univ _) (hsq v w)⟩
      have hI : (⋂ n, (F n)ᶜ) = (∅ : Set G) := by
        rw [← compl_iUnion, hcover, compl_univ]
      rw [hI, measure_empty] at this
      exact this
    have hpos : 0 < ε * D 0 := ENNReal.mul_pos hε.ne' hD0
    obtain ⟨m, hm⟩ := ((tendsto_order.1 htend).2 _ hpos).exists
    have hC : IsCompact ((fun x : G × G × G => x.1 * x.2.1 * x.2.2⁻¹) '' (K ×ˢ (closure (F m) ×ˢ K))) :=
      (hK.prod ((hcompact m).prod hK)).image (by fun_prop)
    obtain ⟨N, hN⟩ := hC.elim_directed_cover F hopen (by rw [hcover]; exact subset_univ _)
      hmono.directed_le
    refine eventually_atTop.2 ⟨max N m, fun n hn a ha b hb => ?_⟩
    have hsub : F n ∆ shifted (F n) a b ⊆ (F m)ᶜ := by
      intro g hg hgm
      have h1 : g ∈ F n := hmono (le_of_max_le_right hn) hgm
      have h2 : b * g * a⁻¹ ∈ F n :=
        hmono (le_of_max_le_left hn) (hN ⟨(b, g, a), ⟨hb, subset_closure hgm, ha⟩, rfl⟩)
      rcases mem_symmDiff.1 hg with ⟨_, h3⟩ | ⟨_, h3⟩
      · exact h3 h2
      · exact h3 h1
    apply ENNReal.div_le_of_le_mul
    calc ν (F n ∆ shifted (F n) a b) ≤ ν (F m)ᶜ := measure_mono hsub
      _ ≤ ε * D 0 := hm.le
      _ ≤ ε * D n := by gcongr; exact hDmono n
