import OMAStatements.S_arxiv_2111_11970
import Mathlib

open Set Filter MeasureTheory Topology
open scoped ENNReal symmDiff
open OMA.S_arxiv_2111_11970

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_11970.main := by
  intro G V _ _ _ _ _ _ _ _ _ _ _ _ μ _ π hcont hsq F hopen hcompact hmono hone hcover
  obtain ⟨u, hu⟩ := exists_ne (0 : V)
  let v₀ : V := ((‖u‖ : ℂ))⁻¹ • u
  have hv0 : ‖v₀‖ = 1 := norm_smul_inv_norm hu
  have hin : ‖inner ℂ v₀ v₀‖ ^ 2 = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hv0]
    simp
  have hcd : Continuous fun g : G => ‖inner ℂ (π g v₀) v₀‖ ^ 2 :=
    (((hcont v₀).inner continuous_const).norm).pow 2
  let U : Set G := {g | 1 / 2 < ‖inner ℂ (π g v₀) v₀‖ ^ 2}
  have hUo : IsOpen U := isOpen_lt continuous_const hcd
  have h1U : (1 : G) ∈ U := by
    show 1 / 2 < ‖inner ℂ (π 1 v₀) v₀‖ ^ 2
    rw [map_one]
    show 1 / 2 < ‖inner ℂ v₀ v₀‖ ^ 2
    rw [hin]
    norm_num
  have hWo : IsOpen (F 0 ∩ U) := (hopen 0).inter hUo
  have hWpos : 0 < μ (F 0 ∩ U) := hWo.measure_pos μ ⟨1, hone, h1U⟩
  have hD : ENNReal.ofReal (1 / 2) * μ (F 0 ∩ U) ≤ mass μ π v₀ v₀ (F 0) := by
    unfold mass
    rw [withDensity_apply _ (hopen 0).measurableSet]
    calc ENNReal.ofReal (1 / 2) * μ (F 0 ∩ U) = ∫⁻ _ in F 0 ∩ U, ENNReal.ofReal (1 / 2) ∂μ :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ g in F 0 ∩ U, density π v₀ v₀ g ∂μ :=
          setLIntegral_mono' hWo.measurableSet (fun g hg => ENNReal.ofReal_le_ofReal hg.2.le)
      _ ≤ ∫⁻ g in F 0, density π v₀ v₀ g ∂μ := lintegral_mono_set inter_subset_left
  have hDpos : 0 < mass μ π v₀ v₀ (F 0) :=
    lt_of_lt_of_le (ENNReal.mul_pos (by simp) hWpos.ne') hD
  have hDfin : mass μ π v₀ v₀ (F 0) ≠ ∞ :=
    ne_top_of_le_ne_top (hsq v₀ v₀) (measure_mono (subset_univ _))
  have hDle : ∀ n, mass μ π v₀ v₀ (F 0) ≤ mass μ π v₀ v₀ (F n) :=
    fun n => measure_mono (hmono (Nat.zero_le n))
  refine ⟨v₀, hv0, fun v w => ⟨mass μ π v w univ / mass μ π v₀ v₀ (F 0),
    ENNReal.div_ne_top (hsq v w) hDpos.ne',
    fun n => ENNReal.div_le_div (measure_mono (subset_univ _)) (hDle n)⟩, ?_⟩
  intro v w K hK ε hε
  haveI : IsFiniteMeasure (mass μ π v w) := ⟨lt_top_iff_ne_top.mpr (hsq v w)⟩
  have htend : Tendsto (fun m => mass μ π v w (F m)ᶜ) atTop (𝓝 0) := by
    have h := tendsto_measure_iInter_atTop (μ := mass μ π v w) (s := fun m => (F m)ᶜ)
      (fun i => (hopen i).measurableSet.compl.nullMeasurableSet)
      (fun i j hij => compl_subset_compl.mpr (hmono hij)) ⟨0, measure_ne_top _ _⟩
    rwa [← compl_iUnion, hcover, compl_univ, measure_empty] at h
  have hεD : 0 < ε * mass μ π v₀ v₀ (F 0) := ENNReal.mul_pos hε.ne' hDpos.ne'
  obtain ⟨m, hm⟩ := (htend.eventually (Iio_mem_nhds hεD)).exists
  have hQ : IsCompact ((fun p : G × G × G => p.1 * p.2.1 * p.2.2⁻¹) ''
      (K ×ˢ closure (F m) ×ˢ K)) :=
    (hK.prod ((hcompact m).prod hK)).image (by fun_prop)
  obtain ⟨n0, hn0⟩ := hQ.elim_directed_cover F hopen (by rw [hcover]; exact subset_univ _)
    hmono.directed_le
  filter_upwards [eventually_ge_atTop (max m n0)] with n hn a ha b hb
  have hsub : F n ∆ shifted (F n) a b ⊆ (F m)ᶜ := by
    intro g hg hgm
    have h1 : g ∈ F n := hmono (le_of_max_le_left hn) hgm
    have h2 : b * g * a⁻¹ ∈ F n :=
      hmono (le_of_max_le_right hn) (hn0 ⟨(b, g, a), ⟨hb, subset_closure hgm, ha⟩, rfl⟩)
    rcases Set.mem_symmDiff.mp hg with ⟨_, hns⟩ | ⟨_, hnF⟩
    · exact hns h2
    · exact hnF h1
  calc mass μ π v w (F n ∆ shifted (F n) a b) / mass μ π v₀ v₀ (F n)
      ≤ (ε * mass μ π v₀ v₀ (F 0)) / mass μ π v₀ v₀ (F 0) :=
        ENNReal.div_le_div ((measure_mono hsub).trans (le_of_lt hm)) (hDle n)
    _ = ε := ENNReal.mul_div_cancel_right hDpos.ne' hDfin
