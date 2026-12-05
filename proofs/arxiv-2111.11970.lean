import OMAStatements.S_arxiv_2111_11970
import Mathlib

/-!
Take any unit vector v0. Its squared matrix coefficient is continuous and equals 1 at the identity,
so it exceeds 1/4 on an open neighbourhood of 1; as F 0 is open and contains 1 and Haar measure charges
open sets, c = mass v0 v0 (F 0) is positive, and it bounds every mass v0 v0 (F n) from below.
The first claim follows from the finiteness of each mass. For the second, the finite measure
mass v w gives small mass to the complement of some F N; the compact sets closure (F N) and
K * closure (F N) * K⁻¹ lie in F n for n large, so the symmetric difference lies outside F N.
-/

open scoped symmDiff in
open Set Filter MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_11970.main := by
  intro G V _ _ _ _ _ _ _ _ _ _ _ _ μ _ π hcont hsq F hopen hcompact hmono hone hcover
  obtain ⟨v0, hv0⟩ : ∃ v : V, ‖v‖ = 1 := exists_norm_eq V zero_le_one
  have hc : Continuous fun g => ‖inner ℂ (π g v0) v0‖ := ((hcont v0).inner continuous_const).norm
  let U : Set G := {g | (1 : ℝ) / 2 < ‖inner ℂ (π g v0) v0‖}
  have hU : IsOpen U := isOpen_lt continuous_const hc
  have h1U : (1 : G) ∈ U := by
    have h1 : π 1 v0 = v0 := by rw [map_one]; rfl
    show (1 : ℝ) / 2 < ‖inner ℂ (π 1 v0) v0‖
    rw [h1, inner_self_eq_norm_sq_to_K, hv0]
    norm_num
  have hpos : 0 < μ (F 0 ∩ U) := ((hopen 0).inter hU).measure_pos μ ⟨1, hone, h1U⟩
  have hmeas : Measurable (OMA.S_arxiv_2111_11970.density π v0 v0) :=
    (ENNReal.continuous_ofReal.comp (hc.pow 2)).measurable
  have hc0 : 0 < OMA.S_arxiv_2111_11970.mass μ π v0 v0 (F 0) := by
    calc (0 : ENNReal) < ENNReal.ofReal (1 / 4) * μ (F 0 ∩ U) :=
          ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hpos.ne'
      _ = ∫⁻ _ in F 0 ∩ U, ENNReal.ofReal (1 / 4) ∂μ := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ g in F 0 ∩ U, OMA.S_arxiv_2111_11970.density π v0 v0 g ∂μ := by
          apply setLIntegral_mono hmeas
          intro g hg
          have h : (1 : ℝ) / 2 < ‖inner ℂ (π g v0) v0‖ := hg.2
          exact ENNReal.ofReal_le_ofReal (by nlinarith)
      _ = OMA.S_arxiv_2111_11970.mass μ π v0 v0 (F 0 ∩ U) :=
          (withDensity_apply _ ((hopen 0).inter hU).measurableSet).symm
      _ ≤ OMA.S_arxiv_2111_11970.mass μ π v0 v0 (F 0) := measure_mono inter_subset_left
  have hcn : ∀ n, OMA.S_arxiv_2111_11970.mass μ π v0 v0 (F 0) ≤
      OMA.S_arxiv_2111_11970.mass μ π v0 v0 (F n) := fun n => measure_mono (hmono (Nat.zero_le n))
  refine ⟨v0, hv0, ?_, ?_⟩
  · intro v w
    refine ⟨OMA.S_arxiv_2111_11970.mass μ π v w univ / OMA.S_arxiv_2111_11970.mass μ π v0 v0 (F 0),
      ENNReal.div_ne_top (hsq v w) hc0.ne', fun n => ?_⟩
    exact ENNReal.div_le_div (measure_mono (subset_univ _)) (hcn n)
  · intro v w K hK ε hε
    have hT : Tendsto (OMA.S_arxiv_2111_11970.mass μ π v w ∘ fun n => (F n)ᶜ) atTop
        (nhds (OMA.S_arxiv_2111_11970.mass μ π v w (⋂ n, (F n)ᶜ))) :=
      tendsto_measure_iInter_atTop (fun n => (hopen n).measurableSet.compl.nullMeasurableSet)
        (fun _ _ h => compl_subset_compl.mpr (hmono h))
        ⟨0, ne_top_of_le_ne_top (hsq v w) (measure_mono (subset_univ _))⟩
    rw [← compl_iUnion, hcover, compl_univ, measure_empty] at hT
    obtain ⟨N, hN⟩ := (hT.eventually (ge_mem_nhds
      (ENNReal.mul_pos hε.ne' hc0.ne'))).exists
    let L := closure (F N)
    let L' := (fun p : G × G × G => p.2.2 * p.2.1 * p.1⁻¹) '' (K ×ˢ (L ×ˢ K))
    have hL' : IsCompact L' := (hK.prod ((hcompact N).prod hK)).image (by fun_prop)
    obtain ⟨i, hi⟩ := ((hcompact N).union hL').elim_directed_cover F hopen
      (by rw [hcover]; exact subset_univ _) hmono.directed_le
    filter_upwards [eventually_ge_atTop i] with n hn a ha b hb
    apply ENNReal.div_le_of_le_mul
    have hsub : F n ∆ OMA.S_arxiv_2111_11970.shifted (F n) a b ⊆ (F N)ᶜ := by
      intro g hg hgN
      have h1 : g ∈ F n := hmono hn (hi (Or.inl (subset_closure hgN)))
      have h2 : b * g * a⁻¹ ∈ F n := hmono hn (hi (Or.inr
        ⟨(a, g, b), Set.mk_mem_prod ha (Set.mk_mem_prod (subset_closure hgN) hb), rfl⟩))
      rcases Set.mem_symmDiff.mp hg with h | h
      · exact h.2 h2
      · exact h.2 h1
    calc OMA.S_arxiv_2111_11970.mass μ π v w (F n ∆ OMA.S_arxiv_2111_11970.shifted (F n) a b)
        ≤ OMA.S_arxiv_2111_11970.mass μ π v w (F N)ᶜ := measure_mono hsub
      _ ≤ ε * OMA.S_arxiv_2111_11970.mass μ π v0 v0 (F 0) := hN
      _ ≤ ε * OMA.S_arxiv_2111_11970.mass μ π v0 v0 (F n) := by gcongr; exact hmono (Nat.zero_le n)
