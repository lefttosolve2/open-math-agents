import OMAStatements.S_mse_149509
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_149509.main := by
  rintro ⟨L, hL⟩
  have hs : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hu : Filter.Tendsto (fun n : ℕ => ((1 : ℝ) / ((n : ℝ) + 1), (1 : ℝ) / ((n : ℝ) + 1))) Filter.atTop
      (nhdsWithin ((0 : ℝ), (0 : ℝ)) {((0 : ℝ), (0 : ℝ))}ᶜ) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hs.prodMk_nhds hs, Filter.Eventually.of_forall (fun n => ?_)⟩
    intro h
    have h' : (1 : ℝ) / ((n : ℝ) + 1) = 0 := congrArg Prod.fst (Set.mem_singleton_iff.mp h)
    exact absurd h' (by positivity)
  have hv : Filter.Tendsto (fun n : ℕ => ((1 : ℝ) / ((n : ℝ) + 1), (0 : ℝ))) Filter.atTop
      (nhdsWithin ((0 : ℝ), (0 : ℝ)) {((0 : ℝ), (0 : ℝ))}ᶜ) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hs.prodMk_nhds tendsto_const_nhds, Filter.Eventually.of_forall (fun n => ?_)⟩
    intro h
    have h' : (1 : ℝ) / ((n : ℝ) + 1) = 0 := congrArg Prod.fst (Set.mem_singleton_iff.mp h)
    exact absurd h' (by positivity)
  have h1 : Filter.Tendsto (fun _ : ℕ => (1 / 4 : ℝ)) Filter.atTop (nhds L) := by
    refine (hL.comp hu).congr (fun n => ?_)
    show (1 : ℝ) / ((n : ℝ) + 1) * ((1 : ℝ) / ((n : ℝ) + 1)) ^ 3
        / (((1 : ℝ) / ((n : ℝ) + 1)) ^ 4 + 3 * ((1 : ℝ) / ((n : ℝ) + 1)) ^ 4) = 1 / 4
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    first | (field_simp; done) | (field_simp; ring)
  have h2 : Filter.Tendsto (fun _ : ℕ => (0 : ℝ)) Filter.atTop (nhds L) := by
    refine (hL.comp hv).congr (fun n => ?_)
    show (1 : ℝ) / ((n : ℝ) + 1) * (0 : ℝ) ^ 3 / (((1 : ℝ) / ((n : ℝ) + 1)) ^ 4 + 3 * (0 : ℝ) ^ 4) = 0
    simp
  have e1 := tendsto_nhds_unique tendsto_const_nhds h1
  have e2 := tendsto_nhds_unique tendsto_const_nhds h2
  rw [← e1] at e2
  norm_num at e2
