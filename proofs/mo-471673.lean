import OMAStatements.S_mo_471673
import Mathlib

-- The graph is the continuous image of the compact interval, hence compact, hence covered by
-- finitely many balls of radius r.

theorem OMA.solution : type_of% @OMA.S_mo_471673.main := by
  intro a b r f _ hf hr
  have hg : ContinuousOn (fun x : ℝ => (!₂[x, f x] : EuclideanSpace ℝ (Fin 2))) (Set.Icc a b) := by
    have h1 : ContinuousOn (fun x : ℝ => (![x, f x] : Fin 2 → ℝ)) (Set.Icc a b) := by
      rw [continuousOn_pi]
      intro i
      fin_cases i
      · exact continuousOn_id
      · exact hf
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp_continuousOn h1
  have hK : IsCompact ((fun x : ℝ => (!₂[x, f x] : EuclideanSpace ℝ (Fin 2))) '' Set.Icc a b) :=
    isCompact_Icc.image_of_continuousOn hg
  obtain ⟨t, _, htfin, hcov⟩ := finite_cover_balls_of_compact hK hr
  refine ⟨htfin.toFinset, ?_⟩
  intro x hx
  have hmem := hcov (Set.mem_image_of_mem _ hx)
  simp only [Set.mem_iUnion, Metric.mem_ball] at hmem
  obtain ⟨c, hc, hd⟩ := hmem
  exact ⟨c, htfin.mem_toFinset.mpr hc, hd.le⟩
