import OMAStatements.S_mo_471673
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_471673.main := by
  intro a b r f _ hf hr
  set g : ℝ → EuclideanSpace ℝ (Fin 2) := fun x => !₂[x, f x] with hg
  have hgc : ContinuousOn g (Set.Icc a b) := by
    have h1 : Continuous (fun p : ℝ × ℝ => (!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))) := by
      fun_prop
    have h2 : ContinuousOn (fun x : ℝ => ((x, f x) : ℝ × ℝ)) (Set.Icc a b) :=
      continuousOn_id.prodMk hf
    exact h1.comp_continuousOn h2
  have hK : IsCompact (g '' Set.Icc a b) := isCompact_Icc.image_of_continuousOn hgc
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun c => Metric.ball c r)
    (fun c _ => Metric.ball_mem_nhds c hr)
  refine ⟨t, fun x hx => ?_⟩
  have hm : g x ∈ ⋃ c ∈ t, Metric.ball c r := ht ⟨x, hx, rfl⟩
  simp only [Set.mem_iUnion] at hm
  obtain ⟨c, hc, hd⟩ := hm
  exact ⟨c, hc, le_of_lt (Metric.mem_ball.mp hd)⟩
