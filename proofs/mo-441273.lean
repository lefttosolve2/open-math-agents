import OMAStatements.S_mo_441273
import Mathlib

open scoped ContDiff Topology

/-- The profile `s ↦ smoothTransition (1 - s)` is smooth. -/
theorem OMA.aux_phi_contDiff :
    ContDiff ℝ ∞ (fun s : ℝ => Real.smoothTransition (1 - s)) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

/-- Every iterated derivative of the profile is uniformly bounded. -/
theorem OMA.aux_bound (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ s : ℝ, ‖iteratedDeriv n (fun s : ℝ => Real.smoothTransition (1 - s)) s‖ ≤ C := by
  have hφ := OMA.aux_phi_contDiff
  have hcont : Continuous (iteratedDeriv n (fun s : ℝ => Real.smoothTransition (1 - s))) :=
    hφ.continuous_iteratedDeriv n (by exact_mod_cast le_top)
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn hcont.continuousOn
  have h1 : (1 : ℝ) ≤ max M 1 := le_max_right M 1
  have h2 : M ≤ max M 1 := le_max_left M 1
  refine ⟨max M 1 + 1, by linarith, ?_⟩
  intro s
  by_cases hs : s ∈ Set.Icc (-1 : ℝ) 2
  · exact (hM s hs).trans (by linarith)
  · have hconst : ∃ c : ℝ, ‖c‖ ≤ 1 ∧
        (fun s : ℝ => Real.smoothTransition (1 - s)) =ᶠ[𝓝 s] fun _ => c := by
      rw [Set.mem_Icc, not_and_or] at hs
      rcases hs with hs | hs
      · refine ⟨1, by simp, ?_⟩
        have hs0 : s < 0 := by linarith [not_le.mp hs]
        filter_upwards [Iio_mem_nhds hs0] with x hx
        have hx0 : x < 0 := hx
        exact Real.smoothTransition.one_of_one_le (by linarith)
      · refine ⟨0, by simp, ?_⟩
        have hs1 : 1 < s := by linarith [not_le.mp hs]
        filter_upwards [Ioi_mem_nhds hs1] with x hx
        have hx1 : 1 < x := hx
        exact Real.smoothTransition.zero_of_nonpos (by linarith)
    obtain ⟨c, hc, he⟩ := hconst
    rw [he.iteratedDeriv_eq n, iteratedDeriv_const]
    split_ifs
    · linarith
    · rw [norm_zero]; linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441273.main) := by
  intro h
  have hφ := OMA.aux_phi_contDiff
  obtain ⟨C, hC, hb⟩ := h 1 one_pos (fun v t => Real.smoothTransition (1 - (t - v))) (by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro v
      exact Real.smoothTransition.contDiff.comp
        (contDiff_const.sub (contDiff_id.sub contDiff_const))
    · intro t
      exact Real.smoothTransition.contDiff.comp
        (contDiff_const.sub (contDiff_const.sub contDiff_id))
    · intro v t _ htv
      exact Real.smoothTransition.one_of_one_le (by linarith)
    · intro v t htv
      exact Real.smoothTransition.zero_of_nonpos (by linarith)
    · intro n
      obtain ⟨C, hC, hb⟩ := OMA.aux_bound n
      refine ⟨C, hC, fun v t => ?_⟩
      have hshift := congrFun (iteratedDeriv_comp_sub_const n
        (fun s : ℝ => Real.smoothTransition (1 - s)) v) t
      simp only [one_pow, div_one]
      rw [hshift]
      exact hb (t - v))
  obtain ⟨c, _, hd⟩ := exists_deriv_eq_slope (fun s : ℝ => Real.smoothTransition (1 - s))
    zero_lt_one hφ.continuous.continuousOn (hφ.differentiable (by simp)).differentiableOn
  have hd' : deriv (fun s : ℝ => Real.smoothTransition (1 - s)) c = -1 := by
    rw [hd]
    simp [Real.smoothTransition.zero, Real.smoothTransition.one]
  have key := hb (C + 2) (C + 2 + c) (by linarith)
  have e : deriv (fun x => Real.smoothTransition (1 - (C + 2 + c - x))) (C + 2) = 1 := by
    have hsub := deriv_comp_const_sub (f := fun s : ℝ => Real.smoothTransition (1 - s))
      (a := C + 2 + c) (x := C + 2)
    rw [hsub, add_sub_cancel_left, hd']
    norm_num
  rw [e] at key
  have hlt : C / (C + 2) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  rw [norm_one] at key
  linarith
