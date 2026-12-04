import OMAStatements.S_mo_441273

namespace OMA.X_mo_441273

open Filter Set
open scoped Topology ContDiff

private theorem bounded_deriv (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t, ‖iteratedDeriv n Real.smoothTransition t‖ ≤ C := by
  have hcont : Continuous (fun t => ‖iteratedDeriv n Real.smoothTransition t‖) :=
    (ContDiff.continuous_iteratedDeriv' n Real.smoothTransition.contDiff).norm
  obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image (hcont.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left ..), fun t => ?_⟩
  by_cases h₀ : t < 0
  · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [gt_mem_nhds h₀] with x hx
      exact Real.smoothTransition.zero_of_nonpos hx.le
    rw [he.iteratedDeriv_eq n, iteratedDeriv_fun_const_zero, norm_zero]
    positivity
  · by_cases h₁ : 1 < t
    · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [lt_mem_nhds h₁] with x hx
        exact Real.smoothTransition.one_of_one_le hx.le
      rw [he.iteratedDeriv_eq n, iteratedDeriv_const]
      split <;> simp
    · exact (hM (mem_image_of_mem _ ⟨le_of_not_gt h₀, le_of_not_gt h₁⟩)).trans (le_max_right ..)

end OMA.X_mo_441273

open OMA.S_mo_441273 OMA.X_mo_441273 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_441273.main) := by
  intro h
  let w (v t : ℝ) := Real.smoothTransition (v + 1 - t)
  have hw : Cutoff 1 w := by
    refine ⟨fun v => by dsimp [w]; fun_prop, fun t => by dsimp [w]; fun_prop,
      ?_, ?_, ?_⟩
    · intro v t ht htv
      exact Real.smoothTransition.one_of_one_le (by linarith)
    · intro v t hvt
      exact Real.smoothTransition.zero_of_nonpos (by linarith)
    · intro n
      obtain ⟨C, hC, hbound⟩ := bounded_deriv n
      refine ⟨C, hC, fun v t => ?_⟩
      dsimp only [w]
      rw [iteratedDeriv_comp_const_sub]
      simpa only [norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul, div_one] using
        hbound (v + 1 - t)
  obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope Real.smoothTransition zero_lt_one
    Real.smoothTransition.continuous.continuousOn
    ((Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).differentiable
      (by norm_num)).differentiableOn
  have hc' : deriv Real.smoothTransition c = 1 := by simpa using hc
  obtain ⟨C, hC, hbound⟩ := h 1 zero_lt_one w hw
  let v := C + 2
  let t := v + 1 - c
  have hv : 1 < v := by dsimp [v]; linarith
  have hv' : 0 < v := zero_lt_one.trans hv
  have hb := hbound v t hv
  have he : (w · t) = fun x => Real.smoothTransition (x + (1 - t)) := by
    funext x
    dsimp [w]
    congr 1
    ring
  have ht : v + (1 - t) = c := by dsimp [t]; ring
  rw [he, deriv_comp_add_const, ht, hc', norm_one] at hb
  have := (le_div_iff₀ hv').mp hb
  dsimp [v] at this
  linarith
