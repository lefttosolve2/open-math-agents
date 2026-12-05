import OMAStatements.S_mo_172547

namespace OMA.P_mo_172547

open OMA.S_mo_172547

theorem solution : type_of% @OMA.S_mo_172547.main := by
  rintro ⟨C, hC, hbound⟩
  let u : ℝ → ℝ := fun _ => 1
  have hu : SmoothPeriodic u := ⟨contDiff_const, fun _ => rfl⟩
  have hderiv0 : deriv u = fun _ => 0 := by
    ext x; exact deriv_const x (1 : ℝ)
  have hh1 : h1 u = 1 := by
    unfold h1
    simp [u, hderiv0]
  have hdual : dualSize u = 0 := by
    unfold dualSize
    have hset : {a : ℝ | ∃ v : ℝ → ℝ, SmoothPeriodic v ∧ h1 v ≤ 1 ∧
        a = |∫ x in (0 : ℝ)..1, deriv u x * deriv v x|} = {0} := by
      ext a
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, hderiv0, zero_mul,
        intervalIntegral.integral_zero, abs_zero]
      constructor
      · rintro ⟨_, _, _, rfl⟩; rfl
      · rintro rfl
        refine ⟨fun _ => 0, ⟨contDiff_const, fun _ => rfl⟩, ?_, rfl⟩
        unfold h1
        have hd0 : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
          ext x; exact deriv_const x (0 : ℝ)
        simp [hd0]
    rw [hset, csSup_singleton]
  have hle := hbound u hu
  rw [hh1, hdual, mul_one] at hle
  linarith

end OMA.P_mo_172547

theorem OMA.solution : type_of% @OMA.S_mo_172547.main :=
  OMA.P_mo_172547.solution
