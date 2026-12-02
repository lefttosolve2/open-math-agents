import OMAStatements.S_mo_362200

-- Problem: Show identity for a norm on Fréchet differentiable functions on a Banach space
-- Credit: @thejaytang

open MeasureTheory OMA.S_mo_362200

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_362200.main) := by
  intro h
  let v : ℝ → ℝ := fun _ => 1
  let f : ℝ → ℝ := Function.const ℝ (-1)
  have hEq := h ℝ v 1 (Measure.dirac (0 : ℝ)) f
    continuous_const ⟨1, by norm_num, fun _ => le_rfl⟩
    (by norm_num) le_rfl
    (integrable_dirac (by simp)) (integrable_dirac (by simp))
    (differentiable_const (-1 : ℝ))
    ⟨0, le_rfl, by intro x y; simp [f]⟩
  have hLip : lipSeminorm (weightedDistance v 1) f = 0 := by
    unfold lipSeminorm
    have hSet : {s : ℝ | ∃ x y : ℝ, x ≠ y ∧
        s = |f x - f y| / weightedDistance v 1 x y} = {0} := by
      ext s
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, f, Function.const_apply,
        sub_self, abs_zero, zero_div]
      exact ⟨fun ⟨_, _, _, hs⟩ => hs, fun hs => ⟨0, 1, zero_ne_one, hs⟩⟩
    rw [hSet, csSup_singleton]
  have hDeriv : derivSeminorm v 1 f = 0 := by
    unfold derivSeminorm
    have hSet : {s : ℝ | ∃ x : ℝ, s = ‖fderiv ℝ f x‖ / (v x) ^ (1 : ℝ)} = {0} := by
      ext s
      simp [f]
    rw [hSet, csSup_singleton]
  norm_num [hLip, hDeriv, f] at hEq
