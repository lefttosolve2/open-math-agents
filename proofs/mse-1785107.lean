import OMAStatements.S_mse_1785107
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1785107.main := by
  intro a b hab ha hb
  have key : ∀ x : ℝ, 1 - Real.exp x * Real.sin x = 0 → Real.exp (-x) - Real.sin x = 0 := by
    intro x hx
    have e : Real.exp (-x) * Real.exp x = 1 := by
      rw [← Real.exp_add]
      simp
    have hm : (Real.exp (-x) - Real.sin x) * Real.exp x = 0 := by linear_combination e + hx
    exact (mul_eq_zero.mp hm).resolve_right (Real.exp_pos x).ne'
  obtain ⟨c, hc, hd⟩ := exists_deriv_eq_zero hab
    (by fun_prop : ContinuousOn (fun x => Real.exp (-x) - Real.sin x) (Set.Icc a b))
    (by
      show Real.exp (-a) - Real.sin a = Real.exp (-b) - Real.sin b
      rw [key a ha, key b hb])
  have h1 : HasDerivAt (fun x => Real.exp (-x) - Real.sin x) (Real.exp (-c) * (-1) - Real.cos c) c :=
    ((Real.hasDerivAt_exp (-c)).comp c (hasDerivAt_neg c)).sub (Real.hasDerivAt_sin c)
  rw [h1.deriv] at hd
  refine ⟨c, hc, ?_⟩
  have e : Real.exp (-c) * Real.exp c = 1 := by
    rw [← Real.exp_add]
    simp
  linear_combination (-Real.exp c) * hd - e
