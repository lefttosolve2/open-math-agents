import OMAStatements.S_mo_162753
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_162753.main) := by
  intro hmain
  have hsin : (∫ y in (0:ℝ)..1, Real.sin (2 * Real.pi * y)) = 0 := by
    have hc : (2 * Real.pi) ≠ 0 := by positivity
    rw [intervalIntegral.integral_comp_mul_left (fun t => Real.sin t) hc, integral_sin]
    simp
  have key : OMA.S_mo_162753.FlatUnitVolumeTangent
      (fun i j p => if i = 0 ∧ j = 0 then Real.sin (2 * Real.pi * p.2) else 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      by_cases hij : i = 0 ∧ j = 0
      · simp only [hij, and_self, if_true]
        exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)
      · simp only [hij, if_false]
        exact contDiff_const
    · intro i j x y
      refine ⟨rfl, ?_⟩
      by_cases hij : i = 0 ∧ j = 0
      · simp only [hij, and_self, if_true]
        rw [mul_add, mul_one, Real.sin_add_two_pi]
      · simp only [hij, if_false]
    · intro i j p
      simp only [and_comm]
    · intro j x y
      simp
    · simp only [Fin.isValue, and_self, if_true, one_ne_zero, if_false, add_zero]
      rw [hsin]
      simp
  have hstar := hmain _ key
  have h := hstar.2.2.1 0 1 (0, 1/4)
  simp only [OMA.S_mo_162753.starFirst, Fin.isValue, if_true, one_ne_zero, if_false, and_self,
    false_and, and_false, neg_zero] at h
  have h2 : (2 * Real.pi * (1/4 : ℝ)) = Real.pi / 2 := by ring
  rw [h2, Real.sin_pi_div_two] at h
  norm_num at h
