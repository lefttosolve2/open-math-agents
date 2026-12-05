import OMAStatements.S_mo_162753
import Mathlib

/-!
The tensor whose only nonzero entry is h 0 0 (x, y) = sin (2 pi y) is smooth, 1-periodic, symmetric,
divergence free (the (0,0) entry does not depend on x) and has zero integrated trace. But its image under
starFirst is not symmetric: starFirst h 0 1 = -h 1 1 = 0 while starFirst h 1 0 = h 0 0, which is 1 at
the point (0, 1/4).
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_162753.main) := by
  intro H
  have hflat : OMA.S_mo_162753.FlatUnitVolumeTangent (fun (i j : Fin 2) (p : ℝ × ℝ) =>
      if i = 0 ∧ j = 0 then Real.sin (2 * Real.pi * p.2) else 0) := by
    unfold OMA.S_mo_162753.FlatUnitVolumeTangent
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      show ContDiff ℝ (⊤ : WithTop ℕ∞)
        (fun p : ℝ × ℝ => if i = 0 ∧ j = 0 then Real.sin (2 * Real.pi * p.2) else 0)
      by_cases hij : i = 0 ∧ j = 0
      · have e : (fun p : ℝ × ℝ => if i = 0 ∧ j = 0 then Real.sin (2 * Real.pi * p.2) else 0) =
            fun p => Real.sin (2 * Real.pi * p.2) := by
          funext p
          rw [if_pos hij]
        rw [e]
        exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)
      · have e : (fun p : ℝ × ℝ => if i = 0 ∧ j = 0 then Real.sin (2 * Real.pi * p.2) else 0) =
            fun _ => 0 := by
          funext p
          rw [if_neg hij]
        rw [e]
        exact contDiff_const
    · intro i j x y
      refine ⟨rfl, ?_⟩
      show (if i = 0 ∧ j = 0 then Real.sin (2 * Real.pi * (y + 1)) else 0) =
        if i = 0 ∧ j = 0 then Real.sin (2 * Real.pi * y) else 0
      rw [mul_add, mul_one, Real.sin_add_two_pi]
    · intro i j p
      show (if i = 0 ∧ j = 0 then Real.sin (2 * Real.pi * p.2) else 0) =
        if j = 0 ∧ i = 0 then Real.sin (2 * Real.pi * p.2) else 0
      by_cases hij : i = 0 ∧ j = 0
      · rw [if_pos hij, if_pos hij.symm]
      · rw [if_neg hij, if_neg (fun h => hij h.symm)]
    · intro j x y
      show deriv (fun _ : ℝ => if (0 : Fin 2) = 0 ∧ j = 0 then Real.sin (2 * Real.pi * y) else 0) x +
        deriv (fun t : ℝ => if (1 : Fin 2) = 0 ∧ j = 0 then Real.sin (2 * Real.pi * t) else 0) y = 0
      simp
    · show (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1,
          ((if (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 0 then Real.sin (2 * Real.pi * y) else 0) +
            (if (1 : Fin 2) = 0 ∧ (1 : Fin 2) = 0 then Real.sin (2 * Real.pi * y) else 0))) = 0
      have hin : ∀ y : ℝ,
          ((if (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 0 then Real.sin (2 * Real.pi * y) else 0) +
            (if (1 : Fin 2) = 0 ∧ (1 : Fin 2) = 0 then Real.sin (2 * Real.pi * y) else 0)) =
            Real.sin (2 * Real.pi * y) := fun y => by
        rw [if_pos (show (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 0 from ⟨rfl, rfl⟩),
          if_neg (show ¬ ((1 : Fin 2) = 0 ∧ (1 : Fin 2) = 0) by decide), add_zero]
      have hs : (∫ y in (0 : ℝ)..1, Real.sin (2 * Real.pi * y)) = 0 := by
        rw [intervalIntegral.integral_comp_mul_left Real.sin
            (mul_ne_zero two_ne_zero Real.pi_ne_zero), integral_sin, mul_zero, mul_one,
          Real.cos_zero, Real.cos_two_pi, sub_self, smul_zero]
      rw [funext hin, hs, intervalIntegral.integral_zero]
  have hs : (if (0 : Fin 2) = 0 then
        -(if (1 : Fin 2) = 0 ∧ (1 : Fin 2) = 0 then Real.sin (2 * Real.pi * (1 / 4 : ℝ)) else 0)
      else (if (0 : Fin 2) = 0 ∧ (1 : Fin 2) = 0 then Real.sin (2 * Real.pi * (1 / 4 : ℝ)) else 0)) =
      (if (1 : Fin 2) = 0 then
        -(if (1 : Fin 2) = 0 ∧ (0 : Fin 2) = 0 then Real.sin (2 * Real.pi * (1 / 4 : ℝ)) else 0)
      else (if (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 0 then Real.sin (2 * Real.pi * (1 / 4 : ℝ)) else 0)) :=
    (H _ hflat).2.2.1 0 1 (0, 1 / 4)
  have e : 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 := by ring
  rw [if_pos (show (0 : Fin 2) = 0 from rfl),
    if_neg (show ¬ ((1 : Fin 2) = 0 ∧ (1 : Fin 2) = 0) by decide),
    if_neg (show ¬ ((1 : Fin 2) = 0) by decide),
    if_pos (show (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 0 from ⟨rfl, rfl⟩), neg_zero, e,
    Real.sin_pi_div_two] at hs
  exact zero_ne_one hs
