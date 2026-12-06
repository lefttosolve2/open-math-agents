import OMAStatements.S_mo_471803
import Mathlib

/-!
# Nonexistence of smooth speed/scale densities for a Lipschitz volatility (MathOverflow 471803)

Takes `σ x = 1 + |x|`, which is `1`-Lipschitz and bounded below by `1`. If smooth `m, p`
satisfied `m x * p x * (1 + |x|)^2 = 2`, then `f := fun x => m x * p x` would be differentiable
at `0` with `f x = 2 / (1 + x)^2` on `[0, ∞)` (giving right derivative `-4`) and
`f x = 2 / (1 - x)^2` on `(-∞, 0]` (giving left derivative `+4`), a contradiction.
-/

theorem OMA.solution : type_of% @OMA.S_mo_471803.main := by
  refine ⟨fun x => 1 + |x|, ?_, fun x => by linarith [abs_nonneg x], ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    simpa [Real.dist_eq, add_sub_add_left_eq_sub] using abs_abs_sub_abs_le_abs_sub x y
  · rintro ⟨m, p, hm, hp, hmp⟩
    let f : ℝ → ℝ := fun x => m x * p x
    have hf : DifferentiableAt ℝ f 0 :=
      (hm.differentiable (by simp)).differentiableAt.mul
        (hp.differentiable (by simp)).differentiableAt
    have hpos : ∀ x : ℝ, (1 + |x|) ^ 2 ≠ 0 := fun x =>
      pow_ne_zero 2 (by linarith [abs_nonneg x])
    have heq : ∀ x, f x = 2 / (1 + |x|) ^ 2 := fun x => by
      dsimp [f]
      exact eq_div_of_mul_eq (hpos x) (hmp x)
    have hr : HasDerivWithinAt f (-4) (Set.Ici 0) 0 := by
      have h1 : HasDerivWithinAt (fun x : ℝ => 2 / (1 + x) ^ 2) (-4) (Set.Ici 0) 0 := by
        have hd : HasDerivAt (fun x : ℝ => 2 / (1 + x) ^ 2)
            ((0 * (1 + (0 : ℝ)) ^ 2 - 2 * (2 * (1 + 0) ^ 1 * 1)) / ((1 + 0) ^ 2) ^ 2) 0 := by
          refine HasDerivAt.div (hasDerivAt_const 0 2) ?_ (by norm_num)
          exact ((hasDerivAt_id 0).const_add 1).pow 2
        norm_num at hd
        exact hd.hasDerivWithinAt
      refine h1.congr (fun x hx => ?_) ?_
      · rw [heq x, abs_of_nonneg hx]
      · rw [heq 0]; norm_num
    have hl : HasDerivWithinAt f 4 (Set.Iic 0) 0 := by
      have h1 : HasDerivWithinAt (fun x : ℝ => 2 / (1 - x) ^ 2) 4 (Set.Iic 0) 0 := by
        have hd : HasDerivAt (fun x : ℝ => 2 / (1 - x) ^ 2)
            ((0 * (1 - (0 : ℝ)) ^ 2 - 2 * (2 * (1 - 0) ^ 1 * (-1))) / ((1 - 0) ^ 2) ^ 2) 0 := by
          refine HasDerivAt.div (hasDerivAt_const 0 2) ?_ (by norm_num)
          exact ((hasDerivAt_id 0).const_sub 1).pow 2
        norm_num at hd
        exact hd.hasDerivWithinAt
      refine h1.congr (fun x hx => ?_) ?_
      · rw [heq x, abs_of_nonpos hx]; ring_nf
      · rw [heq 0]; norm_num
    have hdf := hf.hasDerivAt
    have h4 : (-4 : ℝ) = deriv f 0 :=
      (hr.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
        (hdf.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0))
    have h4' : (4 : ℝ) = deriv f 0 :=
      (hl.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
        (hdf.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0))
    linarith
