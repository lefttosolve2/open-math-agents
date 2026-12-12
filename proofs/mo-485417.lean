import OMAStatements.S_mo_485417
import Mathlib

-- Problem: mo-485417
-- Upstream: https://mathoverflow.net/questions/485417
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_485417

theorem OMA.solution : type_of% @OMA.S_mo_485417.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro X _ x y z hxy hxz
    have ha := dist_pos.mpr hxy
    have hb := dist_pos.mpr hxz
    have hc : 0 ≤ dist y z := dist_nonneg
    have ht := dist_triangle y x z
    rw [dist_comm y x] at ht
    have hd := abs_dist_sub_le y z x
    rw [dist_comm y x, dist_comm z x] at hd
    set a := dist x y
    set b := dist x z
    set c := dist y z
    have hp : 0 < 2 * a * b := by positivity
    have hl : -1 ≤ compCos a b c := by
      apply (le_div_iff₀ hp).2
      nlinarith [pow_le_pow_left₀ hc ht 2]
    have hu : compCos a b c ≤ 1 := by
      apply (div_le_iff₀ hp).2
      have h := pow_le_pow_left₀ (abs_nonneg _) hd 2
      rw [sq_abs] at h
      linarith
    refine ⟨hl, hu, Real.arccos_nonneg _, Real.arccos_le_pi _, ?_⟩
    let t := compAngle a b c
    have hcos : Real.cos t * (2 * a * b) = a ^ 2 + b ^ 2 - c ^ 2 := by
      rw [show Real.cos t = compCos a b c from Real.cos_arccos hl hu]
      exact div_mul_cancel₀ _ hp.ne'
    refine ⟨(a, 0), (b * Real.cos t, b * Real.sin t), ?_, ?_, ?_⟩
    · simp [euclidDist2, Real.sqrt_sq ha.le]
    · apply (Real.sqrt_eq_iff_mul_self_eq_of_pos hb).2
      symm
      change (0 - b * Real.cos t)^2 + (0 - b * Real.sin t)^2 = b * b
      linear_combination b ^ 2 * Real.sin_sq_add_cos_sq t
    · change Real.sqrt ((a - b * Real.cos t)^2 + (0 - b * Real.sin t)^2) = c
      rw [show (a - b * Real.cos t)^2 + (0 - b * Real.sin t)^2 = c^2 by
            linear_combination b ^ 2 * Real.sin_sq_add_cos_sq t - hcos,
          Real.sqrt_sq hc]
  · intro a b d c ha hb hd h
    apply Real.antitone_arccos
    exact div_le_div_of_nonneg_right (sub_le_sub_left (pow_le_pow_left₀ hd h 2) _)
      (by positivity)
  · intro X _ k hk o p α h hs
    exact sub_nonneg.mpr ((Finset.sum_le_sum fun i _ => h i).trans hs)
  · intro X V _ _ f ε η he _ net approx
    refine ⟨{p | dist p.1 (f p.2) ≤ ε}, net, fun v => ⟨f v, ?_⟩, ?_⟩
    · simpa using he
    · intro x y u v hx hy
      change dist x (f u) ≤ ε at hx
      change dist y (f v) ≤ ε at hy
      have h₁ := abs_le.mp (abs_dist_sub_le x (f u) y)
      have h₂ := abs_le.mp (abs_dist_sub_le y (f v) (f u))
      rw [dist_comm y (f u), dist_comm (f v) (f u)] at h₂
      have h₃ := abs_le.mp (approx u v)
      apply abs_le.mpr
      constructor <;> linarith
  · intro u v hu hv
    have unit : ∀ w, euclidNorm3 w = 1 → dot3 w w = 1 := by
      intro w hw
      have h : 0 ≤ dot3 w w := by
        unfold dot3
        nlinarith [sq_nonneg (w 0), sq_nonneg (w 1), sq_nonneg (w 2)]
      unfold euclidNorm3 at hw
      rw [← Real.sq_sqrt h, hw, one_pow]
    have a := unit u hu
    have b := unit v hv
    unfold dot3 at a b
    have hl : -1 ≤ dot3 u v := by
      unfold dot3
      linarith [sq_nonneg (u 0 + v 0), sq_nonneg (u 1 + v 1), sq_nonneg (u 2 + v 2)]
    have hr : dot3 u v ≤ 1 := by
      unfold dot3
      linarith [sq_nonneg (u 0 - v 0), sq_nonneg (u 1 - v 1), sq_nonneg (u 2 - v 2)]
    set d := sphereDist u v
    have hd : 0 ≤ d / 2 := div_nonneg (Real.arccos_nonneg _) (by norm_num)
    have hpi : d ≤ Real.pi := Real.arccos_le_pi _
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi hd (by linarith)
    have hc := Real.cos_two_mul_eq_one_sub (d / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
        show Real.cos d = dot3 u v from Real.cos_arccos hl hr] at hc
    have he : euclidNorm3 (fun i => u i - v i) = 2 * Real.sin (d / 2) := by
      unfold euclidNorm3
      refine Eq.trans (congrArg Real.sqrt ?_) (Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sin (d / 2)))
      unfold dot3 at hc ⊢
      linarith
    refine ⟨hl, hr, he, ?_⟩
    rw [he]
    constructor
    · linarith [Real.sin_le hd]
    · linarith [Real.sin_ge_sub_cube hd]
