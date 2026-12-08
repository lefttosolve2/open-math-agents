import OMAStatements.S_mo_178972

open OMA.S_mo_178972

theorem OMA.solution : type_of% @OMA.S_mo_178972.main := by
  let b := fun x : ℝ => x/4 - x^2/16
  let w := fun x : ℝ => 16*(2*x-1)^2
  let y := fun k x : ℝ => b x + k*(1+w x)/(1+k*w x)
  have hw x : 0 ≤ w x := by dsimp [w]; positivity
  refine ⟨fun x t => t - b x, fun x t => w x * (t-b x) - (1+w x), y, fun k hk x _ t => ?_, fun k hk => ?_, fun h => ?_, fun h => ?_⟩
  · have hd : 0 < 1 + k*w x := by nlinarith [mul_nonneg hk.1 (hw x)]
    dsimp [y]
    field_simp [hd.ne']; constructor <;> intro h <;> linarith only [h]
  · have he : y k = fun x => b x + k := by
      funext x
      rcases hk with rfl | rfl <;> simp [y, show 1+w x ≠ 0 by linarith [hw x]]
    rw [he]
    constructor
    · intro x hx z hz h
      dsimp [b]
      have hpos := mul_pos (sub_pos.mpr h) (show 0 < 4-x-z by linarith [hx.2,hz.2])
      nlinarith
    · refine ⟨convex_Icc _ _, ?_⟩
      intro x hx z hz hne a c ha hc hac
      simp only [smul_eq_mul]
      obtain rfl : c = 1-a := by linarith
      have hp := mul_pos (mul_pos ha hc) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
      dsimp [b]
      nlinarith only [hp]
  · have hh := h (a:=0) (b:=1/2) (by norm_num) (by norm_num) (by norm_num)
    norm_num [y,b,w] at hh
  · have hh := h.2 (by norm_num : (0:ℝ) ∈ Set.Icc 0 1) (by norm_num : (1:ℝ) ∈ Set.Icc 0 1) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    norm_num [smul_eq_mul,y,b,w] at hh
