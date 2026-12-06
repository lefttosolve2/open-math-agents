import OMAStatements.S_mo_476014

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476014.main) := by
  intro h
  have := (h (1/2) (fun x => 1 + x + √x) (fun x => 1 + x) 1 2 (by norm_num) (by norm_num)
    (fun x _ => by positivity) (fun x hx y hy u h0 h1 => by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      have := Real.le_sqrt_self_iff.2 h1.le
      have : 1 - u ≤ √(1 - u) := Real.le_sqrt_self_iff.2 (by linarith)
      have : √(u * x + (1 - u) * y) ≤ √u * √x + √(1 - u) * √y := by
        rw [← Real.sqrt_mul h0.le, ← Real.sqrt_mul (by linarith), Real.sqrt_le_iff]
        refine ⟨by positivity, ?_⟩
        nlinarith [Real.sq_sqrt (mul_nonneg h0.le hx.le), Real.sq_sqrt (mul_nonneg (sub_nonneg.2 h1.le) hy.le),
          mul_nonneg (Real.sqrt_nonneg (u * x)) (Real.sqrt_nonneg ((1 - u) * y))]
      nlinarith) (fun x _ => by positivity)
    ((convexOn_const 1 (convex_Ioi 0)).add (convexOn_id (convex_Ioi 0))) (by norm_num) (by norm_num)
    (fun x hx => by constructor <;> nlinarith [Real.sq_sqrt hx.le, Real.sqrt_nonneg x])).2
    (Set.mem_Ioi.2 one_pos) (show (9:ℝ) ∈ Set.Ioi 0 by norm_num) one_half_pos.le one_half_pos.le (add_halves 1)
  norm_num [show √9 = 3 by rw [show (9:ℝ) = 3 ^ 2 by norm_num]; simp] at this
  linarith [Real.lt_sqrt_of_sq_lt (show (2:ℝ) ^ 2 < 5 by norm_num)]
