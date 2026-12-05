import OMAStatements.S_mo_369262

theorem OMA.solution : type_of% @OMA.S_mo_369262.main := by
  intro f x
  have hd : ∀ y : ℝ, deriv f y = 4 * y := by
    intro y
    have h : HasDerivAt (fun x : ℝ => 2 * x ^ 2) (2 * (↑2 * y ^ (2 - 1) * 1)) y :=
      ((hasDerivAt_id y).pow 2).const_mul 2
    rw [h.deriv]
    norm_num
    ring
  refine ⟨fun y => by simp only [f]; nlinarith [sq_nonneg y], by simp [x], fun n => ?_, fun C hC => ?_⟩
  · rw [hd]
    simp only [x, pow_succ]
    ring
  · refine ⟨⌈C ^ 2⌉₊, ?_⟩
    set n := ⌈C ^ 2⌉₊
    have h1 : C ^ 2 < (n : ℝ) + 1 := by
      have := Nat.le_ceil (C ^ 2)
      linarith
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hs : C < Real.sqrt ((n : ℝ) + 1) := by
      rw [show C = Real.sqrt (C ^ 2) from (Real.sqrt_sq hC.le).symm]
      exact Real.sqrt_lt_sqrt (by positivity) h1
    have hss : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = (n : ℝ) + 1 :=
      Real.mul_self_sqrt hpos.le
    have h3 : ((n : ℝ) + 1) ≤ 3 ^ n := by
      have : n + 1 ≤ 3 ^ n := Nat.lt_pow_self (by norm_num)
      exact_mod_cast this
    have hx : |x n| = 3 ^ n := by simp [x, abs_pow]
    rw [hx]
    have hsq : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hpos
    calc C * Real.sqrt ((n : ℝ) + 1) < Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) :=
          mul_lt_mul_of_pos_right hs hsq
      _ = (n : ℝ) + 1 := hss
      _ ≤ 3 ^ n := h3
