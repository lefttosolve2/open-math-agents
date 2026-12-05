import OMAStatements.S_mo_256854

theorem OMA.solution : type_of% @OMA.S_mo_256854.main := by
  intro x y h
  by_contra hx
  set N : ℤ := 9 * x ^ 5 - 54 * x ^ 3 + 2 * x ^ 2 - 27 * x with hN
  have h9 : (3 * y) ^ 2 = (N : ℚ) := by rw [mul_pow, h, hN]; push_cast; ring
  have hden : (3 * y).den = 1 := by
    have h1 : ((3 * y) ^ 2).den = 1 := by rw [h9]; simp
    rw [Rat.den_pow] at h1
    exact (pow_eq_one_iff.mp h1).resolve_right (by norm_num)
  set z := (3 * y).num with hz
  have hzq : ((z : ℚ)) = 3 * y := Rat.coe_int_num_of_den_eq_one hden
  have hz2 : z ^ 2 = N := by
    have : ((z ^ 2 : ℤ) : ℚ) = (N : ℚ) := by push_cast; rw [hzq]; exact h9
    exact_mod_cast this
  have hmod : ((z : ZMod 3)) ^ 2 = 2 * ((x : ZMod 3)) ^ 2 := by
    have := congrArg (fun t : ℤ => (t : ZMod 3)) hz2
    simp only [hN] at this
    push_cast at this
    rw [this]
    have h3 : (3 : ZMod 3) = 0 := rfl
    have h9' : (9 : ZMod 3) = 0 := rfl
    have h54 : (54 : ZMod 3) = 0 := rfl
    have h27 : (27 : ZMod 3) = 0 := rfl
    rw [h9', h54, h27]
    ring
  have hx3 : (x : ZMod 3) ≠ 0 := by
    rw [ne_eq, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hx
  have key : ∀ a b : ZMod 3, b ≠ 0 → a ^ 2 ≠ 2 * b ^ 2 := by decide
  exact key _ _ hx3 hmod
