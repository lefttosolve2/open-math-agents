import OMAStatements.S_mo_467195

-- Credit: @Oceanswave
/-! Direct proof of `mo-467195`: induction showing `u_n = (x - n c) - ⌈x - n c⌉ + 1` via `Int.ceil_eq_iff`. -/

theorem OMA.solution : type_of% @OMA.S_mo_467195.main := by
  intro c x u hc0 hc1 hx0 hx1 hu0 hle hgt n
  induction n with
  | zero =>
    have h1 : ⌈x⌉ = 1 := Int.ceil_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; exact hx1⟩
    rw [hu0, Nat.cast_zero, zero_mul, sub_zero, h1, Int.cast_one]; ring
  | succ n ih =>
    have hk : (⌈x - (n : ℝ) * c⌉ : ℝ) - 1 < x - (n : ℝ) * c ∧ x - (n : ℝ) * c ≤ (⌈x - (n : ℝ) * c⌉ : ℝ) := Int.ceil_eq_iff.mp rfl
    have hshift : x - ((n + 1 : ℕ) : ℝ) * c = x - (n : ℝ) * c - c := by push_cast; ring
    rcases le_or_gt (u n) c with h | h
    · have hc' : ⌈x - ((n + 1 : ℕ) : ℝ) * c⌉ = ⌈x - (n : ℝ) * c⌉ - 1 :=
        Int.ceil_eq_iff.mpr ⟨by rw [hshift, Int.cast_sub, Int.cast_one]; linarith [hk.1], by rw [hshift, Int.cast_sub, Int.cast_one]; linarith [ih]⟩
      rw [hle n h, ih, hc', Int.cast_sub, Int.cast_one, hshift]; ring
    · have hc' : ⌈x - ((n + 1 : ℕ) : ℝ) * c⌉ = ⌈x - (n : ℝ) * c⌉ :=
        Int.ceil_eq_iff.mpr ⟨by rw [hshift]; linarith [ih], by rw [hshift]; linarith [hk.2]⟩
      rw [hgt n h, ih, hc', hshift]; ring
