import OMAReductions.R_OeisA232616_conjecture_3_R1_H1_R1_H1_R1

-- Step OeisA232616.conjecture_3.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction OeisA232616.conjecture_3.R1.H1.R1.H1.R1

/-! n = 1 mod 4 gives x^n = x mod 5, so x^n + n = x + n is 2 or 3 mod 5, while squares are 0, 1 or 4 mod 5. -/

theorem OMA.a232616_pow_mod_three (x t : ℕ) : x ^ (2 * t + 1) % 3 = x % 3 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 2 * (t + 1) + 1 = (2 * t + 1) + 2 by ring, pow_add, Nat.mul_mod, ih, Nat.pow_mod]
    have h : x % 3 < 3 := Nat.mod_lt _ (by norm_num)
    generalize x % 3 = s at h ⊢
    interval_cases s <;> simp

theorem OMA.a232616_pow_mod_five (x t : ℕ) : x ^ (4 * t + 1) % 5 = x % 5 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [show 4 * (t + 1) + 1 = (4 * t + 1) + 4 by ring, pow_add, Nat.mul_mod, ih, Nat.pow_mod]
    have h : x % 5 < 5 := Nat.mod_lt _ (by norm_num)
    generalize x % 5 = s at h ⊢
    interval_cases s <;> simp

theorem OMA.a232616_sq_mod_three (z : ℕ) : z ^ 2 % 3 = 0 ∨ z ^ 2 % 3 = 1 := by
  rw [Nat.pow_mod]
  have h : z % 3 < 3 := Nat.mod_lt _ (by norm_num)
  generalize z % 3 = s at h ⊢
  interval_cases s <;> simp

theorem OMA.a232616_sq_mod_five (z : ℕ) : z ^ 2 % 5 = 0 ∨ z ^ 2 % 5 = 1 ∨ z ^ 2 % 5 = 4 := by
  rw [Nat.pow_mod]
  have h : z % 5 < 5 := Nat.mod_lt _ (by norm_num)
  generalize z % 5 = s at h ⊢
  interval_cases s <;> simp

theorem OMA.solution : OMA.R_OeisA232616_conjecture_3_R1_H1_R1_H1_R1.H2 := by
  intro x z n _ _ _ _ _ h8 h5 h
  obtain ⟨t, rfl⟩ : ∃ t, n = 4 * t + 1 := ⟨n / 4, by omega⟩
  have e := OMA.a232616_pow_mod_five x t
  have s := OMA.a232616_sq_mod_five z
  omega
