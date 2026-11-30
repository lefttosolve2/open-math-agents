import OMAStatements.S_mo_266525

open OMA.S_mo_266525

theorem OMA.solution : type_of% @OMA.S_mo_266525.main := by
  have hrec : ∀ n : ℕ, 1 ≤ n → 4 * ((n : ℝ) + 1) ^ 2 * a (n + 1) = 4 * (n : ℝ) ^ 2 * a n + a (n + 1) := by
    intro n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnh : (n : ℝ) + 1 / 2 ≠ 0 := by positivity
    have hG : Real.Gamma ((n : ℝ) + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    dsimp only [a]; push_cast
    rw [Real.Gamma_add_one hn0, show (n : ℝ) + 1 + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 by ring,
      Real.Gamma_add_one hnh]
    field_simp; ring
  refine ⟨hrec, fun n hn => Nat.le_induction ?_ (fun k hk ih => ?_) n hn⟩
  · simp only [Finset.Icc_self, Finset.sum_singleton, a, Nat.cast_one, Real.Gamma_one]
    rw [show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq, div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp; ring
  · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih]
    have h := hrec k hk; push_cast at h ⊢; linarith
