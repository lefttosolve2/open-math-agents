import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R3_H1_R1

theorem erdos40_step_aux (F : ℕ → ℕ) (C J : ℕ) (hF : ∀ j ≥ J, 2 ^ j ≤ C * F j) :
    ∃ D : ℕ, 0 < D ∧ ∀ t : ℕ, ∃ j ≥ t, 2 ^ j ≤ D * (F (j+1) - F j) := by
  have hC : 0 < C := by
    rcases Nat.eq_zero_or_pos C with h | h
    · have h0 := hF J le_rfl
      rw [h, zero_mul] at h0
      have := Nat.one_le_two_pow (n := J)
      omega
    · exact h
  refine ⟨2 * C, by omega, ?_⟩
  intro t
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  set s := max t J with hs
  have key : ∀ n, 2 * C * F (s + n) ≤ 2 * C * F s + 2 ^ (s + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := hcon (s + n) (by omega)
      have h2 : F (s + n + 1) ≤ F (s + n) + (F (s + n + 1) - F (s + n)) := by omega
      have h3 := Nat.mul_le_mul_left (2 * C) h2
      rw [mul_add] at h3
      have hp : 2 ^ (s + (n + 1)) = 2 * 2 ^ (s + n) := by
        rw [show s + (n + 1) = (s + n) + 1 by omega, pow_succ]; ring
      rw [show s + (n + 1) = s + n + 1 by omega, hp] at *
      omega
  have n_def := Nat.lt_two_pow_self (n := 2 * C * F s)
  have hJ := hF (s + 2 * C * F s) (by omega)
  have hk := key (2 * C * F s)
  have hmono : 2 ^ (2 * C * F s) ≤ 2 ^ (s + 2 * C * F s) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hmul := Nat.mul_le_mul_left 2 hJ
  rw [← mul_assoc] at hmul
  omega

theorem OMA.solution : OMA.R_Erdos40_erdos_40_variants_weaker_R3_H1_R1.H1 := by
  unfold OMA.R_Erdos40_erdos_40_variants_weaker_R3_H1_R1.H1
  exact erdos40_step_aux
