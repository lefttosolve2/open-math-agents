import OMAReductions.R_oeis_a328418_R1

-- Credit: @eltociear
-- Dirichlet's theorem (Nat.forall_exists_prime_gt_and_modEq) gives a prime p > 1 with
-- p ≡ 2g - 1 (mod 2g) (2g - 1 is coprime to 2g); then 2g ∣ p + 1, so p = 2g·x - 1 with x > 0.

theorem OMA.solution : OMA.R_oeis_a328418_R1.H1 := by
  intro g hg
  have hq : 2 * g ≠ 0 := by omega
  have hcop : (2 * g - 1).Coprime (2 * g) := by
    have h1 : 2 * g = (2 * g - 1) + 1 := by omega
    rw [h1]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  obtain ⟨p, hp1, hp, hmod⟩ := Nat.forall_exists_prime_gt_and_modEq 1 hq hcop
  have hdvd : 2 * g ∣ p + 1 := by
    have h2 : (p + 1) % (2 * g) = 0 := by
      rw [Nat.add_mod, hmod, Nat.mod_eq_of_lt (show 2 * g - 1 < 2 * g by omega)]
      rw [show 2 * g - 1 + 1 % (2 * g) = 2 * g by
        rw [Nat.mod_eq_of_lt (show 1 < 2 * g by omega)]; omega]
      exact Nat.mod_self _
    exact Nat.dvd_of_mod_eq_zero h2
  obtain ⟨x, hx⟩ := hdvd
  refine ⟨x, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos x with h | h
    · rw [h] at hx; omega
    · exact h
  · have : 2 * (g * x) - 1 = p := by rw [← mul_assoc, ← hx]; omega
    rw [this]; exact hp
