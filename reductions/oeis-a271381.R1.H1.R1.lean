import OMAReductions.R_oeis_a271381_R1

-- Reduction oeis-a271381.R1.H1.R1 of step oeis-a271381.R1.H1
-- Credit: @para1lel

namespace OMA.R_oeis_a271381_R1_H1_R1

-- Sixth-power-free inputs, except for the genuine gap at 23.
def H1 : Prop := ∀ n : ℕ, n ≠ 23 → (∀ p : ℕ, p.Prime → ¬ p ^ 6 ∣ n) →
  ∃ u v x y : ℕ, x ≤ y ∧ (2*u)^2 + v^2 + x^3 + y^3 = n

-- The first multiples above the exceptional input on each prime scaling ray.
def H2 : Prop := ∀ p : ℕ, p.Prime →
  ∃ u v x y : ℕ, x ≤ y ∧ (2*u)^2 + v^2 + x^3 + y^3 = p^6 * 23

theorem descent (h₁ : H1) (h₂ : H2) (n : ℕ) (hn : 0 < n) (hne : n ≠ 23) :
    ∃ u v x y : ℕ, x ≤ y ∧ (2*u)^2 + v^2 + x^3 + y^3 = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hf : ∀ p : ℕ, p.Prime → ¬ p ^ 6 ∣ n
    · exact h₁ n hne hf
    push_neg at hf
    obtain ⟨p, hp, m, rfl⟩ := hf
    by_cases hm : m = 23
    · subst m
      exact h₂ p hp
    have hmpos : 0 < m := Nat.pos_of_mul_pos_left hn
    have hpow : 1 < p^6 := one_lt_pow₀ hp.one_lt (by decide)
    have hlt : m < p^6*m := by simpa using Nat.mul_lt_mul_of_pos_right hpow hmpos
    obtain ⟨u, v, x, y, hxy, he⟩ := ih m hlt hmpos hm
    refine ⟨p^3*u, p^3*v, p^2*x, p^2*y, Nat.mul_le_mul_left _ hxy, ?_⟩
    rw [← he]
    ring

theorem main : H1 → H2 → OMA.R_oeis_a271381_R1.H1 := by
  intro h₁ h₂ n hn
  obtain ⟨u, v, x, y, hxy, he⟩ := descent h₁ h₂ n (by omega) (by omega)
  have hr : n - (x^3 + y^3) = (2*u)^2 + v^2 := by omega
  refine ⟨x, y, hxy, by omega, ?_, ?_⟩
  · rw [hr, show (2*u)^2 + v^2 = v^2 + 4*u^2 by ring, Nat.add_mul_mod_self_left,
      Nat.pow_mod]
    have hv := Nat.mod_lt v (by decide : 0 < 4)
    interval_cases v % 4 <;> decide
  · exact Nat.eq_sq_add_sq_iff.mp ⟨2*u, v, hr⟩

end OMA.R_oeis_a271381_R1_H1_R1
