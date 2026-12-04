import OMAReductions.R_AmicableNumbers_relatively_prime_amicable_R1

-- Proof of AmicableNumbers.relatively_prime_amicable.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `AmicableNumbers.relatively_prime_amicable.R1.H1`

Proves for any coprime amicable pair `(a, b)`:
1. `a ≠ 0`, `b ≠ 0`, `a ≠ 1`, `b ≠ 1` (since `σ 1 0 = 0`, `σ 1 1 = 1`, and `a ≠ b`).
2. `¬ a.Prime` and `¬ b.Prime` (since `a.Prime → σ 1 a = a + 1 = a + b → b = 1`).
3. Consequently `4 ≤ a` and `4 ≤ b`, and by multiplicativity of `σ 1`,
   `σ 1 (a * b) = σ 1 a * σ 1 b = (a + b) ^ 2`.
-/

namespace OMA.P_AmicableNumbers_relatively_prime_amicable_R1_H1

open scoped ArithmeticFunction.sigma

lemma amicable_ge_four_and_not_prime {a b : ℕ} (h : IsAmicable a b) :
    4 ≤ a ∧ ¬ a.Prime := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    have h1 := h.left
    simp at h1
    exact h.ne (by omega)
  have hb0 : b ≠ 0 := by
    rintro rfl
    have h2 := h.right
    simp at h2
    exact h.ne (by omega)
  have ha1 : a ≠ 1 := by
    rintro rfl
    have h1 := h.left
    simp at h1
    exact hb0 h1
  have hb1 : b ≠ 1 := by
    rintro rfl
    have h2 := h.right
    simp at h2
    exact ha0 h2
  have hnotp : ¬ a.Prime := by
    intro hp
    have h1 := h.left
    rw [ArithmeticFunction.sigma_apply, hp.divisors] at h1
    simp only [Finset.sum_pair hp.ne_one.symm, pow_one] at h1
    omega
  refine ⟨?_, hnotp⟩
  by_contra hlt
  have hle : a ≤ 3 := by omega
  interval_cases a
  · exact ha0 rfl
  · exact ha1 rfl
  · exact hnotp Nat.prime_two
  · exact hnotp Nat.prime_three

end OMA.P_AmicableNumbers_relatively_prime_amicable_R1_H1

open scoped ArithmeticFunction.sigma in
theorem OMA.solution : OMA.R_AmicableNumbers_relatively_prime_amicable_R1.H1 := by
  intro a b h hcop
  have ha := OMA.P_AmicableNumbers_relatively_prime_amicable_R1_H1.amicable_ge_four_and_not_prime h
  have hsym : IsAmicable b a := ⟨by rw [add_comm]; exact h.right, by rw [add_comm]; exact h.left, h.ne.symm⟩
  have hb := OMA.P_AmicableNumbers_relatively_prime_amicable_R1_H1.amicable_ge_four_and_not_prime hsym
  refine ⟨ha.1, hb.1, ha.2, hb.2, ?_⟩
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop, h.left, h.right, sq]
