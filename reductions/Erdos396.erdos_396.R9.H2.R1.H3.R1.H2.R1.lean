import OMAReductions.R_Erdos396_erdos_396_R9_H2_R1_H3_R1

namespace OMA.R_Erdos396_erdos_396_R9_H2_R1_H3_R1_H2_R1

-- The same window must have sufficient digit-sum surplus in every prime base.
def H1 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ n : ℕ, d ≤ n ∧ ∀ p : ℕ, p.Prime →
    d + (Nat.digits p n).sum + (Nat.digits p (2 * n)).sum ≤
      2 * (Nat.digits p (n + d)).sum + (Nat.digits p (n - d)).sum

-- Legendre's formula for a quotient of two factorials.
def H2 : Prop :=
  ∀ n d p : ℕ, p.Prime →
    (p - 1) * ((n + d).descFactorial d).factorization p +
      (Nat.digits p (n + d)).sum = d + (Nat.digits p n).sum

-- Digit sums of two complementary parts give the valuation of a binomial.
def H3 : Prop :=
  ∀ a b p : ℕ, p.Prime →
    (p - 1) * ((a + b).choose a).factorization p + (Nat.digits p (a + b)).sum =
      (Nat.digits p a).sum + (Nat.digits p b).sum

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R9_H2_R1_H3_R1.H2 := by
  intro hex hwindow hbin d hd
  obtain ⟨n, hn, hdigits⟩ := hex d hd
  refine ⟨n, hn, (Nat.factorization_le_iff_dvd
    (Nat.descFactorial_pos.mpr (by omega)).ne' (Nat.choose_pos (by omega)).ne').1 ?_⟩
  intro p
  by_cases hp : p.Prime
  · have h₁ := hwindow n d p hp
    have h₂ := hbin (n - d) (n + d) p hp
    rw [show n - d + (n + d) = 2 * n by omega] at h₂
    have h₃ := hdigits p hp
    exact Nat.le_of_mul_le_mul_left (by omega :
      (p - 1) * ((n + d).descFactorial d).factorization p ≤
      (p - 1) * ((2 * n).choose (n - d)).factorization p) (by have := hp.two_le; omega)
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end OMA.R_Erdos396_erdos_396_R9_H2_R1_H3_R1_H2_R1
