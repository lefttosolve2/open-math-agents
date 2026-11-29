import OMAStatements.S_oeis_a337993
import Mathlib

namespace OMA.R_oeis_a337993_R1

open OMA.S_oeis_a337993

/-- Eventually sigma(k) + k/Pi^2 + 1 lies below the Lagarias quantity H(k) + exp(H(k)) log H(k). -/
def H1 : Prop := ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
  (ArithmeticFunction.sigma 1 k : ℝ) + (k : ℝ) / Real.pi ^ 2 + 1 ≤
    H k + Real.exp (H k) * Real.log (H k)

/-- If y + 1 ≤ x then y < floor x. -/
def H2 : Prop := ∀ x y : ℝ, y + 1 ≤ x → y < ((⌊x⌋ : ℤ) : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337993.main := by
  intro h1 h2
  obtain ⟨N, hN⟩ := h1
  apply (Set.finite_lt_nat N).subset
  intro k hk
  simp only [Set.mem_setOf_eq] at hk ⊢
  by_contra hc
  push_neg at hc
  have := h2 _ _ (hN k hc)
  unfold L at hk
  linarith [hk.2]

end OMA.R_oeis_a337993_R1
