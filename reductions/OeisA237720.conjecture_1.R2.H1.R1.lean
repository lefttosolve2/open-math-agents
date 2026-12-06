import OMAReductions.R_OeisA237720_conjecture_1_R2

namespace OMA.R_OeisA237720_conjecture_1_R2_H1_R1

/-- The two small bounded prime-gap estimates. -/
def H1 : Prop :=
  (∀ x : ℕ, 2 ≤ x → x ≤ 1024 → ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ p + 20) ∧
  (∀ x : ℕ, 2 ≤ x → x ≤ 10000 → ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ p + 40)

/-- The prime-gap estimate through one million. -/
def H2 : Prop :=
  ∀ x : ℕ, 2 ≤ x → x ≤ 1000000 → ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ p + 114

/-- The remaining larger interval. -/
def H3 : Prop :=
  ∀ x : ℕ, 2 ≤ x → x ≤ 3 * 10 ^ 18 → ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ x ≤ p + 1600

theorem main : H1 → H2 → H3 → OMA.R_OeisA237720_conjecture_1_R2.H1 := by
  intro small medium large
  exact ⟨small.1, small.2, medium, large⟩

end OMA.R_OeisA237720_conjecture_1_R2_H1_R1
