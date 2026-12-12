import OMAReductions.R_mo_152889_R2

/-!
# Jagy's forms of discriminant 232 at numbers divisible by 3 exactly once

Source: https://mathoverflow.net/questions/152889
Parent: https://lefttosolve.com/p/mo-152889.R2.H2
Credit: @czm111111

Separate the four local behaviours at 5. On the nonsquare classes the
transfer uses two rotations with trace 3/5. When 25 divides the value,
a cover by six integral domains of rational isometries in each direction
suffices without any condition at 2 or 3. The two remaining questions
concern valuation one at 5 and square units modulo 5.
-/

namespace OMA.R_mo_152889_R2_H2_R1

open OMA.S_mo_152889

/-- The nonsquare units modulo 5. -/
def H1 : Prop :=
  ∀ n : ℤ, n % 6 = 3 → (n % 5 = 2 ∨ n % 5 = 3) → (n ∈ Rep Q₁ ↔ n ∈ Rep Q₂)

/-- This transfer applies also outside the original progression. -/
def H2 : Prop :=
  ∀ n : ℤ, 25 ∣ n → (n ∈ Rep Q₁ ↔ n ∈ Rep Q₂)

/-- The values divisible by 5 exactly once. -/
def H3 : Prop :=
  ∀ n : ℤ, Odd n → 3 ∣ n → ¬ 9 ∣ n → 5 ∣ n → ¬ 25 ∣ n →
    (n ∈ Rep Q₁ ↔ n ∈ Rep Q₂)

/-- The square units modulo 5. -/
def H4 : Prop :=
  ∀ n : ℤ, Odd n → 3 ∣ n → ¬ 9 ∣ n → (n % 5 = 1 ∨ n % 5 = 4) →
    (n ∈ Rep Q₁ ↔ n ∈ Rep Q₂)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_152889_R2.H2 := by
  intro h₁ h₂ h₃ h₄ n ho ht hn
  by_cases h : 5 ∣ n
  · by_cases h' : 25 ∣ n
    · exact h₂ n h'
    · exact h₃ n ho ht hn h h'
  by_cases hs : n % 5 = 1 ∨ n % 5 = 4
  · exact h₄ n ho ht hn hs
  obtain ⟨k, hk⟩ := ho
  exact h₁ n (by omega) (by omega)

end OMA.R_mo_152889_R2_H2_R1
