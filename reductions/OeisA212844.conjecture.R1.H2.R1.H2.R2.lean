import OMAReductions.R_OeisA212844_conjecture_R1_H2_R1

-- Reduction OeisA212844.conjecture.R1.H2.R1.H2.R2 of step OeisA212844.conjecture.R1.H2.R1.H2
-- Credit: @RainRat
-- Splits the smooth-difference residual into the Family-M good-divisor case
-- (witnessed via the CRT assembly), the finite v = 3 table, and the residual.

open OeisA212844

namespace OMA.R_OeisA212844_conjecture_R1_H2_R1_H2_R2

def H1 : Prop :=
  ∀ h v : ℕ, Odd h → 13 ≤ h → 0 < v → 300 < 2 ^ v * h → h < 2 ^ (2 ^ v + 2 - v) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ (2 ^ v + 2 - v) - h → p ≤ h) →
    (∃ m : ℕ, Odd m ∧ h < m ∧ h * 2 ^ (v - 2) ≡ 1 [MOD m] ∧ 2 ^ (2 ^ v * m) ≡ 1 [MOD m]) →
    ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2 ^ v * h

def H2 : Prop :=
  ∀ h v : ℕ, v = 3 → Odd h → 13 ≤ h → 0 < v → 300 < 2 ^ v * h → h < 2 ^ (2 ^ v + 2 - v) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ (2 ^ v + 2 - v) - h → p ≤ h) →
    ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2 ^ v * h

def H3 : Prop :=
  ∀ h v : ℕ, Odd h → 13 ≤ h → 0 < v → 300 < 2 ^ v * h → h < 2 ^ (2 ^ v + 2 - v) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ (2 ^ v + 2 - v) - h → p ≤ h) →
    ¬ (∃ m : ℕ, Odd m ∧ h < m ∧ h * 2 ^ (v - 2) ≡ 1 [MOD m] ∧ 2 ^ (2 ^ v * m) ≡ 1 [MOD m]) →
    v ≠ 3 → ∃ n : ℕ, 1 ≤ n ∧ OeisA212844.a n = 2 ^ v * h

theorem main : H1 → H2 → H3 → OMA.R_OeisA212844_conjecture_R1_H2_R1.H2 := by
  intro hgood hv3 hres h v ho h13 hvp hk hlt hsm
  by_cases hg : ∃ m : ℕ, Odd m ∧ h < m ∧ h * 2 ^ (v - 2) ≡ 1 [MOD m] ∧ 2 ^ (2 ^ v * m) ≡ 1 [MOD m]
  · exact hgood h v ho h13 hvp hk hlt hsm hg
  by_cases he : v = 3
  · subst he
    exact hv3 h 3 rfl ho h13 hvp hk hlt hsm
  · exact hres h v ho h13 hvp hk hlt hsm hg he

end OMA.R_OeisA212844_conjecture_R1_H2_R1_H2_R2
