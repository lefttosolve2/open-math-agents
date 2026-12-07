import OMAReductions.R_oeis_a338696_R1_H1_R1

namespace OMA.R_oeis_a338696_R1_H1_R1_H2_R1

/-- Even integers not divisible by three, up to 60000. -/
def H1 : Prop := ∀ n : ℕ, 125 ≤ n → n ≤ 60000 → (n % 6 = 2 ∨ n % 6 = 4) →
  ∃ (x y : ℕ) (s : ℤ), 3*(x:ℤ)^3 + 3*(y:ℤ)^2 + s^2 = 3*(n:ℤ)+1

/-- Remaining even integers not divisible by three. -/
def H2 : Prop := ∀ n : ℕ, 60000 < n → (n % 6 = 2 ∨ n % 6 = 4) →
  ∃ (x y : ℕ) (s : ℤ), 3*(x:ℤ)^3 + 3*(y:ℤ)^2 + s^2 = 3*(n:ℤ)+1

theorem main : H1 → H2 → OMA.R_oeis_a338696_R1_H1_R1.H2 := by
  intro h1 h2 n hlo hev hthree
  have hclasses : n % 6 = 2 ∨ n % 6 = 4 := by
    obtain ⟨k, hk⟩ := hev
    omega
  change ∃ (x y : ℕ) (s : ℤ), 3*(x:ℤ)^3 + 3*(y:ℤ)^2 + s^2 = 3*(n:ℤ)+1
  exact (le_or_gt n 60000).elim (fun h => h1 n hlo h hclasses) (fun h => h2 n h hclasses)

end OMA.R_oeis_a338696_R1_H1_R1_H2_R1
