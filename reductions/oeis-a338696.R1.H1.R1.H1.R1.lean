import OMAReductions.R_oeis_a338696_R1_H1_R1

namespace OMA.R_oeis_a338696_R1_H1_R1_H1_R1

/-- Multiples of six up to 120000. -/
def H1 : Prop := ∀ n : ℕ, 125 ≤ n → n ≤ 120000 → n % 6 = 0 →
  ∃ (x y : ℕ) (s : ℤ), 3*(x:ℤ)^3 + 3*(y:ℤ)^2 + s^2 = 3*(n:ℤ)+1

/-- Remaining multiples of six. -/
def H2 : Prop := ∀ n : ℕ, 120000 < n → n % 6 = 0 →
  ∃ (x y : ℕ) (s : ℤ), 3*(x:ℤ)^3 + 3*(y:ℤ)^2 + s^2 = 3*(n:ℤ)+1

theorem main : H1 → H2 → OMA.R_oeis_a338696_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hev hthree
  have hsix : n % 6 = 0 := by
    obtain ⟨k, hk⟩ := hev
    omega
  change ∃ (x y : ℕ) (s : ℤ), 3*(x:ℤ)^3 + 3*(y:ℤ)^2 + s^2 = 3*(n:ℤ)+1
  exact (le_or_gt n 120000).elim (fun h => h1 n hlo h hsix) (fun h => h2 n h hsix)

end OMA.R_oeis_a338696_R1_H1_R1_H1_R1
