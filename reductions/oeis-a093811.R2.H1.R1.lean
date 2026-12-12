import OMAReductions.R_oeis_a093811_R2

namespace OMA.R_oeis_a093811_R2_H1_R1

open OMA.S_oeis_a093811

def H1 : Prop := ∀ n : ℕ, 799 ≤ n → n < 10^11 → digitProductSum n < n

def H2 : Prop := ∀ n : ℕ, 10^11 ≤ n → n < 10^14 → digitProductSum n < n

def H3 : Prop := ∀ n : ℕ, 10^14 ≤ n → n < 10^16 → digitProductSum n < n

def H4 : Prop := ∀ n : ℕ, 10^16 ≤ n → digitProductSum n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a093811_R2.H1 := by
  intro h₁ h₂ h₃ h₄ n hn hcap
  clear hcap
  by_cases h11 : n < 10^11
  · exact h₁ n (by omega) h11
  by_cases h14 : n < 10^14
  · exact h₂ n (by omega) h14
  by_cases h16 : n < 10^16
  · exact h₃ n (by omega) h16
  exact h₄ n (by omega)

end OMA.R_oeis_a093811_R2_H1_R1
