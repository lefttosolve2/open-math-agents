import OMAReductions.R_oeis_a093811_R1

-- Reduction oeis-a093811.R1.H1.R1 of step oeis-a093811.R1.H1
-- Credit: @NicholasMGreen

namespace OMA.R_oeis_a093811_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 798 < n → n < 1000000 → OMA.S_oeis_a093811.digitProductSum n < n

def H2 : Prop := ∀ n : ℕ, 1000000 ≤ n → ¬ (4 ∣ n) → OMA.S_oeis_a093811.digitProductSum n < n

def H3 : Prop := ∀ n : ℕ, 1000000 ≤ n → 4 ∣ n → ¬ (1024 ∣ n) → OMA.S_oeis_a093811.digitProductSum n < n

def H4 : Prop := ∀ n : ℕ, 1000000 ≤ n → 1024 ∣ n → OMA.S_oeis_a093811.digitProductSum n < n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a093811_R1.H1 := by
  intro h1 h2 h3 h4 n hn _
  by_cases hlt : n < 1000000
  · exact h1 n hn hlt
  · have hge : 1000000 ≤ n := Nat.le_of_not_lt hlt
    by_cases h4d : 4 ∣ n
    · by_cases h1024 : 1024 ∣ n
      · exact h4 n hge h1024
      · exact h3 n hge h4d h1024
    · exact h2 n hge h4d

end OMA.R_oeis_a093811_R1_H1_R1
