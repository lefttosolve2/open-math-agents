import OMAReductions.R_oeis_a250844_R1

/-!
Residues modulo 16, 49 and 43 depend on whether x is 1, even,
or odd and greater than 1. Keeping the same exponent category at
all three moduli leaves only three possible gaps below 42.
-/

namespace OMA.R_oeis_a250844_R1_H1_R1

open OMA.S_oeis_a250844

def H1 : Prop :=
  ∀ p q g : ℕ, IsTerm p → IsTerm q → 0 < g → g < 42 → q = p+g →
    g = 6 ∨ g = 32 ∨ g = 38

def H2 : Prop := Set.Infinite {p : ℕ | IsTerm p}

def H3 : Prop :=
  ∀ n : ℕ, a (n+1) ≠ a n+6 ∧ a (n+1) ≠ a n+32 ∧ a (n+1) ≠ a n+38

theorem main : H1 → H2 → H3 → OMA.R_oeis_a250844_R1.H1 := by
  intro h1 h2 h3 n
  have hmono : StrictMono a := Nat.nth_strictMono h2
  have hlt : a n < a (n+1) := hmono (Nat.lt_succ_self n)
  by_contra hb
  have hpa : IsTerm (a n) := Nat.nth_mem_of_infinite h2 n
  have hqa : IsTerm (a (n+1)) := Nat.nth_mem_of_infinite h2 (n+1)
  rcases h1 _ _ (a (n+1)-a n) hpa hqa (by omega) (by omega) (by omega) with g | g | g
  · exact (h3 n).1 (by omega)
  · exact (h3 n).2.1 (by omega)
  · exact (h3 n).2.2 (by omega)

end OMA.R_oeis_a250844_R1_H1_R1
