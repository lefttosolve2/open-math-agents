import OMAReductions.R_oeis_a367857_R1_H1_R1

/-! Exact interval checks compare enclosing binary prefixes with trailing bits. -/

namespace OMA.R_oeis_a367857_R1_H1_R1_H2_R1

private def bitMask (r : ℕ) : ℕ :=
  if r=0 then 8 else if r=1 then 12 else if r=2 then 9 else 13

def H1 : Prop :=
  ∀ n : ℕ, 33 ≤ n → n < 8192 → ¬ (Nat.digits 2 (3^n)).Palindrome

def H2 : Prop :=
  ∀ n : ℕ, 8192 ≤ n → n ≤ 16383 → ¬ (Nat.digits 2 (3^n)).Palindrome

def H3 : Prop :=
  ∀ n : ℕ, 16383 < n → Odd n →
    3^n/2^((Nat.digits 2 (3^n)).length-4) = bitMask (n%4) →
    ¬ (Nat.digits 2 (3^n)).Palindrome

theorem main : H1 → H2 → H3 → OMA.R_oeis_a367857_R1_H1_R1.H2 := by
  intro first second tail n hn odd pattern
  by_cases bounded : n ≤ 16383
  · rcases lt_or_ge n 8192 with h | h
    · exact first n hn h
    · exact second n h bounded
  · exact tail n (lt_of_not_ge bounded) odd pattern

end OMA.R_oeis_a367857_R1_H1_R1_H2_R1
