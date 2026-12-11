import OMAReductions.R_oeis_a196750_R1

/-! The finite certificate is distributed across four contiguous ranges to fit the per-file size and checking limits. Each range has its own initial enclosures and independently checkable carry data. -/

namespace OMA.R_oeis_a196750_R1_H2_R1

def H1 : Prop := ∀ n : ℕ, 3^128 ≤ n → n < 3^16512 →
  ¬ (∀ p ∈ ([3,5,7,11] : List ℕ), ∀ e : ℕ, 2*(n%p^e) < p^e)

def H2 : Prop := ∀ n : ℕ, 3^16512 ≤ n → n < 3^32896 →
  ¬ (∀ p ∈ ([3,5,7,11] : List ℕ), ∀ e : ℕ, 2*(n%p^e) < p^e)

def H3 : Prop := ∀ n : ℕ, 3^32896 ≤ n → n < 3^49280 →
  ¬ (∀ p ∈ ([3,5,7,11] : List ℕ), ∀ e : ℕ, 2*(n%p^e) < p^e)

def H4 : Prop := ∀ n : ℕ, 3^49280 ≤ n → n < 3^65536 →
  ¬ (∀ p ∈ ([3,5,7,11] : List ℕ), ∀ e : ℕ, 2*(n%p^e) < p^e)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a196750_R1.H2 := by
  intro a b c d n lo hi
  by_cases h1 : n < 3^16512
  · exact a n lo h1
  by_cases h2 : n < 3^32896
  · exact b n (by omega) h2
  by_cases h3 : n < 3^49280
  · exact c n (by omega) h3
  exact d n (by omega) hi
end OMA.R_oeis_a196750_R1_H2_R1
