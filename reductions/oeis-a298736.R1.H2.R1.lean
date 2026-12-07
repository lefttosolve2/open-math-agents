import OMAReductions.R_oeis_a298736_R1

/-! Phong–Dongdong (2004), Theorem (a), has threshold S(n) ≥ p_(n+1)+3.
With the sequence convention a(n)=S(n)−p_(n+1)+3 this is a(n) ≥ 6.
A low term in a globally nonnegative sequence must be one of three even integers. -/
-- Credit: @para1lel; uses the statement and conventions from @max-otc and @S3d.
namespace OMA.R_oeis_a298736_R1_H2_R1
open OMA.S_oeis_a298736

/-- The exact sequence threshold equivalent to Goldbach, and parity of the terms. -/
def H1 : Prop := (Goldbach ↔ ∀ n : ℕ, 1 ≤ n → 6 ≤ a n) ∧ ∀ n : ℕ, 1 ≤ n → Even (a n)

/-- If one of the three boundary values occurs, some sequence term must be negative. -/
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → (a n=0 ∨ a n=2 ∨ a n=4) → ∃ j : ℕ, 1 ≤ j ∧ a j<0

theorem main : H1 → H2 → OMA.R_oeis_a298736_R1.H2 := by
  rintro ⟨iffG,parity⟩ exclude nonneg m hm _
  apply iffG.mpr _ m hm; intro n hn
  by_contra low
  obtain ⟨t,ht⟩ := parity n hn
  obtain ⟨j,hj,neg⟩ := exclude n hn (by have := nonneg n hn; omega)
  exact (not_lt_of_ge (nonneg j hj)) neg
end OMA.R_oeis_a298736_R1_H2_R1
