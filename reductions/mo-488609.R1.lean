import OMAStatements.S_mo_488609

-- Reduction mo-488609.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_488609_R1

open OMA.S_mo_488609

def H1 : Prop := ∀ n k : ℕ, 1 ≤ k → k < n →
    ((Nat.stirlingFirst n k : ℚ) = 1 / ((n : ℚ) - (k : ℚ)) *
        ∑ j ∈ Finset.Icc 2 (n - k + 1),
          gchoose (-(k : ℤ)) j * (Nat.stirlingFirst n (k + j - 1) : ℚ) * (-1) ^ j)

def H2 : Prop := ∀ n k : ℕ, ((Nat.stirlingFirst n k : ℚ) = 1 / ((n : ℚ) - (k : ℚ)) *
        ∑ j ∈ Finset.Icc 2 (n - k + 1),
          ((j - 2).factorial : ℚ) * (n.choose j : ℚ) * (Nat.stirlingFirst (n - j + 1) k : ℚ))

def H3 : Prop := ∀ n k : ℕ, ((Nat.stirlingSecond n k : ℚ) = 1 / ((n : ℚ) - (k : ℚ)) *
        ∑ j ∈ Finset.Icc 2 (n - k + 1),
          ((j - 2).factorial : ℚ) * gchoose (-(k : ℤ)) j * (Nat.stirlingSecond n (k + j - 1) : ℚ))

def H4 : Prop := ∀ n k : ℕ, ((Nat.stirlingSecond n k : ℚ) = 1 / ((n : ℚ) - (k : ℚ)) *
        ∑ j ∈ Finset.Icc 2 (n - k + 1),
          (n.choose j : ℚ) * (Nat.stirlingSecond (n - j + 1) k : ℚ) * (-1) ^ j)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_488609.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_488609_R1
