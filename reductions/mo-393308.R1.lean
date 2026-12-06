import OMAStatements.S_mo_393308

-- Reduction mo-393308.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_393308_R1

open OMA.S_mo_393308

def H1 : Prop := mobius * (1-X) = X

def H2 : Prop := (∀ r j : ℕ, 0 < r → coeff j (mobius^r) =
      if r ≤ j then ((j-1).choose (r-1) : ℚ) else 0)

def H3 : Prop := (∀ n d : ℕ, ∀ f : Profile n, ∀ g : Profile (n+d),
      projection (transform d f) g =
        (∑ p : Nat.Partition n, f p * ∑ a : Alloc p d,
          weight p a * g (shape p a) * density (shape p a)) / hall g g)

def H4 : Prop := (∀ n d : ℕ, 0 < n →
      projection (transform d (row n)) (row (n+d)) =
        ((n+d-1).choose (n-1) : ℚ) * Nat.doubleFactorial (2*n-1) /
          Nat.doubleFactorial (2*(n+d)-1)) ∧ (∀ n d : ℕ, 0 < n →
      projection (transform d (col n)) (col (n+d)) =
        (-1:ℚ)^(n+(n+d)) * ((n+d-1).choose (n-1) : ℚ) * (n+1).factorial /
          (n+d+1).factorial)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_393308.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_393308_R1
