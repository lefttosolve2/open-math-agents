import OMAStatements.S_mo_282017

-- Reduction mo-282017.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_282017_R1

open OMA.S_mo_282017

def H1 : Prop := (∀ r s : ℕ, 2 ≤ r → 2 ≤ s →
      R (r - 1) s + R r (s - 1) < R r s + R (r - 1) (s - 1))

def H2 : Prop := (∀ r s : ℕ, 2 ≤ r → 2 ≤ s →
      R (r - 1) s + R r (s - 1) ≤ 2 * (R r s - R (r - 1) (s - 1)))

def H3 : Prop := (∀ r s : ℕ, s < r → 3 < s →
      R r (s - 1) < R r s - R (r - 1) (s - 1) ∧ R r s - R (r - 1) (s - 1) < R (r - 1) s)

def H4 : Prop := (∀ r : ℕ, 4 < r → R r r ≤ R (r - 1) (r - 1) + R (r - 1) r)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_282017.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_282017_R1
