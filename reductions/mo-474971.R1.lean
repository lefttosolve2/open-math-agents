import OMAStatements.S_mo_474971

-- Reduction mo-474971.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_474971_R1

open OMA.S_mo_474971

def H1 : Prop := ∀ {K : Type*} [Field K] [Algebra ℚ K] (p : K[X]), p ≠ 0 →
      (hp : ∀ i, IsAlgebraic ℚ (p.coeff i)) →
      ∀ r : K, p.eval r = 0 →
        IsAlgebraic ℚ r

def H2 : Prop := ∀ {K : Type*} [Field K] [Algebra ℚ K] (p : K[X]), annihilatingPoly p hp ≠ 0

def H3 : Prop := ∀ {K : Type*} [Field K] [Algebra ℚ K] (p : K[X]), Polynomial.aeval r (annihilatingPoly p hp) = 0

def H4 : Prop := ∀ {K : Type*} [Field K] [Algebra ℚ K] (p : K[X]), (minpoly ℚ r).Monic ∧ Irreducible (minpoly ℚ r) ∧ minpoly ℚ r ∣ annihilatingPoly p hp ∧ Polynomial.aeval r (minpoly ℚ r) = 0 ∧ (∀ m : ℚ[X], m.Monic → Irreducible m → m ∣ annihilatingPoly p hp →
          Polynomial.aeval r m = 0 → m = minpoly ℚ r)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_474971.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_474971_R1
