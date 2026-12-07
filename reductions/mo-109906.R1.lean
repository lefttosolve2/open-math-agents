import OMAStatements.S_mo_109906

-- Reduction mo-109906.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_109906_R1

open OMA.S_mo_109906

def H1 : Prop := 0 < K

def H2 : Prop := ∀ n : ℕ, 1 ≤ n →
    (∀ r : ℝ, (L n).eval r = 0 →
      K*((n:ℝ)+1)*sqrt ((n:ℝ)+1) ≤ ((L n).derivative.eval r)^2)

def H3 : Prop := (∀ a c : ℝ, 0 < a → a ≤ c → c ≤ 2 → (L n).eval a=0 → (L n).eval c=0 →
      |(L n).derivative.eval c| ≤ |(L n).derivative.eval a|)

def H4 : Prop := (∀ a c : ℝ, 3 ≤ a → a ≤ c → (L n).eval a=0 → (L n).eval c=0 →
      |(L n).derivative.eval a| ≤ |(L n).derivative.eval c|)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_109906.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_109906_R1
