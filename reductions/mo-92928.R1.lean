import OMAStatements.S_mo_92928

-- Reduction mo-92928.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_92928_R1

open OMA.S_mo_92928

def H1 : Prop := (¬ ∃ a b c d : ℝ, a*a+b*c= -1 ∧ a*b+b*d=0 ∧ c*a+d*c=0 ∧ c*b+d*d= -2)

def H2 : Prop := (∀ (G : Type) [Group G] (t : G), t≠1 → t*t=1 →
 ¬ ∃ m : G → G → G, (∀ a b, m a b=m b a) ∧
   (∀ g a b, m (g*a) (g*b)=g*m a b))

def H3 : Prop := (∀ (p q : ℝ), 0<p → 0<q → ∃! m : ℝ, 0 < m ∧ m*m=p*q)

def H4 : Prop := (∀ (X : Type) [MetricSpace X] [ProperSpace X] (n : ℕ) [NeZero n] (p : Fin n → X),
  ∃ m : X, ∀ z, (∑ i, dist m (p i)^2) ≤ ∑ i, dist z (p i)^2)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_92928.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_92928_R1
