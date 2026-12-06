import OMAStatements.S_mo_430375

-- Reduction mo-430375.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_430375_R1

open OMA.S_mo_430375

def H1 : Prop := (∀ n δ, 0 < δ → shell n δ = {fun _ => none})

def H2 : Prop := (∃ t : ℝ, (∑ a : A, p t a * f a) = 0 ∧ (∑ a : A, p t a * (-f a)) = 0)

def H3 : Prop := (∀ n δ, 0 < δ → mass n δ = 0)

def H4 : Prop := (∃ L : ℝ → ℝ, (∀ δ, 0 < δ → Filter.Tendsto (fun n => mass n δ) Filter.atTop (nhds (L δ))) ∧
    Filter.Tendsto L (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) ∧ (∀ t, 0 < p t (some true))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_430375.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_430375_R1
