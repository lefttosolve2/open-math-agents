import OMAStatements.S_mo_87386

-- Reduction mo-87386.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_87386_R1

open OMA.S_mo_87386

def H1 : Prop := (∀ (w : ℕ → Letter) (F : Finset Pattern) (n : ℕ),
      overlapCount w F n = (occurs (wordPrefix w n) F).card)

def H2 : Prop := (∀ (n : ℕ) (w : Fin n → Letter) (F : Finset Pattern) (l : List (Triple n)),
      l.toFinset = occurs w F → best l ∅ = packing w F)

def H3 : Prop := (∀ (w : ℕ → Letter) (p : Letter → ℝ) (F : Finset Pattern), Freq w p →
      Tendsto (fun n => (overlapCount w F n : ℝ) / (n:ℝ)^3) atTop
        (𝓝 ((∑ t ∈ F, p (t 0) * p (t 1) * p (t 2)) / 6)) ∧
      ∃ R, IsGreatest (objectives F p) R ∧
        Tendsto (fun n => (packing (wordPrefix w n) F : ℝ)/(n:ℝ)) atTop (𝓝 R))

def H4 : Prop := IsGreatest (objectives increasing (fun _ => 1/5)) (1/5) ∧ IsGreatest (objectives repeated (fun _ => 1/5)) (23/80)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_87386.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_87386_R1
