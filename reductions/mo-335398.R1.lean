import OMAStatements.S_mo_335398

-- Reduction mo-335398.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_335398_R1

open OMA.S_mo_335398

def H1 : Prop := (wave (fun j : ℕ => if j=1 then (1:ℚ) else 0) (fun _ => 1) 1 = PowerSeries.exp ℚ)

def H2 : Prop := (hEuler (1:ℚ) (PowerSeries.exp ℚ) ≠ X*(X*PowerSeries.exp ℚ))

def H3 : Prop := (let p := fun j : ℕ => if j=2 then (1:ℚ) else 0
     let f := wave p (fun _ => 1) 2
     hEuler 2 f ≠ X*(X*f))

def H4 : Prop := hvar ≠ 0 ∧ (∀ q w : ℕ → ℂ, let p := fun j => liftParameter (q j)
                     let W := diagonal w
                     hEuler hvar (wave p W hvar) = raisedSum p W hvar (wave p W hvar))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_335398.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_335398_R1
