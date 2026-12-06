import OMAStatements.S_mo_481653

-- Reduction mo-481653.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_481653_R1

open OMA.S_mo_481653

def H1 : Prop := (∀ (n : ℕ) (G : SimpleGraph (Fin n)), (∀ v, Even (degree G v)) →
      ((∃ H : SimpleGraph (Fin n), H ≤ G ∧ ∀ v, 2 * degree H v = degree G v) ↔
        ∀ v, 4 ∣ componentDegreeSum G v))

def H2 : Prop := (∀ (m : ℕ) (G : Profile m), G.val.Connected → (HasHalfFactor m G.val ↔ Even m))

def H3 : Prop := (∀ m : ℕ, Odd m → probability m = 0)

def H4 : Prop := Filter.Tendsto (fun k : ℕ => probability (2 * k)) Filter.atTop (nhds 1)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_481653.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_481653_R1
