import OMAStatements.S_mo_490937

-- Reduction mo-490937.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_490937_R1

open OMA.S_mo_490937

def H1 : Prop := (∀ p n, p ∈ family n ↔ p.size=n)

def H2 : Prop := (∀ w, returns 0 w ↔ ∃! p : Path, p.word=w)

def H3 : Prop := (∀ p : Path, displacement p.word=2*p.size ∧ p.word.length=p.size+p.rises)

def H4 : Prop := (∀ (f g : ℕ → ℤ) (n k d : ℕ), n≤d →
      (PowerSeries.coeff n (fraction f g d 0)).coeff k = pathCount f g n k) ∧ (∀ (f g : ℕ → ℕ) (n k d : ℕ), n≤d →
      (PowerSeries.coeff n (fraction (fun h => (f h:ℤ)) (fun h => (g h:ℤ)) d 0)).coeff k =
        (Fintype.card (Colored f g n k):ℤ))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_490937.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_490937_R1
