import OMAStatements.S_mo_462055

-- Reduction mo-462055.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_462055_R1

open OMA.S_mo_462055

def H1 : Prop := ∀ {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ), Gaussian C ↔ C.IsSymm

def H2 : Prop := ∀ {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ), (∀ i, C i i=1)

def H3 : Prop := ∀ {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ), (∀ i j, 0<C i j)

def H4 : Prop := ∀ {n : ℕ} (C : Matrix (Fin n) (Fin n) ℝ), ∀ t : ℝ, 0<t → (pw C t).PosSemidef

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_462055.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_462055_R1
