import OMAStatements.S_mo_477796

-- Reduction mo-477796.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_477796_R1

open OMA.S_mo_477796

def H1 : Prop := ∀ (c : Fin 7 → SpinMatrix), (∀ i, c i * c i = -1) →
    (∀ i, (c i)ᴴ = -(c i)) →
    (∀ i j, i ≠ j → c i * c j = -(c j * c i)) →
    (∀ s : EvenSets, (spinWord c s)ᴴ = spinWord c s)

def H2 : Prop := ∀ (c : Fin 7 → SpinMatrix), (∀ s t : EvenSets,
      Matrix.trace ((spinWord c s)ᴴ * spinWord c t) = if s = t then 8 else 0)

def H3 : Prop := ∀ (c : Fin 7 → SpinMatrix), (∀ A : SpinMatrix, A = ∑ s : EvenSets, spinCoord c A s • spinWord c s)

def H4 : Prop := ∀ (c : Fin 7 → SpinMatrix), (∀ (A : SpinMatrix) (a : EvenSets → ℂ),
      A = (∑ s : EvenSets, a s • spinWord c s) ↔ a = spinCoord c A) ∧ (∀ A : SpinMatrix, Aᴴ = A → ∀ s : EvenSets, (spinCoord c A s).im = 0) ∧ (∀ A : SpinMatrix, spinCoord c A emptySet = Matrix.trace A / 8)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_477796.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_477796_R1
