import OMAStatements.S_mo_279555

-- Reduction mo-279555.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_279555_R1

open OMA.S_mo_279555

def H1 : Prop := ∀ (K : Type*) [Field K], (∀ M : Matrix (Fin 2) (Fin 2) K, M*nilpotent K = nilpotent K*M ↔
      ∃! p : K × K, M = !![p.1,p.2;0,p.1])

def H2 : Prop := ∀ (K : Type*) [Field K], (∀ v : Fin 2 → K, (nilpotent K).mulVec v = 0 ↔ ∃! a : K, v = ![a,0])

def H3 : Prop := ∀ (K : Type*) [Field K], (∀ v : Fin 2 → K, Matrix.vecMul v (nilpotent K) = 0 ↔ ∃! a : K, v = ![0,a])

def H4 : Prop := ∀ (K : Type*) [Field K], (!![2,1;1,1] : Matrix (Fin 2) (Fin 2) ℤ).det = 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_279555.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_279555_R1
