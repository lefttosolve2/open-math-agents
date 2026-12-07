import OMAStatements.S_mo_420548

-- Reduction mo-420548.R1: split of the top-level conjunction.
-- Credit: @User0000003
-- Each H becomes its own step once this file is accepted.

namespace OMA.R_mo_420548_R1

open OMA.S_mo_420548

def H1 : Prop := A * B * A⁻¹ * B⁻¹ * C * C = 1

def H2 : Prop := C ^ 7 = 1

def H3 : Prop := (∀ k : Fin 7, k ≠ 0 → (C ^ k.val) 0 ≠ 0)

def H4 : Prop := (∀ i : Fin 7, ∃ k : Fin 7, (C ^ k.val) 0 = i) ∧ (∀ i, MA.mulVec (points i) = points (A i) ∧
      MB.mulVec (points i) = points (B i) ∧ MC.mulVec (points i) = points (C i)) ∧ MA.det = 1 ∧ MB.det = 1 ∧ MC.det = 1

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_420548.main := by
  intro h1 h2 h3 h4
  exact ⟨by simpa only [H1] using h1, by simpa only [H2] using h2, by simpa only [H3] using h3, by simpa only [H4] using h4⟩

end OMA.R_mo_420548_R1
