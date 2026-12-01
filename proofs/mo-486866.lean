import OMAStatements.S_mo_486866
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_486866.main := by
  let e : Bool × Bool ≃ Bool × Bool :=
    { toFun := fun p => (xor p.1 p.2, p.2)
      invFun := fun p => (xor p.1 p.2, p.2)
      left_inv := by
        intro p
        cases p with
        | mk a b =>
          cases a <;> cases b <;> rfl
      right_inv := by
        intro p
        cases p with
        | mk a b =>
          cases a <;> cases b <;> rfl }
  refine ⟨id, Bool.not, ?_, ?_⟩
  · refine ⟨e, ?_⟩
    intro p
    cases p with
    | mk a b =>
      cases a <;> cases b <;> decide
  · intro h
    obtain ⟨φ, hφ⟩ := h
    have hh := hφ true
    cases heq : φ true <;> simp [heq] at hh
