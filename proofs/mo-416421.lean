import OMAStatements.S_mo_416421

open OMA.S_mo_416421 in
theorem OMA.solution : type_of% @OMA.S_mo_416421.main := fun x y => by
  refine ⟨rfl, ?_, ?_⟩ <;> simp only [h₂, h₃, p₁, p₂, p₃] <;> ring
