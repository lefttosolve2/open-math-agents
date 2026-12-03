import OMAStatements.S_mo_416421

theorem OMA.solution : type_of% @OMA.S_mo_416421.main := by
  intro x y
  simp only [OMA.S_mo_416421.h₁, OMA.S_mo_416421.h₂, OMA.S_mo_416421.h₃,
    OMA.S_mo_416421.p₁, OMA.S_mo_416421.p₂, OMA.S_mo_416421.p₃]
  refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl | ring
