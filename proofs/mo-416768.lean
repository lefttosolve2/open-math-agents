import OMAStatements.S_mo_416768
import Mathlib

open OMA.S_mo_416768

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416768.main) := by
  rintro ⟨G, A, instG, instA, _, hpi, u, hu⟩
  obtain ⟨φ, _, _⟩ := hu ℂ (1 : G →* unitary ℂ)
  exact hpi.1 ⟨φ⟩
