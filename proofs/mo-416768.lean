import OMAStatements.S_mo_416768

open OMA.S_mo_416768

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416768.main) := by
  rintro ⟨G, A, hG, hA, _, hPure, u, hFull⟩
  obtain ⟨φ, _, _⟩ := hFull ℂ (1 : G →* unitary ℂ)
  exact hPure.1 ⟨φ⟩
