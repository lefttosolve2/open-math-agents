import OMAStatements.S_mo_460956
import Mathlib

/-- Monotonicity follows from reflexivity and cut: if `Γ ⊆ Δ` then `Δ` proves every member of
`Γ` by reflexivity, and cut carries `Γ ⊢ α` over to `Δ ⊢ α`. -/
theorem OMA.solution : type_of% @OMA.S_mo_460956.main :=
  fun _ _ hrefl hcut Γ Δ α h hsub => hcut Γ Δ α h (fun β hβ => hrefl Δ β (hsub hβ))
