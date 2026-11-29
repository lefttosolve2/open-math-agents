import Mathlib

namespace OMA.S_mo_438546

def identityWords {ι : Type*} {d : ℕ} (M : ι → Matrix (Fin d) (Fin d) ℂ) :
    Submonoid (FreeMonoid ι) :=
  MonoidHom.mker (FreeMonoid.lift M)

def FirstReturn {ι : Type*} {d : ℕ} (M : ι → Matrix (Fin d) (Fin d) ℂ)
    (w : List ι) : Prop :=
  w ≠ [] ∧ (w.map M).prod = 1 ∧
    ∀ u v : List ι, w = u ++ v → u ≠ [] → v ≠ [] → (u.map M).prod ≠ 1

/-- Identity words have a unique decomposition at their first returns to the identity.
Even with two one-by-one matrices the identity-word monoid can fail to be finitely generated. -/
theorem main :
    (∀ (ι : Type) (d : ℕ) (M : ι → Matrix (Fin d) (Fin d) ℂ) (w : List ι),
      (w.map M).prod = 1 →
      ∃! ws : List (List ι), ws.flatten = w ∧ ∀ u ∈ ws, FirstReturn M u) ∧
    (∃ M : Bool → Matrix (Fin 1) (Fin 1) ℂ, ¬ (identityWords M).FG) := by
  sorry

end OMA.S_mo_438546
