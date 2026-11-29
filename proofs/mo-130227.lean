import OMAStatements.S_mo_130227
import Mathlib

namespace OMA.P_mo_130227

private abbrev V := Fin 3 → ZMod 3

-- Choose the point whose first nonzero coordinate is 1, and switch
-- the choice on the first coordinate axis.
private def chosen (v : V) : Prop :=
  if v 1 = 0 ∧ v 2 = 0 then v 0 = 2
  else if v 0 ≠ 0 then v 0 = 1
  else if v 1 ≠ 0 then v 1 = 1
  else v 2 = 1

private instance (v : V) : Decidable (chosen v) := by
  unfold chosen
  infer_instance

private theorem line_choice : ∀ v : V, v ≠ 0 → (chosen v ↔ ¬ chosen (-v)) := by
  decide +kernel

private theorem misses_every_plane : ∀ a : V, a ≠ 0 → ∀ b : ZMod 3,
    ∃ x : V, (∑ i, a i * x i) = b ∧ ¬ chosen x := by
  decide +kernel

private theorem main : ¬ ∀ (d : ℕ), 0 < d →
    ∀ (p : Fin d → ZMod 3) (X : Set (Fin d → ZMod 3)),
      p ∉ X →
      (∀ v : Fin d → ZMod 3, v ≠ 0 → (p + v ∈ X ↔ p - v ∉ X)) →
      ∃ (a : Fin d → ZMod 3) (b : ZMod 3), a ≠ 0 ∧
        ∀ x, (∑ i, a i * x i) = b → x ∈ X := by
  intro h
  obtain ⟨a, b, ha, hab⟩ := h 3 (by decide) 0 {v | chosen v} (by decide) (by
    intro v hv
    simpa using line_choice v hv)
  obtain ⟨x, hx, hn⟩ := misses_every_plane a ha b
  exact hn (hab x hx)

end OMA.P_mo_130227

theorem OMA.solution : type_of% @OMA.S_mo_130227.main := OMA.P_mo_130227.main
