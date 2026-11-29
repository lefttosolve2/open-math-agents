import OMAStatements.S_mo_51819
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_51819.main := by
  refine ⟨fun L _ r h => ?_, ⟨fun y z => y → z, fun x y z => ?_⟩, ?_⟩
  · have hle : ∀ y z : L, y ≤ z := fun y z =>
      le_trans le_sup_right ((h (r y z) y z).2 le_rfl)
    exact ⟨fun y z => le_antisymm (hle y z) (hle z y)⟩
  · exact ⟨fun h hx hy => h ⟨hx, hy⟩, fun h hxy => h hxy.1 hxy.2⟩
  · rintro ⟨r, hr⟩
    have := (hr (r 0 0 + 1) 0 0).1 (by simp)
    omega
