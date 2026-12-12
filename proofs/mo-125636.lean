import OMAStatements.S_mo_125636
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_125636.main := by
  intro V _ _ _ hfin C hC _ hmin _
  obtain ⟨u, -, hu⟩ := hmin ∅
  have key : ∀ x : V, x ∈ C := by
    intro x
    have h := hu (u + x) (by simp)
    simpa [OMA.S_mo_125636.ConeLE] using h
  apply hfin
  have h0 : ∀ x : V, x = 0 := fun x => hC.2.2.2.1 x (key x) (key (-x))
  have : Subsingleton V := ⟨fun a b => by rw [h0 a, h0 b]⟩
  infer_instance
