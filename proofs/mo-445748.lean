import OMAStatements.S_mo_445748

namespace OMA.P_mo_445748
open OMA.S_mo_445748

theorem solution : ∀ {A : Type*} [AddCommGroup A] (x y : A) (ht : x + x = 0)
    (hdiv : x = y + y) (hne : x ≠ 0),
    y + y ≠ 0 ∧ y + y + y + y = 0 ∧ y ≠ 0 := by
  intro A _ x y ht hdiv hne
  refine ⟨by rwa [← hdiv], ?_, ?_⟩
  · have h : y + y + y + y = (y + y) + (y + y) := by abel
    rw [h, ← hdiv, ht]
  · intro hy
    rw [hy, add_zero] at hdiv
    exact hne hdiv

end OMA.P_mo_445748

theorem OMA.solution : type_of% @OMA.S_mo_445748.main := OMA.P_mo_445748.solution
