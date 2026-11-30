import OMAStatements.S_mo_285284
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_285284.main := by
  refine ⟨fun S _ => ⟨?_, ?_⟩, ⟨ℕ, inferInstance, ?_⟩⟩
  · rintro ⟨add, hassoc, hl, hr, hm⟩
    have e : add = fun x y => x * y := by
      funext x y
      exact (hm x y).symm
    subst e
    exact ⟨fun x y z => hl x y z, fun x y z => hr x y z⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun x y => x * y, fun x y z => mul_assoc x y z, h1, h2, fun x y => rfl⟩
  · rintro ⟨add, hassoc, hl, hr, hm⟩
    have e : add = fun x y => x * y := by
      funext x y
      exact (hm x y).symm
    subst e
    have := hl 2 1 1
    revert this
    decide
