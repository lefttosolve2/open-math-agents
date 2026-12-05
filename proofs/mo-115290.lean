import OMAStatements.S_mo_115290

/-!
The map is `ClassGroup.mk0`, which is surjective (`ClassGroup.mk0_surjective`) and whose
fibres are described by `ClassGroup.mk0_eq_mk0_iff`: `[I] = [J]` iff `x I = y J` for some
nonzero `x, y`. The class group of `ℤ` is trivial because `ℤ` is a unique factorization
domain (`subsingleton_classGroup`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_115290.main := by
  refine ⟨fun R _ _ _ => ⟨ClassGroup.mk0, ClassGroup.mk0_surjective, fun I J => ?_⟩,
    fun c => Subsingleton.elim _ _⟩
  rw [ClassGroup.mk0_eq_mk0_iff]
  constructor
  · rintro ⟨x, y, hx, hy, h⟩
    exact ⟨x, y, hx, hy, h⟩
  · rintro ⟨x, y, hx, hy, h⟩
    exact ⟨x, y, hx, hy, h⟩
