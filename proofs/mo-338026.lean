import OMAStatements.S_mo_338026
import Mathlib
open CategoryTheory CategoryTheory.Limits OMA.S_mo_338026

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338026.main) := by
  intro h
  let L : Vec := ModuleCat.of ℚ ℚ
  let C : Cpx := (HomologicalComplex.single Vec (ComplexShape.up ℤ) 0).obj L
  have off (i : ℤ) (hi : i ≠ 0) : IsZero (C.X i) := by
    exact HomologicalComplex.isZero_single_obj_X _ _ _ _ hi
  have fin (i : ℤ) : FiniteDimensional ℚ (C.X i) := by
    by_cases hi : i = 0
    · subst i
      have he : C.X 0 = L := by simp [C, HomologicalComplex.single]
      rw [he]
      exact (inferInstance : FiniteDimensional ℚ ℚ)
    · have := ModuleCat.isZero_iff_subsingleton.mp (off i hi)
      infer_instance
  obtain ⟨i, hin, hout⟩ := h Bool {false} {true} (isOpen_discrete _).isLocallyClosed
    (isOpen_discrete _).isLocallyClosed (by ext x; cases x <;> simp)
    (by rw [(isClosed_discrete _).closure_eq]; simp) (fun _ => C) (fun _ => L)
    (fun _ => fin) ⟨0, 0, fun _ i hi => off i (by omega)⟩ (fun _ => ⟨Iso.refl _⟩)
  obtain ⟨e⟩ := hin ⟨false, rfl⟩
  have hz : IsZero L := (hout true (by simp)).of_iso e.symm
  have : Subsingleton ℚ := ModuleCat.isZero_iff_subsingleton.mp hz
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)
