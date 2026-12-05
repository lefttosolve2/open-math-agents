import OMAStatements.S_mo_381048
import Mathlib

lemma auxJ (Y : Type*) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (hsurj : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Y)) :
    ∃ Je : Y ≃L[ℝ] StrongDual ℝ (StrongDual ℝ Y),
      ∀ (y : Y) (φ : StrongDual ℝ Y), Je y φ = φ y := by
  have hs : Function.Surjective (NormedSpace.inclusionInDoubleDualLi (E := Y) ℝ) := hsurj
  exact ⟨(LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi (E := Y) ℝ)
    hs).toContinuousLinearEquiv, fun y φ => rfl⟩

lemma auxP (X Y : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (T : X ≃L[ℝ] StrongDual ℝ Y) :
    ∃ P : StrongDual ℝ (StrongDual ℝ Y) ≃L[ℝ] StrongDual ℝ X,
      ∀ (φ : StrongDual ℝ (StrongDual ℝ Y)) (x : X), P φ x = φ (T x) :=
  ⟨T.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ), fun _ _ => rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_381048.main := by
  intro X Y _ _ _ _ _ T S hsurj h
  obtain ⟨Je, hJe⟩ := auxJ Y hsurj
  obtain ⟨P, hP⟩ := auxP X Y T
  refine ⟨Je.trans P, ?_⟩
  refine ContinuousLinearMap.ext fun y => ContinuousLinearMap.ext fun x => ?_
  have h1 : (Je.trans P) y x = S y x := by
    rw [ContinuousLinearEquiv.trans_apply, hP, hJe]
    exact h x y
  exact h1
