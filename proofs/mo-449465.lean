import OMAStatements.S_mo_449465
import Mathlib

namespace OMA.P_mo_449465

open OMA.S_mo_449465 Matrix
open scoped Matrix

theorem solution :
    let d := mulT
    let e := (2 : ℚ) • mulT
    (∃ u v : Mat, IsUnit u ∧ IsUnit v ∧
      u * mulT = mulT * u ∧ v * mulT = mulT * v ∧ v * d = e * u) ∧
    ¬ ∃ a b : ℚ, gauge b * d = e * gauge a := by
  intro d e
  constructor
  · refine ⟨1, (2 : ℚ) • 1, isUnit_one, ?_, by simp, by simp, by simp [d, e]⟩
    refine ⟨⟨(2 : ℚ) • 1, (1 / 2 : ℚ) • 1, ?_, ?_⟩, rfl⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨a, b, hab⟩
    have h10 := congrArg (fun M : Mat => M 1 0) hab
    have hgauge : ∀ x : ℚ, gauge x = 1 + x • mulT := fun _ => rfl
    dsimp only [d, e] at h10
    rw [hgauge, hgauge] at h10
    have hmulT : mulT = !![0, 0; 1, 0] := rfl
    rw [hmulT] at h10
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h10

end OMA.P_mo_449465

theorem OMA.solution : type_of% @OMA.S_mo_449465.main :=
  OMA.P_mo_449465.solution
