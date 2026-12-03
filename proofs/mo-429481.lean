import OMAStatements.S_mo_429481
import Mathlib

open Matrix

/-- Explicit coordinates of the frame applied to a coefficient vector. -/
theorem OMA.aux_coords (x : Fin 3 → ℝ) (v : Fin 4 → ℝ) :
    OMA.S_mo_429481.frame x *ᵥ v =
      ![(1 - x 0 * x 0) * v 0 + x 0 * x 1 * v 1 - x 2 * v 3,
        -(x 0 * x 1) * v 0 + (x 1 * x 1 - 1) * v 1 + x 2 * v 2,
        -(x 0 * x 2) * v 0 + x 1 * x 2 * v 1 - x 1 * v 2 + x 0 * v 3,
        -(x 0 * x 1) * v 0 + (1 - x 0 * x 0) * v 1 + x 2 * v 2,
        (1 - x 1 * x 1) * v 0 - x 0 * x 1 * v 1 + x 2 * v 3,
        -(x 1 * x 2) * v 0 - x 0 * x 2 * v 1 - x 0 * v 2 - x 1 * v 3] := by
  funext i
  fin_cases i <;>
    simp [OMA.S_mo_429481.frame, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_429481.main := by
  refine ⟨?_, fun x hx => ⟨fun v => ?_, fun w hw => ?_⟩⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [OMA.S_mo_429481.frame] <;> fun_prop
  · rw [OMA.aux_coords]
    refine ⟨?_, ?_⟩
    · simp
      linear_combination (-(x 0) * v 0 + x 1 * v 1) * hx
    · simp
      linear_combination (-(x 1) * v 0 - x 0 * v 1) * hx
  · obtain ⟨h1, h2⟩ := hw
    have hD : (1 : ℝ) + x 2 ^ 2 ≠ 0 := by positivity
    refine ⟨![(w 0 + w 4) / (1 + x 2 ^ 2), (w 3 - w 1) / (1 + x 2 ^ 2),
      (x 2 * w 1 - x 1 * w 2 + x 2 * w 3 - x 0 * w 5) / (1 + x 2 ^ 2),
      (-(x 2) * w 0 + x 0 * w 2 + x 2 * w 4 - x 1 * w 5) / (1 + x 2 ^ 2)], ?_, fun y hy => ?_⟩
    · show OMA.S_mo_429481.frame x *ᵥ _ = w
      rw [OMA.aux_coords]
      funext i
      fin_cases i
      · simp
        field_simp
        linear_combination (-(x 0)) * h1 + x 1 * h2 - w 4 * hx
      · simp
        field_simp
        linear_combination (-(x 1)) * h1 + (-(x 0)) * h2 + w 3 * hx
      · simp
        field_simp
        linear_combination (-2 * x 2) * h1 + w 2 * hx
      · simp
        field_simp
        linear_combination (-(x 1)) * h1 + (-(x 0)) * h2 + w 1 * hx
      · simp
        field_simp
        linear_combination x 0 * h1 + (-(x 1)) * h2 - w 0 * hx
      · simp
        field_simp
        linear_combination (-2 * x 2) * h2 + w 5 * hx
    · subst hy
      rw [OMA.aux_coords]
      funext j
      fin_cases j
      · simp
        field_simp
        linear_combination y 0 * hx
      · simp
        field_simp
        linear_combination y 1 * hx
      · simp
        field_simp
        linear_combination (-(y 2)) * hx
      · simp
        field_simp
        linear_combination (-(y 3)) * hx
