import OMAStatements.S_mo_267862
import Mathlib

/-!
# Counterexample to normality of `N_{wθ} ∩ w N_θ w⁻¹` in `N_{wθ}`

Proves `OMA.S_mo_267862.main` by exhibiting an explicit counterexample in `GL₃(𝔽₂)` with
`θ = ∅`:
- `w = (0 1 2)` (cycle `0 ↦ 1 ↦ 2 ↦ 0`),
- `X = I + E₁₂`, which lies in both `Upper` and its `w`-conjugate,
- `Y = Z = I + E₀₁ ∈ Upper`, satisfying `Y * Z = Z * Y = 1`,
- `Y * X * Z = I + E₀₂ + E₁₂`, whose `(w 2, w 1) = (0, 2)` entry is `1 ≠ 0`, so it fails
  `Upper` in the `w`-permuted basis.
-/

open OMA.S_mo_267862

open OMA.S_mo_267862 in
theorem OMA.solution : type_of% @OMA.S_mo_267862.main := by
  let w : Equiv.Perm (Fin 3) :=
    ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩
  let X : M := !![1, 0, 0; 0, 1, 1; 0, 0, 1]
  let Y : M := !![1, 1, 0; 0, 1, 0; 0, 0, 1]
  refine ⟨w, X, Y, Y, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · refine ⟨fun i => by fin_cases i <;> decide, fun i j h => by
        fin_cases i <;> fin_cases j <;> first | contradiction | decide⟩
    · refine ⟨fun i => by fin_cases i <;> decide, fun i j h => by
        fin_cases i <;> fin_cases j <;> first | contradiction | decide⟩
  · refine ⟨fun i => by fin_cases i <;> decide, fun i j h => by
      fin_cases i <;> fin_cases j <;> first | contradiction | decide⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · ext i j
    fin_cases i <;> fin_cases j <;> decide
  · rintro ⟨_, ⟨_, h⟩⟩
    have h02 := h 2 1 (by decide)
    dsimp only at h02
    have hval : (Y * X * Y) (w 2) (w 1) = 1 := by decide
    rw [hval] at h02
    exact one_ne_zero h02
