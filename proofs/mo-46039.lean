import OMAStatements.S_mo_46039
import Mathlib

/-!
# Proof of mo-46039

Verifies all three assertions about `E : y^2 = x^3 - x` over `ZMod 5`:
1. `4 * (-1)^3 + 27 * 0^2 = 1` in `ZMod 5`, reducing the `j`-invariant evaluation to `decide`.
2. `iMap` preserves `onE` and satisfies `iMap (iMap p) = (p.1, -p.2)` via `4 = -1` in `ZMod 5` and `ring`.
3. `E` has `7` affine points over `ZMod 5` by kernel `decide`.
-/

open OMA.S_mo_46039

theorem OMA.solution : type_of% @OMA.S_mo_46039.main := by
  refine ⟨?_, ?_, by decide⟩
  · have hden : (4 * (-1 : ZMod 5) ^ 3 + 27 * (0 : ZMod 5) ^ 2) = 1 := by decide
    have hinv : (1 : ZMod 5)⁻¹ = 1 := by norm_num
    rw [hden, hinv, mul_one]
    decide
  · intro p hp
    have h4 : (4 : ZMod 5) = -1 := by decide
    refine ⟨?_, ?_⟩
    · simp only [onE, iMap] at hp ⊢
      calc
        (2 * p.2) ^ 2 = (4 : ZMod 5) * p.2 ^ 2 := by ring
        _ = (-1 : ZMod 5) * (p.1 ^ 3 - p.1) := by rw [h4, hp]
        _ = (-p.1) ^ 3 - (-p.1) := by ring
    · ext <;> simp only [iMap]
      · ring
      · calc
          2 * (2 * p.2) = (4 : ZMod 5) * p.2 := by ring
          _ = -p.2 := by rw [h4]; ring
