import OMAStatements.S_mo_176020
import Mathlib

/-!
# Proof for MO 176020 (Tangent cone and derivatives of the `A₁` blowdown chart)

We verify directly for `F u t = ![u, u * t, u * t ^ 2]` that `F 0 t = 0`, its `u`-derivatives
at `0` are `(1, t, t ^ 2)`, the image satisfies `X * Z = Y ^ 2`, and the directions `(1, ±1, 1)`
and `(1, 0, 0)` span `ℂ ^ 3`.
-/

/-- Proof of `OMA.S_mo_176020.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_176020.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i
      fin_cases i <;> simp [OMA.S_mo_176020.F]
    · simpa [OMA.S_mo_176020.F] using (hasDerivAt_id (0 : ℂ)).mul_const (1 : ℂ)
    · simpa [OMA.S_mo_176020.F] using (hasDerivAt_id (0 : ℂ)).mul_const t
    · simpa [OMA.S_mo_176020.F] using (hasDerivAt_id (0 : ℂ)).mul_const (t ^ 2)
  · intro u t
    simp [OMA.S_mo_176020.F]
    ring
  · intro x y z
    exact ⟨(z - y) / 2, x - z, (y + z) / 2, by ring, by ring, by ring⟩
