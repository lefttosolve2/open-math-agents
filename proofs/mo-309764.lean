import OMAStatements.S_mo_309764

/-!
# Explicit 1-Lipschitz extension on `(0, 2)`

We prove `OMA.S_mo_309764.main` for the tent function `v(x) = 1 - |x - 1|`:
vanishing at `0` and `2`, agreement with `x` on `[0, 1]`, and the global
`1`-Lipschitz bound from the triangle inequality.
-/

open Set

/-- Proof of `OMA.S_mo_309764.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_309764.main := by
  intro v
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [v]; norm_num
  · dsimp [v]; norm_num
  · intro x hx
    dsimp [v]
    rw [abs_of_nonpos (sub_nonpos.mpr hx.2)]
    ring
  · intro x y
    dsimp [v]
    rw [Real.dist_eq, Real.dist_eq]
    have h1 : |y - 1| - |x - 1| ≤ |x - y| := by
      have htri := norm_add_le (y - x) (x - 1)
      simp only [Real.norm_eq_abs] at htri
      rw [show y - x + (x - 1) = y - 1 by ring, show |y - x| = |x - y| by rw [show y - x = -(x - y) by ring, abs_neg]] at htri
      linarith
    have h2 : |x - 1| - |y - 1| ≤ |x - y| := by
      have htri := norm_add_le (x - y) (y - 1)
      simp only [Real.norm_eq_abs] at htri
      rw [show x - y + (y - 1) = x - 1 by ring] at htri
      linarith
    rw [show (1 - |x - 1|) - (1 - |y - 1|) = |y - 1| - |x - 1| by ring, abs_le]
    constructor <;> linarith
