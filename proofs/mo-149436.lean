import OMAStatements.S_mo_149436
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_149436.main := by
  intro f
  have hf : f = fun x => 3 * Real.exp (-x ^ 2) := rfl
  have h2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Real.exp (-x ^ 2))
      (Real.exp (-x ^ 2) * (-(2 * x))) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => -x ^ 2) (-(2 * x)) x :=
      (hasDerivAt_pow 2 x).fun_neg.congr_deriv (by norm_num)
    exact h1.exp
  have hd : ∀ x, HasDerivAt f (-6 * x * Real.exp (-x ^ 2)) x := by
    intro x
    rw [hf]
    exact ((h2 x).const_mul 3).congr_deriv (by ring)
  have hderiv : deriv f = fun x => -6 * x * Real.exp (-x ^ 2) :=
    funext fun x => (hd x).deriv
  have hdd : HasDerivAt (fun x : ℝ => -6 * x * Real.exp (-x ^ 2)) (-6) 0 := by
    have h3 : HasDerivAt (fun x : ℝ => -6 * x) (-6) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-6)
    exact (h3.mul (h2 0)).congr_deriv (by simp)
  have hdd' : deriv (deriv f) 0 = -6 := by
    rw [hderiv]
    exact hdd.deriv
  have hd0 : deriv f 0 = 0 := by
    rw [hderiv]
    simp
  have hf0 : f 0 = 3 := by simp [hf]
  refine ⟨hf0, ?_, ?_⟩
  · intro x
    have hx : Real.exp (-x ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
    simp only [hf]
    linarith
  · rw [hdd', hd0, hf0]
    norm_num
