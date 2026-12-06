import OMAStatements.S_mse_2357993
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2357993.main := by
  have lem : ∀ u v : ℝ → ℝ, (∀ x, HasDerivAt u (v x) x) → (∀ x, HasDerivAt v (u x) x) → u 0 = 0 → v 0 = 0 → ∀ x, u x = 0 ∧ v x = 0 := by
    intro u v hu hv hu0 hv0
    have hw : ∀ x, HasDerivAt (fun y => (u y + v y) * Real.exp (-y)) 0 x := by
      intro x
      have h1 : HasDerivAt (fun y => Real.exp (-y)) (Real.exp (-x) * -1) x := (hasDerivAt_neg x).exp
      refine (((hu x).add (hv x)).mul h1).congr_deriv ?_
      simp only [Pi.add_apply]
      ring
    have hz : ∀ x, HasDerivAt (fun y => (u y - v y) * Real.exp y) 0 x := by
      intro x
      refine (((hu x).sub (hv x)).mul (Real.hasDerivAt_exp x)).congr_deriv ?_
      simp only [Pi.sub_apply]
      ring
    intro x
    have c1 : (u x + v x) * Real.exp (-x) = 0 := by
      have := is_const_of_deriv_eq_zero (fun y => (hw y).differentiableAt) (fun y => (hw y).deriv) x 0
      simpa [hu0, hv0] using this
    have c2 : (u x - v x) * Real.exp x = 0 := by
      have := is_const_of_deriv_eq_zero (fun y => (hz y).differentiableAt) (fun y => (hz y).deriv) x 0
      simpa [hu0, hv0] using this
    have e1 : u x + v x = 0 := (mul_eq_zero.mp c1).resolve_right (Real.exp_pos _).ne'
    have e2 : u x - v x = 0 := (mul_eq_zero.mp c2).resolve_right (Real.exp_pos _).ne'
    constructor <;> linarith
  intro f g hf hg
  refine ⟨lem f g hf hg, fun h0 h1 x => ?_⟩
  have hu : ∀ x, HasDerivAt (fun y => f y - Real.sinh y) (g x - Real.cosh x) x :=
    fun x => (hf x).sub (Real.hasDerivAt_sinh x)
  have hv : ∀ x, HasDerivAt (fun y => g y - Real.cosh y) (f x - Real.sinh x) x :=
    fun x => (hg x).sub (Real.hasDerivAt_cosh x)
  have key : f x - Real.sinh x = 0 ∧ g x - Real.cosh x = 0 :=
    lem (fun y => f y - Real.sinh y) (fun y => g y - Real.cosh y) hu hv (by simp [h0]) (by simp [h1]) x
  constructor <;> linarith [key.1, key.2]
