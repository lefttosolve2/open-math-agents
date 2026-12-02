import OMAStatements.S_mo_503385
import Mathlib

/-!
Proof for mo-503385 (Radon–Riesz in inner product spaces):
‖xₙ - l‖² = ‖xₙ‖² - 2 Re⟪xₙ, l⟫ + ‖l‖² → ‖l‖² - 2‖l‖² + ‖l‖² = 0, using the functional ⟪l, ·⟫.
-/

open Filter

theorem OMA.solution : type_of% @OMA.S_mo_503385.main := by
  intro 𝕜 _ E _ _ x l hw hn
  have h1 : Tendsto (fun n => inner 𝕜 l (x n)) atTop (nhds (inner 𝕜 l l)) := by
    have := hw (innerSL 𝕜 l)
    simpa using this
  have h1' : Tendsto (fun n => RCLike.re (inner 𝕜 (x n) l)) atTop
      (nhds (RCLike.re (inner 𝕜 l l))) := by
    have := (RCLike.continuous_re.tendsto _).comp h1
    refine this.congr (fun n => ?_)
    simp only [Function.comp_apply]
    exact inner_re_symm _ _
  have h2 : Tendsto (fun n => ‖x n - l‖ ^ 2) atTop (nhds 0) := by
    have e : ∀ n, ‖x n - l‖ ^ 2 = ‖x n‖ ^ 2 - 2 * RCLike.re (inner 𝕜 (x n) l) + ‖l‖ ^ 2 :=
      fun n => @norm_sub_sq 𝕜 _ _ _ _ (x n) l
    simp only [e]
    have := ((hn.pow 2).sub (h1'.const_mul 2)).add_const (‖l‖ ^ 2)
    convert this using 2
    rw [inner_self_eq_norm_sq]; ring
  have h3 := (Real.continuous_sqrt.tendsto 0).comp h2
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h3
