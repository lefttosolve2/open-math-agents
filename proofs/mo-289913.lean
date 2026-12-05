import OMAStatements.S_mo_289913
import Mathlib

/-!
If `J x` and `K x` both lie in `Tᗮ`, isotropy of `I` on `Tᗮ` gives
`0 = ⟪I (J x), K x⟫ = ⟪K x, K x⟫ = ‖x‖ ^ 2`, so `x = 0`. For `x` in `T` this applies because `T` is
isotropic for `J` and `K`; hence `T = 0`, and then it applies to every `x`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_289913.main := by
  intro E _ _ _ I J K _ _ _ hIJ T hT hT'
  have key : ∀ x : E, J x ∈ Tᗮ → K x ∈ Tᗮ → x = 0 := by
    intro x h1 h2
    have h3 : inner ℝ (I (J x)) (K x) = 0 := hT'.1 (J x) h1 (K x) h2
    rw [hIJ, real_inner_self_eq_norm_sq, LinearIsometryEquiv.norm_map] at h3
    exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h3)
  have hT0 : ∀ x ∈ T, x = 0 := by
    intro x hx
    refine key x ?_ ?_
    · rw [Submodule.mem_orthogonal']
      intro u hu
      exact hT.2.1 x hx u hu
    · rw [Submodule.mem_orthogonal']
      intro u hu
      exact hT.2.2 x hx u hu
  have h0 : ∀ x : E, x = 0 := by
    intro x
    refine key x ?_ ?_
    · rw [Submodule.mem_orthogonal']
      intro u hu
      rw [hT0 u hu, inner_zero_right]
    · rw [Submodule.mem_orthogonal']
      intro u hu
      rw [hT0 u hu, inner_zero_right]
  exact ⟨fun a b => by rw [h0 a, h0 b]⟩
