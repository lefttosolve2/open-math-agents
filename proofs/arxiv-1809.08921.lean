import OMAStatements.S_arxiv_1809_08921
import Mathlib

/-!
Pure repackaging. Two mutually inverse continuous monoid homs form a continuous multiplicative
equivalence, two mutually inverse linear isometries form a linear isometry equivalence, and the
intertwining relations transfer using the inverse laws. Conversely, an equivalence gives the
pairs of mutually inverse maps.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1809_08921.main := by
  intro G H V W _ _ _ _ _ _ _ _ _ _ _ _ ρ τ _ _ _ _
  constructor
  · rintro ⟨f, f', u, u', hff', hf'f, huu', hu'u, h1, -⟩
    let U : G ≃ₜ* H :=
      { toFun := u', invFun := u, left_inv := huu', right_inv := hu'u,
        map_mul' := fun a b => map_mul u' a b,
        continuous_toFun := map_continuous u', continuous_invFun := map_continuous u }
    let F : V ≃ₗᵢ[ℝ] W :=
      { toFun := f, invFun := f', map_add' := fun a b => map_add f a b,
        map_smul' := fun c x => map_smul f c x,
        left_inv := hff', right_inv := hf'f, norm_map' := fun v => f.norm_map v }
    refine ⟨U, F, fun g v => ?_⟩
    show f (ρ g v) = τ (u' g) (f v)
    have := h1 (u' g) v
    rwa [huu' g] at this
  · rintro ⟨U, F, hF⟩
    refine ⟨F.toLinearIsometry, F.symm.toLinearIsometry,
      ContinuousMonoidHom.toContinuousMonoidHom U.symm,
      ContinuousMonoidHom.toContinuousMonoidHom U,
      fun v => F.symm_apply_apply v, fun w => F.apply_symm_apply w,
      fun g => U.symm_apply_apply g, fun h => U.apply_symm_apply h,
      fun h v => ?_, fun g w => ?_⟩
    · show F (ρ (U.symm h) v) = τ h (F v)
      rw [hF, U.apply_symm_apply]
    · show F.symm (τ (U g) w) = ρ g (F.symm w)
      rw [F.symm_apply_eq, hF, F.apply_symm_apply]
