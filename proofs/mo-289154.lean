import OMAStatements.S_mo_289154

open Bornology OMA.S_mo_289154 in
theorem OMA.solution : type_of% @OMA.S_mo_289154.main := by
  intro 𝕜 _ E _ _ _ _ _ _ _ _ _
  constructor
  · intro h F _ _ f hf
    have key : ∀ φ : StrongDual 𝕜 F, Continuous (fun x : E => φ (f x)) := by
      intro φ
      have := h ((φ : F →ₗ[𝕜] 𝕜).comp f) (by
        intro s hs
        have h1 := (hf s hs).image φ
        rw [Set.image_image] at h1
        exact h1)
      exact this
    have hset : {p : E × F | f p.1 = p.2} =
        ⋂ φ : StrongDual 𝕜 F, {p : E × F | φ (f p.1) = φ p.2} := by
      ext p
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro hp φ
        rw [hp]
      · intro hp
        have : f p.1 - p.2 = 0 := by
          apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := 𝕜)
          intro φ
          rw [map_sub, hp φ, sub_self]
        exact sub_eq_zero.mp this
    rw [hset]
    apply isClosed_iInter
    intro φ
    exact isClosed_eq ((key φ).comp continuous_fst) (φ.continuous.comp continuous_snd)
  · intro h f hf
    have hcl := h 𝕜 f hf
    apply LinearMap.continuous_of_isClosed_ker
    have : (LinearMap.ker f : Set E) = (fun x : E => (x, (0 : 𝕜))) ⁻¹' {p : E × 𝕜 | f p.1 = p.2} := by
      ext x
      simp
    rw [this]
    exact hcl.preimage (by fun_prop)
