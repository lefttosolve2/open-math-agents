import OMAStatements.S_mo_178624
import Mathlib

/-!
Take for `p` the degree-zero projection `GradedRing.projZeroRingHom' G`. Everything follows from
the Mathlib lemmas about it; the semisimplicity equivalence comes from the identity map of `G 0`,
seen as a `p`-semilinear bijection, via `LinearMap.isSemisimpleModule_iff_of_bijective`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_178624.main := by
  intro A _ G _
  have hp : ∀ x : A, GradedRing.projZeroRingHom' G x = DirectSum.decompose G x 0 := fun _ => rfl
  have hs : Function.Surjective (GradedRing.projZeroRingHom' G) :=
    GradedRing.projZeroRingHom'_surjective G
  have h3 : ∀ n > 0, ∀ x ∈ G n, GradedRing.projZeroRingHom' G x = 0 := by
    intro n hn x hx
    rw [hp]
    exact Subtype.ext (DirectSum.decompose_of_mem_ne G hx (by omega))
  refine ⟨GradedRing.projZeroRingHom' G, hs, GradedRing.projZeroRingHom'_apply_coe G, h3,
    fun x => by rw [hp], ⟨RingHom.quotientKerEquivOfSurjective hs⟩, fun _ _ => rfl, ?_, ?_⟩
  · intro n m a ha x hx hnm
    by_cases hm : m = 0
    · subst hm
      have h0 := h3 n (by omega) a ha
      show GradedRing.projZeroRingHom' G a * x = 0
      rw [h0, zero_mul]
    · rw [hx hm]
      show GradedRing.projZeroRingHom' G a * (0 : G 0) = 0
      exact mul_zero _
  · let inst : Module A (G 0) := Module.compHom (G 0) (GradedRing.projZeroRingHom' G)
    have : RingHomSurjective (GradedRing.projZeroRingHom' G) := ⟨hs⟩
    let l : (G 0) →ₛₗ[GradedRing.projZeroRingHom' G] (G 0) :=
      { toFun := id, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    exact l.isSemisimpleModule_iff_of_bijective Function.bijective_id
