import OMAStatements.S_arxiv_2010_01906
import Mathlib

/-- If ad B acts on the complement W through T, then the centralizer of B lies in the
Levi summand exactly when T is invertible (injective, in finite dimension). -/
theorem centralizerInLevi_iff_isUnit_aux {K L M W : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (e : L ≃ₗ[K] M × W) (B : L) (DB : Module.End K M) (T : Module.End K W)
    (hB : ∀ x : L, e ⁅B, x⁆ = (DB (e x).1, T (e x).2)) :
    OMA.S_arxiv_2010_01906.centralizerInLevi e B ↔ IsUnit T := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  constructor
  · intro h w hw
    have hx : ⁅B, e.symm (0, w)⁆ = 0 := by
      apply e.injective
      rw [hB, map_zero, e.apply_symm_apply]
      simp [hw]
    have h1 := h _ hx
    simpa using h1
  · intro h x hx
    have h1 := hB x
    rw [hx, map_zero] at h1
    have h2 : T (e x).2 = 0 := (congrArg Prod.snd h1).symm
    exact h _ h2

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01906.main := by
  intro K L M W _ _ _ _ _ _ _ _ e A Ass D Dss S N hA hAss hcomm hnil
  refine ⟨centralizerInLevi_iff_isUnit_aux e A D (S + N) hA, ⟨?_, ?_⟩,
    (centralizerInLevi_iff_isUnit_aux e Ass Dss S hAss).symm⟩
  · intro h
    have hc : Commute (-N) (S + N) := (hcomm.add_right (Commute.refl N)).neg_left
    have h1 := hnil.neg.isUnit_add_left_of_commute h hc
    simpa using h1
  · intro h
    exact hnil.isUnit_add_left_of_commute h hcomm
