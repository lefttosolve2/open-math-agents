import OMAStatements.S_arxiv_2010_01906
import Mathlib

open OMA.S_arxiv_2010_01906 in
theorem OMA.key_lemma {K L M W : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (e : L ≃ₗ[K] M × W) (B : L) (D' : Module.End K M) (E : Module.End K W)
    (h : ∀ x : L, e ⁅B, x⁆ = (D' (e x).1, E (e x).2)) :
    centralizerInLevi e B ↔ IsUnit E := by
  rw [LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  constructor
  · intro hc w hw
    have hx := h (e.symm (0, w))
    simp only [LinearEquiv.apply_symm_apply, map_zero, hw] at hx
    have h0 : ⁅B, e.symm (0, w)⁆ = 0 := by
      apply e.injective
      rw [hx, map_zero]
      rfl
    have := hc _ h0
    simpa using this
  · intro hE x hx
    have h1 := h x
    rw [hx, map_zero] at h1
    have h2 : E (e x).2 = 0 := by
      have := congrArg Prod.snd h1
      simpa using this.symm
    exact hE _ h2

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01906.main := by
  intro K L M W _ _ _ _ _ _ _ _ e A Ass D Dss S N hA hAss hc hN
  refine ⟨OMA.key_lemma e A D (S + N) hA, ?_, (OMA.key_lemma e Ass Dss S hAss).symm⟩
  constructor
  · intro h
    have hcm : Commute (-N) (S + N) := (hc.add_right (Commute.refl N)).neg_left
    have := IsNilpotent.isUnit_add_left_of_commute hN.neg h hcm
    simpa using this
  · intro h
    exact IsNilpotent.isUnit_add_left_of_commute hN h hc
