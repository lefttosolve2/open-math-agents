import OMAStatements.S_arxiv_2010_01906
import Mathlib

open OMA.S_arxiv_2010_01906

namespace P2010

lemma unit_iff_inj {K W : Type*} [Field K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (T : Module.End K W) : IsUnit T ↔ ∀ w, T w = 0 → w = 0 := by
  rw [Module.End.isUnit_iff]
  constructor
  · intro h w hw; exact h.1 (by rw [hw, map_zero])
  · intro h
    have hi : Function.Injective T := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; exact h
    exact ⟨hi, LinearMap.injective_iff_surjective.mp hi⟩

lemma levi_iff {K L M W : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (e : L ≃ₗ[K] M × W) (A : L) (D : Module.End K M) (T : Module.End K W)
    (hA : ∀ x : L, e ⁅A, x⁆ = (D (e x).1, T (e x).2)) :
    centralizerInLevi e A ↔ IsUnit T := by
  rw [unit_iff_inj]
  constructor
  · intro h w hw
    have := h (e.symm (0, w)) (by
      apply e.injective
      rw [hA, LinearEquiv.apply_symm_apply, map_zero, map_zero]
      simp [hw])
    rwa [LinearEquiv.apply_symm_apply] at this
  · intro h x hx
    apply h
    have := hA x
    rw [hx, map_zero] at this
    exact (congrArg Prod.snd this).symm

end P2010

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01906.main := by
  intro K L M W _ _ _ _ _ _ _ _ e A Ass D Dss S N hA hAss hNS hN
  refine ⟨P2010.levi_iff e A D (S + N) hA, ⟨fun hu => ?_, fun hu => hN.isUnit_add_left_of_commute hu hNS⟩,
    (P2010.levi_iff e Ass Dss S hAss).symm⟩
  have hN' : IsNilpotent (-N) := hN.neg
  have hc : Commute (-N) (S + N) := (hNS.add_right (Commute.refl N)).neg_left
  have := hN'.isUnit_add_left_of_commute hu hc
  simpa using this

