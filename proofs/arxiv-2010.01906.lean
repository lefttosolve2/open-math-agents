import OMAStatements.S_arxiv_2010_01906
import Mathlib

open OMA.S_arxiv_2010_01906

namespace OMA.X_arxiv_2010_01906

theorem cent_iff {K L M W : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (e : L ≃ₗ[K] M × W) (A : L) (D : Module.End K M) (T : Module.End K W)
    (hA : ∀ x : L, e ⁅A, x⁆ = (D (e x).1, T (e x).2)) :
    centralizerInLevi e A ↔ IsUnit T := by
  rw [Module.End.isUnit_iff]
  have hb : Function.Bijective T ↔ Function.Injective T :=
    ⟨fun h => h.1, fun h => ⟨h, LinearMap.injective_iff_surjective.mp h⟩⟩
  rw [hb]
  constructor
  · intro h
    rw [injective_iff_map_eq_zero]
    intro w hw
    have := h (e.symm (0, w)) (by
      apply e.injective
      rw [hA, map_zero]
      simp [hw])
    simpa using this
  · intro h x hx
    have h1 := hA x
    rw [hx, map_zero] at h1
    have h2 : T (e x).2 = 0 := (congrArg Prod.snd h1).symm
    exact (injective_iff_map_eq_zero T).mp h _ h2

end OMA.X_arxiv_2010_01906

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01906.main := by
  intro K L M W _ _ _ _ _ _ _ _ e A Ass D Dss S N hA hAss hc hN
  refine ⟨OMA.X_arxiv_2010_01906.cent_iff e A D (S + N) hA, ?_,
    (OMA.X_arxiv_2010_01906.cent_iff e Ass Dss S hAss).symm⟩
  constructor
  · intro h
    have hc' : Commute (-N) (S + N) := (hc.add_right (Commute.refl N)).neg_left
    have := hN.neg.isUnit_add_left_of_commute h hc'
    simpa using this
  · intro h
    exact hN.isUnit_add_left_of_commute h hc
