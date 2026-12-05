import OMAStatements.S_arxiv_2010_01906

namespace OMA.S_arxiv_2010_01906

lemma centralizerInLevi_iff_isUnit_of_blocks {K L M W : Type*}
    [Field K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W]
    (e : L ≃ₗ[K] M × W) (A : L) (D : Module.End K M) (T : Module.End K W)
    (hblock : ∀ x : L, e ⁅A, x⁆ = (D (e x).1, T (e x).2)) :
    centralizerInLevi e A ↔ IsUnit T := by
  rw [LinearMap.isUnit_iff_ker_eq_bot]
  constructor
  · intro h
    apply (Submodule.eq_bot_iff (LinearMap.ker T)).mpr
    intro w hw
    have hw0 := LinearMap.mem_ker.mp hw
    have hz : ⁅A, e.symm (0, w)⁆ = 0 := by
      apply e.injective
      rw [hblock, e.apply_symm_apply, map_zero e]
      change (D 0, T w) = (0, 0)
      rw [map_zero, hw0]
    simpa only [LinearEquiv.apply_symm_apply] using h _ hz
  · intro h x hx
    have hTx : T (e x).2 = 0 := by
      have he := congrArg Prod.snd (hblock x).symm
      simpa only [hx, map_zero, Prod.snd_zero] using he
    have hm : (e x).2 ∈ LinearMap.ker T := LinearMap.mem_ker.mpr hTx
    rw [h] at hm
    exact (Submodule.mem_bot K).mp hm

end OMA.S_arxiv_2010_01906

open OMA.S_arxiv_2010_01906

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_01906.main := by
  intro K L M W _ _ _ _ _ _ _ _ e A Ass D Dss S N hA hAss hcomm hnil
  refine ⟨centralizerInLevi_iff_isUnit_of_blocks e A D (S + N) hA, ?_,
    (centralizerInLevi_iff_isUnit_of_blocks e Ass Dss S hAss).symm⟩
  constructor
  · intro hsum
    have hneg : Commute (-N) (S + N) := (hcomm.add_right (Commute.refl N)).neg_left
    simpa only [add_assoc, add_neg_cancel, add_zero] using
      hnil.neg.isUnit_add_left_of_commute hsum hneg
  · intro hS
    exact hnil.isUnit_add_left_of_commute hS hcomm
