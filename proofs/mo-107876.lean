import OMAStatements.S_mo_107876
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107876.main) := by
  intro h
  have hdisc : @DiscreteTopology Circle ⊥ := @DiscreteTopology.mk Circle ⊥ rfl
  have hsig : @SigmaCompactSpace Circle ⊥ := by
    refine h Circle Circle inferInstance ⊥ inferInstance (Monoid.toMulAction Circle)
      inferInstance inferInstance ⟨1⟩ inferInstance ?_ inferInstance ?_
    · refine @ContinuousSMul.mk Circle Circle _ ⊥ _ ((@continuous_prod_of_discrete_left Circle Circle Circle ⊥ _ _ hdisc _).mpr fun a => ?_)
      exact continuous_const.mul continuous_id
    · intro x y hxy
      refine ⟨dist x y, dist_pos.mpr hxy, fun g => le_of_eq ?_⟩
      show dist (x : ℂ) (y : ℂ) = dist ((g * x : Circle) : ℂ) ((g * y : Circle) : ℂ)
      rw [Circle.coe_mul, Circle.coe_mul, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul,
        Circle.norm_coe, one_mul]
  have hcount : (Set.univ : Set Circle).Countable := by
    rw [← @iUnion_compactCovering Circle ⊥ hsig]
    exact Set.countable_iUnion fun n =>
      (@IsCompact.finite_of_discrete Circle ⊥ _ hdisc
        (@isCompact_compactCovering Circle ⊥ hsig n)).countable
  have hc : Countable Circle := Set.countable_univ_iff.mp hcount
  have hc2 : Countable (Set.Ioc (-Real.pi) Real.pi) := Circle.argEquiv.countable_iff.mp hc
  have hc3 : (Set.Ioc (-Real.pi) Real.pi).Countable := Set.countable_coe_iff.mp hc2
  rw [Cardinal.Real.Ioc_countable_iff] at hc3
  linarith [Real.pi_pos]
