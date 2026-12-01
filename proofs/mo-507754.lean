import OMAStatements.S_mo_507754
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_507754.main := by
  classical
  intro F _ G _
  obtain ⟨t, ht⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic G)
  rw [Nat.card_eq_fintype_card] at ht
  refine ⟨t, ht, fun i => ?_⟩
  let f : G →* F := (Units.coeHom F).comp G.subtype
  have hf : Function.Injective f := Units.val_injective.comp Subtype.val_injective
  change (∑ g : G, f g ^ i) = if Fintype.card G ∣ i then (Fintype.card G : F) else 0
  split_ifs with hi
  · have hg (g : G) : f g ^ i = 1 := by
      have hpow : g ^ i = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (orderOf_dvd_card.trans hi)
      rw [← map_pow, hpow, map_one]
    simp [hg]
  · have hne : f t ^ i ≠ 1 := by
      intro h
      apply hi
      rw [← ht]
      apply orderOf_dvd_iff_pow_eq_one.mpr
      apply hf
      simpa using h
    have hs : f t ^ i * (∑ g : G, f g ^ i) = ∑ g : G, f g ^ i := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft t) _ _ (fun g => by
        change f t ^ i * f g ^ i = f (t * g) ^ i
        rw [map_mul, mul_pow])
    exact (mul_eq_zero.mp (show (f t ^ i - 1) * (∑ g : G, f g ^ i) = 0 by
      rw [sub_mul, one_mul, hs, sub_self])).resolve_left (sub_ne_zero.mpr hne)
