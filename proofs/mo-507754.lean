import OMAStatements.S_mo_507754
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_507754.main := by
  intro F _ G _
  haveI : IsCyclic G :=
    isCyclic_of_injective_ringHom ((Units.coeHom F).comp G.subtype)
      (Units.val_injective.comp Subtype.val_injective)
  obtain ⟨t, ht⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := G)
  rw [Nat.card_eq_fintype_card] at ht
  refine ⟨t, ht, fun i => ?_⟩
  split_ifs with hdvd
  · have h1 : ∀ g : G, (g.val.val : F) ^ i = 1 := by
      intro g
      obtain ⟨k, rfl⟩ := hdvd
      have hg : g ^ (Fintype.card G * k) = 1 := by
        rw [pow_mul, pow_card_eq_one, one_pow]
      have hval := congrArg (fun x : G => (x.val.val : F)) hg
      simpa using hval
    simp [h1]
  · set S : F := ∑ g : G, (g.val.val : F) ^ i
    have hmul : (t.val.val : F) ^ i * S = S := by
      simp only [S, Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun g => ?_
      change (t.val.val : F) ^ i * (g.val.val : F) ^ i = ((t * g).val.val : F) ^ i
      rw [← mul_pow]
      rfl
    have hne : (t.val.val : F) ^ i ≠ 1 := by
      intro heq
      have hpow : t ^ i = 1 := by
        apply Subtype.ext
        apply Units.ext
        simpa using heq
      exact hdvd (ht ▸ orderOf_dvd_iff_pow_eq_one.mpr hpow)
    have hzero : ((t.val.val : F) ^ i - 1) * S = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)
