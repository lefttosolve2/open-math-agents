import OMAStatements.S_mo_117296
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_117296.main := by
  intro p ℓ hp hℓ
  haveI := Fact.mk hℓ
  have cast : ∀ n : ℤ, (((∑ i ∈ Finset.range p, n ^ i : ℤ)) : ZMod ℓ) = ∑ i ∈ Finset.range p, ((n : ZMod ℓ)) ^ i := by
    intro n; push_cast; rfl
  constructor
  · rintro ⟨n, hn⟩
    have h0 : ∑ i ∈ Finset.range p, ((n : ZMod ℓ)) ^ i = 0 := by
      rw [← cast]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hn
    by_cases hx : (n : ZMod ℓ) = 1
    · left
      rw [hx] at h0
      simp at h0
      have : ℓ ∣ p := (ZMod.natCast_eq_zero_iff _ _).1 h0
      exact (Nat.prime_dvd_prime_iff_eq hℓ hp).1 this
    · right
      have hxp : (n : ZMod ℓ) ^ p = 1 := by
        have := geom_sum_mul (n : ZMod ℓ) p
        rw [h0, zero_mul] at this
        exact (sub_eq_zero.1 this.symm)
      have hord : orderOf (n : ZMod ℓ) = p := by
        rcases (Nat.dvd_prime hp).1 (orderOf_dvd_of_pow_eq_one hxp) with h | h
        · exact absurd (orderOf_eq_one_iff.1 h) hx
        · exact h
      have hx0 : (n : ZMod ℓ) ≠ 0 := by
        intro h; rw [h, zero_pow hp.ne_zero] at hxp; exact zero_ne_one hxp
      have hd := ZMod.orderOf_dvd_card_sub_one hx0
      rw [hord] at hd
      exact ((Nat.modEq_iff_dvd' hℓ.one_lt.le).2 hd).symm
  · rintro (rfl | h)
    · refine ⟨1, ?_⟩
      simp
    · have hd : p ∣ ℓ - 1 := (Nat.modEq_iff_dvd' hℓ.one_lt.le).1 h.symm
      haveI := Fact.mk hp
      have hcard : p ∣ Fintype.card (ZMod ℓ)ˣ := by
        rw [ZMod.card_units_eq_totient, Nat.totient_prime hℓ]; exact hd
      obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p hcard
      have hxp : (g : ZMod ℓ) ^ p = 1 := by
        rw [← Units.val_pow_eq_pow_val, ← hg, pow_orderOf_eq_one, Units.val_one]
      have hx1 : (g : ZMod ℓ) ≠ 1 := by
        intro h1
        have : g = 1 := Units.ext h1
        rw [this, orderOf_one] at hg; exact hp.one_lt.ne hg
      refine ⟨((g : ZMod ℓ).val : ℤ), ?_⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, cast]
      have : ((((g : ZMod ℓ).val : ℤ)) : ZMod ℓ) = (g : ZMod ℓ) := by simp
      rw [this]
      have := geom_sum_mul (g : ZMod ℓ) p
      rw [hxp, sub_self] at this
      exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hx1)
