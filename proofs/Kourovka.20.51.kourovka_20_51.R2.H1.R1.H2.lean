import OMAReductions.R_Kourovka_20_51_kourovka_20_51_R2_H1_R1
import Mathlib

-- Step Kourovka.20.51.kourovka_20_51.R2.H1.R1.H2
-- Proof: by the Chinese remainder theorem it suffices to treat N = p^n. Since d divides p - 1, the cyclic group
-- (ZMod p)^* has an element w of order exactly d; lift it to a natural a and put u = a^(p^(n-1)). Then
-- p^n divides (a^d)^(p^(n-1)) - 1, so u^d = 1, and u reduces to w modulo p, so 1 - u^i is a unit for 0 < i < d.

namespace OMA.Step_Kourovka_R2_H1_R1_H2

theorem exists_order_d (p : ℕ) [hp : Fact p.Prime] (d : ℕ) (_hd0 : 0 < d) (hd : d ∣ p - 1) :
    ∃ w : ZMod p, w ^ d = 1 ∧ ∀ i : ℕ, 0 < i → i < d → w ^ i ≠ 1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out] at hg
  obtain ⟨k, hk⟩ := hd
  have hp1 : 0 < p - 1 := by have := hp.out.two_le; omega
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
  have hord : orderOf (g ^ k) = d := by
    rw [orderOf_pow_of_dvd hk0 (by rw [hg, hk]; exact Dvd.intro_left d rfl), hg, hk,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hk0)]
  refine ⟨((g ^ k : (ZMod p)ˣ) : ZMod p), ?_, ?_⟩
  · rw [← Units.val_pow_eq_pow_val, ← hord, pow_orderOf_eq_one, Units.val_one]
  · intro i hi hid h
    rw [← Units.val_pow_eq_pow_val, Units.val_eq_one] at h
    exact pow_ne_one_of_lt_orderOf (Nat.pos_iff_ne_zero.1 hi) (hord ▸ hid) h

theorem pow_prime_pow_self (p : ℕ) [Fact p.Prime] (w : ZMod p) (k : ℕ) : w ^ (p ^ k) = w := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_mul, ih, ZMod.pow_card]

theorem primePowCase (p n d : ℕ) (hp : p.Prime) (hn : 0 < n) (hd1 : 1 < d) (hd : d ∣ p - 1) :
    ∃ u : ZMod (p ^ n), u ^ d = 1 ∧ ∀ i : ℕ, 0 < i → i < d → IsUnit (1 - u ^ i) := by
  have := Fact.mk hp
  obtain ⟨w, hwd, hwi⟩ := exists_order_d p d (by omega) hd
  set a : ℕ := w.val with ha
  have haw : (a : ZMod p) = w := ZMod.natCast_zmod_val w
  have hdvd : p ∣ p ^ n := dvd_pow_self p (by omega)
  set φ := ZMod.castHom hdvd (ZMod p) with hφ
  refine ⟨(a : ZMod (p ^ n)) ^ (p ^ (n - 1)), ?_, ?_⟩
  · -- p divides a^d - 1
    have h1 : ((((a : ℤ) ^ d - 1 : ℤ)) : ZMod p) = 0 := by push_cast; rw [haw, hwd, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
    obtain ⟨m, hm⟩ := h1
    have h2 : ((p : ℕ) : ZMod (p ^ n)) ∣ ((a : ZMod (p ^ n)) ^ d) - 1 := by
      refine ⟨(m : ZMod (p ^ n)), ?_⟩
      have := congrArg (fun z : ℤ => (z : ZMod (p ^ n))) hm
      push_cast at this
      exact this
    have h3 := dvd_sub_pow_of_dvd_sub h2 (n - 1)
    rw [Nat.sub_add_cancel hn, one_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_dvd_iff, sub_eq_zero] at h3
    rw [← pow_mul, mul_comm, pow_mul, h3]
  · intro i hi hid
    set x : ZMod (p ^ n) := 1 - ((a : ZMod (p ^ n)) ^ (p ^ (n - 1))) ^ i with hx
    have himg : φ x ≠ 0 := by
      rw [hx, map_sub, map_one, map_pow, map_pow, map_natCast, haw, pow_prime_pow_self, sub_ne_zero]
      exact fun h => hwi i hi hid h.symm
    have hval : ¬ p ∣ x.val := by
      intro h
      apply himg
      rw [← ZMod.natCast_zmod_val x, map_natCast]
      first
        | exact (ZMod.natCast_eq_zero_iff_dvd _ _).2 h
        | exact (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).2 h
        | exact (ZMod.natCast_eq_zero_iff _ _).2 h
    rw [← ZMod.natCast_zmod_val x, ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd hp).2 hval).symm

theorem kourovkaH2 : ∀ d N : ℕ, 1 < d → 1 < N → (∀ r : ℕ, r.Prime → r ∣ N → d ∣ r - 1) →
    ∃ u : ZMod N, u ^ d = 1 ∧ ∀ i : ℕ, 0 < i → i < d → IsUnit (1 - u ^ i) := by
  intro d N hd
  induction N using Nat.recOnPosPrimePosCoprime with
  | prime_pow p n hp hn =>
    intro _ hr
    exact primePowCase p n d hp hn hd (hr p hp (dvd_pow_self p (by omega)))
  | zero => intro h; omega
  | one => intro h; omega
  | coprime a b ha hb hab iha ihb =>
    intro _ hr
    obtain ⟨ua, hua, hua'⟩ := iha ha (fun r hr' hra => hr r hr' (dvd_mul_of_dvd_left hra b))
    obtain ⟨ub, hub, hub'⟩ := ihb hb (fun r hr' hrb => hr r hr' (dvd_mul_of_dvd_right hrb a))
    set e := ZMod.chineseRemainder hab
    refine ⟨e.symm (ua, ub), ?_, ?_⟩
    · rw [← map_pow, Prod.pow_mk, hua, hub, Prod.mk_one_one, map_one]
    · intro i hi hid
      have : 1 - (e.symm (ua, ub)) ^ i = e.symm (1 - ua ^ i, 1 - ub ^ i) := by
        rw [← map_pow, Prod.pow_mk, ← Prod.mk_sub_mk, map_sub, Prod.mk_one_one, map_one]
      rw [this]
      exact (Prod.isUnit_iff.2 ⟨hua' i hi hid, hub' i hi hid⟩).map e.symm

end OMA.Step_Kourovka_R2_H1_R1_H2

theorem OMA.solution : OMA.R_Kourovka_20_51_kourovka_20_51_R2_H1_R1.H2 :=
  OMA.Step_Kourovka_R2_H1_R1_H2.kourovkaH2
