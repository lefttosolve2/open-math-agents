import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1_H2_R1_H3_R2

/-! Small prime divisors of binary cyclotomic values. -/

open Polynomial

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1_H2_R1_H3_R2.H2 := by
  intro n p k hn hp hle hd
  rcases k with _ | k
  · simp
  have : Fact p.Prime := ⟨hp⟩
  have hpow : (p : ℤ)^(k+1) ∣ (cyclotomic n ℤ).eval 2 := by
    apply Int.dvd_natAbs.mp
    exact_mod_cast hd
  have hv := (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero k)).trans hpow
  have hr : IsRoot (cyclotomic n (ZMod p)) 2 := by
    rw [IsRoot.def, ← map_cyclotomic_int n (ZMod p), eval_map]
    rw [show (2 : ZMod p) = (Int.castRingHom (ZMod p)) 2 by norm_num]
    change eval₂ (Int.castRingHom (ZMod p)) ((Int.castRingHom (ZMod p)) 2) _ = 0
    rwa [eval₂_hom, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hc : Nat.Coprime 2 p := coprime_of_root_cyclotomic (by omega : 0 < n) (a := 2) (by simpa using hr)
  have htwo : ¬ p ∣ 2 := hp.coprime_iff_not_dvd.mp hc.symm
  have hpn : p ∣ n := by
    by_contra hh
    have : NeZero (n : ZMod p) := NeZero.of_not_dvd (ZMod p) hh
    have ho := (isRoot_cyclotomic_iff.mp hr).eq_orderOf
    have hz : (2 : ZMod p) ≠ 0 := by
      exact_mod_cast (show ((2 : ℕ) : ZMod p) ≠ 0 from mt (CharP.cast_eq_zero_iff _ _ _).mp htwo)
    have hh' := ZMod.orderOf_dvd_card_sub_one hz
    rw [← ho] at hh'
    have := Nat.le_of_dvd (by have := hp.two_le; omega) hh'
    omega
  cases k with
  | zero => simpa using hpn
  | succ k =>
    exfalso
    obtain ⟨m, rfl⟩ := hpn
    have hm : 0 < m := by
      cases m <;> simp_all
    have hproper : m ∈ (p*m).properDivisors :=
      Nat.mem_properDivisors.mpr ⟨dvd_mul_left .., by nlinarith [hp.two_le]⟩
    have hprod := eval_dvd (x := (2 : ℤ))
      (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hproper)
    simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at hprod
    let x := (2 : ℤ)^m
    change (x-1) * _ ∣ _ at hprod
    rw [show (2 : ℤ)^(p*m) = x^p by rw [Nat.mul_comm p m, pow_mul]] at hprod
    change _ ∣ x^p-1 at hprod
    have hxp : (p : ℤ) ∣ x^p-1 := hv.trans ((dvd_mul_left ..).trans hprod)
    rw [← geom_sum_mul x p, mul_comm _ (x-1)] at hprod
    have hx : 1 < x := one_lt_pow₀ (by decide) hm.ne'
    have hsum := (mul_dvd_mul_iff_left (by omega : x-1 ≠ 0)).mp hprod
    have hx1 : (p : ℤ) ∣ x-1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hxp ⊢
      simpa [ZMod.pow_card] using hxp
    have hnx : ¬ (p : ℤ) ∣ x := by
      intro h
      have := dvd_sub h hx1
      simp at this
      norm_cast at this
      exact hp.not_dvd_one this
    have hone := emultiplicity_geom_sum₂_eq_one (R := ℤ) (Int.prime_iff_natAbs_prime.mpr (by simpa using hp))
      (hp.odd_of_ne_two (by rintro rfl; exact htwo dvd_rfl)) hx1 hnx
    simp only [one_pow, mul_one] at hone
    have hsq := (pow_dvd_pow (p : ℤ) (by omega : 2 ≤ k+1+1)).trans (hpow.trans hsum)
    exact (emultiplicity_eq_coe.mp (show emultiplicity (p : ℤ) _ = (↑(1 : ℕ) : ℕ∞) from hone)).2 hsq
