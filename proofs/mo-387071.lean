import OMAStatements.S_mo_387071
import Mathlib

open OMA.S_mo_387071

theorem OMA.solution : type_of% @OMA.S_mo_387071.main := by
  intro G _ _ a b hrel
  have ha1 : a = 1 := by
    by_contra ha_ne
    let c : G := b⁻¹ * a * b
    have hc_conj : MulAut.conj c a = a ^ 2 := hrel
    have hc_pow : ∀ k : ℕ, c ^ k * a * (c ^ k)⁻¹ = a ^ (2 ^ k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc c ^ (k + 1) * a * (c ^ (k + 1))⁻¹
            = c * (c ^ k * a * (c ^ k)⁻¹) * c⁻¹ := by
                rw [pow_succ', mul_inv_rev]; group
          _ = MulAut.conj c (a ^ (2 ^ k)) := by rw [ih]; rfl
          _ = (MulAut.conj c a) ^ (2 ^ k) := map_pow (MulAut.conj c) a (2 ^ k)
          _ = (a ^ 2) ^ (2 ^ k) := by rw [hc_conj]
          _ = a ^ (2 ^ (k + 1)) := by rw [← pow_mul, ← pow_succ']
    let n : ℕ := orderOf a
    have hn_pos : 0 < n := orderOf_pos_iff.mpr (isOfFinOrder_of_finite a)
    have hn_ne1 : n ≠ 1 := fun h => ha_ne (orderOf_eq_one_iff.mp h)
    have hcn : c ^ n = 1 := by
      have hc_eq : c = MulAut.conj b⁻¹ a := by
        simp [c]
      rw [hc_eq, ← map_pow, pow_orderOf_eq_one, map_one]
    have ha_eq : a ^ (2 ^ n) = a := by
      have h := hc_pow n
      rw [hcn, one_mul, inv_one, mul_one] at h
      exact h.symm
    have hpow_pos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have ha_sub : a ^ (2 ^ n - 1) = 1 := by
      apply mul_right_cancel (b := a)
      rw [← pow_succ, Nat.sub_add_cancel hpow_pos, ha_eq, one_mul]
    have hn_dvd : n ∣ 2 ^ n - 1 := orderOf_dvd_of_pow_eq_one ha_sub
    let p : ℕ := n.minFac
    have hp_prime : Nat.Prime p := Nat.minFac_prime hn_ne1
    have : Fact p.Prime := ⟨hp_prime⟩
    have hp_dvd : p ∣ 2 ^ n - 1 := dvd_trans (Nat.minFac_dvd n) hn_dvd
    have h2_pow : (2 : ZMod p) ^ n = 1 := by
      have hz : ((2 ^ n - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hp_dvd
      rw [Nat.cast_sub hpow_pos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hz
      exact hz
    have h2_ne0 : (2 : ZMod p) ≠ 0 := by
      intro h0
      rw [h0, zero_pow (by omega : n ≠ 0)] at h2_pow
      exact zero_ne_one h2_pow
    let u : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) h2_ne0
    have hu_n : u ^ n = 1 := by
      ext
      simpa [u] using h2_pow
    have hu_p : u ^ (p - 1) = 1 := by
      rw [← ZMod.card_units p]
      exact pow_card_eq_one
    have hd_dvd_n : orderOf u ∣ n := orderOf_dvd_of_pow_eq_one hu_n
    have hd_dvd_p : orderOf u ∣ p - 1 := orderOf_dvd_of_pow_eq_one hu_p
    have hd_eq1 : orderOf u = 1 := by
      by_contra hd_ne1
      let q : ℕ := (orderOf u).minFac
      have hq_prime : Nat.Prime q := Nat.minFac_prime hd_ne1
      have hq_dvd_n : q ∣ n := dvd_trans (Nat.minFac_dvd _) hd_dvd_n
      have hq_dvd_p : q ∣ p - 1 := dvd_trans (Nat.minFac_dvd _) hd_dvd_p
      have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd_n
      have hq_le_p : q ≤ p - 1 := Nat.le_of_dvd (by have := hp_prime.two_le; omega) hq_dvd_p
      have := hp_prime.two_le
      omega
    have hu1 : u = 1 := orderOf_eq_one_iff.mp hd_eq1
    have h21 : (2 : ZMod p) = 1 := congrArg Units.val hu1
    have h10 : (1 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 1 + 0 := by
        rw [one_add_one_eq_two, add_zero]
        exact h21
      exact add_left_cancel this
    exact one_ne_zero h10
  refine ⟨ha1, ?_⟩
  intro hgen
  rw [ha1] at hgen
  have hle : Subgroup.closure ({1, b} : Set G) ≤ Subgroup.zpowers b := by
    rw [Subgroup.closure_le]
    rintro y (hy | hy)
    · rw [hy]; exact Subgroup.one_mem _
    · rw [hy]; exact Subgroup.mem_zpowers b
  rw [hgen] at hle
  exact ⟨b, fun x => hle (Subgroup.mem_top x)⟩
