import OMAStatements.S_mo_387071
import Mathlib

namespace MO387071

theorem dvd_two_pow (n : ℕ) (hn : 0 < n) (h : n ∣ 2 ^ n - 1) : n = 1 := by
  by_contra hn1
  have hp : (n.minFac).Prime := Nat.minFac_prime hn1
  have hF : Fact (n.minFac).Prime := ⟨hp⟩
  have hpn : n.minFac ∣ 2 ^ n - 1 := (Nat.minFac_dvd n).trans h
  have h2ne : (2 : ZMod n.minFac) ≠ 0 := by
    intro h0
    have h1 : ((2 : ℕ) : ZMod n.minFac) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at h1
    have h2 : n.minFac = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h1
    rw [h2] at hpn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h3 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pow_succ] at hpn
    omega
  have hpow : (2 : ZMod n.minFac) ^ n = 1 := by
    have h0 : ((2 ^ n - 1 : ℕ) : ZMod n.minFac) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpn
    rw [Nat.cast_sub Nat.one_le_two_pow] at h0
    push_cast at h0
    exact sub_eq_zero.mp h0
  have hd1 : orderOf (2 : ZMod n.minFac) ∣ n := orderOf_dvd_of_pow_eq_one hpow
  have hd2 : orderOf (2 : ZMod n.minFac) ∣ n.minFac - 1 := ZMod.orderOf_dvd_card_sub_one h2ne
  have hd3 : orderOf (2 : ZMod n.minFac) ≠ 1 := by
    intro h1
    rw [orderOf_eq_one_iff] at h1
    have h2 : (1 : ZMod n.minFac) = 0 := by linear_combination h1
    exact one_ne_zero h2
  have hd0 : 0 < orderOf (2 : ZMod n.minFac) := Nat.pos_of_dvd_of_pos hd1 hn
  have h4 : n.minFac ≤ orderOf (2 : ZMod n.minFac) := Nat.minFac_le_of_dvd (by omega) hd1
  have h5 : orderOf (2 : ZMod n.minFac) ≤ n.minFac - 1 :=
    Nat.le_of_dvd (by have := hp.two_le; omega) hd2
  have h6 := hp.two_le
  omega

end MO387071

theorem OMA.solution : type_of% @OMA.S_mo_387071.main := by
  intro G _ _ a b h
  have hconj : ∀ k : ℕ, (b⁻¹ * a * b) ^ k * a * ((b⁻¹ * a * b) ^ k)⁻¹ = a ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : (b⁻¹ * a * b) ^ (k + 1) * a * ((b⁻¹ * a * b) ^ (k + 1))⁻¹
          = (b⁻¹ * a * b) * ((b⁻¹ * a * b) ^ k * a * ((b⁻¹ * a * b) ^ k)⁻¹) * (b⁻¹ * a * b)⁻¹ := by
        rw [pow_succ', mul_inv_rev]
        simp only [mul_assoc]
      rw [e, ih, ← conj_pow, h, ← pow_mul, ← pow_succ']
  have hc : (b⁻¹ * a * b) ^ orderOf a = 1 := by
    have e : b⁻¹ * a * b = b⁻¹ * a * (b⁻¹)⁻¹ := by rw [inv_inv]
    rw [e, conj_pow, pow_orderOf_eq_one, mul_one, mul_inv_cancel]
  have h1 := hconj (orderOf a)
  rw [hc, one_mul, inv_one, mul_one] at h1
  have hpos : 0 < orderOf a := orderOf_pos a
  have h2 : a ^ (2 ^ orderOf a - 1) = 1 := by
    have h3 : a ^ (2 ^ orderOf a - 1) * a = a := by
      rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
      exact h1.symm
    exact mul_eq_right.mp h3
  have h4 : orderOf a = 1 :=
    MO387071.dvd_two_pow _ hpos (orderOf_dvd_of_pow_eq_one h2)
  have ha : a = 1 := orderOf_eq_one_iff.mp h4
  refine ⟨ha, fun htop => ?_⟩
  rw [isCyclic_iff_exists_zpowers_eq_top]
  refine ⟨b, top_le_iff.mp ?_⟩
  rw [← htop, Subgroup.closure_le]
  intro x hx
  rcases hx with rfl | rfl
  · rw [ha]
    exact Subgroup.one_mem _
  · exact Subgroup.mem_zpowers _
