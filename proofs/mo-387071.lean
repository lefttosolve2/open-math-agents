import OMAStatements.S_mo_387071
import Mathlib

namespace OMA.Aux387071

lemma nt (N : ℕ) (hN : 0 < N) (h : N ∣ 2 ^ N - 1) : N = 1 := by
  by_contra hne
  have hp : (N.minFac).Prime := Nat.minFac_prime hne
  haveI hfact : Fact (N.minFac).Prime := ⟨hp⟩
  have hpN : N.minFac ∣ N := Nat.minFac_dvd N
  have hp2 : N.minFac ∣ 2 ^ N - 1 := hpN.trans h
  have h1 : (2 : ZMod N.minFac) ^ N = 1 := by
    have h2 : ((2 ^ N - 1 : ℕ) : ZMod N.minFac) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hp2
    rw [Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_one, sub_eq_zero] at h2
    exact_mod_cast h2
  have h20 : (2 : ZMod N.minFac) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hN.ne'] at h1
    exact zero_ne_one h1
  have h3 : (2 : ZMod N.minFac) ^ (N.minFac - 1) = 1 := ZMod.pow_card_sub_one_eq_one h20
  have hcop : Nat.gcd N (N.minFac - 1) = 1 := by
    by_contra hg
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hg
    have hqN : q ∣ N := hqd.trans (Nat.gcd_dvd_left _ _)
    have hqp : q ∣ N.minFac - 1 := hqd.trans (Nat.gcd_dvd_right _ _)
    have h4 : N.minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le hqN
    have h5 : q ≤ N.minFac - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hqp
    have h6 := hp.two_le
    omega
  have hord1 : orderOf (2 : ZMod N.minFac) ∣ N := orderOf_dvd_of_pow_eq_one h1
  have hord2 : orderOf (2 : ZMod N.minFac) ∣ N.minFac - 1 := orderOf_dvd_of_pow_eq_one h3
  have hord3 := Nat.dvd_gcd hord1 hord2
  rw [hcop] at hord3
  have hord : orderOf (2 : ZMod N.minFac) = 1 := Nat.dvd_one.mp hord3
  rw [orderOf_eq_one_iff] at hord
  have h7 : (1 : ZMod N.minFac) = 0 := by
    have h6 : (2 : ZMod N.minFac) = 1 + 1 := by norm_num
    rw [h6] at hord
    linear_combination hord
  exact one_ne_zero h7

lemma conjpow {G : Type} [Group G] (c a : G) (h : c * a * c⁻¹ = a ^ 2) (k : ℕ) :
    c ^ k * a * (c ^ k)⁻¹ = a ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : c ^ (k + 1) * a * (c ^ (k + 1))⁻¹ = c * (c ^ k * a * (c ^ k)⁻¹) * c⁻¹ := by
      rw [pow_succ', mul_inv_rev]
      simp only [mul_assoc]
    rw [e, ih, ← conj_pow, h, ← pow_mul, pow_succ']

end OMA.Aux387071

theorem OMA.solution : type_of% @OMA.S_mo_387071.main := by
  intro G _ _ a b h
  have key := OMA.Aux387071.conjpow (b⁻¹ * a * b) a h
  have hN : 0 < orderOf a := orderOf_pos a
  have hcN : (b⁻¹ * a * b) ^ orderOf a = 1 := by
    have e : b⁻¹ * a * b = b⁻¹ * a * (b⁻¹)⁻¹ := by rw [inv_inv]
    rw [e, conj_pow, pow_orderOf_eq_one, mul_one, mul_inv_cancel]
  have h2 := key (orderOf a)
  rw [hcN, one_mul, inv_one, mul_one] at h2
  have h3 : a ^ (2 ^ orderOf a - 1) = 1 := by
    have h4 : a ^ (2 ^ orderOf a - 1) * a = 1 * a := by
      rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow, one_mul]
      exact h2.symm
    exact mul_right_cancel h4
  have hdvd : orderOf a ∣ 2 ^ orderOf a - 1 := orderOf_dvd_of_pow_eq_one h3
  have hN1 : orderOf a = 1 := OMA.Aux387071.nt _ hN hdvd
  have ha : a = 1 := orderOf_eq_one_iff.mp hN1
  refine ⟨ha, ?_⟩
  intro hgen
  rw [ha] at hgen
  rw [isCyclic_iff_exists_zpowers_eq_top]
  refine ⟨b, ?_⟩
  rw [eq_top_iff, ← hgen, Subgroup.closure_le]
  rintro y (rfl | rfl)
  · exact one_mem _
  · exact Subgroup.mem_zpowers _
