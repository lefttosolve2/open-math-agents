import OMAStatements.S_mo_387071
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement

-- Problem: finite quotients of Baumslag's group are cyclic (MathOverflow 387071)
-- Upstream: formal-conjectures statements/mo-387071.lean (declaration OMA.S_mo_387071.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- With x = a^b and m = ord a = ord x: x^k a x^-k = a^(2^k), so a = a^(2^m) and m ∣ 2^m - 1.
-- That forces m = 1: for the least prime p ∣ m, the order of 2 mod p divides m and p - 1,
-- so it is 1, i.e. p ∣ 1.

namespace OMA.P387071

theorem nt (m : ℕ) (hm : 0 < m) (h : m ∣ 2 ^ m - 1) : m = 1 := by
  by_contra hne
  have hm1 : m ≠ 1 := hne
  set p := m.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime hm1
  haveI := Fact.mk hp
  have hpm : p ∣ m := Nat.minFac_dvd m
  have hp2m : p ∣ 2 ^ m - 1 := dvd_trans hpm h
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hp2 : p ≠ 2 := by
    intro h2
    rw [h2] at hp2m
    have h3 : 2 ∣ 2 ^ m := dvd_pow_self 2 (by omega)
    have h4 := Nat.dvd_sub h3 hp2m
    rw [show 2 ^ m - (2 ^ m - 1) = 1 by omega] at h4
    omega
  have hz : ((2 ^ m - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hp2m
  rw [Nat.cast_sub h1] at hz
  push_cast at hz
  have hpow : (2 : ZMod p) ^ m = 1 := sub_eq_zero.1 hz
  have hne2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this
    exact hp2 this
  set d := orderOf (2 : ZMod p) with hd
  have hdm : d ∣ m := orderOf_dvd_of_pow_eq_one hpow
  have hdp : d ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hne2
  have hd1 : d = 1 := by
    by_contra hd1
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdm hm
    have hq : d.minFac.Prime := Nat.minFac_prime hd1
    have hqm : d.minFac ∣ m := dvd_trans (Nat.minFac_dvd d) hdm
    have hle : p ≤ d.minFac := Nat.minFac_le_of_dvd hq.two_le hqm
    have hle2 : d.minFac ≤ d := Nat.minFac_le hdpos
    have hle3 : d ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) hdp
    have := hp.two_le
    omega
  rw [hd, orderOf_eq_one_iff] at hd1
  have : ((2 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by exact_mod_cast hd1
  rw [ZMod.natCast_eq_natCast_iff'] at this
  have h2p : 2 % p = 2 := Nat.mod_eq_of_lt (by have := hp.two_le; omega)
  have h1p : 1 % p = 1 := Nat.mod_eq_of_lt (by have := hp.two_le; omega)
  omega

end OMA.P387071

open OMA.P387071 in
theorem OMA.solution : type_of% @OMA.S_mo_387071.main := by
  intro G _ _ a b hrel
  haveI := Fintype.ofFinite G
  set x := b⁻¹ * a * b with hx
  have key : ∀ k : ℕ, x ^ k * a * (x ^ k)⁻¹ = a ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_inv_rev, show x * x ^ k * a * ((x ^ k)⁻¹ * x⁻¹) =
        x * (x ^ k * a * (x ^ k)⁻¹) * x⁻¹ by group, ih, ← conj_pow, hrel, ← pow_mul, pow_succ, mul_comm]
  set m := orderOf a with hm
  have hmpos : 0 < m := orderOf_pos a
  have hxm : x ^ m = 1 := by
    rw [hx, show b⁻¹ * a * b = b⁻¹ * a * b⁻¹⁻¹ by rw [inv_inv], conj_pow, hm,
      pow_orderOf_eq_one]
    group
  have h := key m
  rw [hxm] at h
  simp only [one_mul, inv_one, mul_one] at h
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h2 : a ^ (2 ^ m - 1) = 1 := by
    have e : a ^ (2 ^ m - 1) * a = a := by
      rw [← pow_succ, Nat.sub_add_cancel h1, ← h]
    exact mul_eq_right.1 e
  have hdvd : m ∣ 2 ^ m - 1 := orderOf_dvd_of_pow_eq_one h2
  have hm1 := nt m hmpos hdvd
  have ha : a = 1 := by rw [← orderOf_eq_one_iff, ← hm, hm1]
  refine ⟨ha, fun htop => ?_⟩
  rw [isCyclic_iff_exists_zpowers_eq_top]
  refine ⟨b, ?_⟩
  rw [Subgroup.zpowers_eq_closure, ← htop, ha, Subgroup.closure_insert_one]
