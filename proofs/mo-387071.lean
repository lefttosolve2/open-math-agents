import OMAStatements.S_mo_387071
import Mathlib

theorem OMA.nat387071 (n : ℕ) (hn : 0 < n) (h : n ∣ 2 ^ n - 1) : n = 1 := by
  by_contra hne
  have hp := Nat.minFac_prime hne
  obtain ⟨p, hpdef⟩ : ∃ p, p = n.minFac := ⟨_, rfl⟩
  rw [← hpdef] at hp
  haveI : Fact p.Prime := ⟨hp⟩
  have hpn : p ∣ n := hpdef ▸ Nat.minFac_dvd n
  have h2 : (2 : ZMod p) ^ n = 1 := by
    have h3 : ((2 ^ n - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (hpn.trans h)
    rw [Nat.cast_sub Nat.one_le_two_pow] at h3
    push_cast at h3
    exact sub_eq_zero.1 h3
  have hne2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn.ne'] at h2
    exact zero_ne_one h2
  have hd1 : orderOf (2 : ZMod p) ∣ n := orderOf_dvd_of_pow_eq_one h2
  have hd2 : orderOf (2 : ZMod p) ∣ p - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hne2)
  have hp1 : 0 < p - 1 := by have := hp.two_le; omega
  have hdle : orderOf (2 : ZMod p) ≤ p - 1 := Nat.le_of_dvd hp1 hd2
  by_cases hd : orderOf (2 : ZMod p) = 1
  · have h21 : (2 : ZMod p) = 1 := orderOf_eq_one_iff.1 hd
    have h10 : (1 : ZMod p) = 0 := by
      have h5 : (2 : ZMod p) = 1 + 1 := by norm_num
      rw [h5] at h21
      exact (add_eq_left.1 h21)
    exact one_ne_zero h10
  · have hq := Nat.minFac_prime hd
    have hqn : (orderOf (2 : ZMod p)).minFac ∣ n := (Nat.minFac_dvd _).trans hd1
    have h6 : n.minFac ≤ (orderOf (2 : ZMod p)).minFac := Nat.minFac_le_of_dvd hq.two_le hqn
    have h7 : (orderOf (2 : ZMod p)).minFac ≤ orderOf (2 : ZMod p) :=
      Nat.minFac_le (Nat.pos_of_ne_zero (fun h0 => by rw [h0] at hd1; exact hn.ne' (Nat.eq_zero_of_zero_dvd hd1)))
    rw [← hpdef] at h6
    omega

theorem OMA.solution : type_of% @OMA.S_mo_387071.main := by
  intro G _ _ a b hrel
  obtain ⟨c, hc⟩ : ∃ c : G, c = b⁻¹ * a * b := ⟨_, rfl⟩
  rw [← hc] at hrel
  have hk : ∀ k : ℕ, c ^ k * a * (c ^ k)⁻¹ = a ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : c ^ (k + 1) * a * (c ^ (k + 1))⁻¹ = c * (c ^ k * a * (c ^ k)⁻¹) * c⁻¹ := by
        rw [pow_succ']
        group
      rw [e, ih, ← conj_pow, hrel, ← pow_mul, ← pow_succ']
  have hcn : c ^ orderOf a = 1 := by
    have h1 := conj_pow (a := b⁻¹) (b := a) (i := orderOf a)
    rw [inv_inv] at h1
    rw [hc, h1, pow_orderOf_eq_one, mul_one, inv_mul_cancel]
  have h1 := hk (orderOf a)
  rw [hcn, one_mul, inv_one, mul_one] at h1
  have h2 : a ^ (2 ^ orderOf a - 1) = 1 := by
    have h3 : a ^ (2 ^ orderOf a - 1) * a = 1 * a := by
      rw [pow_sub_one_mul (by positivity), one_mul]
      exact h1.symm
    exact mul_right_cancel h3
  have h4 : orderOf a = 1 :=
    OMA.nat387071 _ (orderOf_pos a) (orderOf_dvd_of_pow_eq_one h2)
  have ha : a = 1 := orderOf_eq_one_iff.1 h4
  refine ⟨ha, fun htop => ?_⟩
  refine ⟨⟨b, fun g => ?_⟩⟩
  have hg : g ∈ Subgroup.closure ({a, b} : Set G) := htop ▸ Subgroup.mem_top g
  have hle : Subgroup.closure ({a, b} : Set G) ≤ Subgroup.zpowers b := by
    rw [Subgroup.closure_le]
    intro x hx
    rcases hx with rfl | rfl
    · rw [ha]
      exact Subgroup.one_mem _
    · exact Subgroup.mem_zpowers _
  exact hle hg
