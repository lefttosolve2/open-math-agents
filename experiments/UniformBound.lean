import Mathlib

namespace UniformBound

/-- If `r ∣ 2*a` but `r ∤ a`, then `r = 2*d` with `d ∣ a` and `a/d` odd. -/
lemma nat_order_split {r a : ℕ} (hr : r ∣ 2 * a) (hnot : ¬ r ∣ a) :
    ∃ d : ℕ, d ∣ a ∧ Odd (a / d) ∧ r = 2 * d := by
  have hrpos : 0 < r := by
    by_contra h
    have hr0 : r = 0 := by omega
    subst r
    obtain ⟨z, hz⟩ := hr
    have ha0 : a = 0 := by omega
    apply hnot
    rw [ha0]
  let s := a % r
  have hspos : 0 < s := by
    by_contra h
    have hs0 : s = 0 := by omega
    apply hnot
    exact Nat.dvd_of_mod_eq_zero (by simpa [s] using hs0)
  have hslt : s < r := Nat.mod_lt a hrpos
  have hdecomp : a = a / r * r + s := by rw [Nat.mul_comm, Nat.div_add_mod]
  have hle : 2 * (a / r) * r ≤ 2 * a := by
    nlinarith [Nat.div_mul_le_self a r]
  obtain ⟨k, hk⟩ := hr
  have hk_le : 2 * (a / r) ≤ k := by
    have hmul : r * (2 * (a / r)) ≤ r * k := by
      rw [← hk]
      nlinarith [hle]
    exact Nat.le_of_mul_le_mul_left hmul hrpos
  have hrdvd2s : r ∣ 2 * s := by
    refine ⟨k - 2 * (a / r), ?_⟩
    rw [Nat.mul_sub_left_distrib, ← hk]
    have hm : r * (2 * (a / r)) = 2 * ((a / r) * r) := by ring
    rw [hm]
    omega
  obtain ⟨t, ht⟩ := hrdvd2s
  have htpos : 0 < t := by
    by_contra h
    have : t = 0 := by omega
    subst t
    simp at ht
    omega
  have htlt : t < 2 := by
    have hlt : 2 * s < r * 2 := by nlinarith [hslt]
    rw [ht] at hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  have ht_eq : t = 1 := by omega
  have hrs : r = 2 * s := by rw [ht_eq] at ht; simpa using ht.symm
  have ha_eq : a = (2 * (a / r) + 1) * s := by
    calc a = (a / r) * r + s := hdecomp
      _ = (a / r) * (2 * s) + s := by rw [hrs]
      _ = (2 * (a / r) + 1) * s := by ring
  refine ⟨s, ?_, ?_, ?_⟩
  · rw [ha_eq]
    exact dvd_mul_left _ _
  · have hquot : a / s = 2 * (a / r) + 1 := by
      conv_lhs => rw [ha_eq]
      exact Nat.mul_div_left _ hspos
    rw [hquot]
    exact ⟨a / r, by ring⟩
  · exact hrs



/-- The order of `2` modulo an odd prime divisor of `2^a+1` is `2*d` with
`d ∣ a` and `a/d` odd. -/
lemma order_two_of_dvd_add_one {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpdvd : p ∣ 2 ^ a + 1) :
    ∃ d : ℕ, d ∣ a ∧ Odd (a / d) ∧ orderOf (2 : ZMod p) = 2 * d := by
  let r := orderOf (2 : ZMod p)
  have hneg : ((2 : ZMod p) ^ a) = -1 := by
    have hcast : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := by
      exact (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).2 hpdvd
    push_cast at hcast
    linear_combination hcast
  have hsq : ((2 : ZMod p) ^ (2 * a)) = 1 := by
    rw [Nat.mul_comm, pow_mul, hneg, neg_sq]
    norm_num
  have hrdiv : r ∣ 2 * a := by
    exact orderOf_dvd_of_pow_eq_one hsq
  have hrnotdiv : ¬ r ∣ a := by
    intro h
    have hone : ((2 : ZMod p) ^ a) = 1 := (orderOf_dvd_iff_pow_eq_one).1 h
    rw [hneg] at hone
    have htwozero : (2 : ZMod p) = 0 := by
      calc (2 : ZMod p) = 1 + 1 := by norm_num
        _ = 1 + (-1 : ZMod p) := by rw [hone]
        _ = 0 := by ring
    have hpdiv2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 htwozero
    have hple2 : p ≤ 2 := Nat.le_of_dvd (by norm_num) hpdiv2
    have hpge2 : 2 ≤ p := hp.two_le
    omega
  obtain ⟨d, hd, hodd, hrs⟩ := nat_order_split hrdiv hrnotdiv
  exact ⟨d, hd, hodd, hrs⟩

end UniformBound
