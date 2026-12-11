import OMAReductions.R_oeis_a185104_R1
import Mathlib

/-!
# Pocklington Primality Certificate for the 23-Digit Repunit `R₂₃` (`oeis-a185104.R1.H2`)

Certifies `(repunit 23).Prime` (`R₂₃ = 11,111,111,111,111,111,111,111`) using base `a = 2` and the
prime divisors `q₁ = 8,779`, `q₂ = 21,649`, and `q₃ = 513,239` of `R₂₃ - 1`, whose product
`F = 97,544,444,443,469` satisfies `F² > R₂₃`.
-/

namespace PocklingtonPrimalityCertificate

def powMod (b e m : ℕ) : ℕ :=
  if m = 0 then 0
  else
    let rec loop (b e acc : ℕ) : ℕ :=
      if h : e = 0 then acc % m
      else
        let acc1 := if e % 2 = 1 then (acc * b) % m else acc
        loop ((b * b) % m) (e / 2) acc1
    termination_by e
    decreasing_by omega
    loop (b % m) e 1

lemma powMod_eq (b e m : ℕ) (hm : 0 < m) : powMod b e m = (b ^ e) % m := by
  unfold powMod
  rw [if_neg hm.ne']
  suffices ∀ (x k acc : ℕ), powMod.loop m (x % m) k acc = (acc * x ^ k) % m by
    simpa using this b e 1
  intro x k
  induction k using Nat.strongRecOn generalizing x with
  | ind k ih =>
    intro acc
    unfold powMod.loop
    by_cases hk : k = 0
    · simp [hk]
    · rw [dif_neg hk]
      have hlt : k / 2 < k := Nat.div_lt_self (Nat.pos_of_ne_zero hk) (by decide)
      have hsq : ((x % m * (x % m)) % m) = (x * x) % m := by simp [Nat.mul_mod]
      have h2 := ih (k / 2) hlt (x * x) (if k % 2 = 1 then (acc * (x % m)) % m else acc)
      rw [hsq, h2]
      rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
      · rw [if_neg (by omega : ¬ k % 2 = 1)]
        have hpow : x ^ k = (x * x) ^ (k / 2) := by
          conv_lhs => rw [← Nat.div_add_mod k 2, h0, add_zero, pow_mul]
          ring
        rw [hpow]
      · rw [if_pos h1]
        have hpow : x ^ k = x * (x * x) ^ (k / 2) := by
          conv_lhs => rw [← Nat.div_add_mod k 2, h1, pow_add, pow_one, pow_mul]
          ring
        rw [hpow, ← mul_assoc]
        calc ((acc * (x % m)) % m * (x * x) ^ (k / 2)) % m
            = (acc * (x % m) * (x * x) ^ (k / 2)) % m := Nat.mod_mul_mod _ _ _
          _ = (((acc * (x % m)) % m) * ((x * x) ^ (k / 2) % m)) % m := by rw [Nat.mul_mod]
          _ = (((acc * x) % m) * ((x * x) ^ (k / 2) % m)) % m := by simp [Nat.mul_mod]
          _ = (acc * x * (x * x) ^ (k / 2)) % m := by rw [← Nat.mul_mod]

lemma prime_factor_dvd_order {n p q a : ℕ} (hn : 1 < n) (hp : p.Prime) (hpn : p ∣ n)
    (hq : q.Prime) (hdvd : q ∣ n - 1)
    (hfermat : powMod a (n - 1) n = 1)
    (hgcd : Nat.gcd (powMod a ((n - 1) / q) n + n - 1) n = 1) :
    letI : Fact p.Prime := ⟨hp⟩
    ∃ u : (ZMod p)ˣ, q ∣ orderOf u ∧ orderOf u ∣ p - 1 ∧
      ∀ q' : ℕ, q'.Prime → q' ∣ n - 1 →
        Nat.gcd (powMod a ((n - 1) / q') n + n - 1) n = 1 → q' ∣ orderOf u := by
  letI : Fact p.Prime := ⟨hp⟩
  have hm_pos : 0 < n := by omega
  have hf_mod : (a ^ (n - 1)) % n = 1 := by rw [← powMod_eq a (n - 1) n hm_pos, hfermat]
  have hf_zmod : ((a : ZMod p) ^ (n - 1)) = 1 := by
    have hd : n ∣ a ^ (n - 1) + n - 1 := by
      refine Nat.dvd_of_mod_eq_zero ?_
      have h1 : 1 ≤ a ^ (n - 1) := by
        by_contra h0
        have heq0 : a ^ (n - 1) = 0 := by omega
        rw [heq0, Nat.zero_mod] at hf_mod; omega
      have hsub : a ^ (n - 1) + n - 1 = (a ^ (n - 1) - 1) + n := by omega
      rw [hsub, Nat.add_mod_right]
      have := Nat.div_add_mod (a ^ (n - 1)) n
      have hsub2 : a ^ (n - 1) - 1 = n * (a ^ (n - 1) / n) := by omega
      rw [hsub2, Nat.mul_mod_right]
    have hp_dvd : p ∣ a ^ (n - 1) + n - 1 := dvd_trans hpn hd
    have hz : ((a ^ (n - 1) + n - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hp_dvd
    have hnz : ((n : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpn
    have hge1 : 1 ≤ a ^ (n - 1) + n := by omega
    push_cast [Nat.cast_sub hge1, hnz] at hz
    linear_combination hz
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hf_zmod; exact zero_ne_one hf_zmod
  let u : (ZMod p)ˣ := Units.mk0 (a : ZMod p) ha0
  have hu_pow : u ^ (n - 1) = 1 := by ext; simp [u, hf_zmod]
  have hord_dvd : orderOf u ∣ n - 1 := orderOf_dvd_of_pow_eq_one hu_pow
  have hstep : ∀ q' : ℕ, q'.Prime → q' ∣ n - 1 →
      Nat.gcd (powMod a ((n - 1) / q') n + n - 1) n = 1 → q' ∣ orderOf u := by
    intro q' hq' hdvd' hgcd'
    by_contra hnd
    have hcop : Nat.Coprime q' (orderOf u) := hq'.coprime_iff_not_dvd.mpr hnd
    have hdvd_div : orderOf u ∣ (n - 1) / q' := by
      obtain ⟨k, hk⟩ := hdvd'
      rw [hk, Nat.mul_div_cancel_left _ hq'.pos]
      exact hcop.symm.dvd_of_dvd_mul_left (hk ▸ hord_dvd)
    have hu_div : u ^ ((n - 1) / q') = 1 := orderOf_dvd_iff_pow_eq_one.mp hdvd_div
    have hz_div : ((a : ZMod p) ^ ((n - 1) / q')) = 1 := by
      have := congr_arg Units.val hu_div; simpa [u] using this
    set r := powMod a ((n - 1) / q') n
    have hr_eq : r = (a ^ ((n - 1) / q')) % n := powMod_eq a ((n - 1) / q') n hm_pos
    have hr_zmod : (r : ZMod p) = 1 := by
      have hmod_dvd : n ∣ a ^ ((n - 1) / q') - r := by rw [hr_eq]; exact Nat.dvd_sub_mod _
      have hp_mod : p ∣ a ^ ((n - 1) / q') - r := dvd_trans hpn hmod_dvd
      have hle : r ≤ a ^ ((n - 1) / q') := by rw [hr_eq]; exact Nat.mod_le _ _
      have hz0 : ((a ^ ((n - 1) / q') - r : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hp_mod
      push_cast [Nat.cast_sub hle] at hz0
      linear_combination -hz0 + hz_div
    have hp_dvd_r1 : p ∣ r + n - 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      have hge1 : 1 ≤ r + n := by omega
      have hnz : ((n : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpn
      push_cast [Nat.cast_sub hge1, hnz, hr_zmod]; ring
    have hp_gcd : p ∣ Nat.gcd (r + n - 1) n := Nat.dvd_gcd hp_dvd_r1 hpn
    rw [hgcd'] at hp_gcd
    exact Nat.not_lt.mpr (Nat.le_of_dvd zero_lt_one hp_gcd) hp.one_lt
  have hord_card : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [ZMod.card_units_eq_totient, Nat.totient_prime hp] at hord_card
  exact ⟨u, hstep q hq hdvd hgcd, hord_card, hstep⟩

end PocklingtonPrimalityCertificate


open PocklingtonPrimalityCertificate OMA.S_oeis_a185104 in
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 250000 in
theorem OMA.solution : OMA.R_oeis_a185104_R1.H2 := by
  unfold OMA.R_oeis_a185104_R1.H2
  have hn_eq : repunit 23 = 11111111111111111111111 := by norm_num [repunit]
  rw [hn_eq]
  let n : ℕ := 11111111111111111111111
  change n.Prime
  have hq1 : Nat.Prime 8779 := by norm_num
  have hq2 : Nat.Prime 21649 := by norm_num
  have hq3 : Nat.Prime 513239 := by norm_num
  by_contra hnp
  have hp : (n.minFac).Prime := Nat.minFac_prime (by decide)
  have hpn : n.minFac ∣ n := Nat.minFac_dvd n
  have hpsq : n.minFac * n.minFac ≤ n := by simpa [sq] using Nat.minFac_sq_le_self (by decide) hnp
  generalize n.minFac = p at hp hpn hpsq
  have hd1 : 8779 ∣ n - 1 := by decide
  have hd2 : 21649 ∣ n - 1 := by decide
  have hd3 : 513239 ∣ n - 1 := by decide
  have hf : powMod 2 (n - 1) n = 1 := by decide +kernel
  have hg1 : Nat.gcd (powMod 2 ((n - 1) / 8779) n + n - 1) n = 1 := by decide +kernel
  have hg2 : Nat.gcd (powMod 2 ((n - 1) / 21649) n + n - 1) n = 1 := by decide +kernel
  have hg3 : Nat.gcd (powMod 2 ((n - 1) / 513239) n + n - 1) n = 1 := by decide +kernel
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu1, hu_pm1, hstep⟩ := prime_factor_dvd_order (a := 2) (by decide) hp hpn hq1 hd1 hf hg1
  have hu2 : 21649 ∣ orderOf u := hstep 21649 hq2 hd2 hg2
  have hu3 : 513239 ∣ orderOf u := hstep 513239 hq3 hd3 hg3
  have hcop12 : Nat.Coprime 8779 21649 := by decide
  have hcop123 : Nat.Coprime (8779 * 21649) 513239 := by decide
  have hprod_dvd : 8779 * 21649 * 513239 ∣ p - 1 :=
    dvd_trans (hcop123.mul_dvd_of_dvd_of_dvd (hcop12.mul_dvd_of_dvd_of_dvd hu1 hu2) hu3) hu_pm1
  have hprod_le : 97544444443469 ≤ p - 1 :=
    Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (by simpa using hprod_dvd)
  have hp_gt : 97544444443469 < p := lt_of_le_of_lt hprod_le (Nat.pred_lt hp.ne_zero)
  have hbig_sq : 97544444443469 * 97544444443469 < p * p := Nat.mul_lt_mul_of_lt_of_lt hp_gt hp_gt
  have hcontra : 97544444443469 * 97544444443469 < n := lt_of_lt_of_le hbig_sq hpsq
  revert hcontra; decide
