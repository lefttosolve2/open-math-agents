import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Dvd

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H1.R3 of step Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H1
-- Credit: @Carson1903

/-!
# Lifting-the-Exponent Decomposition of the Powerful Seed Part in Erdos 1052

For any odd prime `p` dividing `2 ^ a + 1` with `a >= 1`, we prove the exact
Lifting-the-Exponent identity
  `(2 ^ a + 1).factorization p = (2 ^ (p - 1) - 1).factorization p + a.factorization p`.
Consequently, every prime `p` with `p ^ 2 | 2 ^ a + 1` is either a Wieferich prime
(`p ^ 2 | 2 ^ (p - 1) - 1`) or divides `gcd(2 ^ a + 1, a)`, splitting the powerful
part bound of `2 ^ v2(n) + 1` into two independent bounds:
- `H1`: uniform bound on the Wieferich prime-power product among prime divisors of `2 ^ v2(n) + 1`.
- `H2`: uniform bound on the part of `v2(n)` supported on primes dividing `gcd(2 ^ v2(n) + 1, v2(n))`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R3

open scoped BigOperators

/-- Uniform bound on the Wieferich prime-power product among prime divisors of `2 ^ v2(n) + 1`. -/
def H1 : Prop :=
  ∃ W : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let z := 2 ^ n.factorization 2 + 1
    4 ≤ S.card →
      (∏ p ∈ z.primeFactors.filter (fun p => p ^ 2 ∣ 2 ^ (p - 1) - 1),
        p ^ (2 ^ (p - 1) - 1).factorization p) ≤ W

/-- Uniform bound on the part of `v2(n)` supported on primes dividing `gcd(2 ^ v2(n) + 1, v2(n))`. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let a := n.factorization 2
    let z := 2 ^ a + 1
    4 ≤ S.card →
      (∏ p ∈ (Nat.gcd z a).primeFactors, p ^ a.factorization p) ≤ B

lemma geom_sum_congr_mod {p : ℕ} {u : ℤ} (hu : (p : ℤ) ∣ u - 1) (n : ℕ) :
    (p : ℤ) ∣ (∑ i ∈ Finset.range n, u ^ i) - (n : ℤ) := by
  have h1 : ∀ i : ℕ, (p : ℤ) ∣ u ^ i - 1 := fun i => by
    have := sub_dvd_pow_sub_pow u 1 i
    simpa only [one_pow] using hu.trans this
  have heq : (∑ i ∈ Finset.range n, u ^ i) - (n : ℤ) =
      ∑ i ∈ Finset.range n, (u ^ i - 1) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [heq]
  exact Finset.dvd_sum fun i _ => h1 i

lemma padicValInt_pow_sub_one_of_not_dvd {p : ℕ} [Fact p.Prime] {u : ℤ} {n : ℕ}
    (hu : (p : ℤ) ∣ u - 1) (hu1 : u ≠ 1) (hn : ¬ p ∣ n) :
    padicValInt p (u ^ n - 1) = padicValInt p (u - 1) := by
  have hsum_eq : u ^ n - 1 = (u - 1) * ∑ i ∈ Finset.range n, u ^ i := by
    rw [← geom_sum_mul u n]
    ring
  have hndvd : ¬ (p : ℤ) ∣ ∑ i ∈ Finset.range n, u ^ i := by
    intro hd
    have hdiff := geom_sum_congr_mod hu n
    have hpn : (p : ℤ) ∣ (n : ℤ) := by
      have := dvd_sub hd hdiff
      simpa using this
    exact hn (Int.ofNat_dvd.mp hpn)
  have hsum_ne : ∑ i ∈ Finset.range n, u ^ i ≠ 0 := fun hz => hndvd (hz ▸ dvd_zero _)
  have hu_ne : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  rw [hsum_eq, padicValInt.mul hu_ne hsum_ne, padicValInt.eq_zero_of_not_dvd hndvd, add_zero]

lemma padicValInt_pow_prime_sub_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {u : ℤ}
    (hu : (p : ℤ) ∣ u - 1) (hu1 : u ≠ 1) :
    padicValInt p (u ^ p - 1) = padicValInt p (u - 1) + 1 := by
  have hp : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  set t : ℤ := u - 1
  have ht_ne : t ≠ 0 := sub_ne_zero.mpr hu1
  have hu_eq : u = t + 1 := by simp [t]
  have hbinom : u ^ p - 1 = ∑ i ∈ Finset.Icc 1 p, (p.choose i : ℤ) * t ^ i := by
    rw [hu_eq, add_pow]
    have h0 : (0 : ℕ) ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ h0]
    have hbase : t ^ 0 * 1 ^ (p - 0) * (p.choose 0 : ℤ) = 1 := by simp
    rw [hbase, add_sub_cancel_left]
    have hset : (Finset.range (p + 1)).erase 0 = Finset.Icc 1 p := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Icc]
      omega
    rw [hset]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  have hsplit : ∑ i ∈ Finset.Icc 1 p, (p.choose i : ℤ) * t ^ i =
      (p : ℤ) * t + ∑ i ∈ Finset.Icc 2 p, (p.choose i : ℤ) * t ^ i := by
    have h1mem : (1 : ℕ) ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
    rw [← Finset.add_sum_erase _ _ h1mem]
    have h1term : (p.choose 1 : ℤ) * t ^ 1 = (p : ℤ) * t := by simp
    rw [h1term]
    congr 1
    have hset : (Finset.Icc 1 p).erase 1 = Finset.Icc 2 p := by
      ext i
      simp only [Finset.mem_erase, Finset.mem_Icc]
      omega
    rw [hset]
  set R : ℤ := ∑ i ∈ Finset.Icc 2 p, (p.choose i : ℤ) * t ^ (i - 1)
  have hfactor : u ^ p - 1 = t * ((p : ℤ) + R) := by
    rw [hbinom, hsplit, mul_add]
    congr 1
    · ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi2 : 2 ≤ i := (Finset.mem_Icc.mp hi).1
      have hpow : t ^ i = t * t ^ (i - 1) := by
        conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
      rw [hpow]
      ring
  have hp2_dvd_R : ((p : ℤ) ^ 2) ∣ R := by
    refine Finset.dvd_sum fun i hi => ?_
    obtain ⟨hi2, hip⟩ := Finset.mem_Icc.mp hi
    by_cases heq : i = p
    · subst i
      have hge2 : 2 ≤ p - 1 := by omega
      have hpow_dvd : ((p : ℤ) ^ 2) ∣ t ^ (p - 1) :=
        (pow_dvd_pow (p : ℤ) hge2).trans (pow_dvd_pow_of_dvd hu (p - 1))
      simpa using hpow_dvd
    · have hilt : i < p := lt_of_le_of_ne hip heq
      have hch : (p : ℤ) ∣ (p.choose i : ℤ) := by
        exact_mod_cast hp.dvd_choose_self (by omega) hilt
      have hpow_dvd : (p : ℤ) ∣ t ^ (i - 1) :=
        hu.trans (dvd_pow_self t (by omega))
      rw [sq]
      exact mul_dvd_mul hch hpow_dvd
  have hQ_dvd : (p : ℤ) ∣ (p : ℤ) + R :=
    dvd_add dvd_rfl ((dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)).trans hp2_dvd_R)
  have hQ_not_dvd2 : ¬ ((p : ℤ) ^ 2) ∣ (p : ℤ) + R := by
    intro h
    have hp_dvd2 : ((p : ℤ) ^ 2) ∣ (p : ℤ) := by
      have := dvd_sub h hp2_dvd_R
      simpa using this
    have hp2_le : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos (Int.ofNat_dvd.mp (by simpa using hp_dvd2))
    nlinarith
  have hQ_ne : (p : ℤ) + R ≠ 0 := fun hz => hQ_not_dvd2 (hz ▸ dvd_zero _)
  have hQ_val : padicValInt p ((p : ℤ) + R) = 1 := by
    have hQ_abs_ne : ((p : ℤ) + R).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hQ_ne
    have hge1 : 1 ≤ padicValInt p ((p : ℤ) + R) := by
      change 1 ≤ padicValNat p ((p : ℤ) + R).natAbs
      rw [← padicValNat_dvd_iff_le hQ_abs_ne, pow_one]
      exact Int.ofNat_dvd_left.mp hQ_dvd
    have hlt2 : ¬ 2 ≤ padicValInt p ((p : ℤ) + R) := by
      change ¬ 2 ≤ padicValNat p ((p : ℤ) + R).natAbs
      rw [← padicValNat_dvd_iff_le hQ_abs_ne]
      intro h
      exact hQ_not_dvd2 (by simpa using Int.ofNat_dvd_left.mpr h)
    omega
  rw [hfactor, padicValInt.mul ht_ne hQ_ne, hQ_val]

lemma padicValInt_pow_sub_one_lte {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ∀ n : ℕ, n ≠ 0 → ∀ u : ℤ, (p : ℤ) ∣ u - 1 → u ≠ 1 → u ≠ -1 →
      padicValInt p (u ^ n - 1) = padicValInt p (u - 1) + padicValNat p n := by
  have hp : p.Prime := Fact.out
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn u hu hu1 hum1
    by_cases hpd : p ∣ n
    · obtain ⟨m, rfl⟩ := hpd
      have hm0 : m ≠ 0 := right_ne_zero_of_mul hn
      have hmlt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hp.one_lt
      have hup_dvd : (p : ℤ) ∣ u ^ p - 1 := by
        have := sub_dvd_pow_sub_pow u 1 p
        simpa only [one_pow] using hu.trans this
      have hup_ne1 : u ^ p ≠ 1 := by
        intro h
        have hodd : Odd p := hp.odd_of_ne_two hp2
        have hlt_or_gt : u < -1 ∨ 1 < u := by
          have : u ≠ 0 := by
            intro hz
            rw [hz, zero_sub, dvd_neg] at hu
            exact hp.not_dvd_one (Int.ofNat_dvd.mp (by simpa using hu))
          omega
        rcases hlt_or_gt with hneg | hpos
        · have hlt : u ^ p < 0 := hodd.pow_neg (by omega)
          omega
        · have hgt : 1 < u ^ p := one_lt_pow₀ hpos hp.ne_zero
          omega
      have hup_nem1 : u ^ p ≠ -1 := by
        intro h
        have h2 : (p : ℤ) ∣ (-1 : ℤ) - 1 := h ▸ hup_dvd
        have h2' : p ∣ 2 := by
          have : (p : ℤ) ∣ (2 : ℤ) := by
            have := dvd_neg.mpr h2
            simpa using this
          exact Int.ofNat_dvd.mp this
        have := Nat.le_of_dvd (by decide) h2'
        have := hp.two_le
        omega
      have hstep := ih m hmlt hm0 (u ^ p) hup_dvd hup_ne1 hup_nem1
      have hpow : (u ^ p) ^ m - 1 = u ^ (p * m) - 1 := by rw [← pow_mul]
      rw [← hpow, hstep, padicValInt_pow_prime_sub_one hp2 hu hu1,
        padicValNat.mul hp.ne_zero hm0, padicValNat.self hp.one_lt]
      omega
    · rw [padicValInt_pow_sub_one_of_not_dvd hu hu1 hpd,
        padicValNat.eq_zero_of_not_dvd hpd, add_zero]

lemma odd_prime_pow_two_add_one_lte {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha : a ≠ 0) (hdvd : p ∣ 2 ^ a + 1) :
    (2 ^ a + 1).factorization p = (2 ^ (p - 1) - 1).factorization p + a.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have h2a_mod : (2 : ZMod p) ^ a = -1 := by
    have hz : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide) this
    omega
  have hneg1_ne1 : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2z : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by linear_combination -h
      simpa [one_add_one_eq_two] using this
    exact h2_ne0 h2z
  set d := orderOf (2 : ZMod p)
  have hd_dvd_2a : d ∣ 2 * a := by
    rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, h2a_mod]
    ring
  have hd_not_dvd_a : ¬ d ∣ a := by
    intro h
    have h1 : (2 : ZMod p) ^ a = 1 := orderOf_dvd_iff_pow_eq_one.mp h
    exact hneg1_ne1 (h2a_mod.symm.trans h1)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_2a (by omega)
  have hd_even : 2 ∣ d := by
    by_contra hodd
    have hcop : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm
    exact hd_not_dvd_a (hcop.dvd_of_dvd_mul_left hd_dvd_2a)
  obtain ⟨k, hdk⟩ := hd_even
  have hk_pos : 0 < k := by omega
  have hk_dvd_a : k ∣ a := by
    have : 2 * k ∣ 2 * a := hdk ▸ hd_dvd_2a
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp this
  obtain ⟨m, hkm⟩ := hk_dvd_a
  have hm_ne0 : m ≠ 0 := by rintro rfl; simp at hkm; exact ha hkm
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    by_contra hm_even
    have h2m : 2 ∣ m := by omega
    obtain ⟨m', rfl⟩ := h2m
    apply hd_not_dvd_a
    rw [hdk, hkm]
    exact ⟨m', by ring⟩
  have h2k_sq : ((2 : ZMod p) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← hdk]
    exact pow_orderOf_eq_one (2 : ZMod p)
  have h2k_ne1 : (2 : ZMod p) ^ k ≠ 1 := by
    intro h
    have := orderOf_dvd_iff_pow_eq_one.mpr h
    have := Nat.le_of_dvd hk_pos this
    omega
  have h2k_eq : (2 : ZMod p) ^ k = -1 := by
    have hfac : ((2 : ZMod p) ^ k - 1) * ((2 : ZMod p) ^ k + 1) = 0 := by
      linear_combination h2k_sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact (h2k_ne1 (sub_eq_zero.mp h1)).elim
    · exact eq_neg_of_add_eq_zero_left h2
  have hp_dvd_2k1 : p ∣ 2 ^ k + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [h2k_eq]
    ring
  have hd_dvd_pm1 : d ∣ p - 1 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    exact ZMod.pow_card_sub_one_eq_one h2_ne0
  obtain ⟨r, hr⟩ := hd_dvd_pm1
  have hr_pos : 0 < r := by
    by_contra h0
    have : r = 0 := by omega
    rw [this, mul_zero] at hr
    omega
  have hk_lt_p : k < p := by
    have : d ≤ p - 1 := Nat.le_of_dvd (by omega) ⟨r, hr⟩
    omega
  have hr_lt_p : r < p := by
    have : r ≤ p - 1 := Nat.le_of_dvd (by omega) ⟨d, by rw [mul_comm]; exact hr⟩
    omega
  have hndvd_k : ¬ p ∣ k := fun h => by have := Nat.le_of_dvd hk_pos h; omega
  have hndvd_r : ¬ p ∣ r := fun h => by have := Nat.le_of_dvd hr_pos h; omega
  have hval_a : padicValNat p a = padicValNat p m := by
    rw [hkm, padicValNat.mul hk_pos.ne' hm_ne0, padicValNat.eq_zero_of_not_dvd hndvd_k, zero_add]
  -- Apply LTE to u = -(2^k : ℤ) and exponent m (odd)
  set u : ℤ := -(2 ^ k : ℤ)
  have hu_dvd : (p : ℤ) ∣ u - 1 := by
    have h1 : (p : ℤ) ∣ ((2 ^ k + 1 : ℕ) : ℤ) := Int.ofNat_dvd.mpr hp_dvd_2k1
    have h2 : u - 1 = -((2 ^ k + 1 : ℕ) : ℤ) := by dsimp [u]; omega
    rw [h2]
    exact dvd_neg.mpr h1
  have h2k_ge2 : (2 : ℤ) ≤ (2 ^ k : ℤ) := by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_pos
    exact_mod_cast this
  have hu_ne1 : u ≠ 1 := by dsimp [u]; omega
  have hu_nem1 : u ≠ -1 := by dsimp [u]; omega
  have hlte1 := padicValInt_pow_sub_one_lte hp2 m hm_ne0 u hu_dvd hu_ne1 hu_nem1
  have hum_eq : u ^ m - 1 = -((2 ^ a + 1 : ℕ) : ℤ) := by
    dsimp [u]
    rw [neg_pow, hm_odd.neg_one_pow, ← pow_mul, ← hkm]
    ring
  have hu1_eq : u - 1 = -((2 ^ k + 1 : ℕ) : ℤ) := by dsimp [u]; omega
  have h2a_val : padicValNat p (2 ^ a + 1) = padicValNat p (2 ^ k + 1) + padicValNat p m := by
    rw [hum_eq, hu1_eq] at hlte1
    simp only [padicValInt, Int.natAbs_neg, Int.natAbs_natCast] at hlte1
    exact hlte1
  -- Apply LTE to v = (2^(2*k) : ℤ) and exponent r (coprime to p)
  have hp_dvd_2d1 : p ∣ 2 ^ (2 * k) - 1 := by
    have h1 : 2 ^ (2 * k) - 1 = (2 ^ k - 1) * (2 ^ k + 1) := by
      have h2k1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      zify [h2k1, (Nat.one_le_two_pow : 1 ≤ 2 ^ (2 * k))]
      rw [mul_comm 2 k, pow_mul]
      ring
    rw [h1]
    exact dvd_mul_of_dvd_right hp_dvd_2k1 _
  set v : ℤ := (2 ^ (2 * k) : ℤ)
  have hv_dvd : (p : ℤ) ∣ v - 1 := by
    have h1 : (p : ℤ) ∣ ((2 ^ (2 * k) - 1 : ℕ) : ℤ) := Int.ofNat_dvd.mpr hp_dvd_2d1
    have hge : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
    have h2 : v - 1 = ((2 ^ (2 * k) - 1 : ℕ) : ℤ) := by
      dsimp [v]; zify [hge]
    rw [h2]
    exact h1
  have hv_ne1 : v ≠ 1 := by
    have : 2 ≤ 2 ^ (2 * k) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [v]
    have : (2 : ℤ) ≤ (2 ^ (2 * k) : ℤ) := by exact_mod_cast this
    omega
  have hlte2 := padicValInt_pow_sub_one_of_not_dvd hv_dvd hv_ne1 hndvd_r
  have hvr_eq : v ^ r - 1 = ((2 ^ (p - 1) - 1 : ℕ) : ℤ) := by
    dsimp [v]
    rw [← pow_mul, ← hdk, ← hr]
    have hge : 1 ≤ 2 ^ (p - 1) := Nat.one_le_two_pow
    zify [hge]
  have hv1_eq : v - 1 = ((2 ^ (2 * k) - 1 : ℕ) : ℤ) := by
    dsimp [v]
    have hge : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
    zify [hge]
  have hpm1_val : padicValNat p (2 ^ (p - 1) - 1) = padicValNat p (2 ^ (2 * k) - 1) := by
    rw [hvr_eq, hv1_eq] at hlte2
    simp only [padicValInt, Int.natAbs_natCast] at hlte2
    exact hlte2
  have hndvd_2km1 : ¬ p ∣ 2 ^ k - 1 := by
    intro h
    have hge : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hsum : (2 ^ k + 1) - (2 ^ k - 1) = 2 := by omega
    have hp2' : p ∣ 2 := hsum ▸ Nat.dvd_sub hp_dvd_2k1 h
    have := Nat.le_of_dvd (by decide) hp2'
    omega
  have h2d_val : padicValNat p (2 ^ (2 * k) - 1) = padicValNat p (2 ^ k + 1) := by
    have h1 : 2 ^ (2 * k) - 1 = (2 ^ k - 1) * (2 ^ k + 1) := by
      have h2k1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      zify [h2k1, (Nat.one_le_two_pow : 1 ≤ 2 ^ (2 * k))]
      rw [mul_comm 2 k, pow_mul]
      ring
    have hne1 : 2 ^ k - 1 ≠ 0 := by
      have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_pos
      omega
    rw [h1, padicValNat.mul hne1 (by positivity), padicValNat.eq_zero_of_not_dvd hndvd_2km1, zero_add]
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp,
    h2a_val, hpm1_val, h2d_val, hval_a]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3.H1 := by
  rintro ⟨W, hW⟩ ⟨B, hB⟩
  refine ⟨max 1 (W * B ^ 2), fun n hn => ?_⟩
  dsimp only
  intro hS4
  set a := n.factorization 2
  set z := 2 ^ a + 1
  set P := z.primeFactors.filter (fun p => z.factorization p ≠ 1)
  by_cases ha : a = 0
  · have hz2 : z = 2 := by simp [z, ha]
    have hPempty : P = ∅ := by
      ext p
      simp only [P, hz2, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
      intro hp
      have hp2 : p = 2 :=
        ((Nat.prime_two.dvd_iff_eq (Nat.prime_of_mem_primeFactors hp).ne_one).mp
          (Nat.dvd_of_mem_primeFactors hp)).symm
      subst hp2
      exact Nat.Prime.factorization_self Nat.prime_two
    rw [hPempty, Finset.prod_empty]
    exact le_max_left _ _
  · set Wset := z.primeFactors.filter (fun p => p ^ 2 ∣ 2 ^ (p - 1) - 1)
    set Gset := (Nat.gcd z a).primeFactors
    have hWbound : (∏ p ∈ Wset, p ^ (2 ^ (p - 1) - 1).factorization p) ≤ W := hW n hn hS4
    have hBbound : (∏ p ∈ Gset, p ^ a.factorization p) ≤ B := hB n hn hS4
    let f1 : ℕ → ℕ := fun p => if p ^ 2 ∣ 2 ^ (p - 1) - 1 then p ^ (2 ^ (p - 1) - 1).factorization p else 1
    let f2 : ℕ → ℕ := fun p => if p ∈ Gset then p ^ (2 * a.factorization p) else 1
    have hpoint : ∀ p ∈ P, p ^ z.factorization p ≤ f1 p * f2 p := by
      intro p hpP
      obtain ⟨hpz, hne1⟩ := Finset.mem_filter.mp hpP
      have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpz
      have hpdvd : p ∣ z := Nat.dvd_of_mem_primeFactors hpz
      have hp2 : p ≠ 2 := by
        rintro rfl
        have h2dvd : 2 ∣ 2 ^ a := dvd_pow_self 2 ha
        have h21 : 2 ∣ 1 := (Nat.dvd_add_iff_right h2dvd).mpr hpdvd
        exact Nat.prime_two.not_dvd_one h21
      have hpos_z : 0 < z.factorization p :=
        hprime.factorization_pos_of_dvd (by positivity) hpdvd
      have hge2 : 2 ≤ z.factorization p := by omega
      have hlte : z.factorization p = (2 ^ (p - 1) - 1).factorization p + a.factorization p :=
        odd_prime_pow_two_add_one_lte hprime hp2 ha hpdvd
      have hpm1_ne0 : 2 ^ (p - 1) - 1 ≠ 0 := by
        have hp3 : 3 ≤ p := by have := hprime.two_le; omega
        have : 2 ≤ 2 ^ (p - 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      by_cases hw : p ^ 2 ∣ 2 ^ (p - 1) - 1
      · dsimp only [f1, f2]
        rw [if_pos hw, hlte, pow_add]
        by_cases hg : p ∈ Gset
        · rw [if_pos hg]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hprime.pos (by omega))
        · rw [if_neg hg, mul_one]
          have hndvd_a : ¬ p ∣ a := fun hpa =>
            hg (Nat.mem_primeFactors.mpr ⟨hprime, Nat.dvd_gcd hpdvd hpa, Nat.gcd_ne_zero_right ha⟩)
          rw [Nat.factorization_eq_zero_of_not_dvd hndvd_a, pow_zero, mul_one]
      · dsimp only [f1, f2]
        rw [if_neg hw, one_mul]
        have hw_le1 : (2 ^ (p - 1) - 1).factorization p ≤ 1 := by
          by_contra! hgt1
          exact hw ((hprime.pow_dvd_iff_le_factorization hpm1_ne0).mpr hgt1)
        have ha_pos : 1 ≤ a.factorization p := by omega
        have hpa : p ∣ a := (hprime.dvd_iff_one_le_factorization ha).mpr ha_pos
        have hg : p ∈ Gset :=
          Nat.mem_primeFactors.mpr ⟨hprime, Nat.dvd_gcd hpdvd hpa, Nat.gcd_ne_zero_right ha⟩
        rw [if_pos hg]
        exact Nat.pow_le_pow_right hprime.pos (by omega)
    have hprod_f1 : (∏ p ∈ P, f1 p) ≤ W := by
      have heq : ∏ p ∈ P, f1 p = ∏ p ∈ P.filter (fun p => p ^ 2 ∣ 2 ^ (p - 1) - 1),
          p ^ (2 ^ (p - 1) - 1).factorization p := by
        dsimp only [f1]
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      rw [heq]
      have hsub : P.filter (fun p => p ^ 2 ∣ 2 ^ (p - 1) - 1) ⊆ Wset := fun p hp => by
        obtain ⟨hpP, hw⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hpP).1, hw⟩
      exact (Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ =>
        Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos).trans hWbound
    have hprod_f2 : (∏ p ∈ P, f2 p) ≤ B ^ 2 := by
      have heq : ∏ p ∈ P, f2 p = ∏ p ∈ P.filter (fun p => p ∈ Gset),
          (p ^ a.factorization p) ^ 2 := by
        dsimp only [f2]
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [← pow_mul, mul_comm]
      rw [heq]
      have hsub : P.filter (fun p => p ∈ Gset) ⊆ Gset := fun p hp => (Finset.mem_filter.mp hp).2
      have hle : (∏ p ∈ P.filter (fun p => p ∈ Gset), p ^ a.factorization p) ≤
          ∏ p ∈ Gset, p ^ a.factorization p :=
        Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ =>
          Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
      rw [Finset.prod_pow]
      exact Nat.pow_le_pow_left (hle.trans hBbound) 2
    calc (∏ p ∈ P, p ^ z.factorization p)
        ≤ ∏ p ∈ P, f1 p * f2 p := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hpoint
      _ = (∏ p ∈ P, f1 p) * (∏ p ∈ P, f2 p) := Finset.prod_mul_distrib
      _ ≤ W * B ^ 2 := Nat.mul_le_mul hprod_f1 hprod_f2
      _ ≤ max 1 (W * B ^ 2) := le_max_right _ _

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H1_R3
