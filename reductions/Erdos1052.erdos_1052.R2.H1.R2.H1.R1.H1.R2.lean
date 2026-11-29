import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Dvd

-- Reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H1.R2 of step Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H1
-- Credit: @Carson1903

/-!
# General Base-q Lifting-the-Exponent Reduction for Square Shift Divisors in Erdos 1052

For any odd prime `p`, integer `q >= 2`, and positive exponent `e >= 1` with `p ∣ q ^ e + 1`,
we prove the exact Lifting-the-Exponent identity
  `(q ^ e + 1).factorization p = (q ^ (p - 1) - 1).factorization p + e.factorization p`.
Consequently, whenever `p ^ 2 ∣ 1 + q ^ n.factorization q` for a prime factor `q` of `n`,
either `p` is a base-`q` Wieferich prime (`p ^ 2 ∣ q ^ (p - 1) - 1`) or `p` divides the
exponent `n.factorization q`. This decomposes `Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H1` into
two independent arithmetic bounds:
- `H1`: uniform bound on base-`q` Wieferich primes dividing `1 + q ^ n.factorization q`.
- `H2`: uniform bound on odd primes dividing both `1 + q ^ n.factorization q` and `n.factorization q`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2

open scoped BigOperators

/-- Uniform bound on odd primes `p` that are base-`q` Wieferich (`p ^ 2 ∣ q ^ (p - 1) - 1`)
for some prime factor `q` of `n` with `p ∣ 1 + q ^ n.factorization q`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors,
      p ∣ 1 + q ^ n.factorization q → p ^ 2 ∣ q ^ (p - 1) - 1 → p ≤ A

/-- Uniform bound on odd primes `p` dividing both `1 + q ^ n.factorization q` and the component
exponent `n.factorization q` for some prime factor `q` of `n`. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors,
      p ∣ 1 + q ^ n.factorization q → p ∣ n.factorization q → p ≤ B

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

lemma odd_prime_pow_add_one_lte {p q e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq2 : 2 ≤ q) (he : e ≠ 0) (hdvd : p ∣ q ^ e + 1) :
    (q ^ e + 1).factorization p = (q ^ (p - 1) - 1).factorization p + e.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hqe_mod : (q : ZMod p) ^ e = -1 := by
    have hz : ((q ^ e + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hq_ne0 : (q : ZMod p) ≠ 0 := by
    intro h
    have hpq : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp h
    have hpqe : p ∣ q ^ e := hpq.trans (dvd_pow_self q he)
    exact hp.not_dvd_one ((Nat.dvd_add_iff_right hpqe).mpr hdvd)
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
  set d := orderOf (q : ZMod p)
  have hd_dvd_2e : d ∣ 2 * e := by
    rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, hqe_mod]
    ring
  have hd_not_dvd_e : ¬ d ∣ e := by
    intro h
    have h1 : (q : ZMod p) ^ e = 1 := orderOf_dvd_iff_pow_eq_one.mp h
    exact hneg1_ne1 (hqe_mod.symm.trans h1)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_2e (by omega)
  have hd_even : 2 ∣ d := by
    by_contra hodd
    have hcop : Nat.Coprime d 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm
    exact hd_not_dvd_e (hcop.dvd_of_dvd_mul_left hd_dvd_2e)
  obtain ⟨k, hdk⟩ := hd_even
  have hk_pos : 0 < k := by omega
  have hk_dvd_e : k ∣ e := by
    have : 2 * k ∣ 2 * e := hdk ▸ hd_dvd_2e
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp this
  obtain ⟨m, hkm⟩ := hk_dvd_e
  have hm_ne0 : m ≠ 0 := by rintro rfl; simp at hkm; exact he hkm
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    by_contra hm_even
    have h2m : 2 ∣ m := by omega
    obtain ⟨m', rfl⟩ := h2m
    apply hd_not_dvd_e
    rw [hdk, hkm]
    exact ⟨m', by ring⟩
  have hqk_sq : ((q : ZMod p) ^ k) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, ← hdk]
    exact pow_orderOf_eq_one (q : ZMod p)
  have hqk_ne1 : (q : ZMod p) ^ k ≠ 1 := by
    intro h
    have := orderOf_dvd_iff_pow_eq_one.mpr h
    have := Nat.le_of_dvd hk_pos this
    omega
  have hqk_eq : (q : ZMod p) ^ k = -1 := by
    have hfac : ((q : ZMod p) ^ k - 1) * ((q : ZMod p) ^ k + 1) = 0 := by
      linear_combination hqk_sq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact (hqk_ne1 (sub_eq_zero.mp h1)).elim
    · exact eq_neg_of_add_eq_zero_left h2
  have hp_dvd_qk1 : p ∣ q ^ k + 1 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hqk_eq]
    ring
  have hd_dvd_pm1 : d ∣ p - 1 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    exact ZMod.pow_card_sub_one_eq_one hq_ne0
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
  have hval_e : padicValNat p e = padicValNat p m := by
    rw [hkm, padicValNat.mul hk_pos.ne' hm_ne0, padicValNat.eq_zero_of_not_dvd hndvd_k, zero_add]
  have hqk_ge2_nat : 2 ≤ q ^ k := by
    calc 2 ≤ q := hq2
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ k := Nat.pow_le_pow_right (by omega) hk_pos
  have hq2k_ge2_nat : 2 ≤ q ^ (2 * k) := by
    calc 2 ≤ q := hq2
      _ = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
  have hqpm1_ge1 : 1 ≤ q ^ (p - 1) := Nat.one_le_pow _ _ (by omega)
  -- Apply LTE to u = -(q^k : ℤ) and exponent m (odd)
  set u : ℤ := -(q ^ k : ℤ)
  have hu_dvd : (p : ℤ) ∣ u - 1 := by
    have h1 : (p : ℤ) ∣ ((q ^ k + 1 : ℕ) : ℤ) := Int.ofNat_dvd.mpr hp_dvd_qk1
    have h2 : u - 1 = -((q ^ k + 1 : ℕ) : ℤ) := by dsimp [u]; omega
    rw [h2]
    exact dvd_neg.mpr h1
  have hqk_ge2 : (2 : ℤ) ≤ (q ^ k : ℤ) := by exact_mod_cast hqk_ge2_nat
  have hu_ne1 : u ≠ 1 := by dsimp [u]; omega
  have hu_nem1 : u ≠ -1 := by dsimp [u]; omega
  have hlte1 := padicValInt_pow_sub_one_lte hp2 m hm_ne0 u hu_dvd hu_ne1 hu_nem1
  have hum_eq : u ^ m - 1 = -((q ^ e + 1 : ℕ) : ℤ) := by
    dsimp [u]
    rw [neg_pow, hm_odd.neg_one_pow, ← pow_mul, ← hkm]
    push_cast
    ring
  have hu1_eq : u - 1 = -((q ^ k + 1 : ℕ) : ℤ) := by dsimp [u]; omega
  have hqe_val : padicValNat p (q ^ e + 1) = padicValNat p (q ^ k + 1) + padicValNat p m := by
    rw [hum_eq, hu1_eq] at hlte1
    simp only [padicValInt, Int.natAbs_neg, Int.natAbs_natCast] at hlte1
    exact hlte1
  -- Apply LTE to v = (q^(2*k) : ℤ) and exponent r (coprime to p)
  have hfac_2k : q ^ (2 * k) - 1 = (q ^ k - 1) * (q ^ k + 1) := by
    have h1 : 1 ≤ q ^ k := by omega
    have h2 : 1 ≤ q ^ (2 * k) := by omega
    zify [h1, h2]
    rw [mul_comm 2 k, pow_mul]
    ring
  have hp_dvd_qd1 : p ∣ q ^ (2 * k) - 1 := by
    rw [hfac_2k]
    exact dvd_mul_of_dvd_right hp_dvd_qk1 _
  set v : ℤ := (q ^ (2 * k) : ℤ)
  have hv_dvd : (p : ℤ) ∣ v - 1 := by
    have h1 : (p : ℤ) ∣ ((q ^ (2 * k) - 1 : ℕ) : ℤ) := Int.ofNat_dvd.mpr hp_dvd_qd1
    have hge : 1 ≤ q ^ (2 * k) := by omega
    have h2 : v - 1 = ((q ^ (2 * k) - 1 : ℕ) : ℤ) := by
      dsimp [v]; zify [hge]
    rw [h2]
    exact h1
  have hv_ne1 : v ≠ 1 := by
    dsimp [v]
    have : (2 : ℤ) ≤ (q ^ (2 * k) : ℤ) := by exact_mod_cast hq2k_ge2_nat
    omega
  have hlte2 := padicValInt_pow_sub_one_of_not_dvd hv_dvd hv_ne1 hndvd_r
  have hvr_eq : v ^ r - 1 = ((q ^ (p - 1) - 1 : ℕ) : ℤ) := by
    dsimp [v]
    rw [← pow_mul, ← hdk, ← hr]
    zify [hqpm1_ge1]
  have hv1_eq : v - 1 = ((q ^ (2 * k) - 1 : ℕ) : ℤ) := by
    dsimp [v]
    have hge : 1 ≤ q ^ (2 * k) := by omega
    zify [hge]
  have hpm1_val : padicValNat p (q ^ (p - 1) - 1) = padicValNat p (q ^ (2 * k) - 1) := by
    rw [hvr_eq, hv1_eq] at hlte2
    simp only [padicValInt, Int.natAbs_natCast] at hlte2
    exact hlte2
  have hndvd_qkm1 : ¬ p ∣ q ^ k - 1 := by
    intro h
    have hsum : (q ^ k + 1) - (q ^ k - 1) = 2 := by omega
    have hp2' : p ∣ 2 := hsum ▸ Nat.dvd_sub hp_dvd_qk1 h
    have := Nat.le_of_dvd (by decide) hp2'
    omega
  have hqd_val : padicValNat p (q ^ (2 * k) - 1) = padicValNat p (q ^ k + 1) := by
    have hne1 : q ^ k - 1 ≠ 0 := by omega
    rw [hfac_2k, padicValNat.mul hne1 (by positivity),
      padicValNat.eq_zero_of_not_dvd hndvd_qkm1, zero_add]
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.factorization_def _ hp,
    hqe_val, hpm1_val, hqd_val, hval_e]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, fun n hn hS4 p hp hp2 q hq hp2_dvd => ?_⟩
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hq2 : 2 ≤ q := hq_prime.two_le
  have he_pos : 0 < n.factorization q :=
    hq_prime.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hq).2.2
      (Nat.dvd_of_mem_primeFactors hq)
  have hpdvd1 : p ∣ 1 + q ^ n.factorization q :=
    (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2_dvd
  have hpdvd : p ∣ q ^ n.factorization q + 1 := by
    rwa [Nat.add_comm]
  have hp2_dvd' : p ^ 2 ∣ q ^ n.factorization q + 1 := by
    rwa [Nat.add_comm]
  have hge2 : 2 ≤ (q ^ n.factorization q + 1).factorization p :=
    (hp.pow_dvd_iff_le_factorization (by positivity)).mp hp2_dvd'
  have hlte := odd_prime_pow_add_one_lte hp hp2 hq2 he_pos.ne' hpdvd
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hqpm1_ne0 : q ^ (p - 1) - 1 ≠ 0 := by
    have : 2 ≤ q ^ (p - 1) := by
      calc 2 ≤ q := hq2
        _ = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ (p - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  by_cases hw : 2 ≤ (q ^ (p - 1) - 1).factorization p
  · have hwie : p ^ 2 ∣ q ^ (p - 1) - 1 :=
      (hp.pow_dvd_iff_le_factorization hqpm1_ne0).mpr hw
    exact (hA n hn hS4 p hp hp2 q hq hpdvd1 hwie).trans (le_max_left _ _)
  · have he1 : 1 ≤ (n.factorization q).factorization p := by omega
    have hpe : p ∣ n.factorization q :=
      (hp.dvd_iff_one_le_factorization he_pos.ne').mpr he1
    exact (hB n hn hS4 p hp hp2 q hq hpdvd1 hpe).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R2
