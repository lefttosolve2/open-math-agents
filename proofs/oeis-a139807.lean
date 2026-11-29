import OMAStatements.S_oeis_a139807
import Mathlib

/-!
# Proof of OEIS A139807 generating function

We prove Max Alekseyev's generating function identity for `OMA.S_oeis_a139807.a n`, the number of
distinct values of `∏ p ∈ P.parts, (p - 1)` over all partitions `P` of `n ≥ 1`.

1. Define `sopfr1 m` as the sum of `p + 1` over the prime factors `p` of `m` with multiplicity.
   We establish the elementary bounds `sopfr1 b ≤ b + 1 + padicValNat 2 b / 2` for all `b ≥ 2`,
   and `sopfr1 b ≤ b + 1` together with `sopfr1 b % 2 = (b + 1) % 2` when `¬ 4 ∣ b`.
2. Using these bounds and explicit partition constructions, we show that for `n ≥ 1`, `0` is always
   achievable and a positive integer `m` is achievable if and only if `sopfr1 m ≤ n + padicValNat 2 m / 2`
   (when `4 ∣ m`) or `sopfr1 m ≤ n ∧ sopfr1 m % 2 = n % 2` (when `¬ 4 ∣ m`).
3. Factoring each achievable `m ≥ 1` uniquely as `4 ^ q * r` with `¬ 4 ∣ r` turns the count into a
   convolution that matches the `n`-th coefficient of the formal power series in `main`.
-/

namespace OMA.A139807Proof

open OMA.S_oeis_a139807 PowerSeries

/-- Sum of `p + 1` over the prime factors `p` of `m` with multiplicity. -/
def sopfr1 (m : ℕ) : ℕ :=
  (m.primeFactorsList.map (· + 1)).sum

lemma sopfr1_one : sopfr1 1 = 0 := by
  simp [sopfr1]

lemma sopfr1_prime {p : ℕ} (hp : p.Prime) : sopfr1 p = p + 1 := by
  simp [sopfr1, Nat.primeFactorsList_prime hp]

lemma sopfr1_mul {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
    sopfr1 (u * v) = sopfr1 u + sopfr1 v := by
  unfold sopfr1
  have hperm := Nat.perm_primeFactorsList_mul hu hv
  rw [(hperm.map (· + 1)).sum_eq, List.map_append, List.sum_append]

lemma sopfr1_pow {a : ℕ} (ha : a ≠ 0) (k : ℕ) :
    sopfr1 (a ^ k) = k * sopfr1 a := by
  induction k with
  | zero => simp [sopfr1_one]
  | succ k ih =>
    rw [pow_succ, sopfr1_mul (pow_ne_zero k ha) ha, ih]
    ring

lemma sopfr1_two : sopfr1 2 = 3 := sopfr1_prime Nat.prime_two

lemma sopfr1_four : sopfr1 4 = 6 := by
  have : (4 : ℕ) = 2 * 2 := by norm_num
  rw [this, sopfr1_mul (by norm_num) (by norm_num), sopfr1_two]

lemma prime_add_one_le_sopfr1 {m p : ℕ} (hp : p ∈ m.primeFactors) :
    p + 1 ≤ sopfr1 m := by
  have hmem : p ∈ m.primeFactorsList := (Nat.mem_primeFactorsList (by
    intro hm; subst hm; simp at hp)).mpr (by
      have := Nat.mem_primeFactors.mp hp
      exact ⟨this.1, this.2.1⟩)
  unfold sopfr1
  exact List.le_sum_of_mem (List.mem_map_of_mem hmem)

lemma le_two_pow_sopfr1 (m : ℕ) (hm : 1 ≤ m) : m ≤ 2 ^ sopfr1 m := by
  have h0 : m ≠ 0 := by omega
  have hlist : ∀ l : List ℕ, l.prod ≤ 2 ^ (l.map (· + 1)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.prod_cons, List.map_cons, List.sum_cons, pow_add]
      have hp : p ≤ 2 ^ (p + 1) := by
        have := Nat.lt_two_pow_self (n := p)
        have : 2 ^ p ≤ 2 ^ (p + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ p)
        omega
      exact Nat.mul_le_mul hp ih
  calc m = m.primeFactorsList.prod := (Nat.prod_primeFactorsList h0).symm
    _ ≤ 2 ^ (m.primeFactorsList.map (· + 1)).sum := hlist m.primeFactorsList
    _ = 2 ^ sopfr1 m := rfl

lemma sopfr1_parity_odd {b : ℕ} (_hb : 1 ≤ b) (hodd : b % 2 = 1) :
    sopfr1 b % 2 = 0 := by
  have hlist : ∀ l : List ℕ, (∀ x ∈ l, x % 2 = 0) → l.sum % 2 = 0 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hall
      simp only [List.sum_cons]
      have ha := hall a (by simp)
      have hl := ih (fun x hx => hall x (by simp [hx]))
      omega
  apply hlist
  intro x hx
  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactorsList hp
  have hp_dvd : p ∣ b := Nat.dvd_of_mem_primeFactorsList hp
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    omega
  have hp_odd : p % 2 = 1 := by
    rcases hp_prime.eq_two_or_odd with rfl | h
    · exact absurd rfl hp_ne2
    · exact h
  omega

lemma sopfr1_parity {b : ℕ} (hb : 1 ≤ b) (h4 : ¬ 4 ∣ b) :
    sopfr1 b % 2 = (b + 1) % 2 := by
  by_cases h2 : b % 2 = 1
  · rw [sopfr1_parity_odd hb h2]
    omega
  · have h2dvd : 2 ∣ b := by omega
    rcases h2dvd with ⟨c, rfl⟩
    have hc1 : 1 ≤ c := by omega
    have hcodd : c % 2 = 1 := by omega
    rw [sopfr1_mul (by norm_num) (by omega), sopfr1_two]
    have := sopfr1_parity_odd hc1 hcodd
    omega

lemma sopfr1_le_succ_of_not_dvd_four :
    ∀ b : ℕ, 2 ≤ b → ¬ 4 ∣ b → sopfr1 b ≤ b + 1 := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro hb h4
    by_cases hp : b.Prime
    · rw [sopfr1_prime hp]
    · set u := b.minFac
      have hu_prime : u.Prime := Nat.minFac_prime (by omega)
      have hu_ge2 : 2 ≤ u := hu_prime.two_le
      have hu_dvd : u ∣ b := Nat.minFac_dvd b
      set v := b / u
      have huv : u * v = b := Nat.mul_div_cancel' hu_dvd
      have hv_ge2 : 2 ≤ v := by
        by_contra hv1
        have hv_eq : v = 1 := by
          have : 0 < v := Nat.div_pos (Nat.le_of_dvd (by omega) hu_dvd) (by omega)
          omega
        rw [hv_eq, mul_one] at huv
        exact hp (huv ▸ hu_prime)
      have hu_lt : u < b := by nlinarith
      have hv_lt : v < b := by nlinarith
      have h4u : ¬ 4 ∣ u := fun h => h4 (dvd_trans h hu_dvd)
      have h4v : ¬ 4 ∣ v := fun h => h4 (dvd_trans h ⟨u, by linarith⟩)
      have hnot22 : ¬ (u = 2 ∧ v = 2) := by
        rintro ⟨hu2, hv2⟩
        rw [hu2, hv2] at huv
        exact h4 (by omega)
      have hprod_le : (u + 1) + (v + 1) ≤ u * v + 1 := by
        rcases (by omega : 3 ≤ u ∨ 3 ≤ v) with h | h <;> nlinarith
      have ihu := ih u hu_lt hu_ge2 h4u
      have ihv := ih v hv_lt hv_ge2 h4v
      rw [← huv, sopfr1_mul (by omega) (by omega)]
      omega

lemma sopfr1_le_add_val :
    ∀ b : ℕ, 2 ≤ b → sopfr1 b ≤ b + 1 + padicValNat 2 b / 2 := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro hb
    by_cases hp : b.Prime
    · rw [sopfr1_prime hp]; omega
    · by_cases hb4 : b = 4
      · subst hb4
        have hval : padicValNat 2 4 = 2 := by
          have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
          have : (4 : ℕ) = 2 ^ 2 := by norm_num
          rw [this, padicValNat.prime_pow]
        rw [sopfr1_four, hval]
      · set u := b.minFac
        have hu_prime : u.Prime := Nat.minFac_prime (by omega)
        have hu_ge2 : 2 ≤ u := hu_prime.two_le
        have hu_dvd : u ∣ b := Nat.minFac_dvd b
        set v := b / u
        have huv : u * v = b := Nat.mul_div_cancel' hu_dvd
        have hv_ge2 : 2 ≤ v := by
          by_contra hv1
          have hv_eq : v = 1 := by
            have : 0 < v := Nat.div_pos (Nat.le_of_dvd (by omega) hu_dvd) (by omega)
            omega
          rw [hv_eq, mul_one] at huv
          exact hp (huv ▸ hu_prime)
        have hu_lt : u < b := by nlinarith
        have hv_lt : v < b := by nlinarith
        have hnot22 : ¬ (u = 2 ∧ v = 2) := by
          rintro ⟨hu2, hv2⟩
          rw [hu2, hv2] at huv
          exact hb4 (by omega)
        have hprod_le : (u + 1) + (v + 1) ≤ u * v + 1 := by
          rcases (by omega : 3 ≤ u ∨ 3 ≤ v) with h | h <;> nlinarith
        have ihu := ih u hu_lt hu_ge2
        have ihv := ih v hv_lt hv_ge2
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have hval_mul : padicValNat 2 (u * v) = padicValNat 2 u + padicValNat 2 v :=
          padicValNat.mul (by omega) (by omega)
        rw [← huv, sopfr1_mul (by omega) (by omega), hval_mul]
        omega

/-- Factor `m ≥ 1` into `4 ^ q * r` with `q = padicValNat 2 m / 2` and `¬ 4 ∣ r`. -/
lemma factor_four (m : ℕ) (hm : 1 ≤ m) :
    let q := padicValNat 2 m / 2
    let r := m / 4 ^ q
    1 ≤ r ∧ ¬ 4 ∣ r ∧ 4 ^ q * r = m ∧
    (4 ∣ m ↔ 1 ≤ q) ∧ sopfr1 m = 6 * q + sopfr1 r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hm0 : m ≠ 0 := by omega
  set q := padicValNat 2 m / 2
  set r := m / 4 ^ q
  have h2dvd : 2 ^ (2 * q) ∣ m := by
    exact dvd_trans (pow_dvd_pow 2 (by omega : 2 * q ≤ padicValNat 2 m)) pow_padicValNat_dvd
  have h4dvd : 4 ^ q ∣ m := by
    have : 4 ^ q = 2 ^ (2 * q) := by rw [pow_mul]; norm_num
    rwa [this]
  have hmul : 4 ^ q * r = m := Nat.mul_div_cancel' h4dvd
  have hr1 : 1 ≤ r :=
    Nat.pos_of_ne_zero fun hr0 => by
      rw [hr0, mul_zero] at hmul
      exact hm0 hmul.symm
  have hr4 : ¬ 4 ∣ r := by
    intro h4r
    rcases h4r with ⟨t, ht⟩
    have h2q2 : 2 ^ (2 * q + 2) ∣ m := by
      refine ⟨t, ?_⟩
      calc m = 4 ^ q * r := hmul.symm
        _ = 4 ^ q * (4 * t) := by rw [ht]
        _ = (4 ^ q * 4) * t := by ring
        _ = 2 ^ (2 * q + 2) * t := by
            have : (4 : ℕ) = 2 ^ 2 := by norm_num
            rw [this, ← pow_mul, ← pow_add]
    have hle : 2 * q + 2 ≤ padicValNat 2 m :=
      (padicValNat_dvd_iff_le hm0).mp h2q2
    omega
  have h4iff : 4 ∣ m ↔ 1 ≤ q := by
    constructor
    · intro h4m
      have h22 : 2 ^ 2 ∣ m := by simpa using h4m
      have hle : 2 ≤ padicValNat 2 m := (padicValNat_dvd_iff_le hm0).mp h22
      omega
    · intro hq1
      have : 4 ∣ 4 ^ q := dvd_pow_self 4 (by omega)
      exact dvd_trans this h4dvd
  have hsop : sopfr1 m = 6 * q + sopfr1 r := by
    rw [← hmul, sopfr1_mul (pow_ne_zero q (by norm_num)) (by omega),
        sopfr1_pow (by norm_num), sopfr1_four]
    ring
  exact ⟨hr1, hr4, hmul, h4iff, hsop⟩

lemma padicValNat_two_mul_four_pow {q r : ℕ} (hr : 1 ≤ r) (h4r : ¬ 4 ∣ r) :
    padicValNat 2 (4 ^ q * r) / 2 = q := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h4q : padicValNat 2 (4 ^ q) = 2 * q := by
    have : (4 : ℕ) ^ q = 2 ^ (2 * q) := by rw [pow_mul]; norm_num
    rw [this, padicValNat.prime_pow]
  have hvr : padicValNat 2 r ≤ 1 := by
    by_contra h
    have h2 : 2 ≤ padicValNat 2 r := by omega
    have h4 : 2 ^ 2 ∣ r := (padicValNat_dvd_iff_le (by omega)).mpr h2
    exact h4r (by simpa using h4)
  rw [padicValNat.mul (pow_ne_zero q (by norm_num)) (by omega), h4q]
  omega

/-- The set of achievable values for partitions of `n`. -/
def img (n : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Nat.Partition n)).image fun P => (P.parts.map fun p => p - 1).prod

lemma a_eq_img_card (n : ℕ) : a n = (img n).card := rfl

lemma zero_mem_img (n : ℕ) (hn : 1 ≤ n) : 0 ∈ img n := by
  rw [img, Finset.mem_image]
  refine ⟨⟨Multiset.replicate n 1, ?_, ?_⟩, Finset.mem_univ _, ?_⟩
  · intro p hp
    rw [Multiset.mem_replicate] at hp
    omega
  · simp
  · simp [Nat.zero_pow (by omega : 0 < n)]

lemma multiset_sopfr1_bound (S : Multiset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    let M := (S.map fun p => p - 1).prod
    1 ≤ M ∧
    sopfr1 M ≤ S.sum + padicValNat 2 M / 2 ∧
    (¬ 4 ∣ M → sopfr1 M ≤ S.sum ∧ sopfr1 M % 2 = S.sum % 2) := by
  induction S using Multiset.induction_on with
  | empty =>
    simp [sopfr1_one]
  | cons p T ih =>
    have hp2 : 2 ≤ p := hS p (by simp)
    have hT : ∀ q ∈ T, 2 ≤ q := fun q hq => hS q (by simp [hq])
    rcases ih hT with ⟨hM'1, hM'le, hM'4⟩
    set b := p - 1
    set M' := (T.map fun q => q - 1).prod
    have hb1 : 1 ≤ b := by omega
    have hp_eq : p = b + 1 := by omega
    have hM_eq : ((p ::ₘ T).map fun q => q - 1).prod = b * M' := by simp [b, M']
    have hsum_eq : (p ::ₘ T).sum = (b + 1) + T.sum := by simp [hp_eq]
    rw [hM_eq, hsum_eq]
    refine ⟨Nat.mul_pos hb1 hM'1, ?_, ?_⟩
    · by_cases hb_eq : b = 1
      · rw [hb_eq]
        simp only [one_mul]
        omega
      · have hb2 : 2 ≤ b := by omega
        have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
        have hb_le := sopfr1_le_add_val b hb2
        rw [sopfr1_mul (by omega) (by omega), padicValNat.mul (by omega) (by omega)]
        omega
    · intro h4bm
      by_cases hb_eq : b = 1
      · rw [hb_eq] at h4bm ⊢
        simp only [one_mul] at h4bm ⊢
        rcases hM'4 h4bm with ⟨h1, h2⟩
        omega
      · have hb2 : 2 ≤ b := by omega
        have h4b : ¬ 4 ∣ b := fun h => h4bm (dvd_mul_of_dvd_left h M')
        have h4M' : ¬ 4 ∣ M' := fun h => h4bm (dvd_mul_of_dvd_right h b)
        rcases hM'4 h4M' with ⟨h1, h2⟩
        have hb_le := sopfr1_le_succ_of_not_dvd_four b hb2 h4b
        have hb_par := sopfr1_parity hb1 h4b
        rw [sopfr1_mul (by omega) (by omega)]
        omega

lemma mem_img_iff (n m : ℕ) (hm : 1 ≤ m) :
    m ∈ img n ↔
      if 4 ∣ m then sopfr1 m ≤ n + padicValNat 2 m / 2
      else sopfr1 m ≤ n ∧ sopfr1 m % 2 = n % 2 := by
  constructor
  · intro hmem
    rw [img, Finset.mem_image] at hmem
    rcases hmem with ⟨P, _, hP⟩
    have hparts2 : ∀ p ∈ P.parts, 2 ≤ p := by
      intro p hp
      have hpos : 0 < p := P.parts_pos hp
      by_contra h1
      have hp1 : p = 1 := by omega
      have h0mem : 0 ∈ P.parts.map (fun q => q - 1) := by
        rw [Multiset.mem_map]
        exact ⟨p, hp, by omega⟩
      have hprod0 : (P.parts.map fun q => q - 1).prod = 0 := Multiset.prod_eq_zero h0mem
      omega
    rcases multiset_sopfr1_bound P.parts hparts2 with ⟨_, hle, hnot4⟩
    rw [hP, P.parts_sum] at hle hnot4
    split_ifs with h4
    · exact hle
    · exact hnot4 h4
  · intro hcond
    rcases factor_four m hm with ⟨hr1, hr4, hmul, h4iff, hsop⟩
    set q := padicValNat 2 m / 2
    set r := m / 4 ^ q
    set Rparts : Multiset ℕ := (r.primeFactorsList.map (· + 1) : Multiset ℕ)
    have hRpos : ∀ p ∈ Rparts, 0 < p := by
      intro p hp
      simp only [Rparts, Multiset.mem_coe, List.mem_map] at hp
      rcases hp with ⟨x, _, rfl⟩
      omega
    have hRsum : Rparts.sum = sopfr1 r := by
      simp [Rparts, sopfr1]
    have hRprod : (Rparts.map fun p => p - 1).prod = r := by
      have hmap : Rparts.map (fun p => p - 1) = (r.primeFactorsList : Multiset ℕ) := by
        simp only [Rparts, Multiset.map_coe, List.map_map]
        have : (fun p => p - 1) ∘ (· + 1) = id := by ext x; simp
        rw [this, List.map_id]
      rw [hmap, Multiset.prod_coe, Nat.prod_primeFactorsList (by omega)]
    rw [img, Finset.mem_image]
    split_ifs at hcond with h4
    · have hq1 : 1 ≤ q := h4iff.mp h4
      have h5q : 5 * q + sopfr1 r ≤ n := by omega
      set d := n - (5 * q + sopfr1 r)
      by_cases hd : d % 2 = 0
      · set j := d / 2
        refine ⟨⟨Multiset.replicate q 5 + Rparts + Multiset.replicate j 2, ?_, ?_⟩,
          Finset.mem_univ _, ?_⟩
        · intro p hp
          simp only [Multiset.mem_add, Multiset.mem_replicate] at hp
          rcases hp with (⟨_, rfl⟩ | hpR) | ⟨_, rfl⟩
          · omega
          · exact hRpos p hpR
          · omega
        · simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hRsum]
          omega
        · simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
            Multiset.prod_replicate, hRprod]
          norm_num
          exact hmul
      · set j := (d - 1) / 2
        refine ⟨⟨Multiset.replicate (q - 1) 5 + Multiset.replicate 2 3 + Rparts +
          Multiset.replicate j 2, ?_, ?_⟩, Finset.mem_univ _, ?_⟩
        · intro p hp
          simp only [Multiset.mem_add, Multiset.mem_replicate] at hp
          rcases hp with ((⟨_, rfl⟩ | ⟨_, rfl⟩) | hpR) | ⟨_, rfl⟩
          · omega
          · omega
          · exact hRpos p hpR
          · omega
        · simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hRsum]
          omega
        · simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
            Multiset.prod_replicate, hRprod]
          have h4pow : 4 ^ (q - 1) * 4 = 4 ^ q := by
            rw [← pow_succ, Nat.sub_add_cancel hq1]
          norm_num
          rw [h4pow]
          exact hmul
    · have hq0 : q = 0 := by
        by_contra hq
        exact h4 (h4iff.mpr (by omega))
      have hrm : r = m := by
        rw [hq0, pow_zero, one_mul] at hmul
        exact hmul
      rcases hcond with ⟨hle, hpar⟩
      set j := (n - sopfr1 m) / 2
      refine ⟨⟨Rparts + Multiset.replicate j 2, ?_, ?_⟩, Finset.mem_univ _, ?_⟩
      · intro p hp
        simp only [Multiset.mem_add, Multiset.mem_replicate] at hp
        rcases hp with hpR | ⟨_, rfl⟩
        · exact hRpos p hpR
        · omega
      · simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, hRsum, hrm]
        omega
      · simp only [Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
          Multiset.prod_replicate, hRprod, hrm]
        norm_num

/-- Positive integers `r` not divisible by `4` with `sopfr1 r = s`. -/
def notFourSet (s : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 ^ s)).filter fun r => ¬ 4 ∣ r ∧ sopfr1 r = s

/-- Valid `q` values for a given `n` and `s = sopfr1 r`. -/
def qSet (n s : ℕ) : Finset ℕ :=
  if 2 ∣ (n - s) then Finset.range ((n - s) / 5 + 1) else Finset.Icc 1 ((n - s) / 5)

lemma card_qSet (n s : ℕ) :
    (qSet n s).card = (if 2 ∣ (n - s) then 1 else 0) + (n - s) / 5 := by
  unfold qSet
  split_ifs
  · simp [Nat.add_comm]
  · simp

lemma mem_qSet_iff (n s q : ℕ) (hsn : s ≤ n) :
    q ∈ qSet n s ↔
      if q = 0 then s % 2 = n % 2 else 5 * q + s ≤ n := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [if_pos rfl]
    unfold qSet
    split_ifs with h2
    · simp only [Finset.mem_range, Nat.zero_lt_succ, true_iff]
      omega
    · simp only [Finset.mem_Icc, Nat.one_le_iff_ne_zero, ne_eq, not_true_eq_false, false_and,
        false_iff]
      omega
  · rw [if_neg hq0]
    unfold qSet
    split_ifs with h2
    · simp only [Finset.mem_range]
      omega
    · simp only [Finset.mem_Icc]
      omega

/-- Counting positive achievable values by `(r, q)` factorization. -/
lemma card_img_erase_zero (n : ℕ) :
    ((img n).erase 0).card =
      ∑ s ∈ Finset.range (n + 1),
        ((if 2 ∣ (n - s) then 1 else 0) + (n - s) / 5) * (notFourSet s).card := by
  set pairs : Finset (ℕ × ℕ) :=
    (Finset.range (n + 1)).biUnion fun s =>
      (notFourSet s).biUnion fun r =>
        (qSet n s).image fun q => (r, q)
  have hcard_pairs :
      pairs.card =
        ∑ s ∈ Finset.range (n + 1),
          ((if 2 ∣ (n - s) then 1 else 0) + (n - s) / 5) * (notFourSet s).card := by
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro s _
      rw [Finset.card_biUnion]
      · simp only [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
          card_qSet, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      · intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_image] at hx1 hx2
        rcases hx1 with ⟨q₁, _, rfl⟩
        rcases hx2 with ⟨q₂, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    · intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_biUnion, Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨r₁, hr1, q₁, _, rfl⟩
      rcases hx2 with ⟨r₂, hr2, q₂, _, heq⟩
      have hr : r₁ = r₂ := (Prod.mk.inj heq).1.symm
      subst hr
      simp only [notFourSet, Finset.mem_filter] at hr1 hr2
      exact hne (hr1.2.2.symm.trans hr2.2.2)
  rw [← hcard_pairs]
  symm
  refine Finset.card_bij (fun p _ => 4 ^ p.2 * p.1) ?_ ?_ ?_
  · intro ⟨r, q⟩ hp
    simp only [pairs, Finset.mem_biUnion, Finset.mem_range, notFourSet, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_image] at hp
    rcases hp with ⟨s, hs, r', ⟨⟨hr1, _⟩, hr4, hrs⟩, q', hq', heq⟩
    rcases Prod.mk.inj heq with ⟨hrr, hqq⟩
    subst hrr; subst hqq
    have hm1 : 1 ≤ 4 ^ q' * r' := Nat.mul_pos (pow_pos (by norm_num) q') hr1
    rw [Finset.mem_erase]
    refine ⟨Nat.ne_of_gt hm1, ?_⟩
    rw [mem_img_iff n (4 ^ q' * r') hm1]
    have hval : padicValNat 2 (4 ^ q' * r') / 2 = q' := padicValNat_two_mul_four_pow hr1 hr4
    have hsop : sopfr1 (4 ^ q' * r') = 6 * q' + s := by
      rw [sopfr1_mul (pow_ne_zero q' (by norm_num)) (by omega), sopfr1_pow (by norm_num),
          sopfr1_four, hrs]
      ring
    have hqcond := (mem_qSet_iff n s q' (by omega)).mp hq'
    split_ifs with h4
    · have hq_pos : q' ≠ 0 := by
        intro hq0; subst hq0; simp at h4; exact hr4 h4
      rw [if_neg hq_pos] at hqcond
      rw [hval, hsop]
      omega
    · have hq0 : q' = 0 := by
        by_contra hq_pos
        exact h4 (dvd_mul_of_dvd_left (dvd_pow_self 4 hq_pos) r')
      subst hq0
      rw [if_pos rfl] at hqcond
      rw [hsop]
      omega
  · intro ⟨r₁, q₁⟩ hp1 ⟨r₂, q₂⟩ hp2 heq
    simp only [pairs, Finset.mem_biUnion, notFourSet, Finset.mem_filter, Finset.mem_Icc,
      Finset.mem_image] at hp1 hp2
    rcases hp1 with ⟨_, _, r₁', ⟨⟨hr1, _⟩, h4r1, _⟩, q₁', _, h1⟩
    rcases hp2 with ⟨_, _, r₂', ⟨⟨hr2, _⟩, h4r2, _⟩, q₂', _, h2⟩
    rcases Prod.mk.inj h1 with ⟨h1r, h1q⟩; subst h1r; subst h1q
    rcases Prod.mk.inj h2 with ⟨h2r, h2q⟩; subst h2r; subst h2q
    have hq : q₁' = q₂' := by
      have hv1 := padicValNat_two_mul_four_pow (q := q₁') hr1 h4r1
      have hv2 := padicValNat_two_mul_four_pow (q := q₂') hr2 h4r2
      dsimp only at heq
      rw [heq] at hv1
      omega
    subst hq
    have hr : r₁' = r₂' := Nat.eq_of_mul_eq_mul_left (pow_pos (by norm_num) q₁') heq
    rw [hr]
  · intro m hm
    rw [Finset.mem_erase] at hm
    have hm1 : 1 ≤ m := by omega
    have hcond := (mem_img_iff n m hm1).mp hm.2
    rcases factor_four m hm1 with ⟨hr1, hr4, hmul, h4iff, hsop⟩
    set q := padicValNat 2 m / 2
    set r := m / 4 ^ q
    set s := sopfr1 r
    have hsn : s ≤ n := by
      split_ifs at hcond with h4
      · omega
      · have hq0 : q = 0 := by
          by_contra hq
          exact h4 (h4iff.mpr (by omega))
        omega
    refine ⟨(r, q), ?_, hmul⟩
    simp only [pairs, Finset.mem_biUnion, Finset.mem_range, notFourSet, Finset.mem_filter,
      Finset.mem_Icc, Finset.mem_image]
    refine ⟨s, by omega, r, ⟨⟨hr1, le_two_pow_sopfr1 r hr1⟩, hr4, rfl⟩, q, ?_, rfl⟩
    rw [mem_qSet_iff n s q hsn]
    split_ifs with hq0
    · have hnot4 : ¬ 4 ∣ m := fun h => by have := h4iff.mp h; omega
      rw [if_neg hnot4] at hcond
      rw [hq0, mul_zero, zero_add] at hsop
      rw [← hsop]
      exact hcond.2
    · have h4 : 4 ∣ m := h4iff.mpr (by omega)
      rw [if_pos h4] at hcond
      omega

/-- Geometric formal power series `∑_{j ≥ 0} X ^ (k * j)`. -/
def geom (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun m => if k ∣ m then 1 else 0

lemma coeff_geom (k m : ℕ) :
    PowerSeries.coeff m (geom k) = if k ∣ m then 1 else 0 := by
  simp [geom]

lemma one_sub_X_pow_mul_geom (k : ℕ) (hk : 1 ≤ k) :
    (1 - X ^ k : PowerSeries ℚ) * geom k = 1 := by
  ext m
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', coeff_geom,
      PowerSeries.coeff_one]
  by_cases hmk : k ≤ m
  · rw [if_pos hmk, coeff_geom]
    have hm0 : m ≠ 0 := by omega
    rw [if_neg hm0]
    have hdvd : k ∣ m ↔ k ∣ m - k := by
      constructor
      · intro h; exact Nat.dvd_sub h (dvd_refl k)
      · intro h
        have := dvd_add h (dvd_refl k)
        rwa [Nat.sub_add_cancel hmk] at this
    by_cases h : k ∣ m
    · rw [if_pos h, if_pos (hdvd.mp h), sub_self]
    · rw [if_neg h, if_neg (fun h' => h (hdvd.mpr h')), sub_self]
  · rw [if_neg hmk, sub_zero]
    have hdvd : k ∣ m ↔ m = 0 := by
      constructor
      · intro h
        by_contra hm0
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h
        omega
      · rintro rfl; exact dvd_zero k
    by_cases hm0 : m = 0
    · rw [if_pos (hdvd.mpr hm0), if_pos hm0]
    · rw [if_neg (fun h => hm0 (hdvd.mp h)), if_neg hm0]

lemma isUnit_one_sub_X_pow (k : ℕ) (hk : 1 ≤ k) :
    IsUnit (1 - X ^ k : PowerSeries ℚ) :=
  isUnit_iff_exists_inv.mpr ⟨geom k, one_sub_X_pow_mul_geom k hk⟩

lemma inv_one_sub_X_pow (k : ℕ) (hk : 1 ≤ k) :
    (1 - X ^ k : PowerSeries ℚ)⁻¹ = geom k := by
  have hu : IsUnit (1 - X ^ k : PowerSeries ℚ) := isUnit_one_sub_X_pow k hk
  have h1 : (1 - X ^ k : PowerSeries ℚ) * (1 - X ^ k : PowerSeries ℚ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by
      rw [PowerSeries.isUnit_iff_constantCoeff] at hu
      exact hu.ne_zero)
  have h2 := one_sub_X_pow_mul_geom k hk
  exact hu.mul_left_cancel (h1.trans h2.symm)

/-- Positive integers with all prime factors in `S` and `sopfr1 m = s`. -/
def smoothSet (S : Finset ℕ) (s : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2 ^ s)).filter fun m => (∀ p ∈ m.primeFactors, p ∈ S) ∧ sopfr1 m = s

lemma coeff_prod_inv_one_sub_X_pow (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∀ s : ℕ, PowerSeries.coeff s (∏ p ∈ S, (1 - X ^ (p + 1) : PowerSeries ℚ)⁻¹) =
      ((smoothSet S s).card : ℚ) := by
  induction S using Finset.induction_on with
  | empty =>
    intro s
    simp only [Finset.prod_empty, PowerSeries.coeff_one]
    by_cases hs : s = 0
    · subst hs
      have hset : smoothSet ∅ 0 = {1} := by
        ext m
        simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc, pow_zero, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨h1, h2⟩, _⟩; omega
        · rintro rfl; simp [sopfr1_one]
      rw [if_pos rfl, hset, Finset.card_singleton, Nat.cast_one]
    · rw [if_neg hs]
      have hset : smoothSet ∅ s = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro m hm
        simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc] at hm
        have hm1 : m = 1 := by
          by_contra hm_ne1
          have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
          rcases hne with ⟨p, hp⟩
          exact Finset.notMem_empty p (hm.2.1 p hp)
        subst hm1
        rw [sopfr1_one] at hm
        exact hs hm.2.2.symm
      rw [hset, Finset.card_empty, Nat.cast_zero]
  | insert p₀ S hp₀ ih =>
    intro s
    have hp₀_prime : p₀.Prime := hS p₀ (Finset.mem_insert_self p₀ S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert hp₀, PowerSeries.coeff_mul,
        inv_one_sub_X_pow (p₀ + 1) (by omega)]
    simp only [coeff_geom, ih hS']
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (if p₀ + 1 ∣ i then (1 : ℚ) else 0) * ((smoothSet S j).card : ℚ)) s]
    have hsum :
        ∑ i ∈ Finset.range (s + 1),
          (if p₀ + 1 ∣ i then (1 : ℚ) else 0) * ((smoothSet S (s - i)).card : ℚ) =
        ((∑ k ∈ Finset.range (s / (p₀ + 1) + 1),
          (smoothSet S (s - k * (p₀ + 1))).card : ℕ) : ℚ) := by
      push_cast
      simp only [ite_mul, one_mul, zero_mul]
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun k _ => k * (p₀ + 1)) ?_ ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_range] at hk
        simp only [Finset.mem_filter, Finset.mem_range]
        refine ⟨?_, dvd_mul_left (p₀ + 1) k⟩
        have hle : k ≤ s / (p₀ + 1) := by omega
        have := Nat.mul_le_mul_right (p₀ + 1) hle
        have := Nat.div_mul_le_self s (p₀ + 1)
        omega
      · intro k₁ _ k₂ _ heq
        exact Nat.eq_of_mul_eq_mul_right (by omega) heq
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        rcases hi.2 with ⟨k, rfl⟩
        refine ⟨k, ?_, by ring⟩
        simp only [Finset.mem_range]
        have : (p₀ + 1) * k ≤ s := by omega
        have : k ≤ s / (p₀ + 1) := (Nat.le_div_iff_mul_le (by omega : 0 < p₀ + 1)).mpr (by linarith)
        omega
      · intro k _
        rfl
    rw [hsum]
    congr 1
    -- Bijection between `Σ k, smoothSet S (s - k * (p₀ + 1))` and `smoothSet (insert p₀ S) s`
    set pairs : Finset (ℕ × ℕ) :=
      (Finset.range (s / (p₀ + 1) + 1)).biUnion fun k =>
        (smoothSet S (s - k * (p₀ + 1))).image fun r => (k, r)
    have hcard_pairs :
        pairs.card = ∑ k ∈ Finset.range (s / (p₀ + 1) + 1),
          (smoothSet S (s - k * (p₀ + 1))).card := by
      rw [Finset.card_biUnion]
      · apply Finset.sum_congr rfl
        intro k _
        exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
      · intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [Finset.mem_image] at hx1 hx2
        rcases hx1 with ⟨_, _, rfl⟩
        rcases hx2 with ⟨_, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    rw [← hcard_pairs]
    refine Finset.card_bij (fun x _ => p₀ ^ x.1 * x.2) ?_ ?_ ?_
    · intro ⟨k, r⟩ hx
      simp only [pairs, Finset.mem_biUnion, Finset.mem_range, smoothSet, Finset.mem_filter,
        Finset.mem_Icc, Finset.mem_image] at hx
      rcases hx with ⟨k', hk', r', ⟨⟨hr1, _⟩, hrS, hrs⟩, heq⟩
      rcases Prod.mk.inj heq with ⟨hkk, hrr⟩; subst hkk; subst hrr
      have hm1 : 1 ≤ p₀ ^ k' * r' := Nat.mul_pos (pow_pos hp₀_prime.pos k') hr1
      have hks : k' * (p₀ + 1) ≤ s := by
        have hle : k' ≤ s / (p₀ + 1) := by omega
        have := Nat.mul_le_mul_right (p₀ + 1) hle
        have := Nat.div_mul_le_self s (p₀ + 1)
        omega
      have hsop : sopfr1 (p₀ ^ k' * r') = s := by
        rw [sopfr1_mul (pow_ne_zero k' hp₀_prime.ne_zero) (by omega),
            sopfr1_pow hp₀_prime.ne_zero, sopfr1_prime hp₀_prime, hrs]
        omega
      simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨hm1, hsop ▸ le_two_pow_sopfr1 (p₀ ^ k' * r') hm1⟩, ?_, hsop⟩
      intro p hp
      rw [Nat.mem_primeFactors] at hp
      rcases hp.1.dvd_mul.mp hp.2.1 with h1 | h2
      · have := hp.1.dvd_of_dvd_pow h1
        have heq_p := (Nat.prime_dvd_prime_iff_eq hp.1 hp₀_prime).mp this
        rw [heq_p]
        exact Finset.mem_insert_self p₀ S
      · exact Finset.mem_insert_of_mem (hrS p (Nat.mem_primeFactors.mpr ⟨hp.1, h2, by omega⟩))
    · intro ⟨k₁, r₁⟩ hx1 ⟨k₂, r₂⟩ hx2 heq
      simp only [pairs, Finset.mem_biUnion, smoothSet, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_image] at hx1 hx2
      rcases hx1 with ⟨k₁', _, r₁', ⟨⟨hr1, _⟩, hr1S, _⟩, h1⟩
      rcases hx2 with ⟨k₂', _, r₂', ⟨⟨hr2, _⟩, hr2S, _⟩, h2⟩
      rcases Prod.mk.inj h1 with ⟨h1k, h1r⟩; subst h1k; subst h1r
      rcases Prod.mk.inj h2 with ⟨h2k, h2r⟩; subst h2k; subst h2r
      have : Fact p₀.Prime := ⟨hp₀_prime⟩
      have hnd1 : ¬ p₀ ∣ r₁' := fun h =>
        hp₀ (hr1S p₀ (Nat.mem_primeFactors.mpr ⟨hp₀_prime, h, by omega⟩))
      have hnd2 : ¬ p₀ ∣ r₂' := fun h =>
        hp₀ (hr2S p₀ (Nat.mem_primeFactors.mpr ⟨hp₀_prime, h, by omega⟩))
      have hv1 : padicValNat p₀ (p₀ ^ k₁' * r₁') = k₁' := by
        rw [padicValNat.mul (pow_ne_zero k₁' hp₀_prime.ne_zero) (by omega),
            padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hnd1, add_zero]
      have hv2 : padicValNat p₀ (p₀ ^ k₂' * r₂') = k₂' := by
        rw [padicValNat.mul (pow_ne_zero k₂' hp₀_prime.ne_zero) (by omega),
            padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hnd2, add_zero]
      have hk : k₁' = k₂' := by rw [← hv1, ← hv2, heq]
      subst hk
      have hr : r₁' = r₂' := Nat.eq_of_mul_eq_mul_left (pow_pos hp₀_prime.pos k₁') heq
      rw [hr]
    · intro m hm
      simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc] at hm
      rcases hm with ⟨⟨hm1, _⟩, hmS, hms⟩
      have : Fact p₀.Prime := ⟨hp₀_prime⟩
      set k := padicValNat p₀ m
      set r := m / p₀ ^ k
      have hdvd : p₀ ^ k ∣ m := pow_padicValNat_dvd
      have hmul : p₀ ^ k * r = m := Nat.mul_div_cancel' hdvd
      have hr1 : 1 ≤ r :=
        Nat.pos_of_ne_zero fun hr0 => by
          rw [hr0, mul_zero] at hmul
          omega
      have hnd : ¬ p₀ ∣ r := by
        intro h
        rcases h with ⟨t, ht⟩
        have : p₀ ^ (k + 1) ∣ m := ⟨t, by rw [← hmul, ht, pow_succ]; ring⟩
        have := (padicValNat_dvd_iff_le (by omega)).mp this
        omega
      have hsop : k * (p₀ + 1) + sopfr1 r = s := by
        rw [← hms, ← hmul, sopfr1_mul (pow_ne_zero k hp₀_prime.ne_zero) (by omega),
            sopfr1_pow hp₀_prime.ne_zero, sopfr1_prime hp₀_prime]
      have hrS : ∀ p ∈ r.primeFactors, p ∈ S := by
        intro p hp
        rw [Nat.mem_primeFactors] at hp
        have hpm : p ∈ m.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp.1, dvd_trans hp.2.1 ⟨p₀ ^ k, by linarith⟩, by omega⟩
        rcases Finset.mem_insert.mp (hmS p hpm) with rfl | hpS
        · exact absurd hp.2.1 hnd
        · exact hpS
      have hsop_sub : sopfr1 r = s - k * (p₀ + 1) := by omega
      refine ⟨(k, r), ?_, hmul⟩
      simp only [pairs, Finset.mem_biUnion, Finset.mem_range, smoothSet, Finset.mem_filter,
        Finset.mem_Icc, Finset.mem_image]
      refine ⟨k, ?_, r, ⟨⟨hr1, hsop_sub ▸ le_two_pow_sopfr1 r hr1⟩, hrS, hsop_sub⟩, rfl⟩
      have : k ≤ s / (p₀ + 1) :=
        (Nat.le_div_iff_mul_le (by omega : 0 < p₀ + 1)).mpr (by omega)
      omega

lemma coeff_R_eq_notFourSet (n s : ℕ) (hsn : s ≤ n) :
    PowerSeries.coeff s
      ((1 + X ^ 3 : PowerSeries ℚ) *
        ∏ p ∈ ((Finset.range (n + 1)).filter Nat.Prime).erase 2,
          (1 - X ^ (p + 1) : PowerSeries ℚ)⁻¹) =
    ((notFourSet s).card : ℚ) := by
  set Sodd := ((Finset.range (n + 1)).filter Nat.Prime).erase 2
  have hSodd : ∀ p ∈ Sodd, p.Prime := fun p hp =>
    (Finset.mem_filter.mp (Finset.mem_of_mem_erase hp)).2
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_X_pow_mul',
      coeff_prod_inv_one_sub_X_pow Sodd hSodd s]
  by_cases hs3 : 3 ≤ s
  · rw [if_pos hs3, coeff_prod_inv_one_sub_X_pow Sodd hSodd (s - 3), ← Nat.cast_add]
    congr 1
    have hdisj : Disjoint (smoothSet Sodd s) ((smoothSet Sodd (s - 3)).image (2 * ·)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_image] at hm2
      rcases hm2 with ⟨r, hr, rfl⟩
      simp only [smoothSet, Finset.mem_filter, Finset.mem_Icc] at hm1
      have h2m : 2 ∈ (2 * r).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_right 2 r, by omega⟩
      exact (Finset.mem_erase.mp (hm1.2.1 2 h2m)).1 rfl
    have hunion :
        notFourSet s = smoothSet Sodd s ∪ (smoothSet Sodd (s - 3)).image (2 * ·) := by
      ext m
      simp only [notFourSet, smoothSet, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc,
        Finset.mem_image]
      constructor
      · rintro ⟨⟨hm1, hm2⟩, h4m, hms⟩
        by_cases h2m : 2 ∣ m
        · right
          rcases h2m with ⟨r, rfl⟩
          have hr1 : 1 ≤ r := by omega
          have h2r : ¬ 2 ∣ r := by
            intro ⟨t, ht⟩; exact h4m ⟨t, by linarith⟩
          have hrs : sopfr1 r = s - 3 := by
            rw [sopfr1_mul (by norm_num) (by omega), sopfr1_two] at hms
            omega
          refine ⟨r, ⟨⟨hr1, hrs ▸ le_two_pow_sopfr1 r hr1⟩, ?_, hrs⟩, rfl⟩
          intro p hp
          have hp_mem := Nat.mem_primeFactors.mp hp
          have hp_ne2 : p ≠ 2 := by rintro rfl; exact h2r hp_mem.2.1
          have hp_le : p + 1 ≤ s - 3 := hrs ▸ prime_add_one_le_sopfr1 hp
          exact Finset.mem_erase.mpr ⟨hp_ne2, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), hp_mem.1⟩⟩
        · left
          refine ⟨⟨hm1, hm2⟩, ?_, hms⟩
          intro p hp
          have hp_mem := Nat.mem_primeFactors.mp hp
          have hp_ne2 : p ≠ 2 := by rintro rfl; exact h2m hp_mem.2.1
          have hp_le : p + 1 ≤ s := hms ▸ prime_add_one_le_sopfr1 hp
          exact Finset.mem_erase.mpr ⟨hp_ne2, Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by omega), hp_mem.1⟩⟩
      · rintro (⟨⟨hm1, hm2⟩, hmS, hms⟩ | ⟨r, ⟨⟨hr1, _⟩, hrS, hrs⟩, rfl⟩)
        · refine ⟨⟨hm1, hm2⟩, ?_, hms⟩
          intro h4m
          have h2m : 2 ∈ m.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_trans (by norm_num) h4m, by omega⟩
          exact (Finset.mem_erase.mp (hmS 2 h2m)).1 rfl
        · have hsop : sopfr1 (2 * r) = s := by
            rw [sopfr1_mul (by norm_num) (by omega), sopfr1_two, hrs]
            omega
          refine ⟨⟨by omega, hsop ▸ le_two_pow_sopfr1 (2 * r) (by omega)⟩, ?_, hsop⟩
          intro h4
          have h2r : 2 ∣ r := by
            rcases h4 with ⟨t, ht⟩
            exact ⟨t, by omega⟩
          have h2mem : 2 ∈ r.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2r, by omega⟩
          exact (Finset.mem_erase.mp (hrS 2 h2mem)).1 rfl
    rw [hunion, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => by omega)]
  · rw [if_neg hs3, add_zero]
    congr 2
    ext m
    simp only [notFourSet, smoothSet, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hm1, hm2⟩, hmS, hms⟩
      refine ⟨⟨hm1, hm2⟩, ?_, hms⟩
      intro h4m
      have h2m : 2 ∈ m.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_trans (by norm_num) h4m, by omega⟩
      exact (Finset.mem_erase.mp (hmS 2 h2m)).1 rfl
    · rintro ⟨⟨hm1, hm2⟩, _, hms⟩
      refine ⟨⟨hm1, hm2⟩, ?_, hms⟩
      intro p hp
      have hp_le : p + 1 ≤ s := hms ▸ prime_add_one_le_sopfr1 hp
      have hp_prime := (Nat.mem_primeFactors.mp hp).1
      have := hp_prime.two_le
      omega

lemma coeff_G (t : ℕ) :
    PowerSeries.coeff t
      ((1 - X ^ 2 : PowerSeries ℚ)⁻¹ + X ^ 5 * ((1 - X) * (1 - X ^ 5))⁻¹) =
    (((if 2 ∣ t then 1 else 0) + t / 5 : ℕ) : ℚ) := by
  have hu1 : IsUnit (1 - X : PowerSeries ℚ) := by
    simpa using isUnit_one_sub_X_pow 1 (by norm_num)
  have hu5 : IsUnit (1 - X ^ 5 : PowerSeries ℚ) := isUnit_one_sub_X_pow 5 (by norm_num)
  have hinv_mul :
      ((1 - X : PowerSeries ℚ) * (1 - X ^ 5))⁻¹ =
        (1 - X : PowerSeries ℚ)⁻¹ * (1 - X ^ 5 : PowerSeries ℚ)⁻¹ := by
    have hmul_inv :
        ((1 - X : PowerSeries ℚ) * (1 - X ^ 5)) *
          ((1 - X : PowerSeries ℚ)⁻¹ * (1 - X ^ 5 : PowerSeries ℚ)⁻¹) = 1 := by
      have h1 : (1 - X : PowerSeries ℚ) * (1 - X : PowerSeries ℚ)⁻¹ = 1 :=
        PowerSeries.mul_inv_cancel _ (by
          rw [PowerSeries.isUnit_iff_constantCoeff] at hu1; exact hu1.ne_zero)
      have h5 : (1 - X ^ 5 : PowerSeries ℚ) * (1 - X ^ 5 : PowerSeries ℚ)⁻¹ = 1 :=
        PowerSeries.mul_inv_cancel _ (by
          rw [PowerSeries.isUnit_iff_constantCoeff] at hu5; exact hu5.ne_zero)
      calc ((1 - X : PowerSeries ℚ) * (1 - X ^ 5)) *
            ((1 - X : PowerSeries ℚ)⁻¹ * (1 - X ^ 5 : PowerSeries ℚ)⁻¹)
          = ((1 - X) * (1 - X)⁻¹) * ((1 - X ^ 5) * (1 - X ^ 5)⁻¹) := by ring
        _ = 1 * 1 := by rw [h1, h5]
        _ = 1 := one_mul 1
    have hprod_unit : IsUnit ((1 - X : PowerSeries ℚ) * (1 - X ^ 5)) := hu1.mul hu5
    have hinv_cancel :
        ((1 - X : PowerSeries ℚ) * (1 - X ^ 5)) *
          ((1 - X : PowerSeries ℚ) * (1 - X ^ 5))⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by
        rw [PowerSeries.isUnit_iff_constantCoeff] at hprod_unit; exact hprod_unit.ne_zero)
    exact hprod_unit.mul_left_cancel (hinv_cancel.trans hmul_inv.symm)
  rw [map_add, inv_one_sub_X_pow 2 (by norm_num), coeff_geom, hinv_mul,
      PowerSeries.coeff_X_pow_mul']
  have h1 : (1 - X : PowerSeries ℚ)⁻¹ = geom 1 := by
    simpa using inv_one_sub_X_pow 1 (by norm_num)
  rw [h1, inv_one_sub_X_pow 5 (by norm_num)]
  have hconv : ∀ m : ℕ, PowerSeries.coeff m (geom 1 * geom 5) = ((m / 5 + 1 : ℕ) : ℚ) := by
    intro m
    rw [PowerSeries.coeff_mul]
    simp only [coeff_geom, one_dvd, ↓reduceIte, one_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun _ j => if 5 ∣ j then (1 : ℚ) else 0) m]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    have hcard : ((Finset.range (m + 1)).filter (fun a => 5 ∣ m - a)).card = m / 5 + 1 := by
      have : (Finset.range (m + 1)).filter (fun a => 5 ∣ m - a) =
          (Finset.range (m / 5 + 1)).image (fun k => m - 5 * k) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨ha, ⟨k, hk⟩⟩
          exact ⟨k, by omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩
          refine ⟨by omega, ⟨k, by omega⟩⟩
      rw [this, Finset.card_image_of_injOn (fun k₁ hk₁ k₂ hk₂ h => by
        simp only [Finset.mem_coe, Finset.mem_range] at hk₁ hk₂
        omega), Finset.card_range]
    exact hcard
  by_cases ht5 : 5 ≤ t
  · rw [if_pos ht5, hconv (t - 5)]
    have : (t - 5) / 5 + 1 = t / 5 := by omega
    rw [this]
    split_ifs <;> push_cast <;> ring
  · rw [if_neg ht5]
    have : t / 5 = 0 := by omega
    rw [this]
    split_ifs <;> push_cast <;> ring

lemma coeff_X_mul_inv_one_sub_X (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff n (X * (1 - X : PowerSeries ℚ)⁻¹) = 1 := by
  have h1 : (1 - X : PowerSeries ℚ)⁻¹ = geom 1 := by
    simpa using inv_one_sub_X_pow 1 (by norm_num)
  rw [h1, show (X : PowerSeries ℚ) = X ^ 1 by simp, PowerSeries.coeff_X_pow_mul',
      if_pos hn, coeff_geom]
  simp

lemma isUnit_finset_prod (S : Finset ℕ) (f : ℕ → PowerSeries ℚ)
    (hf : ∀ p ∈ S, IsUnit (f p)) : IsUnit (∏ p ∈ S, f p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih (fun p hp => hf p (Finset.mem_insert_of_mem hp)))

lemma prod_inv_eq_inv_prod (S : Finset ℕ) (_hS : ∀ p ∈ S, p.Prime) :
    (∏ p ∈ S, (1 - X ^ (p + 1) : PowerSeries ℚ)⁻¹) =
      (∏ p ∈ S, (1 - X ^ (p + 1) : PowerSeries ℚ))⁻¹ := by
  have hunit : ∀ p ∈ S, IsUnit (1 - X ^ (p + 1) : PowerSeries ℚ) :=
    fun p _ => isUnit_one_sub_X_pow (p + 1) (by omega)
  have hprod_unit : IsUnit (∏ p ∈ S, (1 - X ^ (p + 1) : PowerSeries ℚ)) :=
    isUnit_finset_prod S _ hunit
  have hmul :
      (∏ p ∈ S, (1 - X ^ (p + 1) : PowerSeries ℚ)) *
        (∏ p ∈ S, (1 - X ^ (p + 1) : PowerSeries ℚ)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro p hp
    have hu := hunit p hp
    exact PowerSeries.mul_inv_cancel _ (by
      rw [PowerSeries.isUnit_iff_constantCoeff] at hu; exact hu.ne_zero)
  have hcancel :
      (∏ p ∈ S, (1 - X ^ (p + 1) : PowerSeries ℚ)) *
        (∏ p ∈ S, (1 - X ^ (p + 1) : PowerSeries ℚ))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by
      rw [PowerSeries.isUnit_iff_constantCoeff] at hprod_unit; exact hprod_unit.ne_zero)
  exact hprod_unit.mul_left_cancel (hmul.trans hcancel.symm)

lemma gf_algebra_eq (n : ℕ) (hn : 2 ≤ n) :
    ((1 - X ^ 2 : PowerSeries ℚ)⁻¹ + X ^ 5 * ((1 - X) * (1 - X ^ 5))⁻¹) *
      ((1 + X ^ 3) *
        ∏ p ∈ ((Finset.range (n + 1)).filter Nat.Prime).erase 2,
          (1 - X ^ (p + 1) : PowerSeries ℚ)⁻¹) =
    (1 - X ^ 12) * ((1 - X ^ 2) * (1 - X ^ 5))⁻¹ *
      (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - X ^ (p + 1) : PowerSeries ℚ))⁻¹ := by
  set Pn := (Finset.range (n + 1)).filter Nat.Prime
  set Sodd := Pn.erase 2
  have h2mem : 2 ∈ Pn := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have hPn_prime : ∀ p ∈ Pn, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2
  have hSodd_prime : ∀ p ∈ Sodd, p.Prime := fun p hp => hPn_prime p (Finset.mem_of_mem_erase hp)
  have hu1 : IsUnit (1 - X : PowerSeries ℚ) := by simpa using isUnit_one_sub_X_pow 1 (by norm_num)
  have hu2 : IsUnit (1 - X ^ 2 : PowerSeries ℚ) := isUnit_one_sub_X_pow 2 (by norm_num)
  have hu3 : IsUnit (1 - X ^ 3 : PowerSeries ℚ) := isUnit_one_sub_X_pow 3 (by norm_num)
  have hu5 : IsUnit (1 - X ^ 5 : PowerSeries ℚ) := isUnit_one_sub_X_pow 5 (by norm_num)
  have huPn : IsUnit (∏ p ∈ Pn, (1 - X ^ (p + 1) : PowerSeries ℚ)) :=
    isUnit_finset_prod Pn _ (fun p _ => isUnit_one_sub_X_pow (p + 1) (by omega))
  have hG :
      ((1 - X ^ 2 : PowerSeries ℚ)⁻¹ + X ^ 5 * ((1 - X) * (1 - X ^ 5))⁻¹) =
        (1 + X ^ 6) * ((1 - X ^ 2) * (1 - X ^ 5))⁻¹ := by
    have hD : IsUnit ((1 - X : PowerSeries ℚ) * (1 - X ^ 2) * (1 - X ^ 5)) :=
      (hu1.mul hu2).mul hu5
    apply hD.mul_left_cancel
    have hc2 : (1 - X ^ 2 : PowerSeries ℚ) * (1 - X ^ 2 : PowerSeries ℚ)⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by
        rw [PowerSeries.isUnit_iff_constantCoeff] at hu2; exact hu2.ne_zero)
    have hc15 : ((1 - X : PowerSeries ℚ) * (1 - X ^ 5)) *
        ((1 - X : PowerSeries ℚ) * (1 - X ^ 5))⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by
        have h := hu1.mul hu5; rw [PowerSeries.isUnit_iff_constantCoeff] at h; exact h.ne_zero)
    have hc25 : ((1 - X ^ 2 : PowerSeries ℚ) * (1 - X ^ 5)) *
        ((1 - X ^ 2 : PowerSeries ℚ) * (1 - X ^ 5))⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by
        have h := hu2.mul hu5; rw [PowerSeries.isUnit_iff_constantCoeff] at h; exact h.ne_zero)
    calc ((1 - X : PowerSeries ℚ) * (1 - X ^ 2) * (1 - X ^ 5)) *
          ((1 - X ^ 2)⁻¹ + X ^ 5 * ((1 - X) * (1 - X ^ 5))⁻¹)
        = (1 - X) * (1 - X ^ 5) * ((1 - X ^ 2) * (1 - X ^ 2)⁻¹) +
          (1 - X ^ 2) * X ^ 5 * (((1 - X) * (1 - X ^ 5)) * ((1 - X) * (1 - X ^ 5))⁻¹) := by ring
      _ = (1 - X) * (1 - X ^ 5) * 1 + (1 - X ^ 2) * X ^ 5 * 1 := by rw [hc2, hc15]
      _ = (1 - X) * (1 + X ^ 6) * 1 := by ring
      _ = (1 - X) * (1 + X ^ 6) * (((1 - X ^ 2) * (1 - X ^ 5)) *
            ((1 - X ^ 2) * (1 - X ^ 5))⁻¹) := by rw [hc25]
      _ = ((1 - X) * (1 - X ^ 2) * (1 - X ^ 5)) *
            ((1 + X ^ 6) * ((1 - X ^ 2) * (1 - X ^ 5))⁻¹) := by ring
  have hR :
      (1 + X ^ 3 : PowerSeries ℚ) *
        (∏ p ∈ Sodd, (1 - X ^ (p + 1) : PowerSeries ℚ)⁻¹) =
      (1 - X ^ 6) * (∏ p ∈ Pn, (1 - X ^ (p + 1) : PowerSeries ℚ))⁻¹ := by
    rw [prod_inv_eq_inv_prod Sodd hSodd_prime]
    have hsplit :
        (∏ p ∈ Pn, (1 - X ^ (p + 1) : PowerSeries ℚ)) =
          (1 - X ^ 3) * (∏ p ∈ Sodd, (1 - X ^ (p + 1) : PowerSeries ℚ)) := by
      have := Finset.mul_prod_erase Pn (fun p => (1 - X ^ (p + 1) : PowerSeries ℚ)) h2mem
      exact this.symm
    have huSodd : IsUnit (∏ p ∈ Sodd, (1 - X ^ (p + 1) : PowerSeries ℚ)) :=
      isUnit_finset_prod Sodd _ (fun p _ => isUnit_one_sub_X_pow (p + 1) (by omega))
    apply huPn.mul_left_cancel
    have hcPn : (∏ p ∈ Pn, (1 - X ^ (p + 1) : PowerSeries ℚ)) *
        (∏ p ∈ Pn, (1 - X ^ (p + 1) : PowerSeries ℚ))⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by
        rw [PowerSeries.isUnit_iff_constantCoeff] at huPn; exact huPn.ne_zero)
    have hcSodd : (∏ p ∈ Sodd, (1 - X ^ (p + 1) : PowerSeries ℚ)) *
        (∏ p ∈ Sodd, (1 - X ^ (p + 1) : PowerSeries ℚ))⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by
        rw [PowerSeries.isUnit_iff_constantCoeff] at huSodd; exact huSodd.ne_zero)
    calc (∏ p ∈ Pn, (1 - X ^ (p + 1) : PowerSeries ℚ)) *
          ((1 + X ^ 3) * (∏ p ∈ Sodd, (1 - X ^ (p + 1) : PowerSeries ℚ))⁻¹)
        = (1 - X ^ 3) * (1 + X ^ 3) *
          ((∏ p ∈ Sodd, (1 - X ^ (p + 1) : PowerSeries ℚ)) *
            (∏ p ∈ Sodd, (1 - X ^ (p + 1) : PowerSeries ℚ))⁻¹) := by rw [hsplit]; ring
      _ = (1 - X ^ 3) * (1 + X ^ 3) * 1 := by rw [hcSodd]
      _ = (1 - X ^ 6) * 1 := by ring
      _ = (1 - X ^ 6) * ((∏ p ∈ Pn, (1 - X ^ (p + 1) : PowerSeries ℚ)) *
            (∏ p ∈ Pn, (1 - X ^ (p + 1) : PowerSeries ℚ))⁻¹) := by rw [hcPn]
      _ = (∏ p ∈ Pn, (1 - X ^ (p + 1) : PowerSeries ℚ)) *
            ((1 - X ^ 6) * (∏ p ∈ Pn, (1 - X ^ (p + 1) : PowerSeries ℚ))⁻¹) := by ring
  rw [hG, hR]
  ring

lemma main_case_one :
    ((a 1 : ℚ) = PowerSeries.coeff 1
      (X * (1 - X)⁻¹ + (1 - X ^ 12) * ((1 - X ^ 2) * (1 - X ^ 5))⁻¹ *
        (∏ p ∈ (Finset.range 2).filter Nat.Prime, (1 - X ^ (p + 1) : PowerSeries ℚ))⁻¹)) := by
  have ha1 : a 1 = 1 := by
    rw [a_eq_img_card]
    have himg : img 1 = {0} := by
      ext m
      simp only [Finset.mem_singleton]
      constructor
      · intro hm
        by_contra hm0
        have hcond := (mem_img_iff 1 m (by omega)).mp hm
        split_ifs at hcond with h4
        · rcases factor_four m (by omega) with ⟨_, _, _, h4iff, hsop⟩
          have hq1 := h4iff.mp h4
          omega
        · have hm1 : m = 1 := by
            by_contra hm_ne1
            have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
            rcases hne with ⟨p, hp⟩
            have hp2 := (Nat.mem_primeFactors.mp hp).1.two_le
            have := prime_add_one_le_sopfr1 hp
            omega
          subst hm1
          rw [sopfr1_one] at hcond
          omega
      · rintro rfl
        exact zero_mem_img 1 (le_refl 1)
    rw [himg, Finset.card_singleton]
  have hfilter : (Finset.range 2).filter Nat.Prime = ∅ := by decide
  rw [ha1, Nat.cast_one, hfilter, Finset.prod_empty, inv_one, mul_one,
      map_add, coeff_X_mul_inv_one_sub_X 1 (le_refl 1)]
  have hu2 : IsUnit (1 - X ^ 2 : PowerSeries ℚ) := isUnit_one_sub_X_pow 2 (by norm_num)
  have hu5 : IsUnit (1 - X ^ 5 : PowerSeries ℚ) := isUnit_one_sub_X_pow 5 (by norm_num)
  have hinv25 :
      ((1 - X ^ 2 : PowerSeries ℚ) * (1 - X ^ 5))⁻¹ = geom 2 * geom 5 := by
    have hprod_unit : IsUnit ((1 - X ^ 2 : PowerSeries ℚ) * (1 - X ^ 5)) := hu2.mul hu5
    have h1 : ((1 - X ^ 2 : PowerSeries ℚ) * (1 - X ^ 5)) *
        ((1 - X ^ 2 : PowerSeries ℚ) * (1 - X ^ 5))⁻¹ = 1 :=
      PowerSeries.mul_inv_cancel _ (by
        rw [PowerSeries.isUnit_iff_constantCoeff] at hprod_unit; exact hprod_unit.ne_zero)
    have h2 : ((1 - X ^ 2 : PowerSeries ℚ) * (1 - X ^ 5)) * (geom 2 * geom 5) = 1 := by
      calc ((1 - X ^ 2 : PowerSeries ℚ) * (1 - X ^ 5)) * (geom 2 * geom 5)
          = ((1 - X ^ 2) * geom 2) * ((1 - X ^ 5) * geom 5) := by ring
        _ = 1 * 1 := by
            rw [one_sub_X_pow_mul_geom 2 (by norm_num), one_sub_X_pow_mul_geom 5 (by norm_num)]
        _ = 1 := one_mul 1
    exact hprod_unit.mul_left_cancel (h1.trans h2.symm)
  rw [hinv25, sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', if_neg (by omega),
      sub_zero, PowerSeries.coeff_mul]
  simp [Finset.Nat.antidiagonal_succ, coeff_geom]

end OMA.A139807Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a139807.main := by
  intro n hn
  by_cases hn1 : n = 1
  · subst hn1
    exact OMA.A139807Proof.main_case_one
  · have hn2 : 2 ≤ n := by omega
    rw [map_add, OMA.A139807Proof.coeff_X_mul_inv_one_sub_X n hn,
        ← OMA.A139807Proof.gf_algebra_eq n hn2,
        PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsum :
        ∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff (n - k)
            ((1 - PowerSeries.X ^ 2 : PowerSeries ℚ)⁻¹ +
              PowerSeries.X ^ 5 * ((1 - PowerSeries.X) * (1 - PowerSeries.X ^ 5))⁻¹) *
          PowerSeries.coeff k
            ((1 + PowerSeries.X ^ 3 : PowerSeries ℚ) *
              ∏ p ∈ ((Finset.range (n + 1)).filter Nat.Prime).erase 2,
                (1 - PowerSeries.X ^ (p + 1) : PowerSeries ℚ)⁻¹) =
        (((OMA.A139807Proof.img n).erase 0).card : ℚ) := by
      rw [OMA.A139807Proof.card_img_erase_zero n]
      push_cast
      apply Finset.sum_congr rfl
      intro s hs
      have hsn : s ≤ n := by
        simp only [Finset.mem_range] at hs
        omega
      rw [OMA.A139807Proof.coeff_G (n - s), OMA.A139807Proof.coeff_R_eq_notFourSet n s hsn]
      push_cast
      ring
    have ha_eq : OMA.S_oeis_a139807.a n = 1 + ((OMA.A139807Proof.img n).erase 0).card := by
      rw [OMA.A139807Proof.a_eq_img_card,
          Finset.card_erase_of_mem (OMA.A139807Proof.zero_mem_img n hn)]
      have hpos : 0 < (OMA.A139807Proof.img n).card :=
        Finset.card_pos.mpr ⟨0, OMA.A139807Proof.zero_mem_img n hn⟩
      omega
    rw [ha_eq]
    push_cast
    rw [← hsum]
    congr 1
    -- Reindex antidiagonal sum from `k` to `n - k`
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_range] at hk
    have h1 : n + 1 - 1 - k = n - k := by omega
    have h2 : n - (n + 1 - 1 - k) = k := by omega
    rw [h2, h1]
