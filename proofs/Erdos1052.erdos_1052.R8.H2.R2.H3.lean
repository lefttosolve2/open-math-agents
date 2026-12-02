import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R2

/-! Elimination of `v_2(n) ∈ {4, 5}` via the `(14 / 13)^v_2` weight and `2^a + 1 ∣ n / 2^a`. -/

namespace OMA.E1052R8H2R2H3

open scoped BigOperators

private lemma mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔
      d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

private lemma prod_eq_two_mul_and_self {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n ∧
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
  obtain ⟨hs, hpos⟩ := h
  have hn : n ≠ 0 := hpos.ne'
  have hself_mem : n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
    rw [mem_udiv, Nat.div_self hpos]; exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩
  have hprop : Erdos1052.properUnitaryDivisors n =
      (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
      Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, h2⟩, hd, hc⟩; exact ⟨h2.ne, ⟨hd, hn⟩, hc⟩
    · rintro ⟨hne, ⟨hd, _⟩, hc⟩
      have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
      exact ⟨⟨Nat.pos_of_ne_zero hd0, lt_of_le_of_ne (Nat.le_of_dvd hpos hd) hne⟩, hd, hc⟩
  have hsum : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    rw [← Finset.sum_erase_add _ _ hself_mem, ← hprop, hs]; ring
  have hpp0 : ∀ S ⊆ n.primeFactors, ∏ p ∈ S, p ^ n.factorization p ≠ 0 := fun S hS =>
    Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero
  have hfac_pp : ∀ S ⊆ n.primeFactors, ∀ q,
      (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
    intro S hS q
    rw [Nat.factorization_prod (fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero),
      Finsupp.finsetSum_apply, Finset.sum_congr rfl (fun p hp => by
        rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply]),
      Finset.sum_ite_eq']
  have hpf_pp : ∀ S ⊆ n.primeFactors, (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
    intro S hS; ext q
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hfac_pp S hS]
    split_ifs with hq
    · simp only [hq, iff_true]
      exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS hq)
    · simp [hq]
  have hmem_pp : ∀ S ⊆ n.primeFactors,
      (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
    intro S hS
    have h0 := hpp0 S hS
    have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
      rw [← Nat.factorization_le_iff_dvd h0 hn]; intro q; rw [hfac_pp S hS]; split_ifs <;> simp
    refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
    have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd hpos hdvd) (Nat.pos_of_ne_zero h0)).ne'
    have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
    have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
    rw [hfac_pp S hS] at e1
    rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, hfac_pp S hS] at e2
    split_ifs at e1 e2 <;> omega
  have heq_pp : ∀ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors,
      d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
    intro d hd
    obtain ⟨hdn, _, hc⟩ := mem_udiv.mp hd
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hdn)
    have hsub := Nat.primeFactors_mono hdn hn
    refine Nat.eq_of_factorization_eq hd0 (hpp0 _ hsub) fun q => ?_
    rw [hfac_pp _ hsub]
    split_ifs with hq
    · have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      have hnd : ¬ q ∣ n / d := fun h' => hqp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hqd h')
      have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hpos hdn) (Nat.pos_of_ne_zero hd0)).ne'
      conv_rhs => rw [← Nat.mul_div_cancel' hdn]
      rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
    · by_contra h'; exact hq (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')
  refine ⟨?_, (heq_pp n hself_mem).symm⟩
  rw [← hsum, Finset.prod_one_add]
  exact (Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => hmem_pp S (Finset.mem_powerset.mp hS))
    (fun d hd => (heq_pp d hd).symm)
    (fun S hS => hpf_pp S (Finset.mem_powerset.mp hS))
    (fun d hd => heq_pp d hd)).symm

private lemma two_pow_add_one_dvd_odd_part {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 1 ≤ padicValNat 2 n) :
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < n := h.2
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by omega), hpos.ne'⟩
  have hbal := (prod_eq_two_mul_and_self h).1
  rw [← Finset.mul_prod_erase _ _ h2mem, Nat.factorization_def n Nat.prime_two] at hbal
  have hdvd_mul : 2 ^ padicValNat 2 n + 1 ∣ 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    have heq : 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) = 2 * n := by
      rw [pow_succ', mul_assoc, Nat.mul_div_cancel' pow_padicValNat_dvd]
    rw [heq, ← hbal, add_comm]
    exact dvd_mul_right _ _
  have hnd2 : ¬ 2 ∣ 2 ^ padicValNat 2 n + 1 := by
    intro h2
    have h2pow : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2pow).mp h2
    omega
  have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hnd2).symm).pow_right _
  exact hcop.dvd_of_dvd_mul_left hdvd_mul

private lemma one_le_padicValNat_two_of_odd_prime {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    1 ≤ padicValNat 2 (1 + p ^ e) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2dvd : 2 ∣ 1 + p ^ e := by
    rw [add_comm, ← even_iff_two_dvd]
    exact (hp.odd_of_ne_two hp2).pow.add_one
  obtain ⟨m, hm⟩ := h2dvd
  have hm0 : m ≠ 0 := by omega
  rw [hm, padicValNat.mul (by norm_num) hm0, padicValNat.self (by norm_num)]
  omega

private lemma sum_padicValNat_two_eq {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 1 ≤ padicValNat 2 n) :
    ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) =
      padicValNat 2 n + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < n := h.2
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by omega), hpos.ne'⟩
  have hbal := (prod_eq_two_mul_and_self h).1
  rw [← Finset.mul_prod_erase _ _ h2mem, Nat.factorization_def n Nat.prime_two] at hbal
  have hnd2 : ¬ 2 ∣ 1 + 2 ^ padicValNat 2 n := by
    intro h2
    have h2pow : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ 1 := (Nat.dvd_add_left h2pow).mp h2
    omega
  have hprod0 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have hval := congrArg (padicValNat 2) hbal
  rw [padicValNat.mul (by positivity) hprod0,
    padicValNat.eq_zero_of_not_dvd hnd2, zero_add,
    padicValNat.mul (by norm_num) hpos.ne', padicValNat.self (by norm_num), add_comm 1] at hval
  rw [← hval, ← Nat.factorization_def _ Nat.prime_two,
    Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Nat.factorization_def _ Nat.prime_two]

private lemma hfrac_le {a b : ℕ} (hb : 0 < b) (hab : b ≤ a) :
    ((1 + (a : ℚ)) / (a : ℚ)) ≤ (1 + (b : ℚ)) / (b : ℚ) := by
  have haQ : (0 : ℚ) < a := by exact_mod_cast lt_of_lt_of_le hb hab
  have hbQ : (0 : ℚ) < b := by exact_mod_cast hb
  have habQ : (b : ℚ) ≤ a := by exact_mod_cast hab
  rw [div_le_div_iff₀ haQ hbQ]
  linarith

private lemma padicValNat_two_ge_six {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha4 : 4 ≤ padicValNat 2 n) : 6 ≤ padicValNat 2 n := by
  by_contra hlt
  have hcases : padicValNat 2 n = 4 ∨ padicValNat 2 n = 5 := by omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < n := hn.2
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by omega), hpos.ne'⟩
  let S := n.primeFactors.erase 2
  let r : ℚ := 14 / 13
  let f (p : ℕ) : ℚ := (1 + (p : ℚ) ^ n.factorization p) / (p : ℚ) ^ n.factorization p
  let v (p : ℕ) : ℕ := padicValNat 2 (1 + p ^ n.factorization p)
  have hr1 : (1 : ℚ) ≤ r := by norm_num [r]
  have hf_nonneg (p : ℕ) (hp : p ∈ S) : 0 ≤ f p := by
    have := (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).pos
    dsimp only [f]
    positivity
  have hprod_gen :
      ∏ p ∈ S, f p = (2 ^ (padicValNat 2 n + 1) : ℚ) / (1 + (2 : ℚ) ^ padicValNat 2 n) := by
    obtain ⟨hbal, hself⟩ := prod_eq_two_mul_and_self hn
    rw [← Finset.mul_prod_erase _ _ h2mem, Nat.factorization_def n Nat.prime_two] at hbal hself
    have hbalQ :
        (1 + (2 : ℚ) ^ padicValNat 2 n) * ∏ p ∈ S, (1 + (p : ℚ) ^ n.factorization p) =
          2 * (n : ℚ) := by
      have hq :
          (((1 + 2 ^ padicValNat 2 n) * ∏ p ∈ S, (1 + p ^ n.factorization p) : ℕ) : ℚ) =
            ((2 * n : ℕ) : ℚ) := by exact_mod_cast hbal
      simpa using hq
    have hselfQ :
        (2 : ℚ) ^ padicValNat 2 n * ∏ p ∈ S, (p : ℚ) ^ n.factorization p = (n : ℚ) := by
      have hq :
          ((2 ^ padicValNat 2 n * ∏ p ∈ S, p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
        exact_mod_cast hself
      simpa using hq
    have hden_pos : (0 : ℚ) < ∏ p ∈ S, (p : ℚ) ^ n.factorization p := by
      refine Finset.prod_pos fun p hp => ?_
      have := (Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2).pos
      positivity
    dsimp only [f]
    rw [Finset.prod_div_distrib, div_eq_div_iff hden_pos.ne' (by positivity)]
    calc (∏ p ∈ S, (1 + (p : ℚ) ^ n.factorization p)) * (1 + (2 : ℚ) ^ padicValNat 2 n)
        = (1 + (2 : ℚ) ^ padicValNat 2 n) * ∏ p ∈ S, (1 + (p : ℚ) ^ n.factorization p) := by ring
      _ = 2 * (n : ℚ) := hbalQ
      _ = 2 * ((2 : ℚ) ^ padicValNat 2 n * ∏ p ∈ S, (p : ℚ) ^ n.factorization p) := by rw [hselfQ]
      _ = (2 : ℚ) ^ (padicValNat 2 n + 1) * ∏ p ∈ S, (p : ℚ) ^ n.factorization p := by
            rw [pow_succ']; ring
  have hvsum : ∑ p ∈ S, v p = padicValNat 2 n + 1 := sum_padicValNat_two_eq hn (by omega)
  have hpow_dvd : 2 ^ padicValNat 2 n + 1 ∣ n :=
    (two_pow_add_one_dvd_odd_part hn (by omega)).trans (Nat.div_dvd_of_dvd pow_padicValNat_dvd)
  have hb3 (h3S : 3 ∈ S) : r ^ 2 * f 3 ≤ (4 / 3 : ℚ) * r ^ v 3 := by
    have he : 1 ≤ n.factorization 3 :=
      (Nat.prime_three.dvd_iff_one_le_factorization hpos.ne').mp
        (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp h3S).2)
    rcases eq_or_lt_of_le he with he1 | he2
    · have hv3 : v 3 = 2 := by
        dsimp only [v]
        rw [← he1, show (1 + 3 ^ 1 : ℕ) = 2 ^ 2 by norm_num, padicValNat.prime_pow]
      have hf3 : f 3 = 4 / 3 := by dsimp only [f]; rw [← he1]; norm_num
      rw [hv3, hf3]; ring_nf; exact le_rfl
    · have h9 : 9 ≤ 3 ^ n.factorization 3 :=
        (show (9 : ℕ) = 3 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by decide) he2
      have hf3 : f 3 ≤ 10 / 9 := by
        have := hfrac_le (a := 3 ^ n.factorization 3) (b := 9) (by decide) h9
        simpa [f] using this.trans (by norm_num)
      have hv1 : 1 ≤ v 3 := one_le_padicValNat_two_of_odd_prime Nat.prime_three (by omega)
      have hrp : r ^ 1 ≤ r ^ v 3 := pow_le_pow_right₀ hr1 hv1
      have hnum : r ^ 2 * (10 / 9 : ℚ) ≤ (4 / 3 : ℚ) * r ^ 1 := by norm_num [r]
      calc r ^ 2 * f 3
          ≤ r ^ 2 * (10 / 9 : ℚ) := mul_le_mul_of_nonneg_left hf3 (by positivity)
        _ ≤ (4 / 3 : ℚ) * r ^ 1 := hnum
        _ ≤ (4 / 3 : ℚ) * r ^ v 3 := mul_le_mul_of_nonneg_left hrp (by norm_num)
  have hb5 (h5S : 5 ∈ S) : r * f 5 ≤ (6 / 5 : ℚ) * r ^ v 5 := by
    have h5p : Nat.Prime 5 := by norm_num
    have he5 : 1 ≤ n.factorization 5 :=
      (h5p.dvd_iff_one_le_factorization hpos.ne').mp
        (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp h5S).2)
    have hf5 : f 5 ≤ 6 / 5 := by
      have := hfrac_le (a := 5 ^ n.factorization 5) (b := 5) (by decide)
        (Nat.le_self_pow (by omega) 5)
      simpa [f] using this.trans (by norm_num)
    have hv5 : 1 ≤ v 5 := one_le_padicValNat_two_of_odd_prime h5p (by omega)
    have hrp : r ^ 1 ≤ r ^ v 5 := pow_le_pow_right₀ hr1 hv5
    calc r * f 5
        ≤ r * (6 / 5 : ℚ) := mul_le_mul_of_nonneg_left hf5 (by norm_num [r])
      _ = (6 / 5 : ℚ) * r ^ 1 := by ring
      _ ≤ (6 / 5 : ℚ) * r ^ v 5 := mul_le_mul_of_nonneg_left hrp (by norm_num)
  have hb11 (h11S : 11 ∈ S) : r ^ 2 * f 11 ≤ (12 / 11 : ℚ) * r ^ v 11 := by
    have h11p : Nat.Prime 11 := by norm_num
    have he : 1 ≤ n.factorization 11 :=
      (h11p.dvd_iff_one_le_factorization hpos.ne').mp
        (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp h11S).2)
    rcases eq_or_lt_of_le he with he1 | he2
    · have hv11 : v 11 = 2 := by
        dsimp only [v]
        rw [← he1, show (1 + 11 ^ 1 : ℕ) = 2 ^ 2 * 3 by norm_num,
          padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
          padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
      have hf11 : f 11 = 12 / 11 := by dsimp only [f]; rw [← he1]; norm_num
      rw [hv11, hf11]; ring_nf; exact le_rfl
    · have h121 : 121 ≤ 11 ^ n.factorization 11 :=
        (show (121 : ℕ) = 11 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by decide) he2
      have hf11 : f 11 ≤ 122 / 121 := by
        have := hfrac_le (a := 11 ^ n.factorization 11) (b := 121) (by decide) h121
        simpa [f] using this.trans (by norm_num)
      have hv1 : 1 ≤ v 11 := one_le_padicValNat_two_of_odd_prime h11p (by omega)
      have hrp : r ^ 1 ≤ r ^ v 11 := pow_le_pow_right₀ hr1 hv1
      have hnum : r ^ 2 * (122 / 121 : ℚ) ≤ (12 / 11 : ℚ) * r ^ 1 := by norm_num [r]
      calc r ^ 2 * f 11
          ≤ r ^ 2 * (122 / 121 : ℚ) := mul_le_mul_of_nonneg_left hf11 (by positivity)
        _ ≤ (12 / 11 : ℚ) * r ^ 1 := hnum
        _ ≤ (12 / 11 : ℚ) * r ^ v 11 := mul_le_mul_of_nonneg_left hrp (by norm_num)
  have hb17 (h17S : 17 ∈ S) : r * f 17 ≤ (18 / 17 : ℚ) * r ^ v 17 := by
    have h17p : Nat.Prime 17 := by norm_num
    have he17 : 1 ≤ n.factorization 17 :=
      (h17p.dvd_iff_one_le_factorization hpos.ne').mp
        (Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp h17S).2)
    have hf17 : f 17 ≤ 18 / 17 := by
      have := hfrac_le (a := 17 ^ n.factorization 17) (b := 17) (by decide)
        (Nat.le_self_pow (by omega) 17)
      simpa [f] using this.trans (by norm_num)
    have hv17 : 1 ≤ v 17 := one_le_padicValNat_two_of_odd_prime h17p (by omega)
    have hrp : r ^ 1 ≤ r ^ v 17 := pow_le_pow_right₀ hr1 hv17
    calc r * f 17
        ≤ r * (18 / 17 : ℚ) := mul_le_mul_of_nonneg_left hf17 (by norm_num [r])
      _ = (18 / 17 : ℚ) * r ^ 1 := by ring
      _ ≤ (18 / 17 : ℚ) * r ^ v 17 := mul_le_mul_of_nonneg_left hrp (by norm_num)
  have hother (p : ℕ) (hpS : p ∈ S) (hp3 : p ≠ 3) (hp5 : p ≠ 5) : f p ≤ r ^ v p := by
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpS).1
    have hpm : p ∈ n.primeFactors := (Finset.mem_erase.mp hpS).2
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have he1 : 1 ≤ n.factorization p :=
      (hpp.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors hpm)
    have hv1 : 1 ≤ v p := one_le_padicValNat_two_of_odd_prime hpp hp2
    by_cases h7 : p = 7 ∧ n.factorization 7 = 1
    · rcases h7 with ⟨rfl, he7⟩
      have hv7 : v 7 = 3 := by
        dsimp only [v]
        rw [he7, show (1 + 7 ^ 1 : ℕ) = 2 ^ 3 by norm_num, padicValNat.prime_pow]
      have hf7 : f 7 = 8 / 7 := by dsimp only [f]; rw [he7]; norm_num
      rw [hv7, hf7]; norm_num [r]
    · by_cases h11 : p = 11 ∧ n.factorization 11 = 1
      · rcases h11 with ⟨rfl, he11⟩
        have hv11 : v 11 = 2 := by
          dsimp only [v]
          rw [he11, show (1 + 11 ^ 1 : ℕ) = 2 ^ 2 * 3 by norm_num,
            padicValNat.mul (by norm_num) (by norm_num), padicValNat.prime_pow,
            padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]
        have hf11 : f 11 = 12 / 11 := by dsimp only [f]; rw [he11]; norm_num
        rw [hv11, hf11]; norm_num [r]
      · have h13 : 13 ≤ p ^ n.factorization p := by
          by_cases hp7 : p = 7
          · subst hp7
            have he2 : 2 ≤ n.factorization 7 := by omega
            exact le_trans (by norm_num : 13 ≤ 7 ^ 2) (Nat.pow_le_pow_right (by decide) he2)
          · by_cases hp11 : p = 11
            · subst hp11
              have he2 : 2 ≤ n.factorization 11 := by omega
              exact le_trans (by norm_num : 13 ≤ 11 ^ 2) (Nat.pow_le_pow_right (by decide) he2)
            · have hp13 : 13 ≤ p := by
                by_contra hltp
                have hcs : p = 0 ∨ p = 1 ∨ p = 4 ∨ p = 6 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 12 := by
                  omega
                rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hpp
              exact le_trans hp13 (Nat.le_self_pow (by omega) p)
        have hfr : f p ≤ r := by
          have := hfrac_le (a := p ^ n.factorization p) (b := 13) (by decide) h13
          simpa [f, r] using this.trans (by norm_num)
        exact hfr.trans (by simpa using pow_le_pow_right₀ hr1 hv1)
  have hno35 (T : Finset ℕ) (hTS : T ⊆ S) (h3 : 3 ∉ T) (h5 : 5 ∉ T) :
      ∏ p ∈ T, f p ≤ r ^ ∑ p ∈ T, v p := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod (fun p hp => hf_nonneg p (hTS hp)) fun p hp =>
      hother p (hTS hp) (fun h => h3 (h ▸ hp)) (fun h => h5 (h ▸ hp))
  have hno3 (T : Finset ℕ) (hTS : T ⊆ S) (h3 : 3 ∉ T) :
      r * ∏ p ∈ T, f p ≤ (6 / 5 : ℚ) * r ^ ∑ p ∈ T, v p := by
    by_cases h5 : 5 ∈ T
    · rw [← Finset.mul_prod_erase T f h5, ← Finset.add_sum_erase T v h5, pow_add]
      have hrest := hno35 (T.erase 5) ((Finset.erase_subset 5 T).trans hTS)
        (fun h => h3 (Finset.mem_of_mem_erase h)) (Finset.notMem_erase 5 T)
      have hrest_nn : 0 ≤ ∏ p ∈ T.erase 5, f p :=
        Finset.prod_nonneg fun p hp => hf_nonneg p (hTS (Finset.mem_of_mem_erase hp))
      calc r * (f 5 * ∏ p ∈ T.erase 5, f p)
          = (r * f 5) * ∏ p ∈ T.erase 5, f p := by ring
        _ ≤ ((6 / 5 : ℚ) * r ^ v 5) * r ^ ∑ p ∈ T.erase 5, v p :=
            mul_le_mul (hb5 (hTS h5)) hrest hrest_nn (by positivity)
        _ = (6 / 5 : ℚ) * (r ^ v 5 * r ^ ∑ p ∈ T.erase 5, v p) := by ring
    · have hrest := hno35 T hTS h3 h5
      have hrest_nn : 0 ≤ ∏ p ∈ T, f p := Finset.prod_nonneg fun p hp => hf_nonneg p (hTS hp)
      exact mul_le_mul (by norm_num [r] : r ≤ 6 / 5) hrest hrest_nn (by norm_num)
  have hany (T : Finset ℕ) (hTS : T ⊆ S) :
      r ^ 3 * ∏ p ∈ T, f p ≤ (4 / 3 : ℚ) * (6 / 5) * r ^ ∑ p ∈ T, v p := by
    by_cases h3 : 3 ∈ T
    · rw [← Finset.mul_prod_erase T f h3, ← Finset.add_sum_erase T v h3, pow_add]
      have hrest := hno3 (T.erase 3) ((Finset.erase_subset 3 T).trans hTS) (Finset.notMem_erase 3 T)
      have hrest_nn : 0 ≤ r * ∏ p ∈ T.erase 3, f p :=
        mul_nonneg (by norm_num [r])
          (Finset.prod_nonneg fun p hp => hf_nonneg p (hTS (Finset.mem_of_mem_erase hp)))
      calc r ^ 3 * (f 3 * ∏ p ∈ T.erase 3, f p)
          = (r ^ 2 * f 3) * (r * ∏ p ∈ T.erase 3, f p) := by ring
        _ ≤ ((4 / 3 : ℚ) * r ^ v 3) * ((6 / 5 : ℚ) * r ^ ∑ p ∈ T.erase 3, v p) :=
            mul_le_mul (hb3 (hTS h3)) hrest hrest_nn (by positivity)
        _ = (4 / 3 : ℚ) * (6 / 5) * (r ^ v 3 * r ^ ∑ p ∈ T.erase 3, v p) := by ring
    · have hrest := hno3 T hTS h3
      have hrest_nn : 0 ≤ r * ∏ p ∈ T, f p :=
        mul_nonneg (by norm_num [r]) (Finset.prod_nonneg fun p hp => hf_nonneg p (hTS hp))
      calc r ^ 3 * ∏ p ∈ T, f p
          = r ^ 2 * (r * ∏ p ∈ T, f p) := by ring
        _ ≤ (4 / 3 : ℚ) * ((6 / 5 : ℚ) * r ^ ∑ p ∈ T, v p) :=
            mul_le_mul (by norm_num [r] : r ^ 2 ≤ 4 / 3) hrest hrest_nn (by norm_num)
        _ = (4 / 3 : ℚ) * (6 / 5) * r ^ ∑ p ∈ T, v p := by ring
  rcases hcases with ha | ha
  · have h17dvd : 17 ∣ n := by rwa [ha] at hpow_dvd
    have h17S : 17 ∈ S :=
      Finset.mem_erase.mpr ⟨by omega, Nat.mem_primeFactors.mpr ⟨by norm_num, h17dvd, hpos.ne'⟩⟩
    have hrest := hany (S.erase 17) (Finset.erase_subset 17 S)
    have hrest_nn : 0 ≤ r ^ 3 * ∏ p ∈ S.erase 17, f p :=
      mul_nonneg (by positivity)
        (Finset.prod_nonneg fun p hp => hf_nonneg p (Finset.mem_of_mem_erase hp))
    have hcomb : r ^ 4 * ∏ p ∈ S, f p ≤ (18 / 17 : ℚ) * ((4 / 3) * (6 / 5)) * r ^ 5 := by
      calc r ^ 4 * ∏ p ∈ S, f p
          = (r * f 17) * (r ^ 3 * ∏ p ∈ S.erase 17, f p) := by
              rw [← Finset.mul_prod_erase S f h17S]; ring
        _ ≤ ((18 / 17 : ℚ) * r ^ v 17) * ((4 / 3 : ℚ) * (6 / 5) * r ^ ∑ p ∈ S.erase 17, v p) :=
              mul_le_mul (hb17 h17S) hrest hrest_nn (by positivity)
        _ = (18 / 17 : ℚ) * ((4 / 3) * (6 / 5)) * (r ^ v 17 * r ^ ∑ p ∈ S.erase 17, v p) := by
              ring
        _ = (18 / 17 : ℚ) * ((4 / 3) * (6 / 5)) * r ^ (v 17 + ∑ p ∈ S.erase 17, v p) := by
              rw [← pow_add]
        _ = (18 / 17 : ℚ) * ((4 / 3) * (6 / 5)) * r ^ 5 := by
              rw [Finset.add_sum_erase S v h17S, hvsum, ha]
    rw [hprod_gen, ha] at hcomb
    norm_num [r] at hcomb
  · have h33dvd : 33 ∣ n := by rwa [ha] at hpow_dvd
    have h3S : 3 ∈ S := Finset.mem_erase.mpr
      ⟨by omega, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, dvd_trans (by decide) h33dvd, hpos.ne'⟩⟩
    have h11S : 11 ∈ S := Finset.mem_erase.mpr
      ⟨by omega, Nat.mem_primeFactors.mpr ⟨by norm_num, dvd_trans (by decide) h33dvd, hpos.ne'⟩⟩
    have h11S' : 11 ∈ S.erase 3 := Finset.mem_erase.mpr ⟨by omega, h11S⟩
    let S' := (S.erase 3).erase 11
    have hS'sub : S' ⊆ S := (Finset.erase_subset 11 (S.erase 3)).trans (Finset.erase_subset 3 S)
    have h3notS' : 3 ∉ S' := fun h => Finset.notMem_erase 3 S (Finset.mem_of_mem_erase h)
    have hrest := hno3 S' hS'sub h3notS'
    have hnn1 : 0 ≤ r ^ 2 * f 11 := mul_nonneg (by positivity) (hf_nonneg 11 h11S)
    have hnn2 : 0 ≤ r * ∏ p ∈ S', f p :=
      mul_nonneg (by norm_num [r]) (Finset.prod_nonneg fun p hp => hf_nonneg p (hS'sub hp))
    have hmul12 := mul_le_mul (hb3 h3S) (hb11 h11S) hnn1 (by positivity)
    have hmul123 := mul_le_mul hmul12 hrest hnn2 (by positivity)
    have hcomb : r ^ 5 * ∏ p ∈ S, f p ≤ (4 / 3 : ℚ) * (12 / 11) * (6 / 5) * r ^ 6 := by
      calc r ^ 5 * ∏ p ∈ S, f p
          = ((r ^ 2 * f 3) * (r ^ 2 * f 11)) * (r * ∏ p ∈ S', f p) := by
              rw [← Finset.mul_prod_erase S f h3S, ← Finset.mul_prod_erase (S.erase 3) f h11S']; ring
        _ ≤ (((4 / 3 : ℚ) * r ^ v 3) * ((12 / 11 : ℚ) * r ^ v 11)) *
              ((6 / 5 : ℚ) * r ^ ∑ p ∈ S', v p) := hmul123
        _ = (4 / 3 : ℚ) * (12 / 11) * (6 / 5) * (r ^ v 3 * (r ^ v 11 * r ^ ∑ p ∈ S', v p)) := by
              ring
        _ = (4 / 3 : ℚ) * (12 / 11) * (6 / 5) * r ^ (v 3 + (v 11 + ∑ p ∈ S', v p)) := by
              rw [← pow_add, ← pow_add]
        _ = (4 / 3 : ℚ) * (12 / 11) * (6 / 5) * r ^ 6 := by
              rw [Finset.add_sum_erase (S.erase 3) v h11S', Finset.add_sum_erase S v h3S, hvsum, ha]
    rw [hprod_gen, ha] at hcomb
    norm_num [r] at hcomb

end OMA.E1052R8H2R2H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R8_H2_R2.H3 := fun _ hn ha =>
  ⟨OMA.E1052R8H2R2H3.padicValNat_two_ge_six hn ha,
    OMA.E1052R8H2R2H3.two_pow_add_one_dvd_odd_part hn (by omega)⟩
