import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2

/-!
Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H1.
Credit: @nobody519.
Prove H1 vacuously: no odd primitive abundant n < 10^21 has 9 distinct prime factors with 3^22 | n.
-/

open scoped BigOperators

namespace Erdos470R2H1Proof

private lemma prime_mod_ne_zero {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    p % q ≠ 0 :=
  fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero h)).symm

private lemma prime_ge_of_gt {p : ℕ} (a : ℕ) {b : ℕ} (hp : p.Prime) (ha : a < p)
    (h : ∀ k, a < k → k < b →
      k % 2 = 0 ∨ k % 3 = 0 ∨ (k ≠ 5 ∧ k % 5 = 0) ∨ (k ≠ 7 ∧ k % 7 = 0))
    (ha3 : 3 ≤ a := by omega) : b ≤ p := by
  by_contra! hlt
  have h2 := prime_mod_ne_zero hp Nat.prime_two (by omega)
  have h3 := prime_mod_ne_zero hp Nat.prime_three (by omega)
  rcases h p ha hlt with hm | hm | ⟨hne, hm⟩ | ⟨hne, hm⟩
  · exact h2 hm
  · exact h3 hm
  · exact prime_mod_ne_zero hp (by norm_num) hne hm
  · exact prime_mod_ne_zero hp (by norm_num) hne hm

private lemma properSigmaLt {n d : ℕ} (hprim : ∀ a ∈ n.properDivisors, a.Deficient)
    (hd : d ∣ n) (hlt : d < n) : ArithmeticFunction.sigma 1 d < 2 * d := by
  have h := hprim d (Nat.mem_properDivisors.mpr ⟨hd, hlt⟩)
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at h
  omega

private lemma coprime_prime_of_ne {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    p.Coprime q :=
  hp.coprime_iff_not_dvd.mpr fun h => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)

private lemma coprime_pow3_list {a : ℕ} {ps : List ℕ} {q : ℕ} (hq : q.Prime) (hq3 : q ≠ 3)
    (hpr : ∀ p ∈ ps, p.Prime) (hqn : q ∉ ps) : (3 ^ a * ps.prod).Coprime q := by
  have h3q : (3 ^ a).Coprime q := (coprime_prime_of_ne Nat.prime_three hq hq3.symm).pow_left a
  refine h3q.mul_left ?_
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.prod_cons]
    have hp := hpr p List.mem_cons_self
    have hpq : p ≠ q := fun h => hqn (h ▸ List.mem_cons_self)
    exact (coprime_prime_of_ne hp hq hpq).mul_left
      (ih (fun x hx => hpr x (List.mem_cons_of_mem _ hx))
        (fun h => hqn (List.mem_cons_of_mem _ h)))

private lemma pow3_mul_list_dvd {n a : ℕ} {ps : List ℕ} (ha : a ≤ n.factorization 3)
    (hnd : ps.Nodup) (hmem : ∀ p ∈ ps, p.Prime ∧ p ≠ 3 ∧ p ∣ n) :
    3 ^ a * ps.prod ∣ n := by
  induction ps with
  | nil =>
    simpa using (Nat.pow_dvd_pow 3 ha).trans (Nat.ordProj_dvd n 3)
  | cons p ps ih =>
    obtain ⟨hp_nmem, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hp, hp3, hpn⟩ := hmem p List.mem_cons_self
    have ih' := ih hnd' (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
    have hcop := coprime_pow3_list (a := a) hp hp3
      (fun x hx => (hmem x (List.mem_cons_of_mem _ hx)).1) hp_nmem
    have hmul := hcop.mul_dvd_of_dvd_of_dvd ih' hpn
    have heq : 3 ^ a * (p :: ps).prod = 3 ^ a * ps.prod * p := by
      rw [List.prod_cons]; ring
    rwa [heq]

private lemma sigma_mul_prime {a p : ℕ} (hp : p.Prime) (hcop : a.Coprime p) :
    ArithmeticFunction.sigma 1 (a * p) = ArithmeticFunction.sigma 1 a * (p + 1) := by
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop]
  congr 1
  rw [ArithmeticFunction.sigma_one_apply, hp.divisors, Finset.sum_pair hp.ne_one.symm, add_comm]

private lemma sigma_pow3_mul_list (a : ℕ) (ps : List ℕ) (hnd : ps.Nodup)
    (hpr : ∀ p ∈ ps, p.Prime ∧ p ≠ 3) :
    ArithmeticFunction.sigma 1 (3 ^ a * ps.prod) =
      (∑ j ∈ Finset.range (a + 1), 3 ^ j) * (ps.map (· + 1)).prod := by
  induction ps with
  | nil =>
    simp [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_three]
  | cons p ps ih =>
    obtain ⟨hp_nmem, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hp, hp3⟩ := hpr p List.mem_cons_self
    have hcop := coprime_pow3_list (a := a) hp hp3
      (fun x hx => (hpr x (List.mem_cons_of_mem _ hx)).1) hp_nmem
    have heq : 3 ^ a * (p :: ps).prod = 3 ^ a * ps.prod * p := by
      rw [List.prod_cons]; ring
    rw [heq, sigma_mul_prime hp hcop,
      ih hnd' (fun x hx => hpr x (List.mem_cons_of_mem _ hx)),
      List.map_cons, List.prod_cons]
    ring

private lemma proper_of_missing {n d q : ℕ} (hn0 : n ≠ 0) (hd : d ∣ n)
    (hq : q.Prime) (hqn : q ∣ n) (hcop : d.Coprime q) : d < n := by
  have hle : d * q ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (hcop.mul_dvd_of_dvd_of_dvd hd hqn)
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn0)
  have hq2 : 2 ≤ q := hq.two_le
  nlinarith

private lemma prod_bound_5 {B a b c d e : ℕ}
    (ha : a ≤ B) (hb : b ≤ B) (hc : c ≤ B) (hd : d ≤ B) (he : e ≤ B) :
    (B + 1) ^ 5 * (a * b * c * d * e) ≤
      B ^ 5 * ((a + 1) * (b + 1) * (c + 1) * (d + 1) * (e + 1)) := by
  have h1 : (B + 1) * a ≤ B * (a + 1) := by nlinarith
  have h2 : (B + 1) * b ≤ B * (b + 1) := by nlinarith
  have h3 : (B + 1) * c ≤ B * (c + 1) := by nlinarith
  have h4 : (B + 1) * d ≤ B * (d + 1) := by nlinarith
  have h5 : (B + 1) * e ≤ B * (e + 1) := by nlinarith
  have h12 := Nat.mul_le_mul h1 h2
  have h123 := Nat.mul_le_mul h12 h3
  have h1234 := Nat.mul_le_mul h123 h4
  have h12345 := Nat.mul_le_mul h1234 h5
  calc (B + 1) ^ 5 * (a * b * c * d * e)
      = (B + 1) * a * ((B + 1) * b) * ((B + 1) * c) * ((B + 1) * d) * ((B + 1) * e) := by ring
    _ ≤ B * (a + 1) * (B * (b + 1)) * (B * (c + 1)) * (B * (d + 1)) * (B * (e + 1)) := h12345
    _ = B ^ 5 * ((a + 1) * (b + 1) * (c + 1) * (d + 1) * (e + 1)) := by ring

private lemma prod_bound_6 {B a b c d e f : ℕ}
    (ha : a ≤ B) (hb : b ≤ B) (hc : c ≤ B) (hd : d ≤ B) (he : e ≤ B) (hf : f ≤ B) :
    (B + 1) ^ 6 * (a * b * c * d * e * f) ≤
      B ^ 6 * ((a + 1) * (b + 1) * (c + 1) * (d + 1) * (e + 1) * (f + 1)) := by
  have h5 := prod_bound_5 ha hb hc hd he
  have h6 : (B + 1) * f ≤ B * (f + 1) := by nlinarith
  have h := Nat.mul_le_mul h5 h6
  calc (B + 1) ^ 6 * (a * b * c * d * e * f)
      = (B + 1) ^ 5 * (a * b * c * d * e) * ((B + 1) * f) := by ring
    _ ≤ B ^ 5 * ((a + 1) * (b + 1) * (c + 1) * (d + 1) * (e + 1)) * (B * (f + 1)) := h
    _ = B ^ 6 * ((a + 1) * (b + 1) * (c + 1) * (d + 1) * (e + 1) * (f + 1)) := by ring

private lemma no_solution {n : ℕ} (hn : n < 10 ^ 21) (ho : Odd n) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) (h3dvd : 3 ∣ n)
    (hcard : n.primeFactors.card = 9) (h3exp : 22 ≤ n.factorization 3) : False := by
  have hn0 : n ≠ 0 := ha.pos.ne'
  have hlen : (n.primeFactors.sort (· ≤ ·)).length = 9 := by rw [Finset.length_sort, hcard]
  have hpw : (n.primeFactors.sort (· ≤ ·)).Pairwise (· < ·) :=
    List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, hs⟩ :
      ∃ p0 p1 p2 p3 p4 p5 p6 p7 p8,
        n.primeFactors.sort (· ≤ ·) = [p0, p1, p2, p3, p4, p5, p6, p7, p8] := by
    match h : n.primeFactors.sort (· ≤ ·), hlen with
    | [p0, p1, p2, p3, p4, p5, p6, p7, p8], _ => exact ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, rfl⟩
  rw [hs] at hpw
  have hnd0 : [p0, p1, p2, p3, p4, p5, p6, p7, p8].Nodup :=
    hpw.imp (fun h => Nat.ne_of_lt h)
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hpw
  have hlt01 : p0 < p1 := hpw.1.1
  have hlt12 : p1 < p2 := hpw.2.1.1
  have hlt23 : p2 < p3 := hpw.2.2.1.1
  have hlt34 : p3 < p4 := hpw.2.2.2.1.1
  have hlt45 : p4 < p5 := hpw.2.2.2.2.1.1
  have hlt56 : p5 < p6 := hpw.2.2.2.2.2.1.1
  have hlt67 : p6 < p7 := hpw.2.2.2.2.2.2.1.1
  have hlt78 : p7 < p8 := hpw.2.2.2.2.2.2.2.1
  have hmem : ∀ q ∈ [p0, p1, p2, p3, p4, p5, p6, p7, p8], q.Prime ∧ q ∣ n := by
    intro q hq
    have hm : q ∈ n.primeFactors := by
      have : q ∈ n.primeFactors.sort (· ≤ ·) := hs ▸ hq
      simpa using this
    exact ⟨Nat.prime_of_mem_primeFactors hm, Nat.dvd_of_mem_primeFactors hm⟩
  have ⟨hp0, hd0⟩ := hmem p0 (by simp)
  have ⟨hp1, hd1⟩ := hmem p1 (by simp)
  have ⟨hp2, hd2⟩ := hmem p2 (by simp)
  have ⟨hp3, hd3⟩ := hmem p3 (by simp)
  have ⟨hp4, hd4⟩ := hmem p4 (by simp)
  have ⟨hp5, hd5⟩ := hmem p5 (by simp)
  have ⟨hp6, hd6⟩ := hmem p6 (by simp)
  have ⟨hp7, hd7⟩ := hmem p7 (by simp)
  have ⟨hp8, hd8⟩ := hmem p8 (by simp)
  have hp0_eq : p0 = 3 := by
    have h3mem : 3 ∈ [p0, p1, p2, p3, p4, p5, p6, p7, p8] := by
      rw [← hs]
      simpa using Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hn0⟩
    have h2ndvd : ¬ 2 ∣ n := by
      rcases ho with ⟨k, rfl⟩
      omega
    have hp0_ne2 : p0 ≠ 2 := fun h => h2ndvd (h ▸ hd0)
    have hp0_ge3 : 3 ≤ p0 := by have := hp0.two_le; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h3mem
    rcases h3mem with h | h | h | h | h | h | h | h | h <;> omega
  subst hp0_eq
  have hnd_all : [p1, p2, p3, p4, p5, p6, p7, p8].Nodup :=
    (List.nodup_cons.mp hnd0).2
  have hnd3 : [p1, p2, p3].Nodup :=
    hnd_all.sublist (List.take_sublist 3 [p1, p2, p3, p4, p5, p6, p7, p8])
  have hnd7 : [p1, p2, p3, p4, p5, p6, p7].Nodup :=
    hnd_all.sublist (List.take_sublist 7 [p1, p2, p3, p4, p5, p6, p7, p8])
  -- Upper bound on product of the 8 primes p1..p8
  have hprod_dvd : 3 ^ 22 * [p1, p2, p3, p4, p5, p6, p7, p8].prod ∣ n := by
    refine pow3_mul_list_dvd h3exp hnd_all ?_
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨hp1, by omega, hd1⟩
      · exact ⟨hp2, by omega, hd2⟩
      · exact ⟨hp3, by omega, hd3⟩
      · exact ⟨hp4, by omega, hd4⟩
      · exact ⟨hp5, by omega, hd5⟩
      · exact ⟨hp6, by omega, hd6⟩
      · exact ⟨hp7, by omega, hd7⟩
      · exact ⟨hp8, by omega, hd8⟩
  have hprod_le_n : 3 ^ 22 * (p1 * p2 * p3 * p4 * p5 * p6 * p7 * p8) ≤ n := by
    have h := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hprod_dvd
    simpa [List.prod_cons, List.prod_nil, mul_assoc] using h
  have hprod_ub : p1 * p2 * p3 * p4 * p5 * p6 * p7 * p8 ≤ 31866355453 := by
    by_contra! hgt
    have h1 : 3 ^ 22 * 31866355454 ≤ 3 ^ 22 * (p1 * p2 * p3 * p4 * p5 * p6 * p7 * p8) :=
      Nat.mul_le_mul_left _ hgt
    have h2 : 10 ^ 21 ≤ 3 ^ 22 * 31866355454 := by norm_num
    omega
  -- Helper: deficiency for 3^a * ps.prod where ps is a nodup sublist missing p8
  have hdef_tail : ∀ (a : ℕ) (ps : List ℕ), a ≤ 22 → ps.Nodup →
      (∀ q ∈ ps, q.Prime ∧ q ≠ 3 ∧ q ∣ n) → p8 ∉ ps →
      (∑ j ∈ Finset.range (a + 1), 3 ^ j) * (ps.map (· + 1)).prod < 2 * (3 ^ a * ps.prod) := by
    intro a ps ha22 hnd hps hp8n
    have hdvd : 3 ^ a * ps.prod ∣ n := pow3_mul_list_dvd (ha22.trans h3exp) hnd hps
    have hcop : (3 ^ a * ps.prod).Coprime p8 :=
      coprime_pow3_list hp8 (by omega) (fun q hq => (hps q hq).1) hp8n
    have hlt : 3 ^ a * ps.prod < n := proper_of_missing hn0 hdvd hp8 hd8 hcop
    have hsig := properSigmaLt hprim hdvd hlt
    rwa [sigma_pow3_mul_list a ps hnd (fun q hq => ⟨(hps q hq).1, (hps q hq).2.1⟩)] at hsig
  -- Every prime > 3 is >= 5
  have hp1_ge5 : 5 ≤ p1 := prime_ge_of_gt 3 hp1 hlt01 (by intro k h1 h2; interval_cases k <;> omega)
  -- Case split on p1 = 5, p1 = 7, or p1 >= 11
  by_cases hp1_5 : p1 = 5
  · -- Case p1 = 5
    have hp2_ge7 : 7 ≤ p2 := prime_ge_of_gt 5 hp2 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
    by_cases hp2_7 : p2 = 7
    · -- Subcase p1 = 5, p2 = 7: d = 3^3 * 5 * 7 = 945 is abundant!
      have h := hdef_tail 3 [p1, p2] (by omega) (by simp; omega)
        (by intro q hq; simp at hq; rcases hq with rfl | rfl
            · exact ⟨hp1, by omega, hd1⟩
            · exact ⟨hp2, by omega, hd2⟩)
        (by simp; omega)
      rw [hp1_5, hp2_7] at h
      norm_num [Finset.sum_range_succ] at h
    · -- Subcase p1 = 5, p2 >= 11
      have hp2_ge11 : 11 ≤ p2 := prime_ge_of_gt 7 hp2 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
      by_cases hp2_11 : p2 = 11
      · -- Subcase p1 = 5, p2 = 11: for d = 3^8 * 5 * 11 * p3, deficiency forces p3 >= 59!
        have h := hdef_tail 8 [p1, p2, p3] (by omega) hnd3
          (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl
              · exact ⟨hp1, by omega, hd1⟩
              · exact ⟨hp2, by omega, hd2⟩
              · exact ⟨hp3, by omega, hd3⟩)
          (by simp; omega)
        rw [hp1_5, hp2_11] at h
        have hsum8 : ∑ j ∈ Finset.range 9, 3 ^ j = 9841 := by norm_num [Finset.sum_range_succ]
        rw [hsum8] at h
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
        have hp3_gt53 : 53 < p3 := by
          have : 9841 * ((5 + 1) * ((11 + 1) * (p3 + 1))) < 2 * (3 ^ 8 * (5 * (11 * p3))) := h
          omega
        have hp3_ge59 : 59 ≤ p3 := prime_ge_of_gt 53 hp3 hp3_gt53 (by intro k h1 h2; interval_cases k <;> omega)
        have hp4_ge61 : 61 ≤ p4 := prime_ge_of_gt 59 hp4 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
        have hp5_ge67 : 67 ≤ p5 := prime_ge_of_gt 61 hp5 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
        have hp6_ge71 : 71 ≤ p6 := prime_ge_of_gt 67 hp6 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
        have hp7_ge73 : 73 ≤ p7 := prime_ge_of_gt 71 hp7 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
        have hp8_ge79 : 79 ≤ p8 := prime_ge_of_gt 73 hp8 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
        have hmin : 5 * 11 * 59 * 61 * 67 * 71 * 73 * 79 ≤
            p1 * p2 * p3 * p4 * p5 * p6 * p7 * p8 := by
          rw [hp1_5, hp2_11]
          gcongr
        omega
      · -- Subcase p1 = 5, p2 >= 13
        have hp2_ge13 : 13 ≤ p2 := prime_ge_of_gt 11 hp2 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
        have hp3_ge17 : 17 ≤ p3 := prime_ge_of_gt 13 hp3 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
        have hp4_ge19 : 19 ≤ p4 := prime_ge_of_gt 17 hp4 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
        have hp5_ge23 : 23 ≤ p5 := prime_ge_of_gt 19 hp5 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
        have hp6_ge29 : 29 ≤ p6 := prime_ge_of_gt 23 hp6 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
        have hp7_le47 : p7 ≤ 47 := by
          by_contra! hgt
          have h1 : 48 * 49 ≤ p7 * p8 := Nat.mul_le_mul (by omega) (by omega)
          have h2 : 5 * 13 * 17 * 19 * 23 * 29 * (48 * 49) ≤
              p1 * p2 * p3 * p4 * p5 * p6 * (p7 * p8) := by
            rw [hp1_5]
            gcongr
          have h3 : p1 * p2 * p3 * p4 * p5 * p6 * (p7 * p8) =
              p1 * p2 * p3 * p4 * p5 * p6 * p7 * p8 := by ring
          omega
        have h := hdef_tail 6 [p1, p2, p3, p4, p5, p6, p7] (by omega) hnd7
          (by intro q hq; simp at hq
              rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨hp1, by omega, hd1⟩
              · exact ⟨hp2, by omega, hd2⟩
              · exact ⟨hp3, by omega, hd3⟩
              · exact ⟨hp4, by omega, hd4⟩
              · exact ⟨hp5, by omega, hd5⟩
              · exact ⟨hp6, by omega, hd6⟩
              · exact ⟨hp7, by omega, hd7⟩)
          (by simp; omega)
        rw [hp1_5] at h
        have hsum6 : ∑ j ∈ Finset.range 7, 3 ^ j = 1093 := by norm_num [Finset.sum_range_succ]
        rw [hsum6] at h
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
        have hpb := prod_bound_6 (B := 47) (a := p2) (b := p3) (c := p4) (d := p5) (e := p6) (f := p7)
          (by omega) (by omega) (by omega) (by omega) (by omega) hp7_le47
        set P := p2 * p3 * p4 * p5 * p6 * p7
        set Q := (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1) * (p7 + 1)
        have hPpos : 0 < P := by
          have := hp2.pos; have := hp3.pos; have := hp4.pos; have := hp5.pos; have := hp6.pos; have := hp7.pos
          positivity
        have hQ : 1093 * 6 * Q < 2 * 3 ^ 6 * 5 * P := by
          have h1 : 1093 * (6 * Q) = 1093 * ((5 + 1) * ((p2 + 1) * ((p3 + 1) * ((p4 + 1) * ((p5 + 1) * ((p6 + 1) * (p7 + 1))))))) := by
            simp only [Q]; ring
          have h2 : 2 * 3 ^ 6 * 5 * P = 2 * (3 ^ 6 * (5 * (p2 * (p3 * (p4 * (p5 * (p6 * p7))))))) := by
            simp only [P]; ring
          linarith only [h, h1, h2]
        have hm1 : 47 ^ 6 * (1093 * 6 * Q) < 47 ^ 6 * (2 * 3 ^ 6 * 5 * P) :=
          Nat.mul_lt_mul_of_pos_left hQ (by positivity)
        have hm2 : 1093 * 6 * (48 ^ 6 * P) ≤ 1093 * 6 * (47 ^ 6 * Q) :=
          Nat.mul_le_mul_left _ hpb
        have hm3 : 47 ^ 6 * (2 * 3 ^ 6 * 5) < 1093 * 6 * 48 ^ 6 := by norm_num
        have hm4 : 47 ^ 6 * (2 * 3 ^ 6 * 5) * P < 1093 * 6 * 48 ^ 6 * P :=
          Nat.mul_lt_mul_of_pos_right hm3 hPpos
        have hm5 : 47 ^ 6 * (2 * 3 ^ 6 * 5 * P) = 47 ^ 6 * (2 * 3 ^ 6 * 5) * P := by ring
        have hm6 : 1093 * 6 * (48 ^ 6 * P) = 1093 * 6 * 48 ^ 6 * P := by ring
        have hm7 : 47 ^ 6 * (1093 * 6 * Q) = 1093 * 6 * (47 ^ 6 * Q) := by ring
        omega
  · -- Case p1 >= 7
    have hp1_ge7 : 7 ≤ p1 := prime_ge_of_gt 5 hp1 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
    by_cases hp1_7 : p1 = 7
    · -- Subcase p1 = 7
      have hp2_ge11 : 11 ≤ p2 := prime_ge_of_gt 7 hp2 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
      by_cases hp2_11 : p2 = 11
      · -- Subcase p1 = 7, p2 = 11
        have hp3_ge13 : 13 ≤ p3 := prime_ge_of_gt 11 hp3 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
        by_cases hp3_13 : p3 = 13
        · -- Subcase p1 = 7, p2 = 11, p3 = 13: d = 3^6 * 7 * 11 * 13 is abundant!
          have h := hdef_tail 6 [p1, p2, p3] (by omega) hnd3
            (by intro q hq; simp at hq; rcases hq with rfl | rfl | rfl
                · exact ⟨hp1, by omega, hd1⟩
                · exact ⟨hp2, by omega, hd2⟩
                · exact ⟨hp3, by omega, hd3⟩)
            (by simp; omega)
          rw [hp1_7, hp2_11, hp3_13] at h
          norm_num [Finset.sum_range_succ] at h
        · -- Subcase p1 = 7, p2 = 11, p3 >= 17
          have hp3_ge17 : 17 ≤ p3 := prime_ge_of_gt 13 hp3 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
          have hp4_ge19 : 19 ≤ p4 := prime_ge_of_gt 17 hp4 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
          have hp5_ge23 : 23 ≤ p5 := prime_ge_of_gt 19 hp5 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
          have hp6_ge29 : 29 ≤ p6 := prime_ge_of_gt 23 hp6 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
          have hp7_le43 : p7 ≤ 43 := by
            by_contra! hgt
            have h1 : 44 * 45 ≤ p7 * p8 := Nat.mul_le_mul (by omega) (by omega)
            have h2 : 7 * 11 * 17 * 19 * 23 * 29 * (44 * 45) ≤
                p1 * p2 * p3 * p4 * p5 * p6 * (p7 * p8) := by
              rw [hp1_7, hp2_11]
              gcongr
            have h3 : p1 * p2 * p3 * p4 * p5 * p6 * (p7 * p8) =
                p1 * p2 * p3 * p4 * p5 * p6 * p7 * p8 := by ring
            omega
          have h := hdef_tail 6 [p1, p2, p3, p4, p5, p6, p7] (by omega) hnd7
            (by intro q hq; simp at hq
                rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
                · exact ⟨hp1, by omega, hd1⟩
                · exact ⟨hp2, by omega, hd2⟩
                · exact ⟨hp3, by omega, hd3⟩
                · exact ⟨hp4, by omega, hd4⟩
                · exact ⟨hp5, by omega, hd5⟩
                · exact ⟨hp6, by omega, hd6⟩
                · exact ⟨hp7, by omega, hd7⟩)
            (by simp; omega)
          rw [hp1_7, hp2_11] at h
          have hsum6 : ∑ j ∈ Finset.range 7, 3 ^ j = 1093 := by norm_num [Finset.sum_range_succ]
          rw [hsum6] at h
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
          have hpb := prod_bound_5 (B := 43) (a := p3) (b := p4) (c := p5) (d := p6) (e := p7)
            (by omega) (by omega) (by omega) (by omega) hp7_le43
          set P := p3 * p4 * p5 * p6 * p7
          set Q := (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1) * (p7 + 1)
          have hPpos : 0 < P := by
            have := hp3.pos; have := hp4.pos; have := hp5.pos; have := hp6.pos; have := hp7.pos
            positivity
          have hQ : 1093 * 8 * 12 * Q < 2 * 3 ^ 6 * 7 * 11 * P := by
            have h1 : 1093 * 8 * 12 * Q = 1093 * ((7 + 1) * ((11 + 1) * ((p3 + 1) * ((p4 + 1) * ((p5 + 1) * ((p6 + 1) * (p7 + 1))))))) := by
              simp only [Q]; ring
            have h2 : 2 * 3 ^ 6 * 7 * 11 * P = 2 * (3 ^ 6 * (7 * (11 * (p3 * (p4 * (p5 * (p6 * p7))))))) := by
              simp only [P]; ring
            linarith only [h, h1, h2]
          have hm1 : 43 ^ 5 * (1093 * 8 * 12 * Q) < 43 ^ 5 * (2 * 3 ^ 6 * 7 * 11 * P) :=
            Nat.mul_lt_mul_of_pos_left hQ (by positivity)
          have hm2 : 1093 * 8 * 12 * (44 ^ 5 * P) ≤ 1093 * 8 * 12 * (43 ^ 5 * Q) :=
            Nat.mul_le_mul_left _ hpb
          have hm3 : 43 ^ 5 * (2 * 3 ^ 6 * 7 * 11) < 1093 * 8 * 12 * 44 ^ 5 := by norm_num
          have hm4 : 43 ^ 5 * (2 * 3 ^ 6 * 7 * 11) * P < 1093 * 8 * 12 * 44 ^ 5 * P :=
            Nat.mul_lt_mul_of_pos_right hm3 hPpos
          have hm5 : 43 ^ 5 * (2 * 3 ^ 6 * 7 * 11 * P) = 43 ^ 5 * (2 * 3 ^ 6 * 7 * 11) * P := by ring
          have hm6 : 1093 * 8 * 12 * (44 ^ 5 * P) = 1093 * 8 * 12 * 44 ^ 5 * P := by ring
          have hm7 : 43 ^ 5 * (1093 * 8 * 12 * Q) = 1093 * 8 * 12 * (43 ^ 5 * Q) := by ring
          omega
      · -- Subcase p1 = 7, p2 >= 13
        have hp2_ge13 : 13 ≤ p2 := prime_ge_of_gt 11 hp2 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
        have hp3_ge17 : 17 ≤ p3 := prime_ge_of_gt 13 hp3 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
        have hp4_ge19 : 19 ≤ p4 := prime_ge_of_gt 17 hp4 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
        have hp5_ge23 : 23 ≤ p5 := prime_ge_of_gt 19 hp5 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
        have hp6_ge29 : 29 ≤ p6 := prime_ge_of_gt 23 hp6 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
        have hp7_le39 : p7 ≤ 39 := by
          by_contra! hgt
          have h1 : 40 * 41 ≤ p7 * p8 := Nat.mul_le_mul (by omega) (by omega)
          have h2 : 7 * 13 * 17 * 19 * 23 * 29 * (40 * 41) ≤
              p1 * p2 * p3 * p4 * p5 * p6 * (p7 * p8) := by
            rw [hp1_7]
            gcongr
          have h3 : p1 * p2 * p3 * p4 * p5 * p6 * (p7 * p8) =
              p1 * p2 * p3 * p4 * p5 * p6 * p7 * p8 := by ring
          omega
        have hp7_le37 : p7 ≤ 37 := by
          have h38 : p7 ≠ 38 := by rintro rfl; norm_num at hp7
          have h39 : p7 ≠ 39 := by rintro rfl; norm_num at hp7
          omega
        have h := hdef_tail 6 [p1, p2, p3, p4, p5, p6, p7] (by omega) hnd7
          (by intro q hq; simp at hq
              rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact ⟨hp1, by omega, hd1⟩
              · exact ⟨hp2, by omega, hd2⟩
              · exact ⟨hp3, by omega, hd3⟩
              · exact ⟨hp4, by omega, hd4⟩
              · exact ⟨hp5, by omega, hd5⟩
              · exact ⟨hp6, by omega, hd6⟩
              · exact ⟨hp7, by omega, hd7⟩)
          (by simp; omega)
        rw [hp1_7] at h
        have hsum6 : ∑ j ∈ Finset.range 7, 3 ^ j = 1093 := by norm_num [Finset.sum_range_succ]
        rw [hsum6] at h
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
        have hpb := prod_bound_6 (B := 37) (a := p2) (b := p3) (c := p4) (d := p5) (e := p6) (f := p7)
          (by omega) (by omega) (by omega) (by omega) (by omega) hp7_le37
        set P := p2 * p3 * p4 * p5 * p6 * p7
        set Q := (p2 + 1) * (p3 + 1) * (p4 + 1) * (p5 + 1) * (p6 + 1) * (p7 + 1)
        have hPpos : 0 < P := by
          have := hp2.pos; have := hp3.pos; have := hp4.pos; have := hp5.pos; have := hp6.pos; have := hp7.pos
          positivity
        have hQ : 1093 * 8 * Q < 2 * 3 ^ 6 * 7 * P := by
          have h1 : 1093 * 8 * Q = 1093 * ((7 + 1) * ((p2 + 1) * ((p3 + 1) * ((p4 + 1) * ((p5 + 1) * ((p6 + 1) * (p7 + 1))))))) := by
            simp only [Q]; ring
          have h2 : 2 * 3 ^ 6 * 7 * P = 2 * (3 ^ 6 * (7 * (p2 * (p3 * (p4 * (p5 * (p6 * p7))))))) := by
            simp only [P]; ring
          linarith only [h, h1, h2]
        have hm1 : 37 ^ 6 * (1093 * 8 * Q) < 37 ^ 6 * (2 * 3 ^ 6 * 7 * P) :=
          Nat.mul_lt_mul_of_pos_left hQ (by positivity)
        have hm2 : 1093 * 8 * (38 ^ 6 * P) ≤ 1093 * 8 * (37 ^ 6 * Q) :=
          Nat.mul_le_mul_left _ hpb
        have hm3 : 37 ^ 6 * (2 * 3 ^ 6 * 7) < 1093 * 8 * 38 ^ 6 := by norm_num
        have hm4 : 37 ^ 6 * (2 * 3 ^ 6 * 7) * P < 1093 * 8 * 38 ^ 6 * P :=
          Nat.mul_lt_mul_of_pos_right hm3 hPpos
        have hm5 : 37 ^ 6 * (2 * 3 ^ 6 * 7 * P) = 37 ^ 6 * (2 * 3 ^ 6 * 7) * P := by ring
        have hm6 : 1093 * 8 * (38 ^ 6 * P) = 1093 * 8 * 38 ^ 6 * P := by ring
        have hm7 : 37 ^ 6 * (1093 * 8 * Q) = 1093 * 8 * (37 ^ 6 * Q) := by ring
        omega
    · -- Subcase p1 >= 11: product of 8 primes >= 11*13*17*19*23*29*31*37 > 31866355453
      have hp1_ge11 : 11 ≤ p1 := prime_ge_of_gt 7 hp1 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
      have hp2_ge13 : 13 ≤ p2 := prime_ge_of_gt 11 hp2 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
      have hp3_ge17 : 17 ≤ p3 := prime_ge_of_gt 13 hp3 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
      have hp4_ge19 : 19 ≤ p4 := prime_ge_of_gt 17 hp4 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
      have hp5_ge23 : 23 ≤ p5 := prime_ge_of_gt 19 hp5 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
      have hp6_ge29 : 29 ≤ p6 := prime_ge_of_gt 23 hp6 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
      have hp7_ge31 : 31 ≤ p7 := prime_ge_of_gt 29 hp7 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
      have hp8_ge37 : 37 ≤ p8 := prime_ge_of_gt 31 hp8 (by omega) (by intro k h1 h2; interval_cases k <;> omega)
      have hmin : 11 * 13 * 17 * 19 * 23 * 29 * 31 * 37 ≤
          p1 * p2 * p3 * p4 * p5 * p6 * p7 * p8 := by
        gcongr
      omega

end Erdos470R2H1Proof

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2.H1 := by
  intro n hn ho ha hprim h3 hcard h3exp
  exact False.elim (Erdos470R2H1Proof.no_solution hn ho ha hprim h3 hcard h3exp)
