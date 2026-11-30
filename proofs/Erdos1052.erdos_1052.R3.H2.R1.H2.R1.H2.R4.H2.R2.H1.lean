import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4_H2_R2

-- Step Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R4.H2.R2.H1: hypothesis H1 of reduction
-- Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R4.H2.R2 (reduction by @mattdorman).
-- Credit: @timlantin
-- AI-assisted (Claude)
-- Plan follows @cristianuibar's desk note: prove the balance prod (1 + p^e) = 2n inline, take
-- 2-adic valuations (the factor at 2 is odd), then count the at least four odd primes.
-- The import chain of R3 does not contain the balance equation, so the lemmas up_mem_udiv ..
-- up_prod_eq_two_mul below are copied (renamed, otherwise unchanged) from the merged reduction
-- Erdos1052.erdos_1052.R1 by @adammcarter (Subbarao-Warren product formula for the unitary
-- divisor sum).  The valuation step up_sum_padicValNat_two_eq and its helper
-- up_padicValNat_two_prod are adapted from the merged proof of step
-- Erdos1052.erdos_1052.R9.H2.R2.H1 (sum_padicValNat_two_eq, padicValNat_two_prod). (@zzzfu411)

open Finset
open scoped BigOperators

-- Membership in the set of all unitary divisors of n (n itself included).
private theorem up_mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

private theorem up_self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [up_mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

private theorem up_proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

private theorem up_sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [up_proper_eq_erase, Finset.sum_erase_add _ _ (up_self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
private theorem up_sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [up_sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

private theorem up_factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := up_mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

private theorem up_ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

private theorem up_factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

private theorem up_primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, up_factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

private theorem up_ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := up_ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [up_factorization_ppart hS]
    split_ifs <;> simp
  refine up_mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [up_factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, up_factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

private theorem up_eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := up_mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (up_ppart_ne_zero hsub) fun q => by
    rw [up_factorization_of_mem_udiv h, up_factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
private theorem up_sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (up_mem_udiv.mp hd).1 hn))
    (fun S hS => up_ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (up_eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => up_primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => up_eq_ppart_of_mem_udiv hd)

-- Balance equation: for a unitary perfect n the product of (1 + p^a) over p^a || n is 2 * n.
private theorem up_prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := up_sum_udiv_of_isUnitaryPerfect h
  rw [← up_sum_udiv_eq_prod hpos.ne']
  exact hs

private theorem up_padicValNat_two_prod {s : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ x ∈ s, f x ≠ 0) :
    padicValNat 2 (∏ x ∈ s, f x) = ∑ x ∈ s, padicValNat 2 (f x) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hfs : ∏ x ∈ s, f x ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun x hx => hf x (Finset.mem_insert_of_mem hx)
    rw [padicValNat.mul hfa hfs, ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

private theorem up_sum_padicValNat_two_eq {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha1 : 1 ≤ padicValNat 2 n) :
    ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) =
      padicValNat 2 n + 1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 0 < n := hn.2
  have h2dvd : 2 ∣ n := dvd_of_one_le_padicValNat ha1
  have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hpos.ne'⟩
  have hbal := up_prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ h2mem] at hbal
  have hne1 : 1 + 2 ^ n.factorization 2 ≠ 0 := by positivity
  have hne2 : ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hval := congrArg (padicValNat 2) hbal
  rw [padicValNat.mul hne1 hne2, padicValNat.mul (by norm_num) hpos.ne', padicValNat_self] at hval
  have hodd2 : ¬ 2 ∣ 1 + 2 ^ n.factorization 2 := by
    have he : 1 ≤ n.factorization 2 := by
      rw [Nat.factorization_def n Nat.prime_two]; exact ha1
    have h2pow : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    intro hdiv
    have := (Nat.dvd_add_left h2pow).mp hdiv
    norm_num at this
  have hzero : padicValNat 2 (1 + 2 ^ n.factorization 2) = 0 :=
    padicValNat.eq_zero_of_not_dvd hodd2
  rw [hzero, zero_add, up_padicValNat_two_prod (fun _ _ => by positivity)] at hval
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R4_H2_R2.H1 := by
  intro n hn hc ha _ _
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsum := up_sum_padicValNat_two_eq hn ha
  refine ⟨?_, hsum⟩
  have hcard : 4 ≤ (n.primeFactors.erase 2).card := by
    have := Finset.pred_card_le_card_erase (s := n.primeFactors) (a := 2)
    omega
  have hone : ∀ p ∈ n.primeFactors.erase 2,
      1 ≤ padicValNat 2 (1 + p ^ n.factorization p) := by
    intro p hp
    obtain ⟨hp2, hpm⟩ := Finset.mem_erase.mp hp
    have hodd : Odd p := (Nat.prime_of_mem_primeFactors hpm).odd_of_ne_two hp2
    have hdvd : 2 ∣ 1 + p ^ n.factorization p := by
      rw [add_comm, ← even_iff_two_dvd]
      exact hodd.pow.add_one
    exact one_le_padicValNat_of_dvd (by positivity) hdvd
  have hle : (n.primeFactors.erase 2).card ≤
      ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum hone
  omega
