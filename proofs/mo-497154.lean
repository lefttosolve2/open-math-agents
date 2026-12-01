import OMAStatements.S_mo_497154
import Mathlib

open Finset Filter
open scoped Topology

noncomputable section

namespace OMA.S_mo_497154

private lemma primeFactors_powers (s : Finset ℕ) (a : ℕ → ℕ)
    (hs : ∀ p ∈ s, p.Prime) (ha : ∀ p ∈ s, a p ≠ 0) :
    (∏ p ∈ s, p ^ a p).primeFactors = s := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hP := hs p (mem_insert_self p s)
    have hpos : (∏ q ∈ s, q ^ a q) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun q hq =>
        pow_ne_zero _ (hs q (mem_insert_of_mem hq)).ne_zero
    rw [prod_insert hp, Nat.primeFactors_mul (pow_ne_zero _ hP.ne_zero) hpos,
      Nat.primeFactors_prime_pow (ha p (mem_insert_self p s)) hP,
      ih (fun q hq => hs q (mem_insert_of_mem hq))
        (fun q hq => ha q (mem_insert_of_mem hq)), singleton_union]

private lemma pp_factors (n : ℕ) :
    (pp n).primeFactors = n.primeFactors.filter (fun p => 2 ≤ n.factorization p) := by
  apply primeFactors_powers
  · exact fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  · intro p hp
    have := (mem_filter.mp hp).2
    omega

private lemma factors_card (n : ℕ) :
    (pp n).primeFactors.card + (sqf n).primeFactors.card = n.primeFactors.card := by
  have hs : (sqf n).primeFactors =
      n.primeFactors.filter (fun p => n.factorization p = 1) :=
    Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have heq : n.primeFactors.filter (fun p => n.factorization p = 1) =
      n.primeFactors.filter (fun p => ¬ 2 ≤ n.factorization p) := by
    ext p
    simp only [mem_filter]
    constructor <;> rintro ⟨hp, h⟩ <;> refine ⟨hp, ?_⟩
    · omega
    · have hhp := Nat.mem_primeFactors.mp hp
      have := (hhp.1.pow_dvd_iff_le_factorization (k := 1) hhp.2.2).mp
        (by simpa using hhp.2.1)
      omega
  rw [pp_factors, hs, heq]
  exact card_filter_add_card_filter_not (fun p => 2 ≤ n.factorization p)

private def indicatorDvd (m n : ℕ) : ℝ := if m ∣ n then 1 else 0

private lemma multiples_card (m x : ℕ) (hm : 0 < m) :
    ((Icc 1 x).filter (fun n => m ∣ n)).card = (Icc 1 (x / m)).card := by
  refine card_bij' (fun n _ => n / m) (fun k _ => m * k) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn, hd⟩ := mem_filter.mp hn
    obtain ⟨hn₁, hn₂⟩ := mem_Icc.mp hn
    refine mem_Icc.mpr ⟨?_, Nat.div_le_div_right hn₂⟩
    exact Nat.div_pos (Nat.le_of_dvd (by omega) hd) hm
  · intro k hk
    obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hk
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_le_of_lt (Nat.mul_pos hm hk₁), ?_⟩, dvd_mul_right m k⟩
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hm).mp hk₂
  · intro n hn
    exact Nat.mul_div_cancel' (mem_filter.mp hn).2
  · intro k _
    exact Nat.mul_div_cancel_left k hm

private lemma sum_multiples (m x : ℕ) (hm : 0 < m) :
    ∑ n ∈ Icc 1 x, indicatorDvd m n = ((x / m : ℕ) : ℝ) := by
  simp only [indicatorDvd, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [multiples_card m x hm]
  simp

private def average (x : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Icc 1 x, f n) / x

private lemma average_const (x : ℕ) (hx : x ≠ 0) (c : ℝ) :
    average x (fun _ => c) = c := by
  simp [average, Nat.cast_ne_zero.mpr hx, mul_div_cancel_left₀]

private lemma average_add (x : ℕ) (f g : ℕ → ℝ) :
    average x (fun n => f n + g n) = average x f + average x g := by
  simp [average, sum_add_distrib, add_div]

private lemma average_sub (x : ℕ) (f g : ℕ → ℝ) :
    average x (fun n => f n - g n) = average x f - average x g := by
  simp [average, sum_sub_distrib, sub_div]

private lemma average_mul (x : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    average x (fun n => c * f n) = c * average x f := by
  rw [average, ← mul_sum, mul_div_assoc, average]

private lemma average_sum (x : ℕ) {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) :
    average x (fun n => ∑ i ∈ s, f i n) = ∑ i ∈ s, average x (f i) := by
  unfold average
  rw [sum_comm, Finset.sum_div]

private lemma average_dvd (m : ℕ) (hm : 0 < m) :
    Tendsto (fun x => average x (indicatorDvd m)) atTop (𝓝 (1 / (m : ℝ))) := by
  have hl : Tendsto (fun x : ℕ => (1 - ((x % m : ℕ) : ℝ) / x) / (m : ℝ)) atTop
      (𝓝 ((1 - 0) / (m : ℝ))) :=
    (tendsto_const_nhds.sub (tendsto_mod_div_atTop_nhds_zero_nat hm)).div_const _
  simp only [sub_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with x hx
  have hmod := congrArg (fun n : ℕ => (n : ℝ)) (Nat.mod_add_div x m)
  push_cast at hmod
  rw [average, sum_multiples m x hm]
  field_simp [Nat.cast_ne_zero.mpr hx, Nat.cast_ne_zero.mpr hm.ne']
  linarith

private lemma mean_unbounded (B : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ B < ∑ p ∈ P, (1 : ℝ) / p := by
  let e : Nat.Primes ↪ ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  by_contra! h
  apply Nat.Primes.not_summable_one_div
  apply summable_of_sum_le (c := B) (fun p => by positivity)
  intro s
  have hs : ∀ p ∈ s.map e, p.Prime := by
    intro p hp
    obtain ⟨q, _, rfl⟩ := mem_map.mp hp
    exact q.property
  have hb := h (s.map e) hs
  rw [Finset.sum_map] at hb
  change (∑ p ∈ s, (1 : ℝ) / (p : ℕ)) ≤ B
  exact hb

private def reciprocal (p : ℕ) : ℝ := 1 / p

private def centered (p n : ℕ) : ℝ := indicatorDvd p n - reciprocal p

private lemma average_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Tendsto (fun x => average x (fun n => indicatorDvd p n * indicatorDvd q n))
      atTop (𝓝 (if p = q then reciprocal p else reciprocal p * reciprocal q)) := by
  by_cases h : p = q
  · subst q
    simpa only [if_pos rfl, if_true, reciprocal, show (fun n =>
      indicatorDvd p n * indicatorDvd p n) = indicatorDvd p from by
        funext n
        by_cases hn : p ∣ n <;> simp [indicatorDvd, hn]] using average_dvd p hp.pos
  · rw [if_neg h, reciprocal, reciprocal, ← mul_div_mul_comm, one_mul, ← Nat.cast_mul]
    have hcop := (Nat.coprime_primes hp hq).mpr h
    have heq : (fun n => indicatorDvd p n * indicatorDvd q n) = indicatorDvd (p * q) := by
      funext n
      have hd : p * q ∣ n ↔ p ∣ n ∧ q ∣ n :=
        ⟨fun hd => ⟨(dvd_mul_right p q).trans hd, (dvd_mul_left q p).trans hd⟩,
         fun hd => hcop.mul_dvd_of_dvd_of_dvd hd.1 hd.2⟩
      by_cases hpn : p ∣ n <;> by_cases hqn : q ∣ n <;> simp [indicatorDvd, hd, hpn, hqn]
    rw [heq]
    exact average_dvd _ (Nat.mul_pos hp.pos hq.pos)

private lemma centered_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    Tendsto (fun x => average x (fun n => centered p n * centered q n)) atTop
      (𝓝 (if p = q then reciprocal p - reciprocal p ^ 2 else 0)) := by
  let c := reciprocal p
  let d := reciprocal q
  have h₁ := average_pair hp hq
  have h₂ : Tendsto (fun x => c * average x (indicatorDvd q)) atTop (𝓝 (c * d)) :=
    (average_dvd q hq.pos).const_mul c
  have h₃ : Tendsto (fun x => d * average x (indicatorDvd p)) atTop (𝓝 (d * c)) :=
    (average_dvd p hp.pos).const_mul d
  have hl := ((h₁.sub h₂).sub h₃).add_const (c * d)
  have hlim :
      (if p = q then reciprocal p else reciprocal p * reciprocal q) - c * d - d * c + c * d =
        if p = q then reciprocal p - reciprocal p ^ 2 else 0 := by
    split <;> rename_i heq
    · subst q
      simp only [c, d]
      ring
    · simp only [c, d]
      ring
  rw [hlim] at hl
  apply hl.congr'
  filter_upwards [eventually_ne_atTop (0 : ℕ)] with x hx
  have hf : (fun n => centered p n * centered q n) =
      fun n => indicatorDvd p n * indicatorDvd q n - c * indicatorDvd q n -
        d * indicatorDvd p n + c * d := by
    funext n
    simp only [centered, c, d]
    ring
  rw [hf, average_add, average_sub, average_sub, average_mul, average_mul, average_const x hx]

private def primeCount (P : Finset ℕ) (n : ℕ) : ℝ :=
  ∑ p ∈ P, indicatorDvd p n

private def mean (P : Finset ℕ) : ℝ := ∑ p ∈ P, reciprocal p

private def variance (P : Finset ℕ) : ℝ :=
  ∑ p ∈ P, (reciprocal p - reciprocal p ^ 2)

private lemma average_variance (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Tendsto (fun x => average x (fun n => (primeCount P n - mean P) ^ 2)) atTop
      (𝓝 (variance P)) := by
  have hs : ∀ n, (primeCount P n - mean P) ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P, centered p n * centered q n := by
    intro n
    rw [primeCount, mean, ← sum_sub_distrib, pow_two, sum_mul]
    apply sum_congr rfl
    intro p _
    rw [mul_sum]
    rfl
  have hl := tendsto_finsetSum P fun p hp =>
    tendsto_finsetSum P fun q hq => centered_pair (hP p hp) (hP q hq)
  have hv :
      (∑ p ∈ P, ∑ q ∈ P, if p = q then reciprocal p - reciprocal p ^ 2 else 0) =
        variance P := by
    apply sum_congr rfl
    intro p hp
    rw [sum_eq_single_of_mem p hp (fun q _ hq => if_neg (Ne.symm hq)), if_pos rfl]
  rw [hv] at hl
  convert hl using 1
  ext x
  simp only [hs, average_sum]

private lemma primeCount_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) {n : ℕ} (hn : n ≠ 0) :
    primeCount P n ≤ n.primeFactors.card := by
  have hsub : P.filter (fun p => p ∣ n) ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hp, hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hP p hp, hd, hn⟩
  have hc := card_le_card hsub
  simp only [primeCount, indicatorDvd, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hc

private def powerfulCount (n : ℕ) : ℝ := (pp n).primeFactors.card

private def squareSum : ℝ := ∑' p : ℕ, 1 / (p : ℝ) ^ 2

private lemma average_powerful_le (x : ℕ) : average x powerfulCount ≤ squareSum := by
  classical
  let R := (range (x + 1)).filter (fun p => 2 ≤ p)
  have hdom : ∀ n ∈ Icc 1 x, powerfulCount n ≤ ∑ p ∈ R, indicatorDvd (p ^ 2) n := by
    intro n hn
    have hn' := mem_Icc.mp hn
    have hsub : (pp n).primeFactors ⊆ R.filter (fun p => p ^ 2 ∣ n) := by
      intro p hp
      rw [pp_factors] at hp
      obtain ⟨hp, he⟩ := mem_filter.mp hp
      have hpp := Nat.mem_primeFactors.mp hp
      exact mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_range.mpr (by have := Nat.le_of_mem_primeFactors hp; omega), hpp.1.two_le⟩,
        (hpp.1.pow_dvd_iff_le_factorization hpp.2.2).mpr he⟩
    have hc := card_le_card hsub
    simp only [powerfulCount, indicatorDvd, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hc
  calc
    average x powerfulCount ≤ average x (fun n => ∑ p ∈ R, indicatorDvd (p ^ 2) n) :=
      div_le_div_of_nonneg_right (sum_le_sum hdom) (by positivity)
    _ = ∑ p ∈ R, average x (indicatorDvd (p ^ 2)) := average_sum x R _
    _ ≤ ∑ p ∈ R, 1 / (p : ℝ) ^ 2 := by
      apply sum_le_sum
      intro p hp
      have hp₀ : 0 < p := by have := (mem_filter.mp hp).2; omega
      rw [average, sum_multiples _ _ (pow_pos hp₀ _)]
      apply le_trans (div_le_div_of_nonneg_right Nat.cast_div_le (by positivity))
      push_cast
      by_cases hx : x = 0
      · subst x
        simp
      · have hx' : (x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hx
        have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp₀.ne'
        field_simp [hx', hp']
        exact le_rfl
    _ ≤ squareSum := by
      exact Summable.sum_le_tsum R (fun _ _ => by positivity)
        (Real.summable_one_div_nat_pow.mpr (by omega))

private def good (n : ℕ) : Prop :=
  (pp n).primeFactors.card < (sqf n).primeFactors.card

private instance (n : ℕ) : Decidable (good n) :=
  inferInstanceAs (Decidable ((pp n).primeFactors.card < (sqf n).primeFactors.card))

private def badIndicator (n : ℕ) : ℝ := if good n then 0 else 1

private lemma average_bad (x : ℕ) (hx : x ≠ 0) :
    average x badIndicator = 1 - (cnt x : ℝ) / x := by
  have hset : (Icc 1 x).filter good = (Icc 2 x).filter good := by
    ext n
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨hn, hnx⟩, hg⟩
      refine ⟨⟨?_, hnx⟩, hg⟩
      by_contra! hn₂
      have hn₁ : n = 1 := by omega
      subst n
      have h := factors_card 1
      simp only [Nat.primeFactors_one, card_empty] at h
      unfold good at hg
      omega
    · rintro ⟨⟨hn, hnx⟩, hg⟩
      exact ⟨⟨by omega, hnx⟩, hg⟩
  have hfun : badIndicator = fun n => (1 : ℝ) - if good n then 1 else 0 := by
    funext n
    by_cases h : good n <;> simp [badIndicator, h]
  rw [hfun, average_sub, average_const x hx, average]
  rw [← Finset.sum_filter good (fun _ => (1 : ℝ)), hset, sum_const, nsmul_eq_mul, mul_one]
  rfl

private lemma bad_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hμ : 0 < mean P)
    {n : ℕ} (hn : n ≠ 0) :
    badIndicator n ≤ (4 / mean P) * powerfulCount n +
      (4 / mean P ^ 2) * (primeCount P n - mean P) ^ 2 := by
  have h₁ : 0 ≤ (4 / mean P) * powerfulCount n := by unfold powerfulCount; positivity
  have h₂ : 0 ≤ (4 / mean P ^ 2) * (primeCount P n - mean P) ^ 2 := by positivity
  by_cases hg : good n
  · simpa [badIndicator, hg] using add_nonneg h₁ h₂
  simp only [badIndicator, if_neg hg]
  by_cases hl : mean P / 4 ≤ powerfulCount n
  · have h : 1 ≤ (4 / mean P) * powerfulCount n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
      linarith
    linarith
  · unfold good at hg
    have hcard : n.primeFactors.card ≤ 2 * (pp n).primeFactors.card := by
      have := factors_card n
      omega
    have hcard' : (n.primeFactors.card : ℝ) ≤ 2 * powerfulCount n := by
      unfold powerfulCount
      exact_mod_cast hcard
    have hf := primeCount_le P hP hn
    have hhalf : mean P / 2 ≤ mean P - primeCount P n := by linarith
    have hs' : (mean P / 2) ^ 2 ≤ (mean P - primeCount P n) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) hhalf _
    have h : 1 ≤ (4 / mean P ^ 2) * (primeCount P n - mean P) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [hs']
    linarith

private lemma avg_bad_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hμ : 0 < mean P)
    (x : ℕ) :
    average x badIndicator ≤ (4 / mean P) * squareSum +
      (4 / mean P ^ 2) * average x (fun n => (primeCount P n - mean P) ^ 2) := by
  calc
    average x badIndicator ≤ average x (fun n => (4 / mean P) * powerfulCount n +
        (4 / mean P ^ 2) * (primeCount P n - mean P) ^ 2) :=
      div_le_div_of_nonneg_right (sum_le_sum fun n hn =>
        bad_le P hP hμ (by have := (mem_Icc.mp hn).1; omega)) (by positivity)
    _ = _ + _ := by rw [average_add, average_mul, average_mul]
    _ ≤ _ := by gcongr; exact average_powerful_le x

end OMA.S_mo_497154

open OMA.S_mo_497154 in
theorem OMA.solution : type_of% @OMA.S_mo_497154.main := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hS : 0 ≤ squareSum := tsum_nonneg fun _ => by positivity
  obtain ⟨P, hP, hlarge⟩ := mean_unbounded ((4 * squareSum + 8) / ε)
  change (4 * squareSum + 8) / ε < mean P at hlarge
  have hμ : 0 < mean P := (by positivity : 0 < (4 * squareSum + 8) / ε).trans hlarge
  have hv : variance P ≤ mean P := sum_le_sum fun p _ => sub_le_self _ (sq_nonneg _)
  have ht : ∀ᶠ x in atTop,
      average x (fun n => (primeCount P n - mean P) ^ 2) < 2 * mean P :=
    (average_variance P hP).eventually_lt_const (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (ht.and (eventually_ne_atTop (0 : ℕ)))
  refine ⟨N, fun x hx => ?_⟩
  obtain ⟨hxv, hx₀⟩ := hN x hx
  have hcount : cnt x ≤ x := by
    have h := card_le_card (filter_subset (fun n => (pp n).primeFactors.card <
      (sqf n).primeFactors.card) (Icc 2 x))
    rw [Nat.card_Icc] at h
    unfold cnt
    omega
  have hle : (cnt x : ℝ) / x ≤ 1 := (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hx₀)).mpr
    (by exact_mod_cast hcount)
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, ← average_bad x hx₀]
  calc
    average x badIndicator ≤ (4 / mean P) * squareSum +
        (4 / mean P ^ 2) * average x (fun n => (primeCount P n - mean P) ^ 2) :=
      avg_bad_le P hP hμ x
    _ < (4 / mean P) * squareSum + (4 / mean P ^ 2) * (2 * mean P) :=
      add_lt_add_right
        (mul_lt_mul_of_pos_left hxv (show 0 < (4 : ℝ) / mean P ^ 2 by positivity)) _
    _ = (4 * squareSum + 8) / mean P := by
      field_simp [hμ.ne']
      ring
    _ < ε := (div_lt_iff₀ hμ).mpr (by linarith [(div_lt_iff₀ hε).mp hlarge])
