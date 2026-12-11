import FormalConjectures.ErdosProblems.«269»
import Mathlib.Analysis.PSeries

open Filter Finset Set Erdos269
open scoped Topology Classical BigOperators

private lemma pp_smooth {P : Set ℕ} {p : ℕ} (hp : p.Prime) (hpP : p ∈ P) (k : ℕ) :
    HasPrimeFactorsIn P (p ^ k) :=
  ⟨pow_pos hp.pos _, fun _ hq hd ↦ ((Nat.dvd_prime hp).1 (hq.dvd_of_dvd_pow hd) |>.resolve_left hq.ne_one) ▸ hpP⟩

private lemma close_primes {P : Set ℕ} (hP : ∀ p ∈ P, p.Prime) (hinf : P.Infinite)
    (hns : ¬ Summable fun p : ℕ ↦ if p ∈ P then 1 / (p : ℝ) else 0)
    {δ : ℝ} (hδ : 0 < δ) (M : ℕ) :
    ∃ p ∈ P, ∃ q ∈ P, M ≤ p ∧ p < q ∧ (q : ℝ) < (1 + δ) * p := by
  by_contra! H
  let : Infinite P := hinf.to_subtype
  let e : ℕ ≃o P := Nat.Subtype.orderIsoOfNat P
  let f (n : ℕ) : ℕ := (e n).1
  have hf : StrictMono f := (Subtype.strictMono_coe _).comp e.strictMono
  have hmem (n : ℕ) : f n ∈ P := (e n).2
  have hstart : M ≤ f M := (Nat.le_add_right M (f 0)).trans (by simpa using hf.add_le_nat M 0)
  have hpow (k : ℕ) : (f M : ℝ) * (1 + δ) ^ k ≤ f (k + M) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := H _ (hmem (k + M)) _ (hmem (k + 1 + M)) (hstart.trans (hf.monotone (by omega))) (hf (by omega))
      calc _ = (1 + δ) * ((f M : ℝ) * (1 + δ) ^ k) := by rw [pow_succ]; ring
        _ ≤ (1 + δ) * f (k + M) := mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ _ := h1
  have hbase : 0 < (f M : ℝ) := by exact_mod_cast (hP _ (hmem M)).pos
  have hmaj : Summable fun k : ℕ ↦ (1 / (f M : ℝ)) * ((1 + δ)⁻¹) ^ k :=
    (summable_geometric_of_lt_one (by positivity) ((inv_lt_one₀ (by positivity)).2 (by linarith))).mul_left _
  have hs : Summable fun k : ℕ ↦ 1 / (f (k + M) : ℝ) := hmaj.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ by
    rw [inv_pow, ← one_div, one_div_mul_one_div]
    exact one_div_le_one_div_of_le (by positivity) (hpow k)
  have hsub : Summable fun p : P ↦ 1 / (p.1 : ℝ) := e.toEquiv.summable_iff.1 ((summable_nat_add_iff M).1 hs)
  exact hns (((summable_subtype_iff_indicator (s := P) (f := fun p : ℕ ↦ 1 / (p : ℝ))).1 hsub).congr fun n ↦ by
    by_cases hn : n ∈ P <;> simp [indicator, hn])

private lemma inv_sq_tail {a : ℕ → ℕ} (ha : StrictMono a) {m : ℕ} (hm : 2 ≤ a m) :
    Summable (fun k : ℕ ↦ 1 / ((a (m + k) : ℝ) ^ 2)) ∧ (∑' k : ℕ, 1 / ((a (m + k) : ℝ) ^ 2)) ≤ 1 / ((a m : ℝ) - 1) := by
  let x : ℝ := a m
  have hx : (2 : ℝ) ≤ x := by change (2 : ℝ) ≤ (a m : ℝ); exact_mod_cast hm
  have hp (i : ℕ) : 0 < x + i - 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hsum (K : ℕ) : ∑ k ∈ range K, 1 / ((a (m + k) : ℝ) ^ 2) ≤ 1 / (x - 1) - 1 / (x + K - 1) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ]
      have hle : x + K ≤ a (m + K) := by
        change (a m : ℝ) + K ≤ a (m + K)
        exact_mod_cast (show a m + K ≤ a (m + K) by simpa [add_comm] using ha.add_le_nat K m)
      have hxK : 0 < x + K := by positivity
      have ht : 1 / ((a (m + K) : ℝ) ^ 2) ≤ 1 / (x + K - 1) - 1 / (x + K) := calc
        _ ≤ 1 / (x + K) ^ 2 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hxK.le hle 2)
        _ ≤ 1 / ((x + K - 1) * (x + K)) := one_div_le_one_div_of_le (mul_pos (hp K) hxK) (by nlinarith)
        _ = _ := by field_simp [(hp K).ne', hxK.ne']; ring
      have := add_le_add ih ht
      rw [Nat.cast_succ, show x + ((K : ℝ) + 1) - 1 = x + K by ring]; linarith
  have hbd (K : ℕ) : ∑ k ∈ range K, 1 / ((a (m + k) : ℝ) ^ 2) ≤ 1 / (x - 1) :=
    (hsum K).trans (sub_le_self _ (one_div_nonneg.2 (hp K).le))
  exact ⟨summable_of_sum_range_le (fun _ ↦ by positivity) hbd, Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) hbd⟩

private lemma tail_bound {D a : ℕ → ℕ} (hs : Summable fun i : ℕ ↦ 1 / (D i : ℝ)) (ha : StrictMono a)
    {m l : ℕ} (hlm : m ≤ l) (hl : 2 ≤ a l) {A C : ℝ} (hC : 0 ≤ C)
    (h1 : ∀ j, m ≤ j → j < l → (D m : ℝ) / D (j + 1) ≤ A)
    (h2 : ∀ j ≥ l, (D m : ℝ) / D (j + 1) ≤ C * (1 / (a j : ℝ) ^ 2)) :
    ∑' k : ℕ, (D m : ℝ) / D (m + k + 1) ≤ (l - m : ℕ) * A + C * (1 / ((a l : ℝ) - 1)) := by
  let g (k : ℕ) : ℝ := (D m : ℝ) / D (m + k + 1)
  have hg : Summable g := (((summable_nat_add_iff (m + 1)).2 hs).mul_left (D m : ℝ)).congr fun k ↦ by
    rw [show k + (m + 1) = m + k + 1 by omega]; simp only [g, mul_one_div]
  rw [← hg.sum_add_tsum_nat_add (l - m)]
  refine add_le_add ((sum_le_sum fun k hk ↦ h1 (m + k) (by omega) (by rw [Finset.mem_range] at hk; omega)).trans_eq (by simp)) ?_
  obtain ⟨hmjr, hmjrb⟩ := inv_sq_tail ha hl
  calc _ ≤ ∑' k : ℕ, C * (1 / (a (l + k) : ℝ) ^ 2) :=
        ((summable_nat_add_iff (l - m)).2 hg).tsum_le_tsum (fun k ↦ by
          dsimp [g]; rw [show m + (k + (l - m)) = l + k by omega]; exact h2 (l + k) (by omega)) (hmjr.mul_left C)
    _ = C * ∑' k : ℕ, 1 / (a (l + k) : ℝ) ^ 2 := tsum_mul_left
    _ ≤ _ := mul_le_mul_of_nonneg_left hmjrb hC

private lemma fact_lcm_le {f : ℕ → ℕ} {u e : ℕ} (S : Finset ℕ)
    (hpos : ∀ i ∈ S, f i ≠ 0) (h : ∀ i ∈ S, (f i).factorization u ≤ e) : (S.lcm f).factorization u ≤ e := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S _ ih =>
    have hs := lcm_ne_zero_iff.2 fun j hj ↦ hpos j (mem_insert_of_mem hj)
    rw [lcm_insert]; change (Nat.lcm (f i) (S.lcm f)).factorization u ≤ e
    rw [Nat.factorization_lcm (hpos i (mem_insert_self i S)) hs]
    exact max_le (h i (mem_insert_self i S)) (ih (fun j hj ↦ hpos j (mem_insert_of_mem hj)) (fun j hj ↦ h j (mem_insert_of_mem hj)))

private lemma cut_ratios {P : Set ℕ} (ha : StrictMono (a P)) (hpos : ∀ n, 0 < a P n)
    (hcover : ∀ n, HasPrimeFactorsIn P n → ∃ i, a P i = n)
    {r s p m j : ℕ} (hr : r.Prime) (hs : s.Prime) (hp : p.Prime)
    (hrP : r ∈ P) (hsP : s ∈ P) (hrs : r ≠ s) (hrp : r < p) (hsp : s < p)
    (hm : a P m = p) (hmj : m ≤ j) :
    (partialLcm P m : ℝ) / partialLcm P (j + 1) ≤ (r * s * p : ℝ) / (a P j : ℝ) ^ 2 ∧
    (partialLcm P m : ℝ) / partialLcm P (j + 1) ≤ 1 / p ∧
    ∀ q : ℕ, q.Prime → q ∈ P → p < q → q ≤ a P j →
      (partialLcm P m : ℝ) / partialLcm P (j + 1) ≤ (r * s * p : ℝ) / (q * (a P j : ℝ) ^ 2) := by
  let D := partialLcm P m; let T := partialLcm P (j + 1); let x := a P j
  have hD : 0 < D := Nat.pos_of_ne_zero (lcm_ne_zero_iff.2 fun i _ ↦ (hpos i).ne')
  have hT : 0 < T := Nat.pos_of_ne_zero (lcm_ne_zero_iff.2 fun i _ ↦ (hpos i).ne')
  have hx : 0 < x := hpos j
  obtain ⟨U, hU⟩ : D ∣ T := lcm_dvd fun i hi ↦ dvd_lcm (mem_range.2 (by have := mem_range.1 hi; omega))
  have hu : 0 < U := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hU; omega
  have hbase (v : ℕ) (hv : v.Prime) : v ^ D.factorization v ≤ p - 1 := by
    have hvD : D.factorization v ≤ Nat.log v (p - 1) :=
      fact_lcm_le (range m) (fun i _ ↦ (hpos i).ne') fun i hi ↦ Nat.le_log_of_pow_le hv.one_lt
        ((Nat.le_of_dvd (hpos i) (Nat.ordProj_dvd _ _)).trans (by have := hm ▸ ha (mem_range.1 hi); omega))
    exact (Nat.pow_le_pow_right hv.pos hvD).trans (Nat.pow_log_le_self v (by have := hp.two_le; omega))
  have hndvd (v : ℕ) (hv : v.Prime) (hpv : p ≤ v) : ¬ v ∣ D := fun h ↦ by
    have hle := (Nat.pow_le_pow_right hv.pos ((hv.dvd_iff_one_le_factorization hD.ne').1 h)).trans (hbase v hv)
    rw [pow_one] at hle; have := hp.two_le; omega
  have hsdvd (i : ℕ) (hi : i ≤ j) : a P i ∣ T := dvd_lcm (mem_range.2 (by omega))
  have hpdvd (v : ℕ) (hv : v.Prime) (hvP : v ∈ P) (e : ℕ) (hle : v ^ e ≤ x) : v ^ e ∣ T := by
    obtain ⟨i, hi⟩ := hcover _ (pp_smooth hv hvP e)
    rw [← hi] at hle ⊢; exact hsdvd i (ha.le_iff_le.1 hle)
  have hpU : p ∣ U := (hp.dvd_mul.1 (hU ▸ hm ▸ hsdvd m hmj)).resolve_left (hndvd p hp le_rfl)
  have hqU (q : ℕ) (hq : q.Prime) (hqP : q ∈ P) (hpq : p < q) (hqx : q ≤ x) : q ∣ U :=
    (hq.dvd_mul.1 (hU ▸ by simpa using hpdvd q hq hqP 1 (by simpa using hqx))).resolve_left (hndvd q hq hpq.le)
  have hgrow (v : ℕ) (hv : v.Prime) (hvP : v ∈ P) : x ≤ v * p * v ^ U.factorization v := by
    have hlog := (hv.pow_dvd_iff_le_factorization hT.ne').1 (hpdvd v hv hvP (Nat.log v x) (Nat.pow_log_le_self v hx.ne'))
    rw [hU, Nat.factorization_mul hD.ne' hu.ne', Finsupp.add_apply] at hlog
    have hlt := Nat.lt_pow_succ_log_self hv.one_lt x; rw [pow_succ'] at hlt
    calc x ≤ v * v ^ Nat.log v x := hlt.le
      _ ≤ v * v ^ (D.factorization v + U.factorization v) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hv.pos hlog)
      _ = v * v ^ D.factorization v * v ^ U.factorization v := by rw [pow_add, mul_assoc]
      _ ≤ v * p * v ^ U.factorization v := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ((hbase v hv).trans (Nat.sub_le _ _)))
  let R := r ^ U.factorization r; let S := s ^ U.factorization s
  have hRSU : R * S ∣ U := (Nat.coprime_pow_primes _ _ hr hs hrs).mul_dvd_of_dvd_of_dvd (Nat.ordProj_dvd _ _) (Nat.ordProj_dvd _ _)
  have hfresh (v : ℕ) (hv : v.Prime) (hrv : r ≠ v) (hsv : s ≠ v) : Nat.Coprime (R * S) v :=
    Nat.coprime_mul_iff_left.2 ⟨((Nat.coprime_primes hr hv).2 hrv).pow_left _, ((Nat.coprime_primes hs hv).2 hsv).pow_left _⟩
  have hRSp : R * S * p ∣ U := (hfresh p hp hrp.ne hsp.ne).mul_dvd_of_dvd_of_dvd hRSU hpU
  have heq : (D : ℝ) / T = 1 / U := by
    have hcast : (T : ℝ) = D * U := by exact_mod_cast hU
    rw [hcast, div_mul_eq_div_div, div_self (by exact_mod_cast hD.ne')]
  have hratio (K : ℕ) (hK : 0 < K) (hdiv : R * S * K ∣ U) : (D : ℝ) / T ≤ (r * s * (p : ℝ) ^ 2) / (K * (x : ℝ) ^ 2) := by
    have h₁ : (x : ℝ) ≤ r * p * R := by exact_mod_cast hgrow r hr hrP
    have h₂ : (x : ℝ) ≤ s * p * S := by exact_mod_cast hgrow s hs hsP
    have h₃ : (R : ℝ) * S * K ≤ U := by exact_mod_cast Nat.le_of_dvd hu hdiv
    have huR : (0 : ℝ) < U := by exact_mod_cast hu
    have hxR : (0 : ℝ) < x := by exact_mod_cast hx
    have hKR : (0 : ℝ) < K := by exact_mod_cast hK
    rw [heq, div_le_div_iff₀ huR (by positivity)]
    calc 1 * ((K : ℝ) * x ^ 2) = K * ((x : ℝ) * x) := by ring
      _ ≤ K * ((r * p * R) * (s * p * S)) := mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ hxR.le (by positivity)) hKR.le
      _ = (r * s * (p : ℝ) ^ 2) * (R * S * K) := by ring
      _ ≤ (r * s * (p : ℝ) ^ 2) * U := mul_le_mul_of_nonneg_left h₃ (by positivity)
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hxR : (x : ℝ) ≠ 0 := by exact_mod_cast hx.ne'
  refine ⟨?_, heq ▸ one_div_le_one_div_of_le (by exact_mod_cast hp.pos) (by exact_mod_cast Nat.le_of_dvd hu hpU), fun q hq hqP hpq hqx ↦ ?_⟩
  · calc (D : ℝ) / T ≤ _ := hratio p hp.pos hRSp
      _ = (r * s * p : ℝ) / (x : ℝ) ^ 2 := by field_simp
  · have hdiv : R * S * (p * q) ∣ U := by
      rw [← mul_assoc]
      exact (Nat.coprime_mul_iff_left.2 ⟨hfresh q hq (hrp.trans hpq).ne (hsp.trans hpq).ne,
        (Nat.coprime_primes hp hq).2 hpq.ne⟩).mul_dvd_of_dvd_of_dvd hRSp (hqU q hq hqP hpq hqx)
    calc (D : ℝ) / T ≤ _ := hratio (p * q) (Nat.mul_pos hp.pos hq.pos) hdiv
      _ = (r * s * p : ℝ) / (q * (x : ℝ) ^ 2) := by push_cast; field_simp

private lemma smooth_count {P : Set ℕ} (hs : Summable fun n : ℕ ↦ if n ∈ P then 1 / (n : ℝ) else 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, (((Finset.Icc 1 N).filter (HasPrimeFactorsIn P)).card : ℝ) ≤ ε * N := by
  obtain ⟨K, hK⟩ := hs.nat_tsum_vanishing (Iio_mem_nhds (half_pos hε) : Set.Iio (ε / 2) ∈ 𝓝 (0 : ℝ))
  let tail (N : ℕ) := (Finset.Icc K N).filter (· ∈ P)
  let mult (N p : ℕ) := (Finset.Icc 1 N).filter (p ∣ ·)
  have hTail (N : ℕ) : ∑ p ∈ tail N, 1 / (p : ℝ) ≤ ε / 2 := by
    have ht := hK (↑(tail N) : Set ℕ) fun p hp ↦ (Finset.mem_Icc.1 (mem_filter.1 hp).1).1
    rw [Set.mem_Iio, tsum_fintype, sum_finset_coe (fun p : ℕ ↦ if p ∈ P then 1 / (p : ℝ) else 0) (tail N)] at ht
    exact le_of_lt ((sum_congr rfl fun p hp ↦ (if_pos (mem_filter.1 hp).2).symm).trans_lt ht)
  have hCov (N : ℕ) : (Finset.Icc 1 N).filter (HasPrimeFactorsIn P) ⊆ Nat.smoothNumbersUpTo N K ∪ (tail N).biUnion (mult N) := fun n hn ↦ by
    obtain ⟨hnI, hnP⟩ := mem_filter.1 hn
    by_cases hSm : n ∈ Nat.smoothNumbers K
    · exact mem_union_left _ (Nat.mem_smoothNumbersUpTo.2 ⟨(Finset.mem_Icc.1 hnI).2, hSm⟩)
    · obtain ⟨p, hpK, hp, hpn⟩ : ∃ p, K ≤ p ∧ p.Prime ∧ p ∣ n := by
        by_contra! h; exact hSm (Nat.mem_smoothNumbers_iff_forall_le.2 ⟨hnP.1.ne', fun p _ hp hpn ↦ lt_of_not_ge fun hkp ↦ h p hkp hp hpn⟩)
      exact mem_union_right _ (mem_biUnion.2 ⟨p, mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hpK, (Nat.le_of_dvd hnP.1 hpn).trans (Finset.mem_Icc.1 hnI).2⟩, hnP.2 p hp hpn⟩, mem_filter.2 ⟨hnI, hpn⟩⟩)
  let C : ℝ := (2 : ℝ) ^ K.primesBelow.card
  filter_upwards [(Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (C / (ε / 2))] with N hN
  change C / (ε / 2) ≤ Real.sqrt N at hN
  have hBd : C * Real.sqrt N ≤ (ε / 2) * N := by
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ (half_pos hε)).1 hN) (Real.sqrt_nonneg N)
    rwa [mul_comm (Real.sqrt N) (ε / 2), mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg _)] at h
  have hSm : ((Nat.smoothNumbersUpTo N K).card : ℝ) ≤ C * Real.sqrt N :=
    (by dsimp [C]; exact_mod_cast Nat.smoothNumbersUpTo_card_le N K : _ ≤ C * (N.sqrt : ℝ)).trans
      (mul_le_mul_of_nonneg_left Real.nat_sqrt_le_real_sqrt (by positivity))
  have hTC : (((tail N).biUnion (mult N)).card : ℝ) ≤ (N : ℝ) * (ε / 2) := calc
    _ ≤ ∑ p ∈ tail N, ((mult N p).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ p ∈ tail N, (N : ℝ) * (1 / p) := sum_le_sum fun p _ ↦ by
      have hI : Finset.Icc 1 N = Finset.Ioc 0 N := by ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
      simp only [mult, hI, Nat.Ioc_filter_dvd_card_eq_div, mul_one_div]; exact Nat.cast_div_le
    _ = N * ∑ p ∈ tail N, 1 / (p : ℝ) := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hTail N) (Nat.cast_nonneg _)
  have h1 : (((Finset.Icc 1 N).filter (HasPrimeFactorsIn P)).card : ℝ) ≤
      ((Nat.smoothNumbersUpTo N K).card : ℝ) + ((tail N).biUnion (mult N)).card := by
    exact_mod_cast (Finset.card_le_card (hCov N)).trans (Finset.card_union_le _ _)
  linarith

private lemma irrational_recip {D : ℕ → ℕ} (hD : ∀ i, 0 < D i) (hdiv : ∀ i j, i ≤ j → D i ∣ D j)
    (hsum : Summable fun i ↦ (1 : ℝ) / D i)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ m : ℕ, (∑' k : ℕ, (D m : ℝ) / D (m + k + 1)) < ε) :
    Irrational (∑' i : ℕ, (1 : ℝ) / D i) := by
  rintro ⟨q, hq⟩
  have hden : (0 : ℝ) < q.den := Nat.cast_pos.2 q.pos
  obtain ⟨m, hm⟩ := hsmall (1 / q.den) (one_div_pos.2 hden)
  let f (i : ℕ) : ℝ := 1 / D i
  let A : ℕ := ∑ i ∈ range (m + 1), D m / D i
  let tail : ℝ := ∑' k : ℕ, (D m : ℝ) / D (m + k + 1)
  have hft : Summable fun k ↦ f (k + (m + 1)) := (summable_nat_add_iff (k := m + 1)).2 hsum
  have hst : (D m : ℝ) * ∑' k, f (k + (m + 1)) = tail := by
    rw [← hft.tsum_mul_left]; exact tsum_congr fun k ↦ by rw [show k + (m + 1) = m + k + 1 by omega]; exact mul_one_div _ _
  have htp : 0 < tail := hst ▸ mul_pos (Nat.cast_pos.2 (hD m))
    (hft.tsum_pos (fun _ ↦ by positivity) 0 (one_div_pos.2 (Nat.cast_pos.2 (hD _))))
  have hpre : (D m : ℝ) * ∑ i ∈ range (m + 1), f i = A := by
    rw [mul_sum, Nat.cast_sum]
    exact sum_congr rfl fun i hi ↦ by
      rw [Nat.cast_div (hdiv i m (Nat.le_of_lt_succ (mem_range.1 hi))) (Nat.cast_ne_zero.2 (hD i).ne')]; exact mul_one_div _ _
  have hsp : (D m : ℝ) * ∑' i, f i = A + tail := by rw [← hsum.sum_add_tsum_nat_add (m + 1), mul_add, hpre, hst]
  have hrat : (q.den : ℝ) * ∑' i, f i = q.num := by
    change (q.den : ℝ) * ∑' i : ℕ, (1 : ℝ) / D i = q.num; rw [← hq, Rat.cast_def, mul_comm, div_mul_cancel₀ _ hden.ne']
  let z : ℤ := (D m : ℤ) * q.num - (A : ℤ) * q.den
  have hz : (z : ℝ) = q.den * tail := by dsimp [z]; push_cast; linear_combination (q.den : ℝ) * hsp - (D m : ℝ) * hrat
  have h1 : 0 < z := by exact_mod_cast (hz ▸ mul_pos hden htp : (0 : ℝ) < z)
  have h2 : z < 1 := by
    have h := mul_lt_mul_of_pos_left hm hden; rw [mul_one_div, div_self hden.ne'] at h
    exact_mod_cast (hz.symm ▸ h : (z : ℝ) < 1)
  omega

theorem OMA.solution : type_of% @Erdos269.erdos_269.variants.infinite := by
  intro P hP hinf
  have hbig (M : ℕ) : ∃ p ∈ P, M < p := by by_contra! h; exact hinf ((finite_Iic M).subset h)
  obtain ⟨r, hrP⟩ := hinf.nonempty; obtain ⟨s, hsP, hrs⟩ := hbig r
  have hr := hP r hrP; have hs := hP s hsP
  have hsm_inf : (ofPred (HasPrimeFactorsIn P)).Infinite :=
    (infinite_range_of_injective (pow_right_strictMono₀ hr.one_lt).injective).mono (by rintro _ ⟨k, rfl⟩; exact pp_smooth hr hrP k)
  have ha : StrictMono (a P) := Nat.nth_strictMono hsm_inf
  have hamem (n : ℕ) := Nat.nth_mem_of_infinite hsm_inf n
  have hap (j : ℕ) : 0 < a P j := (hamem j).1
  have hac (n : ℕ) (hn : HasPrimeFactorsIn P n) : ∃ j, a P j = n := Nat.subset_range_nth hn
  let D := partialLcm P; let C : ℝ := (r : ℝ) * s
  have hC : 0 ≤ C := by positivity
  have hDp (n : ℕ) : 0 < D n := Nat.pos_of_ne_zero (lcm_ne_zero_iff.2 fun i _ ↦ (hap i).ne')
  have cut {p m j : ℕ} (hpP : p ∈ P) (hsp : s < p) (hm : a P m = p) (hmj : m ≤ j) :=
    cut_ratios ha hap hac hr hs (hP p hpP) hrP hsP hrs.ne (hrs.trans hsp) hsp hm hmj
  obtain ⟨p₀, hp₀P, hsp₀⟩ := hbig s
  obtain ⟨m₀, hm₀⟩ := hac _ (by simpa using pp_smooth (hP p₀ hp₀P) hp₀P 1)
  have hsum : Summable fun j : ℕ ↦ 1 / (D j : ℝ) := by
    have hmaj := ((inv_sq_tail ha (hm₀ ▸ (hP p₀ hp₀P).two_le)).1).mul_left (C * p₀)
    have h1 : Summable fun k : ℕ ↦ (D m₀ : ℝ) / D (m₀ + k + 1) :=
      hmaj.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ by
        simpa only [D, C, mul_one_div] using (cut hp₀P hsp₀ hm₀ (Nat.le_add_right m₀ k)).1
    exact (summable_nat_add_iff (m₀ + 1)).1 ((h1.div_const (D m₀ : ℝ)).congr fun k ↦ by
      rw [show m₀ + k + 1 = k + (m₀ + 1) by omega]; have : (0 : ℝ) < D m₀ := by exact_mod_cast hDp m₀
      field_simp [this.ne'])
  refine irrational_recip hDp (fun i j hij ↦ lcm_dvd fun k hk ↦ dvd_lcm (range_mono hij hk)) hsum fun ε hε ↦ ?_
  have hhalf : 0 < ε / 2 := half_pos hε
  by_cases hconv : Summable fun p : ℕ ↦ if p ∈ P then 1 / (p : ℝ) else 0
  · obtain ⟨T, hT⟩ := exists_nat_gt (2 * C / (ε / 2) + 2)
    have hTr : 0 < (T : ℝ) := by linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC) hhalf.le]
    have hTpos : 0 < T := by exact_mod_cast hTr
    have hfin : 2 * C / T < ε / 2 := (div_lt_iff₀ hTr).2 (by linarith [(div_lt_iff₀ hhalf).1 (by linarith : 2 * C / (ε / 2) < T)])
    obtain ⟨B, hB⟩ := eventually_atTop.1 (smooth_count hconv (show 0 < ε / (2 * T) by positivity))
    obtain ⟨p, hpP, hpB⟩ := hbig (max B s)
    have hsp : s < p := (le_max_right _ _).trans_lt hpB
    have hpr : 0 < (p : ℝ) := by exact_mod_cast (hP p hpP).pos
    obtain ⟨m, hm⟩ := hac _ (by simpa using pp_smooth (hP p hpP) hpP 1)
    have hpT : p ≤ T * p := by simpa using Nat.mul_le_mul_right p (show 1 ≤ T by omega)
    have hEx : ∃ j, T * p ≤ a P j := ⟨T * p, (Nat.le_add_right _ _).trans (by simpa using ha.add_le_nat (T * p) 0)⟩
    let l := Nat.find hEx; have hl : T * p ≤ a P l := Nat.find_spec hEx
    have hml : m ≤ l := ha.le_iff_le.1 (hm.symm ▸ hpT.trans hl)
    have hl2 : 2 ≤ a P l := (hP p hpP).two_le.trans (hpT.trans hl)
    have hcnt : l - m ≤ ((Finset.Icc 1 (T * p)).filter (HasPrimeFactorsIn P)).card := by
      rw [← Nat.card_Ico]
      exact card_le_card_of_injOn (a P) (fun j hj ↦ mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hap j, (lt_of_not_ge (Nat.find_min hEx (Finset.mem_Ico.1 hj).2)).le⟩, hamem j⟩) ha.injective.injOn
    have hcntR : ((l - m : ℕ) : ℝ) ≤ ε / (2 * T) * (T * p) := by
      have hh := hB (T * p) ((le_max_left _ _).trans (hpB.le.trans hpT)); rw [Nat.cast_mul] at hh; exact (Nat.cast_le.2 hcnt).trans hh
    have hhead : ((l - m : ℕ) : ℝ) * (1 / p) ≤ ε / 2 := (mul_le_mul_of_nonneg_right hcntR (by positivity)).trans_eq (by field_simp)
    have hlR : (T : ℝ) * p ≤ a P l := by exact_mod_cast hl
    have hl2R : (2 : ℝ) ≤ a P l := by exact_mod_cast hl2
    have hlpos : 0 < (a P l : ℝ) - 1 := by linarith
    have htail : C * p * (1 / ((a P l : ℝ) - 1)) ≤ 2 * C / T := by
      calc _ = C * (p / ((a P l : ℝ) - 1)) := by ring
        _ ≤ C * (2 / T) := mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hlpos hTr).2 (by linarith [mul_comm (p : ℝ) T])) hC
        _ = _ := by ring
    exact ⟨m, (tail_bound (A := 1 / p) (C := C * p) hsum ha hml hl2 (by positivity) (fun j hj _ ↦ (cut hpP hsp hm hj).2.1)
      (fun j hj ↦ by simpa only [C, D, mul_one_div] using (cut hpP hsp hm (hml.trans hj)).1)).trans_lt (by linarith)⟩
  · obtain ⟨B, hB⟩ := exists_nat_gt (C / (ε / 2) + 1)
    obtain ⟨p, hpP, q, hqP, hpB, hpq, hclose⟩ := close_primes hP hinf hconv hhalf (max B (s + 1))
    have hsp : s < p := (le_max_right _ _).trans hpB
    have hpr : 0 < (p : ℝ) := by exact_mod_cast (hP p hpP).pos
    have hqr : 0 < (q : ℝ) := by exact_mod_cast (hP q hqP).pos
    have hBq : (B : ℝ) < q := by exact_mod_cast ((le_max_left _ _).trans hpB).trans_lt hpq
    obtain ⟨m, hm⟩ := hac _ (by simpa using pp_smooth (hP p hpP) hpP 1)
    obtain ⟨l, hl⟩ := hac _ (by simpa using pp_smooth (hP q hqP) hqP 1)
    have hml : m ≤ l := ha.le_iff_le.1 (by rw [hm, hl]; exact hpq.le)
    have hcard : (l - m : ℕ) + p ≤ q := by have h := ha.add_le_nat (l - m) m; rwa [Nat.sub_add_cancel hml, hm, hl] at h
    have hhead : ((l - m : ℕ) : ℝ) * (1 / p) < ε / 2 := by
      rw [mul_one_div, div_lt_iff₀ hpr]; nlinarith [hclose, (by exact_mod_cast hcard : ((l - m : ℕ) : ℝ) + p ≤ q)]
    have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast (hP q hqP).two_le
    have hqr1 : 0 < (q : ℝ) - 1 := by linarith
    have hfin : C / ((q : ℝ) - 1) < ε / 2 := (div_lt_iff₀ hqr1).2 (by linarith [(div_lt_iff₀ hhalf).1 (by linarith : C / (ε / 2) < q - 1)])
    have hCt : C * p / q ≤ C := (div_le_iff₀ hqr).2 (mul_le_mul_of_nonneg_left (Nat.cast_le.2 hpq.le) hC)
    have htail : C * p / q * (1 / ((a P l : ℝ) - 1)) ≤ C / ((q : ℝ) - 1) := by
      rw [hl]; simpa only [mul_one_div] using mul_le_mul_of_nonneg_right hCt (one_div_nonneg.2 hqr1.le)
    exact ⟨m, (tail_bound (A := 1 / p) (C := C * p / q) hsum ha hml (hl ▸ (hP q hqP).two_le) (by positivity) (fun j hj _ ↦ (cut hpP hsp hm hj).2.1)
      (fun j hj ↦ by simpa only [C, D, mul_one_div, div_div] using
        (cut hpP hsp hm (hml.trans hj)).2.2 q (hP q hqP) hqP hpq (hl ▸ ha.monotone hj))).trans_lt (by linarith)⟩
