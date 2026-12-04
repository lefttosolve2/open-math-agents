/-
Erdős Problem #677 — High-m Wall 2 Hall Deficiency & Unbalanced Component Trichotomy Reduction
Author: Ethan Cheung (@Ethan-prog-netizen)
-/
import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2
import Mathlib

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2_H2_R3


-- Credit: Ethan Cheung (@Ethan-prog-netizen)
-- Target pin: FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1

/-!
Erdos Problem 677: Wall 2 -- Erdos-Selfridge Smooth Subset Bound,
One-Sided Bipartite k-Rough Divisibility, Hall Deficiency Bounds,
and the Unbalanced Component Theorem.

Completely elementary, self-contained, pure-`ℕ` formalization in Lean 4.33.1:

1. Erdos-Selfridge Smooth Subset Bound:
   - `erdos_selfridge_smooth_subset_dvd`, `erdos_selfridge_smooth_subset_bound`:
     for any `T ⊆ Ioc s (s + k)` (`1 ≤ k`), there exists `S ⊆ T` with
     `S.card ≤ primePi k` such that `∏ x ∈ T \ S, smoothPart k x ≤ (k - 1)!`.
2. One-Sided Rough-Part Divisibility on Bipartite `k`-Rough GCD Graphs:
   - `nbhdInI`, `nbhdInJ`
   - `one_sided_rough_prod_dvd_J`, `one_sided_rough_prod_dvd_I`
   - `component_rough_prod_eq`, `component_smooth_balance`
3. Hall Deficiency and Neighborhood Lower Bounds:
   - `one_sided_J_pow_bound`, `hall_deficiency_J_bound`, `hall_neighborhood_lower_bound`
   - `hall_deficiency_I_bound`, `hall_deficiency_I_ratio_bound`
4. Unbalanced Component Theorem (all three regimes for any closed component `(I, J)`):
   - `unbalanced_component_J_bound`
   - `unbalanced_component_I_bound`
   - `small_imbalance_smooth_lower_bound`, `small_imbalance_smooth_lower_bound_simple`,
     `small_imbalance_I_smooth_lower_bound`
   - `unbalanced_component_trichotomy`
-/

namespace Erdos677Wall2UnbalancedAndHall

open Finset Nat

-- =============================================================================
-- SECTION 1: CORE DEFINITIONS AND INTERVAL / VALUATION HELPERS
-- =============================================================================

/-- `k`-smooth part of `x`: product of prime powers `p ^ v_p(x)` with `p ≤ k`. -/
private def smoothPart (k x : ℕ) : ℕ :=
  ∏ p ∈ x.primeFactors.filter (fun p => p ≤ k), p ^ x.factorization p

/-- `k`-rough part of `x`: product of prime powers `p ^ v_p(x)` with `k < p`. -/
private def roughPart (k x : ℕ) : ℕ :=
  ∏ p ∈ x.primeFactors.filter (fun p => k < p), p ^ x.factorization p

/-- Entry `(x, y)` of the bipartite `k`-rough GCD matrix. -/
private def gcdEntry (k x y : ℕ) : ℕ := Nat.gcd (roughPart k x) (roughPart k y)

/-- Number of primes `p ≤ k`. -/
private def primePi (k : ℕ) : ℕ := ((Ioc 0 k).filter Nat.Prime).card

/-- Neighborhood of `J0 ⊆ Ioc m (m + k)` in `Ioc n (n + k)` under the `k`-rough GCD graph. -/
private def nbhdInI (n k : ℕ) (J0 : Finset ℕ) : Finset ℕ :=
  (Ioc n (n + k)).filter (fun y => ∃ x ∈ J0, 1 < gcdEntry k x y)

/-- Neighborhood of `I0 ⊆ Ioc n (n + k)` in `Ioc m (m + k)` under the `k`-rough GCD graph. -/
private def nbhdInJ (m k : ℕ) (I0 : Finset ℕ) : Finset ℕ :=
  (Ioc m (m + k)).filter (fun x => ∃ y ∈ I0, 1 < gcdEntry k x y)

private def B (k s : ℕ) : ℕ := ∏ i ∈ Ioc s (s + k), i
private def Q (k s : ℕ) : ℕ := B k s / Finset.lcmInterval s k
private def pCnt (s k q : ℕ) : ℕ := ((Ioc s (s + k)).filter (fun x => q ∣ x)).card

private lemma mem_Ioc_pos {s k x : ℕ} (hx : x ∈ Ioc s (s + k)) : 0 < x := by
  simp only [mem_Ioc] at hx; omega

private lemma B_pos (k s : ℕ) : 0 < B k s := prod_pos fun _ hx => mem_Ioc_pos hx

private lemma lcm_pos (s k : ℕ) : 0 < Finset.lcmInterval s k := by
  unfold Finset.lcmInterval
  refine pos_of_ne_zero fun h0 => ?_
  rw [Finset.lcm_eq_zero_iff] at h0
  rcases h0 with ⟨a, ha, ha0⟩
  have := mem_Ioc_pos ha; dsimp at ha0; omega

private lemma B_zero (s : ℕ) : B 0 s = 1 := by
  unfold B
  have h : Ioc s (s + 0) = ∅ := by
    ext x; simp only [mem_Ioc, Finset.notMem_empty, iff_false]; omega
  rw [h, prod_empty]

private lemma B_succ (k s : ℕ) : B (k + 1) s = (s + k + 1) * B k s := by
  unfold B
  have h : Ioc s (s + (k + 1)) = insert (s + k + 1) (Ioc s (s + k)) := by
    ext x; simp only [mem_Ioc, mem_insert]; omega
  rw [h, prod_insert (by simp only [mem_Ioc]; omega)]

private lemma fac_mul_choose_eq_B (k s : ℕ) : k.factorial * choose (s + k) k = B k s := by
  induction k with
  | zero => rw [B_zero]; simp
  | succ k ih =>
    rw [B_succ, ← ih, factorial_succ, show s + (k + 1) = s + k + 1 by omega]
    have hch := Nat.add_one_mul_choose_eq (s + k) k
    calc
      (k + 1) * k.factorial * choose (s + k + 1) (k + 1)
          = k.factorial * (choose (s + k + 1) (k + 1) * (k + 1)) := by ring
      _ = (s + k + 1) * (k.factorial * choose (s + k) k) := by rw [← hch]; ring

private lemma B_zero_right (k : ℕ) : B k 0 = k.factorial := by
  simpa using (fac_mul_choose_eq_B k 0).symm

private lemma lcm_dvd_B (k s : ℕ) : Finset.lcmInterval s k ∣ B k s :=
  lcm_dvd fun _ ha => dvd_prod_of_mem id ha

private lemma Q_mul_lcm (k s : ℕ) : Q k s * Finset.lcmInterval s k = B k s :=
  Nat.div_mul_cancel (lcm_dvd_B k s)

private lemma Q_pos (k s : ℕ) : 0 < Q k s := by
  have h := Q_mul_lcm k s
  have := B_pos k s
  exact pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at h; omega

private lemma lt_ppow {n p : ℕ} (hp : p.Prime) : n < p ^ (n + 2) :=
  lt_of_lt_of_le (lt_of_le_of_lt (by omega : n ≤ n + 2) Nat.lt_two_pow_self)
    (Nat.pow_le_pow_left hp.two_le (n + 2))

private lemma fac_lcm (s k p : ℕ) :
    (Finset.lcmInterval s k).factorization p =
      (Ioc s (s + k)).sup (fun a => a.factorization p) :=
  factorization_lcm (fun _ ha => Nat.ne_of_gt (mem_Ioc_pos ha)) p

private lemma lcm_ach {s k p : ℕ} (hk : 1 ≤ k) :
    ∃ a ∈ Ioc s (s + k), a.factorization p = (Finset.lcmInterval s k).factorization p := by
  obtain ⟨a, ha, hs⟩ := exists_mem_eq_sup (Ioc s (s + k))
    ⟨s + 1, mem_Ioc.mpr ⟨by omega, by omega⟩⟩ (fun a => a.factorization p)
  exact ⟨a, ha, by rw [← hs, fac_lcm]⟩

private lemma fac_B (k s p : ℕ) :
    (B k s).factorization p = ∑ a ∈ Ioc s (s + k), a.factorization p := by
  unfold B
  have h := factorization_prod (S := Ioc s (s + k)) (g := id)
    (fun _ ha => Nat.ne_of_gt (mem_Ioc_pos (s := s) (k := k) ha))
  simpa [Finsupp.finsetSum_apply] using congrArg (fun f => f p) h

private lemma fac_ind {a p U : ℕ} (hp : p.Prime) (ha : 0 < a) (hU : a < p ^ U) :
    a.factorization p = ∑ r ∈ Ico 1 U, if p ^ r ∣ a then 1 else 0 := by
  have ha0 := Nat.ne_of_gt ha
  have hle : a.factorization p < U := (Nat.pow_lt_pow_iff_right hp.one_lt).mp
    (lt_of_le_of_lt (Nat.le_of_dvd ha ((hp.pow_dvd_iff_le_factorization ha0).mpr le_rfl)) hU)
  have hf : (Ico 1 U).filter (fun r => p ^ r ∣ a) = Ico 1 (a.factorization p + 1) := by
    ext r; simp only [mem_filter, mem_Ico, hp.pow_dvd_iff_le_factorization ha0]; omega
  rw [sum_boole, hf, Nat.card_Ico, Nat.cast_id]; omega

private lemma fac_B_sum {k s p U : ℕ} (hp : p.Prime)
    (hU : ∀ a ∈ Ioc s (s + k), a < p ^ U) :
    (B k s).factorization p = ∑ r ∈ Ico 1 U, pCnt s k (p ^ r) := by
  rw [fac_B k s p, sum_congr rfl fun a ha => fac_ind hp (mem_Ioc_pos ha) (hU a ha), sum_comm]
  exact sum_congr rfl fun _ _ => by simp [pCnt, sum_boole]

private lemma pCnt_eq (s k q : ℕ) : pCnt s k q = (s + k) / q - s / q := by
  have hsp : Ioc 0 (s + k) = Ioc 0 s ∪ Ioc s (s + k) := by
    ext x; simp only [mem_Ioc, mem_union]; omega
  have hdj : Disjoint (Ioc 0 s) (Ioc s (s + k)) := by
    rw [disjoint_left]; intro x h1 h2; simp only [mem_Ioc] at h1 h2; omega
  have hc : ((Ioc 0 (s + k)).filter (fun x => q ∣ x)).card =
      ((Ioc 0 s).filter (fun x => q ∣ x)).card +
      ((Ioc s (s + k)).filter (fun x => q ∣ x)).card := by
    rw [← card_union_of_disjoint (hdj.mono (filter_subset _ _) (filter_subset _ _))]
    congr 1; ext x; simp only [mem_filter, mem_union, hsp]; tauto
  have h1 : ((Ioc 0 (s + k)).filter (fun x => q ∣ x)).card = (s + k) / q :=
    Ioc_filter_dvd_card_eq_div (s + k) q
  have h2 : ((Ioc 0 s).filter (fun x => q ∣ x)).card = s / q :=
    Ioc_filter_dvd_card_eq_div s q
  unfold pCnt; omega

private lemma pCnt_bnds {s k q : ℕ} (hk : 1 ≤ k) (hq : 0 < q) :
    k / q ≤ pCnt s k q ∧ pCnt s k q - 1 ≤ (k - 1) / q := by
  rw [pCnt_eq]
  have := div_add_mod s q
  have := div_add_mod k q
  have := div_add_mod (s + k) q
  have := div_add_mod (k - 1) q
  have := mod_lt s hq
  have := mod_lt k hq
  have := mod_lt (s + k) hq
  have := mod_lt (k - 1) hq
  have := Nat.div_le_div_right (c := q) (Nat.le_add_right s k)
  exact ⟨by
    have : s / q + k / q ≤ (s + k) / q := by
      by_contra hlt
      have h1 : q * ((s + k) / q + 1) ≤ q * (s / q + k / q) := Nat.mul_le_mul_left q (by omega)
      rw [mul_add, mul_one, mul_add] at h1; omega
    omega,
         by
    have hbound : (s + k) / q ≤ s / q + (k - 1) / q + 1 := by
      by_contra hlt
      have h1 : q * (s / q) + q * ((k - 1) / q) + q + q ≤ q * ((s + k) / q) := by
        calc q * (s / q) + q * ((k - 1) / q) + q + q = q * (s / q + (k - 1) / q + 2) := by ring
          _ ≤ q * ((s + k) / q) := Nat.mul_le_mul_left q (by omega)
      have hdm1 := div_add_mod s q
      have hdm2 := div_add_mod (k - 1) q
      have hdm3 : q * ((s + k) / q) ≤ s + k := Nat.mul_div_le (s + k) q
      have hm1 := mod_lt s hq
      have hm2 := mod_lt (k - 1) hq
      have hk1 : k - 1 + 1 = k := by omega
      omega
    exact Nat.sub_le_of_le_add (Nat.sub_le_of_le_add (by linarith : (s + k) / q ≤ (k - 1) / q + 1 + s / q))⟩

private lemma fac_fac_sum {A p U : ℕ} (hp : p.Prime) (hU : A < p ^ U) :
    A.factorial.factorization p = ∑ r ∈ Ico 1 U, A / p ^ r := by
  rw [← B_zero_right A, fac_B_sum hp (fun a ha => lt_of_le_of_lt (by have := (mem_Ioc.mp ha).2; omega) hU)]
  exact sum_congr rfl fun _ _ => by rw [pCnt_eq]; simp

private lemma fac_Q_sum {k s p U : ℕ} (hk : 1 ≤ k) (hp : p.Prime)
    (hU : ∀ a ∈ Ioc s (s + k), a < p ^ U) :
    (Q k s).factorization p = ∑ r ∈ Ico 1 U, (pCnt s k (p ^ r) - 1) := by
  have hmul : (Q k s).factorization p + (Finset.lcmInterval s k).factorization p =
      (B k s).factorization p := by
    have h1 := congrArg (fun x => x.factorization p) (Q_mul_lcm k s)
    rw [Nat.factorization_mul (Nat.ne_of_gt (Q_pos k s)) (Nat.ne_of_gt (lcm_pos s k))] at h1
    simpa [Finsupp.add_apply] using h1
  rw [fac_B_sum hp hU] at hmul
  set v := (Finset.lcmInterval s k).factorization p
  obtain ⟨a0, ha0_m, ha0_f⟩ := lcm_ach (s := s) (k := k) (p := p) hk
  have hv_lt : v < U := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (lt_of_le_of_lt
    (Nat.le_of_dvd (mem_Ioc_pos ha0_m) (by
      dsimp [v]; rw [← ha0_f]
      exact (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (mem_Ioc_pos ha0_m))).mpr le_rfl))
    (hU a0 ha0_m))
  have ht : ∀ r ∈ Ico 1 U,
      pCnt s k (p ^ r) = (pCnt s k (p ^ r) - 1) + (if r ≤ v then 1 else 0) := by
    intro r _
    by_cases hrv : r ≤ v
    · rw [if_pos hrv]
      have hd := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (mem_Ioc_pos ha0_m))).mpr
        (by omega : r ≤ a0.factorization p)
      have h1 : 1 ≤ pCnt s k (p ^ r) := card_pos.mpr ⟨a0, mem_filter.mpr ⟨ha0_m, hd⟩⟩
      omega
    · rw [if_neg hrv]
      have h0 : pCnt s k (p ^ r) = 0 := by
        unfold pCnt; rw [Finset.card_eq_zero, filter_eq_empty_iff]; intro a ha hd
        have := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (mem_Ioc_pos ha))).mp hd
        have : a.factorization p ≤ v := by
          dsimp [v]; rw [fac_lcm]; exact le_sup (f := fun x => x.factorization p) ha
        omega
      omega
  have hs : ∑ r ∈ Ico 1 U, pCnt s k (p ^ r) =
      (∑ r ∈ Ico 1 U, (pCnt s k (p ^ r) - 1)) + ∑ r ∈ Ico 1 U, (if r ≤ v then 1 else 0) := by
    rw [← sum_add_distrib]; exact sum_congr rfl ht
  have hf : (Ico 1 U).filter (fun r => r ≤ v) = Ico 1 (v + 1) := by
    ext r; simp only [mem_filter, mem_Ico]; omega
  have hc : ∑ r ∈ Ico 1 U, (if r ≤ v then 1 else 0) = v := by
    rw [sum_boole, hf, Nat.card_Ico, Nat.cast_id]; omega
  rw [hs, hc] at hmul; omega

private lemma Q_dvd_fac {k s : ℕ} (hk : 1 ≤ k) : Q k s ∣ (k - 1).factorial := by
  refine (factorization_le_iff_dvd (Nat.ne_of_gt (Q_pos k s))
    (factorial_ne_zero (k - 1))).1 fun p => ?_
  by_cases hp : p.Prime
  · have hU := lt_ppow (n := s + k) hp
    rw [fac_Q_sum hk hp (fun a ha => lt_of_le_of_lt (by have := (mem_Ioc.mp ha).2; omega) hU),
        fac_fac_sum hp (lt_of_le_of_lt (by omega) hU)]
    exact sum_le_sum fun r _ => (pCnt_bnds (s := s) hk (Nat.pow_pos hp.pos)).2
  · simp [factorization_eq_zero_of_not_prime _ hp]

private lemma smoothPart_pos (k x : ℕ) : 0 < smoothPart k x :=
  prod_pos fun p hp => Nat.pow_pos (prime_of_mem_primeFactors (mem_filter.mp hp).1).pos

private lemma roughPart_pos (k x : ℕ) : 0 < roughPart k x :=
  prod_pos fun p hp => Nat.pow_pos (prime_of_mem_primeFactors (mem_filter.mp hp).1).pos

private lemma gcdEntry_pos (k x y : ℕ) : 0 < gcdEntry k x y :=
  Nat.gcd_pos_of_pos_left _ (roughPart_pos k x)

private lemma smoothPart_mul_roughPart (k : ℕ) {x : ℕ} (hx : 0 < x) :
    smoothPart k x * roughPart k x = x := by
  unfold smoothPart roughPart
  set S := x.primeFactors.filter (fun p => p ≤ k)
  set L := x.primeFactors.filter (fun p => k < p)
  have hdj : Disjoint S L := by
    rw [disjoint_left]; intro p h1 h2; simp only [S, L, mem_filter] at h1 h2; omega
  have hu : S ∪ L = x.primeFactors := by
    ext p; simp only [S, L, mem_union, mem_filter]; constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; by_cases hle : p ≤ k; exact Or.inl ⟨h, hle⟩; exact Or.inr ⟨h, by omega⟩
  rw [← prod_union hdj, hu]
  exact factorization_prod_pow_eq_self (Nat.ne_of_gt hx)

private lemma roughPart_dvd (k : ℕ) {x : ℕ} (hx : 0 < x) : roughPart k x ∣ x :=
  ⟨smoothPart k x, by rw [mul_comm, smoothPart_mul_roughPart k hx]⟩

private lemma roughPart_le (k : ℕ) {x : ℕ} (hx : 0 < x) : roughPart k x ≤ x :=
  Nat.le_of_dvd hx (roughPart_dvd k hx)

private lemma prod_prime_pow_fac {S : Finset ℕ} {f : ℕ → ℕ}
    (hS : ∀ q ∈ S, q.Prime) (r : ℕ) :
    (∏ q ∈ S, q ^ f q).factorization r = if r ∈ S then f r else 0 := by
  have hne : ∀ q ∈ S, q ^ f q ≠ 0 := fun q hq => pow_ne_zero (f q) (hS q hq).ne_zero
  have h1 := congrArg (fun g => g r) (factorization_prod hne)
  simp only [Finsupp.finsetSum_apply] at h1
  rw [h1]
  have hterm : ∀ q ∈ S, (q ^ f q).factorization r = if q = r then f q else 0 := by
    intro q hq
    have hqp : q.Prime := hS q hq
    rw [Nat.factorization_pow, Finsupp.smul_apply]
    by_cases hqr : q = r
    · subst hqr; rw [if_pos rfl, hqp.factorization_self]; exact nsmul_one _
    · rw [if_neg hqr]
      have h0 : q.factorization r = 0 := by
        by_cases hr : r.Prime
        · refine factorization_eq_zero_of_not_dvd fun hd => ?_
          rcases hqp.eq_one_or_self_of_dvd r hd with rfl | rfl
          · exact hr.ne_one rfl
          · exact hqr rfl
        · exact factorization_eq_zero_of_not_prime q hr
      rw [h0, smul_zero]
  rw [sum_congr rfl hterm]
  by_cases hr : r ∈ S
  · rw [if_pos hr]
    rw [Finset.sum_eq_single r]
    · simp
    · intro q _ hqr; rw [if_neg hqr]
    · intro hnr; exact absurd hr hnr
  · rw [if_neg hr]
    refine Finset.sum_eq_zero fun q hq => ?_
    rw [if_neg (fun hqr => hr (by subst hqr; exact hq))]

private lemma fac_smoothPart {k x r : ℕ} (hx : 0 < x) :
    (smoothPart k x).factorization r = if r ≤ k then x.factorization r else 0 := by
  unfold smoothPart
  rw [prod_prime_pow_fac (fun q hq => prime_of_mem_primeFactors (mem_filter.mp hq).1) r]
  by_cases hrk : r ≤ k
  · rw [if_pos hrk]
    by_cases hr : r ∈ x.primeFactors
    · rw [if_pos (mem_filter.mpr ⟨hr, hrk⟩)]
    · rw [if_neg (fun hm => hr (mem_filter.mp hm).1)]
      by_cases hrp : r.Prime
      · have hnd : ¬ (r ∣ x) := fun hd =>
          hr (mem_primeFactors.mpr ⟨hrp, hd, Nat.ne_of_gt hx⟩)
        exact (factorization_eq_zero_of_not_dvd hnd).symm
      · exact (factorization_eq_zero_of_not_prime x hrp).symm
  · simp [hrk]

private lemma fac_roughPart {k x r : ℕ} (hx : 0 < x) :
    (roughPart k x).factorization r = if k < r then x.factorization r else 0 := by
  unfold roughPart
  rw [prod_prime_pow_fac (fun q hq => prime_of_mem_primeFactors (mem_filter.mp hq).1) r]
  by_cases hkr : k < r
  · rw [if_pos hkr]
    by_cases hr : r ∈ x.primeFactors
    · rw [if_pos (mem_filter.mpr ⟨hr, hkr⟩)]
    · rw [if_neg (fun hm => hr (mem_filter.mp hm).1)]
      by_cases hrp : r.Prime
      · have hnd : ¬ (r ∣ x) := fun hd =>
          hr (mem_primeFactors.mpr ⟨hrp, hd, Nat.ne_of_gt hx⟩)
        exact (factorization_eq_zero_of_not_dvd hnd).symm
      · exact (factorization_eq_zero_of_not_prime x hrp).symm
  · rw [if_neg hkr, if_neg (fun hm => hkr (mem_filter.mp hm).2)]

private lemma fac_gcd {a b r : ℕ} (ha : 0 < a) (hb : 0 < b) (hr : r.Prime) :
    (Nat.gcd a b).factorization r = min (a.factorization r) (b.factorization r) := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  apply le_antisymm
  · refine le_min ?_ ?_
    · exact (hr.pow_dvd_iff_le_factorization (Nat.ne_of_gt ha)).mp
        (dvd_trans ((hr.pow_dvd_iff_le_factorization (Nat.ne_of_gt hg)).mpr le_rfl)
          (Nat.gcd_dvd_left a b))
    · exact (hr.pow_dvd_iff_le_factorization (Nat.ne_of_gt hb)).mp
        (dvd_trans ((hr.pow_dvd_iff_le_factorization (Nat.ne_of_gt hg)).mpr le_rfl)
          (Nat.gcd_dvd_right a b))
  · refine (hr.pow_dvd_iff_le_factorization (Nat.ne_of_gt hg)).mp (Nat.dvd_gcd ?_ ?_)
    · exact (hr.pow_dvd_iff_le_factorization (Nat.ne_of_gt ha)).mpr (min_le_left _ _)
    · exact (hr.pow_dvd_iff_le_factorization (Nat.ne_of_gt hb)).mpr (min_le_right _ _)

private lemma eq_of_fac_eq {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ r : ℕ, r.Prime → a.factorization r = b.factorization r) : a = b := by
  apply Nat.dvd_antisymm
  · refine (factorization_le_iff_dvd (Nat.ne_of_gt ha) (Nat.ne_of_gt hb)).1 fun r => ?_
    by_cases hr : r.Prime
    · rw [h r hr]
    · simp [factorization_eq_zero_of_not_prime _ hr]
  · refine (factorization_le_iff_dvd (Nat.ne_of_gt hb) (Nat.ne_of_gt ha)).1 fun r => ?_
    by_cases hr : r.Prime
    · rw [h r hr]
    · simp [factorization_eq_zero_of_not_prime _ hr]

private lemma unique_mult_gt {s k r x y : ℕ} (hkr : k < r)
    (hx : x ∈ Ioc s (s + k)) (hy : y ∈ Ioc s (s + k))
    (hdx : r ∣ x) (hdy : r ∣ y) : x = y := by
  have hxb := mem_Ioc.mp hx
  have hyb := mem_Ioc.mp hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle := Nat.le_of_dvd (by omega) (Nat.dvd_sub hdy hdx)
    omega
  · have hle := Nat.le_of_dvd (by omega) (Nat.dvd_sub hdx hdy)
    omega

private lemma fac_lcm_eq_of_pos_gt {s k r x : ℕ} (hk : 1 ≤ k) (hr : r.Prime) (hkr : k < r)
    (hx : x ∈ Ioc s (s + k)) (hpos : 0 < x.factorization r) :
    (Finset.lcmInterval s k).factorization r = x.factorization r := by
  obtain ⟨a0, ha0_m, ha0_f⟩ := lcm_ach (s := s) (k := k) (p := r) hk
  have hle : x.factorization r ≤ (Finset.lcmInterval s k).factorization r := by
    rw [fac_lcm]; exact le_sup (f := fun z => z.factorization r) hx
  have hdx : r ∣ x :=
    (hr.dvd_iff_one_le_factorization (Nat.ne_of_gt (mem_Ioc_pos hx))).mpr (by omega)
  have hda : r ∣ a0 :=
    (hr.dvd_iff_one_le_factorization (Nat.ne_of_gt (mem_Ioc_pos ha0_m))).mpr (by omega)
  have heq : x = a0 := unique_mult_gt hkr hx ha0_m hdx hda
  rw [← ha0_f, ← heq]

private lemma row_gcdEntry_prod {m n k x : ℕ} (hk : 1 ≤ k)
    (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hx : x ∈ Ioc m (m + k)) :
    ∏ y ∈ Ioc n (n + k), gcdEntry k x y = roughPart k x := by
  have hx_pos : 0 < x := mem_Ioc_pos hx
  refine eq_of_fac_eq (prod_pos fun y _ => gcdEntry_pos k x y) (roughPart_pos k x) fun r hr => ?_
  have hpf := congrArg (fun g => g r)
    (factorization_prod (S := Ioc n (n + k)) (g := fun y => gcdEntry k x y)
      (fun y _ => Nat.ne_of_gt (gcdEntry_pos k x y)))
  simp only [Finsupp.finsetSum_apply] at hpf
  rw [hpf, fac_roughPart hx_pos]
  by_cases hkr : k < r
  · rw [if_pos hkr]
    by_cases hx0 : x.factorization r = 0
    · rw [hx0]
      refine Finset.sum_eq_zero fun y hy => ?_
      unfold gcdEntry
      rw [fac_gcd (roughPart_pos k x) (roughPart_pos k y) hr,
          fac_roughPart hx_pos, if_pos hkr, hx0, min_eq_left (Nat.zero_le _)]
    · have hpos : 0 < x.factorization r := by omega
      have hlcm_m : (Finset.lcmInterval m k).factorization r = x.factorization r :=
        fac_lcm_eq_of_pos_gt hk hr hkr hx hpos
      have hlcm_n : (Finset.lcmInterval n k).factorization r = x.factorization r := by
        rw [← hlcm, hlcm_m]
      obtain ⟨y0, hy0_m, hy0_f⟩ := lcm_ach (s := n) (k := k) (p := r) hk
      have hy0_eq : y0.factorization r = x.factorization r := by rw [hy0_f, hlcm_n]
      rw [Finset.sum_eq_single y0]
      · unfold gcdEntry
        rw [fac_gcd (roughPart_pos k x) (roughPart_pos k y0) hr,
            fac_roughPart hx_pos, fac_roughPart (mem_Ioc_pos hy0_m),
            if_pos hkr, if_pos hkr, hy0_eq, min_self]
      · intro y hy hne
        have hdy0 : r ∣ y0 :=
          (hr.dvd_iff_one_le_factorization (Nat.ne_of_gt (mem_Ioc_pos hy0_m))).mpr (by omega)
        have hndy : ¬ (r ∣ y) := fun hdy => hne (unique_mult_gt hkr hy hy0_m hdy hdy0)
        have hy0_fac : y.factorization r = 0 := factorization_eq_zero_of_not_dvd hndy
        unfold gcdEntry
        rw [fac_gcd (roughPart_pos k x) (roughPart_pos k y) hr,
            fac_roughPart (mem_Ioc_pos hy), if_pos hkr, hy0_fac, min_eq_right (Nat.zero_le _)]
      · intro hnot; exact absurd hy0_m hnot
  · rw [if_neg hkr]
    refine Finset.sum_eq_zero fun y _ => ?_
    unfold gcdEntry
    rw [fac_gcd (roughPart_pos k x) (roughPart_pos k y) hr,
        fac_roughPart hx_pos, if_neg hkr, min_eq_left (Nat.zero_le _)]

private lemma col_gcdEntry_prod {m n k y : ℕ} (hk : 1 ≤ k)
    (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hy : y ∈ Ioc n (n + k)) :
    ∏ x ∈ Ioc m (m + k), gcdEntry k x y = roughPart k y := by
  have h := row_gcdEntry_prod hk hlcm.symm hy
  refine Eq.trans ?_ h
  exact prod_congr rfl fun x _ => Nat.gcd_comm _ _

private lemma card_sdiff_eq {α : Type*} [DecidableEq α] {s t : Finset α} (h : s ⊆ t) :
    (t \ s).card = t.card - s.card := by
  have hdj : Disjoint (t \ s) s := by
    rw [disjoint_left]; intro x h1 h2; exact (mem_sdiff.mp h1).2 h2
  have hu : (t \ s) ∪ s = t := by
    ext x; simp only [mem_union, mem_sdiff]
    constructor
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact h hx
    · intro hx
      by_cases hs : x ∈ s
      · exact Or.inr hs
      · exact Or.inl ⟨hx, hs⟩
  have hc := card_union_of_disjoint hdj
  rw [hu] at hc; omega

private lemma prod_dvd_prod_of_sub {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : s ⊆ t) (f : α → ℕ) : (∏ x ∈ s, f x) ∣ (∏ x ∈ t, f x) := by
  have hdj : Disjoint (t \ s) s := by
    rw [disjoint_left]; intro x h1 h2; exact (mem_sdiff.mp h1).2 h2
  have hu : (t \ s) ∪ s = t := by
    ext x; simp only [mem_union, mem_sdiff]
    constructor
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact h hx
    · intro hx
      by_cases hs : x ∈ s
      · exact Or.inr hs
      · exact Or.inl ⟨hx, hs⟩
  refine ⟨∏ x ∈ t \ s, f x, ?_⟩
  rw [mul_comm, ← prod_union hdj, hu]

private lemma prod_dvd_prod_of_forall {α : Type*} [DecidableEq α] (s : Finset α)
    (f g : α → ℕ) (h : ∀ x ∈ s, f x ∣ g x) : (∏ x ∈ s, f x) ∣ (∏ x ∈ s, g x) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact mul_dvd_mul (h a (mem_insert_self a s))
      (ih fun x hx => h x (mem_insert_of_mem hx))

private lemma le_of_mul_le_mul_pos {a b c : ℕ} (ha : 0 < a) (h : a * b ≤ a * c) : b ≤ c := by
  by_contra hlt
  have hcb : c + 1 ≤ b := by omega
  have hmul : a * (c + 1) ≤ a * b := Nat.mul_le_mul_left a hcb
  rw [Nat.mul_succ] at hmul
  omega

-- =============================================================================
-- SECTION 2: ERDOS-SELFRIDGE SMOOTH SUBSET BOUND
-- =============================================================================

/-- Divisibility form of the Erdos-Selfridge smooth subset lemma: for any `T ⊆ Ioc s (s + k)`
(`1 ≤ k`), there exists `S ⊆ T` with `S.card ≤ primePi k` such that
`(∏ x ∈ T \ S, smoothPart k x) ∣ (k - 1)!`. -/
private theorem erdos_selfridge_smooth_subset_dvd {s k : ℕ} {T : Finset ℕ}
    (hk : 1 ≤ k) (hT : T ⊆ Ioc s (s + k)) :
    ∃ S : Finset ℕ, S ⊆ T ∧ S.card ≤ primePi k ∧
      (∏ x ∈ T \ S, smoothPart k x) ∣ (k - 1).factorial := by
  by_cases hTne : T.Nonempty
  · set P := (Ioc 0 k).filter Nat.Prime
    have hex : ∀ p : ℕ, ∃ a ∈ T, T.sup (fun x => x.factorization p) = a.factorization p :=
      fun p => exists_mem_eq_sup T hTne (fun x => x.factorization p)
    let f : ℕ → ℕ := fun p => Classical.choose (hex p)
    have hf_mem : ∀ p : ℕ, f p ∈ T := fun p => (Classical.choose_spec (hex p)).1
    have hf_sup : ∀ p : ℕ, T.sup (fun x => x.factorization p) = (f p).factorization p :=
      fun p => (Classical.choose_spec (hex p)).2
    set S := P.image f
    refine ⟨S, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨p, _, rfl⟩ := mem_image.mp hx
      exact hf_mem p
    · exact Finset.card_image_le
    · refine dvd_trans ?_ (Q_dvd_fac (k := k) (s := s) hk)
      have hPpos : 0 < ∏ x ∈ T \ S, smoothPart k x := prod_pos fun x _ => smoothPart_pos k x
      refine (factorization_le_iff_dvd (Nat.ne_of_gt hPpos)
        (Nat.ne_of_gt (Q_pos k s))).1 fun r => ?_
      by_cases hr : r.Prime
      · have hPfac : (∏ x ∈ T \ S, smoothPart k x).factorization r =
            ∑ x ∈ T \ S, (smoothPart k x).factorization r := by
          have h := factorization_prod (S := T \ S) (g := fun x => smoothPart k x)
            (fun x _ => Nat.ne_of_gt (smoothPart_pos k x))
          simpa [Finsupp.finsetSum_apply] using congrArg (fun g => g r) h
        rw [hPfac]
        by_cases hrk : r ≤ k
        · have hsum_eq : ∑ x ∈ T \ S, (smoothPart k x).factorization r =
              ∑ x ∈ T \ S, x.factorization r := by
            refine sum_congr rfl fun x hx => ?_
            rw [fac_smoothPart (mem_Ioc_pos (hT (mem_sdiff.mp hx).1)), if_pos hrk]
          rw [hsum_eq]
          have hmul : (Q k s).factorization r + (Finset.lcmInterval s k).factorization r =
              ∑ x ∈ Ioc s (s + k), x.factorization r := by
            have h1 := congrArg (fun z => z.factorization r) (Q_mul_lcm k s)
            rw [Nat.factorization_mul (Nat.ne_of_gt (Q_pos k s)) (Nat.ne_of_gt (lcm_pos s k)),
                Finsupp.add_apply, fac_B] at h1
            exact h1
          obtain ⟨a0, ha0_m, ha0_f⟩ := lcm_ach (s := s) (k := k) (p := r) hk
          have hsplit : a0.factorization r +
              ∑ x ∈ (Ioc s (s + k)).erase a0, x.factorization r =
              ∑ x ∈ Ioc s (s + k), x.factorization r :=
            Finset.add_sum_erase (Ioc s (s + k)) (fun x => x.factorization r) ha0_m
          have hQeq : (Q k s).factorization r =
              ∑ x ∈ (Ioc s (s + k)).erase a0, x.factorization r := by
            omega
          by_cases ha0T : a0 ∈ T
          · have hrP : r ∈ P := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hr.pos, hrk⟩, hr⟩
            have hfrS : f r ∈ S := mem_image.mpr ⟨r, hrP, rfl⟩
            have hfr_not : f r ∉ T \ S := fun hm => (mem_sdiff.mp hm).2 hfrS
            have hins_sub : insert (f r) (T \ S) ⊆ Ioc s (s + k) := by
              intro x hx
              rcases mem_insert.mp hx with rfl | hx'
              · exact hT (hf_mem r)
              · exact hT (mem_sdiff.mp hx').1
            have hins_sum : (f r).factorization r + ∑ x ∈ T \ S, x.factorization r =
                ∑ x ∈ insert (f r) (T \ S), x.factorization r :=
              (Finset.sum_insert (f := fun x : ℕ => x.factorization r) hfr_not).symm
            have hsum_le : ∑ x ∈ insert (f r) (T \ S), x.factorization r ≤
                ∑ x ∈ Ioc s (s + k), x.factorization r :=
              sum_le_sum_of_subset hins_sub
            have ha0_le : a0.factorization r ≤ (f r).factorization r := by
              rw [← hf_sup r]
              exact le_sup (f := fun x => x.factorization r) ha0T
            omega
          · have hsub : T \ S ⊆ (Ioc s (s + k)).erase a0 := by
              intro x hx
              have hxT : x ∈ T := (mem_sdiff.mp hx).1
              exact mem_erase.mpr ⟨fun h => ha0T (h ▸ hxT), hT hxT⟩
            have hsum_le : ∑ x ∈ T \ S, x.factorization r ≤
                ∑ x ∈ (Ioc s (s + k)).erase a0, x.factorization r :=
              sum_le_sum_of_subset hsub
            omega
        · have h0 : ∑ x ∈ T \ S, (smoothPart k x).factorization r = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            rw [fac_smoothPart (mem_Ioc_pos (hT (mem_sdiff.mp hx).1)), if_neg hrk]
          rw [h0]
          exact Nat.zero_le _
      · simp [factorization_eq_zero_of_not_prime _ hr]
  · refine ⟨∅, fun x hx => absurd hx (Finset.notMem_empty x), Nat.zero_le _, ?_⟩
    have hTe : T \ ∅ = ∅ := by
      ext x; simp only [mem_sdiff, Finset.notMem_empty, iff_false]
      exact fun hx => hTne ⟨x, hx.1⟩
    rw [hTe, prod_empty]
    exact one_dvd _

/-- Erdos-Selfridge smooth subset bound: for any `T ⊆ Ioc s (s + k)` (`1 ≤ k`),
there exists `S ⊆ T` with `S.card ≤ primePi k` such that
`∏ x ∈ T \ S, smoothPart k x ≤ (k - 1)!`. -/
private theorem erdos_selfridge_smooth_subset_bound {s k : ℕ} {T : Finset ℕ}
    (hk : 1 ≤ k) (hT : T ⊆ Ioc s (s + k)) :
    ∃ S : Finset ℕ, S ⊆ T ∧ S.card ≤ primePi k ∧
      ∏ x ∈ T \ S, smoothPart k x ≤ (k - 1).factorial := by
  obtain ⟨S, hST, hScard, hdvd⟩ := erdos_selfridge_smooth_subset_dvd hk hT
  exact ⟨S, hST, hScard, Nat.le_of_dvd (factorial_pos (k - 1)) hdvd⟩

-- =============================================================================
-- SECTION 3: ONE-SIDED ROUGH-PART DIVISIBILITY ON BIPARTITE k-ROUGH GRAPHS
-- =============================================================================

/-- One-sided rough-part divisibility from `J0 ⊆ Ioc m (m + k)` to `I0 ⊆ Ioc n (n + k)`:
whenever `nbhdInI n k J0 ⊆ I0`, `(∏ x ∈ J0, roughPart k x) ∣ (∏ y ∈ I0, roughPart k y)`. -/
private theorem one_sided_rough_prod_dvd_J {m n k : ℕ} {J0 I0 : Finset ℕ}
    (hk : 1 ≤ k) (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hJ0 : J0 ⊆ Ioc m (m + k)) (hI0 : I0 ⊆ Ioc n (n + k))
    (hN : nbhdInI n k J0 ⊆ I0) :
    (∏ x ∈ J0, roughPart k x) ∣ (∏ y ∈ I0, roughPart k y) := by
  have heq1 : ∏ x ∈ J0, roughPart k x = ∏ y ∈ I0, ∏ x ∈ J0, gcdEntry k x y := by
    calc
      ∏ x ∈ J0, roughPart k x
          = ∏ x ∈ J0, ∏ y ∈ Ioc n (n + k), gcdEntry k x y :=
              prod_congr rfl fun x hx => (row_gcdEntry_prod hk hlcm (hJ0 hx)).symm
      _ = ∏ x ∈ J0, ∏ y ∈ I0, gcdEntry k x y := by
            refine prod_congr rfl fun x hx => ?_
            symm
            refine prod_subset hI0 fun y hy hnot => ?_
            have hpos := gcdEntry_pos k x y
            have hle1 : ¬ (1 < gcdEntry k x y) := fun hgt =>
              hnot (hN (mem_filter.mpr ⟨hy, ⟨x, hx, hgt⟩⟩))
            omega
      _ = ∏ y ∈ I0, ∏ x ∈ J0, gcdEntry k x y := Finset.prod_comm
  have heq2 : ∏ y ∈ I0, roughPart k y =
      ∏ y ∈ I0, ∏ x ∈ Ioc m (m + k), gcdEntry k x y :=
    prod_congr rfl fun y hy => (col_gcdEntry_prod hk hlcm (hI0 hy)).symm
  rw [heq1, heq2]
  exact prod_dvd_prod_of_forall I0 _ _ fun y _ =>
    prod_dvd_prod_of_sub hJ0 (fun x => gcdEntry k x y)

/-- One-sided rough-part divisibility from `I0 ⊆ Ioc n (n + k)` to `J0 ⊆ Ioc m (m + k)`:
whenever `nbhdInJ m k I0 ⊆ J0`, `(∏ y ∈ I0, roughPart k y) ∣ (∏ x ∈ J0, roughPart k x)`. -/
private theorem one_sided_rough_prod_dvd_I {m n k : ℕ} {I0 J0 : Finset ℕ}
    (hk : 1 ≤ k) (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hI0 : I0 ⊆ Ioc n (n + k)) (hJ0 : J0 ⊆ Ioc m (m + k))
    (hN : nbhdInJ m k I0 ⊆ J0) :
    (∏ y ∈ I0, roughPart k y) ∣ (∏ x ∈ J0, roughPart k x) := by
  have hN' : nbhdInI m k I0 ⊆ J0 := by
    intro x hx
    have hx' := mem_filter.mp hx
    rcases hx'.2 with ⟨y, hy, hgt⟩
    have hgt' : 1 < gcdEntry k x y := by
      unfold gcdEntry at hgt ⊢
      rwa [Nat.gcd_comm]
    exact hN (mem_filter.mpr ⟨hx'.1, ⟨y, hy, hgt'⟩⟩)
  exact one_sided_rough_prod_dvd_J hk hlcm.symm hI0 hJ0 hN'

/-- Closed bipartite component `k`-rough product equality: if `(I, J)` is a closed component
of the `k`-rough GCD graph (`nbhdInI n k J ⊆ I` and `nbhdInJ m k I ⊆ J`), then
`∏ x ∈ J, roughPart k x = ∏ y ∈ I, roughPart k y`. -/
private theorem component_rough_prod_eq {m n k : ℕ} {I J : Finset ℕ}
    (hk : 1 ≤ k) (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hI : I ⊆ Ioc n (n + k)) (hJ : J ⊆ Ioc m (m + k))
    (hJI : nbhdInI n k J ⊆ I) (hIJ : nbhdInJ m k I ⊆ J) :
    ∏ x ∈ J, roughPart k x = ∏ y ∈ I, roughPart k y :=
  Nat.dvd_antisymm
    (one_sided_rough_prod_dvd_J hk hlcm hJ hI hJI)
    (one_sided_rough_prod_dvd_I hk hlcm hI hJ hIJ)

/-- Closed bipartite component smooth balance identity:
`(∏ x ∈ J, x) * (∏ y ∈ I, smoothPart k y) = (∏ y ∈ I, y) * (∏ x ∈ J, smoothPart k x)`. -/
private theorem component_smooth_balance {m n k : ℕ} {I J : Finset ℕ}
    (hk : 1 ≤ k) (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hI : I ⊆ Ioc n (n + k)) (hJ : J ⊆ Ioc m (m + k))
    (hJI : nbhdInI n k J ⊆ I) (hIJ : nbhdInJ m k I ⊆ J) :
    (∏ x ∈ J, x) * (∏ y ∈ I, smoothPart k y) =
      (∏ y ∈ I, y) * (∏ x ∈ J, smoothPart k x) := by
  have hJ_eq : ∏ x ∈ J, x = (∏ x ∈ J, smoothPart k x) * (∏ x ∈ J, roughPart k x) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun x hx => (smoothPart_mul_roughPart k (mem_Ioc_pos (hJ hx))).symm
  have hI_eq : ∏ y ∈ I, y = (∏ y ∈ I, smoothPart k y) * (∏ y ∈ I, roughPart k y) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun y hy => (smoothPart_mul_roughPart k (mem_Ioc_pos (hI hy))).symm
  have hrough := component_rough_prod_eq hk hlcm hI hJ hJI hIJ
  rw [hJ_eq, hI_eq, hrough]
  ring

-- =============================================================================
-- SECTION 4: HALL DEFICIENCY AND NEIGHBORHOOD LOWER BOUNDS
-- =============================================================================

/-- Core one-sided power bound from `J0 ⊆ Ioc m (m + k)` to `I0 ⊆ Ioc n (n + k)`:
whenever `nbhdInI n k J0 ⊆ I0`,
`(m + 1) ^ (J0.card - primePi k) ≤ (k - 1)! * (n + k) ^ I0.card`. -/
private theorem one_sided_J_pow_bound {m n k : ℕ} {J0 I0 : Finset ℕ}
    (hk : 1 ≤ k) (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hJ0 : J0 ⊆ Ioc m (m + k)) (hI0 : I0 ⊆ Ioc n (n + k))
    (hN : nbhdInI n k J0 ⊆ I0) :
    (m + 1) ^ (J0.card - primePi k) ≤ (k - 1).factorial * (n + k) ^ I0.card := by
  obtain ⟨S, hSJ0, hScard, hsmooth⟩ := erdos_selfridge_smooth_subset_bound hk hJ0
  have hcard_ge : J0.card - primePi k ≤ (J0 \ S).card := by
    rw [card_sdiff_eq hSJ0]; omega
  have hpow_le : (m + 1) ^ (J0.card - primePi k) ≤ ∏ x ∈ J0 \ S, x := by
    calc
      (m + 1) ^ (J0.card - primePi k)
          ≤ (m + 1) ^ (J0 \ S).card := Nat.pow_le_pow_right (by omega) hcard_ge
      _ = ∏ _x ∈ J0 \ S, (m + 1) := by rw [prod_const]
      _ ≤ ∏ x ∈ J0 \ S, x := by
            refine prod_le_prod' fun x hx => ?_
            have := (mem_Ioc.mp (hJ0 (mem_sdiff.mp hx).1)).1
            omega
  have hsplit : ∏ x ∈ J0 \ S, x =
      (∏ x ∈ J0 \ S, smoothPart k x) * (∏ x ∈ J0 \ S, roughPart k x) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun x hx =>
      (smoothPart_mul_roughPart k (mem_Ioc_pos (hJ0 (mem_sdiff.mp hx).1))).symm
  have hrough_sub : ∏ x ∈ J0 \ S, roughPart k x ≤ ∏ x ∈ J0, roughPart k x :=
    Nat.le_of_dvd (prod_pos fun x _ => roughPart_pos k x)
      (prod_dvd_prod_of_sub (fun x hx => (mem_sdiff.mp hx).1) (fun x => roughPart k x))
  have hrough_dvd : ∏ x ∈ J0, roughPart k x ≤ ∏ y ∈ I0, roughPart k y :=
    Nat.le_of_dvd (prod_pos fun y _ => roughPart_pos k y)
      (one_sided_rough_prod_dvd_J hk hlcm hJ0 hI0 hN)
  have hI0_le : ∏ y ∈ I0, roughPart k y ≤ (n + k) ^ I0.card := by
    calc
      ∏ y ∈ I0, roughPart k y
          ≤ ∏ _y ∈ I0, (n + k) := by
            refine prod_le_prod' fun y hy => ?_
            have hle1 := roughPart_le k (mem_Ioc_pos (hI0 hy))
            have hle2 := (mem_Ioc.mp (hI0 hy)).2
            omega
      _ = (n + k) ^ I0.card := by rw [prod_const]
  calc
    (m + 1) ^ (J0.card - primePi k)
        ≤ ∏ x ∈ J0 \ S, x := hpow_le
    _ = (∏ x ∈ J0 \ S, smoothPart k x) * (∏ x ∈ J0 \ S, roughPart k x) := hsplit
    _ ≤ (k - 1).factorial * (∏ y ∈ I0, roughPart k y) :=
          Nat.mul_le_mul hsmooth (le_trans hrough_sub hrough_dvd)
    _ ≤ (k - 1).factorial * (n + k) ^ I0.card :=
          Nat.mul_le_mul_left _ hI0_le

/-- Hall deficiency bound on the `J`-side: if `n + k ≤ m + 1` and `I0.card + primePi k < J0.card`
with `nbhdInI n k J0 ⊆ I0`, then `(m + 1) ^ (J0.card - primePi k - I0.card) ≤ (k - 1)!`. -/
private theorem hall_deficiency_J_bound {m n k : ℕ} {J0 I0 : Finset ℕ}
    (hk : 1 ≤ k) (hmn : n + k ≤ m + 1)
    (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hJ0 : J0 ⊆ Ioc m (m + k)) (hI0 : I0 ⊆ Ioc n (n + k))
    (hN : nbhdInI n k J0 ⊆ I0)
    (hdef : I0.card + primePi k < J0.card) :
    (m + 1) ^ (J0.card - primePi k - I0.card) ≤ (k - 1).factorial := by
  have hbase := one_sided_J_pow_bound hk hlcm hJ0 hI0 hN
  have hexp : I0.card + (J0.card - primePi k - I0.card) = J0.card - primePi k := by omega
  have hmul : (m + 1) ^ I0.card * (m + 1) ^ (J0.card - primePi k - I0.card) ≤
      (m + 1) ^ I0.card * (k - 1).factorial := by
    calc
      (m + 1) ^ I0.card * (m + 1) ^ (J0.card - primePi k - I0.card)
          = (m + 1) ^ (J0.card - primePi k) := by rw [← pow_add, hexp]
      _ ≤ (k - 1).factorial * (n + k) ^ I0.card := hbase
      _ ≤ (k - 1).factorial * (m + 1) ^ I0.card :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hmn I0.card)
      _ = (m + 1) ^ I0.card * (k - 1).factorial := mul_comm _ _
  exact le_of_mul_le_mul_pos (Nat.pow_pos (by omega)) hmul

/-- Hall neighborhood lower bound: for `n + k ≤ m + 1` and `(k - 1)! ≤ m`,
every `J0 ⊆ Ioc m (m + k)` satisfies `J0.card - primePi k ≤ (nbhdInI n k J0).card`. -/
private theorem hall_neighborhood_lower_bound {m n k : ℕ} {J0 : Finset ℕ}
    (hk : 1 ≤ k) (hmn : n + k ≤ m + 1) (hm : (k - 1).factorial ≤ m)
    (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hJ0 : J0 ⊆ Ioc m (m + k)) :
    J0.card - primePi k ≤ (nbhdInI n k J0).card := by
  by_contra hlt
  have hdef : (nbhdInI n k J0).card + primePi k < J0.card := by omega
  have h1 : 1 ≤ J0.card - primePi k - (nbhdInI n k J0).card := by omega
  have hbnd := hall_deficiency_J_bound (I0 := nbhdInI n k J0) hk hmn hlcm hJ0 (filter_subset _ _) (Finset.Subset.refl _) hdef
  have hpow : m + 1 ≤ (m + 1) ^ (J0.card - primePi k - (nbhdInI n k J0).card) := by
    simpa [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ m + 1) h1
  omega

/-- Hall deficiency bound on the `I`-side: whenever `nbhdInJ m k I0 ⊆ J0`,
`(n + 1) ^ (I0.card - primePi k) ≤ (k - 1)! * (m + k) ^ J0.card`. -/
private theorem hall_deficiency_I_bound {m n k : ℕ} {I0 J0 : Finset ℕ}
    (hk : 1 ≤ k) (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hI0 : I0 ⊆ Ioc n (n + k)) (hJ0 : J0 ⊆ Ioc m (m + k))
    (hN : nbhdInJ m k I0 ⊆ J0) :
    (n + 1) ^ (I0.card - primePi k) ≤ (k - 1).factorial * (m + k) ^ J0.card := by
  have hN' : nbhdInI m k I0 ⊆ J0 := by
    intro x hx
    have hx' := mem_filter.mp hx
    rcases hx'.2 with ⟨y, hy, hgt⟩
    have hgt' : 1 < gcdEntry k x y := by
      unfold gcdEntry at hgt ⊢
      rwa [Nat.gcd_comm]
    exact hN (mem_filter.mpr ⟨hx'.1, ⟨y, hy, hgt'⟩⟩)
  exact one_sided_J_pow_bound hk hlcm.symm hI0 hJ0 hN'

/-- Ratio-scaled Hall deficiency bound on the `I`-side: if `m + k ≤ R * (n + 1)` and
`J0.card + primePi k < I0.card` with `nbhdInJ m k I0 ⊆ J0`, then
`(n + 1) ^ (I0.card - primePi k - J0.card) ≤ (k - 1)! * R ^ J0.card`. -/
private theorem hall_deficiency_I_ratio_bound {m n k R : ℕ} {I0 J0 : Finset ℕ}
    (hk : 1 ≤ k) (hR : m + k ≤ R * (n + 1))
    (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hI0 : I0 ⊆ Ioc n (n + k)) (hJ0 : J0 ⊆ Ioc m (m + k))
    (hN : nbhdInJ m k I0 ⊆ J0)
    (hdef : J0.card + primePi k < I0.card) :
    (n + 1) ^ (I0.card - primePi k - J0.card) ≤ (k - 1).factorial * R ^ J0.card := by
  have hbase := hall_deficiency_I_bound hk hlcm hI0 hJ0 hN
  have hexp : J0.card + (I0.card - primePi k - J0.card) = I0.card - primePi k := by omega
  have hmul : (n + 1) ^ J0.card * (n + 1) ^ (I0.card - primePi k - J0.card) ≤
      (n + 1) ^ J0.card * ((k - 1).factorial * R ^ J0.card) := by
    calc
      (n + 1) ^ J0.card * (n + 1) ^ (I0.card - primePi k - J0.card)
          = (n + 1) ^ (I0.card - primePi k) := by rw [← pow_add, hexp]
      _ ≤ (k - 1).factorial * (m + k) ^ J0.card := hbase
      _ ≤ (k - 1).factorial * (R * (n + 1)) ^ J0.card :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR J0.card)
      _ = (k - 1).factorial * (R ^ J0.card * (n + 1) ^ J0.card) := by rw [mul_pow]
      _ = (n + 1) ^ J0.card * ((k - 1).factorial * R ^ J0.card) := by ring
  exact le_of_mul_le_mul_pos (Nat.pow_pos (by omega)) hmul

-- =============================================================================
-- SECTION 5: UNBALANCED COMPONENT THEOREM (ALL THREE REGIMES)
-- =============================================================================

/-- Unbalanced Component Theorem, Regime 1 (large `J`-excess): for any closed component
`(I, J)` with `n + k ≤ m + 1` and `I.card + primePi k < J.card`,
`(m + 1) ^ (J.card - primePi k - I.card) ≤ (k - 1)!`. -/
private theorem unbalanced_component_J_bound {m n k : ℕ} {I J : Finset ℕ}
    (hk : 1 ≤ k) (hmn : n + k ≤ m + 1)
    (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hI : I ⊆ Ioc n (n + k)) (hJ : J ⊆ Ioc m (m + k))
    (hJI : nbhdInI n k J ⊆ I) (_hIJ : nbhdInJ m k I ⊆ J)
    (hdef : I.card + primePi k < J.card) :
    (m + 1) ^ (J.card - primePi k - I.card) ≤ (k - 1).factorial :=
  hall_deficiency_J_bound hk hmn hlcm hJ hI hJI hdef

/-- Unbalanced Component Theorem, Regime 2 (large `I`-excess): for any closed component
`(I, J)` with `J.card + primePi k < I.card`,
`(n + 1) ^ (I.card - primePi k) ≤ (k - 1)! * (m + k) ^ J.card`. -/
private theorem unbalanced_component_I_bound {m n k : ℕ} {I J : Finset ℕ}
    (hk : 1 ≤ k)
    (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hI : I ⊆ Ioc n (n + k)) (hJ : J ⊆ Ioc m (m + k))
    (_hJI : nbhdInI n k J ⊆ I) (hIJ : nbhdInJ m k I ⊆ J)
    (_hdef : J.card + primePi k < I.card) :
    (n + 1) ^ (I.card - primePi k) ≤ (k - 1).factorial * (m + k) ^ J.card :=
  hall_deficiency_I_bound hk hlcm hI hJ hIJ

/-- Unbalanced Component Theorem, Regime 3 (small imbalance, sharp form): for any closed
component `(I, J)` with `n + k ≤ m + 1` and `I.card ≤ J.card`,
`(m + 1) ^ (J.card - I.card) * (∏ y ∈ I, smoothPart k y) ≤ ∏ x ∈ J, smoothPart k x`. -/
private theorem small_imbalance_smooth_lower_bound {m n k : ℕ} {I J : Finset ℕ}
    (hk : 1 ≤ k) (hmn : n + k ≤ m + 1)
    (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hI : I ⊆ Ioc n (n + k)) (hJ : J ⊆ Ioc m (m + k))
    (hJI : nbhdInI n k J ⊆ I) (hIJ : nbhdInJ m k I ⊆ J)
    (hle : I.card ≤ J.card) :
    (m + 1) ^ (J.card - I.card) * (∏ y ∈ I, smoothPart k y) ≤
      ∏ x ∈ J, smoothPart k x := by
  have hbal := component_smooth_balance hk hlcm hI hJ hJI hIJ
  have hJ_ge : (m + 1) ^ J.card ≤ ∏ x ∈ J, x := by
    calc
      (m + 1) ^ J.card = ∏ _x ∈ J, (m + 1) := by rw [prod_const]
      _ ≤ ∏ x ∈ J, x := by
            refine prod_le_prod' fun x hx => ?_
            have := (mem_Ioc.mp (hJ hx)).1
            omega
  have hI_le : ∏ y ∈ I, y ≤ (m + 1) ^ I.card := by
    calc
      ∏ y ∈ I, y ≤ ∏ _y ∈ I, (n + k) := by
            refine prod_le_prod' fun y hy => (mem_Ioc.mp (hI hy)).2
      _ = (n + k) ^ I.card := by rw [prod_const]
      _ ≤ (m + 1) ^ I.card := Nat.pow_le_pow_left hmn I.card
  have hexp : I.card + (J.card - I.card) = J.card := by omega
  have hmul : (m + 1) ^ I.card * ((m + 1) ^ (J.card - I.card) * (∏ y ∈ I, smoothPart k y)) ≤
      (m + 1) ^ I.card * (∏ x ∈ J, smoothPart k x) := by
    calc
      (m + 1) ^ I.card * ((m + 1) ^ (J.card - I.card) * (∏ y ∈ I, smoothPart k y))
          = (m + 1) ^ J.card * (∏ y ∈ I, smoothPart k y) := by
              rw [← mul_assoc, ← pow_add, hexp]
      _ ≤ (∏ x ∈ J, x) * (∏ y ∈ I, smoothPart k y) :=
            Nat.mul_le_mul_right _ hJ_ge
      _ = (∏ y ∈ I, y) * (∏ x ∈ J, smoothPart k x) := hbal
      _ ≤ (m + 1) ^ I.card * (∏ x ∈ J, smoothPart k x) :=
            Nat.mul_le_mul_right _ hI_le
  exact le_of_mul_le_mul_pos (Nat.pow_pos (by omega)) hmul

/-- Simplified corollary of `small_imbalance_smooth_lower_bound`:
`(m + 1) ^ (J.card - I.card) ≤ ∏ x ∈ J, smoothPart k x`. -/
private theorem small_imbalance_smooth_lower_bound_simple {m n k : ℕ} {I J : Finset ℕ}
    (hk : 1 ≤ k) (hmn : n + k ≤ m + 1)
    (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hI : I ⊆ Ioc n (n + k)) (hJ : J ⊆ Ioc m (m + k))
    (hJI : nbhdInI n k J ⊆ I) (hIJ : nbhdInJ m k I ⊆ J)
    (hle : I.card ≤ J.card) :
    (m + 1) ^ (J.card - I.card) ≤ ∏ x ∈ J, smoothPart k x := by
  have h := small_imbalance_smooth_lower_bound hk hmn hlcm hI hJ hJI hIJ hle
  have hpos : 1 ≤ ∏ y ∈ I, smoothPart k y := prod_pos fun y _ => smoothPart_pos k y
  calc
    (m + 1) ^ (J.card - I.card)
        = (m + 1) ^ (J.card - I.card) * 1 := (mul_one _).symm
    _ ≤ (m + 1) ^ (J.card - I.card) * (∏ y ∈ I, smoothPart k y) :=
          Nat.mul_le_mul_left _ hpos
    _ ≤ ∏ x ∈ J, smoothPart k x := h

/-- Companion `I`-side smooth lower bound for any closed component `(I, J)`:
`(n + 1) ^ I.card * (∏ x ∈ J, smoothPart k x) ≤ (m + k) ^ J.card * (∏ y ∈ I, smoothPart k y)`. -/
private theorem small_imbalance_I_smooth_lower_bound {m n k : ℕ} {I J : Finset ℕ}
    (hk : 1 ≤ k) (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hI : I ⊆ Ioc n (n + k)) (hJ : J ⊆ Ioc m (m + k))
    (hJI : nbhdInI n k J ⊆ I) (hIJ : nbhdInJ m k I ⊆ J) :
    (n + 1) ^ I.card * (∏ x ∈ J, smoothPart k x) ≤
      (m + k) ^ J.card * (∏ y ∈ I, smoothPart k y) := by
  have hbal := component_smooth_balance hk hlcm hI hJ hJI hIJ
  have hI_ge : (n + 1) ^ I.card ≤ ∏ y ∈ I, y := by
    calc
      (n + 1) ^ I.card = ∏ _y ∈ I, (n + 1) := by rw [prod_const]
      _ ≤ ∏ y ∈ I, y := by
            refine prod_le_prod' fun y hy => ?_
            have := (mem_Ioc.mp (hI hy)).1
            omega
  have hJ_le : ∏ x ∈ J, x ≤ (m + k) ^ J.card := by
    calc
      ∏ x ∈ J, x ≤ ∏ _x ∈ J, (m + k) := by
            refine prod_le_prod' fun x hx => (mem_Ioc.mp (hJ hx)).2
      _ = (m + k) ^ J.card := by rw [prod_const]
  calc
    (n + 1) ^ I.card * (∏ x ∈ J, smoothPart k x)
        ≤ (∏ y ∈ I, y) * (∏ x ∈ J, smoothPart k x) := Nat.mul_le_mul_right _ hI_ge
    _ = (∏ x ∈ J, x) * (∏ y ∈ I, smoothPart k y) := hbal.symm
    _ ≤ (m + k) ^ J.card * (∏ y ∈ I, smoothPart k y) := Nat.mul_le_mul_right _ hJ_le

/-- Unified Unbalanced Component Trichotomy: every closed component `(I, J)` with
`n + k ≤ m + 1` falls into one of three regimes: large `J`-excess, large `I`-excess,
or small imbalance with explicit smooth-product lower bounds. -/
private theorem unbalanced_component_trichotomy {m n k : ℕ} {I J : Finset ℕ}
    (hk : 1 ≤ k) (hmn : n + k ≤ m + 1)
    (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hI : I ⊆ Ioc n (n + k)) (hJ : J ⊆ Ioc m (m + k))
    (hJI : nbhdInI n k J ⊆ I) (hIJ : nbhdInJ m k I ⊆ J) :
    (I.card + primePi k < J.card ∧
        (m + 1) ^ (J.card - primePi k - I.card) ≤ (k - 1).factorial) ∨
    (J.card + primePi k < I.card ∧
        (n + 1) ^ (I.card - primePi k) ≤ (k - 1).factorial * (m + k) ^ J.card) ∨
    (I.card ≤ J.card + primePi k ∧ J.card ≤ I.card + primePi k ∧
        (I.card ≤ J.card →
          (m + 1) ^ (J.card - I.card) * (∏ y ∈ I, smoothPart k y) ≤
            ∏ x ∈ J, smoothPart k x) ∧
        (n + 1) ^ I.card * (∏ x ∈ J, smoothPart k x) ≤
          (m + k) ^ J.card * (∏ y ∈ I, smoothPart k y)) := by
  by_cases h1 : I.card + primePi k < J.card
  · exact Or.inl ⟨h1, unbalanced_component_J_bound hk hmn hlcm hI hJ hJI hIJ h1⟩
  · by_cases h2 : J.card + primePi k < I.card
    · exact Or.inr (Or.inl ⟨h2, unbalanced_component_I_bound hk hlcm hI hJ hJI hIJ h2⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega,
        fun hle => small_imbalance_smooth_lower_bound hk hmn hlcm hI hJ hJI hIJ hle,
        small_imbalance_I_smooth_lower_bound hk hlcm hI hJ hJI hIJ⟩)

end Erdos677Wall2UnbalancedAndHall

def H1 : Prop :=
  ∀ k m n : ℕ, 29 ≤ k → n + k ≤ m → 324 * k ≤ m → min (4 * k ^ 2) (2 ^ 32) < m →
    m < (k - 1).factorial →
    2 * (k * m) ^ 2 < 81 * (m - n) ^ 4 →
    177 * k < 25 * (m - n) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

def H2 : Prop :=
  ∀ k m n : ℕ, 29 ≤ k → n + k ≤ m → 324 * k ≤ m → min (4 * k ^ 2) (2 ^ 32) < m →
    (k - 1).factorial ≤ m →
    2 * (k * m) ^ 2 < 81 * (m - n) ^ 4 →
    177 * k < 25 * (m - n) →
    (∀ J0 : Finset ℕ, J0 ⊆ Finset.Ioc m (m + k) →
      J0.card - ((Finset.Ioc 0 k).filter Nat.Prime).card ≤
        ((Finset.Ioc n (n + k)).filter (fun y => ∃ x ∈ J0,
          1 < Nat.gcd (∏ p ∈ (x.primeFactors.filter (fun p => k < p)), p ^ x.factorization p)
            (∏ p ∈ (y.primeFactors.filter (fun p => k < p)), p ^ y.factorization p))).card) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2.H2 := by
  intro h1 h2 k m n hk hmn h324 hstrip hq _hqd hlin heq
  by_cases hfac : m < (k - 1).factorial
  · exact h1 k m n hk hmn h324 hstrip hfac hq hlin heq
  · have hfac_ge : (k - 1).factorial ≤ m := Nat.le_of_not_lt hfac
    have hhall : ∀ J0 : Finset ℕ, J0 ⊆ Finset.Ioc m (m + k) →
        J0.card - ((Finset.Ioc 0 k).filter Nat.Prime).card ≤
          ((Finset.Ioc n (n + k)).filter (fun y => ∃ x ∈ J0,
            1 < Nat.gcd (∏ p ∈ (x.primeFactors.filter (fun p => k < p)), p ^ x.factorization p)
              (∏ p ∈ (y.primeFactors.filter (fun p => k < p)), p ^ y.factorization p))).card := by
      intro J0 hJ0
      have hb := Erdos677Wall2UnbalancedAndHall.hall_neighborhood_lower_bound
        (by omega) (by omega) hfac_ge heq hJ0
      convert hb using 2
      · unfold Erdos677Wall2UnbalancedAndHall.primePi; congr 1
      · unfold Erdos677Wall2UnbalancedAndHall.nbhdInI Erdos677Wall2UnbalancedAndHall.gcdEntry Erdos677Wall2UnbalancedAndHall.roughPart
        congr 1
    exact h2 k m n hk hmn h324 hstrip hfac_ge hq hlin hhall heq

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2_H2_R3
