/-
Erdős Problem #677 — High-m Wall 2 Active-Pairs Matrix & (p,q)-Slope Transfer Reduction
Author: Ethan Cheung (@Ethan-prog-netizen)
-/
import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2
import Mathlib

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2_H2_R2


-- Credit: Ethan Cheung (@Ethan-prog-netizen)
-- Target pin: FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1

/-!
Erdos Problem 677: Wall 2 -- Disjoint Full-LCM (p, q)-Slope Transfer,
Rational-Slope Overlap-Strip Transfer, Pure-Nat Dirichlet Trichotomy,
and Bipartite k-Rough GCD Matrix.

Completely elementary, self-contained, pure-`ℕ` formalization in Lean 4.33.1:

1. Disjoint Full-LCM `(p, q)`-Slope Transfer:
   - `lcmInterval_dvd_slope_above`, `slope_above_choose_bound`
   - `lcmInterval_dvd_slope_below`, `slope_below_choose_bound`
   - `(2, 1)` specializations: `above_double_full_choose_bound`,
     `below_double_full_choose_bound`, `disjoint_double_full_choose_bound`
     (`k * (m + k).choose k ≤ lcmUpTo (3 * k - 2) * (|m - 2n| + 2k - 1).choose (3k - 2)`),
     doubling the `(2, 1)` exclusion exponent from `m^(1/6)` to `m^(1/3)`.
2. General Rational-Slope Overlap-Strip Transfer & Pure-`ℕ` Dirichlet Trichotomy:
   - `nonMultProd`, `nonMultProd_dvd_near_slope`, `near_slope_lower_bound`, `exact_slope_bound`
   - `dirichlet_approx_nat`, `dirichlet_slope_trichotomy`
3. Bipartite `k`-Rough GCD Matrix:
   - `smoothPart`, `roughPart`, `gcdEntry`, `activePairs`, `primePi`
   - `component_rough_prod_eq`, `component_smooth_balance`
   - `gcdEntry_dvd_slope_diff_above`, `gcdEntry_dvd_slope_diff_below`
   - `active_pairs_choose_bound`:
     `k * (m + k).choose k ≤ (m - n + k - 1) ^ ((activePairs m n k).card + primePi k)`.
-/

namespace Erdos677Wall2SlopeAndMatrix

open Finset Nat

-- =============================================================================
-- SECTION 1: CORE DEFINITIONS AND INTERVAL / VALUATION HELPERS
-- =============================================================================

/-- Least common multiple of `1, 2, ..., k`, defined via `Finset.lcmInterval 0 k`. -/
private def lcmUpTo (k : ℕ) : ℕ := Finset.lcmInterval 0 k

/-- Product of integers in `Ioc m (m + k)` not divisible by `p`. -/
private def nonMultProd (m k p : ℕ) : ℕ :=
  ∏ x ∈ (Ioc m (m + k)).filter (fun x => ¬ (p ∣ x)), x

/-- `k`-smooth part of `x`: product of prime powers `p ^ v_p(x)` with `p ≤ k`. -/
private def smoothPart (k x : ℕ) : ℕ :=
  ∏ p ∈ x.primeFactors.filter (fun p => p ≤ k), p ^ x.factorization p

/-- `k`-rough part of `x`: product of prime powers `p ^ v_p(x)` with `k < p`. -/
private def roughPart (k x : ℕ) : ℕ :=
  ∏ p ∈ x.primeFactors.filter (fun p => k < p), p ^ x.factorization p

/-- Entry `(x, y)` of the bipartite `k`-rough GCD matrix. -/
private def gcdEntry (k x y : ℕ) : ℕ := Nat.gcd (roughPart k x) (roughPart k y)

/-- Active pairs `(x, y) ∈ Ioc m (m + k) × Ioc n (n + k)` with nontrivial `k`-rough GCD. -/
private def activePairs (m n k : ℕ) : Finset (ℕ × ℕ) :=
  ((Ioc m (m + k)) ×ˢ (Ioc n (n + k))).filter (fun xy => 1 < gcdEntry k xy.1 xy.2)

/-- Number of primes `p ≤ k`. -/
private def primePi (k : ℕ) : ℕ := ((Ioc 0 k).filter Nat.Prime).card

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

private lemma lcmUpTo_pos (k : ℕ) : 0 < lcmUpTo k := lcm_pos 0 k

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

private lemma lcmUpTo_dvd_fac (k : ℕ) : lcmUpTo k ∣ k.factorial := by
  unfold lcmUpTo; rw [← B_zero_right k]; exact lcm_dvd_B k 0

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

private lemma Q_divisors {k s : ℕ} (hk : 1 ≤ k) :
    (k.factorial / lcmUpTo k) ∣ Q k s ∧ Q k s ∣ (k - 1).factorial := by
  have hQ0 : Q k 0 = k.factorial / lcmUpTo k := by
    unfold Q lcmUpTo; rw [B_zero_right k]
  have hd1 : (k.factorial / lcmUpTo k) ∣ Q k s := by
    rw [← hQ0]
    refine (factorization_le_iff_dvd (Nat.ne_of_gt (Q_pos k 0))
      (Nat.ne_of_gt (Q_pos k s))).1 fun p => ?_
    by_cases hp : p.Prime
    · have hU := lt_ppow (n := s + k) hp
      rw [fac_Q_sum hk hp (fun a ha => lt_of_le_of_lt (by have := (mem_Ioc.mp ha).2; omega) hU),
          fac_Q_sum hk hp (fun a ha => lt_of_le_of_lt (by have := (mem_Ioc.mp ha).2; omega) hU)]
      refine sum_le_sum fun r _ => ?_
      rw [pCnt_eq 0 k (p ^ r)]; simp only [zero_add, zero_div, Nat.sub_zero]
      simpa [Nat.zero_div] using Nat.sub_le_sub_right (pCnt_bnds (s := s) (k := k) (q := p ^ r) hk (Nat.pow_pos hp.pos)).1 1
    · simp [factorization_eq_zero_of_not_prime _ hp]
  have hd2 : Q k s ∣ (k - 1).factorial := by
    refine (factorization_le_iff_dvd (Nat.ne_of_gt (Q_pos k s))
      (factorial_ne_zero (k - 1))).1 fun p => ?_
    by_cases hp : p.Prime
    · have hU := lt_ppow (n := s + k) hp
      rw [fac_Q_sum hk hp (fun a ha => lt_of_le_of_lt (by have := (mem_Ioc.mp ha).2; omega) hU),
          fac_fac_sum hp (lt_of_le_of_lt (by omega) hU)]
      exact sum_le_sum fun r _ => (pCnt_bnds (s := s) hk (Nat.pow_pos hp.pos)).2
    · simp [factorization_eq_zero_of_not_prime _ hp]
  exact ⟨hd1, hd2⟩

private lemma mul_choose_dvd_lcmInterval {s k : ℕ} (hk : 1 ≤ k) :
    k * Nat.choose (s + k) k ∣ Finset.lcmInterval s k := by
  obtain ⟨_, hd2⟩ := Q_divisors (k := k) (s := s) hk
  obtain ⟨u, hu⟩ := hd2
  have hfac : k.factorial = k * (k - 1).factorial := by
    cases k with
    | zero => omega
    | succ m => simpa [Nat.factorial_succ]
  refine ⟨u, ?_⟩
  refine Nat.eq_of_mul_eq_mul_left (Q_pos k s) ?_
  calc
    Q k s * Finset.lcmInterval s k = B k s := Q_mul_lcm k s
    _ = k.factorial * Nat.choose (s + k) k := (fac_mul_choose_eq_B k s).symm
    _ = k * (k - 1).factorial * Nat.choose (s + k) k := by rw [hfac]
    _ = k * (Q k s * u) * Nat.choose (s + k) k := by rw [hu]
    _ = Q k s * (k * Nat.choose (s + k) k * u) := by ring

private lemma lcm_dvd_lcmUpTo_choose {H s : ℕ} (hsH : s ≤ H) :
    Finset.lcmInterval (H - s) s ∣ lcmUpTo s * choose H s := by
  by_cases hs0 : s = 0
  · subst hs0; simp [lcmUpTo, Finset.lcmInterval]
  obtain ⟨t, ht⟩ := (Q_divisors (k := s) (s := H - s) (by omega)).1
  have hB : s.factorial * choose H s = B s (H - s) := by
    simpa [Nat.sub_add_cancel hsH] using fac_mul_choose_eq_B s (H - s)
  refine (Nat.mul_dvd_mul_iff_left (factorial_pos s)).mp ⟨t, ?_⟩
  calc
    s.factorial * (lcmUpTo s * choose H s)
        = lcmUpTo s * B s (H - s) := by rw [← hB]; ring
    _ = lcmUpTo s * (Q s (H - s) * Finset.lcmInterval (H - s) s) := by rw [Q_mul_lcm]
    _ = ((s.factorial / lcmUpTo s) * lcmUpTo s) * Finset.lcmInterval (H - s) s * t := by
          rw [ht]; ring
    _ = s.factorial * Finset.lcmInterval (H - s) s * t := by
          rw [Nat.div_mul_cancel (lcmUpTo_dvd_fac s)]

private lemma prod_subset_dvd_fac_mul {m k M : ℕ} (hk : 1 ≤ k) (hM : 0 < M)
    {S : Finset ℕ} (hS : S ⊆ Ioc m (m + k))
    (hfac : ∀ r : ℕ, r.Prime → ∀ x ∈ S, x.factorization r ≤ M.factorization r) :
    (∏ x ∈ S, x) ∣ (k - 1).factorial * M := by
  have hSpos : ∀ x ∈ S, 0 < x := fun x hx => mem_Ioc_pos (hS hx)
  have hPpos : 0 < ∏ x ∈ S, x := prod_pos hSpos
  have hQ : Q k m ∣ (k - 1).factorial := (Q_divisors hk).2
  refine dvd_trans ?_ (mul_dvd_mul_right hQ M)
  refine (factorization_le_iff_dvd (Nat.ne_of_gt hPpos)
    (Nat.ne_of_gt (mul_pos (Q_pos k m) hM))).1 fun r => ?_
  by_cases hr : r.Prime
  · have hPfac : (∏ x ∈ S, x).factorization r = ∑ x ∈ S, x.factorization r := by
      have h := factorization_prod (S := S) (g := id) (fun x hx => Nat.ne_of_gt (hSpos x hx))
      simpa [Finsupp.finsetSum_apply] using congrArg (fun f => f r) h
    have hQMfac : (Q k m * M).factorization r = (Q k m).factorization r + M.factorization r := by
      rw [Nat.factorization_mul (Nat.ne_of_gt (Q_pos k m)) (Nat.ne_of_gt hM), Finsupp.add_apply]
    have hmul : (Q k m).factorization r + (Finset.lcmInterval m k).factorization r =
        ∑ x ∈ Ioc m (m + k), x.factorization r := by
      have h1 := congrArg (fun z => z.factorization r) (Q_mul_lcm k m)
      rw [Nat.factorization_mul (Nat.ne_of_gt (Q_pos k m)) (Nat.ne_of_gt (lcm_pos m k)),
          Finsupp.add_apply, fac_B] at h1
      exact h1
    obtain ⟨a0, ha0_m, ha0_f⟩ := lcm_ach (s := m) (k := k) (p := r) hk
    have hsplit : a0.factorization r + ∑ x ∈ (Ioc m (m + k)).erase a0, x.factorization r =
        ∑ x ∈ Ioc m (m + k), x.factorization r :=
      Finset.add_sum_erase (Ioc m (m + k)) (fun x => x.factorization r) ha0_m
    have hQeq : (Q k m).factorization r = ∑ x ∈ (Ioc m (m + k)).erase a0, x.factorization r := by
      omega
    rw [hPfac, hQMfac, hQeq]
    by_cases ha0S : a0 ∈ S
    · have hSsplit : a0.factorization r + ∑ x ∈ S.erase a0, x.factorization r =
          ∑ x ∈ S, x.factorization r :=
        Finset.add_sum_erase S (fun x => x.factorization r) ha0S
      have hsub : S.erase a0 ⊆ (Ioc m (m + k)).erase a0 := fun x hx =>
        mem_erase.mpr ⟨(mem_erase.mp hx).1, hS (mem_erase.mp hx).2⟩
      have hsum : ∑ x ∈ S.erase a0, x.factorization r ≤
          ∑ x ∈ (Ioc m (m + k)).erase a0, x.factorization r :=
        sum_le_sum_of_subset hsub
      have ha0M : a0.factorization r ≤ M.factorization r := hfac r hr a0 ha0S
      omega
    · have hsub : S ⊆ (Ioc m (m + k)).erase a0 := fun x hx =>
        mem_erase.mpr ⟨fun h => ha0S (h ▸ hx), hS hx⟩
      have hsum : ∑ x ∈ S, x.factorization r ≤
          ∑ x ∈ (Ioc m (m + k)).erase a0, x.factorization r :=
        sum_le_sum_of_subset hsub
      omega
  · simp [factorization_eq_zero_of_not_prime _ hr]

private lemma exists_partner_pow_dvd {m n k r x : ℕ} (hk : 1 ≤ k)
    (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hr : r.Prime) (hx : x ∈ Ioc m (m + k)) :
    ∃ y ∈ Ioc n (n + k), r ^ x.factorization r ∣ x ∧ r ^ x.factorization r ∣ y := by
  have hqx : r ^ x.factorization r ∣ x :=
    (hr.pow_dvd_iff_le_factorization (Nat.ne_of_gt (mem_Ioc_pos hx))).mpr le_rfl
  have hqlcm : r ^ x.factorization r ∣ Finset.lcmInterval n k := by
    rw [← hlcm]; exact dvd_trans hqx (dvd_lcm (f := id) hx)
  have hle : x.factorization r ≤ (Finset.lcmInterval n k).factorization r :=
    (hr.pow_dvd_iff_le_factorization (Nat.ne_of_gt (lcm_pos n k))).mp hqlcm
  obtain ⟨y, hy_m, hy_f⟩ := lcm_ach (s := n) (k := k) (p := r) hk
  have hqy : r ^ x.factorization r ∣ y :=
    (hr.pow_dvd_iff_le_factorization (Nat.ne_of_gt (mem_Ioc_pos hy_m))).mpr (by omega)
  exact ⟨y, hy_m, hqx, hqy⟩

-- =============================================================================
-- SECTION 2: DISJOINT FULL-LCM (p, q)-SLOPE TRANSFER
-- =============================================================================

/-- Disjoint full-LCM `(p, q)`-slope transfer above the line `q * x = p * y`:
when `p * (n + k) < q * (m + 1)`, the full interval LCM divides the shifted LCM of length
`(p + q) * (k - 1) + 1` ending at `q * (m + k) - p * (n + 1)`. -/
private theorem lcmInterval_dvd_slope_above {m n k p q : ℕ}
    (hk : 1 ≤ k) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hsep : p * (n + k) < q * (m + 1)) :
    Finset.lcmInterval m k ∣
      Finset.lcmInterval
        (q * (m + k) - p * (n + 1) - ((p + q) * (k - 1) + 1))
        ((p + q) * (k - 1) + 1) := by
  have _ := hp; have _ := hq
  set s := (p + q) * (k - 1) + 1
  set H := q * (m + k) - p * (n + 1)
  have h1 : q * (m + k) = q * (m + 1) + q * (k - 1) := by
    have : m + k = (m + 1) + (k - 1) := by omega
    rw [this]; ring
  have h2 : p * (n + k) = p * (n + 1) + p * (k - 1) := by
    have : n + k = (n + 1) + (k - 1) := by omega
    rw [this]; ring
  have hs_eq : s = p * (k - 1) + q * (k - 1) + 1 := by dsimp [s]; ring
  have hsH : s ≤ H := by dsimp [H]; omega
  refine (factorization_le_iff_dvd (Nat.ne_of_gt (lcm_pos m k))
    (Nat.ne_of_gt (lcm_pos (H - s) s))).1 fun r => ?_
  by_cases hr : r.Prime
  · obtain ⟨x, hx_mem, hx_fac⟩ := lcm_ach (s := m) (k := k) (p := r) hk
    obtain ⟨y, hy_mem, hy_fac⟩ := lcm_ach (s := n) (k := k) (p := r) hk
    have hxb := mem_Ioc.mp hx_mem
    have hyb := mem_Ioc.mp hy_mem
    have hqx_ge : q * (m + 1) ≤ q * x := Nat.mul_le_mul_left q (by omega)
    have hqx_le : q * x ≤ q * (m + k) := Nat.mul_le_mul_left q hxb.2
    have hpy_ge : p * (n + 1) ≤ p * y := Nat.mul_le_mul_left p (by omega)
    have hpy_le : p * y ≤ p * (n + k) := Nat.mul_le_mul_left p hyb.2
    have hd_mem : q * x - p * y ∈ Ioc (H - s) ((H - s) + s) := by
      simp only [mem_Ioc]; dsimp [H]; omega
    have hrx : r ^ (Finset.lcmInterval m k).factorization r ∣ x := by
      rw [← hx_fac]
      exact (hr.pow_dvd_iff_le_factorization (Nat.ne_of_gt (mem_Ioc_pos hx_mem))).mpr le_rfl
    have hry : r ^ (Finset.lcmInterval m k).factorization r ∣ y := by
      rw [hlcm, ← hy_fac]
      exact (hr.pow_dvd_iff_le_factorization (Nat.ne_of_gt (mem_Ioc_pos hy_mem))).mpr le_rfl
    have hrd : r ^ (Finset.lcmInterval m k).factorization r ∣ q * x - p * y :=
      Nat.dvd_sub (dvd_mul_of_dvd_right hrx q) (dvd_mul_of_dvd_right hry p)
    have hrlcm : r ^ (Finset.lcmInterval m k).factorization r ∣ Finset.lcmInterval (H - s) s :=
      dvd_trans hrd (dvd_lcm (f := id) hd_mem)
    exact (hr.pow_dvd_iff_le_factorization (Nat.ne_of_gt (lcm_pos (H - s) s))).mp hrlcm
  · simp [factorization_eq_zero_of_not_prime _ hr]

/-- Binomial bound for disjoint `(p, q)`-slope transfer above `q * x = p * y`. -/
private theorem slope_above_choose_bound {m n k p q : ℕ}
    (hk : 1 ≤ k) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hsep : p * (n + k) < q * (m + 1)) :
    k * Nat.choose (m + k) k ≤
      lcmUpTo ((p + q) * (k - 1) + 1) *
        Nat.choose (q * (m + k) - p * (n + 1)) ((p + q) * (k - 1) + 1) := by
  set s := (p + q) * (k - 1) + 1
  set H := q * (m + k) - p * (n + 1)
  have h1 : q * (m + k) = q * (m + 1) + q * (k - 1) := by
    have : m + k = (m + 1) + (k - 1) := by omega
    rw [this]; ring
  have h2 : p * (n + k) = p * (n + 1) + p * (k - 1) := by
    have : n + k = (n + 1) + (k - 1) := by omega
    rw [this]; ring
  have hs_eq : s = p * (k - 1) + q * (k - 1) + 1 := by dsimp [s]; ring
  have hsH : s ≤ H := by dsimp [H]; omega
  have hd1 := mul_choose_dvd_lcmInterval (s := m) hk
  have hd2 := lcmInterval_dvd_slope_above hk hp hq hlcm hsep
  have hd3 := lcm_dvd_lcmUpTo_choose (H := H) (s := s) hsH
  exact Nat.le_of_dvd (mul_pos (lcmUpTo_pos s) (Nat.choose_pos hsH))
    (dvd_trans hd1 (dvd_trans hd2 hd3))

/-- Disjoint full-LCM `(p, q)`-slope transfer below the line `q * x = p * y`:
when `q * (m + k) < p * (n + 1)`, the full interval LCM divides the shifted LCM of length
`(p + q) * (k - 1) + 1` ending at `p * (n + k) - q * (m + 1)`. -/
private theorem lcmInterval_dvd_slope_below {m n k p q : ℕ}
    (hk : 1 ≤ k) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hsep : q * (m + k) < p * (n + 1)) :
    Finset.lcmInterval m k ∣
      Finset.lcmInterval
        (p * (n + k) - q * (m + 1) - ((p + q) * (k - 1) + 1))
        ((p + q) * (k - 1) + 1) := by
  have _ := hp; have _ := hq
  set s := (p + q) * (k - 1) + 1
  set H := p * (n + k) - q * (m + 1)
  have h1 : q * (m + k) = q * (m + 1) + q * (k - 1) := by
    have : m + k = (m + 1) + (k - 1) := by omega
    rw [this]; ring
  have h2 : p * (n + k) = p * (n + 1) + p * (k - 1) := by
    have : n + k = (n + 1) + (k - 1) := by omega
    rw [this]; ring
  have hs_eq : s = p * (k - 1) + q * (k - 1) + 1 := by dsimp [s]; ring
  have hsH : s ≤ H := by dsimp [H]; omega
  refine (factorization_le_iff_dvd (Nat.ne_of_gt (lcm_pos m k))
    (Nat.ne_of_gt (lcm_pos (H - s) s))).1 fun r => ?_
  by_cases hr : r.Prime
  · obtain ⟨x, hx_mem, hx_fac⟩ := lcm_ach (s := m) (k := k) (p := r) hk
    obtain ⟨y, hy_mem, hy_fac⟩ := lcm_ach (s := n) (k := k) (p := r) hk
    have hxb := mem_Ioc.mp hx_mem
    have hyb := mem_Ioc.mp hy_mem
    have hqx_ge : q * (m + 1) ≤ q * x := Nat.mul_le_mul_left q (by omega)
    have hqx_le : q * x ≤ q * (m + k) := Nat.mul_le_mul_left q hxb.2
    have hpy_ge : p * (n + 1) ≤ p * y := Nat.mul_le_mul_left p (by omega)
    have hpy_le : p * y ≤ p * (n + k) := Nat.mul_le_mul_left p hyb.2
    have hd_mem : p * y - q * x ∈ Ioc (H - s) ((H - s) + s) := by
      simp only [mem_Ioc]; dsimp [H]; omega
    have hrx : r ^ (Finset.lcmInterval m k).factorization r ∣ x := by
      rw [← hx_fac]
      exact (hr.pow_dvd_iff_le_factorization (Nat.ne_of_gt (mem_Ioc_pos hx_mem))).mpr le_rfl
    have hry : r ^ (Finset.lcmInterval m k).factorization r ∣ y := by
      rw [hlcm, ← hy_fac]
      exact (hr.pow_dvd_iff_le_factorization (Nat.ne_of_gt (mem_Ioc_pos hy_mem))).mpr le_rfl
    have hrd : r ^ (Finset.lcmInterval m k).factorization r ∣ p * y - q * x :=
      Nat.dvd_sub (dvd_mul_of_dvd_right hry p) (dvd_mul_of_dvd_right hrx q)
    have hrlcm : r ^ (Finset.lcmInterval m k).factorization r ∣ Finset.lcmInterval (H - s) s :=
      dvd_trans hrd (dvd_lcm (f := id) hd_mem)
    exact (hr.pow_dvd_iff_le_factorization (Nat.ne_of_gt (lcm_pos (H - s) s))).mp hrlcm
  · simp [factorization_eq_zero_of_not_prime _ hr]

/-- Binomial bound for disjoint `(p, q)`-slope transfer below `q * x = p * y`. -/
private theorem slope_below_choose_bound {m n k p q : ℕ}
    (hk : 1 ≤ k) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hsep : q * (m + k) < p * (n + 1)) :
    k * Nat.choose (m + k) k ≤
      lcmUpTo ((p + q) * (k - 1) + 1) *
        Nat.choose (p * (n + k) - q * (m + 1)) ((p + q) * (k - 1) + 1) := by
  set s := (p + q) * (k - 1) + 1
  set H := p * (n + k) - q * (m + 1)
  have h1 : q * (m + k) = q * (m + 1) + q * (k - 1) := by
    have : m + k = (m + 1) + (k - 1) := by omega
    rw [this]; ring
  have h2 : p * (n + k) = p * (n + 1) + p * (k - 1) := by
    have : n + k = (n + 1) + (k - 1) := by omega
    rw [this]; ring
  have hs_eq : s = p * (k - 1) + q * (k - 1) + 1 := by dsimp [s]; ring
  have hsH : s ≤ H := by dsimp [H]; omega
  have hd1 := mul_choose_dvd_lcmInterval (s := m) hk
  have hd2 := lcmInterval_dvd_slope_below hk hp hq hlcm hsep
  have hd3 := lcm_dvd_lcmUpTo_choose (H := H) (s := s) hsH
  exact Nat.le_of_dvd (mul_pos (lcmUpTo_pos s) (Nat.choose_pos hsH))
    (dvd_trans hd1 (dvd_trans hd2 hd3))

/-- `(2, 1)` specialization above `2 * n`: for `2 * n + 2 * k ≤ m`,
`k * (m + k).choose k ≤ lcmUpTo (3 * k - 2) * (m - 2 * n + k - 2).choose (3 * k - 2)`. -/
private theorem above_double_full_choose_bound {m n k : ℕ}
    (hk : 1 ≤ k) (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hmn : 2 * n + 2 * k ≤ m) :
    k * Nat.choose (m + k) k ≤
      lcmUpTo (3 * k - 2) * Nat.choose (m - 2 * n + k - 2) (3 * k - 2) := by
  have h := slope_above_choose_bound (p := 2) (q := 1) hk (by omega) (by omega) hlcm (by omega)
  have hs : (2 + 1) * (k - 1) + 1 = 3 * k - 2 := by omega
  have hH : 1 * (m + k) - 2 * (n + 1) = m - 2 * n + k - 2 := by omega
  rwa [hs, hH] at h

/-- `(2, 1)` specialization below `2 * n`: for `m + k ≤ 2 * n + 1`,
`k * (m + k).choose k ≤ lcmUpTo (3 * k - 2) * (2 * n - m + 2 * k - 1).choose (3 * k - 2)`. -/
private theorem below_double_full_choose_bound {m n k : ℕ}
    (hk : 1 ≤ k) (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hmn : m + k ≤ 2 * n + 1) :
    k * Nat.choose (m + k) k ≤
      lcmUpTo (3 * k - 2) * Nat.choose (2 * n - m + 2 * k - 1) (3 * k - 2) := by
  have h := slope_below_choose_bound (p := 2) (q := 1) hk (by omega) (by omega) hlcm (by omega)
  have hs : (2 + 1) * (k - 1) + 1 = 3 * k - 2 := by omega
  have hH : 2 * (n + k) - 1 * (m + 1) = 2 * n - m + 2 * k - 1 := by omega
  rwa [hs, hH] at h

/-- Unified `(2, 1)` disjoint bound: whenever `2 * n + 2 * k ≤ m` or `m + k ≤ 2 * n + 1`,
`k * (m + k).choose k ≤ lcmUpTo (3 * k - 2) * (|m - 2*n| + 2*k - 1).choose (3 * k - 2)`. -/
private theorem disjoint_double_full_choose_bound {m n k : ℕ}
    (hk : 1 ≤ k) (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hdisj : 2 * n + 2 * k ≤ m ∨ m + k ≤ 2 * n + 1) :
    k * Nat.choose (m + k) k ≤
      lcmUpTo (3 * k - 2) *
        Nat.choose (Int.natAbs ((m : ℤ) - 2 * n) + 2 * k - 1) (3 * k - 2) := by
  rcases hdisj with hab | hbe
  · have h := above_double_full_choose_bound hk hlcm hab
    have hle : m - 2 * n + k - 2 ≤ Int.natAbs ((m : ℤ) - 2 * n) + 2 * k - 1 := by omega
    exact h.trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose (3 * k - 2) hle))
  · have h := below_double_full_choose_bound hk hlcm hbe
    have heq : 2 * n - m + 2 * k - 1 = Int.natAbs ((m : ℤ) - 2 * n) + 2 * k - 1 := by omega
    rwa [heq] at h

-- =============================================================================
-- SECTION 3: GENERAL RATIONAL-SLOPE OVERLAP-STRIP TRANSFER & DIRICHLET TRICHOTOMY
-- =============================================================================

private lemma nonMultProd_zero (m p : ℕ) : nonMultProd m 0 p = 1 := by
  unfold nonMultProd
  have h : (Ioc m (m + 0)).filter (fun x => ¬ (p ∣ x)) = ∅ := by
    ext x; simp only [mem_filter, mem_Ioc, Finset.notMem_empty, iff_false]; omega
  rw [h, prod_empty]

private lemma dvd_natAbs_lin {d p q x y : ℕ} (hx : d ∣ x) (hy : d ∣ y) :
    d ∣ Int.natAbs ((q : ℤ) * (x : ℤ) - (p : ℤ) * (y : ℤ)) := by
  by_cases h : p * y ≤ q * x
  · have heq : Int.natAbs ((q : ℤ) * (x : ℤ) - (p : ℤ) * (y : ℤ)) = q * x - p * y := by
      have hsub : (q : ℤ) * (x : ℤ) - (p : ℤ) * (y : ℤ) = ((q * x - p * y : ℕ) : ℤ) := by
        rw [Nat.cast_sub h]; push_cast; rfl
      rw [hsub]; simp
    rw [heq]; exact Nat.dvd_sub (dvd_mul_of_dvd_right hx q) (dvd_mul_of_dvd_right hy p)
  · have hle : q * x ≤ p * y := by omega
    have heq : Int.natAbs ((q : ℤ) * (x : ℤ) - (p : ℤ) * (y : ℤ)) = p * y - q * x := by
      have hsub : (p : ℤ) * (y : ℤ) - (q : ℤ) * (x : ℤ) = ((p * y - q * x : ℕ) : ℤ) := by
        rw [Nat.cast_sub hle]; push_cast; rfl
      rw [← Int.natAbs_neg, neg_sub, hsub]; simp
    rw [heq]; exact Nat.dvd_sub (dvd_mul_of_dvd_right hy p) (dvd_mul_of_dvd_right hx q)

/-- General rational-slope overlap-strip divisibility: for coprime `p, q ≥ 1` and
`Finset.lcmInterval m k = Finset.lcmInterval n k`, the product of integers in `(m, m + k]`
not divisible by `p` divides `(k - 1)! * lcmUpTo (|q*m - p*n| + max (p*k - q) (q*k - p))`. -/
private theorem nonMultProd_dvd_near_slope {m n k p q : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime p q)
    (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    nonMultProd m k p ∣
      (k - 1).factorial *
        lcmUpTo (Int.natAbs ((q : ℤ) * m - (p : ℤ) * n) + max (p * k - q) (q * k - p)) := by
  have _ := hp; have _ := hq
  by_cases hk : k = 0
  · subst hk; rw [nonMultProd_zero]; exact one_dvd _
  have hk1 : 1 ≤ k := by omega
  set D := Int.natAbs ((q : ℤ) * (m : ℤ) - (p : ℤ) * (n : ℤ)) + max (p * k - q) (q * k - p)
  refine prod_subset_dvd_fac_mul hk1 (lcmUpTo_pos D) (filter_subset _ _) fun r hr x hx => ?_
  have hx' := mem_filter.mp hx
  have hx_mem : x ∈ Ioc m (m + k) := hx'.1
  have hx_ndvd : ¬ (p ∣ x) := hx'.2
  obtain ⟨y, hy_mem, hrx, hry⟩ := exists_partner_pow_dvd hk1 hlcm hr hx_mem
  have hxb := mem_Ioc.mp hx_mem
  have hyb := mem_Ioc.mp hy_mem
  set d := Int.natAbs ((q : ℤ) * (x : ℤ) - (p : ℤ) * (y : ℤ))
  have hd_pos : 0 < d := by
    refine Int.natAbs_pos.mpr fun h0 => ?_
    have hqxy : q * x = p * y := by
      have hz : (q : ℤ) * (x : ℤ) = (p : ℤ) * (y : ℤ) := sub_eq_zero.mp h0
      exact_mod_cast hz
    exact hx_ndvd (hcop.dvd_of_dvd_mul_left ⟨y, hqxy⟩)
  have hd_le : d ≤ D := by
    set i := x - m
    set j := y - n
    have hi1 : 1 ≤ i := by dsimp [i]; omega
    have hik : i ≤ k := by dsimp [i]; omega
    have hj1 : 1 ≤ j := by dsimp [j]; omega
    have hjk : j ≤ k := by dsimp [j]; omega
    have hxi : (x : ℤ) = (m : ℤ) + (i : ℤ) := by dsimp [i]; omega
    have hyj : (y : ℤ) = (n : ℤ) + (j : ℤ) := by dsimp [j]; omega
    have hsplit : (q : ℤ) * (x : ℤ) - (p : ℤ) * (y : ℤ) =
        ((q : ℤ) * (m : ℤ) - (p : ℤ) * (n : ℤ)) + ((q : ℤ) * (i : ℤ) - (p : ℤ) * (j : ℤ)) := by
      rw [hxi, hyj]; ring
    dsimp [d, D]
    rw [hsplit]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ?_ _)
    by_cases hcmp : p * j ≤ q * i
    · have heq : Int.natAbs ((q : ℤ) * (i : ℤ) - (p : ℤ) * (j : ℤ)) = q * i - p * j := by
        have hsub : (q : ℤ) * (i : ℤ) - (p : ℤ) * (j : ℤ) = ((q * i - p * j : ℕ) : ℤ) := by
          rw [Nat.cast_sub hcmp]; push_cast; rfl
        rw [hsub]; simp
      rw [heq]
      have h1 : q * i ≤ q * k := Nat.mul_le_mul_left q hik
      have h2 : p ≤ p * j := Nat.le_mul_of_pos_right p (by omega)
      exact le_trans (by omega : q * i - p * j ≤ q * k - p) (le_max_right _ _)
    · have hle : q * i ≤ p * j := by omega
      have heq : Int.natAbs ((q : ℤ) * (i : ℤ) - (p : ℤ) * (j : ℤ)) = p * j - q * i := by
        have hsub : (p : ℤ) * (j : ℤ) - (q : ℤ) * (i : ℤ) = ((p * j - q * i : ℕ) : ℤ) := by
          rw [Nat.cast_sub hle]; push_cast; rfl
        rw [← Int.natAbs_neg, neg_sub, hsub]; simp
      rw [heq]
      have h1 : p * j ≤ p * k := Nat.mul_le_mul_left p hjk
      have h2 : q ≤ q * i := Nat.le_mul_of_pos_right q (by omega)
      exact le_trans (by omega : p * j - q * i ≤ p * k - q) (le_max_left _ _)
  have hrd : r ^ x.factorization r ∣ d := dvd_natAbs_lin hrx hry
  have hd_mem : d ∈ Ioc 0 (0 + D) := mem_Ioc.mpr ⟨hd_pos, by omega⟩
  have hrlcm : r ^ x.factorization r ∣ lcmUpTo D :=
    dvd_trans hrd (dvd_lcm (f := id) hd_mem)
  exact (hr.pow_dvd_iff_le_factorization (Nat.ne_of_gt (lcmUpTo_pos D))).mp hrlcm

private lemma nonMultProd_ge_pow_card (m k p : ℕ) :
    (m + 1) ^ ((Ioc m (m + k)).filter (fun x => ¬ (p ∣ x))).card ≤ nonMultProd m k p := by
  unfold nonMultProd
  rw [← prod_const]
  refine prod_le_prod' fun x hx => ?_
  have := (mem_Ioc.mp (mem_filter.mp hx).1).1
  omega

private lemma card_nonMult_ge {m k p : ℕ} (hk : 1 ≤ k) (hp : 1 ≤ p) :
    k - 1 - (k - 1) / p ≤ ((Ioc m (m + k)).filter (fun x => ¬ (p ∣ x))).card := by
  have hpart := Finset.card_filter_add_card_filter_not (s := Ioc m (m + k)) (fun x => p ∣ x)
  have hcard : (Ioc m (m + k)).card = k := by rw [Nat.card_Ioc]; omega
  have hbnd : pCnt m k p - 1 ≤ (k - 1) / p := (pCnt_bnds hk (by omega)).2
  unfold pCnt at hbnd
  omega

/-- Numerical near-slope bound for coprime `(p, q)`:
`(m + 1) ^ (k - 1 - (k - 1) / p) ≤ (k - 1)! * lcmUpTo (|q*m - p*n| + max (p*k - q) (q*k - p))`. -/
private theorem near_slope_lower_bound {m n k p q : ℕ}
    (hk : 1 ≤ k) (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime p q)
    (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    (m + 1) ^ (k - 1 - (k - 1) / p) ≤
      (k - 1).factorial *
        lcmUpTo (Int.natAbs ((q : ℤ) * m - (p : ℤ) * n) + max (p * k - q) (q * k - p)) := by
  set D := Int.natAbs ((q : ℤ) * m - (p : ℤ) * n) + max (p * k - q) (q * k - p)
  have hpos : 0 < (k - 1).factorial * lcmUpTo D := mul_pos (factorial_pos _) (lcmUpTo_pos D)
  have hle := Nat.le_of_dvd hpos (nonMultProd_dvd_near_slope hp hq hcop hlcm)
  have hpow : (m + 1) ^ (k - 1 - (k - 1) / p) ≤ nonMultProd m k p :=
    le_trans (Nat.pow_le_pow_right (by omega) (card_nonMult_ge hk hp))
      (nonMultProd_ge_pow_card m k p)
  exact le_trans hpow hle

/-- Exact rational-slope specialization: when `q * m = p * n`,
`(m + 1) ^ (k - 1 - (k - 1) / p) ≤ (k - 1)! * lcmUpTo (max (p * k - q) (q * k - p))`. -/
private theorem exact_slope_bound {m n k p q : ℕ}
    (hk : 1 ≤ k) (hp : 1 ≤ p) (hq : 1 ≤ q) (hcop : Nat.Coprime p q)
    (hslope : q * m = p * n)
    (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    (m + 1) ^ (k - 1 - (k - 1) / p) ≤
      (k - 1).factorial * lcmUpTo (max (p * k - q) (q * k - p)) := by
  have h := near_slope_lower_bound hk hp hq hcop hlcm
  have h0 : Int.natAbs ((q : ℤ) * (m : ℤ) - (p : ℤ) * (n : ℤ)) = 0 := by
    have hz : (q : ℤ) * (m : ℤ) = (p : ℤ) * (n : ℤ) := by exact_mod_cast hslope
    rw [hz, sub_self, Int.natAbs_zero]
  simpa [h0] using h

/-- Pure-`ℕ` Dirichlet approximation theorem via the pigeonhole principle:
for `1 ≤ n ≤ m` and `1 ≤ Q`, there exist coprime `p, q ≥ 1` with `q ≤ Q` and
`|q * m - p * n| * Q < n`. -/
private theorem dirichlet_approx_nat {m n Q : ℕ} (hn : 1 ≤ n) (hQ : 1 ≤ Q) (hnm : n ≤ m) :
    ∃ p q : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ q ≤ Q ∧ Nat.Coprime p q ∧
      Int.natAbs ((q : ℤ) * m - (p : ℤ) * n) * Q < n := by
  let f : ℕ → ℕ := fun a => ((a * m) % n) * Q / n
  have hmaps : ∀ a ∈ range (Q + 1), f a ∈ range Q := by
    intro a _
    rw [mem_range]
    have hmod : (a * m) % n < n := Nat.mod_lt (a * m) (by omega)
    have hmul : ((a * m) % n) * Q < n * Q := Nat.mul_lt_mul_of_pos_right hmod (by omega)
    exact (Nat.div_lt_iff_lt_mul (by omega : 0 < n)).mpr (by rw [mul_comm Q n]; exact hmul)
  have hcard : (range Q).card < (range (Q + 1)).card := by
    rw [card_range, card_range]; omega
  obtain ⟨a1, ha1, a2, ha2, hne, hfeq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [mem_range] at ha1 ha2
  have hpair : ∃ u v : ℕ, u < v ∧ v ≤ Q ∧ f u = f v := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨a1, a2, hlt, by omega, hfeq⟩
    · exact ⟨a2, a1, hgt, by omega, hfeq.symm⟩
  obtain ⟨u, v, huv, hvQ, hfuv⟩ := hpair
  set q0 := v - u
  set r1 := (u * m) % n
  set r2 := (v * m) % n
  set t1 := (u * m) / n
  set t2 := (v * m) / n
  have hq0_pos : 1 ≤ q0 := by dsimp [q0]; omega
  have hq0_le : q0 ≤ Q := by dsimp [q0]; omega
  have ht_le : t1 ≤ t2 := Nat.div_le_div_right (Nat.mul_le_mul_right m (by omega : u ≤ v))
  set p0 := t2 - t1
  have hdiv1 : n * t1 + r1 = u * m := Nat.div_add_mod (u * m) n
  have hdiv2 : n * t2 + r2 = v * m := Nat.div_add_mod (v * m) n
  set b := f u
  have hb1 : n * b ≤ r1 * Q ∧ r1 * Q < n * b + n := by
    have h1 := Nat.div_add_mod (r1 * Q) n
    have h2 := Nat.mod_lt (r1 * Q) (by omega : 0 < n)
    have hbe : (r1 * Q) / n = b := rfl
    rw [hbe] at h1
    omega
  have hb2 : n * b ≤ r2 * Q ∧ r2 * Q < n * b + n := by
    have h1 := Nat.div_add_mod (r2 * Q) n
    have h2 := Nat.mod_lt (r2 * Q) (by omega : 0 < n)
    have hbe : (r2 * Q) / n = b := hfuv.symm
    rw [hbe] at h1
    omega
  have hdiff_r : Int.natAbs ((r2 : ℤ) - (r1 : ℤ)) * Q < n := by
    by_cases hr : r1 ≤ r2
    · have heq : Int.natAbs ((r2 : ℤ) - (r1 : ℤ)) = r2 - r1 := by omega
      rw [heq, Nat.sub_mul]; omega
    · have heq : Int.natAbs ((r2 : ℤ) - (r1 : ℤ)) = r1 - r2 := by omega
      rw [heq, Nat.sub_mul]; omega
  have hrel_z : (q0 : ℤ) * (m : ℤ) - (p0 : ℤ) * (n : ℤ) = (r2 : ℤ) - (r1 : ℤ) := by
    have hq0z : (q0 : ℤ) = (v : ℤ) - (u : ℤ) := by dsimp [q0]; omega
    have hp0z : (p0 : ℤ) = (t2 : ℤ) - (t1 : ℤ) := by dsimp [p0]; omega
    have hd1z : (n : ℤ) * (t1 : ℤ) + (r1 : ℤ) = (u : ℤ) * (m : ℤ) := by exact_mod_cast hdiv1
    have hd2z : (n : ℤ) * (t2 : ℤ) + (r2 : ℤ) = (v : ℤ) * (m : ℤ) := by exact_mod_cast hdiv2
    rw [hq0z, hp0z]
    calc
      ((v : ℤ) - (u : ℤ)) * (m : ℤ) - ((t2 : ℤ) - (t1 : ℤ)) * (n : ℤ)
          = ((v : ℤ) * (m : ℤ) - (n : ℤ) * (t2 : ℤ)) -
              ((u : ℤ) * (m : ℤ) - (n : ℤ) * (t1 : ℤ)) := by ring
      _ = (r2 : ℤ) - (r1 : ℤ) := by linarith
  have happrox0 : Int.natAbs ((q0 : ℤ) * (m : ℤ) - (p0 : ℤ) * (n : ℤ)) * Q < n := by
    rw [hrel_z]; exact hdiff_r
  have hp0_pos : 1 ≤ p0 := by
    have hr2_lt : r2 < n := Nat.mod_lt (v * m) (by omega)
    have hqm_ge : n ≤ q0 * m := by nlinarith
    have hpn_pos : 0 < (p0 : ℤ) * (n : ℤ) := by
      have h1 : (n : ℤ) ≤ (q0 : ℤ) * (m : ℤ) := by exact_mod_cast hqm_ge
      have h2 : (r2 : ℤ) < (n : ℤ) := by exact_mod_cast hr2_lt
      have h3 : (0 : ℤ) ≤ (r1 : ℤ) := Int.natCast_nonneg r1
      linarith
    by_contra hp0_zero
    have hp0_eq : p0 = 0 := by omega
    rw [hp0_eq] at hpn_pos
    simp at hpn_pos
  set g := Nat.gcd p0 q0
  set p := p0 / g
  set q := q0 / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q0 (by omega)
  have hp_mul : p * g = p0 := Nat.div_mul_cancel (Nat.gcd_dvd_left p0 q0)
  have hq_mul : q * g = q0 := Nat.div_mul_cancel (Nat.gcd_dvd_right p0 q0)
  have hp_pos : 1 ≤ p := by
    have : 0 < p := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hp_mul; omega
    omega
  have hq_pos : 1 ≤ q := by
    have : 0 < q := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hq_mul; omega
    omega
  have hq_le : q ≤ Q := le_trans (Nat.div_le_self q0 g) hq0_le
  have hcop : Nat.Coprime p q := Nat.coprime_div_gcd_div_gcd hg_pos
  have happrox : Int.natAbs ((q : ℤ) * (m : ℤ) - (p : ℤ) * (n : ℤ)) * Q < n := by
    have hscale : (q0 : ℤ) * (m : ℤ) - (p0 : ℤ) * (n : ℤ) =
        (g : ℤ) * ((q : ℤ) * (m : ℤ) - (p : ℤ) * (n : ℤ)) := by
      have hpz : (p : ℤ) * (g : ℤ) = (p0 : ℤ) := by exact_mod_cast hp_mul
      have hqz : (q : ℤ) * (g : ℤ) = (q0 : ℤ) := by exact_mod_cast hq_mul
      rw [← hpz, ← hqz]; ring
    have habs_eq : Int.natAbs ((q0 : ℤ) * (m : ℤ) - (p0 : ℤ) * (n : ℤ)) =
        g * Int.natAbs ((q : ℤ) * (m : ℤ) - (p : ℤ) * (n : ℤ)) := by
      rw [hscale, Int.natAbs_mul]; simp
    have hle_abs : Int.natAbs ((q : ℤ) * (m : ℤ) - (p : ℤ) * (n : ℤ)) ≤
        Int.natAbs ((q0 : ℤ) * (m : ℤ) - (p0 : ℤ) * (n : ℤ)) := by
      rw [habs_eq]; exact Nat.le_mul_of_pos_left _ hg_pos
    exact lt_of_le_of_lt (Nat.mul_le_mul_right Q hle_abs) happrox0
  exact ⟨p, q, hp_pos, hq_pos, hq_le, hcop, happrox⟩

/-- Dirichlet slope trichotomy for equal-LCM collisions: for any parameter `Q ≥ 1`,
there exist coprime `p, q ≥ 1` with `q ≤ Q` and `|q*m - p*n| * Q < n` falling into one of
three regimes: above-slope full-LCM transfer, below-slope full-LCM transfer, or
overlap-strip `nonMultProd` transfer. -/
private theorem dirichlet_slope_trichotomy {m n k Q : ℕ}
    (hk : 1 ≤ k) (hn : 1 ≤ n) (hQ : 1 ≤ Q) (hnm : n ≤ m)
    (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    ∃ p q : ℕ, 1 ≤ p ∧ 1 ≤ q ∧ q ≤ Q ∧ Nat.Coprime p q ∧
      Int.natAbs ((q : ℤ) * m - (p : ℤ) * n) * Q < n ∧
      ((p * (n + k) < q * (m + 1) ∧
          k * Nat.choose (m + k) k ≤
            lcmUpTo ((p + q) * (k - 1) + 1) *
              Nat.choose (q * (m + k) - p * (n + 1)) ((p + q) * (k - 1) + 1)) ∨
       (q * (m + k) < p * (n + 1) ∧
          k * Nat.choose (m + k) k ≤
            lcmUpTo ((p + q) * (k - 1) + 1) *
              Nat.choose (p * (n + k) - q * (m + 1)) ((p + q) * (k - 1) + 1)) ∨
       (q * (m + 1) ≤ p * (n + k) ∧ p * (n + 1) ≤ q * (m + k) ∧
          (m + 1) ^ (k - 1 - (k - 1) / p) ≤
            (k - 1).factorial *
              lcmUpTo (Int.natAbs ((q : ℤ) * m - (p : ℤ) * n) +
                max (p * k - q) (q * k - p)))) := by
  obtain ⟨p, q, hp, hq, hqQ, hcop, happrox⟩ := dirichlet_approx_nat hn hQ hnm
  refine ⟨p, q, hp, hq, hqQ, hcop, happrox, ?_⟩
  by_cases hab : p * (n + k) < q * (m + 1)
  · exact Or.inl ⟨hab, slope_above_choose_bound hk hp hq hlcm hab⟩
  · by_cases hbe : q * (m + k) < p * (n + 1)
    · exact Or.inr (Or.inl ⟨hbe, slope_below_choose_bound hk hp hq hlcm hbe⟩)
    · exact Or.inr (Or.inr ⟨by omega, by omega, near_slope_lower_bound hk hp hq hcop hlcm⟩)

-- =============================================================================
-- SECTION 4: BIPARTITE k-ROUGH GCD MATRIX AND MASTER ACTIVE-PAIR BOUND
-- =============================================================================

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

private lemma prod_roughPart_eq_roughPart_lcm {m k : ℕ} (hk : 1 ≤ k) :
    ∏ x ∈ Ioc m (m + k), roughPart k x = roughPart k (Finset.lcmInterval m k) := by
  refine eq_of_fac_eq (prod_pos fun x _ => roughPart_pos k x)
    (roughPart_pos k (Finset.lcmInterval m k)) fun r hr => ?_
  have hpf := congrArg (fun g => g r)
    (factorization_prod (S := Ioc m (m + k)) (g := fun x => roughPart k x)
      (fun x _ => Nat.ne_of_gt (roughPart_pos k x)))
  simp only [Finsupp.finsetSum_apply] at hpf
  rw [hpf, fac_roughPart (lcm_pos m k)]
  by_cases hkr : k < r
  · rw [if_pos hkr]
    by_cases hl0 : (Finset.lcmInterval m k).factorization r = 0
    · rw [hl0]
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [fac_roughPart (mem_Ioc_pos hx), if_pos hkr]
      have hle : x.factorization r ≤ (Finset.lcmInterval m k).factorization r := by
        rw [fac_lcm]; exact le_sup (f := fun z => z.factorization r) hx
      omega
    · obtain ⟨x0, hx0_m, hx0_f⟩ := lcm_ach (s := m) (k := k) (p := r) hk
      rw [Finset.sum_eq_single x0]
      · rw [fac_roughPart (mem_Ioc_pos hx0_m), if_pos hkr, hx0_f]
      · intro x hx hne
        have hdx0 : r ∣ x0 :=
          (hr.dvd_iff_one_le_factorization (Nat.ne_of_gt (mem_Ioc_pos hx0_m))).mpr (by omega)
        have hndx : ¬ (r ∣ x) := fun hdx => hne (unique_mult_gt hkr hx hx0_m hdx hdx0)
        rw [fac_roughPart (mem_Ioc_pos hx), if_pos hkr, factorization_eq_zero_of_not_dvd hndx]
      · intro hnot; exact absurd hx0_m hnot
  · rw [if_neg hkr]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [fac_roughPart (mem_Ioc_pos hx), if_neg hkr]

/-- Closed bipartite component `k`-rough product equality: if `(A, B)` is a closed component
of the `k`-rough GCD matrix on `Ioc m (m + k) × Ioc n (n + k)`, then
`∏ x ∈ A, roughPart k x = ∏ y ∈ B, roughPart k y`. -/
private theorem component_rough_prod_eq {m n k : ℕ} {A B : Finset ℕ}
    (hk : 1 ≤ k) (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hA : A ⊆ Ioc m (m + k)) (hB : B ⊆ Ioc n (n + k))
    (hAB : ∀ x ∈ A, ∀ y ∈ Ioc n (n + k), 1 < gcdEntry k x y → y ∈ B)
    (hBA : ∀ y ∈ B, ∀ x ∈ Ioc m (m + k), 1 < gcdEntry k x y → x ∈ A) :
    ∏ x ∈ A, roughPart k x = ∏ y ∈ B, roughPart k y := by
  calc
    ∏ x ∈ A, roughPart k x
        = ∏ x ∈ A, ∏ y ∈ Ioc n (n + k), gcdEntry k x y :=
            prod_congr rfl fun x hx => (row_gcdEntry_prod hk hlcm (hA hx)).symm
    _ = ∏ x ∈ A, ∏ y ∈ B, gcdEntry k x y := by
          refine prod_congr rfl fun x hx => ?_
          symm
          refine prod_subset hB fun y hy hnot => ?_
          have hpos := gcdEntry_pos k x y
          have hle1 : ¬ (1 < gcdEntry k x y) := fun hgt => hnot (hAB x hx y hy hgt)
          omega
    _ = ∏ y ∈ B, ∏ x ∈ A, gcdEntry k x y := Finset.prod_comm
    _ = ∏ y ∈ B, ∏ x ∈ Ioc m (m + k), gcdEntry k x y := by
          refine prod_congr rfl fun y hy => ?_
          refine prod_subset hA fun x hx hnot => ?_
          have hpos := gcdEntry_pos k x y
          have hle1 : ¬ (1 < gcdEntry k x y) := fun hgt => hnot (hBA y hy x hx hgt)
          omega
    _ = ∏ y ∈ B, roughPart k y :=
          prod_congr rfl fun y hy => col_gcdEntry_prod hk hlcm (hB hy)

/-- Closed bipartite component smooth balance identity:
`(∏ x ∈ A, x) * (∏ y ∈ B, smoothPart k y) = (∏ y ∈ B, y) * (∏ x ∈ A, smoothPart k x)`. -/
private theorem component_smooth_balance {m n k : ℕ} {A B : Finset ℕ}
    (hk : 1 ≤ k) (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hA : A ⊆ Ioc m (m + k)) (hB : B ⊆ Ioc n (n + k))
    (hAB : ∀ x ∈ A, ∀ y ∈ Ioc n (n + k), 1 < gcdEntry k x y → y ∈ B)
    (hBA : ∀ y ∈ B, ∀ x ∈ Ioc m (m + k), 1 < gcdEntry k x y → x ∈ A) :
    (∏ x ∈ A, x) * (∏ y ∈ B, smoothPart k y) =
      (∏ y ∈ B, y) * (∏ x ∈ A, smoothPart k x) := by
  have hA_eq : ∏ x ∈ A, x = (∏ x ∈ A, smoothPart k x) * (∏ x ∈ A, roughPart k x) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun x hx => (smoothPart_mul_roughPart k (mem_Ioc_pos (hA hx))).symm
  have hB_eq : ∏ y ∈ B, y = (∏ y ∈ B, smoothPart k y) * (∏ y ∈ B, roughPart k y) := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun y hy => (smoothPart_mul_roughPart k (mem_Ioc_pos (hB hy))).symm
  have hrough := component_rough_prod_eq hk hlcm hA hB hAB hBA
  rw [hA_eq, hB_eq, hrough]
  ring

/-- Each `k`-rough GCD matrix entry divides the above-slope difference `q * x - p * y`. -/
private theorem gcdEntry_dvd_slope_diff_above {k x y p q : ℕ} (hx : 0 < x) (hy : 0 < y) :
    gcdEntry k x y ∣ q * x - p * y := by
  have hgx : gcdEntry k x y ∣ x := dvd_trans (Nat.gcd_dvd_left _ _) (roughPart_dvd k hx)
  have hgy : gcdEntry k x y ∣ y := dvd_trans (Nat.gcd_dvd_right _ _) (roughPart_dvd k hy)
  exact Nat.dvd_sub (dvd_mul_of_dvd_right hgx q) (dvd_mul_of_dvd_right hgy p)

/-- Each `k`-rough GCD matrix entry divides the below-slope difference `p * y - q * x`. -/
private theorem gcdEntry_dvd_slope_diff_below {k x y p q : ℕ} (hx : 0 < x) (hy : 0 < y) :
    gcdEntry k x y ∣ p * y - q * x := by
  have hgx : gcdEntry k x y ∣ x := dvd_trans (Nat.gcd_dvd_left _ _) (roughPart_dvd k hx)
  have hgy : gcdEntry k x y ∣ y := dvd_trans (Nat.gcd_dvd_right _ _) (roughPart_dvd k hy)
  exact Nat.dvd_sub (dvd_mul_of_dvd_right hgy p) (dvd_mul_of_dvd_right hgx q)

/-- Master active-pair bound: for any disjoint equal-LCM collision `n + k ≤ m`,
`k * (m + k).choose k ≤ (m - n + k - 1) ^ ((activePairs m n k).card + primePi k)`. -/
private theorem active_pairs_choose_bound {m n k : ℕ}
    (hk : 1 ≤ k) (hdisj : n + k ≤ m)
    (hlcm : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    k * Nat.choose (m + k) k ≤
      (m - n + k - 1) ^ ((activePairs m n k).card + primePi k) := by
  have hrough_prod :
      roughPart k (Finset.lcmInterval m k) =
        ∏ xy ∈ activePairs m n k, gcdEntry k xy.1 xy.2 := by
    calc
      roughPart k (Finset.lcmInterval m k)
          = ∏ x ∈ Ioc m (m + k), roughPart k x := (prod_roughPart_eq_roughPart_lcm hk).symm
      _ = ∏ x ∈ Ioc m (m + k), ∏ y ∈ Ioc n (n + k), gcdEntry k x y :=
            prod_congr rfl fun x hx => (row_gcdEntry_prod hk hlcm hx).symm
      _ = ∏ xy ∈ (Ioc m (m + k)) ×ˢ (Ioc n (n + k)), gcdEntry k xy.1 xy.2 := by
            exact (Finset.prod_product (s := Ioc m (m + k)) (t := Ioc n (n + k)) (f := fun xy => gcdEntry k xy.1 xy.2)).symm
      _ = ∏ xy ∈ activePairs m n k, gcdEntry k xy.1 xy.2 := by
            symm
            refine prod_subset (filter_subset _ _) fun xy hxy hnot => ?_
            have hpos := gcdEntry_pos k xy.1 xy.2
            have hle1 : ¬ (1 < gcdEntry k xy.1 xy.2) := fun hgt =>
              hnot (mem_filter.mpr ⟨hxy, hgt⟩)
            omega
  have hrough_le :
      roughPart k (Finset.lcmInterval m k) ≤ (m - n + k - 1) ^ (activePairs m n k).card := by
    rw [hrough_prod]
    calc
      ∏ xy ∈ activePairs m n k, gcdEntry k xy.1 xy.2
          ≤ ∏ _xy ∈ activePairs m n k, (m - n + k - 1) := by
            refine prod_le_prod' fun xy hxy => ?_
            have hmem := mem_product.mp (mem_filter.mp hxy).1
            have hxb := mem_Ioc.mp hmem.1
            have hyb := mem_Ioc.mp hmem.2
            have hdvd : gcdEntry k xy.1 xy.2 ∣ xy.1 - xy.2 := by
              have h := gcdEntry_dvd_slope_diff_above (k := k) (p := 1) (q := 1)
                (mem_Ioc_pos hmem.1) (mem_Ioc_pos hmem.2)
              simpa using h
            exact (Nat.le_of_dvd (by omega) hdvd).trans (by omega)
      _ = (m - n + k - 1) ^ (activePairs m n k).card := by rw [prod_const]
  have hsmooth_le :
      smoothPart k (Finset.lcmInterval m k) ≤ (m - n + k - 1) ^ primePi k := by
    unfold smoothPart
    set S := (Finset.lcmInterval m k).primeFactors.filter (fun p => p ≤ k)
    have hsub : S ⊆ (Ioc 0 k).filter Nat.Prime := by
      intro p hp
      have hp' := mem_filter.mp hp
      have hpp := prime_of_mem_primeFactors hp'.1
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpp.pos, hp'.2⟩, hpp⟩
    have hcard : S.card ≤ primePi k := card_le_card hsub
    have hbase_pos : 1 ≤ m - n + k - 1 := by omega
    calc
      ∏ p ∈ S, p ^ (Finset.lcmInterval m k).factorization p
          ≤ ∏ _p ∈ S, (m - n + k - 1) := by
            refine prod_le_prod' fun p hp => ?_
            have hpp := prime_of_mem_primeFactors (mem_filter.mp hp).1
            obtain ⟨x, hx_mem, hx_fac⟩ := lcm_ach (s := m) (k := k) (p := p) hk
            obtain ⟨y, hy_mem, hy_fac⟩ := lcm_ach (s := n) (k := k) (p := p) hk
            have hqx : p ^ (Finset.lcmInterval m k).factorization p ∣ x := by
              rw [← hx_fac]
              exact (hpp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (mem_Ioc_pos hx_mem))).mpr le_rfl
            have hqy : p ^ (Finset.lcmInterval m k).factorization p ∣ y := by
              rw [hlcm, ← hy_fac]
              exact (hpp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (mem_Ioc_pos hy_mem))).mpr le_rfl
            have hqd : p ^ (Finset.lcmInterval m k).factorization p ∣ x - y :=
              Nat.dvd_sub hqx hqy
            have hxb := mem_Ioc.mp hx_mem
            have hyb := mem_Ioc.mp hy_mem
            exact (Nat.le_of_dvd (by omega) hqd).trans (by omega)
      _ = (m - n + k - 1) ^ S.card := by rw [prod_const]
      _ ≤ (m - n + k - 1) ^ primePi k := Nat.pow_le_pow_right hbase_pos hcard
  calc
    k * Nat.choose (m + k) k
        ≤ Finset.lcmInterval m k := Nat.le_of_dvd (lcm_pos m k) (mul_choose_dvd_lcmInterval hk)
    _ = smoothPart k (Finset.lcmInterval m k) * roughPart k (Finset.lcmInterval m k) :=
          (smoothPart_mul_roughPart k (lcm_pos m k)).symm
    _ ≤ (m - n + k - 1) ^ primePi k * (m - n + k - 1) ^ (activePairs m n k).card :=
          Nat.mul_le_mul hsmooth_le hrough_le
    _ = (m - n + k - 1) ^ ((activePairs m n k).card + primePi k) := by
          rw [← pow_add, add_comm (primePi k)]

end Erdos677Wall2SlopeAndMatrix

def H1 : Prop :=
  ∀ k m n : ℕ, 29 ≤ k → n + k ≤ m → 324 * k ≤ m → min (4 * k ^ 2) (2 ^ 32) < m → m < 2 ^ 64 →
    2 * (k * m) ^ 2 < 81 * (m - n) ^ 4 →
    177 * k < 25 * (m - n) →
    k * Nat.choose (m + k) k ≤
      (m - n + k - 1) ^
        (((Finset.Ioc m (m + k) ×ˢ Finset.Ioc n (n + k)).filter
            (fun xy => 1 < Nat.gcd (∏ p ∈ (xy.1.primeFactors.filter (fun p => k < p)), p ^ xy.1.factorization p)
              (∏ p ∈ (xy.2.primeFactors.filter (fun p => k < p)), p ^ xy.2.factorization p))).card +
         ((Finset.Ioc 0 k).filter Nat.Prime).card) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

def H2 : Prop :=
  ∀ k m n : ℕ, 29 ≤ k → n + k ≤ m → 324 * k ≤ m → min (4 * k ^ 2) (2 ^ 32) < m → 2 ^ 64 ≤ m →
    2 * (k * m) ^ 2 < 81 * (m - n) ^ 4 →
    177 * k < 25 * (m - n) →
    k * Nat.choose (m + k) k ≤
      (m - n + k - 1) ^
        (((Finset.Ioc m (m + k) ×ˢ Finset.Ioc n (n + k)).filter
            (fun xy => 1 < Nat.gcd (∏ p ∈ (xy.1.primeFactors.filter (fun p => k < p)), p ^ xy.1.factorization p)
              (∏ p ∈ (xy.2.primeFactors.filter (fun p => k < p)), p ^ xy.2.factorization p))).card +
         ((Finset.Ioc 0 k).filter Nat.Prime).card) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2.H2 := by
  intro h1 h2 k m n hk hmn h324 hstrip hq _hqd hlin heq
  have hact := Erdos677Wall2SlopeAndMatrix.active_pairs_choose_bound (by omega) hmn heq
  have hact' : k * Nat.choose (m + k) k ≤
      (m - n + k - 1) ^
        (((Finset.Ioc m (m + k) ×ˢ Finset.Ioc n (n + k)).filter
            (fun xy => 1 < Nat.gcd (∏ p ∈ (xy.1.primeFactors.filter (fun p => k < p)), p ^ xy.1.factorization p)
              (∏ p ∈ (xy.2.primeFactors.filter (fun p => k < p)), p ^ xy.2.factorization p))).card +
         ((Finset.Ioc 0 k).filter Nat.Prime).card) := by
    convert hact using 2
    unfold Erdos677Wall2SlopeAndMatrix.activePairs Erdos677Wall2SlopeAndMatrix.gcdEntry Erdos677Wall2SlopeAndMatrix.roughPart Erdos677Wall2SlopeAndMatrix.primePi
    congr 1
  by_cases hm64 : m < 2 ^ 64
  · exact h1 k m n hk hmn h324 hstrip hm64 hq hlin hact' heq
  · exact h2 k m n hk hmn h324 hstrip (Nat.le_of_not_lt hm64) hq hlin hact' heq

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2_H2_R2
