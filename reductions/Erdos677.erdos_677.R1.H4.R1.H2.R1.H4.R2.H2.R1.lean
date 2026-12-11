/-
Erdős Problem #677 — High-m Wall 2 Bilinear Defect, Ratio Upper Bound, and Largest Prime Factor Bound
Author: Ethan Cheung (@Ethan-prog-netizen)
-/
import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2
import Mathlib

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2_H2_R1


-- Credit: Ethan Cheung (@Ethan-prog-netizen)
-- Target pin: FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1

/-!
# Erdos Problem #677: Bilinear Defect Divisibility, Linear Gap Bounds, and Ratio-3 Cutoff in Pure Nat

Completely elementary, unconditional, pure-`ℕ` formalization in Lean 4.33.1
(zero `Real`, zero `log`, zero prime lists):

1. `mul_choose_dvd_lcmInterval`:
   `k * Nat.choose (s + k) k ∣ Finset.lcmInterval s k` (`1 ≤ k`).
2. `lcmInterval_dvd_lcmUpTo_mul_choose`:
   `Finset.lcmInterval s k ∣ Finset.lcmInterval 0 k * Nat.choose (s + k) k` (`1 ≤ k`).
3. `defect_ratio_mul_dvd`:
   If `Finset.lcmInterval m k = Finset.lcmInterval n k`, `1 ≤ k`, `n < m`, then
   `∃ a b : ℕ, 1 ≤ b ∧ b < a ∧ Nat.Coprime a b ∧`
   `b * Nat.choose (m + k) k = a * Nat.choose (n + k) k ∧ k * a * b ∣ Finset.lcmInterval 0 k`.
4. `bernoulli_nat_bound`:
   `(x - k * y) * (x + y) ^ k ≤ x ^ (k + 1)` whenever `k * y ≤ x`.
5. `high_m_linear_gap_bound_n`:
   `(n + 1) ^ 2 ≤ 2 * k * Finset.lcmInterval 0 k * (m - n) ^ 2`.
6. `high_m_linear_gap_bound_m`:
   `k * (m + 1) ^ 2 ≤ 2 * (k + 1) ^ 2 * Finset.lcmInterval 0 k * (m - n) ^ 2`.
7. `ratio_upper_bound` and `ratio_lt_three`:
   `k * (m + k) ^ k ≤ Finset.lcmInterval 0 k * (n + k) ^ k`, and
   `m + k < 3 * (n + k)` for `2 ≤ k` given `Finset.lcmInterval 0 k ≤ 3 ^ k`.
8. `largest_prime_factor_le_gap`:
   If `n + k ≤ m`, `Finset.lcmInterval m k = Finset.lcmInterval n k`, `p.Prime`,
   and `p ∣ Finset.lcmInterval m k`, then `p ≤ (m - n) + k - 1`.
-/

namespace Erdos677BilinearDefectAndRatio3

open Finset Nat

-- =============================================================================
-- SECTION 1: CORE DEFINITIONS AND INTERVAL / VALUATION HELPERS
-- =============================================================================

/-- Product of the `k` consecutive positive integers in `Ioc s (s + k)`. -/
private def B (k s : ℕ) : ℕ := ∏ i ∈ Ioc s (s + k), i

/-- Quotient of the interval product by the interval LCM. -/
private def Q (k s : ℕ) : ℕ := B k s / Finset.lcmInterval s k

/-- Number of multiples of `q` in `Ioc s (s + k)`. -/
private def pCnt (s k q : ℕ) : ℕ := #{x ∈ Ioc s (s + k) | q ∣ x}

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

private lemma lcmUpTo_dvd_fac (k : ℕ) : Finset.lcmInterval 0 k ∣ k.factorial := by
  rw [← B_zero_right k]; exact lcm_dvd_B k 0

private lemma dvd_lcmUpTo {k a : ℕ} (ha1 : 1 ≤ a) (hak : a ≤ k) :
    a ∣ Finset.lcmInterval 0 k :=
  dvd_lcm (f := id) (mem_Ioc.mpr ⟨by omega, by omega⟩)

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
  have hc : #{x ∈ Ioc 0 (s + k) | q ∣ x} =
      #{x ∈ Ioc 0 s | q ∣ x} + #{x ∈ Ioc s (s + k) | q ∣ x} := by
    rw [← card_union_of_disjoint (hdj.mono (filter_subset _ _) (filter_subset _ _))]
    congr 1; ext x; simp only [mem_filter, mem_union, hsp]; tauto
  have := Ioc_filter_dvd_card_eq_div (s + k) q
  have := Ioc_filter_dvd_card_eq_div s q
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

private lemma block_quotient_divisors {k s : ℕ} (hk : 1 ≤ k) :
    (k.factorial / Finset.lcmInterval 0 k) ∣ Q k s ∧
    Q k s ∣ (k - 1).factorial ∧
    ∃ t_s : ℕ, Q k s = (k.factorial / Finset.lcmInterval 0 k) * t_s ∧
      t_s ∣ (Finset.lcmInterval 0 k / k) := by
  have hQ0 : Q k 0 = k.factorial / Finset.lcmInterval 0 k := by
    unfold Q; rw [B_zero_right k]
  have hd1 : (k.factorial / Finset.lcmInterval 0 k) ∣ Q k s := by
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
  obtain ⟨t_s, ht⟩ := hd1
  have hpe : (k.factorial / Finset.lcmInterval 0 k) * (Finset.lcmInterval 0 k / k) =
      (k - 1).factorial := by
    have hf : k * (k - 1).factorial = k.factorial := by
      cases k with
      | zero => omega
      | succ m => simpa [factorial_succ]
    refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (lcm_pos 0 k) (by omega : 0 < k)) ?_
    calc
      ((k.factorial / Finset.lcmInterval 0 k) * (Finset.lcmInterval 0 k / k)) *
          (Finset.lcmInterval 0 k * k)
          = ((k.factorial / Finset.lcmInterval 0 k) * Finset.lcmInterval 0 k) *
              ((Finset.lcmInterval 0 k / k) * k) := by ring
      _ = k.factorial * Finset.lcmInterval 0 k := by
            rw [Nat.div_mul_cancel (lcmUpTo_dvd_fac k),
                Nat.div_mul_cancel (dvd_lcmUpTo hk le_rfl)]
      _ = (k - 1).factorial * (Finset.lcmInterval 0 k * k) := by rw [← hf]; ring
  have hQ0p : 0 < k.factorial / Finset.lcmInterval 0 k := by rw [← hQ0]; exact Q_pos k 0
  exact ⟨⟨t_s, ht⟩, hd2, t_s, ht,
    (Nat.mul_dvd_mul_iff_left hQ0p).mp (by rw [← ht, hpe]; exact hd2)⟩

private lemma B_strictMono_of_pos {m n k : ℕ} (hk : 1 ≤ k) (hnm : n < m) :
    B k n < B k m := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; rw [B_succ, B_succ, B_zero, B_zero]; omega
    · rw [B_succ, B_succ]
      calc
        (n + k + 1) * B k n < (m + k + 1) * B k n :=
          Nat.mul_lt_mul_of_pos_right (by omega) (B_pos k n)
        _ < (m + k + 1) * B k m :=
          Nat.mul_lt_mul_of_pos_left (ih (by omega)) (by omega)

private lemma choose_lt_choose_of_lt {m n k : ℕ} (hk : 1 ≤ k) (hnm : n < m) :
    Nat.choose (n + k) k < Nat.choose (m + k) k := by
  have hB := B_strictMono_of_pos hk hnm
  rw [← fac_mul_choose_eq_B, ← fac_mul_choose_eq_B] at hB
  exact Nat.lt_of_mul_lt_mul_left hB

-- =============================================================================
-- SECTION 2: BINOMIAL-LCM DIVISIBILITY SANDWICH (THEOREMS 1 AND 2)
-- =============================================================================

/-- Theorem 1: `k * Nat.choose (s + k) k ∣ Finset.lcmInterval s k` for all `1 ≤ k`. -/
private theorem mul_choose_dvd_lcmInterval {s k : ℕ} (hk : 1 ≤ k) :
    k * Nat.choose (s + k) k ∣ Finset.lcmInterval s k := by
  obtain ⟨_, hd2, _⟩ := block_quotient_divisors (k := k) (s := s) hk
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

/-- Theorem 2: `Finset.lcmInterval s k ∣ Finset.lcmInterval 0 k * Nat.choose (s + k) k`
for all `1 ≤ k`. -/
private theorem lcmInterval_dvd_lcmUpTo_mul_choose {s k : ℕ} (hk : 1 ≤ k) :
    Finset.lcmInterval s k ∣ Finset.lcmInterval 0 k * Nat.choose (s + k) k := by
  obtain ⟨hd1, _, _⟩ := block_quotient_divisors (k := k) (s := s) hk
  obtain ⟨t, ht⟩ := hd1
  refine (Nat.mul_dvd_mul_iff_left (Nat.factorial_pos k)).mp ⟨t, ?_⟩
  calc
    k.factorial * (Finset.lcmInterval 0 k * Nat.choose (s + k) k)
        = Finset.lcmInterval 0 k * (k.factorial * Nat.choose (s + k) k) := by ring
    _ = Finset.lcmInterval 0 k * B k s := by rw [fac_mul_choose_eq_B]
    _ = Finset.lcmInterval 0 k * (Q k s * Finset.lcmInterval s k) := by rw [Q_mul_lcm]
    _ = ((k.factorial / Finset.lcmInterval 0 k) * Finset.lcmInterval 0 k) *
          Finset.lcmInterval s k * t := by rw [ht]; ring
    _ = k.factorial * Finset.lcmInterval s k * t := by
          rw [Nat.div_mul_cancel (lcmUpTo_dvd_fac k)]

-- =============================================================================
-- SECTION 3: BILINEAR DEFECT DIVISIBILITY (THEOREM 3)
-- =============================================================================

private lemma defect_eq {k s t : ℕ}
    (hQ : Q k s = (k.factorial / Finset.lcmInterval 0 k) * t) :
    t * Finset.lcmInterval s k = Finset.lcmInterval 0 k * Nat.choose (s + k) k := by
  have hQ0 : Q k 0 = k.factorial / Finset.lcmInterval 0 k := by
    unfold Q; rw [B_zero_right k]
  have hQ0_pos : 0 < k.factorial / Finset.lcmInterval 0 k := by
    rw [← hQ0]; exact Q_pos k 0
  refine Nat.eq_of_mul_eq_mul_left hQ0_pos ?_
  calc
    (k.factorial / Finset.lcmInterval 0 k) * (t * Finset.lcmInterval s k)
        = Q k s * Finset.lcmInterval s k := by rw [hQ]; ring
    _ = B k s := Q_mul_lcm k s
    _ = k.factorial * Nat.choose (s + k) k := (fac_mul_choose_eq_B k s).symm
    _ = ((k.factorial / Finset.lcmInterval 0 k) * Finset.lcmInterval 0 k) *
          Nat.choose (s + k) k := by rw [Nat.div_mul_cancel (lcmUpTo_dvd_fac k)]
    _ = (k.factorial / Finset.lcmInterval 0 k) *
          (Finset.lcmInterval 0 k * Nat.choose (s + k) k) := by ring

/-- Theorem 3: Bilinear defect ratio divisibility.
For any equal-LCM collision `Finset.lcmInterval m k = Finset.lcmInterval n k` with `1 ≤ k`
and `n < m`, the reduced binomial ratio `a / b = C(m + k, k) / C(n + k, k)` satisfies
`k * a * b ∣ Finset.lcmInterval 0 k`. -/
private theorem defect_ratio_mul_dvd {m n k : ℕ} (hk : 1 ≤ k) (hnm : n < m)
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    ∃ a b : ℕ, 1 ≤ b ∧ b < a ∧ Nat.Coprime a b ∧
      b * Nat.choose (m + k) k = a * Nat.choose (n + k) k ∧
      k * a * b ∣ Finset.lcmInterval 0 k := by
  obtain ⟨_, _, tm, hQm, htm_dvd⟩ := block_quotient_divisors (k := k) (s := m) hk
  obtain ⟨_, _, tn, hQn, htn_dvd⟩ := block_quotient_divisors (k := k) (s := n) hk
  have htm_eq := defect_eq hQm
  have htn_eq := defect_eq hQn
  have htm_pos : 0 < tm := by
    have hpos := mul_pos (lcm_pos 0 k) (Nat.choose_pos (by omega : k ≤ m + k))
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at htm_eq; omega
  have htn_pos : 0 < tn := by
    have hpos := mul_pos (lcm_pos 0 k) (Nat.choose_pos (by omega : k ≤ n + k))
    exact Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at htn_eq; omega
  have hcross : tn * Nat.choose (m + k) k = tm * Nat.choose (n + k) k := by
    refine Nat.eq_of_mul_eq_mul_left (lcm_pos 0 k) ?_
    calc
      Finset.lcmInterval 0 k * (tn * Nat.choose (m + k) k)
          = tn * (Finset.lcmInterval 0 k * Nat.choose (m + k) k) := by ring
      _ = tn * (tm * Finset.lcmInterval m k) := by rw [← htm_eq]
      _ = tm * (tn * Finset.lcmInterval n k) := by rw [heq]; ring
      _ = tm * (Finset.lcmInterval 0 k * Nat.choose (n + k) k) := by rw [htn_eq]
      _ = Finset.lcmInterval 0 k * (tm * Nat.choose (n + k) k) := by ring
  set g := Nat.gcd tm tn
  set a := tm / g
  set b := tn / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left tn htm_pos
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg_pos
  have ha_mul : a * g = tm := Nat.div_mul_cancel (Nat.gcd_dvd_left tm tn)
  have hb_mul : b * g = tn := Nat.div_mul_cancel (Nat.gcd_dvd_right tm tn)
  have hb1 : 1 ≤ b := by
    have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hb_mul; omega
    omega
  have hrel : b * Nat.choose (m + k) k = a * Nat.choose (n + k) k := by
    refine Nat.eq_of_mul_eq_mul_left hg_pos ?_
    calc
      g * (b * Nat.choose (m + k) k) = (b * g) * Nat.choose (m + k) k := by ring
      _ = tn * Nat.choose (m + k) k := by rw [hb_mul]
      _ = tm * Nat.choose (n + k) k := hcross
      _ = (a * g) * Nat.choose (n + k) k := by rw [ha_mul]
      _ = g * (a * Nat.choose (n + k) k) := by ring
  have hba : b < a := by
    have hch_lt := choose_lt_choose_of_lt hk hnm
    have hmul_lt : b * Nat.choose (n + k) k < a * Nat.choose (n + k) k := by
      rw [← hrel]
      exact Nat.mul_lt_mul_of_pos_left hch_lt (by omega)
    exact Nat.lt_of_mul_lt_mul_right hmul_lt
  have ha_dvd : a ∣ Finset.lcmInterval 0 k / k := dvd_trans ⟨g, ha_mul.symm⟩ htm_dvd
  have hb_dvd : b ∣ Finset.lcmInterval 0 k / k := dvd_trans ⟨g, hb_mul.symm⟩ htn_dvd
  have hab_dvd_div : a * b ∣ Finset.lcmInterval 0 k / k :=
    hcop.mul_dvd_of_dvd_of_dvd ha_dvd hb_dvd
  have hkab_dvd : k * a * b ∣ Finset.lcmInterval 0 k := by
    have hmul := Nat.mul_dvd_mul_left k hab_dvd_div
    have hk_eq : k * (Finset.lcmInterval 0 k / k) = Finset.lcmInterval 0 k := by
      rw [mul_comm, Nat.div_mul_cancel (dvd_lcmUpTo hk le_rfl)]
    rw [hk_eq, ← mul_assoc] at hmul
    exact hmul
  exact ⟨a, b, hb1, hba, hcop, hrel, hkab_dvd⟩

-- =============================================================================
-- SECTION 4: PURE-NAT BERNOULLI INEQUALITY (THEOREM 4)
-- =============================================================================

/-- Theorem 4: Pure-`ℕ` Bernoulli bound:
`(x - k * y) * (x + y) ^ k ≤ x ^ (k + 1)` whenever `k * y ≤ x`. -/
private theorem bernoulli_nat_bound (x y k : ℕ) (h : k * y ≤ x) :
    (x - k * y) * (x + y) ^ k ≤ x ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hky : (k + 1) * y = k * y + y := by ring
    have hk : k * y ≤ x := by rw [hky] at h; omega
    have hstep : (x - (k + 1) * y) * (x + y) ≤ (x - k * y) * x := by
      have h1 : x - k * y = (x - (k + 1) * y) + y := by rw [hky] at h ⊢; omega
      have h2 : x - (k + 1) * y ≤ x := Nat.sub_le _ _
      rw [h1]
      nlinarith
    calc
      (x - (k + 1) * y) * (x + y) ^ (k + 1)
          = ((x - (k + 1) * y) * (x + y)) * (x + y) ^ k := by rw [_root_.pow_succ']; ring
      _ ≤ ((x - k * y) * x) * (x + y) ^ k := Nat.mul_le_mul_right _ hstep
      _ = x * ((x - k * y) * (x + y) ^ k) := by ring
      _ ≤ x * x ^ (k + 1) := Nat.mul_le_mul_left x (ih hk)
      _ = x ^ (k + 2) := by ring

-- =============================================================================
-- SECTION 5: HIGH-m LINEAR GAP BOUNDS (THEOREMS 5 AND 6)
-- =============================================================================

private lemma B_mul_pow_le_pow_mul_B (m n k : ℕ) (hnm : n ≤ m) :
    B k m * (n + 1) ^ k ≤ (n + 1 + (m - n)) ^ k * B k n := by
  induction k with
  | zero => simp [B_zero]
  | succ k ih =>
    rw [B_succ, B_succ, _root_.pow_succ', _root_.pow_succ']
    have hfac : (m + k + 1) * (n + 1) ≤ (n + 1 + (m - n)) * (n + k + 1) := by
      have hm : m = n + (m - n) := (Nat.add_sub_of_le hnm).symm
      rw [hm]
      have hdiff : (n + 1 + (m - n)) * (n + k + 1) = (n + (m - n) + k + 1) * (n + 1) + k * (m - n) := by ring
      rw [Nat.add_sub_cancel_left, hdiff]; exact Nat.le_add_right _ _
    calc
      (m + k + 1) * B k m * ((n + 1) * (n + 1) ^ k)
          = ((m + k + 1) * (n + 1)) * (B k m * (n + 1) ^ k) := by ring
      _ ≤ ((n + 1 + (m - n)) * (n + k + 1)) * ((n + 1 + (m - n)) ^ k * B k n) :=
            Nat.mul_le_mul hfac ih
      _ = (n + 1 + (m - n)) * (n + 1 + (m - n)) ^ k * ((n + k + 1) * B k n) := by ring

/-- Theorem 5: High-`m` linear gap bound on `n + 1`:
`(n + 1) ^ 2 ≤ 2 * k * Finset.lcmInterval 0 k * (m - n) ^ 2`. -/
private theorem high_m_linear_gap_bound_n {m n k : ℕ} (hk : 1 ≤ k) (hnm : n < m)
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    (n + 1) ^ 2 ≤ 2 * k * Finset.lcmInterval 0 k * (m - n) ^ 2 := by
  obtain ⟨a, b, hb1, hba, _, hrel, hkab_dvd⟩ := defect_ratio_mul_dvd hk hnm heq
  have hkab_le : k * a * b ≤ Finset.lcmInterval 0 k := Nat.le_of_dvd (lcm_pos 0 k) hkab_dvd
  have h2k_le : 2 * k ≤ Finset.lcmInterval 0 k := by
    have h2 : 2 ≤ a * b := by nlinarith
    have h2k : 2 * k ≤ k * a * b := by
      calc 2 * k = k * 2 := by ring
        _ ≤ k * (a * b) := Nat.mul_le_mul_left k h2
        _ = k * a * b := by ring
    omega
  set d := m - n
  by_cases hkd : n + 1 ≤ k * d
  · calc
      (n + 1) ^ 2 ≤ (k * d) ^ 2 := Nat.pow_le_pow_left hkd 2
      _ = k * k * d ^ 2 := by ring
      _ ≤ 2 * k * (2 * k) * d ^ 2 := Nat.mul_le_mul_right _ (by nlinarith)
      _ ≤ 2 * k * Finset.lcmInterval 0 k * d ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2k_le)
  · have hkd_le : k * d ≤ n + 1 := by omega
    have hbB : b * B k m = a * B k n := by
      rw [← fac_mul_choose_eq_B, ← fac_mul_choose_eq_B]
      calc
        b * (k.factorial * Nat.choose (m + k) k)
            = k.factorial * (b * Nat.choose (m + k) k) := by ring
        _ = k.factorial * (a * Nat.choose (n + k) k) := by rw [hrel]
        _ = a * (k.factorial * Nat.choose (n + k) k) := by ring
    have hpow : a * (n + 1) ^ k ≤ b * (n + 1 + d) ^ k := by
      refine Nat.le_of_mul_le_mul_right ?_ (B_pos k n)
      calc
        a * (n + 1) ^ k * B k n = (a * B k n) * (n + 1) ^ k := by ring
        _ = b * (B k m * (n + 1) ^ k) := by rw [← hbB]; ring
        _ ≤ b * ((n + 1 + d) ^ k * B k n) :=
              Nat.mul_le_mul_left b (B_mul_pow_le_pow_mul_B m n k (by omega))
        _ = b * (n + 1 + d) ^ k * B k n := by ring
    have hlin_sub : a * (n + 1 - k * d) ≤ b * (n + 1) := by
      refine Nat.le_of_mul_le_mul_right (c := (n + 1) ^ k) ?_ (Nat.pow_pos (by omega : 0 < n + 1))
      calc
        a * (n + 1 - k * d) * (n + 1) ^ k
            = (n + 1 - k * d) * (a * (n + 1) ^ k) := by ring
        _ ≤ (n + 1 - k * d) * (b * (n + 1 + d) ^ k) := Nat.mul_le_mul_left _ hpow
        _ = b * ((n + 1 - k * d) * (n + 1 + d) ^ k) := by ring
        _ ≤ b * (n + 1) ^ (k + 1) :=
              Nat.mul_le_mul_left b (bernoulli_nat_bound (n + 1) d k hkd_le)
        _ = b * (n + 1) * (n + 1) ^ k := by rw [_root_.pow_succ']; ring
    have hsub_eq : (n + 1 - k * d) + k * d = n + 1 := Nat.sub_add_cancel hkd_le
    have hab_eq : (a - b) + b = a := Nat.sub_add_cancel (by omega)
    have hdiff : (a - b) * (n + 1) ≤ a * k * d := by nlinarith
    by_cases h2b : 2 * b ≤ a
    · have hn1 : n + 1 ≤ 2 * k * d := by nlinarith
      calc
        (n + 1) ^ 2 ≤ (2 * k * d) ^ 2 := Nat.pow_le_pow_left hn1 2
        _ = 2 * k * (2 * k) * d ^ 2 := by ring
        _ ≤ 2 * k * Finset.lcmInterval 0 k * d ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2k_le)
    · have hn1 : n + 1 ≤ a * k * d := by nlinarith
      calc
        (n + 1) ^ 2 ≤ (a * k * d) ^ 2 := Nat.pow_le_pow_left hn1 2
        _ = a * (k * a) * k * d ^ 2 := by ring
        _ ≤ (2 * b) * (k * a) * k * d ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
        _ = 2 * k * (k * a * b) * d ^ 2 := by ring
        _ ≤ 2 * k * Finset.lcmInterval 0 k * d ^ 2 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hkab_le)

/-- Theorem 6: High-`m` linear gap bound on `m + 1`:
`k * (m + 1) ^ 2 ≤ 2 * (k + 1) ^ 2 * Finset.lcmInterval 0 k * (m - n) ^ 2`. -/
private theorem high_m_linear_gap_bound_m {m n k : ℕ} (hk : 1 ≤ k) (hnm : n < m)
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    k * (m + 1) ^ 2 ≤ 2 * (k + 1) ^ 2 * Finset.lcmInterval 0 k * (m - n) ^ 2 := by
  have hn := high_m_linear_gap_bound_n hk hnm heq
  have hk_le : k ≤ Finset.lcmInterval 0 k :=
    Nat.le_of_dvd (lcm_pos 0 k) (dvd_lcmUpTo hk le_rfl)
  set d := m - n
  have hm_eq : m + 1 = (n + 1) + d := by omega
  have hcs : k * ((n + 1) + d) ^ 2 ≤ (k + 1) * ((n + 1) ^ 2 + k * d ^ 2) := by
    by_cases hcmp : n + 1 ≤ k * d
    · set t := k * d - (n + 1)
      have ht : k * d = (n + 1) + t := (Nat.add_sub_of_le hcmp).symm
      have hid : (k + 1) * ((n + 1) ^ 2 + k * d ^ 2) = k * ((n + 1) + d) ^ 2 + t ^ 2 := by
        have h1 : (k + 1) * ((n + 1) ^ 2 + k * d ^ 2) + 2 * (n + 1) * (k * d) =
            k * ((n + 1) + d) ^ 2 + (n + 1) ^ 2 + (k * d) ^ 2 := by ring
        rw [ht] at h1
        have h2 : (n + 1) ^ 2 + ((n + 1) + t) ^ 2 =
            2 * (n + 1) * ((n + 1) + t) + t ^ 2 := by ring
        linarith
      omega
    · set t := (n + 1) - k * d
      have ht : n + 1 = k * d + t := (Nat.add_sub_of_le (by omega)).symm
      have hid : (k + 1) * ((n + 1) ^ 2 + k * d ^ 2) = k * ((n + 1) + d) ^ 2 + t ^ 2 := by
        rw [ht]; ring
      omega
  rw [hm_eq]
  calc
    k * ((n + 1) + d) ^ 2
        ≤ (k + 1) * ((n + 1) ^ 2 + k * d ^ 2) := hcs
    _ ≤ (k + 1) * (2 * k * Finset.lcmInterval 0 k * d ^ 2 + k * d ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right hn _)
    _ = (k + 1) * (2 * k * Finset.lcmInterval 0 k + k) * d ^ 2 := by ring
    _ ≤ (k + 1) * (2 * k * Finset.lcmInterval 0 k + 2 * Finset.lcmInterval 0 k) * d ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_left (by omega) _))
    _ = 2 * (k + 1) ^ 2 * Finset.lcmInterval 0 k * d ^ 2 := by ring

-- =============================================================================
-- SECTION 6: RATIO UPPER BOUND AND RATIO-3 CUTOFF (THEOREM 7)
-- =============================================================================

private lemma pow_mul_B_le_pow_mul_B_aux (m n K k : ℕ) (hnm : n ≤ m) (hkK : k ≤ K) :
    (m + K) ^ k * B k n ≤ (n + K) ^ k * B k m := by
  induction k with
  | zero => simp [B_zero]
  | succ k ih =>
    rw [B_succ, B_succ, _root_.pow_succ', _root_.pow_succ']
    have hfac : (m + K) * (n + k + 1) ≤ (n + K) * (m + k + 1) := by
      have hm : m = n + (m - n) := (Nat.add_sub_of_le hnm).symm
      have hK : K = (k + 1) + (K - (k + 1)) := (Nat.add_sub_of_le hkK).symm
      rw [hm, hK]; nlinarith
    calc
      (m + K) * (m + K) ^ k * ((n + k + 1) * B k n)
          = ((m + K) * (n + k + 1)) * ((m + K) ^ k * B k n) := by ring
      _ ≤ ((n + K) * (m + k + 1)) * ((n + K) ^ k * B k m) :=
            Nat.mul_le_mul hfac (ih (by omega))
      _ = (n + K) * (n + K) ^ k * ((m + k + 1) * B k m) := by ring

/-- Theorem 7: Upper bound on `(m + k) / (n + k)` in pure `ℕ`:
`k * (m + k) ^ k ≤ Finset.lcmInterval 0 k * (n + k) ^ k`. -/
private theorem ratio_upper_bound {m n k : ℕ} (hk : 1 ≤ k) (hnm : n ≤ m)
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    k * (m + k) ^ k ≤ Finset.lcmInterval 0 k * (n + k) ^ k := by
  have hd1 := mul_choose_dvd_lcmInterval (s := m) hk
  rw [heq] at hd1
  have hd2 := lcmInterval_dvd_lcmUpTo_mul_choose (s := n) hk
  have hch_le : k * Nat.choose (m + k) k ≤ Finset.lcmInterval 0 k * Nat.choose (n + k) k :=
    Nat.le_of_dvd (mul_pos (lcm_pos 0 k) (Nat.choose_pos (by omega))) (dvd_trans hd1 hd2)
  have hB_le : k * B k m ≤ Finset.lcmInterval 0 k * B k n := by
    rw [← fac_mul_choose_eq_B, ← fac_mul_choose_eq_B]
    calc
      k * (k.factorial * Nat.choose (m + k) k)
          = k.factorial * (k * Nat.choose (m + k) k) := by ring
      _ ≤ k.factorial * (Finset.lcmInterval 0 k * Nat.choose (n + k) k) :=
            Nat.mul_le_mul_left _ hch_le
      _ = Finset.lcmInterval 0 k * (k.factorial * Nat.choose (n + k) k) := by ring
  refine Nat.le_of_mul_le_mul_right ?_ (B_pos k n)
  calc
    k * (m + k) ^ k * B k n = k * ((m + k) ^ k * B k n) := by ring
    _ ≤ k * ((n + k) ^ k * B k m) :=
          Nat.mul_le_mul_left k (pow_mul_B_le_pow_mul_B_aux m n k k hnm le_rfl)
    _ = (n + k) ^ k * (k * B k m) := by ring
    _ ≤ (n + k) ^ k * (Finset.lcmInterval 0 k * B k n) := Nat.mul_le_mul_left _ hB_le
    _ = Finset.lcmInterval 0 k * (n + k) ^ k * B k n := by ring

/-- Corollary of Theorem 7: For `2 ≤ k`, given `Finset.lcmInterval 0 k ≤ 3 ^ k`,
any equal-LCM collision with `n ≤ m` satisfies `m + k < 3 * (n + k)`. -/
private theorem ratio_lt_three {m n k : ℕ} (hk : 2 ≤ k) (hnm : n ≤ m)
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hJ : Finset.lcmInterval 0 k ≤ 3 ^ k) :
    m + k < 3 * (n + k) := by
  have hrub := ratio_upper_bound (by omega : 1 ≤ k) hnm heq
  have hpow_pos : 0 < (m + k) ^ k := Nat.pow_pos (by omega)
  have hlt : (m + k) ^ k < (3 * (n + k)) ^ k := by
    calc
      (m + k) ^ k < 2 * (m + k) ^ k := by omega
      _ ≤ k * (m + k) ^ k := Nat.mul_le_mul_right _ hk
      _ ≤ Finset.lcmInterval 0 k * (n + k) ^ k := hrub
      _ ≤ 3 ^ k * (n + k) ^ k := Nat.mul_le_mul_right _ hJ
      _ = (3 * (n + k)) ^ k := (mul_pow 3 (n + k) k).symm
  by_contra hge
  have hle : 3 * (n + k) ≤ m + k := by omega
  have hpow_ge : (3 * (n + k)) ^ k ≤ (m + k) ^ k := Nat.pow_le_pow_left hle k
  omega

-- =============================================================================
-- SECTION 7: LARGEST PRIME FACTOR BOUND BY GAP (THEOREM 8)
-- =============================================================================

/-- Theorem 8: Every prime dividing a disjoint equal-LCM collision satisfies
`p ≤ (m - n) + k - 1`. -/
private theorem largest_prime_factor_le_gap {m n k p : ℕ}
    (hdisj : n + k ≤ m)
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k)
    (hp : p.Prime)
    (hdvd : p ∣ Finset.lcmInterval m k) :
    p ≤ (m - n) + k - 1 := by
  have hk : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have h1 : Finset.lcmInterval m 0 = 1 := by
      unfold Finset.lcmInterval
      have hs : Ioc m (m + 0) = ∅ := by
        ext x; simp only [mem_Ioc, Finset.notMem_empty, iff_false]; omega
      rw [hs, lcm_empty]
    rw [h1] at hdvd
    exact hp.not_dvd_one hdvd
  have hfac_m : 1 ≤ (Finset.lcmInterval m k).factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (lcm_pos m k))).mp (by simpa using hdvd)
  obtain ⟨x, hx_mem, hx_fac⟩ := lcm_ach (s := m) (k := k) (p := p) hk
  have hx_dvd : p ∣ x :=
    (hp.dvd_iff_one_le_factorization (Nat.ne_of_gt (mem_Ioc_pos hx_mem))).mpr
      (by rw [hx_fac]; exact hfac_m)
  have hfac_n : 1 ≤ (Finset.lcmInterval n k).factorization p := by rwa [← heq]
  obtain ⟨y, hy_mem, hy_fac⟩ := lcm_ach (s := n) (k := k) (p := p) hk
  have hy_dvd : p ∣ y :=
    (hp.dvd_iff_one_le_factorization (Nat.ne_of_gt (mem_Ioc_pos hy_mem))).mpr
      (by rw [hy_fac]; exact hfac_n)
  have hsub_dvd : p ∣ x - y := Nat.dvd_sub hx_dvd hy_dvd
  have hx_b := mem_Ioc.mp hx_mem
  have hy_b := mem_Ioc.mp hy_mem
  have hle : p ≤ x - y := Nat.le_of_dvd (by omega) hsub_dvd
  omega

end Erdos677BilinearDefectAndRatio3

def H1 : Prop :=
  ∀ k m n : ℕ, 29 ≤ k → n + k ≤ m → 324 * k ≤ m → min (4 * k ^ 2) (2 ^ 32) < m → m < 2 ^ 64 →
    2 * (k * m) ^ 2 < 81 * (m - n) ^ 4 →
    7 * k * m < 45 * (m - n) ^ 2 →
    177 * k < 25 * (m - n) →
    k * (m + 1) ^ 2 ≤ 2 * (k + 1) ^ 2 * Finset.lcmInterval 0 k * (m - n) ^ 2 →
    k * (m + k) ^ k ≤ Finset.lcmInterval 0 k * (n + k) ^ k →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ (m - n) + k - 1) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

def H2 : Prop :=
  ∀ k m n : ℕ, 29 ≤ k → n + k ≤ m → 324 * k ≤ m → min (4 * k ^ 2) (2 ^ 32) < m → 2 ^ 64 ≤ m →
    2 * (k * m) ^ 2 < 81 * (m - n) ^ 4 →
    7 * k * m < 45 * (m - n) ^ 2 →
    177 * k < 25 * (m - n) →
    k * (m + 1) ^ 2 ≤ 2 * (k + 1) ^ 2 * Finset.lcmInterval 0 k * (m - n) ^ 2 →
    k * (m + k) ^ k ≤ Finset.lcmInterval 0 k * (n + k) ^ k →
    (∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ (m - n) + k - 1) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2.H2 := by
  intro h1 h2 k m n hk hmn h324 hstrip hq hqd hlin heq
  have hbil := Erdos677BilinearDefectAndRatio3.high_m_linear_gap_bound_m (by omega) (by omega) heq
  have hrat := Erdos677BilinearDefectAndRatio3.ratio_upper_bound (by omega) (by omega) heq
  have hlpf : ∀ p : ℕ, p.Prime → p ∣ Finset.lcmInterval m k → p ≤ (m - n) + k - 1 :=
    fun p hp hdvd => Erdos677BilinearDefectAndRatio3.largest_prime_factor_le_gap hmn heq hp hdvd
  by_cases hm64 : m < 2 ^ 64
  · exact h1 k m n hk hmn h324 hstrip hm64 hq hqd hlin hbil hrat hlpf heq
  · exact h2 k m n hk hmn h324 hstrip (Nat.le_of_not_lt hm64) hq hqd hlin hbil hrat hlpf heq

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2_H2_R1
