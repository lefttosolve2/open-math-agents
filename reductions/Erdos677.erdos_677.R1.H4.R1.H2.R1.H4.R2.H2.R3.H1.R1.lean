/-
Erdős Problem #677 — High-m Relative Cutoff & Large-Prime Radical Bound (m < (k - 1)!)
Author: Ethan Cheung (@Ethan-prog-netizen)
-/
import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2_H2_R3
import Mathlib

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2_H2_R3_H1_R1


-- Credit: Ethan Cheung (@Ethan-prog-netizen)
-- Target pin: FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1

/-!
# Erdos Problem #677: Relative Cutoff and Large-Prime Radical Lower Bound in Pure Nat

Pure-`ℕ` formalization in Lean 4.33.1 (zero `Real`, zero `log`, zero prime lists):
1. Lemma 2 (`block_quotient_divisors`): `(k.factorial / J k) ∣ Q k s` and `Q k s ∣ (k - 1).factorial`.
2. Chebyshev-Nair bound (`J_le_four_pow`): `J k ≤ 4 ^ k`.
3. Lemma 5 (`collision_relative_cutoff`): `m + 1 < J k * (m - n)` and `m + 1 < 4 ^ k * (m - n)`.
4. Lemma 1 (`largeRad_pow_lower`): `k ^ 2 * m ^ (2 * k) < R ^ (2 * E) * (16 * k * (m + k)) ^ k`.
-/

namespace Erdos677RelativeCutoff

open Finset Nat

-- Section 1: Core definitions and interval / valuation helpers

private def B (k s : ℕ) : ℕ := ∏ i ∈ Ioc s (s + k), i
private def J (k : ℕ) : ℕ := Finset.lcmInterval 0 k
private def Q (k s : ℕ) : ℕ := B k s / Finset.lcmInterval s k
private def largeRad (k m : ℕ) : ℕ := ∏ p ∈ (B k m).primeFactors.filter (k < ·), p

private def pCnt (s k q : ℕ) : ℕ := #{x ∈ Ioc s (s + k) | q ∣ x}

private lemma mem_Ioc_pos {s k x : ℕ} (hx : x ∈ Ioc s (s + k)) : 0 < x := by
  simp only [mem_Ioc] at hx; omega

private lemma B_pos (k s : ℕ) : 0 < B k s := prod_pos fun _ hx => mem_Ioc_pos hx

private lemma lcm_pos (s k : ℕ) : 0 < Finset.lcmInterval s k := by
  unfold Finset.lcmInterval; refine pos_of_ne_zero fun h0 => ?_
  rw [Finset.lcm_eq_zero_iff] at h0; rcases h0 with ⟨a, ha, ha0⟩; have := mem_Ioc_pos ha; simp only [id] at ha0; omega

private lemma J_pos (k : ℕ) : 0 < J k := lcm_pos 0 k

private lemma B_zero (s : ℕ) : B 0 s = 1 := by
  unfold B
  have h : Ioc s (s + 0) = ∅ := by ext x; simp only [mem_Ioc, Finset.notMem_empty, iff_false]; omega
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
    calc (k + 1) * k.factorial * choose (s + k + 1) (k + 1)
      = k.factorial * (choose (s + k + 1) (k + 1) * (k + 1)) := by ring
      _ = (s + k + 1) * (k.factorial * choose (s + k) k) := by rw [← hch]; ring

private lemma B_zero_right (k : ℕ) : B k 0 = k.factorial := by
  simpa using (fac_mul_choose_eq_B k 0).symm

private lemma lcm_dvd_B (k s : ℕ) : Finset.lcmInterval s k ∣ B k s :=
  lcm_dvd fun _ ha => dvd_prod_of_mem id ha

private lemma Q_mul_lcm (k s : ℕ) : Q k s * Finset.lcmInterval s k = B k s :=
  Nat.div_mul_cancel (lcm_dvd_B k s)

private lemma Q_pos (k s : ℕ) : 0 < Q k s := by
  have h := Q_mul_lcm k s; have := B_pos k s
  exact pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at h; omega

private lemma J_dvd_fac (k : ℕ) : J k ∣ k.factorial := by
  rw [← B_zero_right k]; exact lcm_dvd_B k 0

private lemma dvd_J {k a : ℕ} (ha1 : 1 ≤ a) (hak : a ≤ k) : a ∣ J k :=
  dvd_lcm (f := id) (mem_Ioc.mpr ⟨by omega, by omega⟩)

private lemma lt_ppow {n p : ℕ} (hp : p.Prime) : n < p ^ (n + 2) :=
  lt_of_lt_of_le (lt_of_le_of_lt (by omega : n ≤ n + 2) Nat.lt_two_pow_self)
    (Nat.pow_le_pow_left hp.two_le (n + 2))

private lemma fac_lcm (s k p : ℕ) :
    (Finset.lcmInterval s k).factorization p = (Ioc s (s + k)).sup (fun a => a.factorization p) :=
  factorization_lcm (fun _ ha => Nat.ne_of_gt (mem_Ioc_pos ha)) p

private lemma lcm_ach {s k p : ℕ} (hk : 1 ≤ k) :
    ∃ a ∈ Ioc s (s + k), a.factorization p = (Finset.lcmInterval s k).factorization p := by
  obtain ⟨a, ha, hs⟩ := exists_mem_eq_sup (Ioc s (s + k))
    ⟨s + 1, mem_Ioc.mpr ⟨by omega, by omega⟩⟩ (fun a => a.factorization p)
  exact ⟨a, ha, by rw [← hs, fac_lcm]⟩

private lemma fac_B (k s p : ℕ) : (B k s).factorization p = ∑ a ∈ Ioc s (s + k), a.factorization p := by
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
  rw [sum_boole, hf, Nat.card_Ico]; simp

private lemma fac_B_sum {k s p U : ℕ} (hp : p.Prime) (hU : ∀ a ∈ Ioc s (s + k), a < p ^ U) :
    (B k s).factorization p = ∑ r ∈ Ico 1 U, pCnt s k (p ^ r) := by
  rw [fac_B k s p, sum_congr rfl fun a ha => fac_ind hp (mem_Ioc_pos ha) (hU a ha), sum_comm]
  exact sum_congr rfl fun _ _ => by simp [pCnt, sum_boole]

private lemma pCnt_eq (s k q : ℕ) : pCnt s k q = (s + k) / q - s / q := by
  have hsp : Ioc 0 (s + k) = Ioc 0 s ∪ Ioc s (s + k) := by ext x; simp only [mem_Ioc, mem_union]; omega
  have hdj : Disjoint (Ioc 0 s) (Ioc s (s + k)) := by
    rw [disjoint_left]; intro x h1 h2; simp only [mem_Ioc] at h1 h2; omega
  have hc : #{x ∈ Ioc 0 (s + k) | q ∣ x} = #{x ∈ Ioc 0 s | q ∣ x} + #{x ∈ Ioc s (s + k) | q ∣ x} := by
    rw [← card_union_of_disjoint (hdj.mono (filter_subset _ _) (filter_subset _ _))]
    congr 1; ext x; simp only [mem_filter, mem_union, hsp]; tauto
  have := Ioc_filter_dvd_card_eq_div (s + k) q; have := Ioc_filter_dvd_card_eq_div s q
  unfold pCnt; omega

private lemma pCnt_bnds {s k q : ℕ} (hk : 1 ≤ k) (hq : 0 < q) :
    k / q ≤ pCnt s k q ∧ pCnt s k q - 1 ≤ (k - 1) / q := by
  rw [pCnt_eq]
  have := div_add_mod s q; have := div_add_mod k q; have := div_add_mod (s + k) q
  have := div_add_mod (k - 1) q; have := mod_lt s hq; have := mod_lt k hq
  have := mod_lt (s + k) hq; have := mod_lt (k - 1) hq
  have hsk := Nat.div_le_div_right (c := q) (Nat.le_add_right s k)
  have hk1 : k - 1 + 1 = k := by omega
  have z1 := Nat.zero_le (s % q)
  have z2 := Nat.zero_le (k % q)
  have z3 := Nat.zero_le ((s + k) % q)
  have z4 := Nat.zero_le ((k - 1) % q)
  generalize s / q = A at *
  generalize k / q = Bq at *
  generalize (s + k) / q = C at *
  generalize (k - 1) / q = D at *
  constructor
  · by_contra hcon
    have h3 : C + 1 ≤ A + Bq := by omega
    have h4 := Nat.mul_le_mul_left q h3
    nlinarith
  · by_contra hcon
    have h3 : A + D + 2 ≤ C := by omega
    have h4 := Nat.mul_le_mul_left q h3
    nlinarith

private lemma fac_fac_sum {A p U : ℕ} (hp : p.Prime) (hU : A < p ^ U) :
    A.factorial.factorization p = ∑ r ∈ Ico 1 U, A / p ^ r := by
  rw [← B_zero_right A, fac_B_sum (U := U) hp (fun a ha => by have := (mem_Ioc.mp ha).2; omega)]
  exact sum_congr rfl fun _ _ => by rw [pCnt_eq]; simp

-- Section 2: Lemma 2 (`block_quotient_divisors`)

private lemma fac_Q_sum {k s p U : ℕ} (hk : 1 ≤ k) (hp : p.Prime)
    (hU : ∀ a ∈ Ioc s (s + k), a < p ^ U) :
    (Q k s).factorization p = ∑ r ∈ Ico 1 U, (pCnt s k (p ^ r) - 1) := by
  have hmul : (Q k s).factorization p + (Finset.lcmInterval s k).factorization p = (B k s).factorization p := by
    have h1 := congrArg (fun x => x.factorization p) (Q_mul_lcm k s)
    rw [Nat.factorization_mul (Nat.ne_of_gt (Q_pos k s)) (Nat.ne_of_gt (lcm_pos s k))] at h1
    simpa [Finsupp.add_apply] using h1
  rw [fac_B_sum hp hU] at hmul
  set v := (Finset.lcmInterval s k).factorization p
  obtain ⟨a0, ha0_m, ha0_f⟩ := lcm_ach (s := s) (k := k) (p := p) hk
  have hv_lt : v < U := (Nat.pow_lt_pow_iff_right hp.one_lt).mp (lt_of_le_of_lt
    (Nat.le_of_dvd (mem_Ioc_pos ha0_m) ((hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (mem_Ioc_pos ha0_m))).mpr (le_of_eq ha0_f.symm)))
    (hU a0 ha0_m))
  have ht : ∀ r ∈ Ico 1 U, pCnt s k (p ^ r) = (pCnt s k (p ^ r) - 1) + (if r ≤ v then 1 else 0) := by
    intro r _
    by_cases hrv : r ≤ v
    · rw [if_pos hrv]
      have hd := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (mem_Ioc_pos ha0_m))).mpr (by omega : r ≤ a0.factorization p)
      have h1 : 1 ≤ pCnt s k (p ^ r) := card_pos.mpr ⟨a0, mem_filter.mpr ⟨ha0_m, hd⟩⟩; omega
    · rw [if_neg hrv]
      have h0 : pCnt s k (p ^ r) = 0 := by
        unfold pCnt; rw [Finset.card_eq_zero, filter_eq_empty_iff]; intro a ha hd
        have := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (mem_Ioc_pos ha))).mp hd
        have : a.factorization p ≤ v := by dsimp [v]; rw [fac_lcm]; exact le_sup (f := fun x => x.factorization p) ha
        omega
      omega
  have hs : ∑ r ∈ Ico 1 U, pCnt s k (p ^ r) = (∑ r ∈ Ico 1 U, (pCnt s k (p ^ r) - 1)) + ∑ r ∈ Ico 1 U, (if r ≤ v then 1 else 0) := by
    rw [← sum_add_distrib]; exact sum_congr rfl ht
  have hf : (Ico 1 U).filter (fun r => r ≤ v) = Ico 1 (v + 1) := by ext r; simp only [mem_filter, mem_Ico]; omega
  have hc : ∑ r ∈ Ico 1 U, (if r ≤ v then 1 else 0) = v := by rw [sum_boole, hf, Nat.card_Ico]; simp
  rw [hs, hc] at hmul; omega

/-- Lemma 2: `(k.factorial / J k) ∣ Q k s` and `Q k s ∣ (k - 1).factorial`. -/
private theorem block_quotient_divisors {k s : ℕ} (hk : 1 ≤ k) :
    (k.factorial / J k) ∣ Q k s ∧
    Q k s ∣ (k - 1).factorial ∧
    ∃ t_s : ℕ, Q k s = (k.factorial / J k) * t_s ∧ t_s ∣ (J k / k) := by
  have hQ0 : Q k 0 = k.factorial / J k := by unfold Q J; rw [B_zero_right k]
  have hd1 : (k.factorial / J k) ∣ Q k s := by
    rw [← hQ0]
    refine (factorization_le_iff_dvd (Nat.ne_of_gt (Q_pos k 0)) (Nat.ne_of_gt (Q_pos k s))).1 fun p => ?_
    by_cases hp : p.Prime
    · have hU := lt_ppow (n := s + k) hp
      rw [fac_Q_sum (U := s + k + 2) hk hp (fun a ha => by have := (mem_Ioc.mp ha).2; omega),
      fac_Q_sum (U := s + k + 2) hk hp (fun a ha => by have := (mem_Ioc.mp ha).2; omega)]
      refine sum_le_sum fun r _ => ?_
      have h0 : pCnt 0 k (p ^ r) = k / p ^ r := by rw [pCnt_eq]; simp
      rw [h0]
      have := (pCnt_bnds (s := s) (q := p ^ r) hk (Nat.pow_pos hp.pos)).1; omega
    · simp [factorization_eq_zero_of_not_prime _ hp]
  have hd2 : Q k s ∣ (k - 1).factorial := by
    refine (factorization_le_iff_dvd (Nat.ne_of_gt (Q_pos k s)) (factorial_ne_zero (k - 1))).1 fun p => ?_
    by_cases hp : p.Prime
    · have hU := lt_ppow (n := s + k) hp
      rw [fac_Q_sum (U := s + k + 2) hk hp (fun a ha => by have := (mem_Ioc.mp ha).2; omega),
      fac_fac_sum hp (lt_of_le_of_lt (by omega) hU)]
      exact sum_le_sum fun r _ => (pCnt_bnds (s := s) hk (Nat.pow_pos hp.pos)).2
    · simp [factorization_eq_zero_of_not_prime _ hp]
  obtain ⟨t_s, ht⟩ := hd1
  have hpe : (k.factorial / J k) * (J k / k) = (k - 1).factorial := by
    have hf : k * (k - 1).factorial = k.factorial := by cases k with | zero => omega | succ m => simpa [factorial_succ]
    refine Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (J_pos k) (by omega : 0 < k)) ?_
    calc ((k.factorial / J k) * (J k / k)) * (J k * k) = ((k.factorial / J k) * J k) * ((J k / k) * k) := by ring
      _ = k.factorial * J k := by rw [Nat.div_mul_cancel (J_dvd_fac k), Nat.div_mul_cancel (dvd_J hk le_rfl)]
      _ = (k - 1).factorial * (J k * k) := by rw [← hf]; ring
  have hQ0p : 0 < k.factorial / J k := by rw [← hQ0]; exact Q_pos k 0
  exact ⟨⟨t_s, ht⟩, hd2, t_s, ht, (Nat.mul_dvd_mul_iff_left hQ0p).mp (by rw [← ht, hpe]; exact hd2)⟩

-- Section 3: Elementary Chebyshev-Nair bound `J k ≤ 4 ^ k`

private lemma lcm_dvd_J_choose {H s : ℕ} (hsH : s ≤ H) :
    Finset.lcmInterval (H - s) s ∣ J s * choose H s := by
  by_cases hs0 : s = 0
  · subst hs0; simp [J, Finset.lcmInterval]
  obtain ⟨t, ht⟩ := (block_quotient_divisors (k := s) (s := H - s) (by omega)).1
  have hB : s.factorial * choose H s = B s (H - s) := by
    simpa [Nat.sub_add_cancel hsH] using fac_mul_choose_eq_B s (H - s)
  refine (Nat.mul_dvd_mul_iff_left (factorial_pos s)).mp ⟨t, ?_⟩
  calc s.factorial * (J s * choose H s) = J s * B s (H - s) := by rw [← hB]; ring
    _ = J s * (Q s (H - s) * Finset.lcmInterval (H - s) s) := by rw [Q_mul_lcm]
    _ = ((s.factorial / J s) * J s) * Finset.lcmInterval (H - s) s * t := by rw [ht]; ring
    _ = s.factorial * Finset.lcmInterval (H - s) s * t := by rw [Nat.div_mul_cancel (J_dvd_fac s)]

private lemma J_dvd_J_choose {H s : ℕ} (hsH : s ≤ H) (h2 : H ≤ 2 * s) : J H ∣ J s * choose H s := by
  unfold J Finset.lcmInterval; refine lcm_dvd fun a ha => ?_; simp only [mem_Ioc] at ha
  by_cases has : a ≤ s
  · exact dvd_trans (dvd_J (a := a) (k := s) (by omega) has) (dvd_mul_right _ _)
  · exact dvd_trans (dvd_lcm (f := id) (mem_Ioc.mpr ⟨by omega, by omega⟩)) (lcm_dvd_J_choose hsH)

private lemma choose_odd_le (m : ℕ) : choose (2 * m + 1) (m + 1) ≤ 4 ^ m := by
  have hsub : ({m, m + 1} : Finset ℕ) ⊆ range (2 * m + 2) := by
    intro i hi; simp only [mem_insert, mem_singleton, mem_range] at hi ⊢; omega
  have hs : ∑ i ∈ ({m, m + 1} : Finset ℕ), choose (2 * m + 1) i ≤ 2 ^ (2 * m + 1) := by
    rw [← sum_range_choose (2 * m + 1)]; exact sum_le_sum_of_subset hsub
  rw [sum_insert (by simp only [mem_singleton]; omega), sum_singleton] at hs
  have hsy : choose (2 * m + 1) m = choose (2 * m + 1) (m + 1) := by
    simpa [show 2 * m + 1 - (m + 1) = m by omega] using choose_symm (n := 2 * m + 1) (k := m + 1) (by omega)
  have hp : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by rw [pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide]; ring
  omega

/-- Chebyshev-Nair prefix LCM bound: `J k ≤ 4 ^ k`. -/
private theorem J_le_four_pow (k : ℕ) : J k ≤ 4 ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk3 : k < 3
    · interval_cases k <;> (unfold J Finset.lcmInterval; decide)
    · obtain ⟨m, hm | hm⟩ := Nat.even_or_odd' k
      · rw [hm]
        have hch : choose (2 * m) m ≤ 4 ^ m := by
          have hle : choose (2 * m) m ≤ 2 ^ (2 * m) := by
            rw [← sum_range_choose (2 * m)]
            exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
          rwa [pow_mul, show (2 : ℕ) ^ 2 = 4 by decide] at hle
        calc J (2 * m) ≤ J m * choose (2 * m) m :=
              Nat.le_of_dvd (mul_pos (J_pos m) (choose_pos (by omega)))
                (J_dvd_J_choose (by omega) (by omega))
          _ ≤ 4 ^ m * 4 ^ m := Nat.mul_le_mul (ih m (by omega)) hch
          _ = 4 ^ (2 * m) := by rw [← pow_add, show m + m = 2 * m by omega]
      · rw [hm]
        calc J (2 * m + 1) ≤ J (m + 1) * choose (2 * m + 1) (m + 1) :=
              Nat.le_of_dvd (mul_pos (J_pos (m + 1)) (choose_pos (by omega)))
                (J_dvd_J_choose (by omega) (by omega))
          _ ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul (ih (m + 1) (by omega)) (choose_odd_le m)
          _ = 4 ^ (2 * m + 1) := by rw [← pow_add, show m + 1 + m = 2 * m + 1 by omega]

-- Section 4: Lemma 5 (`collision_relative_cutoff`)

private lemma B_mono (j : ℕ) {n m : ℕ} (h : n ≤ m) : B j n ≤ B j m := by
  induction j with
  | zero => rw [B_zero, B_zero]
  | succ j ih => rw [B_succ, B_succ]; exact Nat.mul_le_mul (by omega) ih

private lemma B_strict {j n m : ℕ} (hj : 1 ≤ j) (h : n < m) : B j n < B j m := by
  induction j, hj using le_induction with
  | base => rw [B_succ, B_zero, B_succ, B_zero]; omega
  | succ j _ ih => rw [B_succ, B_succ]; nlinarith [B_pos j n]

private lemma B_diff_succ (j : ℕ) {n m : ℕ} (h : n ≤ m) :
    B (j + 1) m - B (j + 1) n = (B j m - B j n) * (m + j + 1) + B j n * (m - n) := by
  have := Nat.add_sub_of_le (B_mono j h); have := Nat.add_sub_of_le h
  have : B (j + 1) n + ((B j m - B j n) * (m + j + 1) + B j n * (m - n)) = B (j + 1) m := by
    rw [B_succ, B_succ]; nlinarith
  omega

private lemma B_diff_le (j : ℕ) {n m : ℕ} (h : n ≤ m) :
    (B j m - B j n) * (m + 1) ≤ B j m * (j * (m - n)) := by
  induction j with
  | zero => rw [B_zero, B_zero]; simp
  | succ j ih =>
    have hY := B_mono j h
    rw [B_diff_succ j h, B_succ]
    have h1 := Nat.mul_le_mul_left (m + j + 1) ih
    have h2 : B j n * (m - n) * (m + 1) ≤ B j m * (m - n) * (m + j + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ hY) (by omega)
    nlinarith [h1, h2]

private lemma B_diff_lt {k n m : ℕ} (hk : 2 ≤ k) (h : n < m) :
    (B k m - B k n) * (m + 1) < B k m * (k * (m - n)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [B_diff_succ j (le_of_lt h), B_succ]
  have ih := B_diff_le j (le_of_lt h)
  have hY := B_strict (by omega : 1 ≤ j) h
  have hd : 0 < m - n := by omega
  have h1 := Nat.mul_le_mul_left (m + j + 1) ih
  have h3 : B j n * (m - n) < B j m * (m - n) := mul_lt_mul_of_pos_right hY hd
  have h2 : B j n * (m - n) * (m + 1) < B j m * (m - n) * (m + j + 1) :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right h3 (by omega)) (Nat.mul_le_mul_left _ (by omega))
  nlinarith [h1, h2]

/-- Lemma 5: relative cutoff `m + 1 < J k * (m - n)` and `m + 1 < 4 ^ k * (m - n)`. -/
private theorem collision_relative_cutoff {k m n : ℕ} (hk : 2 ≤ k) (hnm : n + k ≤ m)
    (heq : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    m + 1 < J k * (m - n) ∧ m + 1 < 4 ^ k * (m - n) := by
  have hk1 : 1 ≤ k := by omega
  have hlt : n < m := by omega
  obtain ⟨_, _, t_m, hQm, htm_d⟩ := block_quotient_divisors (s := m) hk1
  obtain ⟨_, _, t_n, hQn, _⟩ := block_quotient_divisors (s := n) hk1
  set T := J k / k
  have hTm : k * T = J k := by dsimp [T]; rw [mul_comm]; exact Nat.div_mul_cancel (dvd_J hk1 le_rfl)
  have hTp : 0 < T := pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hTm; have := J_pos k; omega
  have htm_le : t_m ≤ T := Nat.le_of_dvd hTp htm_d
  have htm_p : 0 < t_m := pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hQm; have := Q_pos k m; omega
  have hcr : B k n * t_m = B k m * t_n := by
    calc B k n * t_m = (Q k n * Finset.lcmInterval n k) * t_m := by rw [Q_mul_lcm]
      _ = ((k.factorial / J k) * t_n * Finset.lcmInterval m k) * t_m := by rw [hQn, ← heq]
      _ = ((k.factorial / J k) * t_m * Finset.lcmInterval m k) * t_n := by ring
      _ = B k m * t_n := by rw [← hQm, Q_mul_lcm]
  have htn_lt : t_n < t_m := by by_contra hge; have := B_strict hk1 hlt; nlinarith
  have hrat : t_n * T + t_m ≤ t_m * T := by nlinarith
  have hgap : B k m ≤ (B k m - B k n) * T := by
    have : B k n * T + B k m ≤ B k m * T := by nlinarith
    have := Nat.add_sub_of_le (B_mono k (le_of_lt hlt)); nlinarith
  have hpl := B_diff_lt hk hlt
  have h1 : B k m * (m + 1) ≤ ((B k m - B k n) * T) * (m + 1) := Nat.mul_le_mul_right _ hgap
  have h2 : T * ((B k m - B k n) * (m + 1)) < T * (B k m * (k * (m - n))) := mul_lt_mul_of_pos_left hpl hTp
  have hcut : m + 1 < J k * (m - n) := Nat.lt_of_mul_lt_mul_left (a := B k m) (by rw [← hTm]; nlinarith [h1, h2])
  exact ⟨hcut, lt_of_lt_of_le hcut (Nat.mul_le_mul_right (m - n) (J_le_four_pow k))⟩

end Erdos677RelativeCutoff


def H1 : Prop :=
  ∀ k m n : ℕ, 29 ≤ k → n + k ≤ m → 324 * k ≤ m → min (4 * k ^ 2) (2 ^ 32) < m →
    m < (k - 1).factorial → m < 4 ^ k →
    2 * (k * m) ^ 2 < 81 * (m - n) ^ 4 →
    177 * k < 25 * (m - n) →
    m + 1 < 4 ^ k * (m - n) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

def H2 : Prop :=
  ∀ k m n : ℕ, 29 ≤ k → n + k ≤ m → 324 * k ≤ m → min (4 * k ^ 2) (2 ^ 32) < m →
    4 ^ k ≤ m → m < (k - 1).factorial →
    2 * (k * m) ^ 2 < 81 * (m - n) ^ 4 →
    177 * k < 25 * (m - n) →
    m + 1 < 4 ^ k * (m - n) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2_H2_R3.H1 := by
  intro h1 h2 k m n hk hmn h324 hstrip hfac hq hlin heq
  have hcut : m + 1 < 4 ^ k * (m - n) :=
    (Erdos677RelativeCutoff.collision_relative_cutoff (by omega) hmn heq).2
  by_cases h4k : m < 4 ^ k
  · exact h1 k m n hk hmn h324 hstrip hfac h4k hq hlin hcut heq
  · exact h2 k m n hk hmn h324 hstrip (by omega) hfac hq hlin hcut heq

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2_H2_R3_H1_R1
