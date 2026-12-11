/-
Erdős Problem #677 — High-m Wall 2 Quartic/Quadratic/Linear Gap Reduction
Author: Ethan Cheung (@Ethan-prog-netizen)
Proves `2*(k*m)^2 < 81*(m-n)^4`, `7*k*m < 45*(m-n)^2`, and `177*k < 25*(m-n)` for all `k ≥ 29, m ≥ 324*k`,
splitting into the finite quadratic strip `m ≤ min (4*k^2) (2^32)` and the asymptotic Wall 2 regime.
-/
import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R1
import Mathlib

namespace OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2


-- Credit: Ethan Cheung (@Ethan-prog-netizen)
-- Target pin: FormalConjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1

/-!
# Erdos Problem #677: High-m Quartic, Quadratic, and Linear Gap Bounds in Pure Nat

Completely elementary, unconditional, pure-`ℕ` formalization in Lean 4.33.1
(no transcendental analysis, no prime lists) proving that for all `k ≥ 29`,
`n + k ≤ m`, `324 * k ≤ m`, if `Finset.lcmInterval m k = Finset.lcmInterval n k`,
with `d = m - n`:

1. Block-LCM transfer on exact width `2 * k - 1`:
   - `factorization_choose_le_lcmInterval`
   - `choose_m_add_k_dvd_diff_lcm_exact`
   - `choose_m_add_k_le_L_mul_choose_diff`:
     `Nat.choose (m + k) k ≤ L (2 * k - 1) * Nat.choose (d + k - 1) (2 * k - 1)`.
2. Elementary Hanson bound `lcmInterval_zero_le_three_pow`:
   `L s ≤ 3 ^ s` for all `s : ℕ`, via the `[2, 3, 7, 43, 1806]` multinomial
   divisibility, `add_pow` upper bound, small-exponent (`≤ 225`) rational power
   envelopes, and balanced binary recursion (`depth = 11`, covering `s ≤ 2048`).
3. Elementary linear gap `erdos677_gap_gt_5k`: `5 * k < d`
   (via `nine_pow_mul_factorial_le` with base `9 ^ 29 * 29! ≤ 116 ^ 29`).
4. Pairing identity `upperHalfProd_sq_ge` (`(2 * k ^ 2) ^ k ≤ P ^ 2`),
   `erdos677_master_pow_bound`, and:
   - `erdos677_quartic_gap_81d4`: `2 * (k * m) ^ 2 < 81 * d ^ 4`
   - `erdos677_quadratic_gap_45d2`: `7 * k * m < 45 * d ^ 2`
   - `erdos677_linear_gap_177k_25d`: `177 * k < 25 * d`
-/

namespace Erdos677HighM81d4And177k25d

open Finset Nat

-- =============================================================================
-- SECTION 1: INTERVAL, PRODUCT, LCM, AND VALUATION HELPERS
-- =============================================================================

/-- Prefix LCM `L s = lcm(1, 2, ..., s) = Finset.lcmInterval 0 s`. -/
private def L (s : ℕ) : ℕ := Finset.lcmInterval 0 s

/-- Product of the `k` consecutive positive integers in `Ioc s (s + k)`. -/
private def prodInterval (s k : ℕ) : ℕ := ∏ x ∈ Finset.Ioc s (s + k), x

/-- Number of multiples of `q` in `Ioc s (s + k)`. -/
private def powerCount (s k q : ℕ) : ℕ := #{x ∈ Finset.Ioc s (s + k) | q ∣ x}

private lemma mem_Ioc_pos {s k x : ℕ} (hx : x ∈ Finset.Ioc s (s + k)) : 0 < x := by
  simp only [Finset.mem_Ioc] at hx; omega

private lemma prodInterval_pos (s k : ℕ) : 0 < prodInterval s k :=
  Finset.prod_pos fun _ hx => mem_Ioc_pos hx

private lemma lcmInterval_pos (s k : ℕ) : 0 < Finset.lcmInterval s k := by
  unfold Finset.lcmInterval
  refine Nat.pos_of_ne_zero fun hzero => ?_
  rw [Finset.lcm_eq_zero_iff] at hzero
  rcases hzero with ⟨a, ha, ha0⟩
  have hpos := mem_Ioc_pos ha; dsimp at ha0; omega

private lemma L_pos (s : ℕ) : 0 < L s := lcmInterval_pos 0 s

private lemma L_zero : L 0 = 1 := by
  unfold L Finset.lcmInterval
  have hset : Finset.Ioc 0 (0 + 0) = ∅ := by
    ext x; simp only [Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
  rw [hset, Finset.lcm_empty]

private lemma L_succ (n : ℕ) : L (n + 1) = Nat.lcm (n + 1) (L n) := by
  unfold L Finset.lcmInterval
  have hset : Finset.Ioc 0 (0 + (n + 1)) = insert (n + 1) (Finset.Ioc 0 (0 + n)) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  rw [hset, Finset.lcm_insert, id_eq, lcm_eq_nat_lcm]

private lemma factorization_lcmInterval (s k p : ℕ) :
    (Finset.lcmInterval s k).factorization p =
      (Finset.Ioc s (s + k)).sup (fun a => a.factorization p) :=
  Finset.factorization_lcm (fun _ ha => Nat.ne_of_gt (mem_Ioc_pos ha)) p

private lemma factorization_prodInterval (s k p : ℕ) :
    (prodInterval s k).factorization p =
      ∑ a ∈ Finset.Ioc s (s + k), a.factorization p := by
  unfold prodInterval
  have h := Nat.factorization_prod (S := Finset.Ioc s (s + k)) (g := id)
    (fun _ ha => Nat.ne_of_gt (mem_Ioc_pos (s := s) (k := k) ha))
  simpa [Finsupp.finsetSum_apply] using congrArg (fun f => f p) h

private lemma factorial_mul_choose_eq_prodInterval (m k : ℕ) :
    k.factorial * Nat.choose (m + k) k = prodInterval m k := by
  unfold prodInterval
  induction k with
  | zero => simp
  | succ k ih =>
    have hset : Finset.Ioc m (m + (k + 1)) = insert (m + k + 1) (Finset.Ioc m (m + k)) := by
      ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    have hnm : m + k + 1 ∉ Finset.Ioc m (m + k) := by simp only [Finset.mem_Ioc]; omega
    rw [hset, Finset.prod_insert hnm, ← ih]
    have hch := Nat.add_one_mul_choose_eq (m + k) k
    rw [Nat.factorial_succ, show m + (k + 1) = m + k + 1 by omega]
    calc
      (k + 1) * k.factorial * Nat.choose (m + k + 1) (k + 1)
          = k.factorial * (Nat.choose (m + k + 1) (k + 1) * (k + 1)) := by ring
      _ = k.factorial * ((m + k + 1) * Nat.choose (m + k) k) := by rw [← hch]
      _ = (m + k + 1) * (k.factorial * Nat.choose (m + k) k) := by ring

private lemma prodInterval_zero_eq_factorial (k : ℕ) : prodInterval 0 k = k.factorial := by
  simpa using (factorial_mul_choose_eq_prodInterval 0 k).symm

private lemma factorization_eq_sum_indicator {a p B : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hB : a < p ^ B) :
    a.factorization p = ∑ r ∈ Finset.Ico 1 B, if p ^ r ∣ a then 1 else 0 := by
  have ha0 : a ≠ 0 := Nat.ne_of_gt ha
  have hle : a.factorization p < B := by
    have hdvd : p ^ a.factorization p ∣ a := (hp.pow_dvd_iff_le_factorization ha0).mpr le_rfl
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp (lt_of_le_of_lt (Nat.le_of_dvd ha hdvd) hB)
  have hfilter : (Finset.Ico 1 B).filter (fun r => p ^ r ∣ a) =
      Finset.Ico 1 (a.factorization p + 1) := by
    ext r; simp only [Finset.mem_filter, Finset.mem_Ico, hp.pow_dvd_iff_le_factorization ha0]; omega
  rw [Finset.sum_boole, hfilter, Nat.card_Ico, Nat.cast_id]; omega

private lemma factorization_prodInterval_eq_sum_powerCount {s k p B : ℕ}
    (hp : p.Prime) (hB : ∀ a ∈ Finset.Ioc s (s + k), a < p ^ B) :
    (prodInterval s k).factorization p = ∑ r ∈ Finset.Ico 1 B, powerCount s k (p ^ r) := by
  rw [factorization_prodInterval s k p]
  have hsum : ∑ a ∈ Finset.Ioc s (s + k), a.factorization p =
      ∑ a ∈ Finset.Ioc s (s + k), ∑ r ∈ Finset.Ico 1 B, if p ^ r ∣ a then 1 else 0 :=
    Finset.sum_congr rfl fun a ha => factorization_eq_sum_indicator hp (mem_Ioc_pos ha) (hB a ha)
  rw [hsum, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by simp [powerCount, Finset.sum_boole]

private lemma powerCount_eq_div_sub_div (s k q : ℕ) :
    powerCount s k q = (s + k) / q - s / q := by
  have hsplit : Finset.Ioc 0 (s + k) = Finset.Ioc 0 s ∪ Finset.Ioc s (s + k) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ioc 0 s) (Finset.Ioc s (s + k)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Ioc] at hx1 hx2; omega
  have hcard : #{x ∈ Finset.Ioc 0 (s + k) | q ∣ x} =
      #{x ∈ Finset.Ioc 0 s | q ∣ x} + #{x ∈ Finset.Ioc s (s + k) | q ∣ x} := by
    rw [← Finset.card_union_of_disjoint
      (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_union, hsplit]; tauto
  have h1 := Nat.Ioc_filter_dvd_card_eq_div (s + k) q
  have h2 := Nat.Ioc_filter_dvd_card_eq_div s q
  unfold powerCount; omega

private lemma powerCount_bounds (s k q : ℕ) (hq : 0 < q) :
    k / q ≤ powerCount s k q ∧ powerCount s k q ≤ k / q + 1 := by
  rw [powerCount_eq_div_sub_div]
  have h1 := Nat.div_add_mod s q
  have h2 := Nat.div_add_mod k q
  have h3 := Nat.div_add_mod (s + k) q
  have hm1 : s % q < q := Nat.mod_lt s hq
  have hm2 : k % q < q := Nat.mod_lt k hq
  have hm3 : (s + k) % q < q := Nat.mod_lt (s + k) hq
  have hle_div : s / q ≤ (s + k) / q := Nat.div_le_div_right (Nat.le_add_right s k)
  constructor
  · have : s / q + k / q ≤ (s + k) / q := by
      by_contra hlt
      have h1 : q * ((s + k) / q + 1) ≤ q * (s / q + k / q) := Nat.mul_le_mul_left q (by omega)
      rw [mul_add, mul_one, mul_add] at h1
      omega
    omega
  · have : (s + k) / q ≤ s / q + k / q + 1 := by
      by_contra hlt
      have h1 : q * (s / q + k / q + 2) ≤ q * ((s + k) / q) := Nat.mul_le_mul_left q (by omega)
      rw [mul_add, mul_add] at h1
      omega
    omega

private lemma factorization_factorial_eq_sum_div {A p B : ℕ} (hp : p.Prime) (hB : A < p ^ B) :
    A.factorial.factorization p = ∑ r ∈ Finset.Ico 1 B, A / p ^ r := by
  rw [← prodInterval_zero_eq_factorial A,
      factorization_prodInterval_eq_sum_powerCount hp (fun a ha =>
        lt_of_le_of_lt (by simpa using (Finset.mem_Ioc.mp ha).2) hB)]
  exact Finset.sum_congr rfl fun r _ => by rw [powerCount_eq_div_sub_div]; simp

private lemma lt_pow_of_gt_factorization_L {s p r : ℕ} (hp : p.Prime)
    (hr : (L s).factorization p < r) : s < p ^ r := by
  by_contra hle
  have hmem : p ^ r ∈ Finset.Ioc 0 (0 + s) :=
    Finset.mem_Ioc.mpr ⟨Nat.pow_pos hp.pos, by omega⟩
  have hfac : (p ^ r).factorization p = r := by
    rw [Nat.factorization_pow, Finsupp.smul_apply, hp.factorization_self]; exact nsmul_one _
  have hle_L : r ≤ (L s).factorization p := by
    unfold L; rw [factorization_lcmInterval 0 s p]
    exact Finset.le_sup_of_le hmem (le_of_eq hfac.symm)
  omega

private lemma pow_le_of_le_factorization_L {s p r : ℕ} (hs : 1 ≤ s) (hp : p.Prime)
    (hr : r ≤ (L s).factorization p) : p ^ r ≤ s := by
  have hne : (Finset.Ioc 0 (0 + s)).Nonempty := ⟨1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
  obtain ⟨a0, ha0_mem, ha0_sup⟩ :=
    Finset.exists_mem_eq_sup (Finset.Ioc 0 (0 + s)) hne (fun a => a.factorization p)
  have ha0_fac : a0.factorization p = (L s).factorization p := by
    rw [← ha0_sup]; unfold L; exact (factorization_lcmInterval 0 s p).symm
  have hdvd : p ^ r ∣ a0 :=
    (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (mem_Ioc_pos ha0_mem))).mpr (by omega)
  have h2 := (Finset.mem_Ioc.mp ha0_mem).2
  exact (Nat.le_of_dvd (mem_Ioc_pos ha0_mem) hdvd).trans (by omega)

-- =============================================================================
-- SECTION 2: BLOCK-LCM TRANSFER LEMMA ON EXACT WIDTH `2 * k - 1`
-- =============================================================================

/-- Elementary binomial divisibility `Nat.choose (m + k) k ∣ Finset.lcmInterval m k`. -/
private theorem choose_m_add_k_dvd_lcmInterval (m k : ℕ) :
    Nat.choose (m + k) k ∣ Finset.lcmInterval m k := by
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hch_pos : 0 < Nat.choose (m + k) k := Nat.choose_pos (by omega)
  refine (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hch_pos)
    (Nat.ne_of_gt (lcmInterval_pos m k))).1 fun p => ?_
  by_cases hp : p.Prime
  · set B := m + k + 2
    have hB_mk : m + k < p ^ B :=
      lt_of_lt_of_le (lt_of_le_of_lt (by omega : m + k ≤ B) Nat.lt_two_pow_self)
        (Nat.pow_le_pow_left hp.two_le B)
    have hB_win : ∀ a ∈ Finset.Ioc m (m + k), a < p ^ B := fun a ha => by
      have := (Finset.mem_Ioc.mp ha).2; omega
    have hfac_eq : k.factorial.factorization p + (Nat.choose (m + k) k).factorization p =
        (prodInterval m k).factorization p := by
      have h1 := congrArg (fun x => x.factorization p) (factorial_mul_choose_eq_prodInterval m k)
      rw [Nat.factorization_mul (Nat.factorial_ne_zero k) (Nat.ne_of_gt hch_pos)] at h1
      simpa [Finsupp.add_apply] using h1
    rw [factorization_factorial_eq_sum_div hp (lt_of_le_of_lt (by omega) hB_mk),
        factorization_prodInterval_eq_sum_powerCount hp hB_win] at hfac_eq
    set v := (Finset.lcmInterval m k).factorization p
    have hv_lt_B : v < B := by
      have hne : (Finset.Ioc m (m + k)).Nonempty :=
        ⟨m + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
      obtain ⟨a0, ha0_mem, ha0_sup⟩ :=
        Finset.exists_mem_eq_sup (Finset.Ioc m (m + k)) hne (fun a => a.factorization p)
      have ha0_fac : a0.factorization p = v := by
        rw [← ha0_sup]; exact (factorization_lcmInterval m k p).symm
      have hdvd : p ^ v ∣ a0 := by
        rw [← ha0_fac]
        exact (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (mem_Ioc_pos ha0_mem))).mpr le_rfl
      exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp
        (lt_of_le_of_lt (Nat.le_of_dvd (mem_Ioc_pos ha0_mem) hdvd) (hB_win a0 ha0_mem))
    have hterm : ∀ r ∈ Finset.Ico 1 B,
        powerCount m k (p ^ r) ≤ k / p ^ r + (if r ≤ v then 1 else 0) := by
      intro r _
      by_cases hrv : r ≤ v
      · rw [if_pos hrv]; exact (powerCount_bounds m k (p ^ r) (Nat.pow_pos hp.pos)).2
      · rw [if_neg hrv]
        have hpc0 : powerCount m k (p ^ r) = 0 := by
          unfold powerCount; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro a ha hdvd
          have hge := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (mem_Ioc_pos ha))).mp hdvd
          have hle : a.factorization p ≤ v := by
            dsimp [v]; rw [factorization_lcmInterval m k p]
            exact Finset.le_sup (f := fun x : ℕ => x.factorization p) ha
          omega
        rw [hpc0]; exact Nat.zero_le _
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib] at hsum_le
    have hfilt : (Finset.Ico 1 B).filter (fun r => r ≤ v) = Finset.Ico 1 (v + 1) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    have hcount : ∑ r ∈ Finset.Ico 1 B, (if r ≤ v then 1 else 0) = v := by
      rw [Finset.sum_boole, hfilt, Nat.card_Ico, Nat.cast_id]; omega
    omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Prime-valuation form of `choose_m_add_k_dvd_lcmInterval`. -/
private theorem factorization_choose_le_lcmInterval (m k p : ℕ) :
    (Nat.choose (m + k) k).factorization p ≤ (Finset.lcmInterval m k).factorization p :=
  (Nat.factorization_le_iff_dvd (Nat.ne_of_gt (Nat.choose_pos (by omega)))
    (Nat.ne_of_gt (lcmInterval_pos m k))).mpr (choose_m_add_k_dvd_lcmInterval m k) p

/-- Shifted-window LCM divisibility: for `s ≤ H`,
`Finset.lcmInterval (H - s) s ∣ L s * Nat.choose H s`. -/
private theorem lcmInterval_dvd_L_mul_choose {H s : ℕ} (hsH : s ≤ H) :
    Finset.lcmInterval (H - s) s ∣ L s * Nat.choose H s := by
  by_cases hs0 : s = 0
  · subst hs0; simp [L, Finset.lcmInterval]
  have hL0_pos : 0 < L s := L_pos s
  have hch_pos : 0 < Nat.choose H s := Nat.choose_pos hsH
  refine (Nat.factorization_le_iff_dvd (Nat.ne_of_gt (lcmInterval_pos (H - s) s))
    (mul_ne_zero (Nat.ne_of_gt hL0_pos) (Nat.ne_of_gt hch_pos))).1 fun p => ?_
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (Nat.ne_of_gt hL0_pos) (Nat.ne_of_gt hch_pos), Finsupp.add_apply]
    set u := (L s).factorization p
    set v := (Finset.lcmInterval (H - s) s).factorization p
    by_cases hv : v ≤ u
    · omega
    · have hne : (Finset.Ioc (H - s) (H - s + s)).Nonempty :=
        ⟨H - s + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩
      obtain ⟨a0, ha0_mem, ha0_sup⟩ :=
        Finset.exists_mem_eq_sup (Finset.Ioc (H - s) (H - s + s)) hne (fun a => a.factorization p)
      have ha0_fac : a0.factorization p = v := by
        rw [← ha0_sup]; exact (factorization_lcmInterval (H - s) s p).symm
      set B := H + 2
      have hBH : H < p ^ B :=
        lt_of_lt_of_le (lt_of_le_of_lt (by omega : H ≤ B) Nat.lt_two_pow_self)
          (Nat.pow_le_pow_left hp.two_le B)
      have hB_win : ∀ a ∈ Finset.Ioc (H - s) (H - s + s), a < p ^ B := fun a ha => by
        have := (Finset.mem_Ioc.mp ha).2; omega
      have hv_lt_B : v < B := by
        have hdvd : p ^ v ∣ a0 := by
          rw [← ha0_fac]
          exact (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (mem_Ioc_pos ha0_mem))).mpr le_rfl
        exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp
          (lt_of_le_of_lt (Nat.le_of_dvd (mem_Ioc_pos ha0_mem) hdvd) (hB_win a0 ha0_mem))
      have hprod_eq : s.factorial * Nat.choose H s = prodInterval (H - s) s := by
        simpa [Nat.sub_add_cancel hsH] using factorial_mul_choose_eq_prodInterval (H - s) s
      have hfac_eq : s.factorial.factorization p + (Nat.choose H s).factorization p =
          (prodInterval (H - s) s).factorization p := by
        have h1 := congrArg (fun x => x.factorization p) hprod_eq
        rw [Nat.factorization_mul (Nat.factorial_ne_zero s) (Nat.ne_of_gt hch_pos)] at h1
        simpa [Finsupp.add_apply] using h1
      rw [factorization_factorial_eq_sum_div hp (lt_of_le_of_lt hsH hBH),
          factorization_prodInterval_eq_sum_powerCount hp hB_win] at hfac_eq
      have hterm : ∀ r ∈ Finset.Ico 1 B,
          s / p ^ r + (if u < r ∧ r ≤ v then 1 else 0) ≤ powerCount (H - s) s (p ^ r) := by
        intro r _
        by_cases hcond : u < r ∧ r ≤ v
        · rw [if_pos hcond]
          have hdiv0 : s / p ^ r = 0 :=
            Nat.div_eq_of_lt (lt_pow_of_gt_factorization_L hp hcond.1)
          have hdvd_a0 : p ^ r ∣ a0 :=
            (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (mem_Ioc_pos ha0_mem))).mpr (by omega)
          have hpc1 : 1 ≤ powerCount (H - s) s (p ^ r) :=
            Finset.card_pos.mpr ⟨a0, Finset.mem_filter.mpr ⟨ha0_mem, hdvd_a0⟩⟩
          omega
        · rw [if_neg hcond]
          have := (powerCount_bounds (H - s) s (p ^ r) (Nat.pow_pos hp.pos)).1; omega
      have hsum_le := Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib] at hsum_le
      have hfilt : (Finset.Ico 1 B).filter (fun r => u < r ∧ r ≤ v) =
          Finset.Ico (u + 1) (v + 1) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      have hcount : ∑ r ∈ Finset.Ico 1 B, (if u < r ∧ r ≤ v then 1 else 0) = v - u := by
        rw [Finset.sum_boole, hfilt, Nat.card_Ico, Nat.cast_id]; omega
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Difference-window divisibility on exact width `2 * k - 1`. -/
private theorem choose_m_add_k_dvd_diff_lcm_exact {m n k : ℕ} (hk : 1 ≤ k)
    (h_eq : Finset.lcmInterval m k = Finset.lcmInterval n k) (h_sep : n + k ≤ m) :
    Nat.choose (m + k) k ∣ L (m - n + k - 1) ∧
      Nat.choose (m + k) k ∣ Finset.lcmInterval (m - n - k) (2 * k - 1) := by
  have hch_pos : 0 < Nat.choose (m + k) k := Nat.choose_pos (by omega)
  have h_diff_prime : ∀ p : ℕ, p.Prime →
      (Nat.choose (m + k) k).factorization p ≤ (L (m - n + k - 1)).factorization p ∧
        (Nat.choose (m + k) k).factorization p ≤
          (Finset.lcmInterval (m - n - k) (2 * k - 1)).factorization p := by
    intro p hp
    set e := (Nat.choose (m + k) k).factorization p
    have he_m : e ≤ (Finset.lcmInterval m k).factorization p :=
      factorization_choose_le_lcmInterval m k p
    have he_n : e ≤ (Finset.lcmInterval n k).factorization p := by rw [← h_eq]; exact he_m
    obtain ⟨a, ha_mem, ha_sup⟩ := Finset.exists_mem_eq_sup (Finset.Ioc m (m + k))
      ⟨m + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩ (fun x => x.factorization p)
    obtain ⟨b, hb_mem, hb_sup⟩ := Finset.exists_mem_eq_sup (Finset.Ioc n (n + k))
      ⟨n + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩⟩ (fun x => x.factorization p)
    have ha_dvd : p ^ e ∣ a :=
      (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (mem_Ioc_pos ha_mem))).mpr
        (by rw [← ha_sup, ← factorization_lcmInterval m k p]; exact he_m)
    have hb_dvd : p ^ e ∣ b :=
      (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt (mem_Ioc_pos hb_mem))).mpr
        (by rw [← hb_sup, ← factorization_lcmInterval n k p]; exact he_n)
    have ha_b := Finset.mem_Ioc.mp ha_mem
    have hb_b := Finset.mem_Ioc.mp hb_mem
    have hsub_fac : e ≤ (a - b).factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mp (Nat.dvd_sub ha_dvd hb_dvd)
    constructor
    · unfold L; rw [factorization_lcmInterval 0 (m - n + k - 1) p]
      exact hsub_fac.trans (Finset.le_sup (f := fun x : ℕ => x.factorization p)
        (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩))
    · rw [factorization_lcmInterval (m - n - k) (2 * k - 1) p]
      exact hsub_fac.trans (Finset.le_sup (f := fun x : ℕ => x.factorization p)
        (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩))
  constructor
  · refine (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hch_pos)
      (Nat.ne_of_gt (L_pos (m - n + k - 1)))).1 fun p => ?_
    by_cases hp : p.Prime
    · exact (h_diff_prime p hp).1
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · refine (Nat.factorization_le_iff_dvd (Nat.ne_of_gt hch_pos)
      (Nat.ne_of_gt (lcmInterval_pos (m - n - k) (2 * k - 1)))).1 fun p => ?_
    by_cases hp : p.Prime
    · exact (h_diff_prime p hp).2
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Block-LCM transfer inequality on exact width `2 * k - 1`:
`Nat.choose (m + k) k ≤ L (2 * k - 1) * Nat.choose (d + k - 1) (2 * k - 1)`. -/
private theorem choose_m_add_k_le_L_mul_choose_diff {m n k : ℕ} (hk : 1 ≤ k)
    (h_eq : Finset.lcmInterval m k = Finset.lcmInterval n k) (h_sep : n + k ≤ m) :
    Nat.choose (m + k) k ≤ L (2 * k - 1) * Nat.choose (m - n + k - 1) (2 * k - 1) := by
  have hdvd1 := (choose_m_add_k_dvd_diff_lcm_exact hk h_eq h_sep).2
  have hsH : 2 * k - 1 ≤ m - n + k - 1 := by omega
  have hsub : m - n + k - 1 - (2 * k - 1) = m - n - k := by omega
  have hdvd2 : Finset.lcmInterval (m - n - k) (2 * k - 1) ∣
      L (2 * k - 1) * Nat.choose (m - n + k - 1) (2 * k - 1) := by
    simpa [hsub] using lcmInterval_dvd_L_mul_choose hsH
  exact Nat.le_of_dvd (mul_pos (L_pos _) (Nat.choose_pos hsH)) (dvd_trans hdvd1 hdvd2)

-- =============================================================================
-- SECTION 3: ELEMENTARY HANSON BOUND (`L s <= 3 ^ s` FOR ALL `s : Nat`)
-- =============================================================================

/-- Single step checking `L (n + 1) ≤ 3 ^ (n + 1)` while propagating `(L n, 3 ^ n)`. -/
private def checkLcmStep (acc pow3 n : ℕ) : Option (ℕ × ℕ) :=
  let acc' := Nat.lcm (n + 1) acc
  let pow3' := pow3 * 3
  if acc' ≤ pow3' then some (acc', pow3') else none

/-- Balanced binary tree checker for `L s ≤ 3 ^ s` over `lo < s ≤ lo + 2 ^ d`
with recursion depth `d` (zero `maxRecDepth` blowup). -/
private def checkLcmTree : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, lo, acc, pow3 => checkLcmStep acc pow3 lo
  | d + 1, lo, acc, pow3 =>
    match checkLcmTree d lo acc pow3 with
    | none => none
    | some (acc1, pow31) => checkLcmTree d (lo + 2 ^ d) acc1 pow31

private lemma checkLcmTree_sound :
    ∀ d lo acc pow3 res, acc = L lo → pow3 = 3 ^ lo →
      checkLcmTree d lo acc pow3 = some res →
      res.1 = L (lo + 2 ^ d) ∧ res.2 = 3 ^ (lo + 2 ^ d) ∧
        ∀ s, lo < s → s ≤ lo + 2 ^ d → L s ≤ 3 ^ s := by
  intro d
  induction d with
  | zero =>
    intro lo acc pow3 res hacc hpow hres
    unfold checkLcmTree checkLcmStep at hres; dsimp only at hres
    by_cases hle : Nat.lcm (lo + 1) acc ≤ pow3 * 3
    · rw [if_pos hle] at hres; injection hres with hpair; rw [← hpair]
      have hL1 : Nat.lcm (lo + 1) acc = L (lo + 1) := by rw [hacc, ← L_succ lo]
      have hp1 : pow3 * 3 = 3 ^ (lo + 1) := by rw [hpow, pow_succ]
      refine ⟨by simpa using hL1, by simpa using hp1, fun s hs1 hs2 => ?_⟩
      have hseq : s = lo + 1 := by simp at hs2; omega
      subst hseq; rw [← hL1, ← hp1]; exact hle
    · rw [if_neg hle] at hres; cases hres
  | succ d ih =>
    intro lo acc pow3 res hacc hpow hres
    unfold checkLcmTree at hres
    cases hleft : checkLcmTree d lo acc pow3 with
    | none => rw [hleft] at hres; cases hres
    | some p =>
      rcases p with ⟨acc1, pow31⟩
      rw [hleft] at hres
      have h1 := ih lo acc pow3 (acc1, pow31) hacc hpow hleft
      have h2 := ih (lo + 2 ^ d) acc1 pow31 res h1.1 h1.2.1 hres
      have hadd : lo + 2 ^ d + 2 ^ d = lo + 2 ^ (d + 1) := by rw [pow_succ]; omega
      refine ⟨by simpa [hadd] using h2.1, by simpa [hadd] using h2.2.1, fun s hs1 hs2 => ?_⟩
      rcases le_or_gt s (lo + 2 ^ d) with hle | hgt
      · exact h1.2.2 s hs1 hle
      · exact h2.2.2 s hgt (by omega)

private lemma checkLcmTree_2048_isSome : (checkLcmTree 11 0 1 1).isSome = true := by decide

private lemma L_le_three_pow_of_le_2048 {s : ℕ} (hs : s ≤ 2048) : L s ≤ 3 ^ s := by
  by_cases hs0 : s = 0
  · subst hs0; rw [L_zero]; simp
  · obtain ⟨res, hres⟩ := Option.isSome_iff_exists.mp checkLcmTree_2048_isSome
    have hsound := checkLcmTree_sound 11 0 1 1 res L_zero.symm (by simp) hres
    exact hsound.2.2 s (Nat.pos_of_ne_zero hs0) (hs.trans (by decide))

private lemma choose_mul_pow_mul_pow_le (x y u v : ℕ) :
    Nat.choose (x + y) x * u ^ x * v ^ y ≤ (u + v) ^ (x + y) := by
  rw [add_pow]
  have hle := Finset.single_le_sum
    (f := fun m => u ^ m * v ^ (x + y - m) * Nat.choose (x + y) m)
    (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : x < x + y + 1))
  rw [show x + y - x = y by omega] at hle
  calc
    Nat.choose (x + y) x * u ^ x * v ^ y = u ^ x * v ^ y * Nat.choose (x + y) x := by ring
    _ ≤ ∑ m ∈ Finset.range (x + y + 1), u ^ m * v ^ (x + y - m) * Nat.choose (x + y) m := hle

private lemma hanson_sum_bounds (n : ℕ) :
    n / 2 + n / 3 + n / 7 + n / 43 + n / 1806 ≤ n ∧
      n ≤ n / 2 + n / 3 + n / 7 + n / 43 + n / 1806 + 4 := by
  have := Nat.div_add_mod n 2; have := Nat.div_add_mod n 3
  have := Nat.div_add_mod n 7; have := Nat.div_add_mod n 43
  have := Nat.div_add_mod n 1806
  have : n % 2 < 2 := Nat.mod_lt n (by decide)
  have : n % 3 < 3 := Nat.mod_lt n (by decide)
  have : n % 7 < 7 := Nat.mod_lt n (by decide)
  have : n % 43 < 43 := Nat.mod_lt n (by decide)
  have : n % 1806 < 1806 := Nat.mod_lt n (by decide)
  omega

private lemma hanson_step_strict {x : ℕ} (hx1 : 1 ≤ x) (hx2 : x < 1806) :
    x / 2 + x / 3 + x / 7 + x / 43 + x / 1806 + 1 ≤ x := by
  have := Nat.div_add_mod x 2; have := Nat.div_add_mod x 3
  have := Nat.div_add_mod x 7; have := Nat.div_add_mod x 43
  have : x / 1806 = 0 := Nat.div_eq_of_lt hx2
  omega

private def hansonSum (n : ℕ) : ℕ :=
  n / 2 + n / 3 + n / 7 + n / 43 + n / 1806

private def hansonFacProd (n : ℕ) : ℕ :=
  (n / 2).factorial * (n / 3).factorial * (n / 7).factorial *
    (n / 43).factorial * (n / 1806).factorial

private def hansonProd (n : ℕ) : ℕ :=
  2 ^ (n / 2) * 3 ^ (n / 3) * 7 ^ (n / 7) * 43 ^ (n / 43) * 5418 ^ (n / 1806)

private def hansonCore (n : ℕ) : ℕ :=
  let S := hansonSum n
  Nat.choose S (n / 2) * Nat.choose (S - n / 2) (n / 3) *
    Nat.choose (S - n / 2 - n / 3) (n / 7) *
    Nat.choose (S - n / 2 - n / 3 - n / 7) (n / 43)

private def hansonMult (n : ℕ) : ℕ :=
  n.descFactorial (n - hansonSum n) * hansonCore n

private lemma hansonCore_mul_factorials (n : ℕ) :
    hansonCore n * hansonFacProd n = (hansonSum n).factorial := by
  unfold hansonCore hansonFacProd
  set b1 := n / 2; set b2 := n / 3; set b3 := n / 7; set b4 := n / 43; set b5 := n / 1806
  set S := hansonSum n
  have hS : S = b1 + b2 + b3 + b4 + b5 := rfl
  have h4 : Nat.choose (S - b1 - b2 - b3) b4 * b4.factorial * b5.factorial =
      (S - b1 - b2 - b3).factorial := by
    have hsub : S - b1 - b2 - b3 - b4 = b5 := by omega
    simpa [hsub] using Nat.choose_mul_factorial_mul_factorial (by omega : b4 ≤ S - b1 - b2 - b3)
  have h3 := Nat.choose_mul_factorial_mul_factorial (by omega : b3 ≤ S - b1 - b2)
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : b2 ≤ S - b1)
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : b1 ≤ S)
  calc
    Nat.choose S b1 * Nat.choose (S - b1) b2 *
        Nat.choose (S - b1 - b2) b3 * Nat.choose (S - b1 - b2 - b3) b4 *
        (b1.factorial * b2.factorial * b3.factorial * b4.factorial * b5.factorial)
        = Nat.choose S b1 * b1.factorial *
            (Nat.choose (S - b1) b2 * b2.factorial *
              (Nat.choose (S - b1 - b2) b3 * b3.factorial *
                (Nat.choose (S - b1 - b2 - b3) b4 * b4.factorial * b5.factorial))) := by ring
    _ = S.factorial := by rw [h4, h3, h2, h1]

private lemma hansonMult_mul_factorials (n : ℕ) :
    hansonMult n * hansonFacProd n = n.factorial := by
  unfold hansonMult
  set S := hansonSum n
  have hSn : S ≤ n := (hanson_sum_bounds n).1
  have hdesc : n.descFactorial (n - S) * S.factorial = n.factorial := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    have hch := Nat.choose_mul_factorial_mul_factorial (by omega : n - S ≤ n)
    rw [show n - (n - S) = S by omega] at hch
    calc
      (n - S).factorial * Nat.choose n (n - S) * S.factorial
          = Nat.choose n (n - S) * (n - S).factorial * S.factorial := by ring
      _ = n.factorial := hch
  rw [mul_assoc, hansonCore_mul_factorials, hdesc]

private lemma hansonMult_pos (n : ℕ) : 0 < hansonMult n := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  have h := hansonMult_mul_factorials n
  rw [h0, zero_mul] at h
  exact Nat.factorial_ne_zero n h.symm

private lemma hanson_lcm_dvd (n : ℕ) : L n ∣ L (n / 1806) * hansonMult n := by
  by_cases hn0 : n = 0
  · subst hn0; rw [L_zero]; exact one_dvd _
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
  have hLsub_pos : 0 < L (n / 1806) := L_pos (n / 1806)
  have hM_pos : 0 < hansonMult n := hansonMult_pos n
  refine (Nat.factorization_le_iff_dvd (Nat.ne_of_gt (L_pos n))
    (mul_ne_zero (Nat.ne_of_gt hLsub_pos) (Nat.ne_of_gt hM_pos))).1 fun p => ?_
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul (Nat.ne_of_gt hLsub_pos) (Nat.ne_of_gt hM_pos), Finsupp.add_apply]
    set u := (L (n / 1806)).factorization p
    set v := (L n).factorization p
    by_cases hvu : v ≤ u
    · omega
    · set B := n + 2
      have hBn : n < p ^ B :=
        lt_of_lt_of_le (lt_of_le_of_lt (by omega : n ≤ B) Nat.lt_two_pow_self)
          (Nat.pow_le_pow_left hp.two_le B)
      have hv_lt_B : v < B :=
        (Nat.pow_lt_pow_iff_right hp.one_lt).mp
          (lt_of_le_of_lt (pow_le_of_le_factorization_L hn1 hp le_rfl) hBn)
      have hfac_eq : (hansonMult n).factorization p +
          ((n / 2).factorial.factorization p + (n / 3).factorial.factorization p +
            (n / 7).factorial.factorization p + (n / 43).factorial.factorization p +
            (n / 1806).factorial.factorization p) = n.factorial.factorization p := by
        have h1 := congrArg (fun x => x.factorization p) (hansonMult_mul_factorials n)
        unfold hansonFacProd at h1
        have hf2 := Nat.factorial_ne_zero (n / 2)
        have hf3 := Nat.factorial_ne_zero (n / 3)
        have hf7 := Nat.factorial_ne_zero (n / 7)
        have hf43 := Nat.factorial_ne_zero (n / 43)
        have hf1806 := Nat.factorial_ne_zero (n / 1806)
        rw [Nat.factorization_mul (Nat.ne_of_gt hM_pos)
              (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hf2 hf3) hf7) hf43) hf1806),
            Nat.factorization_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hf2 hf3) hf7) hf43) hf1806,
            Nat.factorization_mul (mul_ne_zero (mul_ne_zero hf2 hf3) hf7) hf43,
            Nat.factorization_mul (mul_ne_zero hf2 hf3) hf7,
            Nat.factorization_mul hf2 hf3] at h1
        simp only [Finsupp.add_apply] at h1; omega
      rw [factorization_factorial_eq_sum_div hp hBn,
          factorization_factorial_eq_sum_div hp (lt_of_le_of_lt (Nat.div_le_self n 2) hBn),
          factorization_factorial_eq_sum_div hp (lt_of_le_of_lt (Nat.div_le_self n 3) hBn),
          factorization_factorial_eq_sum_div hp (lt_of_le_of_lt (Nat.div_le_self n 7) hBn),
          factorization_factorial_eq_sum_div hp (lt_of_le_of_lt (Nat.div_le_self n 43) hBn),
          factorization_factorial_eq_sum_div hp (lt_of_le_of_lt (Nat.div_le_self n 1806) hBn)]
        at hfac_eq
      have hterm : ∀ t ∈ Finset.Ico 1 B,
          (n / 2 / p ^ t + n / 3 / p ^ t + n / 7 / p ^ t + n / 43 / p ^ t +
            n / 1806 / p ^ t) + (if u < t ∧ t ≤ v then 1 else 0) ≤ n / p ^ t := by
        intro t _
        have hcomm : ∀ c : ℕ, n / c / p ^ t = n / p ^ t / c := fun c => by
          rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
        rw [hcomm 2, hcomm 3, hcomm 7, hcomm 43, hcomm 1806]
        by_cases hcond : u < t ∧ t ≤ v
        · rw [if_pos hcond]
          have hpt_pos : 0 < p ^ t := Nat.pow_pos hp.pos
          have hx1 : 1 ≤ n / p ^ t :=
            (Nat.le_div_iff_mul_le hpt_pos).mpr
              (by simpa using pow_le_of_le_factorization_L hn1 hp hcond.2)
          have hlt_sub : n / 1806 < p ^ t := lt_pow_of_gt_factorization_L hp hcond.1
          have hx2 : n / p ^ t < 1806 := by
            by_contra hge
            have hmul : 1806 * p ^ t ≤ n := (Nat.le_div_iff_mul_le hpt_pos).mp (by omega)
            have hle_sub : p ^ t ≤ n / 1806 :=
              (Nat.le_div_iff_mul_le (by decide : 0 < 1806)).mpr (by rw [mul_comm]; exact hmul)
            omega
          exact hanson_step_strict hx1 hx2
        · rw [if_neg hcond]
          have := (hanson_sum_bounds (n / p ^ t)).1; omega
      have hsum_le := Finset.sum_le_sum hterm
      simp only [Finset.sum_add_distrib] at hsum_le
      have hfilt : (Finset.Ico 1 B).filter (fun t => u < t ∧ t ≤ v) =
          Finset.Ico (u + 1) (v + 1) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      have hcount : ∑ t ∈ Finset.Ico 1 B, (if u < t ∧ t ≤ v then 1 else 0) = v - u := by
        rw [Finset.sum_boole, hfilt, Nat.card_Ico, Nat.cast_id]; omega
      omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma hansonCore_le (n : ℕ) :
    hansonCore n ≤
      2 ^ (n / 2) * 3 ^ (n / 3) * 7 ^ (n / 7) * 43 ^ (n / 43) * 1806 ^ (n / 1806) := by
  set b1 := n / 2; set b2 := n / 3; set b3 := n / 7; set b4 := n / 43; set b5 := n / 1806
  set S := hansonSum n
  have hS : S = b1 + b2 + b3 + b4 + b5 := rfl
  have h1 : Nat.choose S b1 * 903 ^ b1 * 903 ^ (S - b1) ≤ 1806 ^ S := by
    simpa [show b1 + (S - b1) = S by omega] using choose_mul_pow_mul_pow_le b1 (S - b1) 903 903
  have h2 : Nat.choose (S - b1) b2 * 602 ^ b2 * 301 ^ (S - b1 - b2) ≤ 903 ^ (S - b1) := by
    simpa [show b2 + (S - b1 - b2) = S - b1 by omega] using
      choose_mul_pow_mul_pow_le b2 (S - b1 - b2) 602 301
  have h3 : Nat.choose (S - b1 - b2) b3 * 258 ^ b3 * 43 ^ (S - b1 - b2 - b3) ≤
      301 ^ (S - b1 - b2) := by
    simpa [show b3 + (S - b1 - b2 - b3) = S - b1 - b2 by omega] using
      choose_mul_pow_mul_pow_le b3 (S - b1 - b2 - b3) 258 43
  have h4 : Nat.choose (S - b1 - b2 - b3) b4 * 42 ^ b4 * 1 ^ b5 ≤ 43 ^ (S - b1 - b2 - b3) := by
    simpa [show b4 + b5 = S - b1 - b2 - b3 by omega] using
      choose_mul_pow_mul_pow_le b4 b5 42 1
  set W := 903 ^ b1 * 602 ^ b2 * 258 ^ b3 * 42 ^ b4 * 1 ^ b5
  set P := 2 ^ b1 * 3 ^ b2 * 7 ^ b3 * 43 ^ b4 * 1806 ^ b5
  have hcomb : hansonCore n * W ≤ 1806 ^ S := by
    unfold hansonCore
    calc
      (Nat.choose S b1 * Nat.choose (S - b1) b2 *
          Nat.choose (S - b1 - b2) b3 * Nat.choose (S - b1 - b2 - b3) b4) * W
          = (Nat.choose S b1 * 903 ^ b1) * ((Nat.choose (S - b1) b2 * 602 ^ b2) *
              ((Nat.choose (S - b1 - b2) b3 * 258 ^ b3) *
                (Nat.choose (S - b1 - b2 - b3) b4 * 42 ^ b4 * 1 ^ b5))) := by dsimp [W]; ring
      _ ≤ (Nat.choose S b1 * 903 ^ b1) * ((Nat.choose (S - b1) b2 * 602 ^ b2) *
            ((Nat.choose (S - b1 - b2) b3 * 258 ^ b3) * 43 ^ (S - b1 - b2 - b3))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4))
      _ ≤ (Nat.choose S b1 * 903 ^ b1) *
            ((Nat.choose (S - b1) b2 * 602 ^ b2) * 301 ^ (S - b1 - b2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by simpa [mul_assoc] using h3))
      _ ≤ (Nat.choose S b1 * 903 ^ b1) * 903 ^ (S - b1) :=
          Nat.mul_le_mul_left _ (by simpa [mul_assoc] using h2)
      _ ≤ 1806 ^ S := by simpa [mul_assoc] using h1
  have hWP : W * P = 1806 ^ S := by
    have h1 : 903 ^ b1 * 2 ^ b1 = 1806 ^ b1 := by rw [← mul_pow]; norm_num
    have h2 : 602 ^ b2 * 3 ^ b2 = 1806 ^ b2 := by rw [← mul_pow]; norm_num
    have h3 : 258 ^ b3 * 7 ^ b3 = 1806 ^ b3 := by rw [← mul_pow]; norm_num
    have h4 : 42 ^ b4 * 43 ^ b4 = 1806 ^ b4 := by rw [← mul_pow]; norm_num
    have h5 : 1 ^ b5 * 1806 ^ b5 = 1806 ^ b5 := by rw [one_pow, one_mul]
    calc
      W * P = (903 ^ b1 * 2 ^ b1) * (602 ^ b2 * 3 ^ b2) * (258 ^ b3 * 7 ^ b3) *
          (42 ^ b4 * 43 ^ b4) * (1 ^ b5 * 1806 ^ b5) := by dsimp [W, P]; ring
      _ = 1806 ^ b1 * 1806 ^ b2 * 1806 ^ b3 * 1806 ^ b4 * 1806 ^ b5 := by
          rw [h1, h2, h3, h4, h5]
      _ = 1806 ^ S := by simp only [hS, pow_add]
  have hmul : hansonCore n * 1806 ^ S ≤ P * 1806 ^ S := by
    calc
      hansonCore n * 1806 ^ S = hansonCore n * W * P := by rw [← hWP]; ring
      _ ≤ 1806 ^ S * P := Nat.mul_le_mul_right P hcomb
      _ = P * 1806 ^ S := mul_comm _ _
  exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide : 0 < 1806))

private lemma descFactorial_le_pow (n r : ℕ) : n.descFactorial r ≤ n ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, _root_.pow_succ']
    exact Nat.mul_le_mul (Nat.sub_le n r) ih

private lemma hansonMult_le {n : ℕ} (hn : 1 ≤ n) :
    hansonMult n ≤
      n ^ 4 * (2 ^ (n / 2) * 3 ^ (n / 3) * 7 ^ (n / 7) * 43 ^ (n / 43) * 1806 ^ (n / 1806)) := by
  unfold hansonMult
  have hr : n - hansonSum n ≤ 4 := by have := (hanson_sum_bounds n).2; unfold hansonSum; omega
  exact Nat.mul_le_mul
    ((descFactorial_le_pow n _).trans (Nat.pow_le_pow_right hn hr)) (hansonCore_le n)

private lemma pow_le_rat_pow {a d p q b n : ℕ}
    (hqp : q ≤ p) (hbd : d * b ≤ n) (hbase : a * q ^ d ≤ p ^ d) :
    a ^ b * q ^ n ≤ p ^ n := by
  have h1 : a ^ b * q ^ (d * b) ≤ p ^ (d * b) := by
    calc
      a ^ b * q ^ (d * b) = (a * q ^ d) ^ b := by rw [pow_mul, ← mul_pow]
      _ ≤ (p ^ d) ^ b := Nat.pow_le_pow_left hbase b
      _ = p ^ (d * b) := by rw [← pow_mul]
  calc
    a ^ b * q ^ n = (a ^ b * q ^ (d * b)) * q ^ (n - d * b) := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hbd]
    _ ≤ p ^ (d * b) * p ^ (n - d * b) := Nat.mul_le_mul h1 (Nat.pow_le_pow_left hqp _)
    _ = p ^ n := by rw [← pow_add, Nat.add_sub_of_le hbd]

private lemma hanson_prod_rat_bound (n : ℕ) :
    hansonProd n * 126136192 ^ n ≤ 3 ^ n * 124261775 ^ n := by
  have h1 : 2 ^ (n / 2) * 70 ^ n ≤ 99 ^ n :=
    pow_le_rat_pow (by decide) (Nat.mul_div_le n 2) (by decide)
  have h2 : 3 ^ (n / 3) * 52 ^ n ≤ 75 ^ n :=
    pow_le_rat_pow (by decide) (Nat.mul_div_le n 3) (by decide)
  have h3 : 7 ^ (n / 7) * 78 ^ n ≤ 103 ^ n :=
    pow_le_rat_pow (by decide) (Nat.mul_div_le n 7) (by decide)
  have h4 : 43 ^ (n / 43) * 98 ^ n ≤ 107 ^ n :=
    pow_le_rat_pow (by decide) (Nat.mul_div_le n 43) (by decide)
  have h5 : 5418 ^ (n / 1806) * 204 ^ n ≤ 205 ^ n := by
    have hbd : 225 * (8 * (n / 1806)) ≤ n := by have := Nat.mul_div_le n 1806; omega
    calc
      5418 ^ (n / 1806) * 204 ^ n
          ≤ (3 ^ 8) ^ (n / 1806) * 204 ^ n :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
      _ = 3 ^ (8 * (n / 1806)) * 204 ^ n := by rw [← pow_mul]
      _ ≤ 205 ^ n := pow_le_rat_pow (by decide) hbd (by decide)
  have hQ : hansonProd n * (70 * 52 * 78 * 98 * 204) ^ n ≤ (99 * 75 * 103 * 107 * 205) ^ n := by
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4) h5
    calc
      hansonProd n * (70 * 52 * 78 * 98 * 204) ^ n
          = (2 ^ (n / 2) * 70 ^ n) * (3 ^ (n / 3) * 52 ^ n) * (7 ^ (n / 7) * 78 ^ n) *
              (43 ^ (n / 43) * 98 ^ n) * (5418 ^ (n / 1806) * 204 ^ n) := by
            unfold hansonProd; simp only [mul_pow]; ring
      _ ≤ 99 ^ n * 75 ^ n * 103 ^ n * 107 ^ n * 205 ^ n := hmul
      _ = (99 * 75 * 103 * 107 * 205) ^ n := by rw [← mul_pow, ← mul_pow, ← mul_pow, ← mul_pow]
  have hrat : (99 * 75 * 103 * 107 * 205) * 126136192 =
      3 * 124261775 * (70 * 52 * 78 * 98 * 204) := by decide
  have hscaled : hansonProd n * 126136192 ^ n * (70 * 52 * 78 * 98 * 204) ^ n ≤
      (3 ^ n * 124261775 ^ n) * (70 * 52 * 78 * 98 * 204) ^ n := by
    calc
      hansonProd n * 126136192 ^ n * (70 * 52 * 78 * 98 * 204) ^ n
          = hansonProd n * (70 * 52 * 78 * 98 * 204) ^ n * 126136192 ^ n := by ring
      _ ≤ (99 * 75 * 103 * 107 * 205) ^ n * 126136192 ^ n := Nat.mul_le_mul_right _ hQ
      _ = ((99 * 75 * 103 * 107 * 205) * 126136192) ^ n := by rw [← mul_pow]
      _ = (3 * 124261775 * (70 * 52 * 78 * 98 * 204)) ^ n := by rw [hrat]
      _ = (3 ^ n * 124261775 ^ n) * (70 * 52 * 78 * 98 * 204) ^ n := by rw [mul_pow, mul_pow]
  exact Nat.le_of_mul_le_mul_right hscaled (Nat.pow_pos (by decide : 0 < 70 * 52 * 78 * 98 * 204))

private lemma poly_pow_le_pow_of_ge_2048 {n : ℕ} (hn : 2048 ≤ n) :
    n ^ 4 * 124261775 ^ n ≤ 126136192 ^ n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h186 : 16 * 124261775 ^ 186 ≤ 126136192 ^ 186 := by decide
    have h2046 : 16 ^ 11 * 124261775 ^ (186 * 11) ≤ 126136192 ^ (186 * 11) := by
      calc
        16 ^ 11 * 124261775 ^ (186 * 11) = (16 * 124261775 ^ 186) ^ 11 := by rw [pow_mul, ← mul_pow]
        _ ≤ (126136192 ^ 186) ^ 11 := Nat.pow_le_pow_left h186 11
        _ = 126136192 ^ (186 * 11) := by rw [← pow_mul]
    rw [show (2048 : ℕ) ^ 4 = 16 ^ 11 by decide]
    calc
      16 ^ 11 * 124261775 ^ 2048
          = (16 ^ 11 * 124261775 ^ (186 * 11)) * 124261775 ^ 2 := by
            rw [show (2048 : ℕ) = 186 * 11 + 2 by decide, pow_add, mul_assoc]
      _ ≤ 126136192 ^ (186 * 11) * 126136192 ^ 2 := Nat.mul_le_mul h2046 (by decide)
      _ = 126136192 ^ 2048 := by rw [← pow_add, show 186 * 11 + 2 = 2048 by decide]
  | succ m hm ih =>
    have hpoly : (m + 1) ^ 4 ≤ m ^ 4 + 5 * m ^ 3 := by
      have hsq : 6 * m ^ 2 + 4 * m + 1 ≤ m ^ 3 := by nlinarith
      calc (m + 1) ^ 4 = m ^ 4 + 4 * m ^ 3 + (6 * m ^ 2 + 4 * m + 1) := by ring
        _ ≤ m ^ 4 + 4 * m ^ 3 + m ^ 3 := by omega
        _ = m ^ 4 + 5 * m ^ 3 := by ring
    have hlin : 5 * 124261775 ≤ (126136192 - 124261775) * m := by omega
    have hstep : (m + 1) ^ 4 * 124261775 ≤ m ^ 4 * 126136192 := by
      have h3 : 5 * m ^ 3 * 124261775 ≤ (126136192 - 124261775) * m ^ 4 := by
        calc
          5 * m ^ 3 * 124261775 = (5 * 124261775) * m ^ 3 := by ring
          _ ≤ ((126136192 - 124261775) * m) * m ^ 3 := Nat.mul_le_mul_right _ hlin
          _ = (126136192 - 124261775) * m ^ 4 := by ring
      have h4 : (m + 1) ^ 4 * 124261775 ≤ m ^ 4 * 124261775 + 5 * m ^ 3 * 124261775 := by
        calc
          (m + 1) ^ 4 * 124261775 ≤ (m ^ 4 + 5 * m ^ 3) * 124261775 := Nat.mul_le_mul_right _ hpoly
          _ = m ^ 4 * 124261775 + 5 * m ^ 3 * 124261775 := by ring
      calc
        (m + 1) ^ 4 * 124261775 ≤ m ^ 4 * 124261775 + (126136192 - 124261775) * m ^ 4 :=
          Nat.le_trans h4 (Nat.add_le_add_left h3 _)
        _ = m ^ 4 * 126136192 := by ring
    calc
      (m + 1) ^ 4 * 124261775 ^ (m + 1)
          = ((m + 1) ^ 4 * 124261775) * 124261775 ^ m := by rw [pow_succ]; ring
      _ ≤ (m ^ 4 * 126136192) * 124261775 ^ m := Nat.mul_le_mul_right _ hstep
      _ = (m ^ 4 * 124261775 ^ m) * 126136192 := by ring
      _ ≤ 126136192 ^ m * 126136192 := Nat.mul_le_mul_right _ ih
      _ = 126136192 ^ (m + 1) := by rw [← pow_succ]

/-- Elementary Hanson bound: `L s = Finset.lcmInterval 0 s ≤ 3 ^ s` for all `s : ℕ`. -/
private theorem lcmInterval_zero_le_three_pow (s : ℕ) : L s ≤ 3 ^ s := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    by_cases hs : s ≤ 2048
    · exact L_le_three_pow_of_le_2048 hs
    · have hih : L (s / 1806) ≤ 3 ^ (s / 1806) :=
        ih (s / 1806) (Nat.div_lt_self (by omega) (by decide))
      have hL_bound : L s ≤ s ^ 4 * hansonProd s := by
        calc
          L s ≤ L (s / 1806) * hansonMult s :=
            Nat.le_of_dvd (mul_pos (L_pos _) (hansonMult_pos s)) (hanson_lcm_dvd s)
          _ ≤ 3 ^ (s / 1806) * (s ^ 4 * (2 ^ (s / 2) * 3 ^ (s / 3) * 7 ^ (s / 7) *
                43 ^ (s / 43) * 1806 ^ (s / 1806))) :=
            Nat.mul_le_mul hih (hansonMult_le (by omega))
          _ = s ^ 4 * (2 ^ (s / 2) * 3 ^ (s / 3) * 7 ^ (s / 7) *
                43 ^ (s / 43) * (3 * 1806) ^ (s / 1806)) := by simp only [mul_pow]; ring
          _ = s ^ 4 * hansonProd s := by
            unfold hansonProd; rw [show 3 * 1806 = 5418 by decide]
      have hscaled : L s * 126136192 ^ s ≤ 3 ^ s * 126136192 ^ s := by
        calc
          L s * 126136192 ^ s ≤ s ^ 4 * (hansonProd s * 126136192 ^ s) := by
            rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hL_bound
          _ ≤ s ^ 4 * (3 ^ s * 124261775 ^ s) := Nat.mul_le_mul_left _ (hanson_prod_rat_bound s)
          _ = 3 ^ s * (s ^ 4 * 124261775 ^ s) := by ring
          _ ≤ 3 ^ s * 126136192 ^ s :=
            Nat.mul_le_mul_left _ (poly_pow_le_pow_of_ge_2048 (by omega))
      exact Nat.le_of_mul_le_mul_right hscaled (Nat.pow_pos (by decide : 0 < 126136192))

-- =============================================================================
-- SECTION 4: ELEMENTARY `5 * k < d`
-- =============================================================================

private lemma nine_mul_pow_le_four_mul_succ_pow {k : ℕ} (hk : 2 ≤ k) :
    9 * k ^ k ≤ 4 * (k + 1) ^ k := by
  have hsub : ({k - 2, k - 1, k} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hi ⊢; omega
  have hsum : ∑ i ∈ ({k - 2, k - 1, k} : Finset ℕ), k ^ i * 1 ^ (k - i) * Nat.choose k i ≤
      (k + 1) ^ k := by rw [add_pow]; exact Finset.sum_le_sum_of_subset hsub
  have hnm1 : k - 2 ∉ ({k - 1, k} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hnm2 : k - 1 ∉ ({k} : Finset ℕ) := by simp only [Finset.mem_singleton]; omega
  rw [Finset.sum_insert hnm1, Finset.sum_insert hnm2, Finset.sum_singleton] at hsum
  simp only [one_pow, mul_one, Nat.choose_self] at hsum
  rw [Nat.choose_symm (by omega : 1 ≤ k), Nat.choose_one_right,
      Nat.choose_symm (by omega : 2 ≤ k)] at hsum
  have hk1 : k ^ (k - 1) * k = k ^ k := by rw [← pow_succ, show k - 1 + 1 = k by omega]
  have h2ch : 2 * Nat.choose k 2 = k * (k - 1) := by
    have hdesc := Nat.descFactorial_eq_factorial_mul_choose k 2
    have hval : k.descFactorial 2 = k * (k - 1) := by
      rw [Nat.descFactorial_succ, Nat.descFactorial_one]; ring
    rw [hval] at hdesc; simpa [Nat.factorial] using hdesc.symm
  have hterm2 : k ^ k ≤ 4 * (k ^ (k - 2) * Nat.choose k 2) := by
    have hmul : 4 * (k ^ (k - 2) * Nat.choose k 2) = 2 * (k - 1) * k ^ (k - 1) := by
      have hpow : k ^ (k - 2) * k = k ^ (k - 1) := by
        rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
      calc
        4 * (k ^ (k - 2) * Nat.choose k 2) = 2 * k ^ (k - 2) * (2 * Nat.choose k 2) := by ring
        _ = 2 * k ^ (k - 2) * (k * (k - 1)) := by rw [h2ch]
        _ = 2 * (k - 1) * (k ^ (k - 2) * k) := by ring
        _ = 2 * (k - 1) * k ^ (k - 1) := by rw [hpow]
    rw [hmul, ← hk1]
    calc
      k ^ (k - 1) * k = k * k ^ (k - 1) := by ring
      _ ≤ 2 * (k - 1) * k ^ (k - 1) := Nat.mul_le_mul_right _ (by omega)
  rw [hk1] at hsum
  have := Nat.mul_le_mul_left 4 hsum
  omega

/-- Elementary pure-`ℕ` factorial bound: `9 ^ k * k.factorial ≤ (4 * k) ^ k` for `k ≥ 29`. -/
private theorem nine_pow_mul_factorial_le {k : ℕ} (hk : 29 ≤ k) :
    9 ^ k * k.factorial ≤ (4 * k) ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hbase : 9 ^ 29 * Nat.factorial 29 ≤ 116 ^ 29 := by decide
    simpa using hbase
  | succ k hk ih =>
    have hstep := nine_mul_pow_le_four_mul_succ_pow (by omega : 2 ≤ k)
    calc
      9 ^ (k + 1) * (k + 1).factorial
          = 9 * (k + 1) * (9 ^ k * k.factorial) := by rw [pow_succ, Nat.factorial_succ]; ring
      _ ≤ 9 * (k + 1) * (4 * k) ^ k := Nat.mul_le_mul_left _ ih
      _ = (k + 1) * 4 ^ k * (9 * k ^ k) := by rw [mul_pow]; ring
      _ ≤ (k + 1) * 4 ^ k * (4 * (k + 1) ^ k) := Nat.mul_le_mul_left _ hstep
      _ = (4 * (k + 1)) ^ k * (4 * (k + 1)) := by rw [mul_pow]; ring
      _ = (4 * (k + 1)) ^ (k + 1) := by rw [← pow_succ]

private lemma pow_lt_prodInterval {m k : ℕ} (hk : 1 ≤ k) : m ^ k < prodInterval m k := by
  have h1 : (m + 1) ^ k ≤ prodInterval m k := by
    unfold prodInterval
    have hcard : (Finset.Ioc m (m + k)).card = k := by rw [Nat.card_Ioc]; omega
    calc
      (m + 1) ^ k = ∏ _x ∈ Finset.Ioc m (m + k), (m + 1) := by rw [Finset.prod_const, hcard]
      _ ≤ ∏ x ∈ Finset.Ioc m (m + k), x :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun _ hx => by
          have := (Finset.mem_Ioc.mp hx).1; omega
  exact lt_of_lt_of_le (Nat.pow_lt_pow_left (Nat.lt_succ_self m) (by omega)) h1

/-- Elementary linear gap `5 * k < d` for `k ≥ 29`, `n + k ≤ m`, `324 * k ≤ m`. -/
private theorem erdos677_gap_gt_5k {m n k : ℕ} (hk : 29 ≤ k) (h_sep : n + k ≤ m)
    (h_high : 324 * k ≤ m) (h_eq : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    5 * k < m - n := by
  by_contra hle
  have hdvd := (choose_m_add_k_dvd_diff_lcm_exact (by omega) h_eq h_sep).1
  have hch_le : Nat.choose (m + k) k ≤ 3 ^ (6 * k) :=
    (Nat.le_of_dvd (L_pos _) hdvd).trans
      ((lcmInterval_zero_le_three_pow _).trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hlt : m ^ k < k.factorial * 729 ^ k := by
    calc
      m ^ k < prodInterval m k := pow_lt_prodInterval (by omega)
      _ = k.factorial * Nat.choose (m + k) k := (factorial_mul_choose_eq_prodInterval m k).symm
      _ ≤ k.factorial * 3 ^ (6 * k) := Nat.mul_le_mul_left _ hch_le
      _ = k.factorial * 729 ^ k := by rw [pow_mul, show (3 : ℕ) ^ 6 = 729 by decide]
  have hge : k.factorial * 729 ^ k ≤ m ^ k := by
    calc
      k.factorial * 729 ^ k = 81 ^ k * (9 ^ k * k.factorial) := by
        rw [show (729 : ℕ) = 81 * 9 by decide, mul_pow]; ring
      _ ≤ 81 ^ k * (4 * k) ^ k := Nat.mul_le_mul_left _ (nine_pow_mul_factorial_le hk)
      _ = (324 * k) ^ k := by rw [← mul_pow, show (81 : ℕ) * (4 * k) = 324 * k by ring]
      _ ≤ m ^ k := Nat.pow_le_pow_left h_high k
  omega

-- =============================================================================
-- SECTION 5: PAIRING IDENTITY AND QUARTIC / QUADRATIC / LINEAR GAP THEOREMS
-- =============================================================================

/-- Upper half-factorial product `P = ∏ i ∈ Finset.range k, (k + 1 + i)`. -/
private def upperHalfProd (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, (k + 1 + i)

/-- Pairing identity `P ^ 2 ≥ (2 * k ^ 2) ^ k`. -/
private theorem upperHalfProd_sq_ge (k : ℕ) : (2 * k ^ 2) ^ k ≤ (upperHalfProd k) ^ 2 := by
  have hrefl : upperHalfProd k = ∏ i ∈ Finset.range k, (2 * k - i) := by
    unfold upperHalfProd
    refine Finset.prod_bij (fun i _ => k - 1 - i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
    · intro i1 hi1 i2 hi2 heq; simp only [Finset.mem_range] at hi1 hi2; omega
    · intro j hj; simp only [Finset.mem_range] at hj
      exact ⟨k - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
    · intro i hi; simp only [Finset.mem_range] at hi; omega
  have hsq : (upperHalfProd k) ^ 2 = ∏ i ∈ Finset.range k, ((k + 1 + i) * (2 * k - i)) := by
    rw [sq]; conv_lhs => rhs; rw [hrefl]
    unfold upperHalfProd; rw [← Finset.prod_mul_distrib]
  rw [hsq]
  calc
    (2 * k ^ 2) ^ k = ∏ _i ∈ Finset.range k, (2 * k ^ 2) := by
      rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ i ∈ Finset.range k, ((k + 1 + i) * (2 * k - i)) :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => by
        simp only [Finset.mem_range] at hi
        have : (2 * k - i) + i = 2 * k := by omega
        nlinarith

private lemma upperHalfProd_eq_prodInterval (k : ℕ) : upperHalfProd k = prodInterval k k := by
  unfold upperHalfProd prodInterval
  refine Finset.prod_bij (fun i _ => k + 1 + i) ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_range, Finset.mem_Ioc] at hi ⊢; omega
  · intro _ _ _ _ heq; omega
  · intro x hx; simp only [Finset.mem_Ioc] at hx
    exact ⟨x - (k + 1), Finset.mem_range.mpr (by omega), by omega⟩
  · intro _ _; rfl

private lemma factorial_mul_upperHalfProd (k : ℕ) :
    k.factorial * upperHalfProd k = (2 * k).factorial := by
  rw [← prodInterval_zero_eq_factorial k, upperHalfProd_eq_prodInterval k,
      ← prodInterval_zero_eq_factorial (2 * k)]
  unfold prodInterval
  have hsplit : Finset.Ioc 0 (0 + 2 * k) = Finset.Ioc 0 (0 + k) ∪ Finset.Ioc k (k + k) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Ioc 0 (0 + k)) (Finset.Ioc k (k + k)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Ioc] at hx1 hx2; omega
  rw [hsplit, Finset.prod_union hdisj]

private lemma succ_descFactorial_succ_eq (n r : ℕ) :
    (n + 1).descFactorial (r + 1) = (n + 1) * n.descFactorial r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.descFactorial_succ, ih, Nat.descFactorial_succ, show n + 1 - (r + 1) = n - r by omega]
    ring

private lemma descFactorial_centered_le_pow_aux (d j : ℕ) (hjd : j < d) :
    (d + j).descFactorial (2 * j + 1) ≤ d ^ (2 * j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : (d + (j + 1)).descFactorial (2 * (j + 1) + 1) =
        ((d + j + 1) * (d - (j + 1))) * (d + j).descFactorial (2 * j + 1) := by
      rw [show d + (j + 1) = (d + j) + 1 by omega,
          show 2 * (j + 1) + 1 = (2 * j + 2) + 1 by omega,
          succ_descFactorial_succ_eq, Nat.descFactorial_succ,
          show d + j - (2 * j + 1) = d - (j + 1) by omega]; ring
    have hpair : (d + j + 1) * (d - (j + 1)) ≤ d ^ 2 := by
      have : d - (j + 1) + (j + 1) = d := by omega
      nlinarith
    rw [h1]
    calc
      ((d + j + 1) * (d - (j + 1))) * (d + j).descFactorial (2 * j + 1)
          ≤ d ^ 2 * d ^ (2 * j + 1) := Nat.mul_le_mul hpair (ih (by omega))
      _ = d ^ (2 * (j + 1) + 1) := by rw [← pow_add, show 2 + (2 * j + 1) = 2 * (j + 1) + 1 by omega]

private lemma descFactorial_centered_le_pow {d k : ℕ} (hk : 1 ≤ k) (hdk : k ≤ d) :
    (d + k - 1).descFactorial (2 * k - 1) ≤ d ^ (2 * k - 1) := by
  rw [show d + k - 1 = d + (k - 1) by omega, show 2 * k - 1 = 2 * (k - 1) + 1 by omega]
  exact descFactorial_centered_le_pow_aux d (k - 1) (by omega)

/-- Master power-chain inequality:
`(2 * (k * m) ^ 2) ^ k < (2 * k * L (2 * k - 1) * d ^ (2 * k - 1)) ^ 2 ≤ (81 * d ^ 4) ^ k`. -/
private theorem erdos677_master_pow_bound {m n k : ℕ} (hk : 29 ≤ k) (h_sep : n + k ≤ m)
    (h_high : 324 * k ≤ m) (h_eq : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    (2 * (k * m) ^ 2) ^ k < (2 * k * L (2 * k - 1) * (m - n) ^ (2 * k - 1)) ^ 2 ∧
      (2 * k * L (2 * k - 1) * (m - n) ^ (2 * k - 1)) ^ 2 ≤ (81 * (m - n) ^ 4) ^ k := by
  set d := m - n
  have h5k : 5 * k < d := erdos677_gap_gt_5k hk h_sep h_high h_eq
  have hch := choose_m_add_k_le_L_mul_choose_diff (by omega : 1 ≤ k) h_eq h_sep
  have hfact2k : (2 * k).factorial = 2 * k * (2 * k - 1).factorial := by
    have h := Nat.factorial_succ (2 * k - 1)
    rwa [show 2 * k - 1 + 1 = 2 * k by omega] at h
  have hP_pos : 0 < upperHalfProd k := Finset.prod_pos fun _ _ => by omega
  have hlin : upperHalfProd k * m ^ k < 2 * k * L (2 * k - 1) * d ^ (2 * k - 1) := by
    calc
      upperHalfProd k * m ^ k
          < upperHalfProd k * prodInterval m k :=
            Nat.mul_lt_mul_of_pos_left (pow_lt_prodInterval (by omega)) hP_pos
      _ = (k.factorial * upperHalfProd k) * Nat.choose (m + k) k := by
            rw [← factorial_mul_choose_eq_prodInterval m k]; ring
      _ = 2 * k * (2 * k - 1).factorial * Nat.choose (m + k) k := by
            rw [factorial_mul_upperHalfProd, hfact2k]
      _ ≤ 2 * k * (2 * k - 1).factorial * (L (2 * k - 1) * Nat.choose (d + k - 1) (2 * k - 1)) :=
            Nat.mul_le_mul_left _ hch
      _ = 2 * k * L (2 * k - 1) * (d + k - 1).descFactorial (2 * k - 1) := by
            rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
      _ ≤ 2 * k * L (2 * k - 1) * d ^ (2 * k - 1) :=
            Nat.mul_le_mul_left _ (descFactorial_centered_le_pow (by omega) (by omega))
  constructor
  · calc
      (2 * (k * m) ^ 2) ^ k = (2 * k ^ 2 * m ^ 2) ^ k := by congr 1; ring
      _ = (2 * k ^ 2) ^ k * (m ^ 2) ^ k := by rw [mul_pow]
      _ = (2 * k ^ 2) ^ k * (m ^ k) ^ 2 := by rw [← pow_mul, mul_comm 2 k, pow_mul]
      _ ≤ (upperHalfProd k) ^ 2 * (m ^ k) ^ 2 := Nat.mul_le_mul_right _ (upperHalfProd_sq_ge k)
      _ = (upperHalfProd k * m ^ k) ^ 2 := by rw [← mul_pow]
      _ < (2 * k * L (2 * k - 1) * d ^ (2 * k - 1)) ^ 2 := Nat.pow_lt_pow_left hlin (by decide)
  · have hbase : 2 * k * L (2 * k - 1) * d ^ (2 * k - 1) ≤
        2 * k * 3 ^ (2 * k - 1) * d ^ (2 * k - 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (lcmInterval_zero_le_three_pow (2 * k - 1)))
    have hkd : 4 * k ^ 2 ≤ 9 * d ^ 2 := by nlinarith
    have hexp : 2 * (2 * k - 1) + 2 = 4 * k := by omega
    calc
      (2 * k * L (2 * k - 1) * d ^ (2 * k - 1)) ^ 2
          ≤ (2 * k * 3 ^ (2 * k - 1) * d ^ (2 * k - 1)) ^ 2 := Nat.pow_le_pow_left hbase 2
      _ = (4 * k ^ 2) * (3 ^ (2 * (2 * k - 1)) * d ^ (2 * (2 * k - 1))) := by
            rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (2 * k - 1) 2]; ring
      _ ≤ (9 * d ^ 2) * (3 ^ (2 * (2 * k - 1)) * d ^ (2 * (2 * k - 1))) :=
            Nat.mul_le_mul_right _ hkd
      _ = (3 ^ (2 * (2 * k - 1)) * 3 ^ 2) * (d ^ (2 * (2 * k - 1)) * d ^ 2) := by ring
      _ = 3 ^ (4 * k) * d ^ (4 * k) := by rw [← pow_add, ← pow_add, hexp]
      _ = (3 ^ 4) ^ k * (d ^ 4) ^ k := by rw [pow_mul, pow_mul]
      _ = (81 * d ^ 4) ^ k := by rw [show (3 : ℕ) ^ 4 = 81 by decide, ← mul_pow]

/-- Quartic gap bound: `2 * (k * m) ^ 2 < 81 * (m - n) ^ 4`. -/
private theorem erdos677_quartic_gap_81d4 {m n k : ℕ} (hk : 29 ≤ k) (h_sep : n + k ≤ m)
    (h_high : 324 * k ≤ m) (h_eq : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    2 * (k * m) ^ 2 < 81 * (m - n) ^ 4 := by
  have hmaster := erdos677_master_pow_bound hk h_sep h_high h_eq
  have hpow := lt_of_lt_of_le hmaster.1 hmaster.2
  by_contra hle
  have hpow_ge : (81 * (m - n) ^ 4) ^ k ≤ (2 * (k * m) ^ 2) ^ k :=
    Nat.pow_le_pow_left (by omega) k
  omega

/-- Quadratic gap bound: `7 * k * m < 45 * (m - n) ^ 2`. -/
private theorem erdos677_quadratic_gap_45d2 {m n k : ℕ} (hk : 29 ≤ k) (h_sep : n + k ≤ m)
    (h_high : 324 * k ≤ m) (h_eq : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    7 * k * m < 45 * (m - n) ^ 2 := by
  have hq := erdos677_quartic_gap_81d4 hk h_sep h_high h_eq
  have hsq : (7 * k * m) ^ 2 < (45 * (m - n) ^ 2) ^ 2 := by nlinarith
  by_contra hle
  have hsq_ge : (45 * (m - n) ^ 2) ^ 2 ≤ (7 * k * m) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

/-- Linear gap bound: `177 * k < 25 * (m - n)`. -/
private theorem erdos677_linear_gap_177k_25d {m n k : ℕ} (hk : 29 ≤ k) (h_sep : n + k ≤ m)
    (h_high : 324 * k ≤ m) (h_eq : Finset.lcmInterval m k = Finset.lcmInterval n k) :
    177 * k < 25 * (m - n) := by
  have hquad := erdos677_quadratic_gap_45d2 hk h_sep h_high h_eq
  have hsq : (177 * k) ^ 2 < (25 * (m - n)) ^ 2 := by
    have := Nat.mul_le_mul_left (7 * k) h_high
    nlinarith
  by_contra hle
  have hsq_ge : (25 * (m - n)) ^ 2 ≤ (177 * k) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  omega

end Erdos677HighM81d4And177k25d

def H1 : Prop :=
  ∀ k m n : ℕ, 29 ≤ k → n + k ≤ m → 324 * k ≤ m → m ≤ min (4 * k ^ 2) (2 ^ 32) →
    2 * (k * m) ^ 2 < 81 * (m - n) ^ 4 →
    7 * k * m < 45 * (m - n) ^ 2 →
    177 * k < 25 * (m - n) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

def H2 : Prop :=
  ∀ k m n : ℕ, 29 ≤ k → n + k ≤ m → 324 * k ≤ m → min (4 * k ^ 2) (2 ^ 32) < m →
    2 * (k * m) ^ 2 < 81 * (m - n) ^ 4 →
    7 * k * m < 45 * (m - n) ^ 2 →
    177 * k < 25 * (m - n) →
    Finset.lcmInterval m k ≠ Finset.lcmInterval n k

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1.H4 := by
  intro h1 h2 k m n hk hmn h324 heq
  have hq := Erdos677HighM81d4And177k25d.erdos677_quartic_gap_81d4 hk hmn h324 heq
  have hqd := Erdos677HighM81d4And177k25d.erdos677_quadratic_gap_45d2 hk hmn h324 heq
  have hlin := Erdos677HighM81d4And177k25d.erdos677_linear_gap_177k_25d hk hmn h324 heq
  by_cases hm : m ≤ min (4 * k ^ 2) (2 ^ 32)
  · exact h1 k m n hk hmn h324 hm hq hqd hlin heq
  · exact h2 k m n hk hmn h324 (Nat.lt_of_not_ge hm) hq hqd hlin heq

end OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R1_H4_R2
