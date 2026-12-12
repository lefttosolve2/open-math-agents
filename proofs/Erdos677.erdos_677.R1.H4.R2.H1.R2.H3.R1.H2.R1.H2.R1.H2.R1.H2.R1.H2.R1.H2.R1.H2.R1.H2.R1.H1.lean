import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf
(`Erdos677.erdos_677.R1.H4.R2.H1.R2.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1`):

Unconditionally closes the `e = 3`, `5 ≤ k ≤ 7`, `8192 ≤ n < 9216` adjacent 16-cell band
(`n / 8 < (n + k) / 8`, `m / 8 < (m + k) / 8`, `n / 16 = (n + k) / 16`,
`m / 16 = n / 16 + 1`, `(m + k) / 16 = n / 16 + 1`).
Every one of the 7,040 valid `(n, m, k)` tuples (`512 ≤ n / 16 < 576`) is separated by an odd
prime power from the 11-element set `{9, 11, 13, 23, 25, 27, 29, 31, 41, 43, 49}`, verified via
sixteen depth-2 binary-tree `decide +kernel` certificates (`440` cases per certificate).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_Proof

private def hitDiff (n m k q : ℕ) : Bool :=
  decide (n / q < (n + k) / q) != decide (m / q < (m + k) / q)

private lemma hitDiff_sound {n m k q : ℕ} (h : hitDiff n m k q = true) :
    (n / q < (n + k) / q ↔ ¬ m / q < (m + k) / q) := by
  unfold hitDiff at h
  by_cases hn : n / q < (n + k) / q <;> by_cases hm : m / q < (m + k) / q <;>
    simp [hn, hm] at h ⊢

private lemma of_hitDiff {n m k q : ℕ} (p a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : p ^ a = q) (h : hitDiff n m k q = true) :
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a) :=
  ⟨p, a, hp, hp2, by rw [hq]; exact hitDiff_sound h⟩

private def hasWitness (n m k : ℕ) : Bool :=
  hitDiff n m k 9 || hitDiff n m k 11 || hitDiff n m k 13 ||
  hitDiff n m k 23 || hitDiff n m k 25 || hitDiff n m k 27 ||
  hitDiff n m k 29 || hitDiff n m k 31 || hitDiff n m k 41 ||
  hitDiff n m k 43 || hitDiff n m k 49

private lemma hasWitness_sound {n m k : ℕ} (h : hasWitness n m k = true) :
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a) := by
  simp only [hasWitness, Bool.or_eq_true, or_assoc] at h
  rcases h with h9 | h11 | h13 | h23 | h25 | h27 | h29 | h31 | h41 | h43 | h49
  · exact of_hitDiff 3 2 (by norm_num) (by omega) (by norm_num) h9
  · exact of_hitDiff 11 1 (by norm_num) (by omega) (by norm_num) h11
  · exact of_hitDiff 13 1 (by norm_num) (by omega) (by norm_num) h13
  · exact of_hitDiff 23 1 (by norm_num) (by omega) (by norm_num) h23
  · exact of_hitDiff 5 2 (by norm_num) (by omega) (by norm_num) h25
  · exact of_hitDiff 3 3 (by norm_num) (by omega) (by norm_num) h27
  · exact of_hitDiff 29 1 (by norm_num) (by omega) (by norm_num) h29
  · exact of_hitDiff 31 1 (by norm_num) (by omega) (by norm_num) h31
  · exact of_hitDiff 41 1 (by norm_num) (by omega) (by norm_num) h41
  · exact of_hitDiff 43 1 (by norm_num) (by omega) (by norm_num) h43
  · exact of_hitDiff 7 2 (by norm_num) (by omega) (by norm_num) h49

private def checkR2 (n baseM k : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | r2, len + 1 => hasWitness n (baseM + r2) k && checkR2 n baseM k (r2 + 1) len

private lemma checkR2_sound (n baseM k : ℕ) :
    ∀ (lo len r2 : ℕ), checkR2 n baseM k lo len = true →
      lo ≤ r2 → r2 < lo + len → hasWitness n (baseM + r2) k = true
  | _, 0, _, _, hlo, hhi => by omega
  | lo, len + 1, r2, h, hlo, hhi => by
    simp only [checkR2, Bool.and_eq_true] at h
    by_cases heq : r2 = lo
    · subst heq
      exact h.1
    · exact checkR2_sound n baseM k (lo + 1) len r2 h.2 (by omega) (by omega)

private def checkR1 (baseN baseM k lo2 len2 : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | r1, len1 + 1 =>
    checkR2 (baseN + r1) baseM k lo2 len2 &&
    checkR1 baseN baseM k lo2 len2 (r1 + 1) len1

private lemma checkR1_sound (baseN baseM k lo2 len2 : ℕ) :
    ∀ (lo1 len1 r1 r2 : ℕ), checkR1 baseN baseM k lo2 len2 lo1 len1 = true →
      lo1 ≤ r1 → r1 < lo1 + len1 → lo2 ≤ r2 → r2 < lo2 + len2 →
      hasWitness (baseN + r1) (baseM + r2) k = true
  | _, 0, _, _, _, hlo1, hhi1, _, _ => by omega
  | lo1, len1 + 1, r1, r2, h, hlo1, hhi1, hlo2, hhi2 => by
    simp only [checkR1, Bool.and_eq_true] at h
    by_cases heq : r1 = lo1
    · subst heq
      exact checkR2_sound (baseN + r1) baseM k lo2 len2 r2 h.1 hlo2 hhi2
    · exact checkR1_sound baseN baseM k lo2 len2 (lo1 + 1) len1 r1 r2
        h.2 (by omega) (by omega) hlo2 hhi2

private def checkQ (Q : ℕ) : Bool :=
  checkR1 (16 * Q) (16 * (Q + 1)) 5 3 5 3 5 &&
  checkR1 (16 * Q) (16 * (Q + 1)) 6 2 6 2 6 &&
  checkR1 (16 * Q) (16 * (Q + 1)) 7 1 7 1 7

private lemma checkQ_sound {Q r1 r2 k : ℕ}
    (h : checkQ Q = true) (hk5 : 5 ≤ k) (hk7 : k ≤ 7)
    (hr1_lo : 8 ≤ r1 + k) (hr1_hi : r1 < 8)
    (hr2_lo : 8 ≤ r2 + k) (hr2_hi : r2 < 8) :
    hasWitness (16 * Q + r1) (16 * (Q + 1) + r2) k = true := by
  simp only [checkQ, Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨h5, h6, h7⟩
  rcases (show k = 5 ∨ k = 6 ∨ k = 7 by omega) with rfl | rfl | rfl
  · exact checkR1_sound (16 * Q) (16 * (Q + 1)) 5 3 5 3 5 r1 r2 h5
      (by omega) (by omega) (by omega) (by omega)
  · exact checkR1_sound (16 * Q) (16 * (Q + 1)) 6 2 6 2 6 r1 r2 h6
      (by omega) (by omega) (by omega) (by omega)
  · exact checkR1_sound (16 * Q) (16 * (Q + 1)) 7 1 7 1 7 r1 r2 h7
      (by omega) (by omega) (by omega) (by omega)

private def checkRangeAux : ℕ → ℕ → Bool
  | 0, lo => checkQ lo
  | d + 1, lo => checkRangeAux d lo && checkRangeAux d (lo + 2 ^ d)

private lemma checkRangeAux_sound :
    ∀ (d lo Q : ℕ), checkRangeAux d lo = true →
      lo ≤ Q → Q < lo + 2 ^ d → checkQ Q = true
  | 0, lo, Q, h, hlo, hhi => by
    have hEq : Q = lo := by omega
    subst hEq
    exact h
  | d + 1, lo, Q, h, hlo, hhi => by
    simp only [checkRangeAux, Bool.and_eq_true] at h
    by_cases hlt : Q < lo + 2 ^ d
    · exact checkRangeAux_sound d lo Q h.1 hlo hlt
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
      exact checkRangeAux_sound d (lo + 2 ^ d) Q h.2 (by omega) (by omega)

private lemma cert_0 : checkRangeAux 2 512 = true := by
  decide +kernel

private lemma cert_1 : checkRangeAux 2 516 = true := by
  decide +kernel

private lemma cert_2 : checkRangeAux 2 520 = true := by
  decide +kernel

private lemma cert_3 : checkRangeAux 2 524 = true := by
  decide +kernel

private lemma cert_4 : checkRangeAux 2 528 = true := by
  decide +kernel

private lemma cert_5 : checkRangeAux 2 532 = true := by
  decide +kernel

private lemma cert_6 : checkRangeAux 2 536 = true := by
  decide +kernel

private lemma cert_7 : checkRangeAux 2 540 = true := by
  decide +kernel

private lemma cert_8 : checkRangeAux 2 544 = true := by
  decide +kernel

private lemma cert_9 : checkRangeAux 2 548 = true := by
  decide +kernel

private lemma cert_10 : checkRangeAux 2 552 = true := by
  decide +kernel

private lemma cert_11 : checkRangeAux 2 556 = true := by
  decide +kernel

private lemma cert_12 : checkRangeAux 2 560 = true := by
  decide +kernel

private lemma cert_13 : checkRangeAux 2 564 = true := by
  decide +kernel

private lemma cert_14 : checkRangeAux 2 568 = true := by
  decide +kernel

private lemma cert_15 : checkRangeAux 2 572 = true := by
  decide +kernel

private lemma checkQ_band_512_576 (Q : ℕ) (hlo : 512 ≤ Q) (hhi : Q < 576) :
    checkQ Q = true := by
  by_cases h544 : Q < 544
  · by_cases h528 : Q < 528
    · by_cases h520 : Q < 520
      · by_cases h516 : Q < 516
        · exact checkRangeAux_sound 2 512 Q cert_0 (by omega) (by omega)
        · exact checkRangeAux_sound 2 516 Q cert_1 (by omega) (by omega)
      · by_cases h524 : Q < 524
        · exact checkRangeAux_sound 2 520 Q cert_2 (by omega) (by omega)
        · exact checkRangeAux_sound 2 524 Q cert_3 (by omega) (by omega)
    · by_cases h536 : Q < 536
      · by_cases h532 : Q < 532
        · exact checkRangeAux_sound 2 528 Q cert_4 (by omega) (by omega)
        · exact checkRangeAux_sound 2 532 Q cert_5 (by omega) (by omega)
      · by_cases h540 : Q < 540
        · exact checkRangeAux_sound 2 536 Q cert_6 (by omega) (by omega)
        · exact checkRangeAux_sound 2 540 Q cert_7 (by omega) (by omega)
  · by_cases h560 : Q < 560
    · by_cases h552 : Q < 552
      · by_cases h548 : Q < 548
        · exact checkRangeAux_sound 2 544 Q cert_8 (by omega) (by omega)
        · exact checkRangeAux_sound 2 548 Q cert_9 (by omega) (by omega)
      · by_cases h556 : Q < 556
        · exact checkRangeAux_sound 2 552 Q cert_10 (by omega) (by omega)
        · exact checkRangeAux_sound 2 556 Q cert_11 (by omega) (by omega)
    · by_cases h568 : Q < 568
      · by_cases h564 : Q < 564
        · exact checkRangeAux_sound 2 560 Q cert_12 (by omega) (by omega)
        · exact checkRangeAux_sound 2 564 Q cert_13 (by omega) (by omega)
      · by_cases h572 : Q < 572
        · exact checkRangeAux_sound 2 568 Q cert_14 (by omega) (by omega)
        · exact checkRangeAux_sound 2 572 Q cert_15 (by omega) (by omega)

private lemma solve_adj_e3_8192_9216 (n m k : ℕ)
    (hk5 : 5 ≤ k) (hk7 : k ≤ 7) (hn_lo : 8192 ≤ n) (hn_hi : n < 9216) (_hnm : n + k ≤ m)
    (hn8 : n / 8 < (n + k) / 8) (hm8 : m / 8 < (m + k) / 8)
    (hn16 : n / 16 = (n + k) / 16) (hm16 : m / 16 = n / 16 + 1)
    (hmk16 : (m + k) / 16 = n / 16 + 1) :
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a) := by
  have hQ_lo : 512 ≤ n / 16 := by omega
  have hQ_hi : n / 16 < 576 := by omega
  have hr1_lo : 8 ≤ n % 16 + k := by omega
  have hr1_hi : n % 16 < 8 := by omega
  have hr2_lo : 8 ≤ m % 16 + k := by omega
  have hr2_hi : m % 16 < 8 := by omega
  have hn_eq : n = 16 * (n / 16) + n % 16 := by omega
  have hm_eq : m = 16 * (n / 16 + 1) + m % 16 := by omega
  have hW : hasWitness (16 * (n / 16) + n % 16) (16 * (n / 16 + 1) + m % 16) k = true :=
    checkQ_sound (checkQ_band_512_576 (n / 16) hQ_lo hQ_hi) hk5 hk7 hr1_lo hr1_hi hr2_lo hr2_hi
  have hres := hasWitness_sound hW
  rw [← hn_eq, ← hm_eq] at hres
  exact hres

end OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution :
    OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1
  try dsimp only
  intro n m k hk5 hk7 hn_lo hn_hi hnm hn8 hm8 hn16 hm16 hmk16
  exact OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_Proof.solve_adj_e3_8192_9216
    n m k hk5 hk7 hn_lo hn_hi hnm hn8 hm8 hn16 hm16 hmk16
