import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
-- Author: Ethan Cheung (@Ethan-prog-netizen)
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf
(`Erdos677.erdos_677.R1.H4.R2.H1.R2.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1`):

Unconditionally closes the `e = 3`, `5 ≤ k ≤ 7`, `5120 ≤ n < 6144` adjacent 16-cell band
(`n / 8 < (n + k) / 8`, `m / 8 < (m + k) / 8`, `n / 16 = (n + k) / 16`,
`m / 16 = n / 16 + 1`, `(m + k) / 16 = n / 16 + 1`).
Every one of the 7,040 valid `(n, m, k)` tuples (`320 ≤ n / 16 < 384`) is separated by an odd
prime power from the 10-element set `{7, 9, 11, 13, 19, 23, 25, 27, 31, 37}`, verified via
sixteen depth-2 binary-tree `decide +kernel` certificates (`440` cases per certificate).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_Proof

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
  hitDiff n m k 7 || hitDiff n m k 9 || hitDiff n m k 11 ||
  hitDiff n m k 13 || hitDiff n m k 19 || hitDiff n m k 23 ||
  hitDiff n m k 25 || hitDiff n m k 27 || hitDiff n m k 31 ||
  hitDiff n m k 37

private lemma hasWitness_sound {n m k : ℕ} (h : hasWitness n m k = true) :
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a) := by
  simp only [hasWitness, Bool.or_eq_true, or_assoc] at h
  rcases h with h7 | h9 | h11 | h13 | h19 | h23 | h25 | h27 | h31 | h37
  · exact of_hitDiff 7 1 (by norm_num) (by omega) (by norm_num) h7
  · exact of_hitDiff 3 2 (by norm_num) (by omega) (by norm_num) h9
  · exact of_hitDiff 11 1 (by norm_num) (by omega) (by norm_num) h11
  · exact of_hitDiff 13 1 (by norm_num) (by omega) (by norm_num) h13
  · exact of_hitDiff 19 1 (by norm_num) (by omega) (by norm_num) h19
  · exact of_hitDiff 23 1 (by norm_num) (by omega) (by norm_num) h23
  · exact of_hitDiff 5 2 (by norm_num) (by omega) (by norm_num) h25
  · exact of_hitDiff 3 3 (by norm_num) (by omega) (by norm_num) h27
  · exact of_hitDiff 31 1 (by norm_num) (by omega) (by norm_num) h31
  · exact of_hitDiff 37 1 (by norm_num) (by omega) (by norm_num) h37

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

private lemma cert_0 : checkRangeAux 2 320 = true := by
  decide +kernel

private lemma cert_1 : checkRangeAux 2 324 = true := by
  decide +kernel

private lemma cert_2 : checkRangeAux 2 328 = true := by
  decide +kernel

private lemma cert_3 : checkRangeAux 2 332 = true := by
  decide +kernel

private lemma cert_4 : checkRangeAux 2 336 = true := by
  decide +kernel

private lemma cert_5 : checkRangeAux 2 340 = true := by
  decide +kernel

private lemma cert_6 : checkRangeAux 2 344 = true := by
  decide +kernel

private lemma cert_7 : checkRangeAux 2 348 = true := by
  decide +kernel

private lemma cert_8 : checkRangeAux 2 352 = true := by
  decide +kernel

private lemma cert_9 : checkRangeAux 2 356 = true := by
  decide +kernel

private lemma cert_10 : checkRangeAux 2 360 = true := by
  decide +kernel

private lemma cert_11 : checkRangeAux 2 364 = true := by
  decide +kernel

private lemma cert_12 : checkRangeAux 2 368 = true := by
  decide +kernel

private lemma cert_13 : checkRangeAux 2 372 = true := by
  decide +kernel

private lemma cert_14 : checkRangeAux 2 376 = true := by
  decide +kernel

private lemma cert_15 : checkRangeAux 2 380 = true := by
  decide +kernel

private lemma checkQ_band_320_384 (Q : ℕ) (hlo : 320 ≤ Q) (hhi : Q < 384) :
    checkQ Q = true := by
  by_cases h352 : Q < 352
  · by_cases h336 : Q < 336
    · by_cases h328 : Q < 328
      · by_cases h324 : Q < 324
        · exact checkRangeAux_sound 2 320 Q cert_0 (by omega) (by omega)
        · exact checkRangeAux_sound 2 324 Q cert_1 (by omega) (by omega)
      · by_cases h332 : Q < 332
        · exact checkRangeAux_sound 2 328 Q cert_2 (by omega) (by omega)
        · exact checkRangeAux_sound 2 332 Q cert_3 (by omega) (by omega)
    · by_cases h344 : Q < 344
      · by_cases h340 : Q < 340
        · exact checkRangeAux_sound 2 336 Q cert_4 (by omega) (by omega)
        · exact checkRangeAux_sound 2 340 Q cert_5 (by omega) (by omega)
      · by_cases h348 : Q < 348
        · exact checkRangeAux_sound 2 344 Q cert_6 (by omega) (by omega)
        · exact checkRangeAux_sound 2 348 Q cert_7 (by omega) (by omega)
  · by_cases h368 : Q < 368
    · by_cases h360 : Q < 360
      · by_cases h356 : Q < 356
        · exact checkRangeAux_sound 2 352 Q cert_8 (by omega) (by omega)
        · exact checkRangeAux_sound 2 356 Q cert_9 (by omega) (by omega)
      · by_cases h364 : Q < 364
        · exact checkRangeAux_sound 2 360 Q cert_10 (by omega) (by omega)
        · exact checkRangeAux_sound 2 364 Q cert_11 (by omega) (by omega)
    · by_cases h376 : Q < 376
      · by_cases h372 : Q < 372
        · exact checkRangeAux_sound 2 368 Q cert_12 (by omega) (by omega)
        · exact checkRangeAux_sound 2 372 Q cert_13 (by omega) (by omega)
      · by_cases h380 : Q < 380
        · exact checkRangeAux_sound 2 376 Q cert_14 (by omega) (by omega)
        · exact checkRangeAux_sound 2 380 Q cert_15 (by omega) (by omega)

private lemma solve_adj_e3_5120_6144 (n m k : ℕ)
    (hk5 : 5 ≤ k) (hk7 : k ≤ 7) (hn_lo : 5120 ≤ n) (hn_hi : n < 6144) (_hnm : n + k ≤ m)
    (hn8 : n / 8 < (n + k) / 8) (hm8 : m / 8 < (m + k) / 8)
    (hn16 : n / 16 = (n + k) / 16) (hm16 : m / 16 = n / 16 + 1)
    (hmk16 : (m + k) / 16 = n / 16 + 1) :
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a) := by
  have hQ_lo : 320 ≤ n / 16 := by omega
  have hQ_hi : n / 16 < 384 := by omega
  have hr1_lo : 8 ≤ n % 16 + k := by omega
  have hr1_hi : n % 16 < 8 := by omega
  have hr2_lo : 8 ≤ m % 16 + k := by omega
  have hr2_hi : m % 16 < 8 := by omega
  have hn_eq : n = 16 * (n / 16) + n % 16 := by omega
  have hm_eq : m = 16 * (n / 16 + 1) + m % 16 := by omega
  have hW : hasWitness (16 * (n / 16) + n % 16) (16 * (n / 16 + 1) + m % 16) k = true :=
    checkQ_sound (checkQ_band_320_384 (n / 16) hQ_lo hQ_hi) hk5 hk7 hr1_lo hr1_hi hr2_lo hr2_hi
  have hres := hasWitness_sound hW
  rw [← hn_eq, ← hm_eq] at hres
  exact hres

end OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution :
    OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1
  try dsimp only
  intro n m k hk5 hk7 hn_lo hn_hi hnm hn8 hm8 hn16 hm16 hmk16
  exact OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_Proof.solve_adj_e3_5120_6144
    n m k hk5 hk7 hn_lo hn_hi hnm hn8 hm8 hn16 hm16 hmk16
