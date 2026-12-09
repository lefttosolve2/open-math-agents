import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H2_R1
import Mathlib
-- Author: Ethan Cheung (@Ethan-prog-netizen)

-- Open Frontier zero-subgoal proof leaf for OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H2_R1.H1
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H2_R1.H1
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf
(`Erdos677.erdos_677.R1.H4.R2.H2.R2.H2.R1.H1`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H2_R1.H1`):

Unconditionally closes the `e = 3`, `5 ≤ k ≤ 7`, `n < 512` distance-2 16-cell regime
(`m / 16 = n / 16 + 2`, `n / 16 = (n + k) / 16`, `(m + k) / 16 = n / 16 + 2`).
Every one of the 3,520 valid `(n, m, k)` tuples (`n / 16 < 32`) is separated by an odd
prime power from the 10-element set `{11, 13, 19, 23, 25, 43, 47, 49, 83, 89}`, verified
via eight depth-2 binary-tree `decide +kernel` certificates (`440` cases each).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H2_R1_H1_Proof

private def hitDiff (n m k q : ℕ) : Bool :=
  decide (n / q < (n + k) / q) != decide (m / q < (m + k) / q)

private lemma hitDiff_sound {n m k q : ℕ} (h : hitDiff n m k q = true) :
    (n / q < (n + k) / q ↔ ¬ m / q < (m + k) / q) := by
  unfold hitDiff at h
  by_cases hn : n / q < (n + k) / q <;> by_cases hm : m / q < (m + k) / q <;>
    simp [hn, hm] at h ⊢

private lemma of_hitDiff (p a : ℕ) {n m k q : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hq : p ^ a = q) (h : hitDiff n m k q = true) :
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a) :=
  ⟨p, a, hp, hp2, by rw [hq]; exact hitDiff_sound h⟩

private def hasWitness (n m k : ℕ) : Bool :=
  hitDiff n m k 11 || hitDiff n m k 13 || hitDiff n m k 19 ||
  hitDiff n m k 23 || hitDiff n m k 25 || hitDiff n m k 43 ||
  hitDiff n m k 47 || hitDiff n m k 49 || hitDiff n m k 83 ||
  hitDiff n m k 89

private lemma hasWitness_sound {n m k : ℕ} (h : hasWitness n m k = true) :
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a) := by
  simp only [hasWitness, Bool.or_eq_true, or_assoc] at h
  rcases h with h11 | h13 | h19 | h23 | h25 | h43 | h47 | h49 | h83 | h89
  · exact of_hitDiff 11 1 (by norm_num) (by omega) (by norm_num) h11
  · exact of_hitDiff 13 1 (by norm_num) (by omega) (by norm_num) h13
  · exact of_hitDiff 19 1 (by norm_num) (by omega) (by norm_num) h19
  · exact of_hitDiff 23 1 (by norm_num) (by omega) (by norm_num) h23
  · exact of_hitDiff 5 2 (by norm_num) (by omega) (by norm_num) h25
  · exact of_hitDiff 43 1 (by norm_num) (by omega) (by norm_num) h43
  · exact of_hitDiff 47 1 (by norm_num) (by omega) (by norm_num) h47
  · exact of_hitDiff 7 2 (by norm_num) (by omega) (by norm_num) h49
  · exact of_hitDiff 83 1 (by norm_num) (by omega) (by norm_num) h83
  · exact of_hitDiff 89 1 (by norm_num) (by omega) (by norm_num) h89

private def checkR2 (Q r1 k : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | r2, cnt + 1 => hasWitness (16 * Q + r1) (16 * (Q + 2) + r2) k && checkR2 Q r1 k (r2 + 1) cnt

private lemma checkR2_sound (Q r1 k : ℕ) :
    ∀ (start cnt r2 : ℕ), checkR2 Q r1 k start cnt = true →
      start ≤ r2 → r2 < start + cnt →
      hasWitness (16 * Q + r1) (16 * (Q + 2) + r2) k = true
  | _, 0, _, _, hlo, hhi => by omega
  | start, cnt + 1, r2, h, hlo, hhi => by
    simp only [checkR2, Bool.and_eq_true] at h
    rcases (show r2 = start ∨ start + 1 ≤ r2 by omega) with rfl | hgt
    · exact h.1
    · exact checkR2_sound Q r1 k (start + 1) cnt r2 h.2 hgt (by omega)

private def checkR1 (Q k r2lo r2cnt : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | r1, cnt + 1 => checkR2 Q r1 k r2lo r2cnt && checkR1 Q k r2lo r2cnt (r1 + 1) cnt

private lemma checkR1_sound (Q k r2lo r2cnt : ℕ) :
    ∀ (start cnt r1 r2 : ℕ), checkR1 Q k r2lo r2cnt start cnt = true →
      start ≤ r1 → r1 < start + cnt →
      r2lo ≤ r2 → r2 < r2lo + r2cnt →
      hasWitness (16 * Q + r1) (16 * (Q + 2) + r2) k = true
  | _, 0, _, _, _, hlo, hhi, _, _ => by omega
  | start, cnt + 1, r1, r2, h, hlo, hhi, hr2lo, hr2hi => by
    simp only [checkR1, Bool.and_eq_true] at h
    rcases (show r1 = start ∨ start + 1 ≤ r1 by omega) with rfl | hgt
    · exact checkR2_sound Q r1 k r2lo r2cnt r2 h.1 hr2lo hr2hi
    · exact checkR1_sound Q k r2lo r2cnt (start + 1) cnt r1 r2 h.2 hgt (by omega) hr2lo hr2hi

private def checkQ (Q : ℕ) : Bool :=
  checkR1 Q 5 3 5 3 5 &&
  checkR1 Q 6 2 6 2 6 &&
  checkR1 Q 7 1 7 1 7

private lemma checkQ_sound {Q r1 r2 k : ℕ}
    (h : checkQ Q = true) (hk5 : 5 ≤ k) (hk7 : k ≤ 7)
    (hr1_lt : r1 < 8) (hr1_ge : 8 ≤ r1 + k)
    (hr2_lt : r2 < 8) (hr2_ge : 8 ≤ r2 + k) :
    hasWitness (16 * Q + r1) (16 * (Q + 2) + r2) k = true := by
  simp only [checkQ, Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨h5, h6, h7⟩
  rcases (show k = 5 ∨ k = 6 ∨ k = 7 by omega) with rfl | rfl | rfl
  · exact checkR1_sound Q 5 3 5 3 5 r1 r2 h5 (by omega) (by omega) (by omega) (by omega)
  · exact checkR1_sound Q 6 2 6 2 6 r1 r2 h6 (by omega) (by omega) (by omega) (by omega)
  · exact checkR1_sound Q 7 1 7 1 7 r1 r2 h7 (by omega) (by omega) (by omega) (by omega)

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
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      exact checkRangeAux_sound d (lo + 2 ^ d) Q h.2 (by omega) (by omega)

private lemma cert_0 : checkRangeAux 2 0 = true := by
  decide +kernel

private lemma cert_1 : checkRangeAux 2 4 = true := by
  decide +kernel

private lemma cert_2 : checkRangeAux 2 8 = true := by
  decide +kernel

private lemma cert_3 : checkRangeAux 2 12 = true := by
  decide +kernel

private lemma cert_4 : checkRangeAux 2 16 = true := by
  decide +kernel

private lemma cert_5 : checkRangeAux 2 20 = true := by
  decide +kernel

private lemma cert_6 : checkRangeAux 2 24 = true := by
  decide +kernel

private lemma cert_7 : checkRangeAux 2 28 = true := by
  decide +kernel

private lemma checkQ_lt_32 (Q : ℕ) (hQ : Q < 32) : checkQ Q = true := by
  by_cases h1 : Q < 4
  · exact checkRangeAux_sound 2 0 Q cert_0 (Nat.zero_le Q) (by omega)
  · by_cases h2 : Q < 8
    · exact checkRangeAux_sound 2 4 Q cert_1 (by omega) (by omega)
    · by_cases h3 : Q < 12
      · exact checkRangeAux_sound 2 8 Q cert_2 (by omega) (by omega)
      · by_cases h4 : Q < 16
        · exact checkRangeAux_sound 2 12 Q cert_3 (by omega) (by omega)
        · by_cases h5 : Q < 20
          · exact checkRangeAux_sound 2 16 Q cert_4 (by omega) (by omega)
          · by_cases h6 : Q < 24
            · exact checkRangeAux_sound 2 20 Q cert_5 (by omega) (by omega)
            · by_cases h7 : Q < 28
              · exact checkRangeAux_sound 2 24 Q cert_6 (by omega) (by omega)
              · exact checkRangeAux_sound 2 28 Q cert_7 (by omega) (by omega)

private lemma solve_dist2_e3_lt_512 (n m k : ℕ)
    (hk5 : 5 ≤ k) (hk7 : k ≤ 7) (hn : n < 512) (_hgap : n + k + 17 ≤ m)
    (hn8 : n / 8 < (n + k) / 8) (hm8 : m / 8 < (m + k) / 8)
    (hn16 : n / 16 = (n + k) / 16) (hm16 : m / 16 = n / 16 + 2)
    (hmk16 : (m + k) / 16 = n / 16 + 2) :
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a) := by
  have hQ : n / 16 < 32 := by omega
  have hr1_lt : n % 16 < 8 := by omega
  have hr1_ge : 8 ≤ n % 16 + k := by omega
  have hr2_lt : m % 16 < 8 := by omega
  have hr2_ge : 8 ≤ m % 16 + k := by omega
  have hn_eq : n = 16 * (n / 16) + n % 16 := by omega
  have hm_eq : m = 16 * (n / 16 + 2) + m % 16 := by omega
  have hW : hasWitness (16 * (n / 16) + n % 16) (16 * (n / 16 + 2) + m % 16) k = true :=
    checkQ_sound (checkQ_lt_32 (n / 16) hQ) hk5 hk7 hr1_lt hr1_ge hr2_lt hr2_ge
  have hres := hasWitness_sound hW
  rw [← hn_eq, ← hm_eq] at hres
  exact hres

end OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H2_R1_H1_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution :
    OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H2_R1.H1
  try dsimp only
  intro n m k hk5 hk7 hn hgap hn8 hm8 hn16 hm16 hmk16
  exact OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H2_R1_H1_Proof.solve_dist2_e3_lt_512
    n m k hk5 hk7 hn hgap hn8 hm8 hn16 hm16 hmk16
