import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib
-- Author: Ethan Cheung (@Ethan-prog-netizen)

-- Open Frontier zero-subgoal proof leaf for OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
-- Target: OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
-- Lean version: 4.33.1

/-!
Erdos Problem 677 upstream zero-subgoal proof leaf
(`Erdos677.erdos_677.R1.H4.R2.H2.R2.H3.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2`, targeting
`OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2`):

Unconditionally closes the `e = 2`, `5 ≤ k ≤ 7`, `45056 ≤ n < 47104` distance-3 8-cell regime
(`m / 8 = n / 8 + 3`, `n / 8 = (n + k) / 8`, `(m + k) / 8 = n / 8 + 3`).
Every one of the 3,584 valid `(n, m, k)` tuples (`5632 ≤ n / 8 < 5888`) is separated by an odd
prime power from the 14-element set `{7, 9, 11, 13, 17, 19, 31, 43, 47, 53, 67, 125, 179, 1301}`, verified via eight
depth-5 binary-tree `decide +kernel` certificates (`448` cases each).
-/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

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
  hitDiff n m k 7 || hitDiff n m k 9 || hitDiff n m k 11 ||
  hitDiff n m k 13 || hitDiff n m k 17 || hitDiff n m k 19 ||
  hitDiff n m k 31 || hitDiff n m k 43 || hitDiff n m k 47 ||
  hitDiff n m k 53 || hitDiff n m k 67 || hitDiff n m k 125 ||
  hitDiff n m k 179 || hitDiff n m k 1301

private lemma hasWitness_sound {n m k : ℕ} (h : hasWitness n m k = true) :
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a) := by
  simp only [hasWitness, Bool.or_eq_true, or_assoc] at h
  rcases h with h7 | h9 | h11 | h13 | h17 | h19 | h31 | h43 | h47 | h53 | h67 | h125 | h179 | h1301
  · exact of_hitDiff 7 1 (by norm_num) (by omega) (by norm_num) h7
  · exact of_hitDiff 3 2 (by norm_num) (by omega) (by norm_num) h9
  · exact of_hitDiff 11 1 (by norm_num) (by omega) (by norm_num) h11
  · exact of_hitDiff 13 1 (by norm_num) (by omega) (by norm_num) h13
  · exact of_hitDiff 17 1 (by norm_num) (by omega) (by norm_num) h17
  · exact of_hitDiff 19 1 (by norm_num) (by omega) (by norm_num) h19
  · exact of_hitDiff 31 1 (by norm_num) (by omega) (by norm_num) h31
  · exact of_hitDiff 43 1 (by norm_num) (by omega) (by norm_num) h43
  · exact of_hitDiff 47 1 (by norm_num) (by omega) (by norm_num) h47
  · exact of_hitDiff 53 1 (by norm_num) (by omega) (by norm_num) h53
  · exact of_hitDiff 67 1 (by norm_num) (by omega) (by norm_num) h67
  · exact of_hitDiff 5 3 (by norm_num) (by omega) (by norm_num) h125
  · exact of_hitDiff 179 1 (by norm_num) (by omega) (by norm_num) h179
  · exact of_hitDiff 1301 1 (by norm_num) (by omega) (by norm_num) h1301

private def checkQ5r (Q r1 : ℕ) : Bool :=
  hasWitness (8 * Q + r1) (8 * (Q + 3) + 0) 5 &&
  hasWitness (8 * Q + r1) (8 * (Q + 3) + 1) 5 &&
  hasWitness (8 * Q + r1) (8 * (Q + 3) + 2) 5

private def checkQ6r (Q r1 : ℕ) : Bool :=
  hasWitness (8 * Q + r1) (8 * (Q + 3) + 0) 6 &&
  hasWitness (8 * Q + r1) (8 * (Q + 3) + 1) 6

private def checkQ (Q : ℕ) : Bool :=
  checkQ5r Q 0 && checkQ5r Q 1 && checkQ5r Q 2 &&
  checkQ6r Q 0 && checkQ6r Q 1 &&
  hasWitness (8 * Q + 0) (8 * (Q + 3) + 0) 7

private lemma checkQ_sound {Q r1 r2 k : ℕ}
    (h : checkQ Q = true) (hk5 : 5 ≤ k) (hk7 : k ≤ 7)
    (hr1 : r1 + k < 8) (hr2 : r2 + k < 8) :
    hasWitness (8 * Q + r1) (8 * (Q + 3) + r2) k = true := by
  simp only [checkQ, checkQ5r, checkQ6r, Bool.and_eq_true, and_assoc] at h
  rcases h with ⟨h500, h501, h502, h510, h511, h512, h520, h521, h522,
    h600, h601, h610, h611, h700⟩
  rcases (show k = 5 ∨ k = 6 ∨ k = 7 by omega) with rfl | rfl | rfl
  · rcases (show r1 = 0 ∨ r1 = 1 ∨ r1 = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show r2 = 0 ∨ r2 = 1 ∨ r2 = 2 by omega) with rfl | rfl | rfl <;>
    assumption
  · rcases (show r1 = 0 ∨ r1 = 1 by omega) with rfl | rfl <;>
    rcases (show r2 = 0 ∨ r2 = 1 by omega) with rfl | rfl <;>
    assumption
  · have h1 : r1 = 0 := by omega
    have h2 : r2 = 0 := by omega
    subst h1
    subst h2
    exact h700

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

private lemma cert_0 : checkRangeAux 5 5632 = true := by
  decide +kernel

private lemma cert_1 : checkRangeAux 5 5664 = true := by
  decide +kernel

private lemma cert_2 : checkRangeAux 5 5696 = true := by
  decide +kernel

private lemma cert_3 : checkRangeAux 5 5728 = true := by
  decide +kernel

private lemma cert_4 : checkRangeAux 5 5760 = true := by
  decide +kernel

private lemma cert_5 : checkRangeAux 5 5792 = true := by
  decide +kernel

private lemma cert_6 : checkRangeAux 5 5824 = true := by
  decide +kernel

private lemma cert_7 : checkRangeAux 5 5856 = true := by
  decide +kernel

private lemma checkQ_5632_to_5888 (Q : ℕ) (hlo : 5632 ≤ Q) (hhi : Q < 5888) :
    checkQ Q = true := by
  by_cases h1 : Q < 5664
  · exact checkRangeAux_sound 5 5632 Q cert_0 (by omega) (by omega)
  · by_cases h2 : Q < 5696
    · exact checkRangeAux_sound 5 5664 Q cert_1 (by omega) (by omega)
    · by_cases h3 : Q < 5728
      · exact checkRangeAux_sound 5 5696 Q cert_2 (by omega) (by omega)
      · by_cases h4 : Q < 5760
        · exact checkRangeAux_sound 5 5728 Q cert_3 (by omega) (by omega)
        · by_cases h5 : Q < 5792
          · exact checkRangeAux_sound 5 5760 Q cert_4 (by omega) (by omega)
          · by_cases h6 : Q < 5824
            · exact checkRangeAux_sound 5 5792 Q cert_5 (by omega) (by omega)
            · by_cases h7 : Q < 5856
              · exact checkRangeAux_sound 5 5824 Q cert_6 (by omega) (by omega)
              · exact checkRangeAux_sound 5 5856 Q cert_7 (by omega) (by omega)

private lemma solve_dist3_e2_45056_47104 (n m k : ℕ)
    (hk5 : 5 ≤ k) (hk7 : k ≤ 7) (hn_lo : 45056 ≤ n) (hn_hi : n < 47104)
    (_hgap : n + k + 17 ≤ m) (_hn4 : n / 4 < (n + k) / 4) (_hm4 : m / 4 < (m + k) / 4)
    (hn8 : n / 8 = (n + k) / 8) (hm8 : m / 8 = n / 8 + 3)
    (hmk8 : (m + k) / 8 = n / 8 + 3) :
    ∃ p a : ℕ, p.Prime ∧ p ≠ 2 ∧
      (n / p ^ a < (n + k) / p ^ a ↔ ¬ m / p ^ a < (m + k) / p ^ a) := by
  have hQ_lo : 5632 ≤ n / 8 := by omega
  have hQ_hi : n / 8 < 5888 := by omega
  have hr1 : n % 8 + k < 8 := by omega
  have hr2 : m % 8 + k < 8 := by omega
  have hn_eq : n = 8 * (n / 8) + n % 8 := by omega
  have hm_eq : m = 8 * (n / 8 + 3) + m % 8 := by omega
  have hW : hasWitness (8 * (n / 8) + n % 8) (8 * (n / 8 + 3) + m % 8) k = true :=
    checkQ_sound (checkQ_5632_to_5888 (n / 8) hQ_lo hQ_hi) hk5 hk7 hr1 hr2
  have hres := hasWitness_sound hW
  rw [← hn_eq, ← hm_eq] at hres
  exact hres

end OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution :
    OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  unfold OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2
  try dsimp only
  intro n m k hk5 hk7 hn_lo hn_hi hgap hn4 hm4 hn8 hm8 hmk8
  exact OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_Proof.solve_dist3_e2_45056_47104
    n m k hk5 hk7 hn_lo hn_hi hgap hn4 hm4 hn8 hm8 hmk8
