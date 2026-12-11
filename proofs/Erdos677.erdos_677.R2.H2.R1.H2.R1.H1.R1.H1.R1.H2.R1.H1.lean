import OMAReductions.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Open Frontier zero-subgoal proof leaf for OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1
-- Target: OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1
-- Lean version: 4.33.1
-- Credit: Ethan Cheung (@Ethan-prog-netizen)

/-!
Erdos Problem 677 upstream leaf proof
(`Erdos677.erdos_677.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1`, targeting
`OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1`):

Unconditionally proves that for all `m n : ℕ` with `n + 6 ≤ m` and `n < 1000`,
we have
`2 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6)) ≠ 5 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6))`.

Pure-`Nat` monotonicity-bracketing proof with `decide +kernel`:
1. Define `prod6 m = (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6)`
   and prove `prod6` is strictly increasing (hence monotone) on `ℕ`.
2. For each `n < 1024`, either `5 * prod6 n < 2 * prod6 (n + 6)` (which
   immediately rules out all `m ≥ n + 6` by monotonicity, covering small `n`
   including the overlapping equality at `n = 3, m = 4`), or the integer
   approximation `guessM n = (1164993 * (2 * n + 7) - 7000000) / 2000000`
   (using `(5 / 2) ^ (1 / 6) ≈ 1.164993`) gives `m0 ∈ {guessM n, guessM n - 1}`
   strictly bracketing `2 * prod6 m0 < 5 * prod6 n < 2 * prod6 (m0 + 1)`.
3. Verify via four depth-8 binary-tree `decide +kernel` certificates
   (`0 ≤ n < 256`, `256 ≤ n < 512`, `512 ≤ n < 768`, `768 ≤ n < 1024`).
4. By monotonicity of `prod6`, no `m ≥ n + 6` can satisfy `2 * prod6 m = 5 * prod6 n`.
-/

namespace OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_Proof

private def prod6 (m : ℕ) : ℕ :=
  (m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6)

private lemma nat_mul_lt_mul {a b c d : ℕ} (hab : a < b) (hcd : c < d) : a * c < b * d :=
  calc
    a * c ≤ a * d := Nat.mul_le_mul_left a (Nat.le_of_lt hcd)
    _ < b * d := Nat.mul_lt_mul_of_pos_right hab (by omega)

private lemma prod6_strictMono {a b : ℕ} (h : a < b) : prod6 a < prod6 b := by
  unfold prod6
  have h12 : (a + 1) * (a + 2) < (b + 1) * (b + 2) := nat_mul_lt_mul (by omega) (by omega)
  have h13 : (a + 1) * (a + 2) * (a + 3) < (b + 1) * (b + 2) * (b + 3) :=
    nat_mul_lt_mul h12 (by omega)
  have h14 : (a + 1) * (a + 2) * (a + 3) * (a + 4) <
      (b + 1) * (b + 2) * (b + 3) * (b + 4) := nat_mul_lt_mul h13 (by omega)
  have h15 : (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) <
      (b + 1) * (b + 2) * (b + 3) * (b + 4) * (b + 5) := nat_mul_lt_mul h14 (by omega)
  exact nat_mul_lt_mul h15 (by omega)

private lemma prod6_mono {a b : ℕ} (h : a ≤ b) : prod6 a ≤ prod6 b := by
  rcases eq_or_lt_of_le h with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (prod6_strictMono hlt)

private def guessM (n : ℕ) : ℕ :=
  (1164993 * (2 * n + 7) - 7000000) / 2000000

private def bracketAt (m0 n : ℕ) : Bool :=
  decide (2 * prod6 m0 < 5 * prod6 n) && decide (5 * prod6 n < 2 * prod6 (m0 + 1))

private def checkAt (n : ℕ) : Bool :=
  decide (5 * prod6 n < 2 * prod6 (n + 6)) || (bracketAt (guessM n) n || bracketAt (guessM n - 1) n)

private def checkRangeAux : ℕ → ℕ → Bool
  | 0, lo => checkAt lo
  | d + 1, lo => checkRangeAux d lo && checkRangeAux d (lo + 2 ^ d)

private lemma bracketAt_sound {m0 n m : ℕ}
    (h : bracketAt m0 n = true) : 2 * prod6 m ≠ 5 * prod6 n := by
  simp only [bracketAt, Bool.and_eq_true, decide_eq_true_eq] at h
  intro heq
  by_cases hm : m ≤ m0
  · have hle : prod6 m ≤ prod6 m0 := prod6_mono hm
    omega
  · have hm1 : m0 + 1 ≤ m := by omega
    have hle : prod6 (m0 + 1) ≤ prod6 m := prod6_mono hm1
    omega

private lemma checkAt_sound {n m : ℕ} (hm : n + 6 ≤ m)
    (h : checkAt n = true) : 2 * prod6 m ≠ 5 * prod6 n := by
  simp only [checkAt, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with hsmall | h0 | h1
  · have hle : prod6 (n + 6) ≤ prod6 m := prod6_mono hm
    omega
  · exact bracketAt_sound h0
  · exact bracketAt_sound h1

private lemma checkRangeAux_sound :
    ∀ (d lo n : ℕ), checkRangeAux d lo = true →
      lo ≤ n → n < lo + 2 ^ d → checkAt n = true
  | 0, lo, n, h, hlo, hhi => by
    have hEq : n = lo := by omega
    subst hEq
    exact h
  | d + 1, lo, n, h, hlo, hhi => by
    simp only [checkRangeAux, Bool.and_eq_true] at h
    by_cases hlt : n < lo + 2 ^ d
    · exact checkRangeAux_sound d lo n h.1 hlo hlt
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
      exact checkRangeAux_sound d (lo + 2 ^ d) n h.2 (by omega) (by omega)

private lemma cert_0 : checkRangeAux 8 0 = true := by
  decide +kernel

private lemma cert_1 : checkRangeAux 8 256 = true := by
  decide +kernel

private lemma cert_2 : checkRangeAux 8 512 = true := by
  decide +kernel

private lemma cert_3 : checkRangeAux 8 768 = true := by
  decide +kernel

private lemma erdos_677_k6_r5_2_lt_1000 (m n : ℕ) (hm : n + 6 ≤ m) (hn : n < 1000) :
    2 * ((m + 1) * (m + 2) * (m + 3) * (m + 4) * (m + 5) * (m + 6)) ≠
      5 * ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5) * (n + 6)) := by
  change 2 * prod6 m ≠ 5 * prod6 n
  by_cases h1 : n < 256
  · exact checkAt_sound hm (checkRangeAux_sound 8 0 n cert_0 (Nat.zero_le n) (by omega))
  · by_cases h2 : n < 512
    · exact checkAt_sound hm (checkRangeAux_sound 8 256 n cert_1 (by omega) (by omega))
    · by_cases h3 : n < 768
      · exact checkAt_sound hm (checkRangeAux_sound 8 512 n cert_2 (by omega) (by omega))
      · exact checkAt_sound hm (checkRangeAux_sound 8 768 n cert_3 (by omega) (by omega))

end OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_Proof

-- =============================================================================
-- SINGLE PUBLIC OPEN FRONTIER SOLUTION DECLARATION
-- =============================================================================

theorem OMA.solution :
    OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1
  try dsimp only
  intro m n hm hn
  exact OMA.R_Erdos677_erdos_677_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_Proof.erdos_677_k6_r5_2_lt_1000 m n hm hn
