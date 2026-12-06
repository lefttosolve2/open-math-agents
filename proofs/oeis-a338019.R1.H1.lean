import OMAReductions.R_oeis_a338019_R1
import Mathlib

/-!
# Proof of oeis-a338019.R1.H1

Verifies for every `n ≤ 300` with `¬ 8 ∣ n` an explicit 4-square representation
`n = x^2 + y^2 + z^2 + w^2` with `0 < 3*x + 10*y + 36*z = s^2` (`by rfl`, zero `native_decide`).
-/

namespace OEIS_A338019_H1

private def checkWit (n : ℕ) (t : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let x := t.1; let y := t.2.1; let z := t.2.2.1; let w := t.2.2.2.1; let s := t.2.2.2.2
  if n % 8 = 0 then true
  else decide (n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2) && decide (0 < 3 * x + 10 * y + 36 * z) &&
    decide (3 * x + 10 * y + 36 * z = s * s)

private def checkBlk (start : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | [] => true
  | t :: ts => checkWit start t && checkBlk (start + 1) ts

private theorem checkBlk_sound (start : ℕ) (ts : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (h : checkBlk start ts = true) :
    ∀ i (hi : i < ts.length), checkWit (start + i) ts[i] = true := by
  induction ts generalizing start with
  | nil => intro i hi; simp at hi
  | cons t rest ih =>
    intro i hi
    simp only [checkBlk, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ j =>
      have := ih (start + 1) h.2 j (by simp at hi; omega)
      rwa [Nat.add_assoc, Nat.add_comm 1 j] at this

private theorem checkWit_sound {n : ℕ} {t : ℕ × ℕ × ℕ × ℕ × ℕ} (h8 : ¬ 8 ∣ n) (h : checkWit n t = true) :
    ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      0 < 3 * x + 10 * y + 36 * z ∧ IsSquare (3 * x + 10 * y + 36 * z) := by
  unfold checkWit at h
  rw [if_neg (mt Nat.dvd_of_mod_eq_zero h8)] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, h.1.1, h.1.2, ⟨t.2.2.2.2, h.2⟩⟩

private def wC_0 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0, 0), (0, 0, 1, 0, 6), (0, 0, 1, 1, 6), (1, 1, 1, 0, 7), (1, 1, 1, 1, 7), (0, 0, 1, 2, 6), (2, 1, 0, 1, 4), (1, 1, 1, 2, 7), (0, 0, 0, 0, 0), (2, 1, 0, 2, 4), (0, 0, 1, 3, 6), (1, 1, 3, 0, 11), (1, 1, 1, 3, 7), (2, 3, 0, 0, 6), (2, 1, 0, 3, 4), (1, 1, 3, 2, 11)]
private theorem checkC_0 : checkBlk 0 wC_0 = true := by rfl
private def wC_1 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0, 0), (0, 0, 1, 4, 6), (3, 0, 0, 3, 3), (1, 1, 1, 4, 7), (0, 0, 4, 2, 12), (2, 1, 0, 4, 4), (2, 3, 0, 3, 6), (2, 3, 3, 1, 12), (0, 0, 0, 0, 0), (0, 0, 4, 3, 12), (0, 0, 1, 5, 6), (1, 1, 3, 4, 11), (1, 1, 1, 5, 7), (2, 3, 0, 4, 6), (2, 1, 0, 5, 4), (2, 1, 5, 1, 14)]
private theorem checkC_1 : checkBlk 16 wC_1 = true := by rfl
private def wC_2 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0, 0), (3, 4, 2, 2, 11), (2, 1, 5, 2, 14), (5, 1, 0, 3, 5), (1, 1, 3, 5, 11), (0, 0, 1, 6, 6), (2, 3, 0, 5, 6), (1, 1, 1, 6, 7), (0, 0, 0, 0, 0), (0, 0, 4, 5, 12), (5, 1, 0, 4, 5), (5, 1, 4, 1, 13), (5, 3, 1, 3, 9), (3, 0, 0, 6, 3), (2, 1, 5, 4, 14), (1, 1, 3, 6, 11)]
private theorem checkC_2 : checkBlk 32 wC_2 = true := by rfl
private def wC_3 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0, 0), (2, 3, 0, 6, 6), (0, 0, 1, 7, 6), (5, 1, 0, 5, 5), (0, 0, 4, 6, 12), (0, 4, 6, 1, 16), (2, 1, 0, 7, 4), (2, 1, 5, 5, 14), (0, 0, 0, 0, 0), (4, 4, 4, 3, 14), (2, 3, 3, 6, 12), (5, 3, 5, 0, 15), (1, 1, 3, 7, 11), (0, 4, 6, 3, 16), (2, 3, 0, 7, 6), (5, 3, 5, 2, 15)]
private theorem checkC_3 : checkBlk 48 wC_3 = true := by rfl
private def wC_4 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0, 0), (0, 0, 1, 8, 6), (2, 1, 5, 6, 14), (1, 1, 1, 8, 7), (0, 4, 6, 4, 16), (2, 1, 0, 8, 4), (3, 0, 6, 5, 15), (2, 3, 3, 7, 12), (0, 0, 0, 0, 0), (3, 0, 0, 8, 3), (3, 4, 0, 7, 7), (1, 1, 3, 8, 11), (5, 7, 1, 1, 11), (0, 4, 6, 5, 16), (2, 3, 8, 1, 18), (2, 1, 5, 7, 14)]
private theorem checkC_4 : checkBlk 64 wC_4 = true := by rfl
private def wC_5 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0, 0), (0, 0, 9, 0, 18), (0, 0, 1, 9, 6), (7, 4, 3, 3, 13), (1, 1, 1, 9, 7), (0, 0, 9, 2, 18), (1, 7, 6, 0, 17), (1, 7, 6, 1, 17), (0, 0, 0, 0, 0), (3, 4, 0, 8, 7), (0, 0, 9, 3, 18), (5, 1, 4, 7, 13), (1, 1, 3, 9, 11), (2, 3, 8, 4, 18), (2, 1, 5, 8, 14), (1, 7, 6, 3, 17)]
private theorem checkC_5 : checkBlk 80 wC_5 = true := by rfl
private def wC_6 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0, 0), (0, 0, 4, 9, 12), (6, 7, 3, 2, 14), (5, 3, 1, 8, 9), (0, 10, 0, 0, 10), (0, 0, 1, 10, 6), (1, 7, 6, 4, 17), (1, 1, 1, 10, 7), (0, 0, 0, 0, 0), (2, 1, 0, 10, 4), (0, 0, 9, 5, 18), (5, 1, 0, 9, 5), (5, 3, 5, 7, 15), (0, 10, 0, 3, 10), (3, 4, 2, 9, 11), (1, 1, 3, 10, 11)]
private theorem checkC_6 : checkBlk 96 wC_6 = true := by rfl
private def wC_7 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0, 0), (2, 3, 0, 10, 6), (1, 7, 8, 0, 19), (1, 7, 8, 1, 19), (0, 0, 4, 10, 12), (0, 0, 9, 6, 18), (1, 7, 8, 2, 19), (6, 1, 1, 9, 8), (0, 0, 0, 0, 0), (7, 6, 0, 6, 9), (0, 0, 1, 11, 6), (1, 7, 8, 3, 19), (1, 1, 1, 11, 7), (0, 4, 10, 3, 20), (2, 1, 0, 11, 4), (2, 7, 5, 7, 16)]
private theorem checkC_7 : checkBlk 112 wC_7 = true := by rfl
private def wC_8 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0, 0), (3, 4, 2, 10, 11), (0, 0, 9, 7, 18), (9, 1, 7, 0, 17), (0, 4, 10, 4, 20), (0, 4, 6, 9, 16), (2, 3, 0, 11, 6), (1, 7, 6, 7, 17), (0, 0, 0, 0, 0), (0, 0, 4, 11, 12), (2, 7, 9, 2, 20), (1, 7, 8, 5, 19), (5, 3, 5, 9, 15), (0, 4, 10, 5, 20), (2, 7, 5, 8, 16), (2, 3, 3, 11, 12)]
private theorem checkC_8 : checkBlk 128 wC_8 = true := by rfl
private def wC_9 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0, 0), (0, 0, 1, 12, 6), (3, 4, 0, 11, 7), (1, 1, 1, 12, 7), (4, 4, 4, 10, 14), (0, 10, 0, 7, 10), (1, 7, 6, 8, 17), (2, 1, 5, 11, 14), (0, 0, 0, 0, 0), (3, 0, 0, 12, 3), (3, 0, 12, 1, 21), (1, 1, 3, 12, 11), (4, 6, 2, 10, 12), (2, 3, 0, 12, 6), (2, 3, 8, 9, 18), (2, 7, 5, 9, 16)]
private theorem checkC_9 : checkBlk 144 wC_9 = true := by rfl
private def wC_10 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0, 0), (8, 4, 0, 9, 8), (0, 0, 9, 9, 18), (1, 7, 8, 7, 19), (0, 10, 0, 8, 10), (0, 4, 10, 7, 20), (2, 3, 3, 12, 12), (1, 7, 6, 9, 17), (0, 0, 0, 0, 0), (3, 0, 12, 4, 21), (0, 0, 1, 13, 6), (1, 13, 1, 0, 13), (1, 1, 1, 13, 7), (0, 4, 6, 11, 16), (2, 1, 0, 13, 4), (1, 13, 1, 2, 13)]
private theorem checkC_10 : checkBlk 160 wC_10 = true := by rfl
private def wC_11 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0, 0), (2, 3, 8, 10, 18), (1, 7, 8, 8, 19), (5, 3, 1, 12, 9), (0, 4, 10, 8, 20), (0, 0, 9, 10, 18), (2, 3, 0, 13, 6), (2, 1, 13, 3, 22), (0, 0, 0, 0, 0), (0, 0, 4, 13, 12), (1, 7, 6, 10, 17), (1, 13, 1, 4, 13), (9, 1, 9, 5, 19), (3, 0, 6, 12, 15), (2, 1, 13, 4, 22), (2, 3, 3, 13, 12)]
private theorem checkC_11 : checkBlk 176 wC_11 = true := by rfl
private def wC_12 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0, 0), (8, 10, 2, 5, 14), (3, 4, 0, 13, 7), (1, 7, 8, 9, 19), (0, 4, 6, 12, 16), (0, 0, 1, 14, 6), (2, 3, 8, 11, 18), (1, 1, 1, 14, 7), (0, 0, 0, 0, 0), (2, 1, 0, 14, 4), (0, 0, 9, 11, 18), (5, 3, 5, 12, 15), (5, 3, 1, 13, 9), (3, 0, 0, 14, 3), (6, 7, 11, 0, 22), (1, 1, 3, 14, 11)]
private theorem checkC_12 : checkBlk 192 wC_12 = true := by rfl
private def wC_13 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0, 0), (2, 3, 0, 14, 6), (2, 1, 13, 6, 22), (5, 1, 4, 13, 13), (0, 0, 4, 14, 12), (4, 10, 4, 9, 16), (1, 7, 8, 10, 19), (2, 7, 9, 9, 20), (0, 0, 0, 0, 0), (3, 0, 12, 8, 21), (2, 3, 3, 14, 12), (5, 3, 11, 8, 21), (1, 13, 1, 7, 13), (0, 4, 6, 13, 16), (2, 7, 5, 12, 16), (2, 1, 13, 7, 22)]
private theorem checkC_13 : checkBlk 208 wC_13 = true := by rfl
private def wC_14 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0, 0), (0, 0, 9, 12, 18), (0, 0, 1, 15, 6), (9, 1, 9, 8, 19), (1, 1, 1, 15, 7), (4, 10, 8, 7, 20), (1, 7, 6, 12, 17), (1, 15, 2, 1, 15), (0, 0, 0, 0, 0), (8, 12, 0, 5, 12), (1, 15, 2, 2, 15), (1, 7, 8, 11, 19), (1, 1, 3, 15, 11), (0, 4, 10, 11, 20), (2, 1, 13, 8, 22), (1, 15, 2, 3, 15)]
private theorem checkC_14 : checkBlk 224 wC_14 = true := by rfl
private def wC_15 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0, 0), (0, 0, 4, 15, 12), (2, 3, 15, 2, 24), (7, 4, 3, 13, 13), (0, 10, 0, 12, 10), (4, 6, 7, 12, 18), (1, 15, 2, 4, 15), (2, 3, 3, 15, 12), (0, 0, 0, 0, 0), (4, 6, 14, 1, 24), (0, 0, 9, 13, 18), (5, 1, 0, 15, 5), (1, 13, 1, 9, 13), (3, 0, 12, 10, 21), (2, 3, 15, 4, 24), (1, 7, 6, 13, 17)]
private theorem checkC_15 : checkBlk 240 wC_15 = true := by rfl
private def wC_16 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0, 0), (0, 0, 1, 16, 6), (0, 16, 1, 1, 14), (1, 1, 1, 16, 7), (0, 0, 16, 2, 24), (0, 16, 1, 2, 14), (6, 9, 1, 12, 12), (2, 3, 15, 5, 24), (0, 0, 0, 0, 0), (0, 0, 16, 3, 24), (0, 16, 1, 3, 14), (1, 1, 3, 16, 11), (8, 10, 2, 10, 14), (0, 10, 0, 13, 10), (3, 0, 6, 15, 15), (1, 13, 1, 10, 13)]
private theorem checkC_16 : checkBlk 256 wC_16 = true := by rfl
private def wC_17 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0, 0), (0, 16, 1, 4, 14), (2, 1, 13, 10, 22), (9, 1, 7, 12, 17), (4, 4, 12, 10, 22), (0, 0, 9, 14, 18), (2, 3, 3, 16, 12), (1, 15, 2, 7, 15), (0, 0, 0, 0, 0), (0, 0, 16, 5, 24), (0, 16, 1, 5, 14), (1, 7, 8, 13, 19), (4, 6, 14, 6, 24), (0, 4, 10, 13, 20), (2, 1, 5, 16, 14), (2, 3, 15, 7, 24)]
private theorem checkC_17 : checkBlk 272 wC_17 = true := by rfl
private def wC_18 : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(0, 0, 0, 0, 0), (8, 10, 2, 11, 14), (0, 0, 1, 17, 6), (1, 1, 17, 0, 25), (0, 0, 16, 6, 24), (0, 16, 1, 6, 14), (1, 15, 2, 8, 15), (1, 1, 17, 2, 25), (0, 0, 0, 0, 0), (3, 0, 12, 12, 21), (3, 0, 0, 17, 3), (1, 15, 8, 3, 21), (1, 1, 3, 17, 11)]
private theorem checkC_18 : checkBlk 288 wC_18 = true := by rfl

end OEIS_A338019_H1

theorem OMA.solution : OMA.R_oeis_a338019_R1.H1 := by
  intro n hn h8
  by_cases h_0_18 : n ≤ 159
  · by_cases h_0_9 : n ≤ 79
    · by_cases h_0_4 : n ≤ 47
      · by_cases h_0_2 : n ≤ 31
        · by_cases h_0_1 : n ≤ 15
          · have hlen : n - 0 < OEIS_A338019_H1.wC_0.length := by
              change n - 0 < 16; omega
            have hchk := OEIS_A338019_H1.checkBlk_sound 0 _ OEIS_A338019_H1.checkC_0 (n - 0) hlen
            rw [show 0 + (n - 0) = n by omega] at hchk
            exact OEIS_A338019_H1.checkWit_sound h8 hchk
          · have hlen : n - 16 < OEIS_A338019_H1.wC_1.length := by
              change n - 16 < 16; omega
            have hchk := OEIS_A338019_H1.checkBlk_sound 16 _ OEIS_A338019_H1.checkC_1 (n - 16) hlen
            rw [show 16 + (n - 16) = n by omega] at hchk
            exact OEIS_A338019_H1.checkWit_sound h8 hchk
        · have hlen : n - 32 < OEIS_A338019_H1.wC_2.length := by
            change n - 32 < 16; omega
          have hchk := OEIS_A338019_H1.checkBlk_sound 32 _ OEIS_A338019_H1.checkC_2 (n - 32) hlen
          rw [show 32 + (n - 32) = n by omega] at hchk
          exact OEIS_A338019_H1.checkWit_sound h8 hchk
      · by_cases h_3_4 : n ≤ 63
        · have hlen : n - 48 < OEIS_A338019_H1.wC_3.length := by
            change n - 48 < 16; omega
          have hchk := OEIS_A338019_H1.checkBlk_sound 48 _ OEIS_A338019_H1.checkC_3 (n - 48) hlen
          rw [show 48 + (n - 48) = n by omega] at hchk
          exact OEIS_A338019_H1.checkWit_sound h8 hchk
        · have hlen : n - 64 < OEIS_A338019_H1.wC_4.length := by
            change n - 64 < 16; omega
          have hchk := OEIS_A338019_H1.checkBlk_sound 64 _ OEIS_A338019_H1.checkC_4 (n - 64) hlen
          rw [show 64 + (n - 64) = n by omega] at hchk
          exact OEIS_A338019_H1.checkWit_sound h8 hchk
    · by_cases h_5_9 : n ≤ 127
      · by_cases h_5_7 : n ≤ 111
        · by_cases h_5_6 : n ≤ 95
          · have hlen : n - 80 < OEIS_A338019_H1.wC_5.length := by
              change n - 80 < 16; omega
            have hchk := OEIS_A338019_H1.checkBlk_sound 80 _ OEIS_A338019_H1.checkC_5 (n - 80) hlen
            rw [show 80 + (n - 80) = n by omega] at hchk
            exact OEIS_A338019_H1.checkWit_sound h8 hchk
          · have hlen : n - 96 < OEIS_A338019_H1.wC_6.length := by
              change n - 96 < 16; omega
            have hchk := OEIS_A338019_H1.checkBlk_sound 96 _ OEIS_A338019_H1.checkC_6 (n - 96) hlen
            rw [show 96 + (n - 96) = n by omega] at hchk
            exact OEIS_A338019_H1.checkWit_sound h8 hchk
        · have hlen : n - 112 < OEIS_A338019_H1.wC_7.length := by
            change n - 112 < 16; omega
          have hchk := OEIS_A338019_H1.checkBlk_sound 112 _ OEIS_A338019_H1.checkC_7 (n - 112) hlen
          rw [show 112 + (n - 112) = n by omega] at hchk
          exact OEIS_A338019_H1.checkWit_sound h8 hchk
      · by_cases h_8_9 : n ≤ 143
        · have hlen : n - 128 < OEIS_A338019_H1.wC_8.length := by
            change n - 128 < 16; omega
          have hchk := OEIS_A338019_H1.checkBlk_sound 128 _ OEIS_A338019_H1.checkC_8 (n - 128) hlen
          rw [show 128 + (n - 128) = n by omega] at hchk
          exact OEIS_A338019_H1.checkWit_sound h8 hchk
        · have hlen : n - 144 < OEIS_A338019_H1.wC_9.length := by
            change n - 144 < 16; omega
          have hchk := OEIS_A338019_H1.checkBlk_sound 144 _ OEIS_A338019_H1.checkC_9 (n - 144) hlen
          rw [show 144 + (n - 144) = n by omega] at hchk
          exact OEIS_A338019_H1.checkWit_sound h8 hchk
  · by_cases h_10_18 : n ≤ 239
    · by_cases h_10_14 : n ≤ 207
      · by_cases h_10_12 : n ≤ 191
        · by_cases h_10_11 : n ≤ 175
          · have hlen : n - 160 < OEIS_A338019_H1.wC_10.length := by
              change n - 160 < 16; omega
            have hchk := OEIS_A338019_H1.checkBlk_sound 160 _ OEIS_A338019_H1.checkC_10 (n - 160) hlen
            rw [show 160 + (n - 160) = n by omega] at hchk
            exact OEIS_A338019_H1.checkWit_sound h8 hchk
          · have hlen : n - 176 < OEIS_A338019_H1.wC_11.length := by
              change n - 176 < 16; omega
            have hchk := OEIS_A338019_H1.checkBlk_sound 176 _ OEIS_A338019_H1.checkC_11 (n - 176) hlen
            rw [show 176 + (n - 176) = n by omega] at hchk
            exact OEIS_A338019_H1.checkWit_sound h8 hchk
        · have hlen : n - 192 < OEIS_A338019_H1.wC_12.length := by
            change n - 192 < 16; omega
          have hchk := OEIS_A338019_H1.checkBlk_sound 192 _ OEIS_A338019_H1.checkC_12 (n - 192) hlen
          rw [show 192 + (n - 192) = n by omega] at hchk
          exact OEIS_A338019_H1.checkWit_sound h8 hchk
      · by_cases h_13_14 : n ≤ 223
        · have hlen : n - 208 < OEIS_A338019_H1.wC_13.length := by
            change n - 208 < 16; omega
          have hchk := OEIS_A338019_H1.checkBlk_sound 208 _ OEIS_A338019_H1.checkC_13 (n - 208) hlen
          rw [show 208 + (n - 208) = n by omega] at hchk
          exact OEIS_A338019_H1.checkWit_sound h8 hchk
        · have hlen : n - 224 < OEIS_A338019_H1.wC_14.length := by
            change n - 224 < 16; omega
          have hchk := OEIS_A338019_H1.checkBlk_sound 224 _ OEIS_A338019_H1.checkC_14 (n - 224) hlen
          rw [show 224 + (n - 224) = n by omega] at hchk
          exact OEIS_A338019_H1.checkWit_sound h8 hchk
    · by_cases h_15_18 : n ≤ 271
      · by_cases h_15_16 : n ≤ 255
        · have hlen : n - 240 < OEIS_A338019_H1.wC_15.length := by
            change n - 240 < 16; omega
          have hchk := OEIS_A338019_H1.checkBlk_sound 240 _ OEIS_A338019_H1.checkC_15 (n - 240) hlen
          rw [show 240 + (n - 240) = n by omega] at hchk
          exact OEIS_A338019_H1.checkWit_sound h8 hchk
        · have hlen : n - 256 < OEIS_A338019_H1.wC_16.length := by
            change n - 256 < 16; omega
          have hchk := OEIS_A338019_H1.checkBlk_sound 256 _ OEIS_A338019_H1.checkC_16 (n - 256) hlen
          rw [show 256 + (n - 256) = n by omega] at hchk
          exact OEIS_A338019_H1.checkWit_sound h8 hchk
      · by_cases h_17_18 : n ≤ 287
        · have hlen : n - 272 < OEIS_A338019_H1.wC_17.length := by
            change n - 272 < 16; omega
          have hchk := OEIS_A338019_H1.checkBlk_sound 272 _ OEIS_A338019_H1.checkC_17 (n - 272) hlen
          rw [show 272 + (n - 272) = n by omega] at hchk
          exact OEIS_A338019_H1.checkWit_sound h8 hchk
        · have hlen : n - 288 < OEIS_A338019_H1.wC_18.length := by
            change n - 288 < 13; omega
          have hchk := OEIS_A338019_H1.checkBlk_sound 288 _ OEIS_A338019_H1.checkC_18 (n - 288) hlen
          rw [show 288 + (n - 288) = n by omega] at hchk
          exact OEIS_A338019_H1.checkWit_sound h8 hchk
