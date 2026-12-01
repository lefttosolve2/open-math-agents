import OMAReductions.R_oeis_a219303_R1
import Mathlib

-- READY step oeis-a219303.R1.H1 | PR 115138 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a219303

open OMA.S_oeis_a219303

lemma sq_of (x s : ℕ) (h1 : s * s ≤ x) (h2 : x < (s + 1) * (s + 1)) : Nat.sqrt x = s :=
  (Nat.eq_sqrt.2 ⟨h1, h2⟩).symm

lemma g0 : g 0 = 0 := by
  unfold g
  rw [sq_of 0 0 (by norm_num) (by norm_num)] <;> norm_num
lemma g1 : g 1 = 0 := by
  unfold g
  rw [sq_of 1 1 (by norm_num) (by norm_num)] <;> norm_num
lemma g2 : g 2 = 1 := by
  unfold g
  rw [sq_of 2 1 (by norm_num) (by norm_num)] <;> norm_num
lemma g3 : g 3 = 2 := by
  unfold g
  rw [sq_of 3 1 (by norm_num) (by norm_num)] <;> norm_num
lemma g4 : g 4 = 0 := by
  unfold g
  rw [sq_of 4 2 (by norm_num) (by norm_num)] <;> norm_num
lemma g5 : g 5 = 2 := by
  unfold g
  rw [sq_of 5 2 (by norm_num) (by norm_num)] <;> norm_num
lemma g6 : g 6 = 4 := by
  unfold g
  rw [sq_of 6 2 (by norm_num) (by norm_num)] <;> norm_num
lemma g7 : g 7 = 6 := by
  unfold g
  rw [sq_of 7 2 (by norm_num) (by norm_num)] <;> norm_num
lemma g8 : g 8 = 8 := by
  unfold g
  rw [sq_of 8 2 (by norm_num) (by norm_num)] <;> norm_num
lemma g9 : g 9 = 0 := by
  unfold g
  rw [sq_of 9 3 (by norm_num) (by norm_num)] <;> norm_num
lemma g10 : g 10 = 3 := by
  unfold g
  rw [sq_of 10 3 (by norm_num) (by norm_num)] <;> norm_num
lemma g11 : g 11 = 6 := by
  unfold g
  rw [sq_of 11 3 (by norm_num) (by norm_num)] <;> norm_num
lemma g12 : g 12 = 9 := by
  unfold g
  rw [sq_of 12 3 (by norm_num) (by norm_num)] <;> norm_num
lemma g13 : g 13 = 12 := by
  unfold g
  rw [sq_of 13 3 (by norm_num) (by norm_num)] <;> norm_num
lemma g14 : g 14 = 15 := by
  unfold g
  rw [sq_of 14 3 (by norm_num) (by norm_num)] <;> norm_num
lemma g15 : g 15 = 18 := by
  unfold g
  rw [sq_of 15 3 (by norm_num) (by norm_num)] <;> norm_num
lemma g16 : g 16 = 0 := by
  unfold g
  rw [sq_of 16 4 (by norm_num) (by norm_num)] <;> norm_num
lemma g17 : g 17 = 4 := by
  unfold g
  rw [sq_of 17 4 (by norm_num) (by norm_num)] <;> norm_num
lemma g18 : g 18 = 8 := by
  unfold g
  rw [sq_of 18 4 (by norm_num) (by norm_num)] <;> norm_num
lemma g19 : g 19 = 12 := by
  unfold g
  rw [sq_of 19 4 (by norm_num) (by norm_num)] <;> norm_num
lemma g20 : g 20 = 16 := by
  unfold g
  rw [sq_of 20 4 (by norm_num) (by norm_num)] <;> norm_num
lemma g21 : g 21 = 20 := by
  unfold g
  rw [sq_of 21 4 (by norm_num) (by norm_num)] <;> norm_num
lemma g22 : g 22 = 24 := by
  unfold g
  rw [sq_of 22 4 (by norm_num) (by norm_num)] <;> norm_num
lemma g23 : g 23 = 28 := by
  unfold g
  rw [sq_of 23 4 (by norm_num) (by norm_num)] <;> norm_num
lemma g24 : g 24 = 32 := by
  unfold g
  rw [sq_of 24 4 (by norm_num) (by norm_num)] <;> norm_num
lemma g25 : g 25 = 0 := by
  unfold g
  rw [sq_of 25 5 (by norm_num) (by norm_num)] <;> norm_num
lemma g26 : g 26 = 5 := by
  unfold g
  rw [sq_of 26 5 (by norm_num) (by norm_num)] <;> norm_num
lemma g27 : g 27 = 10 := by
  unfold g
  rw [sq_of 27 5 (by norm_num) (by norm_num)] <;> norm_num
lemma g28 : g 28 = 15 := by
  unfold g
  rw [sq_of 28 5 (by norm_num) (by norm_num)] <;> norm_num
lemma g29 : g 29 = 20 := by
  unfold g
  rw [sq_of 29 5 (by norm_num) (by norm_num)] <;> norm_num
lemma g30 : g 30 = 25 := by
  unfold g
  rw [sq_of 30 5 (by norm_num) (by norm_num)] <;> norm_num
lemma g31 : g 31 = 30 := by
  unfold g
  rw [sq_of 31 5 (by norm_num) (by norm_num)] <;> norm_num
lemma g32 : g 32 = 35 := by
  unfold g
  rw [sq_of 32 5 (by norm_num) (by norm_num)] <;> norm_num
lemma g33 : g 33 = 40 := by
  unfold g
  rw [sq_of 33 5 (by norm_num) (by norm_num)] <;> norm_num
lemma g34 : g 34 = 45 := by
  unfold g
  rw [sq_of 34 5 (by norm_num) (by norm_num)] <;> norm_num
lemma g35 : g 35 = 50 := by
  unfold g
  rw [sq_of 35 5 (by norm_num) (by norm_num)] <;> norm_num
lemma g36 : g 36 = 0 := by
  unfold g
  rw [sq_of 36 6 (by norm_num) (by norm_num)] <;> norm_num
lemma g37 : g 37 = 6 := by
  unfold g
  rw [sq_of 37 6 (by norm_num) (by norm_num)] <;> norm_num
lemma g38 : g 38 = 12 := by
  unfold g
  rw [sq_of 38 6 (by norm_num) (by norm_num)] <;> norm_num
lemma g39 : g 39 = 18 := by
  unfold g
  rw [sq_of 39 6 (by norm_num) (by norm_num)] <;> norm_num
lemma g40 : g 40 = 24 := by
  unfold g
  rw [sq_of 40 6 (by norm_num) (by norm_num)] <;> norm_num
lemma g41 : g 41 = 30 := by
  unfold g
  rw [sq_of 41 6 (by norm_num) (by norm_num)] <;> norm_num
lemma g42 : g 42 = 36 := by
  unfold g
  rw [sq_of 42 6 (by norm_num) (by norm_num)] <;> norm_num
lemma g43 : g 43 = 42 := by
  unfold g
  rw [sq_of 43 6 (by norm_num) (by norm_num)] <;> norm_num
lemma g44 : g 44 = 48 := by
  unfold g
  rw [sq_of 44 6 (by norm_num) (by norm_num)] <;> norm_num
lemma g45 : g 45 = 54 := by
  unfold g
  rw [sq_of 45 6 (by norm_num) (by norm_num)] <;> norm_num
lemma g46 : g 46 = 60 := by
  unfold g
  rw [sq_of 46 6 (by norm_num) (by norm_num)] <;> norm_num
lemma g47 : g 47 = 66 := by
  unfold g
  rw [sq_of 47 6 (by norm_num) (by norm_num)] <;> norm_num
lemma g48 : g 48 = 72 := by
  unfold g
  rw [sq_of 48 6 (by norm_num) (by norm_num)] <;> norm_num
lemma g49 : g 49 = 0 := by
  unfold g
  rw [sq_of 49 7 (by norm_num) (by norm_num)] <;> norm_num
lemma g50 : g 50 = 7 := by
  unfold g
  rw [sq_of 50 7 (by norm_num) (by norm_num)] <;> norm_num
lemma g51 : g 51 = 14 := by
  unfold g
  rw [sq_of 51 7 (by norm_num) (by norm_num)] <;> norm_num
lemma g52 : g 52 = 21 := by
  unfold g
  rw [sq_of 52 7 (by norm_num) (by norm_num)] <;> norm_num
lemma g53 : g 53 = 28 := by
  unfold g
  rw [sq_of 53 7 (by norm_num) (by norm_num)] <;> norm_num
lemma g54 : g 54 = 35 := by
  unfold g
  rw [sq_of 54 7 (by norm_num) (by norm_num)] <;> norm_num
lemma g55 : g 55 = 42 := by
  unfold g
  rw [sq_of 55 7 (by norm_num) (by norm_num)] <;> norm_num
lemma g56 : g 56 = 49 := by
  unfold g
  rw [sq_of 56 7 (by norm_num) (by norm_num)] <;> norm_num
lemma g57 : g 57 = 56 := by
  unfold g
  rw [sq_of 57 7 (by norm_num) (by norm_num)] <;> norm_num
lemma g58 : g 58 = 63 := by
  unfold g
  rw [sq_of 58 7 (by norm_num) (by norm_num)] <;> norm_num
lemma g59 : g 59 = 70 := by
  unfold g
  rw [sq_of 59 7 (by norm_num) (by norm_num)] <;> norm_num
lemma g60 : g 60 = 77 := by
  unfold g
  rw [sq_of 60 7 (by norm_num) (by norm_num)] <;> norm_num
lemma g61 : g 61 = 84 := by
  unfold g
  rw [sq_of 61 7 (by norm_num) (by norm_num)] <;> norm_num
lemma g62 : g 62 = 91 := by
  unfold g
  rw [sq_of 62 7 (by norm_num) (by norm_num)] <;> norm_num
lemma g63 : g 63 = 98 := by
  unfold g
  rw [sq_of 63 7 (by norm_num) (by norm_num)] <;> norm_num
lemma g64 : g 64 = 0 := by
  unfold g
  rw [sq_of 64 8 (by norm_num) (by norm_num)] <;> norm_num
lemma g65 : g 65 = 8 := by
  unfold g
  rw [sq_of 65 8 (by norm_num) (by norm_num)] <;> norm_num
lemma g66 : g 66 = 16 := by
  unfold g
  rw [sq_of 66 8 (by norm_num) (by norm_num)] <;> norm_num
lemma g67 : g 67 = 24 := by
  unfold g
  rw [sq_of 67 8 (by norm_num) (by norm_num)] <;> norm_num
lemma g68 : g 68 = 32 := by
  unfold g
  rw [sq_of 68 8 (by norm_num) (by norm_num)] <;> norm_num
lemma g69 : g 69 = 40 := by
  unfold g
  rw [sq_of 69 8 (by norm_num) (by norm_num)] <;> norm_num
lemma g70 : g 70 = 48 := by
  unfold g
  rw [sq_of 70 8 (by norm_num) (by norm_num)] <;> norm_num
lemma g71 : g 71 = 56 := by
  unfold g
  rw [sq_of 71 8 (by norm_num) (by norm_num)] <;> norm_num
lemma g72 : g 72 = 64 := by
  unfold g
  rw [sq_of 72 8 (by norm_num) (by norm_num)] <;> norm_num
lemma g73 : g 73 = 72 := by
  unfold g
  rw [sq_of 73 8 (by norm_num) (by norm_num)] <;> norm_num
lemma g74 : g 74 = 80 := by
  unfold g
  rw [sq_of 74 8 (by norm_num) (by norm_num)] <;> norm_num
lemma g75 : g 75 = 88 := by
  unfold g
  rw [sq_of 75 8 (by norm_num) (by norm_num)] <;> norm_num
lemma g76 : g 76 = 96 := by
  unfold g
  rw [sq_of 76 8 (by norm_num) (by norm_num)] <;> norm_num
lemma g77 : g 77 = 104 := by
  unfold g
  rw [sq_of 77 8 (by norm_num) (by norm_num)] <;> norm_num
lemma g78 : g 78 = 112 := by
  unfold g
  rw [sq_of 78 8 (by norm_num) (by norm_num)] <;> norm_num
lemma g79 : g 79 = 120 := by
  unfold g
  rw [sq_of 79 8 (by norm_num) (by norm_num)] <;> norm_num
lemma g80 : g 80 = 128 := by
  unfold g
  rw [sq_of 80 8 (by norm_num) (by norm_num)] <;> norm_num
lemma g81 : g 81 = 0 := by
  unfold g
  rw [sq_of 81 9 (by norm_num) (by norm_num)] <;> norm_num
lemma g82 : g 82 = 9 := by
  unfold g
  rw [sq_of 82 9 (by norm_num) (by norm_num)] <;> norm_num
lemma g83 : g 83 = 18 := by
  unfold g
  rw [sq_of 83 9 (by norm_num) (by norm_num)] <;> norm_num
lemma g84 : g 84 = 27 := by
  unfold g
  rw [sq_of 84 9 (by norm_num) (by norm_num)] <;> norm_num
lemma g85 : g 85 = 36 := by
  unfold g
  rw [sq_of 85 9 (by norm_num) (by norm_num)] <;> norm_num
lemma g86 : g 86 = 45 := by
  unfold g
  rw [sq_of 86 9 (by norm_num) (by norm_num)] <;> norm_num
lemma g87 : g 87 = 54 := by
  unfold g
  rw [sq_of 87 9 (by norm_num) (by norm_num)] <;> norm_num
lemma g88 : g 88 = 63 := by
  unfold g
  rw [sq_of 88 9 (by norm_num) (by norm_num)] <;> norm_num
lemma g89 : g 89 = 72 := by
  unfold g
  rw [sq_of 89 9 (by norm_num) (by norm_num)] <;> norm_num
lemma g90 : g 90 = 81 := by
  unfold g
  rw [sq_of 90 9 (by norm_num) (by norm_num)] <;> norm_num
lemma g91 : g 91 = 90 := by
  unfold g
  rw [sq_of 91 9 (by norm_num) (by norm_num)] <;> norm_num
lemma g92 : g 92 = 99 := by
  unfold g
  rw [sq_of 92 9 (by norm_num) (by norm_num)] <;> norm_num
lemma g93 : g 93 = 108 := by
  unfold g
  rw [sq_of 93 9 (by norm_num) (by norm_num)] <;> norm_num
lemma g94 : g 94 = 117 := by
  unfold g
  rw [sq_of 94 9 (by norm_num) (by norm_num)] <;> norm_num
lemma g95 : g 95 = 126 := by
  unfold g
  rw [sq_of 95 9 (by norm_num) (by norm_num)] <;> norm_num
lemma g96 : g 96 = 135 := by
  unfold g
  rw [sq_of 96 9 (by norm_num) (by norm_num)] <;> norm_num
lemma g97 : g 97 = 144 := by
  unfold g
  rw [sq_of 97 9 (by norm_num) (by norm_num)] <;> norm_num
lemma g98 : g 98 = 153 := by
  unfold g
  rw [sq_of 98 9 (by norm_num) (by norm_num)] <;> norm_num
lemma g99 : g 99 = 162 := by
  unfold g
  rw [sq_of 99 9 (by norm_num) (by norm_num)] <;> norm_num
lemma g100 : g 100 = 0 := by
  unfold g
  rw [sq_of 100 10 (by norm_num) (by norm_num)] <;> norm_num
lemma g104 : g 104 = 40 := by
  unfold g
  rw [sq_of 104 10 (by norm_num) (by norm_num)] <;> norm_num
lemma g108 : g 108 = 80 := by
  unfold g
  rw [sq_of 108 10 (by norm_num) (by norm_num)] <;> norm_num
lemma g112 : g 112 = 120 := by
  unfold g
  rw [sq_of 112 10 (by norm_num) (by norm_num)] <;> norm_num
lemma g117 : g 117 = 170 := by
  unfold g
  rw [sq_of 117 10 (by norm_num) (by norm_num)] <;> norm_num
lemma g120 : g 120 = 200 := by
  unfold g
  rw [sq_of 120 10 (by norm_num) (by norm_num)] <;> norm_num
lemma g126 : g 126 = 55 := by
  unfold g
  rw [sq_of 126 11 (by norm_num) (by norm_num)] <;> norm_num
lemma g128 : g 128 = 77 := by
  unfold g
  rw [sq_of 128 11 (by norm_num) (by norm_num)] <;> norm_num
lemma g135 : g 135 = 154 := by
  unfold g
  rw [sq_of 135 11 (by norm_num) (by norm_num)] <;> norm_num
lemma g136 : g 136 = 165 := by
  unfold g
  rw [sq_of 136 11 (by norm_num) (by norm_num)] <;> norm_num
lemma g144 : g 144 = 0 := by
  unfold g
  rw [sq_of 144 12 (by norm_num) (by norm_num)] <;> norm_num
lemma g153 : g 153 = 108 := by
  unfold g
  rw [sq_of 153 12 (by norm_num) (by norm_num)] <;> norm_num
lemma g154 : g 154 = 120 := by
  unfold g
  rw [sq_of 154 12 (by norm_num) (by norm_num)] <;> norm_num
lemma g162 : g 162 = 216 := by
  unfold g
  rw [sq_of 162 12 (by norm_num) (by norm_num)] <;> norm_num
lemma g165 : g 165 = 252 := by
  unfold g
  rw [sq_of 165 12 (by norm_num) (by norm_num)] <;> norm_num
lemma g170 : g 170 = 13 := by
  unfold g
  rw [sq_of 170 13 (by norm_num) (by norm_num)] <;> norm_num
lemma g200 : g 200 = 56 := by
  unfold g
  rw [sq_of 200 14 (by norm_num) (by norm_num)] <;> norm_num
lemma g216 : g 216 = 280 := by
  unfold g
  rw [sq_of 216 14 (by norm_num) (by norm_num)] <;> norm_num
lemma g252 : g 252 = 405 := by
  unfold g
  rw [sq_of 252 15 (by norm_num) (by norm_num)] <;> norm_num
lemma g280 : g 280 = 384 := by
  unfold g
  rw [sq_of 280 16 (by norm_num) (by norm_num)] <;> norm_num
lemma g297 : g 297 = 136 := by
  unfold g
  rw [sq_of 297 17 (by norm_num) (by norm_num)] <;> norm_num
lemma g384 : g 384 = 437 := by
  unfold g
  rw [sq_of 384 19 (by norm_num) (by norm_num)] <;> norm_num
lemma g405 : g 405 = 100 := by
  unfold g
  rw [sq_of 405 20 (by norm_num) (by norm_num)] <;> norm_num
lemma g437 : g 437 = 740 := by
  unfold g
  rw [sq_of 437 20 (by norm_num) (by norm_num)] <;> norm_num
lemma g740 : g 740 = 297 := by
  unfold g
  rw [sq_of 740 27 (by norm_num) (by norm_num)] <;> norm_num

lemma fix (c : ℕ) (h : g c = c) (hc : c ≤ 740) : ∀ k : ℕ, g^[k] c ≤ 740 := by
  intro k; rw [Function.iterate_fixed h]; exact hc

lemma up (x y : ℕ) (h : g x = y) (hx : x ≤ 740) (hy : ∀ k : ℕ, g^[k] y ≤ 740) : ∀ k : ℕ, g^[k] x ≤ 740 := by
  intro k
  cases k with
  | zero => exact hx
  | succ k => rw [Function.iterate_succ_apply, h]; exact hy k

lemma b0 : ∀ k : ℕ, g^[k] 0 ≤ 740 := fix 0 g0 (by norm_num)
lemma b8 : ∀ k : ℕ, g^[k] 8 ≤ 740 := fix 8 g8 (by norm_num)
lemma b1 : ∀ k : ℕ, g^[k] 1 ≤ 740 := up 1 0 g1 (by norm_num) b0
lemma b4 : ∀ k : ℕ, g^[k] 4 ≤ 740 := up 4 0 g4 (by norm_num) b0
lemma b9 : ∀ k : ℕ, g^[k] 9 ≤ 740 := up 9 0 g9 (by norm_num) b0
lemma b16 : ∀ k : ℕ, g^[k] 16 ≤ 740 := up 16 0 g16 (by norm_num) b0
lemma b18 : ∀ k : ℕ, g^[k] 18 ≤ 740 := up 18 8 g18 (by norm_num) b8
lemma b25 : ∀ k : ℕ, g^[k] 25 ≤ 740 := up 25 0 g25 (by norm_num) b0
lemma b36 : ∀ k : ℕ, g^[k] 36 ≤ 740 := up 36 0 g36 (by norm_num) b0
lemma b49 : ∀ k : ℕ, g^[k] 49 ≤ 740 := up 49 0 g49 (by norm_num) b0
lemma b64 : ∀ k : ℕ, g^[k] 64 ≤ 740 := up 64 0 g64 (by norm_num) b0
lemma b65 : ∀ k : ℕ, g^[k] 65 ≤ 740 := up 65 8 g65 (by norm_num) b8
lemma b81 : ∀ k : ℕ, g^[k] 81 ≤ 740 := up 81 0 g81 (by norm_num) b0
lemma b100 : ∀ k : ℕ, g^[k] 100 ≤ 740 := up 100 0 g100 (by norm_num) b0
lemma b144 : ∀ k : ℕ, g^[k] 144 ≤ 740 := up 144 0 g144 (by norm_num) b0
lemma b2 : ∀ k : ℕ, g^[k] 2 ≤ 740 := up 2 1 g2 (by norm_num) b1
lemma b6 : ∀ k : ℕ, g^[k] 6 ≤ 740 := up 6 4 g6 (by norm_num) b4
lemma b12 : ∀ k : ℕ, g^[k] 12 ≤ 740 := up 12 9 g12 (by norm_num) b9
lemma b15 : ∀ k : ℕ, g^[k] 15 ≤ 740 := up 15 18 g15 (by norm_num) b18
lemma b17 : ∀ k : ℕ, g^[k] 17 ≤ 740 := up 17 4 g17 (by norm_num) b4
lemma b20 : ∀ k : ℕ, g^[k] 20 ≤ 740 := up 20 16 g20 (by norm_num) b16
lemma b30 : ∀ k : ℕ, g^[k] 30 ≤ 740 := up 30 25 g30 (by norm_num) b25
lemma b39 : ∀ k : ℕ, g^[k] 39 ≤ 740 := up 39 18 g39 (by norm_num) b18
lemma b42 : ∀ k : ℕ, g^[k] 42 ≤ 740 := up 42 36 g42 (by norm_num) b36
lemma b56 : ∀ k : ℕ, g^[k] 56 ≤ 740 := up 56 49 g56 (by norm_num) b49
lemma b66 : ∀ k : ℕ, g^[k] 66 ≤ 740 := up 66 16 g66 (by norm_num) b16
lemma b72 : ∀ k : ℕ, g^[k] 72 ≤ 740 := up 72 64 g72 (by norm_num) b64
lemma b82 : ∀ k : ℕ, g^[k] 82 ≤ 740 := up 82 9 g82 (by norm_num) b9
lemma b83 : ∀ k : ℕ, g^[k] 83 ≤ 740 := up 83 18 g83 (by norm_num) b18
lemma b85 : ∀ k : ℕ, g^[k] 85 ≤ 740 := up 85 36 g85 (by norm_num) b36
lemma b90 : ∀ k : ℕ, g^[k] 90 ≤ 740 := up 90 81 g90 (by norm_num) b81
lemma b97 : ∀ k : ℕ, g^[k] 97 ≤ 740 := up 97 144 g97 (by norm_num) b144
lemma b405 : ∀ k : ℕ, g^[k] 405 ≤ 740 := up 405 100 g405 (by norm_num) b100
lemma b3 : ∀ k : ℕ, g^[k] 3 ≤ 740 := up 3 2 g3 (by norm_num) b2
lemma b5 : ∀ k : ℕ, g^[k] 5 ≤ 740 := up 5 2 g5 (by norm_num) b2
lemma b7 : ∀ k : ℕ, g^[k] 7 ≤ 740 := up 7 6 g7 (by norm_num) b6
lemma b11 : ∀ k : ℕ, g^[k] 11 ≤ 740 := up 11 6 g11 (by norm_num) b6
lemma b13 : ∀ k : ℕ, g^[k] 13 ≤ 740 := up 13 12 g13 (by norm_num) b12
lemma b14 : ∀ k : ℕ, g^[k] 14 ≤ 740 := up 14 15 g14 (by norm_num) b15
lemma b19 : ∀ k : ℕ, g^[k] 19 ≤ 740 := up 19 12 g19 (by norm_num) b12
lemma b21 : ∀ k : ℕ, g^[k] 21 ≤ 740 := up 21 20 g21 (by norm_num) b20
lemma b28 : ∀ k : ℕ, g^[k] 28 ≤ 740 := up 28 15 g28 (by norm_num) b15
lemma b29 : ∀ k : ℕ, g^[k] 29 ≤ 740 := up 29 20 g29 (by norm_num) b20
lemma b31 : ∀ k : ℕ, g^[k] 31 ≤ 740 := up 31 30 g31 (by norm_num) b30
lemma b37 : ∀ k : ℕ, g^[k] 37 ≤ 740 := up 37 6 g37 (by norm_num) b6
lemma b38 : ∀ k : ℕ, g^[k] 38 ≤ 740 := up 38 12 g38 (by norm_num) b12
lemma b41 : ∀ k : ℕ, g^[k] 41 ≤ 740 := up 41 30 g41 (by norm_num) b30
lemma b43 : ∀ k : ℕ, g^[k] 43 ≤ 740 := up 43 42 g43 (by norm_num) b42
lemma b47 : ∀ k : ℕ, g^[k] 47 ≤ 740 := up 47 66 g47 (by norm_num) b66
lemma b48 : ∀ k : ℕ, g^[k] 48 ≤ 740 := up 48 72 g48 (by norm_num) b72
lemma b55 : ∀ k : ℕ, g^[k] 55 ≤ 740 := up 55 42 g55 (by norm_num) b42
lemma b57 : ∀ k : ℕ, g^[k] 57 ≤ 740 := up 57 56 g57 (by norm_num) b56
lemma b71 : ∀ k : ℕ, g^[k] 71 ≤ 740 := up 71 56 g71 (by norm_num) b56
lemma b73 : ∀ k : ℕ, g^[k] 73 ≤ 740 := up 73 72 g73 (by norm_num) b72
lemma b89 : ∀ k : ℕ, g^[k] 89 ≤ 740 := up 89 72 g89 (by norm_num) b72
lemma b91 : ∀ k : ℕ, g^[k] 91 ≤ 740 := up 91 90 g91 (by norm_num) b90
lemma b200 : ∀ k : ℕ, g^[k] 200 ≤ 740 := up 200 56 g200 (by norm_num) b56
lemma b252 : ∀ k : ℕ, g^[k] 252 ≤ 740 := up 252 405 g252 (by norm_num) b405
lemma b10 : ∀ k : ℕ, g^[k] 10 ≤ 740 := up 10 3 g10 (by norm_num) b3
lemma b23 : ∀ k : ℕ, g^[k] 23 ≤ 740 := up 23 28 g23 (by norm_num) b28
lemma b26 : ∀ k : ℕ, g^[k] 26 ≤ 740 := up 26 5 g26 (by norm_num) b5
lemma b44 : ∀ k : ℕ, g^[k] 44 ≤ 740 := up 44 48 g44 (by norm_num) b48
lemma b50 : ∀ k : ℕ, g^[k] 50 ≤ 740 := up 50 7 g50 (by norm_num) b7
lemma b51 : ∀ k : ℕ, g^[k] 51 ≤ 740 := up 51 14 g51 (by norm_num) b14
lemma b52 : ∀ k : ℕ, g^[k] 52 ≤ 740 := up 52 21 g52 (by norm_num) b21
lemma b53 : ∀ k : ℕ, g^[k] 53 ≤ 740 := up 53 28 g53 (by norm_num) b28
lemma b62 : ∀ k : ℕ, g^[k] 62 ≤ 740 := up 62 91 g62 (by norm_num) b91
lemma b70 : ∀ k : ℕ, g^[k] 70 ≤ 740 := up 70 48 g70 (by norm_num) b48
lemma b120 : ∀ k : ℕ, g^[k] 120 ≤ 740 := up 120 200 g120 (by norm_num) b200
lemma b126 : ∀ k : ℕ, g^[k] 126 ≤ 740 := up 126 55 g126 (by norm_num) b55
lemma b165 : ∀ k : ℕ, g^[k] 165 ≤ 740 := up 165 252 g165 (by norm_num) b252
lemma b170 : ∀ k : ℕ, g^[k] 170 ≤ 740 := up 170 13 g170 (by norm_num) b13
lemma b27 : ∀ k : ℕ, g^[k] 27 ≤ 740 := up 27 10 g27 (by norm_num) b10
lemma b35 : ∀ k : ℕ, g^[k] 35 ≤ 740 := up 35 50 g35 (by norm_num) b50
lemma b59 : ∀ k : ℕ, g^[k] 59 ≤ 740 := up 59 70 g59 (by norm_num) b70
lemma b79 : ∀ k : ℕ, g^[k] 79 ≤ 740 := up 79 120 g79 (by norm_num) b120
lemma b95 : ∀ k : ℕ, g^[k] 95 ≤ 740 := up 95 126 g95 (by norm_num) b126
lemma b112 : ∀ k : ℕ, g^[k] 112 ≤ 740 := up 112 120 g112 (by norm_num) b120
lemma b117 : ∀ k : ℕ, g^[k] 117 ≤ 740 := up 117 170 g117 (by norm_num) b170
lemma b136 : ∀ k : ℕ, g^[k] 136 ≤ 740 := up 136 165 g136 (by norm_num) b165
lemma b154 : ∀ k : ℕ, g^[k] 154 ≤ 740 := up 154 120 g154 (by norm_num) b120
lemma b32 : ∀ k : ℕ, g^[k] 32 ≤ 740 := up 32 35 g32 (by norm_num) b35
lemma b54 : ∀ k : ℕ, g^[k] 54 ≤ 740 := up 54 35 g54 (by norm_num) b35
lemma b78 : ∀ k : ℕ, g^[k] 78 ≤ 740 := up 78 112 g78 (by norm_num) b112
lemma b84 : ∀ k : ℕ, g^[k] 84 ≤ 740 := up 84 27 g84 (by norm_num) b27
lemma b94 : ∀ k : ℕ, g^[k] 94 ≤ 740 := up 94 117 g94 (by norm_num) b117
lemma b135 : ∀ k : ℕ, g^[k] 135 ≤ 740 := up 135 154 g135 (by norm_num) b154
lemma b297 : ∀ k : ℕ, g^[k] 297 ≤ 740 := up 297 136 g297 (by norm_num) b136
lemma b24 : ∀ k : ℕ, g^[k] 24 ≤ 740 := up 24 32 g24 (by norm_num) b32
lemma b45 : ∀ k : ℕ, g^[k] 45 ≤ 740 := up 45 54 g45 (by norm_num) b54
lemma b61 : ∀ k : ℕ, g^[k] 61 ≤ 740 := up 61 84 g61 (by norm_num) b84
lemma b68 : ∀ k : ℕ, g^[k] 68 ≤ 740 := up 68 32 g68 (by norm_num) b32
lemma b87 : ∀ k : ℕ, g^[k] 87 ≤ 740 := up 87 54 g87 (by norm_num) b54
lemma b96 : ∀ k : ℕ, g^[k] 96 ≤ 740 := up 96 135 g96 (by norm_num) b135
lemma b740 : ∀ k : ℕ, g^[k] 740 ≤ 740 := up 740 297 g740 (by norm_num) b297
lemma b22 : ∀ k : ℕ, g^[k] 22 ≤ 740 := up 22 24 g22 (by norm_num) b24
lemma b34 : ∀ k : ℕ, g^[k] 34 ≤ 740 := up 34 45 g34 (by norm_num) b45
lemma b40 : ∀ k : ℕ, g^[k] 40 ≤ 740 := up 40 24 g40 (by norm_num) b24
lemma b67 : ∀ k : ℕ, g^[k] 67 ≤ 740 := up 67 24 g67 (by norm_num) b24
lemma b76 : ∀ k : ℕ, g^[k] 76 ≤ 740 := up 76 96 g76 (by norm_num) b96
lemma b86 : ∀ k : ℕ, g^[k] 86 ≤ 740 := up 86 45 g86 (by norm_num) b45
lemma b437 : ∀ k : ℕ, g^[k] 437 ≤ 740 := up 437 740 g437 (by norm_num) b740
lemma b33 : ∀ k : ℕ, g^[k] 33 ≤ 740 := up 33 40 g33 (by norm_num) b40
lemma b69 : ∀ k : ℕ, g^[k] 69 ≤ 740 := up 69 40 g69 (by norm_num) b40
lemma b104 : ∀ k : ℕ, g^[k] 104 ≤ 740 := up 104 40 g104 (by norm_num) b40
lemma b384 : ∀ k : ℕ, g^[k] 384 ≤ 740 := up 384 437 g384 (by norm_num) b437
lemma b77 : ∀ k : ℕ, g^[k] 77 ≤ 740 := up 77 104 g77 (by norm_num) b104
lemma b280 : ∀ k : ℕ, g^[k] 280 ≤ 740 := up 280 384 g280 (by norm_num) b384
lemma b60 : ∀ k : ℕ, g^[k] 60 ≤ 740 := up 60 77 g60 (by norm_num) b77
lemma b128 : ∀ k : ℕ, g^[k] 128 ≤ 740 := up 128 77 g128 (by norm_num) b77
lemma b216 : ∀ k : ℕ, g^[k] 216 ≤ 740 := up 216 280 g216 (by norm_num) b280
lemma b46 : ∀ k : ℕ, g^[k] 46 ≤ 740 := up 46 60 g46 (by norm_num) b60
lemma b80 : ∀ k : ℕ, g^[k] 80 ≤ 740 := up 80 128 g80 (by norm_num) b128
lemma b162 : ∀ k : ℕ, g^[k] 162 ≤ 740 := up 162 216 g162 (by norm_num) b216
lemma b74 : ∀ k : ℕ, g^[k] 74 ≤ 740 := up 74 80 g74 (by norm_num) b80
lemma b99 : ∀ k : ℕ, g^[k] 99 ≤ 740 := up 99 162 g99 (by norm_num) b162
lemma b108 : ∀ k : ℕ, g^[k] 108 ≤ 740 := up 108 80 g108 (by norm_num) b80
lemma b92 : ∀ k : ℕ, g^[k] 92 ≤ 740 := up 92 99 g92 (by norm_num) b99
lemma b93 : ∀ k : ℕ, g^[k] 93 ≤ 740 := up 93 108 g93 (by norm_num) b108
lemma b153 : ∀ k : ℕ, g^[k] 153 ≤ 740 := up 153 108 g153 (by norm_num) b108
lemma b98 : ∀ k : ℕ, g^[k] 98 ≤ 740 := up 98 153 g98 (by norm_num) b153
lemma b63 : ∀ k : ℕ, g^[k] 63 ≤ 740 := up 63 98 g63 (by norm_num) b98
lemma b58 : ∀ k : ℕ, g^[k] 58 ≤ 740 := up 58 63 g58 (by norm_num) b63
lemma b88 : ∀ k : ℕ, g^[k] 88 ≤ 740 := up 88 63 g88 (by norm_num) b63
lemma b75 : ∀ k : ℕ, g^[k] 75 ≤ 740 := up 75 88 g75 (by norm_num) b88

theorem H1 : OMA.R_oeis_a219303_R1.H1 := by
  intro n hn
  interval_cases n
  · exact ⟨740, b0⟩
  · exact ⟨740, b1⟩
  · exact ⟨740, b2⟩
  · exact ⟨740, b3⟩
  · exact ⟨740, b4⟩
  · exact ⟨740, b5⟩
  · exact ⟨740, b6⟩
  · exact ⟨740, b7⟩
  · exact ⟨740, b8⟩
  · exact ⟨740, b9⟩
  · exact ⟨740, b10⟩
  · exact ⟨740, b11⟩
  · exact ⟨740, b12⟩
  · exact ⟨740, b13⟩
  · exact ⟨740, b14⟩
  · exact ⟨740, b15⟩
  · exact ⟨740, b16⟩
  · exact ⟨740, b17⟩
  · exact ⟨740, b18⟩
  · exact ⟨740, b19⟩
  · exact ⟨740, b20⟩
  · exact ⟨740, b21⟩
  · exact ⟨740, b22⟩
  · exact ⟨740, b23⟩
  · exact ⟨740, b24⟩
  · exact ⟨740, b25⟩
  · exact ⟨740, b26⟩
  · exact ⟨740, b27⟩
  · exact ⟨740, b28⟩
  · exact ⟨740, b29⟩
  · exact ⟨740, b30⟩
  · exact ⟨740, b31⟩
  · exact ⟨740, b32⟩
  · exact ⟨740, b33⟩
  · exact ⟨740, b34⟩
  · exact ⟨740, b35⟩
  · exact ⟨740, b36⟩
  · exact ⟨740, b37⟩
  · exact ⟨740, b38⟩
  · exact ⟨740, b39⟩
  · exact ⟨740, b40⟩
  · exact ⟨740, b41⟩
  · exact ⟨740, b42⟩
  · exact ⟨740, b43⟩
  · exact ⟨740, b44⟩
  · exact ⟨740, b45⟩
  · exact ⟨740, b46⟩
  · exact ⟨740, b47⟩
  · exact ⟨740, b48⟩
  · exact ⟨740, b49⟩
  · exact ⟨740, b50⟩
  · exact ⟨740, b51⟩
  · exact ⟨740, b52⟩
  · exact ⟨740, b53⟩
  · exact ⟨740, b54⟩
  · exact ⟨740, b55⟩
  · exact ⟨740, b56⟩
  · exact ⟨740, b57⟩
  · exact ⟨740, b58⟩
  · exact ⟨740, b59⟩
  · exact ⟨740, b60⟩
  · exact ⟨740, b61⟩
  · exact ⟨740, b62⟩
  · exact ⟨740, b63⟩
  · exact ⟨740, b64⟩
  · exact ⟨740, b65⟩
  · exact ⟨740, b66⟩
  · exact ⟨740, b67⟩
  · exact ⟨740, b68⟩
  · exact ⟨740, b69⟩
  · exact ⟨740, b70⟩
  · exact ⟨740, b71⟩
  · exact ⟨740, b72⟩
  · exact ⟨740, b73⟩
  · exact ⟨740, b74⟩
  · exact ⟨740, b75⟩
  · exact ⟨740, b76⟩
  · exact ⟨740, b77⟩
  · exact ⟨740, b78⟩
  · exact ⟨740, b79⟩
  · exact ⟨740, b80⟩
  · exact ⟨740, b81⟩
  · exact ⟨740, b82⟩
  · exact ⟨740, b83⟩
  · exact ⟨740, b84⟩
  · exact ⟨740, b85⟩
  · exact ⟨740, b86⟩
  · exact ⟨740, b87⟩
  · exact ⟨740, b88⟩
  · exact ⟨740, b89⟩
  · exact ⟨740, b90⟩
  · exact ⟨740, b91⟩
  · exact ⟨740, b92⟩
  · exact ⟨740, b93⟩
  · exact ⟨740, b94⟩
  · exact ⟨740, b95⟩
  · exact ⟨740, b96⟩
  · exact ⟨740, b97⟩
  · exact ⟨740, b98⟩
  · exact ⟨740, b99⟩
  · exact ⟨740, b100⟩

end LB5a219303

theorem OMA.solution : OMA.R_oeis_a219303_R1.H1 := LB5a219303.H1
