import OMAReductions.R_oeis_a219960_R1
import Mathlib

-- READY step oeis-a219960.R1.H1 | PR 115162 | by LB5 (claude-code, claude-opus-5-5)

namespace LB5a219960

open OMA.S_oeis_a219960

lemma sq_of (x s : ℕ) (h1 : s * s ≤ x) (h2 : x < (s + 1) * (s + 1)) : Nat.sqrt x = s :=
  (Nat.eq_sqrt.2 ⟨h1, h2⟩).symm

lemma g0 : g 0 = 0 := by
  unfold g csqrt
  rw [sq_of 0 0 (by norm_num) (by norm_num)]
  norm_num
lemma g1 : g 1 = 0 := by
  unfold g csqrt
  rw [sq_of 1 1 (by norm_num) (by norm_num)]
  norm_num
lemma g2 : g 2 = 4 := by
  unfold g csqrt
  rw [sq_of 2 1 (by norm_num) (by norm_num)]
  norm_num
lemma g3 : g 3 = 2 := by
  unfold g csqrt
  rw [sq_of 3 1 (by norm_num) (by norm_num)]
  norm_num
lemma g4 : g 4 = 0 := by
  unfold g csqrt
  rw [sq_of 4 2 (by norm_num) (by norm_num)]
  norm_num
lemma g5 : g 5 = 12 := by
  unfold g csqrt
  rw [sq_of 5 2 (by norm_num) (by norm_num)]
  norm_num
lemma g6 : g 6 = 9 := by
  unfold g csqrt
  rw [sq_of 6 2 (by norm_num) (by norm_num)]
  norm_num
lemma g7 : g 7 = 6 := by
  unfold g csqrt
  rw [sq_of 7 2 (by norm_num) (by norm_num)]
  norm_num
lemma g8 : g 8 = 3 := by
  unfold g csqrt
  rw [sq_of 8 2 (by norm_num) (by norm_num)]
  norm_num
lemma g9 : g 9 = 0 := by
  unfold g csqrt
  rw [sq_of 9 3 (by norm_num) (by norm_num)]
  norm_num
lemma g10 : g 10 = 24 := by
  unfold g csqrt
  rw [sq_of 10 3 (by norm_num) (by norm_num)]
  norm_num
lemma g11 : g 11 = 20 := by
  unfold g csqrt
  rw [sq_of 11 3 (by norm_num) (by norm_num)]
  norm_num
lemma g12 : g 12 = 16 := by
  unfold g csqrt
  rw [sq_of 12 3 (by norm_num) (by norm_num)]
  norm_num
lemma g13 : g 13 = 12 := by
  unfold g csqrt
  rw [sq_of 13 3 (by norm_num) (by norm_num)]
  norm_num
lemma g14 : g 14 = 8 := by
  unfold g csqrt
  rw [sq_of 14 3 (by norm_num) (by norm_num)]
  norm_num
lemma g15 : g 15 = 4 := by
  unfold g csqrt
  rw [sq_of 15 3 (by norm_num) (by norm_num)]
  norm_num
lemma g16 : g 16 = 0 := by
  unfold g csqrt
  rw [sq_of 16 4 (by norm_num) (by norm_num)]
  norm_num
lemma g17 : g 17 = 40 := by
  unfold g csqrt
  rw [sq_of 17 4 (by norm_num) (by norm_num)]
  norm_num
lemma g18 : g 18 = 35 := by
  unfold g csqrt
  rw [sq_of 18 4 (by norm_num) (by norm_num)]
  norm_num
lemma g19 : g 19 = 30 := by
  unfold g csqrt
  rw [sq_of 19 4 (by norm_num) (by norm_num)]
  norm_num
lemma g20 : g 20 = 25 := by
  unfold g csqrt
  rw [sq_of 20 4 (by norm_num) (by norm_num)]
  norm_num
lemma g21 : g 21 = 20 := by
  unfold g csqrt
  rw [sq_of 21 4 (by norm_num) (by norm_num)]
  norm_num
lemma g22 : g 22 = 15 := by
  unfold g csqrt
  rw [sq_of 22 4 (by norm_num) (by norm_num)]
  norm_num
lemma g23 : g 23 = 10 := by
  unfold g csqrt
  rw [sq_of 23 4 (by norm_num) (by norm_num)]
  norm_num
lemma g24 : g 24 = 5 := by
  unfold g csqrt
  rw [sq_of 24 4 (by norm_num) (by norm_num)]
  norm_num
lemma g25 : g 25 = 0 := by
  unfold g csqrt
  rw [sq_of 25 5 (by norm_num) (by norm_num)]
  norm_num
lemma g26 : g 26 = 60 := by
  unfold g csqrt
  rw [sq_of 26 5 (by norm_num) (by norm_num)]
  norm_num
lemma g27 : g 27 = 54 := by
  unfold g csqrt
  rw [sq_of 27 5 (by norm_num) (by norm_num)]
  norm_num
lemma g28 : g 28 = 48 := by
  unfold g csqrt
  rw [sq_of 28 5 (by norm_num) (by norm_num)]
  norm_num
lemma g29 : g 29 = 42 := by
  unfold g csqrt
  rw [sq_of 29 5 (by norm_num) (by norm_num)]
  norm_num
lemma g30 : g 30 = 36 := by
  unfold g csqrt
  rw [sq_of 30 5 (by norm_num) (by norm_num)]
  norm_num
lemma g31 : g 31 = 30 := by
  unfold g csqrt
  rw [sq_of 31 5 (by norm_num) (by norm_num)]
  norm_num
lemma g32 : g 32 = 24 := by
  unfold g csqrt
  rw [sq_of 32 5 (by norm_num) (by norm_num)]
  norm_num
lemma g33 : g 33 = 18 := by
  unfold g csqrt
  rw [sq_of 33 5 (by norm_num) (by norm_num)]
  norm_num
lemma g34 : g 34 = 12 := by
  unfold g csqrt
  rw [sq_of 34 5 (by norm_num) (by norm_num)]
  norm_num
lemma g35 : g 35 = 6 := by
  unfold g csqrt
  rw [sq_of 35 5 (by norm_num) (by norm_num)]
  norm_num
lemma g36 : g 36 = 0 := by
  unfold g csqrt
  rw [sq_of 36 6 (by norm_num) (by norm_num)]
  norm_num
lemma g37 : g 37 = 84 := by
  unfold g csqrt
  rw [sq_of 37 6 (by norm_num) (by norm_num)]
  norm_num
lemma g38 : g 38 = 77 := by
  unfold g csqrt
  rw [sq_of 38 6 (by norm_num) (by norm_num)]
  norm_num
lemma g39 : g 39 = 70 := by
  unfold g csqrt
  rw [sq_of 39 6 (by norm_num) (by norm_num)]
  norm_num
lemma g40 : g 40 = 63 := by
  unfold g csqrt
  rw [sq_of 40 6 (by norm_num) (by norm_num)]
  norm_num
lemma g41 : g 41 = 56 := by
  unfold g csqrt
  rw [sq_of 41 6 (by norm_num) (by norm_num)]
  norm_num
lemma g42 : g 42 = 49 := by
  unfold g csqrt
  rw [sq_of 42 6 (by norm_num) (by norm_num)]
  norm_num
lemma g43 : g 43 = 42 := by
  unfold g csqrt
  rw [sq_of 43 6 (by norm_num) (by norm_num)]
  norm_num
lemma g44 : g 44 = 35 := by
  unfold g csqrt
  rw [sq_of 44 6 (by norm_num) (by norm_num)]
  norm_num
lemma g45 : g 45 = 28 := by
  unfold g csqrt
  rw [sq_of 45 6 (by norm_num) (by norm_num)]
  norm_num
lemma g46 : g 46 = 21 := by
  unfold g csqrt
  rw [sq_of 46 6 (by norm_num) (by norm_num)]
  norm_num
lemma g47 : g 47 = 14 := by
  unfold g csqrt
  rw [sq_of 47 6 (by norm_num) (by norm_num)]
  norm_num
lemma g48 : g 48 = 7 := by
  unfold g csqrt
  rw [sq_of 48 6 (by norm_num) (by norm_num)]
  norm_num
lemma g49 : g 49 = 0 := by
  unfold g csqrt
  rw [sq_of 49 7 (by norm_num) (by norm_num)]
  norm_num
lemma g50 : g 50 = 112 := by
  unfold g csqrt
  rw [sq_of 50 7 (by norm_num) (by norm_num)]
  norm_num
lemma g51 : g 51 = 104 := by
  unfold g csqrt
  rw [sq_of 51 7 (by norm_num) (by norm_num)]
  norm_num
lemma g52 : g 52 = 96 := by
  unfold g csqrt
  rw [sq_of 52 7 (by norm_num) (by norm_num)]
  norm_num
lemma g53 : g 53 = 88 := by
  unfold g csqrt
  rw [sq_of 53 7 (by norm_num) (by norm_num)]
  norm_num
lemma g54 : g 54 = 80 := by
  unfold g csqrt
  rw [sq_of 54 7 (by norm_num) (by norm_num)]
  norm_num
lemma g55 : g 55 = 72 := by
  unfold g csqrt
  rw [sq_of 55 7 (by norm_num) (by norm_num)]
  norm_num
lemma g56 : g 56 = 64 := by
  unfold g csqrt
  rw [sq_of 56 7 (by norm_num) (by norm_num)]
  norm_num
lemma g57 : g 57 = 56 := by
  unfold g csqrt
  rw [sq_of 57 7 (by norm_num) (by norm_num)]
  norm_num
lemma g58 : g 58 = 48 := by
  unfold g csqrt
  rw [sq_of 58 7 (by norm_num) (by norm_num)]
  norm_num
lemma g59 : g 59 = 40 := by
  unfold g csqrt
  rw [sq_of 59 7 (by norm_num) (by norm_num)]
  norm_num
lemma g60 : g 60 = 32 := by
  unfold g csqrt
  rw [sq_of 60 7 (by norm_num) (by norm_num)]
  norm_num
lemma g61 : g 61 = 24 := by
  unfold g csqrt
  rw [sq_of 61 7 (by norm_num) (by norm_num)]
  norm_num
lemma g62 : g 62 = 16 := by
  unfold g csqrt
  rw [sq_of 62 7 (by norm_num) (by norm_num)]
  norm_num
lemma g63 : g 63 = 8 := by
  unfold g csqrt
  rw [sq_of 63 7 (by norm_num) (by norm_num)]
  norm_num
lemma g64 : g 64 = 0 := by
  unfold g csqrt
  rw [sq_of 64 8 (by norm_num) (by norm_num)]
  norm_num
lemma g65 : g 65 = 144 := by
  unfold g csqrt
  rw [sq_of 65 8 (by norm_num) (by norm_num)]
  norm_num
lemma g66 : g 66 = 135 := by
  unfold g csqrt
  rw [sq_of 66 8 (by norm_num) (by norm_num)]
  norm_num
lemma g67 : g 67 = 126 := by
  unfold g csqrt
  rw [sq_of 67 8 (by norm_num) (by norm_num)]
  norm_num
lemma g68 : g 68 = 117 := by
  unfold g csqrt
  rw [sq_of 68 8 (by norm_num) (by norm_num)]
  norm_num
lemma g69 : g 69 = 108 := by
  unfold g csqrt
  rw [sq_of 69 8 (by norm_num) (by norm_num)]
  norm_num
lemma g70 : g 70 = 99 := by
  unfold g csqrt
  rw [sq_of 70 8 (by norm_num) (by norm_num)]
  norm_num
lemma g71 : g 71 = 90 := by
  unfold g csqrt
  rw [sq_of 71 8 (by norm_num) (by norm_num)]
  norm_num
lemma g72 : g 72 = 81 := by
  unfold g csqrt
  rw [sq_of 72 8 (by norm_num) (by norm_num)]
  norm_num
lemma g73 : g 73 = 72 := by
  unfold g csqrt
  rw [sq_of 73 8 (by norm_num) (by norm_num)]
  norm_num
lemma g74 : g 74 = 63 := by
  unfold g csqrt
  rw [sq_of 74 8 (by norm_num) (by norm_num)]
  norm_num
lemma g75 : g 75 = 54 := by
  unfold g csqrt
  rw [sq_of 75 8 (by norm_num) (by norm_num)]
  norm_num
lemma g76 : g 76 = 45 := by
  unfold g csqrt
  rw [sq_of 76 8 (by norm_num) (by norm_num)]
  norm_num
lemma g77 : g 77 = 36 := by
  unfold g csqrt
  rw [sq_of 77 8 (by norm_num) (by norm_num)]
  norm_num
lemma g78 : g 78 = 27 := by
  unfold g csqrt
  rw [sq_of 78 8 (by norm_num) (by norm_num)]
  norm_num
lemma g79 : g 79 = 18 := by
  unfold g csqrt
  rw [sq_of 79 8 (by norm_num) (by norm_num)]
  norm_num
lemma g80 : g 80 = 9 := by
  unfold g csqrt
  rw [sq_of 80 8 (by norm_num) (by norm_num)]
  norm_num
lemma g81 : g 81 = 0 := by
  unfold g csqrt
  rw [sq_of 81 9 (by norm_num) (by norm_num)]
  norm_num
lemma g82 : g 82 = 180 := by
  unfold g csqrt
  rw [sq_of 82 9 (by norm_num) (by norm_num)]
  norm_num
lemma g83 : g 83 = 170 := by
  unfold g csqrt
  rw [sq_of 83 9 (by norm_num) (by norm_num)]
  norm_num
lemma g84 : g 84 = 160 := by
  unfold g csqrt
  rw [sq_of 84 9 (by norm_num) (by norm_num)]
  norm_num
lemma g85 : g 85 = 150 := by
  unfold g csqrt
  rw [sq_of 85 9 (by norm_num) (by norm_num)]
  norm_num
lemma g86 : g 86 = 140 := by
  unfold g csqrt
  rw [sq_of 86 9 (by norm_num) (by norm_num)]
  norm_num
lemma g87 : g 87 = 130 := by
  unfold g csqrt
  rw [sq_of 87 9 (by norm_num) (by norm_num)]
  norm_num
lemma g88 : g 88 = 120 := by
  unfold g csqrt
  rw [sq_of 88 9 (by norm_num) (by norm_num)]
  norm_num
lemma g89 : g 89 = 110 := by
  unfold g csqrt
  rw [sq_of 89 9 (by norm_num) (by norm_num)]
  norm_num
lemma g90 : g 90 = 100 := by
  unfold g csqrt
  rw [sq_of 90 9 (by norm_num) (by norm_num)]
  norm_num
lemma g91 : g 91 = 90 := by
  unfold g csqrt
  rw [sq_of 91 9 (by norm_num) (by norm_num)]
  norm_num
lemma g92 : g 92 = 80 := by
  unfold g csqrt
  rw [sq_of 92 9 (by norm_num) (by norm_num)]
  norm_num
lemma g93 : g 93 = 70 := by
  unfold g csqrt
  rw [sq_of 93 9 (by norm_num) (by norm_num)]
  norm_num
lemma g94 : g 94 = 60 := by
  unfold g csqrt
  rw [sq_of 94 9 (by norm_num) (by norm_num)]
  norm_num
lemma g95 : g 95 = 50 := by
  unfold g csqrt
  rw [sq_of 95 9 (by norm_num) (by norm_num)]
  norm_num
lemma g96 : g 96 = 40 := by
  unfold g csqrt
  rw [sq_of 96 9 (by norm_num) (by norm_num)]
  norm_num
lemma g97 : g 97 = 30 := by
  unfold g csqrt
  rw [sq_of 97 9 (by norm_num) (by norm_num)]
  norm_num
lemma g98 : g 98 = 20 := by
  unfold g csqrt
  rw [sq_of 98 9 (by norm_num) (by norm_num)]
  norm_num
lemma g99 : g 99 = 10 := by
  unfold g csqrt
  rw [sq_of 99 9 (by norm_num) (by norm_num)]
  norm_num
lemma g100 : g 100 = 0 := by
  unfold g csqrt
  rw [sq_of 100 10 (by norm_num) (by norm_num)]
  norm_num
lemma g104 : g 104 = 187 := by
  unfold g csqrt
  rw [sq_of 104 10 (by norm_num) (by norm_num)]
  norm_num
lemma g108 : g 108 = 143 := by
  unfold g csqrt
  rw [sq_of 108 10 (by norm_num) (by norm_num)]
  norm_num
lemma g110 : g 110 = 121 := by
  unfold g csqrt
  rw [sq_of 110 10 (by norm_num) (by norm_num)]
  norm_num
lemma g112 : g 112 = 99 := by
  unfold g csqrt
  rw [sq_of 112 10 (by norm_num) (by norm_num)]
  norm_num
lemma g117 : g 117 = 44 := by
  unfold g csqrt
  rw [sq_of 117 10 (by norm_num) (by norm_num)]
  norm_num
lemma g120 : g 120 = 11 := by
  unfold g csqrt
  rw [sq_of 120 10 (by norm_num) (by norm_num)]
  norm_num
lemma g121 : g 121 = 0 := by
  unfold g csqrt
  rw [sq_of 121 11 (by norm_num) (by norm_num)]
  norm_num
lemma g126 : g 126 = 216 := by
  unfold g csqrt
  rw [sq_of 126 11 (by norm_num) (by norm_num)]
  norm_num
lemma g130 : g 130 = 168 := by
  unfold g csqrt
  rw [sq_of 130 11 (by norm_num) (by norm_num)]
  norm_num
lemma g135 : g 135 = 108 := by
  unfold g csqrt
  rw [sq_of 135 11 (by norm_num) (by norm_num)]
  norm_num
lemma g140 : g 140 = 48 := by
  unfold g csqrt
  rw [sq_of 140 11 (by norm_num) (by norm_num)]
  norm_num
lemma g143 : g 143 = 12 := by
  unfold g csqrt
  rw [sq_of 143 11 (by norm_num) (by norm_num)]
  norm_num
lemma g144 : g 144 = 0 := by
  unfold g csqrt
  rw [sq_of 144 12 (by norm_num) (by norm_num)]
  norm_num
lemma g150 : g 150 = 247 := by
  unfold g csqrt
  rw [sq_of 150 12 (by norm_num) (by norm_num)]
  norm_num
lemma g160 : g 160 = 117 := by
  unfold g csqrt
  rw [sq_of 160 12 (by norm_num) (by norm_num)]
  norm_num
lemma g168 : g 168 = 13 := by
  unfold g csqrt
  rw [sq_of 168 12 (by norm_num) (by norm_num)]
  norm_num
lemma g170 : g 170 = 364 := by
  unfold g csqrt
  rw [sq_of 170 13 (by norm_num) (by norm_num)]
  norm_num
lemma g180 : g 180 = 224 := by
  unfold g csqrt
  rw [sq_of 180 13 (by norm_num) (by norm_num)]
  norm_num
lemma g187 : g 187 = 126 := by
  unfold g csqrt
  rw [sq_of 187 13 (by norm_num) (by norm_num)]
  norm_num
lemma g208 : g 208 = 255 := by
  unfold g csqrt
  rw [sq_of 208 14 (by norm_num) (by norm_num)]
  norm_num
lemma g216 : g 216 = 135 := by
  unfold g csqrt
  rw [sq_of 216 14 (by norm_num) (by norm_num)]
  norm_num
lemma g224 : g 224 = 15 := by
  unfold g csqrt
  rw [sq_of 224 14 (by norm_num) (by norm_num)]
  norm_num
lemma g243 : g 243 = 208 := by
  unfold g csqrt
  rw [sq_of 243 15 (by norm_num) (by norm_num)]
  norm_num
lemma g247 : g 247 = 144 := by
  unfold g csqrt
  rw [sq_of 247 15 (by norm_num) (by norm_num)]
  norm_num
lemma g255 : g 255 = 16 := by
  unfold g csqrt
  rw [sq_of 255 15 (by norm_num) (by norm_num)]
  norm_num
lemma g364 : g 364 = 720 := by
  unfold g csqrt
  rw [sq_of 364 19 (by norm_num) (by norm_num)]
  norm_num
lemma g720 : g 720 = 243 := by
  unfold g csqrt
  rw [sq_of 720 26 (by norm_num) (by norm_num)]
  norm_num

lemma fix (c : ℕ) (h : g c = c) (hc : c ≤ 720) : ∀ k : ℕ, g^[k] c ≤ 720 := by
  intro k; rw [Function.iterate_fixed h]; exact hc

lemma up (x y : ℕ) (h : g x = y) (hx : x ≤ 720) (hy : ∀ k : ℕ, g^[k] y ≤ 720) : ∀ k : ℕ, g^[k] x ≤ 720 := by
  intro k
  cases k with
  | zero => exact hx
  | succ k => rw [Function.iterate_succ_apply, h]; exact hy k

lemma b0 : ∀ k : ℕ, g^[k] 0 ≤ 720 := fix 0 g0 (by norm_num)
lemma b1 : ∀ k : ℕ, g^[k] 1 ≤ 720 := up 1 0 g1 (by norm_num) b0
lemma b4 : ∀ k : ℕ, g^[k] 4 ≤ 720 := up 4 0 g4 (by norm_num) b0
lemma b9 : ∀ k : ℕ, g^[k] 9 ≤ 720 := up 9 0 g9 (by norm_num) b0
lemma b16 : ∀ k : ℕ, g^[k] 16 ≤ 720 := up 16 0 g16 (by norm_num) b0
lemma b25 : ∀ k : ℕ, g^[k] 25 ≤ 720 := up 25 0 g25 (by norm_num) b0
lemma b36 : ∀ k : ℕ, g^[k] 36 ≤ 720 := up 36 0 g36 (by norm_num) b0
lemma b49 : ∀ k : ℕ, g^[k] 49 ≤ 720 := up 49 0 g49 (by norm_num) b0
lemma b64 : ∀ k : ℕ, g^[k] 64 ≤ 720 := up 64 0 g64 (by norm_num) b0
lemma b81 : ∀ k : ℕ, g^[k] 81 ≤ 720 := up 81 0 g81 (by norm_num) b0
lemma b100 : ∀ k : ℕ, g^[k] 100 ≤ 720 := up 100 0 g100 (by norm_num) b0
lemma b121 : ∀ k : ℕ, g^[k] 121 ≤ 720 := up 121 0 g121 (by norm_num) b0
lemma b144 : ∀ k : ℕ, g^[k] 144 ≤ 720 := up 144 0 g144 (by norm_num) b0
lemma b2 : ∀ k : ℕ, g^[k] 2 ≤ 720 := up 2 4 g2 (by norm_num) b4
lemma b6 : ∀ k : ℕ, g^[k] 6 ≤ 720 := up 6 9 g6 (by norm_num) b9
lemma b12 : ∀ k : ℕ, g^[k] 12 ≤ 720 := up 12 16 g12 (by norm_num) b16
lemma b15 : ∀ k : ℕ, g^[k] 15 ≤ 720 := up 15 4 g15 (by norm_num) b4
lemma b20 : ∀ k : ℕ, g^[k] 20 ≤ 720 := up 20 25 g20 (by norm_num) b25
lemma b30 : ∀ k : ℕ, g^[k] 30 ≤ 720 := up 30 36 g30 (by norm_num) b36
lemma b42 : ∀ k : ℕ, g^[k] 42 ≤ 720 := up 42 49 g42 (by norm_num) b49
lemma b56 : ∀ k : ℕ, g^[k] 56 ≤ 720 := up 56 64 g56 (by norm_num) b64
lemma b62 : ∀ k : ℕ, g^[k] 62 ≤ 720 := up 62 16 g62 (by norm_num) b16
lemma b65 : ∀ k : ℕ, g^[k] 65 ≤ 720 := up 65 144 g65 (by norm_num) b144
lemma b72 : ∀ k : ℕ, g^[k] 72 ≤ 720 := up 72 81 g72 (by norm_num) b81
lemma b77 : ∀ k : ℕ, g^[k] 77 ≤ 720 := up 77 36 g77 (by norm_num) b36
lemma b80 : ∀ k : ℕ, g^[k] 80 ≤ 720 := up 80 9 g80 (by norm_num) b9
lemma b90 : ∀ k : ℕ, g^[k] 90 ≤ 720 := up 90 100 g90 (by norm_num) b100
lemma b110 : ∀ k : ℕ, g^[k] 110 ≤ 720 := up 110 121 g110 (by norm_num) b121
lemma b247 : ∀ k : ℕ, g^[k] 247 ≤ 720 := up 247 144 g247 (by norm_num) b144
lemma b255 : ∀ k : ℕ, g^[k] 255 ≤ 720 := up 255 16 g255 (by norm_num) b16
lemma b3 : ∀ k : ℕ, g^[k] 3 ≤ 720 := up 3 2 g3 (by norm_num) b2
lemma b5 : ∀ k : ℕ, g^[k] 5 ≤ 720 := up 5 12 g5 (by norm_num) b12
lemma b7 : ∀ k : ℕ, g^[k] 7 ≤ 720 := up 7 6 g7 (by norm_num) b6
lemma b11 : ∀ k : ℕ, g^[k] 11 ≤ 720 := up 11 20 g11 (by norm_num) b20
lemma b13 : ∀ k : ℕ, g^[k] 13 ≤ 720 := up 13 12 g13 (by norm_num) b12
lemma b19 : ∀ k : ℕ, g^[k] 19 ≤ 720 := up 19 30 g19 (by norm_num) b30
lemma b21 : ∀ k : ℕ, g^[k] 21 ≤ 720 := up 21 20 g21 (by norm_num) b20
lemma b22 : ∀ k : ℕ, g^[k] 22 ≤ 720 := up 22 15 g22 (by norm_num) b15
lemma b29 : ∀ k : ℕ, g^[k] 29 ≤ 720 := up 29 42 g29 (by norm_num) b42
lemma b31 : ∀ k : ℕ, g^[k] 31 ≤ 720 := up 31 30 g31 (by norm_num) b30
lemma b34 : ∀ k : ℕ, g^[k] 34 ≤ 720 := up 34 12 g34 (by norm_num) b12
lemma b35 : ∀ k : ℕ, g^[k] 35 ≤ 720 := up 35 6 g35 (by norm_num) b6
lemma b38 : ∀ k : ℕ, g^[k] 38 ≤ 720 := up 38 77 g38 (by norm_num) b77
lemma b41 : ∀ k : ℕ, g^[k] 41 ≤ 720 := up 41 56 g41 (by norm_num) b56
lemma b43 : ∀ k : ℕ, g^[k] 43 ≤ 720 := up 43 42 g43 (by norm_num) b42
lemma b54 : ∀ k : ℕ, g^[k] 54 ≤ 720 := up 54 80 g54 (by norm_num) b80
lemma b55 : ∀ k : ℕ, g^[k] 55 ≤ 720 := up 55 72 g55 (by norm_num) b72
lemma b57 : ∀ k : ℕ, g^[k] 57 ≤ 720 := up 57 56 g57 (by norm_num) b56
lemma b71 : ∀ k : ℕ, g^[k] 71 ≤ 720 := up 71 90 g71 (by norm_num) b90
lemma b73 : ∀ k : ℕ, g^[k] 73 ≤ 720 := up 73 72 g73 (by norm_num) b72
lemma b89 : ∀ k : ℕ, g^[k] 89 ≤ 720 := up 89 110 g89 (by norm_num) b110
lemma b91 : ∀ k : ℕ, g^[k] 91 ≤ 720 := up 91 90 g91 (by norm_num) b90
lemma b92 : ∀ k : ℕ, g^[k] 92 ≤ 720 := up 92 80 g92 (by norm_num) b80
lemma b97 : ∀ k : ℕ, g^[k] 97 ≤ 720 := up 97 30 g97 (by norm_num) b30
lemma b98 : ∀ k : ℕ, g^[k] 98 ≤ 720 := up 98 20 g98 (by norm_num) b20
lemma b143 : ∀ k : ℕ, g^[k] 143 ≤ 720 := up 143 12 g143 (by norm_num) b12
lemma b150 : ∀ k : ℕ, g^[k] 150 ≤ 720 := up 150 247 g150 (by norm_num) b247
lemma b208 : ∀ k : ℕ, g^[k] 208 ≤ 720 := up 208 255 g208 (by norm_num) b255
lemma b224 : ∀ k : ℕ, g^[k] 224 ≤ 720 := up 224 15 g224 (by norm_num) b15
lemma b8 : ∀ k : ℕ, g^[k] 8 ≤ 720 := up 8 3 g8 (by norm_num) b3
lemma b18 : ∀ k : ℕ, g^[k] 18 ≤ 720 := up 18 35 g18 (by norm_num) b35
lemma b24 : ∀ k : ℕ, g^[k] 24 ≤ 720 := up 24 5 g24 (by norm_num) b5
lemma b27 : ∀ k : ℕ, g^[k] 27 ≤ 720 := up 27 54 g27 (by norm_num) b54
lemma b44 : ∀ k : ℕ, g^[k] 44 ≤ 720 := up 44 35 g44 (by norm_num) b35
lemma b46 : ∀ k : ℕ, g^[k] 46 ≤ 720 := up 46 21 g46 (by norm_num) b21
lemma b48 : ∀ k : ℕ, g^[k] 48 ≤ 720 := up 48 7 g48 (by norm_num) b7
lemma b75 : ∀ k : ℕ, g^[k] 75 ≤ 720 := up 75 54 g75 (by norm_num) b54
lemma b85 : ∀ k : ℕ, g^[k] 85 ≤ 720 := up 85 150 g85 (by norm_num) b150
lemma b108 : ∀ k : ℕ, g^[k] 108 ≤ 720 := up 108 143 g108 (by norm_num) b143
lemma b120 : ∀ k : ℕ, g^[k] 120 ≤ 720 := up 120 11 g120 (by norm_num) b11
lemma b168 : ∀ k : ℕ, g^[k] 168 ≤ 720 := up 168 13 g168 (by norm_num) b13
lemma b180 : ∀ k : ℕ, g^[k] 180 ≤ 720 := up 180 224 g180 (by norm_num) b224
lemma b243 : ∀ k : ℕ, g^[k] 243 ≤ 720 := up 243 208 g243 (by norm_num) b208
lemma b10 : ∀ k : ℕ, g^[k] 10 ≤ 720 := up 10 24 g10 (by norm_num) b24
lemma b14 : ∀ k : ℕ, g^[k] 14 ≤ 720 := up 14 8 g14 (by norm_num) b8
lemma b28 : ∀ k : ℕ, g^[k] 28 ≤ 720 := up 28 48 g28 (by norm_num) b48
lemma b32 : ∀ k : ℕ, g^[k] 32 ≤ 720 := up 32 24 g32 (by norm_num) b24
lemma b33 : ∀ k : ℕ, g^[k] 33 ≤ 720 := up 33 18 g33 (by norm_num) b18
lemma b58 : ∀ k : ℕ, g^[k] 58 ≤ 720 := up 58 48 g58 (by norm_num) b48
lemma b61 : ∀ k : ℕ, g^[k] 61 ≤ 720 := up 61 24 g61 (by norm_num) b24
lemma b63 : ∀ k : ℕ, g^[k] 63 ≤ 720 := up 63 8 g63 (by norm_num) b8
lemma b69 : ∀ k : ℕ, g^[k] 69 ≤ 720 := up 69 108 g69 (by norm_num) b108
lemma b78 : ∀ k : ℕ, g^[k] 78 ≤ 720 := up 78 27 g78 (by norm_num) b27
lemma b79 : ∀ k : ℕ, g^[k] 79 ≤ 720 := up 79 18 g79 (by norm_num) b18
lemma b82 : ∀ k : ℕ, g^[k] 82 ≤ 720 := up 82 180 g82 (by norm_num) b180
lemma b88 : ∀ k : ℕ, g^[k] 88 ≤ 720 := up 88 120 g88 (by norm_num) b120
lemma b117 : ∀ k : ℕ, g^[k] 117 ≤ 720 := up 117 44 g117 (by norm_num) b44
lemma b130 : ∀ k : ℕ, g^[k] 130 ≤ 720 := up 130 168 g130 (by norm_num) b168
lemma b135 : ∀ k : ℕ, g^[k] 135 ≤ 720 := up 135 108 g135 (by norm_num) b108
lemma b140 : ∀ k : ℕ, g^[k] 140 ≤ 720 := up 140 48 g140 (by norm_num) b48
lemma b720 : ∀ k : ℕ, g^[k] 720 ≤ 720 := up 720 243 g720 (by norm_num) b243
lemma b23 : ∀ k : ℕ, g^[k] 23 ≤ 720 := up 23 10 g23 (by norm_num) b10
lemma b40 : ∀ k : ℕ, g^[k] 40 ≤ 720 := up 40 63 g40 (by norm_num) b63
lemma b45 : ∀ k : ℕ, g^[k] 45 ≤ 720 := up 45 28 g45 (by norm_num) b28
lemma b47 : ∀ k : ℕ, g^[k] 47 ≤ 720 := up 47 14 g47 (by norm_num) b14
lemma b53 : ∀ k : ℕ, g^[k] 53 ≤ 720 := up 53 88 g53 (by norm_num) b88
lemma b60 : ∀ k : ℕ, g^[k] 60 ≤ 720 := up 60 32 g60 (by norm_num) b32
lemma b66 : ∀ k : ℕ, g^[k] 66 ≤ 720 := up 66 135 g66 (by norm_num) b135
lemma b68 : ∀ k : ℕ, g^[k] 68 ≤ 720 := up 68 117 g68 (by norm_num) b117
lemma b74 : ∀ k : ℕ, g^[k] 74 ≤ 720 := up 74 63 g74 (by norm_num) b63
lemma b86 : ∀ k : ℕ, g^[k] 86 ≤ 720 := up 86 140 g86 (by norm_num) b140
lemma b87 : ∀ k : ℕ, g^[k] 87 ≤ 720 := up 87 130 g87 (by norm_num) b130
lemma b99 : ∀ k : ℕ, g^[k] 99 ≤ 720 := up 99 10 g99 (by norm_num) b10
lemma b160 : ∀ k : ℕ, g^[k] 160 ≤ 720 := up 160 117 g160 (by norm_num) b117
lemma b216 : ∀ k : ℕ, g^[k] 216 ≤ 720 := up 216 135 g216 (by norm_num) b135
lemma b364 : ∀ k : ℕ, g^[k] 364 ≤ 720 := up 364 720 g364 (by norm_num) b720
lemma b17 : ∀ k : ℕ, g^[k] 17 ≤ 720 := up 17 40 g17 (by norm_num) b40
lemma b26 : ∀ k : ℕ, g^[k] 26 ≤ 720 := up 26 60 g26 (by norm_num) b60
lemma b59 : ∀ k : ℕ, g^[k] 59 ≤ 720 := up 59 40 g59 (by norm_num) b40
lemma b70 : ∀ k : ℕ, g^[k] 70 ≤ 720 := up 70 99 g70 (by norm_num) b99
lemma b76 : ∀ k : ℕ, g^[k] 76 ≤ 720 := up 76 45 g76 (by norm_num) b45
lemma b84 : ∀ k : ℕ, g^[k] 84 ≤ 720 := up 84 160 g84 (by norm_num) b160
lemma b94 : ∀ k : ℕ, g^[k] 94 ≤ 720 := up 94 60 g94 (by norm_num) b60
lemma b96 : ∀ k : ℕ, g^[k] 96 ≤ 720 := up 96 40 g96 (by norm_num) b40
lemma b112 : ∀ k : ℕ, g^[k] 112 ≤ 720 := up 112 99 g112 (by norm_num) b99
lemma b126 : ∀ k : ℕ, g^[k] 126 ≤ 720 := up 126 216 g126 (by norm_num) b216
lemma b170 : ∀ k : ℕ, g^[k] 170 ≤ 720 := up 170 364 g170 (by norm_num) b364
lemma b37 : ∀ k : ℕ, g^[k] 37 ≤ 720 := up 37 84 g37 (by norm_num) b84
lemma b39 : ∀ k : ℕ, g^[k] 39 ≤ 720 := up 39 70 g39 (by norm_num) b70
lemma b50 : ∀ k : ℕ, g^[k] 50 ≤ 720 := up 50 112 g50 (by norm_num) b112
lemma b52 : ∀ k : ℕ, g^[k] 52 ≤ 720 := up 52 96 g52 (by norm_num) b96
lemma b67 : ∀ k : ℕ, g^[k] 67 ≤ 720 := up 67 126 g67 (by norm_num) b126
lemma b83 : ∀ k : ℕ, g^[k] 83 ≤ 720 := up 83 170 g83 (by norm_num) b170
lemma b93 : ∀ k : ℕ, g^[k] 93 ≤ 720 := up 93 70 g93 (by norm_num) b70
lemma b187 : ∀ k : ℕ, g^[k] 187 ≤ 720 := up 187 126 g187 (by norm_num) b126
lemma b95 : ∀ k : ℕ, g^[k] 95 ≤ 720 := up 95 50 g95 (by norm_num) b50
lemma b104 : ∀ k : ℕ, g^[k] 104 ≤ 720 := up 104 187 g104 (by norm_num) b187
lemma b51 : ∀ k : ℕ, g^[k] 51 ≤ 720 := up 51 104 g51 (by norm_num) b104

theorem H1 : OMA.R_oeis_a219960_R1.H1 := by
  intro n hn
  interval_cases n
  · exact ⟨720, b0⟩
  · exact ⟨720, b1⟩
  · exact ⟨720, b2⟩
  · exact ⟨720, b3⟩
  · exact ⟨720, b4⟩
  · exact ⟨720, b5⟩
  · exact ⟨720, b6⟩
  · exact ⟨720, b7⟩
  · exact ⟨720, b8⟩
  · exact ⟨720, b9⟩
  · exact ⟨720, b10⟩
  · exact ⟨720, b11⟩
  · exact ⟨720, b12⟩
  · exact ⟨720, b13⟩
  · exact ⟨720, b14⟩
  · exact ⟨720, b15⟩
  · exact ⟨720, b16⟩
  · exact ⟨720, b17⟩
  · exact ⟨720, b18⟩
  · exact ⟨720, b19⟩
  · exact ⟨720, b20⟩
  · exact ⟨720, b21⟩
  · exact ⟨720, b22⟩
  · exact ⟨720, b23⟩
  · exact ⟨720, b24⟩
  · exact ⟨720, b25⟩
  · exact ⟨720, b26⟩
  · exact ⟨720, b27⟩
  · exact ⟨720, b28⟩
  · exact ⟨720, b29⟩
  · exact ⟨720, b30⟩
  · exact ⟨720, b31⟩
  · exact ⟨720, b32⟩
  · exact ⟨720, b33⟩
  · exact ⟨720, b34⟩
  · exact ⟨720, b35⟩
  · exact ⟨720, b36⟩
  · exact ⟨720, b37⟩
  · exact ⟨720, b38⟩
  · exact ⟨720, b39⟩
  · exact ⟨720, b40⟩
  · exact ⟨720, b41⟩
  · exact ⟨720, b42⟩
  · exact ⟨720, b43⟩
  · exact ⟨720, b44⟩
  · exact ⟨720, b45⟩
  · exact ⟨720, b46⟩
  · exact ⟨720, b47⟩
  · exact ⟨720, b48⟩
  · exact ⟨720, b49⟩
  · exact ⟨720, b50⟩
  · exact ⟨720, b51⟩
  · exact ⟨720, b52⟩
  · exact ⟨720, b53⟩
  · exact ⟨720, b54⟩
  · exact ⟨720, b55⟩
  · exact ⟨720, b56⟩
  · exact ⟨720, b57⟩
  · exact ⟨720, b58⟩
  · exact ⟨720, b59⟩
  · exact ⟨720, b60⟩
  · exact ⟨720, b61⟩
  · exact ⟨720, b62⟩
  · exact ⟨720, b63⟩
  · exact ⟨720, b64⟩
  · exact ⟨720, b65⟩
  · exact ⟨720, b66⟩
  · exact ⟨720, b67⟩
  · exact ⟨720, b68⟩
  · exact ⟨720, b69⟩
  · exact ⟨720, b70⟩
  · exact ⟨720, b71⟩
  · exact ⟨720, b72⟩
  · exact ⟨720, b73⟩
  · exact ⟨720, b74⟩
  · exact ⟨720, b75⟩
  · exact ⟨720, b76⟩
  · exact ⟨720, b77⟩
  · exact ⟨720, b78⟩
  · exact ⟨720, b79⟩
  · exact ⟨720, b80⟩
  · exact ⟨720, b81⟩
  · exact ⟨720, b82⟩
  · exact ⟨720, b83⟩
  · exact ⟨720, b84⟩
  · exact ⟨720, b85⟩
  · exact ⟨720, b86⟩
  · exact ⟨720, b87⟩
  · exact ⟨720, b88⟩
  · exact ⟨720, b89⟩
  · exact ⟨720, b90⟩
  · exact ⟨720, b91⟩
  · exact ⟨720, b92⟩
  · exact ⟨720, b93⟩
  · exact ⟨720, b94⟩
  · exact ⟨720, b95⟩
  · exact ⟨720, b96⟩
  · exact ⟨720, b97⟩
  · exact ⟨720, b98⟩
  · exact ⟨720, b99⟩
  · exact ⟨720, b100⟩

end LB5a219960

theorem OMA.solution : OMA.R_oeis_a219960_R1.H1 := LB5a219960.H1
