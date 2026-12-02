import OMAStatements.S_mo_361894
import Mathlib

namespace OMA
open S_mo_361894


def cc : ℕ → ℤ
  | 1 => -4
  | 2 => 5
  | 3 => 5
  | 4 => -5
  | 6 => -8
  | 8 => 7
  | 12 => 7
  | 16 => -7
  | 18 => 4
  | 24 => -9
  | 32 => 5
  | 36 => -5
  | 48 => 10
  | 64 => -5
  | 72 => 5
  | 96 => -7
  | 128 => 4
  | 144 => -6
  | 192 => 8
  | 288 => 5
  | 384 => -6
  | 576 => -5
  | 1152 => 4
  | _ => 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2 : rad 2 = 2 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r6 : rad 6 = 6 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r12 : rad 12 = 6 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r20 : rad 20 = 10 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r42 : rad 42 = 42 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r72 : rad 72 = 6 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r156 : rad 156 = 78 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r272 : rad 272 = 34 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r342 : rad 342 = 114 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r600 : rad 600 = 30 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1056 : rad 1056 = 66 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1332 : rad 1332 = 222 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r2352 : rad 2352 = 42 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r4160 : rad 4160 = 130 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r5256 : rad 5256 = 438 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r9312 : rad 9312 = 582 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r16512 : rad 16512 = 258 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r20880 : rad 20880 = 870 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r37056 : rad 37056 = 1158 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r83232 : rad 83232 = 102 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r147840 : rad 147840 = 2310 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r332352 : rad 332352 = 3462 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1328256 : rad 1328256 = 6918 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r30 : rad 30 = 30 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r90 : rad 90 = 30 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r84 : rad 84 = 42 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r264 : rad 264 = 66 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r912 : rad 912 = 114 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r3360 : rad 3360 = 210 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r12864 : rad 12864 = 402 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r50304 : rad 50304 = 786 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r198 : rad 198 = 66 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r468 : rad 468 = 78 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r1224 : rad 1224 = 102 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r3600 : rad 3600 = 30 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r11808 : rad 11808 = 246 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem r42048 : rad 42048 = 438 := by
  simp [rad, Nat.primeFactors, Nat.primeFactorsList_ofNat]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem kv (a b : ℕ) (n : ℕ) (h : a * b * (a + b) / Nat.gcd a b ^ 3 = n) : k a b = 1 / (rad n : ℝ) := by rw [k, h]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem neg : ∑ a ∈ ({1, 2, 3, 4, 6, 8, 12, 16, 18, 24, 32, 36, 48, 64, 72, 96, 128, 144, 192, 288, 384, 576, 1152} : Finset ℕ), ∑ b ∈ ({1, 2, 3, 4, 6, 8, 12, 16, 18, 24, 32, 36, 48, 64, 72, 96, 128, 144, 192, 288, 384, 576, 1152} : Finset ℕ), ((cc a : ℝ)) * (cc b : ℝ) * k a b < 0 := by
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton, OfNat.ofNat_ne_one, OfNat.ofNat_eq_ofNat, Nat.reduceEqDiff, or_self, not_false_eq_true]
  rw [kv 1 1 2 (by norm_num), kv 1 2 6 (by norm_num), kv 1 3 12 (by norm_num), kv 1 4 20 (by norm_num), kv 1 6 42 (by norm_num), kv 1 8 72 (by norm_num), kv 1 12 156 (by norm_num), kv 1 16 272 (by norm_num), kv 1 18 342 (by norm_num), kv 1 24 600 (by norm_num), kv 1 32 1056 (by norm_num), kv 1 36 1332 (by norm_num), kv 1 48 2352 (by norm_num), kv 1 64 4160 (by norm_num), kv 1 72 5256 (by norm_num), kv 1 96 9312 (by norm_num), kv 1 128 16512 (by norm_num), kv 1 144 20880 (by norm_num), kv 1 192 37056 (by norm_num), kv 1 288 83232 (by norm_num), kv 1 384 147840 (by norm_num), kv 1 576 332352 (by norm_num), kv 1 1152 1328256 (by norm_num), kv 2 1 6 (by norm_num), kv 2 2 2 (by norm_num), kv 2 3 30 (by norm_num), kv 2 4 6 (by norm_num), kv 2 6 12 (by norm_num), kv 2 8 20 (by norm_num), kv 2 12 42 (by norm_num), kv 2 16 72 (by norm_num), kv 2 18 90 (by norm_num), kv 2 24 156 (by norm_num), kv 2 32 272 (by norm_num), kv 2 36 342 (by norm_num), kv 2 48 600 (by norm_num), kv 2 64 1056 (by norm_num), kv 2 72 1332 (by norm_num), kv 2 96 2352 (by norm_num), kv 2 128 4160 (by norm_num), kv 2 144 5256 (by norm_num), kv 2 192 9312 (by norm_num), kv 2 288 20880 (by norm_num), kv 2 384 37056 (by norm_num), kv 2 576 83232 (by norm_num), kv 2 1152 332352 (by norm_num), kv 3 1 12 (by norm_num), kv 3 2 30 (by norm_num), kv 3 3 2 (by norm_num), kv 3 4 84 (by norm_num), kv 3 6 6 (by norm_num), kv 3 8 264 (by norm_num), kv 3 12 20 (by norm_num), kv 3 16 912 (by norm_num), kv 3 18 42 (by norm_num), kv 3 24 72 (by norm_num), kv 3 32 3360 (by norm_num), kv 3 36 156 (by norm_num), kv 3 48 272 (by norm_num), kv 3 64 12864 (by norm_num), kv 3 72 600 (by norm_num), kv 3 96 1056 (by norm_num), kv 3 128 50304 (by norm_num), kv 3 144 2352 (by norm_num), kv 3 192 4160 (by norm_num), kv 3 288 9312 (by norm_num), kv 3 384 16512 (by norm_num), kv 3 576 37056 (by norm_num), kv 3 1152 147840 (by norm_num), kv 4 1 20 (by norm_num), kv 4 2 6 (by norm_num), kv 4 3 84 (by norm_num), kv 4 4 2 (by norm_num), kv 4 6 30 (by norm_num), kv 4 8 6 (by norm_num), kv 4 12 12 (by norm_num), kv 4 16 20 (by norm_num), kv 4 18 198 (by norm_num), kv 4 24 42 (by norm_num), kv 4 32 72 (by norm_num), kv 4 36 90 (by norm_num), kv 4 48 156 (by norm_num), kv 4 64 272 (by norm_num), kv 4 72 342 (by norm_num), kv 4 96 600 (by norm_num), kv 4 128 1056 (by norm_num), kv 4 144 1332 (by norm_num), kv 4 192 2352 (by norm_num), kv 4 288 5256 (by norm_num), kv 4 384 9312 (by norm_num), kv 4 576 20880 (by norm_num), kv 4 1152 83232 (by norm_num), kv 6 1 42 (by norm_num), kv 6 2 12 (by norm_num), kv 6 3 6 (by norm_num), kv 6 4 30 (by norm_num), kv 6 6 2 (by norm_num), kv 6 8 84 (by norm_num), kv 6 12 6 (by norm_num), kv 6 16 264 (by norm_num), kv 6 18 12 (by norm_num), kv 6 24 20 (by norm_num), kv 6 32 912 (by norm_num), kv 6 36 42 (by norm_num), kv 6 48 72 (by norm_num), kv 6 64 3360 (by norm_num), kv 6 72 156 (by norm_num), kv 6 96 272 (by norm_num), kv 6 128 12864 (by norm_num), kv 6 144 600 (by norm_num), kv 6 192 1056 (by norm_num), kv 6 288 2352 (by norm_num), kv 6 384 4160 (by norm_num), kv 6 576 9312 (by norm_num), kv 6 1152 37056 (by norm_num), kv 8 1 72 (by norm_num), kv 8 2 20 (by norm_num), kv 8 3 264 (by norm_num), kv 8 4 6 (by norm_num), kv 8 6 84 (by norm_num), kv 8 8 2 (by norm_num), kv 8 12 30 (by norm_num), kv 8 16 6 (by norm_num), kv 8 18 468 (by norm_num), kv 8 24 12 (by norm_num), kv 8 32 20 (by norm_num), kv 8 36 198 (by norm_num), kv 8 48 42 (by norm_num), kv 8 64 72 (by norm_num), kv 8 72 90 (by norm_num), kv 8 96 156 (by norm_num), kv 8 128 272 (by norm_num), kv 8 144 342 (by norm_num), kv 8 192 600 (by norm_num), kv 8 288 1332 (by norm_num), kv 8 384 2352 (by norm_num), kv 8 576 5256 (by norm_num), kv 8 1152 20880 (by norm_num), kv 12 1 156 (by norm_num), kv 12 2 42 (by norm_num), kv 12 3 20 (by norm_num), kv 12 4 12 (by norm_num), kv 12 6 6 (by norm_num), kv 12 8 30 (by norm_num), kv 12 12 2 (by norm_num), kv 12 16 84 (by norm_num), kv 12 18 30 (by norm_num), kv 12 24 6 (by norm_num), kv 12 32 264 (by norm_num), kv 12 36 12 (by norm_num), kv 12 48 20 (by norm_num), kv 12 64 912 (by norm_num), kv 12 72 42 (by norm_num), kv 12 96 72 (by norm_num), kv 12 128 3360 (by norm_num), kv 12 144 156 (by norm_num), kv 12 192 272 (by norm_num), kv 12 288 600 (by norm_num), kv 12 384 1056 (by norm_num), kv 12 576 2352 (by norm_num), kv 12 1152 9312 (by norm_num), kv 16 1 272 (by norm_num), kv 16 2 72 (by norm_num), kv 16 3 912 (by norm_num), kv 16 4 20 (by norm_num), kv 16 6 264 (by norm_num), kv 16 8 6 (by norm_num), kv 16 12 84 (by norm_num), kv 16 16 2 (by norm_num), kv 16 18 1224 (by norm_num), kv 16 24 30 (by norm_num), kv 16 32 6 (by norm_num), kv 16 36 468 (by norm_num), kv 16 48 12 (by norm_num), kv 16 64 20 (by norm_num), kv 16 72 198 (by norm_num), kv 16 96 42 (by norm_num), kv 16 128 72 (by norm_num), kv 16 144 90 (by norm_num), kv 16 192 156 (by norm_num), kv 16 288 342 (by norm_num), kv 16 384 600 (by norm_num), kv 16 576 1332 (by norm_num), kv 16 1152 5256 (by norm_num), kv 18 1 342 (by norm_num), kv 18 2 90 (by norm_num), kv 18 3 42 (by norm_num), kv 18 4 198 (by norm_num), kv 18 6 12 (by norm_num), kv 18 8 468 (by norm_num), kv 18 12 30 (by norm_num), kv 18 16 1224 (by norm_num), kv 18 18 2 (by norm_num), kv 18 24 84 (by norm_num), kv 18 32 3600 (by norm_num), kv 18 36 6 (by norm_num), kv 18 48 264 (by norm_num), kv 18 64 11808 (by norm_num), kv 18 72 20 (by norm_num), kv 18 96 912 (by norm_num), kv 18 128 42048 (by norm_num), kv 18 144 72 (by norm_num), kv 18 192 3360 (by norm_num), kv 18 288 272 (by norm_num), kv 18 384 12864 (by norm_num), kv 18 576 1056 (by norm_num), kv 18 1152 4160 (by norm_num), kv 24 1 600 (by norm_num), kv 24 2 156 (by norm_num), kv 24 3 72 (by norm_num), kv 24 4 42 (by norm_num), kv 24 6 20 (by norm_num), kv 24 8 12 (by norm_num), kv 24 12 6 (by norm_num), kv 24 16 30 (by norm_num), kv 24 18 84 (by norm_num), kv 24 24 2 (by norm_num), kv 24 32 84 (by norm_num), kv 24 36 30 (by norm_num), kv 24 48 6 (by norm_num), kv 24 64 264 (by norm_num), kv 24 72 12 (by norm_num), kv 24 96 20 (by norm_num), kv 24 128 912 (by norm_num), kv 24 144 42 (by norm_num), kv 24 192 72 (by norm_num), kv 24 288 156 (by norm_num), kv 24 384 272 (by norm_num), kv 24 576 600 (by norm_num), kv 24 1152 2352 (by norm_num), kv 32 1 1056 (by norm_num), kv 32 2 272 (by norm_num), kv 32 3 3360 (by norm_num), kv 32 4 72 (by norm_num), kv 32 6 912 (by norm_num), kv 32 8 20 (by norm_num), kv 32 12 264 (by norm_num), kv 32 16 6 (by norm_num), kv 32 18 3600 (by norm_num), kv 32 24 84 (by norm_num), kv 32 32 2 (by norm_num), kv 32 36 1224 (by norm_num), kv 32 48 30 (by norm_num), kv 32 64 6 (by norm_num), kv 32 72 468 (by norm_num), kv 32 96 12 (by norm_num), kv 32 128 20 (by norm_num), kv 32 144 198 (by norm_num), kv 32 192 42 (by norm_num), kv 32 288 90 (by norm_num), kv 32 384 156 (by norm_num), kv 32 576 342 (by norm_num), kv 32 1152 1332 (by norm_num), kv 36 1 1332 (by norm_num), kv 36 2 342 (by norm_num), kv 36 3 156 (by norm_num), kv 36 4 90 (by norm_num), kv 36 6 42 (by norm_num), kv 36 8 198 (by norm_num), kv 36 12 12 (by norm_num), kv 36 16 468 (by norm_num), kv 36 18 6 (by norm_num), kv 36 24 30 (by norm_num), kv 36 32 1224 (by norm_num), kv 36 36 2 (by norm_num), kv 36 48 84 (by norm_num), kv 36 64 3600 (by norm_num), kv 36 72 6 (by norm_num), kv 36 96 264 (by norm_num), kv 36 128 11808 (by norm_num), kv 36 144 20 (by norm_num), kv 36 192 912 (by norm_num), kv 36 288 72 (by norm_num), kv 36 384 3360 (by norm_num), kv 36 576 272 (by norm_num), kv 36 1152 1056 (by norm_num), kv 48 1 2352 (by norm_num), kv 48 2 600 (by norm_num), kv 48 3 272 (by norm_num), kv 48 4 156 (by norm_num), kv 48 6 72 (by norm_num), kv 48 8 42 (by norm_num), kv 48 12 20 (by norm_num), kv 48 16 12 (by norm_num), kv 48 18 264 (by norm_num), kv 48 24 6 (by norm_num), kv 48 32 30 (by norm_num), kv 48 36 84 (by norm_num), kv 48 48 2 (by norm_num), kv 48 64 84 (by norm_num), kv 48 72 30 (by norm_num), kv 48 96 6 (by norm_num), kv 48 128 264 (by norm_num), kv 48 144 12 (by norm_num), kv 48 192 20 (by norm_num), kv 48 288 42 (by norm_num), kv 48 384 72 (by norm_num), kv 48 576 156 (by norm_num), kv 48 1152 600 (by norm_num), kv 64 1 4160 (by norm_num), kv 64 2 1056 (by norm_num), kv 64 3 12864 (by norm_num), kv 64 4 272 (by norm_num), kv 64 6 3360 (by norm_num), kv 64 8 72 (by norm_num), kv 64 12 912 (by norm_num), kv 64 16 20 (by norm_num), kv 64 18 11808 (by norm_num), kv 64 24 264 (by norm_num), kv 64 32 6 (by norm_num), kv 64 36 3600 (by norm_num), kv 64 48 84 (by norm_num), kv 64 64 2 (by norm_num), kv 64 72 1224 (by norm_num), kv 64 96 30 (by norm_num), kv 64 128 6 (by norm_num), kv 64 144 468 (by norm_num), kv 64 192 12 (by norm_num), kv 64 288 198 (by norm_num), kv 64 384 42 (by norm_num), kv 64 576 90 (by norm_num), kv 64 1152 342 (by norm_num), kv 72 1 5256 (by norm_num), kv 72 2 1332 (by norm_num), kv 72 3 600 (by norm_num), kv 72 4 342 (by norm_num), kv 72 6 156 (by norm_num), kv 72 8 90 (by norm_num), kv 72 12 42 (by norm_num), kv 72 16 198 (by norm_num), kv 72 18 20 (by norm_num), kv 72 24 12 (by norm_num), kv 72 32 468 (by norm_num), kv 72 36 6 (by norm_num), kv 72 48 30 (by norm_num), kv 72 64 1224 (by norm_num), kv 72 72 2 (by norm_num), kv 72 96 84 (by norm_num), kv 72 128 3600 (by norm_num), kv 72 144 6 (by norm_num), kv 72 192 264 (by norm_num), kv 72 288 20 (by norm_num), kv 72 384 912 (by norm_num), kv 72 576 72 (by norm_num), kv 72 1152 272 (by norm_num), kv 96 1 9312 (by norm_num), kv 96 2 2352 (by norm_num), kv 96 3 1056 (by norm_num), kv 96 4 600 (by norm_num), kv 96 6 272 (by norm_num), kv 96 8 156 (by norm_num), kv 96 12 72 (by norm_num), kv 96 16 42 (by norm_num), kv 96 18 912 (by norm_num), kv 96 24 20 (by norm_num), kv 96 32 12 (by norm_num), kv 96 36 264 (by norm_num), kv 96 48 6 (by norm_num), kv 96 64 30 (by norm_num), kv 96 72 84 (by norm_num), kv 96 96 2 (by norm_num), kv 96 128 84 (by norm_num), kv 96 144 30 (by norm_num), kv 96 192 6 (by norm_num), kv 96 288 12 (by norm_num), kv 96 384 20 (by norm_num), kv 96 576 42 (by norm_num), kv 96 1152 156 (by norm_num), kv 128 1 16512 (by norm_num), kv 128 2 4160 (by norm_num), kv 128 3 50304 (by norm_num), kv 128 4 1056 (by norm_num), kv 128 6 12864 (by norm_num), kv 128 8 272 (by norm_num), kv 128 12 3360 (by norm_num), kv 128 16 72 (by norm_num), kv 128 18 42048 (by norm_num), kv 128 24 912 (by norm_num), kv 128 32 20 (by norm_num), kv 128 36 11808 (by norm_num), kv 128 48 264 (by norm_num), kv 128 64 6 (by norm_num), kv 128 72 3600 (by norm_num), kv 128 96 84 (by norm_num), kv 128 128 2 (by norm_num), kv 128 144 1224 (by norm_num), kv 128 192 30 (by norm_num), kv 128 288 468 (by norm_num), kv 128 384 12 (by norm_num), kv 128 576 198 (by norm_num), kv 128 1152 90 (by norm_num), kv 144 1 20880 (by norm_num), kv 144 2 5256 (by norm_num), kv 144 3 2352 (by norm_num), kv 144 4 1332 (by norm_num), kv 144 6 600 (by norm_num), kv 144 8 342 (by norm_num), kv 144 12 156 (by norm_num), kv 144 16 90 (by norm_num), kv 144 18 72 (by norm_num), kv 144 24 42 (by norm_num), kv 144 32 198 (by norm_num), kv 144 36 20 (by norm_num), kv 144 48 12 (by norm_num), kv 144 64 468 (by norm_num), kv 144 72 6 (by norm_num), kv 144 96 30 (by norm_num), kv 144 128 1224 (by norm_num), kv 144 144 2 (by norm_num), kv 144 192 84 (by norm_num), kv 144 288 6 (by norm_num), kv 144 384 264 (by norm_num), kv 144 576 20 (by norm_num), kv 144 1152 72 (by norm_num), kv 192 1 37056 (by norm_num), kv 192 2 9312 (by norm_num), kv 192 3 4160 (by norm_num), kv 192 4 2352 (by norm_num), kv 192 6 1056 (by norm_num), kv 192 8 600 (by norm_num), kv 192 12 272 (by norm_num), kv 192 16 156 (by norm_num), kv 192 18 3360 (by norm_num), kv 192 24 72 (by norm_num), kv 192 32 42 (by norm_num), kv 192 36 912 (by norm_num), kv 192 48 20 (by norm_num), kv 192 64 12 (by norm_num), kv 192 72 264 (by norm_num), kv 192 96 6 (by norm_num), kv 192 128 30 (by norm_num), kv 192 144 84 (by norm_num), kv 192 192 2 (by norm_num), kv 192 288 30 (by norm_num), kv 192 384 6 (by norm_num), kv 192 576 12 (by norm_num), kv 192 1152 42 (by norm_num), kv 288 1 83232 (by norm_num), kv 288 2 20880 (by norm_num), kv 288 3 9312 (by norm_num), kv 288 4 5256 (by norm_num), kv 288 6 2352 (by norm_num), kv 288 8 1332 (by norm_num), kv 288 12 600 (by norm_num), kv 288 16 342 (by norm_num), kv 288 18 272 (by norm_num), kv 288 24 156 (by norm_num), kv 288 32 90 (by norm_num), kv 288 36 72 (by norm_num), kv 288 48 42 (by norm_num), kv 288 64 198 (by norm_num), kv 288 72 20 (by norm_num), kv 288 96 12 (by norm_num), kv 288 128 468 (by norm_num), kv 288 144 6 (by norm_num), kv 288 192 30 (by norm_num), kv 288 288 2 (by norm_num), kv 288 384 84 (by norm_num), kv 288 576 6 (by norm_num), kv 288 1152 20 (by norm_num), kv 384 1 147840 (by norm_num), kv 384 2 37056 (by norm_num), kv 384 3 16512 (by norm_num), kv 384 4 9312 (by norm_num), kv 384 6 4160 (by norm_num), kv 384 8 2352 (by norm_num), kv 384 12 1056 (by norm_num), kv 384 16 600 (by norm_num), kv 384 18 12864 (by norm_num), kv 384 24 272 (by norm_num), kv 384 32 156 (by norm_num), kv 384 36 3360 (by norm_num), kv 384 48 72 (by norm_num), kv 384 64 42 (by norm_num), kv 384 72 912 (by norm_num), kv 384 96 20 (by norm_num), kv 384 128 12 (by norm_num), kv 384 144 264 (by norm_num), kv 384 192 6 (by norm_num), kv 384 288 84 (by norm_num), kv 384 384 2 (by norm_num), kv 384 576 30 (by norm_num), kv 384 1152 12 (by norm_num), kv 576 1 332352 (by norm_num), kv 576 2 83232 (by norm_num), kv 576 3 37056 (by norm_num), kv 576 4 20880 (by norm_num), kv 576 6 9312 (by norm_num), kv 576 8 5256 (by norm_num), kv 576 12 2352 (by norm_num), kv 576 16 1332 (by norm_num), kv 576 18 1056 (by norm_num), kv 576 24 600 (by norm_num), kv 576 32 342 (by norm_num), kv 576 36 272 (by norm_num), kv 576 48 156 (by norm_num), kv 576 64 90 (by norm_num), kv 576 72 72 (by norm_num), kv 576 96 42 (by norm_num), kv 576 128 198 (by norm_num), kv 576 144 20 (by norm_num), kv 576 192 12 (by norm_num), kv 576 288 6 (by norm_num), kv 576 384 30 (by norm_num), kv 576 576 2 (by norm_num), kv 576 1152 6 (by norm_num), kv 1152 1 1328256 (by norm_num), kv 1152 2 332352 (by norm_num), kv 1152 3 147840 (by norm_num), kv 1152 4 83232 (by norm_num), kv 1152 6 37056 (by norm_num), kv 1152 8 20880 (by norm_num), kv 1152 12 9312 (by norm_num), kv 1152 16 5256 (by norm_num), kv 1152 18 4160 (by norm_num), kv 1152 24 2352 (by norm_num), kv 1152 32 1332 (by norm_num), kv 1152 36 1056 (by norm_num), kv 1152 48 600 (by norm_num), kv 1152 64 342 (by norm_num), kv 1152 72 272 (by norm_num), kv 1152 96 156 (by norm_num), kv 1152 128 90 (by norm_num), kv 1152 144 72 (by norm_num), kv 1152 192 42 (by norm_num), kv 1152 288 20 (by norm_num), kv 1152 384 12 (by norm_num), kv 1152 576 6 (by norm_num), kv 1152 1152 2 (by norm_num)]
  simp only [r2, r6, r12, r20, r42, r72, r156, r272, r342, r600, r1056, r1332, r2352, r4160, r5256, r9312, r16512, r20880, r37056, r83232, r147840, r332352, r1328256, r30, r90, r84, r264, r912, r3360, r12864, r50304, r198, r468, r1224, r3600, r11808, r42048, cc]
  norm_num
end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361894.main) := by
  intro h
  have := h ({1, 2, 3, 4, 6, 8, 12, 16, 18, 24, 32, 36, 48, 64, 72, 96, 128, 144, 192, 288, 384, 576, 1152} : Finset ℕ) (fun a => (OMA.cc a : ℝ)) (by decide)
  linarith [OMA.neg]

