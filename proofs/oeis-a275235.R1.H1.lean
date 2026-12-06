import OMAReductions.R_oeis_a275235_R1

-- Step oeis-a275235.R1.H1: hypothesis H1 of reduction oeis-a275235.R1
-- Credit: @Stewasev
-- H1 := for 7 < n <= 3000 there is a prime p with n < p < n + (log n)^2.
-- On each dyadic range 2^k <= n < 2^(k+1) we have (log n)^2 >= (k log 2)^2 > c_k, and a Bool
-- search (kernel check in chunks) finds a prime among n+1, ..., n+c_k for every n in the range.

namespace OMA.Sol_oeis_a275235_R1_H1
open OMA.S_oeis_a275235 OMA.R_oeis_a275235_R1

def isP (x : ℕ) : Bool := decide (2 ≤ x) && (Nat.minFac x == x)

def G (n c : ℕ) : Bool := (List.range c).any (fun j => isP (n + 1 + j))

theorem pr (x : ℕ) (hx : isP x = true) : x.Prime := by
  simp only [isP, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
  exact Nat.prime_def_minFac.mpr hx

theorem sound (n c : ℕ) (h : G n c = true) : ∃ p, p.Prime ∧ n < p ∧ p ≤ n + c := by
  simp only [G, List.any_eq_true, List.mem_range] at h
  obtain ⟨j, hj, hp⟩ := h
  exact ⟨n + 1 + j, pr _ hp, by omega, by omega⟩

theorem key (n k c p : ℕ) (hk : 2 ^ k ≤ n) (hc : (c : ℝ) < (k * 0.6931471803) ^ 2)
    (hp : p ≤ n + c) : (p : ℝ) < n + Real.log n ^ 2 := by
  have h2 := Real.log_two_gt_d9
  have hn : (2 : ℝ) ^ k ≤ n := by exact_mod_cast hk
  have hl : (k : ℝ) * Real.log 2 ≤ Real.log n := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hn
  have h0 : (0 : ℝ) ≤ k * 0.6931471803 := by positivity
  have h3 : (k : ℝ) * 0.6931471803 ≤ k * Real.log 2 :=
    mul_le_mul_of_nonneg_left h2.le (Nat.cast_nonneg k)
  have h4 : ((k : ℝ) * 0.6931471803) ^ 2 ≤ Real.log n ^ 2 := by
    have := h3.trans hl
    nlinarith
  have hp' : (p : ℝ) ≤ n + c := by exact_mod_cast hp
  linarith

theorem fin (n k c : ℕ) (hk : 2 ^ k ≤ n) (hc : (c : ℝ) < (k * 0.6931471803) ^ 2)
    (hG : G n c = true) : ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) < n + Real.log n ^ 2 := by
  obtain ⟨p, hp, h1, h2⟩ := sound n c hG
  exact ⟨p, hp, h1, key n k c p hk hc h2⟩

set_option maxRecDepth 100000 in
theorem c0 : ∀ i < 8, G (8 + i) 4 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c1 : ∀ i < 16, G (16 + i) 7 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c2 : ∀ i < 32, G (32 + i) 11 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c3 : ∀ i < 64, G (64 + i) 16 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c4 : ∀ i < 128, G (128 + i) 23 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c5 : ∀ i < 128, G (256 + i) 30 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c6 : ∀ i < 128, G (384 + i) 30 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c7 : ∀ i < 128, G (512 + i) 38 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c8 : ∀ i < 128, G (640 + i) 38 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c9 : ∀ i < 128, G (768 + i) 38 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c10 : ∀ i < 128, G (896 + i) 38 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c11 : ∀ i < 128, G (1024 + i) 46 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c12 : ∀ i < 128, G (1152 + i) 46 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c13 : ∀ i < 128, G (1280 + i) 46 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c14 : ∀ i < 128, G (1408 + i) 46 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c15 : ∀ i < 128, G (1536 + i) 46 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c16 : ∀ i < 128, G (1664 + i) 46 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c17 : ∀ i < 128, G (1792 + i) 46 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c18 : ∀ i < 128, G (1920 + i) 46 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c19 : ∀ i < 128, G (2048 + i) 58 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c20 : ∀ i < 128, G (2176 + i) 58 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c21 : ∀ i < 128, G (2304 + i) 58 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c22 : ∀ i < 128, G (2432 + i) 58 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c23 : ∀ i < 128, G (2560 + i) 58 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c24 : ∀ i < 128, G (2688 + i) 58 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c25 : ∀ i < 128, G (2816 + i) 58 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem c26 : ∀ i < 57, G (2944 + i) 58 = true := by
  decide +kernel

theorem take {a L c : ℕ} (h : ∀ i < L, G (a + i) c = true) (n : ℕ) (h1 : a ≤ n) (h2 : n < a + L) :
    G n c = true := by
  have := h (n - a) (by omega)
  rwa [show a + (n - a) = n by omega] at this

theorem sol : H1 := by
  intro n h7 h3000
  by_cases r0 : n < 16
  · exact fin n 3 4 (le_trans (by norm_num) (show 8 ≤ n by omega)) (by norm_num) (take c0 n (by omega) (by omega))
  by_cases r1 : n < 32
  · exact fin n 4 7 (le_trans (by norm_num) (show 16 ≤ n by omega)) (by norm_num) (take c1 n (by omega) (by omega))
  by_cases r2 : n < 64
  · exact fin n 5 11 (le_trans (by norm_num) (show 32 ≤ n by omega)) (by norm_num) (take c2 n (by omega) (by omega))
  by_cases r3 : n < 128
  · exact fin n 6 16 (le_trans (by norm_num) (show 64 ≤ n by omega)) (by norm_num) (take c3 n (by omega) (by omega))
  by_cases r4 : n < 256
  · exact fin n 7 23 (le_trans (by norm_num) (show 128 ≤ n by omega)) (by norm_num) (take c4 n (by omega) (by omega))
  by_cases r5 : n < 384
  · exact fin n 8 30 (le_trans (by norm_num) (show 256 ≤ n by omega)) (by norm_num) (take c5 n (by omega) (by omega))
  by_cases r6 : n < 512
  · exact fin n 8 30 (le_trans (by norm_num) (show 256 ≤ n by omega)) (by norm_num) (take c6 n (by omega) (by omega))
  by_cases r7 : n < 640
  · exact fin n 9 38 (le_trans (by norm_num) (show 512 ≤ n by omega)) (by norm_num) (take c7 n (by omega) (by omega))
  by_cases r8 : n < 768
  · exact fin n 9 38 (le_trans (by norm_num) (show 512 ≤ n by omega)) (by norm_num) (take c8 n (by omega) (by omega))
  by_cases r9 : n < 896
  · exact fin n 9 38 (le_trans (by norm_num) (show 512 ≤ n by omega)) (by norm_num) (take c9 n (by omega) (by omega))
  by_cases r10 : n < 1024
  · exact fin n 9 38 (le_trans (by norm_num) (show 512 ≤ n by omega)) (by norm_num) (take c10 n (by omega) (by omega))
  by_cases r11 : n < 1152
  · exact fin n 10 46 (le_trans (by norm_num) (show 1024 ≤ n by omega)) (by norm_num) (take c11 n (by omega) (by omega))
  by_cases r12 : n < 1280
  · exact fin n 10 46 (le_trans (by norm_num) (show 1024 ≤ n by omega)) (by norm_num) (take c12 n (by omega) (by omega))
  by_cases r13 : n < 1408
  · exact fin n 10 46 (le_trans (by norm_num) (show 1024 ≤ n by omega)) (by norm_num) (take c13 n (by omega) (by omega))
  by_cases r14 : n < 1536
  · exact fin n 10 46 (le_trans (by norm_num) (show 1024 ≤ n by omega)) (by norm_num) (take c14 n (by omega) (by omega))
  by_cases r15 : n < 1664
  · exact fin n 10 46 (le_trans (by norm_num) (show 1024 ≤ n by omega)) (by norm_num) (take c15 n (by omega) (by omega))
  by_cases r16 : n < 1792
  · exact fin n 10 46 (le_trans (by norm_num) (show 1024 ≤ n by omega)) (by norm_num) (take c16 n (by omega) (by omega))
  by_cases r17 : n < 1920
  · exact fin n 10 46 (le_trans (by norm_num) (show 1024 ≤ n by omega)) (by norm_num) (take c17 n (by omega) (by omega))
  by_cases r18 : n < 2048
  · exact fin n 10 46 (le_trans (by norm_num) (show 1024 ≤ n by omega)) (by norm_num) (take c18 n (by omega) (by omega))
  by_cases r19 : n < 2176
  · exact fin n 11 58 (le_trans (by norm_num) (show 2048 ≤ n by omega)) (by norm_num) (take c19 n (by omega) (by omega))
  by_cases r20 : n < 2304
  · exact fin n 11 58 (le_trans (by norm_num) (show 2048 ≤ n by omega)) (by norm_num) (take c20 n (by omega) (by omega))
  by_cases r21 : n < 2432
  · exact fin n 11 58 (le_trans (by norm_num) (show 2048 ≤ n by omega)) (by norm_num) (take c21 n (by omega) (by omega))
  by_cases r22 : n < 2560
  · exact fin n 11 58 (le_trans (by norm_num) (show 2048 ≤ n by omega)) (by norm_num) (take c22 n (by omega) (by omega))
  by_cases r23 : n < 2688
  · exact fin n 11 58 (le_trans (by norm_num) (show 2048 ≤ n by omega)) (by norm_num) (take c23 n (by omega) (by omega))
  by_cases r24 : n < 2816
  · exact fin n 11 58 (le_trans (by norm_num) (show 2048 ≤ n by omega)) (by norm_num) (take c24 n (by omega) (by omega))
  by_cases r25 : n < 2944
  · exact fin n 11 58 (le_trans (by norm_num) (show 2048 ≤ n by omega)) (by norm_num) (take c25 n (by omega) (by omega))
  by_cases r26 : n < 3001
  · exact fin n 11 58 (le_trans (by norm_num) (show 2048 ≤ n by omega)) (by norm_num) (take c26 n (by omega) (by omega))
  omega

end OMA.Sol_oeis_a275235_R1_H1

theorem OMA.solution : OMA.R_oeis_a275235_R1.H1 := OMA.Sol_oeis_a275235_R1_H1.sol
