import OMAReductions.R_oeis_a069003_R1

/-!
# Verified extensions of the explicit prime-witness range

The witnesses are least positive integers with `n² + d²` prime. A sieve and
trial division generated and cross-checked the table. Lean checks the prime
and squared bound in each concrete case. For larger inputs the even and odd
cases have opposite parity constraints on their witnesses.

Source: https://oeis.org/A069003
-/

-- Credit: @marksbuild

namespace OMA.R_oeis_a069003_R1_H2_R1

open OMA.S_oeis_a069003

private theorem by_witness {n d : ℕ} (p : (n ^ 2 + d ^ 2).Prime)
    (bound : d ^ 2 ≤ 16 * (n + 1)) :
    (∃ d : ℕ, (n ^ 2 + d ^ 2).Prime) ∧ (a n : ℝ) ≤ 4 * Real.sqrt ((n + 1 : ℝ)) := by
  have least : (a n : ℝ) ≤ d := by exact_mod_cast (show a n ≤ d from Nat.sInf_le p)
  have dbound : (d : ℝ) ^ 2 ≤ 16 * ((n : ℝ) + 1) := by exact_mod_cast bound
  have s := Real.sq_sqrt (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
  have spos := Real.sqrt_nonneg ((n : ℝ) + 1)
  have dpos : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
  exact ⟨⟨d, p⟩, least.trans (by nlinarith)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block_3001 (n : ℕ) (lo : 3001 ≤ n) (hi : n ≤ 3060) :
    ∃ d : ℕ, (n ^ 2 + d ^ 2).Prime ∧ d ^ 2 ≤ 16 * (n + 1) := by
  let ds : List ℕ := [
  14, 3, 2, 11, 4, 31, 2, 15, 14, 3, 30, 17, 8, 15, 2, 1, 20, 13, 4, 11,
  10, 13, 2, 11, 24, 1, 58, 3, 14, 11, 24, 3, 2, 9, 8, 5, 2, 15, 20, 9,
  14, 5, 2, 31, 4, 1, 8, 5, 6, 7, 4, 5, 8, 1, 2, 9, 8, 17, 34, 7]
  refine ⟨ds.getD (n - 3001) 0, ?_⟩
  interval_cases n <;> norm_num [ds]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block_3061 (n : ℕ) (lo : 3061 ≤ n) (hi : n ≤ 3120) :
    ∃ d : ℕ, (n ^ 2 + d ^ 2).Prime ∧ d ^ 2 ≤ 16 * (n + 1) := by
  let ds : List ℕ := [
  6, 7, 50, 9, 4, 5, 20, 5, 4, 7, 14, 13, 2, 1, 14, 31, 10, 7, 4, 3,
  34, 7, 12, 19, 4, 5, 2, 3, 4, 37, 6, 17, 20, 1, 14, 19, 10, 3, 4, 13,
  16, 5, 10, 5, 2, 1, 2, 17, 24, 1, 14, 7, 2, 31, 6, 5, 40, 25, 4, 11]
  refine ⟨ds.getD (n - 3061) 0, ?_⟩
  interval_cases n <;> norm_num [ds]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block_3121 (n : ℕ) (lo : 3121 ≤ n) (hi : n ≤ 3180) :
    ∃ d : ℕ, (n ^ 2 + d ^ 2).Prime ∧ d ^ 2 ≤ 16 * (n + 1) := by
  let ds : List ℕ := [
  10, 5, 40, 5, 2, 11, 12, 7, 26, 7, 4, 25, 8, 1, 4, 1, 8, 13, 14, 1,
  26, 23, 18, 5, 2, 9, 10, 13, 4, 23, 16, 7, 10, 5, 2, 1, 30, 3, 4, 1,
  14, 13, 2, 11, 2, 19, 10, 23, 14, 7, 10, 3, 32, 1, 4, 11, 22, 23, 6, 7]
  refine ⟨ds.getD (n - 3121) 0, ?_⟩
  interval_cases n <;> norm_num [ds]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block_3181 (n : ℕ) (lo : 3181 ≤ n) (hi : n ≤ 3240) :
    ∃ d : ℕ, (n ^ 2 + d ^ 2).Prime ∧ d ^ 2 ≤ 16 * (n + 1) := by
  let ds : List ℕ := [
  24, 13, 22, 1, 8, 35, 8, 3, 10, 3, 10, 25, 20, 15, 22, 1, 22, 5, 4, 7,
  4, 13, 8, 1, 12, 5, 22, 17, 30, 13, 30, 7, 2, 1, 4, 31, 8, 5, 20, 1,
  6, 13, 30, 9, 4, 11, 8, 5, 10, 3, 14, 5, 8, 25, 12, 11, 20, 27, 4, 1]
  refine ⟨ds.getD (n - 3181) 0, ?_⟩
  interval_cases n <;> norm_num [ds]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block_3241 (n : ℕ) (lo : 3241 ≤ n) (hi : n ≤ 3300) :
    ∃ d : ℕ, (n ^ 2 + d ^ 2).Prime ∧ d ^ 2 ≤ 16 * (n + 1) := by
  let ds : List ℕ := [
  4, 35, 20, 11, 4, 1, 18, 25, 4, 9, 20, 5, 22, 1, 4, 5, 12, 13, 4, 9,
  26, 33, 8, 19, 2, 1, 2, 13, 10, 11, 20, 3, 8, 1, 2, 25, 20, 27, 4, 1,
  6, 25, 2, 9, 2, 9, 2, 17, 20, 1, 4, 5, 10, 5, 2, 11, 2, 53, 10, 7]
  refine ⟨ds.getD (n - 3241) 0, ?_⟩
  interval_cases n <;> norm_num [ds]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block_3301 (n : ℕ) (lo : 3301 ≤ n) (hi : n ≤ 3360) :
    ∃ d : ℕ, (n ^ 2 + d ^ 2).Prime ∧ d ^ 2 ≤ 16 * (n + 1) := by
  let ds : List ℕ := [
  4, 5, 10, 1, 8, 1, 20, 3, 16, 11, 10, 13, 12, 1, 2, 9, 28, 13, 4, 11,
  16, 5, 8, 5, 8, 1, 10, 5, 4, 7, 16, 3, 10, 1, 2, 11, 10, 3, 34, 1,
  6, 7, 2, 35, 2, 75, 10, 25, 16, 1, 4, 13, 12, 55, 4, 1, 8, 27, 20, 1]
  refine ⟨ds.getD (n - 3301) 0, ?_⟩
  interval_cases n <;> norm_num [ds]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block_3361 (n : ℕ) (lo : 3361 ≤ n) (hi : n ≤ 3420) :
    ∃ d : ℕ, (n ^ 2 + d ^ 2).Prime ∧ d ^ 2 ≤ 16 * (n + 1) := by
  let ds : List ℕ := [
  10, 17, 2, 5, 6, 19, 2, 7, 4, 7, 16, 5, 10, 1, 4, 21, 20, 5, 10, 23,
  4, 17, 10, 29, 6, 15, 32, 13, 14, 1, 44, 27, 22, 11, 4, 5, 2, 13, 10, 19,
  6, 23, 10, 5, 16, 9, 2, 17, 26, 9, 26, 27, 12, 11, 2, 5, 28, 17, 6, 7]
  refine ⟨ds.getD (n - 3361) 0, ?_⟩
  interval_cases n <;> norm_num [ds]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block_3421 (n : ℕ) (lo : 3421 ≤ n) (hi : n ≤ 3480) :
    ∃ d : ℕ, (n ^ 2 + d ^ 2).Prime ∧ d ^ 2 ≤ 16 * (n + 1) := by
  let ds : List ℕ := [
  24, 13, 2, 15, 18, 5, 8, 3, 34, 13, 20, 23, 2, 25, 8, 1, 8, 7, 10, 3,
  10, 3, 18, 65, 4, 1, 22, 23, 50, 19, 16, 3, 32, 21, 4, 19, 2, 5, 10, 9,
  10, 5, 2, 5, 2, 15, 22, 5, 6, 3, 10, 3, 12, 1, 4, 35, 8, 7, 4, 1]
  refine ⟨ds.getD (n - 3421) 0, ?_⟩
  interval_cases n <;> norm_num [ds]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block_3481 (n : ℕ) (lo : 3481 ≤ n) (hi : n ≤ 3540) :
    ∃ d : ℕ, (n ^ 2 + d ^ 2).Prime ∧ d ^ 2 ≤ 16 * (n + 1) := by
  let ds : List ℕ := [
  4, 15, 2, 15, 4, 5, 40, 13, 20, 1, 6, 5, 12, 5, 14, 15, 2, 23, 14, 3,
  26, 5, 8, 1, 6, 9, 10, 37, 4, 31, 6, 13, 20, 11, 28, 1, 18, 23, 44, 1,
  6, 13, 22, 19, 2, 5, 10, 5, 26, 1, 50, 25, 30, 1, 2, 1, 2, 7, 10, 13]
  refine ⟨ds.getD (n - 3481) 0, ?_⟩
  interval_cases n <;> norm_num [ds]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block_3541 (n : ℕ) (lo : 3541 ≤ n) (hi : n ≤ 3600) :
    ∃ d : ℕ, (n ^ 2 + d ^ 2).Prime ∧ d ^ 2 ≤ 16 * (n + 1) := by
  let ds : List ℕ := [
  24, 3, 10, 9, 8, 5, 22, 23, 10, 7, 24, 17, 2, 5, 34, 11, 2, 5, 6, 7,
  4, 3, 12, 5, 6, 25, 20, 7, 6, 11, 50, 5, 2, 9, 2, 11, 12, 23, 16, 3,
  14, 47, 2, 9, 4, 39, 2, 7, 14, 9, 10, 5, 2, 25, 8, 9, 50, 3, 4, 17]
  refine ⟨ds.getD (n - 3541) 0, ?_⟩
  interval_cases n <;> norm_num [ds]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block_3601 (n : ℕ) (lo : 3601 ≤ n) (hi : n ≤ 3660) :
    ∃ d : ℕ, (n ^ 2 + d ^ 2).Prime ∧ d ^ 2 ≤ 16 * (n + 1) := by
  let ds : List ℕ := [
  6, 17, 2, 25, 16, 19, 20, 5, 10, 11, 20, 17, 20, 5, 14, 15, 8, 13, 4, 11,
  14, 5, 48, 1, 8, 11, 2, 3, 4, 43, 4, 5, 40, 5, 2, 5, 20, 7, 14, 3,
  4, 5, 10, 1, 2, 5, 12, 17, 16, 1, 4, 3, 20, 11, 2, 9, 2, 15, 10, 1]
  refine ⟨ds.getD (n - 3601) 0, ?_⟩
  interval_cases n <;> norm_num [ds]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block_3661 (n : ℕ) (lo : 3661 ≤ n) (hi : n ≤ 3720) :
    ∃ d : ℕ, (n ^ 2 + d ^ 2).Prime ∧ d ^ 2 ≤ 16 * (n + 1) := by
  let ds : List ℕ := [
  4, 5, 10, 5, 2, 25, 10, 5, 44, 1, 6, 5, 8, 5, 4, 19, 2, 13, 4, 11,
  4, 5, 8, 11, 6, 1, 2, 17, 10, 7, 10, 3, 2, 11, 6, 5, 58, 7, 10, 19,
  36, 5, 20, 11, 8, 19, 8, 5, 4, 3, 10, 13, 8, 29, 6, 1, 32, 5, 6, 7]
  refine ⟨ds.getD (n - 3661) 0, ?_⟩
  interval_cases n <;> norm_num [ds]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block_3721 (n : ℕ) (lo : 3721 ≤ n) (hi : n ≤ 3780) :
    ∃ d : ℕ, (n ^ 2 + d ^ 2).Prime ∧ d ^ 2 ≤ 16 * (n + 1) := by
  let ds : List ℕ := [
  4, 3, 8, 5, 6, 31, 10, 5, 20, 1, 10, 13, 2, 1, 2, 5, 8, 5, 16, 9,
  14, 5, 28, 25, 6, 1, 8, 13, 6, 49, 34, 15, 2, 1, 4, 1, 8, 7, 4, 7,
  26, 7, 18, 1, 16, 9, 8, 43, 4, 3, 16, 7, 12, 1, 8, 1, 8, 3, 24, 23]
  refine ⟨ds.getD (n - 3721) 0, ?_⟩
  interval_cases n <;> norm_num [ds]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block_3781 (n : ℕ) (lo : 3781 ≤ n) (hi : n ≤ 3840) :
    ∃ d : ℕ, (n ^ 2 + d ^ 2).Prime ∧ d ^ 2 ≤ 16 * (n + 1) := by
  let ds : List ℕ := [
  14, 3, 10, 1, 12, 5, 2, 7, 10, 1, 24, 5, 18, 1, 4, 9, 2, 5, 6, 1,
  4, 3, 2, 29, 2, 1, 52, 15, 6, 7, 4, 7, 8, 11, 8, 11, 10, 3, 14, 7,
  6, 17, 10, 5, 16, 1, 10, 13, 6, 7, 14, 5, 40, 11, 2, 25, 2, 3, 4, 19]
  refine ⟨ds.getD (n - 3781) 0, ?_⟩
  interval_cases n <;> norm_num [ds]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block_3841 (n : ℕ) (lo : 3841 ≤ n) (hi : n ≤ 3900) :
    ∃ d : ℕ, (n ^ 2 + d ^ 2).Prime ∧ d ^ 2 ≤ 16 * (n + 1) := by
  let ds : List ℕ := [
  10, 3, 2, 15, 4, 79, 12, 3, 10, 1, 16, 5, 2, 5, 2, 9, 2, 25, 6, 11,
  14, 7, 2, 5, 8, 29, 8, 47, 16, 1, 26, 5, 28, 5, 12, 5, 22, 3, 4, 13,
  6, 5, 8, 1, 4, 19, 8, 17, 20, 1, 14, 57, 8, 1, 16, 11, 10, 7, 20, 1]
  refine ⟨ds.getD (n - 3841) 0, ?_⟩
  interval_cases n <;> norm_num [ds]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block_3901 (n : ℕ) (lo : 3901 ≤ n) (hi : n ≤ 3960) :
    ∃ d : ℕ, (n ^ 2 + d ^ 2).Prime ∧ d ^ 2 ≤ 16 * (n + 1) := by
  let ds : List ℕ := [
  10, 5, 8, 9, 2, 19, 8, 15, 10, 1, 6, 13, 8, 15, 8, 5, 2, 23, 14, 33,
  50, 5, 8, 1, 6, 15, 2, 15, 20, 43, 6, 7, 32, 9, 14, 5, 8, 13, 74, 7,
  26, 23, 18, 9, 2, 1, 10, 5, 4, 11, 4, 3, 22, 89, 6, 9, 20, 3, 14, 7]
  refine ⟨ds.getD (n - 3901) 0, ?_⟩
  interval_cases n <;> norm_num [ds]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem block_3961 (n : ℕ) (lo : 3961 ≤ n) (hi : n ≤ 4000) :
    ∃ d : ℕ, (n ^ 2 + d ^ 2).Prime ∧ d ^ 2 ≤ 16 * (n + 1) := by
  let ds : List ℕ := [
  10, 3, 28, 9, 4, 1, 12, 3, 34, 3, 16, 5, 8, 5, 8, 5, 2, 7, 10, 7,
  4, 23, 2, 1, 12, 5, 22, 3, 30, 17, 20, 15, 2, 1, 12, 5, 12, 7, 4, 9]
  refine ⟨ds.getD (n - 3961) 0, ?_⟩
  interval_cases n <;> norm_num [ds]

/-- The extension is proved for every integer in this interval. -/
theorem finite_witnesses (n : ℕ) (large : 3000 < n) (small : n ≤ 4000) :
    ∃ d : ℕ, (n ^ 2 + d ^ 2).Prime ∧ d ^ 2 ≤ 16 * (n + 1) := by
  by_cases h0 : n ≤ 3060
  · exact block_3001 n (by omega) h0
  by_cases h60 : n ≤ 3120
  · exact block_3061 n (by omega) h60
  by_cases h120 : n ≤ 3180
  · exact block_3121 n (by omega) h120
  by_cases h180 : n ≤ 3240
  · exact block_3181 n (by omega) h180
  by_cases h240 : n ≤ 3300
  · exact block_3241 n (by omega) h240
  by_cases h300 : n ≤ 3360
  · exact block_3301 n (by omega) h300
  by_cases h360 : n ≤ 3420
  · exact block_3361 n (by omega) h360
  by_cases h420 : n ≤ 3480
  · exact block_3421 n (by omega) h420
  by_cases h480 : n ≤ 3540
  · exact block_3481 n (by omega) h480
  by_cases h540 : n ≤ 3600
  · exact block_3541 n (by omega) h540
  by_cases h600 : n ≤ 3660
  · exact block_3601 n (by omega) h600
  by_cases h660 : n ≤ 3720
  · exact block_3661 n (by omega) h660
  by_cases h720 : n ≤ 3780
  · exact block_3721 n (by omega) h720
  by_cases h780 : n ≤ 3840
  · exact block_3781 n (by omega) h780
  by_cases h840 : n ≤ 3900
  · exact block_3841 n (by omega) h840
  by_cases h900 : n ≤ 3960
  · exact block_3901 n (by omega) h900
  exact block_3961 n (by omega) small

/-- Even inputs in the remaining range, with odd witnesses. -/
def H1 : Prop := ∀ n : ℕ, 4000 < n → Even n →
  ∃ d : ℕ, Odd d ∧ (n ^ 2 + d ^ 2).Prime ∧ d ^ 2 ≤ 16 * (n + 1)

/-- Odd inputs in the remaining range, with even witnesses. -/
def H2 : Prop := ∀ n : ℕ, 4000 < n → Odd n →
  ∃ d : ℕ, Even d ∧ (n ^ 2 + d ^ 2).Prime ∧ d ^ 2 ≤ 16 * (n + 1)

theorem main : H1 → H2 → OMA.R_oeis_a069003_R1.H2 := by
  intro ev od n large
  by_cases small : n ≤ 4000
  · obtain ⟨d, prime, bound⟩ := finite_witnesses n large small
    exact by_witness prime bound
  rcases Nat.even_or_odd n with hn | hn
  · obtain ⟨d, _, prime, bound⟩ := ev n (by omega) hn
    exact by_witness prime bound
  · obtain ⟨d, _, prime, bound⟩ := od n (by omega) hn
    exact by_witness prime bound

end OMA.R_oeis_a069003_R1_H2_R1
