import OMAReductions.R_oeis_a089348_R1

import Mathlib

/-! Verified prime progressions with a coefficient less than the index for 3 through 3000. -/


namespace A089348

/-- Check prime candidates using divisors only up to the integer square root. -/
private def smallPrimeCheck (p : ℕ) : Bool :=
  decide (2 ≤ p) &&
    (List.range (p.sqrt + 1)).all (fun d => decide (d < 2 ∨ p % d ≠ 0))

private theorem smallPrimeCheck_sound {p : ℕ} (h : smallPrimeCheck p = true) : p.Prime := by
  simp only [smallPrimeCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hp, hdivisors⟩ := h
  by_contra hcomposite
  have hfacLe : p.minFac ≤ p.sqrt :=
    Nat.le_sqrt'.mpr (Nat.minFac_sq_le_self (by omega) hcomposite)
  have hfacMem : p.minFac ∈ List.range (p.sqrt + 1) :=
    List.mem_range.mpr (Nat.lt_succ_of_le hfacLe)
  have htested := List.all_eq_true.mp hdivisors p.minFac hfacMem
  simp only [decide_eq_true_eq] at htested
  have hfacTwo : 2 ≤ p.minFac := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
  exact (htested.resolve_left (not_lt_of_ge hfacTwo)) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))


-- A literal keeps each candidate check from unfolding the factorial again.
private def trialFactorial : ℕ := 0x69650a7a1a4e2703280e10f7a97804f9b2f06c0a7b04930efe9cc11f66ce2ce5b2959ca8cba7be18b7c5779e80a504bb9e4632df8a0ba466fbb4271133358393939765fb45ba002498f15f8f5b168a061074181949a3c356fec5becd3bd8cf41b49250239665571aee855e02f6698101a5e78a944a9a5d4d9e6d0da7983b44beecbf8d4e28d7344f59f457bf0eb8e2218e642bac0d63ec257812256fb36716ddd8470552877e1ee0755b74ebec2dbc9620ea1ed6a8720beeda71b1d705d4ee1a6d2d26e05fccc06ca12d4429ecb885fd28a164703bd3c92725a18658fb31322aebad1bcfd7fb0f243469569d9c24cc227c29f40f1cdc80b8cca7d4fb8398f1bd1da004402318c225abf7de237da2e4b02d68ac90a1094124101f6fa4d84d230f554de2af4344f79425da2849f41490381331ecfc78253640fe4784a6e16ae94744951c1c2f30cb90998a721b82af366fb1f4f39aeea911d5f5a51a5ce39d9cfd2835f035625dca45a083eecd6d4c06c2f26d6fab895611f3ff714244ddd3c76efddae087e3828b50823f9b2a8bbd96cda1f018cc38804c6cc8f81a34163f8fc71b410dc36713e512762e6e72344661259260efc463c095060a7e4c8c05ee3741d9bac5bced5685cb8ea3fbe413ca169e32fb231da912540c659373c733ffedb44f77b18405051137d482e497ba6719f05e2ac14619ec495de94e2d079b3f3fd39cc89347d5cb504cdc0f3c2a803aca4248733f5f8117070f7fb63227a393f1e0733da3ab6ca9536f9610954f4857ae2e48eb281e752ead610db8830cde5a525d3a21a8b61a0d2ef94ffd4b22846c51944b7f7634d58c4e8f50865ab785683f03541b4d3bfe198d287366bf62e16aa9f902b636c15d413f22bbc6ce334cb7a9145b7971d332f24b89cc3dd86f02a0067c7c9bdf032c835049a7cc30064261a33b1404c261b71d4f635600f91e771e82a92d6c54aefd20ff3ed8fb8189b0c00eed0521c4dc54323a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem trialFactorial_eq : trialFactorial = Nat.factorial 790 := by
  decide +kernel

private theorem prime_of_trial {p : ℕ} (hp : 790 < p) (hbound : p ≤ 790 ^ 2)
    (hgcd : Nat.gcd p trialFactorial = 1) : p.Prime := by
  by_contra hcomposite
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < p) hcomposite
  have hfacBound : p.minFac ≤ 790 := by
    by_contra h
    have hs := Nat.pow_le_pow_left (show 791 ≤ p.minFac by omega) 2
    norm_num at hs hbound
    omega
  have hfacPrime : p.minFac.Prime := Nat.minFac_prime (by omega : p ≠ 1)
  have hfacTrial : p.minFac ∣ trialFactorial := by
    rw [trialFactorial_eq]
    exact Nat.dvd_factorial hfacPrime.pos hfacBound
  have hfacGcd := Nat.dvd_gcd (Nat.minFac_dvd p) hfacTrial
  rw [hgcd] at hfacGcd
  exact hfacPrime.ne_one (Nat.dvd_one.mp hfacGcd)

/-- Certify primality up to `790²`, using trial division for the small primes in `790!`. -/
def primeCheck (p : ℕ) : Bool :=
  if p ≤ 790 then smallPrimeCheck p
  else decide (p ≤ 790 ^ 2) && (Nat.gcd p trialFactorial == 1)

theorem primeCheck_sound {p : ℕ} (h : primeCheck p = true) : p.Prime := by
  by_cases hp : p ≤ 790
  · exact smallPrimeCheck_sound (by simpa only [primeCheck, if_pos hp] using h)
  · simp only [primeCheck, if_neg hp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact prime_of_trial (lt_of_not_ge hp) h.1 h.2

end A089348

namespace A089348

open OMA.S_oeis_a089348

/-- A positive coefficient smaller than `n` gives a prime below the stated bound. -/
theorem answer_of_witness {n k : ℕ} (hk : 0 < k) (hkn : k < n)
    (hp : Nat.Prime (10 * k * n + 1)) : a n < 10 * n ^ 2 + 1 := by
  have hmem : 10 * k * n + 1 ∈
      {p : ℕ | p.Prime ∧ ∃ j : ℕ, 0 < j ∧ p = 10 * j * n + 1} :=
    ⟨hp, k, hk, rfl⟩
  have hmin : a n ≤ 10 * k * n + 1 := Nat.sInf_le hmem
  have hcoeff : 10 * k < 10 * n := Nat.mul_lt_mul_of_pos_left hkn (by decide)
  have hprod : 10 * k * n < 10 * n * n := Nat.mul_lt_mul_of_pos_right hcoeff (hk.trans hkn)
  rw [pow_two, ← Nat.mul_assoc]
  exact hmin.trans_lt (Nat.add_lt_add_right hprod 1)

/-- Entry `i` gives the coefficient of the witness for `start + i`. -/
def rangeCheck (start : ℕ) (witnesses : List ℕ) : Bool :=
  (witnesses.zipIdx start).all fun (k, n) =>
    decide (0 < k) && (decide (k < n) && primeCheck (10 * k * n + 1))

theorem useRange {start : ℕ} {witnesses : List ℕ}
    (h : rangeCheck start witnesses = true) (i : ℕ) (hi : i < witnesses.length) :
    a (start + i) < 10 * (start + i) ^ 2 + 1 := by
  unfold rangeCheck at h
  have hrows := List.forall_mem_zipIdx.mp (List.all_eq_true.mp h)
  have hrow := hrows i hi
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  exact answer_of_witness hrow.1 hrow.2.1 (primeCheck_sound hrow.2.2)

/-- The chunk starts and lengths cover the interval `[start, finish)`. -/
def rangeCover : ℕ → ℕ → List (ℕ × List ℕ) → Bool
  | start, finish, [] => decide (start = finish)
  | start, finish, (index, entries) :: rest =>
      decide (start = index) && rangeCover (index + entries.length) finish rest

theorem useRanges {chunks : List (ℕ × List ℕ)} {start finish : ℕ}
    (hcover : rangeCover start finish chunks = true)
    (hchecked : ∀ chunk ∈ chunks, rangeCheck chunk.1 chunk.2 = true)
    (n : ℕ) (hstart : start ≤ n) (hfinish : n < finish) : a n < 10 * n ^ 2 + 1 := by
  induction chunks generalizing start with
  | nil =>
    simp only [rangeCover, decide_eq_true_eq] at hcover
    omega
  | cons chunk rest ih =>
    obtain ⟨index, entries⟩ := chunk
    simp only [rangeCover, Bool.and_eq_true, decide_eq_true_eq] at hcover
    obtain ⟨rfl, hrest⟩ := hcover
    by_cases hn : n < start + entries.length
    · have hoffset : n - start < entries.length := by omega
      have hchunk := hchecked (start, entries) (by simp)
      simpa only [Nat.add_sub_of_le hstart] using useRange hchunk (n - start) hoffset
    · exact ih hrest (fun c hc => hchecked c (List.mem_cons_of_mem _ hc)) (by omega)

theorem finite_range_of_checks {chunks : List (ℕ × List ℕ)}
    (hcover : rangeCover 3 3001 chunks = true)
    (hchecked : chunks.all (fun chunk => rangeCheck chunk.1 chunk.2) = true) :
    OMA.R_oeis_a089348_R1.H1 := by
  intro n hn hn'
  exact useRanges hcover (List.all_eq_true.mp hchecked) n (by omega) (by omega)

end A089348

namespace A089348

/-- Least positive multipliers for n = 3 through 66. -/
def witnessChunk00 : List ℕ :=
  [1, 1, 2, 1, 1, 3, 2, 1, 3, 2, 1, 2, 1, 4, 6, 1,
   1, 2, 1, 3, 2, 1, 1, 2, 1, 1, 5, 2, 1, 2, 1, 3,
   2, 5, 4, 2, 3, 1, 2, 1, 1, 2, 4, 1, 2, 7, 1, 6,
   2, 1, 2, 1, 6, 5, 1, 3, 2, 1, 3, 3, 1, 1, 2, 1]

/-- Least positive multipliers for n = 67 through 130. -/
def witnessChunk01 : List ℕ :=
  [3, 2, 1, 1, 3, 3, 9, 2, 1, 1, 3, 3, 3, 2, 1, 1,
   14, 3, 3, 2, 2, 1, 3, 2, 1, 6, 2, 1, 2, 5, 1, 6,
   1, 3, 5, 1, 1, 2, 1, 1, 2, 2, 1, 3, 2, 3, 3, 2,
   1, 5, 1, 1, 2, 1, 3, 2, 1, 7, 9, 2, 4, 6, 1, 1]

/-- Least positive multipliers for n = 131 through 194. -/
def witnessChunk02 : List ℕ :=
  [2, 1, 7, 3, 3, 1, 2, 1, 9, 2, 3, 3, 2, 6, 1, 6,
   1, 1, 5, 2, 1, 2, 1, 3, 3, 2, 1, 5, 2, 1, 2, 1,
   4, 8, 2, 7, 3, 2, 4, 3, 4, 1, 2, 1, 4, 3, 2, 4,
   2, 1, 1, 8, 1, 3, 2, 1, 1, 2, 4, 1, 2, 4, 1, 2]

/-- Least positive multipliers for n = 195 through 258. -/
def witnessChunk03 : List ℕ :=
  [1, 3, 5, 5, 6, 2, 1, 4, 3, 3, 3, 5, 3, 1, 3, 2,
   1, 2, 1, 1, 3, 1, 4, 11, 3, 7, 2, 1, 3, 2, 1, 3,
   5, 1, 3, 8, 1, 3, 3, 1, 1, 2, 1, 1, 6, 2, 1, 5,
   2, 1, 3, 5, 3, 5, 5, 9, 2, 1, 1, 2, 1, 3, 9, 3]

/-- Least positive multipliers for n = 259 through 322. -/
def witnessChunk04 : List ℕ :=
  [1, 5, 6, 1, 2, 2, 3, 15, 1, 9, 2, 3, 1, 2, 1, 1,
   2, 2, 3, 5, 1, 1, 3, 2, 4, 3, 1, 1, 2, 3, 6, 2,
   2, 3, 2, 2, 4, 6, 1, 3, 2, 1, 1, 5, 3, 1, 2, 1,
   4, 3, 5, 4, 2, 1, 3, 3, 2, 4, 3, 1, 1, 3, 2, 1]

/-- Least positive multipliers for n = 323 through 386. -/
def witnessChunk05 : List ℕ :=
  [6, 2, 1, 2, 1, 4, 2, 1, 3, 8, 1, 15, 2, 1, 1, 2,
   1, 7, 8, 2, 4, 3, 7, 1, 5, 2, 1, 2, 1, 4, 9, 1,
   3, 2, 1, 1, 3, 4, 3, 3, 1, 4, 5, 2, 1, 5, 1, 1,
   3, 3, 6, 2, 3, 1, 2, 2, 4, 5, 2, 1, 3, 2, 1, 5]

/-- Least positive multipliers for n = 387 through 450. -/
def witnessChunk06 : List ℕ :=
  [2, 1, 8, 3, 1, 2, 1, 3, 2, 5, 4, 3, 3, 1, 5, 1,
   6, 2, 1, 9, 3, 2, 1, 3, 1, 4, 3, 3, 3, 9, 3, 3,
   8, 1, 1, 5, 1, 1, 2, 1, 1, 3, 2, 6, 9, 2, 4, 2,
   4, 6, 2, 2, 1, 8, 2, 1, 2, 1, 1, 3, 2, 1, 11, 2]

/-- Least positive multipliers for n = 451 through 514. -/
def witnessChunk07 : List ℕ :=
  [4, 2, 3, 6, 5, 1, 3, 2, 1, 4, 2, 1, 4, 2, 1, 6,
   2, 6, 1, 6, 2, 1, 2, 3, 1, 2, 4, 3, 8, 1, 3, 3,
   1, 13, 3, 1, 1, 8, 2, 6, 3, 4, 1, 3, 1, 4, 2, 6,
   4, 11, 1, 1, 2, 3, 1, 5, 2, 1, 2, 1, 3, 3, 3, 6]

/-- Least positive multipliers for n = 515 through 578. -/
def witnessChunk08 : List ℕ :=
  [2, 2, 1, 3, 5, 3, 8, 3, 1, 9, 2, 1, 9, 1, 6, 2,
   7, 9, 3, 5, 1, 5, 3, 1, 2, 4, 3, 9, 1, 1, 11, 3,
   1, 12, 4, 1, 5, 1, 1, 5, 3, 7, 5, 1, 1, 5, 3, 4,
   2, 1, 1, 2, 3, 3, 6, 1, 1, 9, 3, 1, 5, 4, 4, 3]

/-- Least positive multipliers for n = 579 through 642. -/
def witnessChunk09 : List ℕ :=
  [1, 1, 2, 1, 3, 2, 1, 1, 6, 1, 4, 2, 2, 3, 3, 4,
   3, 3, 2, 1, 2, 4, 1, 2, 4, 3, 2, 3, 3, 2, 1, 1,
   11, 1, 1, 2, 1, 3, 5, 3, 7, 2, 1, 1, 3, 6, 6, 6,
   1, 4, 8, 1, 1, 2, 4, 7, 3, 1, 9, 3, 2, 4, 2, 1]

/-- Least positive multipliers for n = 643 through 706. -/
def witnessChunk10 : List ℕ :=
  [10, 8, 1, 3, 2, 1, 1, 2, 3, 1, 6, 4, 1, 2, 1, 1,
   6, 3, 7, 2, 3, 4, 6, 1, 3, 8, 1, 1, 2, 2, 4, 9,
   5, 1, 5, 1, 1, 6, 3, 4, 9, 1, 3, 2, 1, 3, 2, 5,
   1, 2, 5, 6, 2, 1, 1, 11, 1, 1, 3, 3, 6, 2, 4, 9]

/-- Least positive multipliers for n = 707 through 770. -/
def witnessChunk11 : List ℕ :=
  [3, 5, 10, 9, 2, 1, 3, 2, 1, 2, 2, 7, 5, 2, 1, 3,
   2, 4, 3, 7, 7, 2, 3, 4, 2, 1, 1, 6, 1, 7, 2, 5,
   3, 9, 1, 7, 3, 4, 1, 3, 4, 1, 8, 3, 3, 6, 2, 1,
   2, 1, 12, 2, 1, 7, 9, 1, 7, 3, 7, 12, 3, 1, 1, 2]

/-- Least positive multipliers for n = 771 through 834. -/
def witnessChunk12 : List ℕ :=
  [3, 4, 2, 1, 3, 8, 2, 4, 2, 2, 3, 2, 2, 1, 5, 3,
   4, 2, 3, 1, 5, 3, 4, 2, 1, 7, 3, 5, 3, 2, 1, 3,
   2, 3, 3, 3, 2, 1, 6, 1, 1, 12, 3, 3, 2, 1, 1, 2,
   1, 4, 2, 1, 1, 2, 7, 3, 5, 2, 1, 6, 1, 6, 2, 8]

/-- Least positive multipliers for n = 835 through 898. -/
def witnessChunk13 : List ℕ :=
  [6, 5, 2, 4, 3, 4, 4, 3, 1, 3, 2, 1, 3, 11, 2, 1,
   2, 1, 9, 3, 5, 6, 6, 1, 3, 3, 5, 6, 5, 1, 3, 2,
   2, 1, 5, 2, 4, 3, 1, 1, 3, 1, 4, 8, 2, 4, 3, 1,
   1, 2, 4, 1, 5, 2, 12, 3, 3, 15, 5, 1, 1, 2, 1, 6]

/-- Least positive multipliers for n = 899 through 962. -/
def witnessChunk14 : List ℕ :=
  [2, 1, 1, 2, 2, 1, 11, 2, 3, 3, 1, 6, 12, 3, 9, 8,
   1, 1, 2, 1, 4, 2, 3, 1, 2, 1, 3, 2, 2, 1, 5, 3,
   1, 3, 2, 1, 2, 3, 1, 5, 1, 3, 5, 1, 1, 8, 3, 1,
   3, 7, 1, 2, 1, 1, 3, 2, 1, 2, 2, 4, 2, 1, 7, 8]

/-- Least positive multipliers for n = 963 through 1026. -/
def witnessChunk15 : List ℕ :=
  [1, 3, 2, 1, 12, 9, 2, 3, 2, 1, 3, 3, 2, 4, 2, 1,
   1, 3, 1, 6, 2, 2, 1, 3, 1, 3, 3, 1, 7, 2, 1, 1,
   3, 3, 15, 2, 7, 7, 2, 5, 3, 11, 2, 1, 3, 2, 1, 2,
   1, 7, 2, 1, 1, 6, 2, 1, 5, 4, 1, 2, 5, 4, 9, 2]

/-- Least positive multipliers for n = 1027 through 1090. -/
def witnessChunk16 : List ℕ :=
  [1, 3, 3, 1, 3, 1, 1, 2, 3, 3, 20, 4, 1, 6, 3, 4,
   6, 3, 4, 2, 7, 7, 2, 1, 3, 12, 1, 6, 2, 2, 4, 3,
   3, 1, 2, 5, 1, 5, 1, 3, 2, 5, 1, 2, 1, 7, 3, 2,
   3, 2, 1, 1, 3, 2, 18, 5, 1, 9, 2, 1, 3, 5, 1, 9]

/-- Least positive multipliers for n = 1091 through 1154. -/
def witnessChunk17 : List ℕ :=
  [2, 2, 4, 2, 4, 6, 3, 2, 3, 5, 4, 7, 3, 5, 3, 3,
   1, 9, 6, 3, 3, 6, 1, 6, 11, 1, 1, 5, 2, 3, 6, 2,
   13, 2, 1, 1, 2, 4, 3, 5, 1, 1, 8, 4, 1, 2, 2, 3,
   3, 7, 1, 3, 2, 13, 2, 2, 1, 2, 1, 3, 2, 2, 3, 2]

/-- Least positive multipliers for n = 1155 through 1218. -/
def witnessChunk18 : List ℕ :=
  [1, 10, 11, 5, 7, 2, 4, 1, 5, 9, 4, 2, 4, 1, 5, 1,
   7, 5, 1, 3, 3, 3, 3, 2, 2, 1, 5, 1, 1, 3, 14, 4,
   2, 2, 3, 2, 3, 4, 5, 1, 3, 6, 1, 1, 2, 2, 1, 3,
   2, 1, 3, 2, 1, 3, 2, 1, 6, 4, 9, 2, 3, 1, 20, 3]

/-- Least positive multipliers for n = 1219 through 1282. -/
def witnessChunk19 : List ℕ :=
  [3, 5, 1, 10, 3, 1, 1, 3, 4, 1, 3, 1, 3, 8, 5, 3,
   5, 6, 4, 8, 1, 1, 2, 1, 7, 3, 1, 6, 5, 3, 1, 3,
   1, 3, 3, 1, 9, 2, 5, 4, 6, 1, 1, 3, 2, 1, 2, 2,
   1, 6, 11, 18, 6, 1, 9, 6, 4, 3, 2, 1, 1, 2, 2, 1]

/-- Least positive multipliers for n = 1283 through 1346. -/
def witnessChunk20 : List ℕ :=
  [5, 1, 6, 5, 2, 4, 3, 2, 1, 2, 3, 1, 3, 6, 9, 5,
   2, 1, 2, 2, 4, 6, 4, 3, 2, 2, 4, 3, 5, 1, 2, 4,
   1, 2, 1, 3, 5, 6, 3, 8, 11, 1, 2, 5, 6, 2, 1, 3,
   6, 2, 1, 2, 2, 4, 3, 1, 6, 2, 1, 1, 2, 1, 1, 2]

/-- Least positive multipliers for n = 1347 through 1410. -/
def witnessChunk21 : List ℕ :=
  [4, 9, 2, 4, 3, 5, 2, 7, 5, 5, 6, 5, 1, 3, 8, 2,
   4, 2, 4, 7, 3, 1, 1, 5, 1, 1, 8, 2, 1, 3, 2, 1,
   2, 4, 7, 15, 1, 1, 2, 4, 3, 3, 6, 1, 17, 1, 1, 6,
   2, 6, 2, 2, 7, 2, 1, 3, 6, 2, 1, 3, 1, 1, 2, 2]

/-- Least positive multipliers for n = 1411 through 1474. -/
def witnessChunk22 : List ℕ :=
  [3, 9, 3, 7, 3, 6, 4, 5, 3, 6, 14, 1, 4, 8, 1, 4,
   2, 1, 12, 3, 2, 1, 2, 1, 3, 6, 7, 12, 6, 1, 1, 3,
   1, 3, 2, 1, 3, 2, 9, 7, 2, 6, 3, 5, 1, 1, 3, 4,
   1, 2, 2, 1, 3, 7, 3, 6, 5, 3, 3, 2, 3, 6, 1, 1]

/-- Least positive multipliers for n = 1475 through 1538. -/
def witnessChunk23 : List ℕ :=
  [2, 3, 1, 6, 2, 6, 5, 1, 1, 5, 1, 4, 2, 2, 1, 3,
   5, 6, 9, 2, 1, 2, 6, 4, 3, 6, 4, 3, 1, 3, 8, 1,
   7, 2, 1, 1, 18, 1, 1, 6, 4, 1, 2, 3, 4, 5, 3, 7,
   3, 1, 3, 8, 1, 3, 8, 6, 7, 6, 1, 3, 3, 1, 6, 3]

/-- Least positive multipliers for n = 1539 through 1602. -/
def witnessChunk24 : List ℕ :=
  [1, 1, 6, 2, 6, 2, 1, 1, 2, 3, 3, 6, 1, 4, 3, 1,
   1, 2, 7, 1, 2, 1, 3, 3, 17, 1, 6, 1, 1, 3, 4, 4,
   6, 3, 1, 2, 3, 1, 2, 5, 1, 2, 3, 4, 3, 3, 6, 2,
   2, 1, 5, 1, 6, 5, 3, 4, 6, 3, 1, 5, 1, 1, 5, 4]

/-- Least positive multipliers for n = 1603 through 1666. -/
def witnessChunk25 : List ℕ :=
  [3, 3, 5, 1, 2, 12, 1, 6, 1, 10, 2, 1, 4, 2, 2, 3,
   2, 2, 12, 2, 1, 6, 3, 3, 7, 2, 3, 1, 2, 13, 3, 5,
   6, 1, 6, 1, 3, 2, 1, 1, 8, 4, 1, 5, 2, 1, 9, 8,
   3, 5, 5, 4, 14, 1, 3, 2, 2, 3, 3, 5, 1, 3, 1, 1]

/-- Least positive multipliers for n = 1667 through 1730. -/
def witnessChunk26 : List ℕ :=
  [12, 4, 1, 3, 3, 7, 2, 1, 6, 2, 3, 3, 2, 2, 1, 2,
   1, 7, 3, 2, 1, 5, 3, 1, 5, 1, 1, 3, 4, 9, 2, 1,
   3, 3, 1, 1, 2, 1, 3, 8, 2, 3, 5, 7, 7, 3, 2, 3,
   2, 3, 3, 2, 1, 7, 2, 4, 1, 3, 2, 6, 5, 6, 1, 5]

/-- Least positive multipliers for n = 1731 through 1794. -/
def witnessChunk27 : List ℕ :=
  [7, 1, 3, 1, 1, 2, 4, 6, 2, 1, 9, 2, 1, 3, 5, 6,
   1, 2, 1, 3, 11, 3, 4, 2, 1, 4, 2, 1, 6, 2, 2, 3,
   8, 2, 3, 3, 11, 1, 2, 2, 4, 3, 2, 6, 6, 1, 4, 6,
   1, 3, 5, 5, 10, 15, 1, 10, 3, 1, 1, 2, 1, 1, 3, 4]

/-- Least positive multipliers for n = 1795 through 1858. -/
def witnessChunk28 : List ℕ :=
  [7, 3, 1, 1, 6, 3, 6, 8, 2, 1, 3, 1, 6, 2, 6, 9,
   3, 1, 1, 3, 7, 6, 2, 1, 1, 3, 1, 6, 5, 3, 1, 9,
   2, 4, 6, 1, 1, 9, 7, 1, 3, 2, 1, 2, 2, 1, 2, 4,
   3, 6, 1, 1, 3, 1, 4, 3, 2, 1, 2, 1, 4, 3, 3, 9]

/-- Least positive multipliers for n = 1859 through 1922. -/
def witnessChunk29 : List ℕ :=
  [2, 2, 4, 6, 4, 3, 5, 1, 1, 2, 1, 1, 3, 2, 1, 5,
   2, 4, 3, 2, 4, 3, 3, 6, 5, 5, 4, 6, 3, 4, 2, 3,
   1, 11, 2, 3, 9, 6, 3, 3, 5, 1, 8, 4, 1, 11, 1, 9,
   11, 1, 3, 2, 3, 1, 2, 1, 6, 2, 6, 1, 3, 3, 1, 6]

/-- Least positive multipliers for n = 1923 through 1986. -/
def witnessChunk30 : List ℕ :=
  [1, 4, 2, 3, 4, 2, 5, 1, 6, 5, 3, 6, 6, 9, 3, 1,
   1, 5, 2, 1, 2, 1, 4, 2, 1, 3, 8, 1, 4, 2, 1, 1,
   11, 4, 1, 2, 2, 4, 3, 2, 13, 3, 2, 1, 2, 1, 7, 9,
   10, 7, 2, 3, 1, 2, 2, 3, 2, 1, 4, 11, 10, 1, 5, 1]

/-- Least positive multipliers for n = 1987 through 2050. -/
def witnessChunk31 : List ℕ :=
  [3, 2, 1, 4, 2, 2, 3, 8, 2, 1, 12, 5, 1, 8, 1, 1,
   3, 7, 1, 8, 1, 18, 3, 1, 3, 2, 12, 10, 8, 1, 4, 2,
   4, 1, 3, 3, 1, 6, 4, 1, 3, 7, 7, 3, 13, 3, 8, 1,
   3, 8, 7, 3, 9, 2, 1, 2, 1, 1, 5, 3, 7, 2, 3, 6]

/-- Least positive multipliers for n = 2051 through 2114. -/
def witnessChunk32 : List ℕ :=
  [5, 1, 7, 2, 1, 3, 2, 2, 4, 2, 1, 3, 8, 1, 4, 3,
   2, 1, 2, 8, 3, 9, 1, 10, 11, 2, 1, 11, 5, 3, 2, 2,
   6, 2, 4, 3, 6, 2, 4, 2, 3, 1, 3, 4, 3, 5, 2, 1,
   2, 1, 1, 18, 1, 6, 2, 1, 3, 3, 2, 1, 2, 1, 3, 2]

/-- Least positive multipliers for n = 2115 through 2178. -/
def witnessChunk33 : List ℕ :=
  [5, 6, 8, 3, 1, 3, 1, 1, 2, 4, 9, 3, 4, 3, 5, 3,
   9, 2, 8, 1, 2, 3, 6, 11, 1, 1, 2, 2, 7, 5, 2, 3,
   5, 1, 1, 6, 6, 1, 3, 3, 4, 6, 7, 10, 5, 1, 1, 9,
   2, 3, 3, 1, 3, 5, 3, 1, 6, 2, 7, 2, 1, 4, 2, 4]

/-- Least positive multipliers for n = 2179 through 2242. -/
def witnessChunk34 : List ℕ :=
  [3, 5, 7, 1, 2, 1, 1, 2, 1, 1, 2, 2, 1, 3, 4, 6,
   3, 1, 4, 2, 1, 4, 2, 2, 1, 6, 1, 4, 6, 4, 1, 2,
   1, 3, 5, 2, 15, 6, 1, 3, 2, 3, 6, 6, 8, 3, 2, 4,
   1, 3, 1, 6, 2, 2, 6, 3, 2, 6, 2, 1, 1, 6, 3, 3]

/-- Least positive multipliers for n = 2243 through 2306. -/
def witnessChunk35 : List ℕ :=
  [6, 1, 10, 14, 3, 1, 11, 1, 1, 5, 1, 1, 3, 2, 1, 2,
   2, 3, 5, 1, 3, 2, 1, 4, 2, 2, 1, 5, 4, 1, 11, 1,
   1, 3, 2, 4, 3, 5, 1, 2, 3, 3, 9, 1, 1, 8, 5, 1,
   2, 1, 3, 3, 4, 1, 8, 4, 4, 3, 1, 1, 2, 1, 3, 5]

/-- Least positive multipliers for n = 2307 through 2370. -/
def witnessChunk36 : List ℕ :=
  [1, 1, 2, 4, 6, 5, 1, 6, 2, 3, 4, 5, 2, 1, 8, 2,
   3, 5, 1, 7, 5, 6, 1, 2, 1, 1, 3, 2, 3, 9, 1, 3,
   12, 3, 7, 5, 1, 3, 2, 3, 7, 12, 7, 3, 6, 2, 1, 3,
   4, 1, 5, 1, 10, 6, 2, 15, 3, 3, 3, 3, 1, 12, 2, 7]

/-- Least positive multipliers for n = 2371 through 2434. -/
def witnessChunk37 : List ℕ :=
  [4, 2, 3, 1, 2, 1, 10, 3, 2, 1, 12, 5, 1, 2, 2, 4,
   2, 6, 3, 6, 1, 3, 8, 2, 4, 3, 1, 1, 2, 1, 3, 8,
   3, 6, 9, 1, 1, 5, 1, 4, 2, 1, 21, 2, 1, 3, 2, 1,
   15, 5, 7, 3, 5, 2, 1, 15, 2, 1, 3, 3, 3, 11, 2, 10]

/-- Least positive multipliers for n = 2435 through 2498. -/
def witnessChunk38 : List ℕ :=
  [15, 4, 1, 2, 1, 7, 2, 1, 3, 5, 3, 4, 8, 1, 3, 5,
   4, 3, 5, 2, 1, 2, 1, 4, 3, 2, 1, 8, 1, 4, 3, 4,
   1, 5, 1, 3, 3, 3, 6, 2, 6, 4, 3, 1, 7, 5, 4, 1,
   8, 1, 1, 5, 2, 9, 6, 2, 3, 3, 4, 3, 8, 2, 1, 3]

/-- Least positive multipliers for n = 2499 through 2562. -/
def witnessChunk39 : List ℕ :=
  [4, 6, 2, 5, 1, 5, 2, 3, 3, 9, 4, 14, 1, 1, 2, 8,
   6, 2, 1, 3, 3, 4, 10, 2, 2, 3, 8, 1, 4, 6, 2, 1,
   3, 1, 3, 6, 5, 3, 2, 9, 1, 9, 1, 3, 11, 6, 7, 5,
   1, 3, 3, 2, 7, 3, 2, 1, 3, 1, 6, 8, 3, 1, 3, 1]

/-- Least positive multipliers for n = 2563 through 2626. -/
def witnessChunk40 : List ℕ :=
  [7, 5, 8, 9, 2, 2, 4, 3, 2, 4, 2, 1, 4, 2, 1, 6,
   2, 1, 3, 9, 3, 1, 3, 2, 3, 3, 4, 7, 3, 3, 1, 8,
   1, 4, 2, 1, 7, 8, 2, 1, 9, 1, 12, 2, 4, 3, 2, 2,
   1, 8, 5, 1, 2, 1, 1, 2, 3, 4, 9, 5, 3, 3, 1, 1]

/-- Least positive multipliers for n = 2627 through 2690. -/
def witnessChunk41 : List ℕ :=
  [2, 2, 7, 3, 8, 1, 12, 4, 4, 2, 1, 15, 6, 3, 3, 9,
   1, 4, 2, 6, 3, 6, 2, 1, 3, 3, 4, 3, 2, 1, 5, 2,
   1, 2, 4, 3, 9, 1, 7, 8, 4, 1, 2, 1, 1, 2, 1, 3,
   3, 5, 6, 3, 7, 1, 6, 1, 3, 2, 7, 1, 3, 1, 1, 3]

/-- Least positive multipliers for n = 2691 through 2754. -/
def witnessChunk42 : List ℕ :=
  [4, 1, 2, 2, 1, 6, 3, 1, 5, 2, 1, 5, 1, 4, 2, 1,
   7, 8, 1, 4, 3, 5, 13, 3, 6, 7, 5, 2, 1, 2, 1, 4,
   9, 1, 4, 2, 1, 1, 2, 2, 3, 5, 4, 3, 3, 1, 4, 3,
   3, 7, 3, 3, 1, 2, 3, 4, 2, 1, 3, 2, 2, 3, 2, 1]

/-- Least positive multipliers for n = 2755 through 2818. -/
def witnessChunk43 : List ℕ :=
  [1, 9, 4, 1, 6, 2, 1, 5, 1, 10, 5, 3, 4, 5, 1, 1,
   15, 2, 4, 3, 1, 6, 2, 3, 1, 3, 2, 22, 2, 2, 1, 2,
   6, 3, 6, 1, 4, 3, 3, 1, 2, 1, 3, 5, 7, 1, 12, 2,
   1, 2, 1, 3, 3, 1, 4, 6, 1, 4, 3, 3, 1, 3, 9, 1]

/-- Least positive multipliers for n = 2819 through 2882. -/
def witnessChunk44 : List ℕ :=
  [11, 1, 1, 5, 3, 9, 2, 4, 3, 6, 3, 10, 5, 3, 3, 2,
   1, 3, 5, 15, 6, 3, 1, 7, 5, 4, 6, 2, 2, 4, 15, 4,
   3, 2, 9, 1, 15, 7, 1, 6, 1, 7, 2, 1, 1, 20, 2, 1,
   3, 5, 4, 5, 1, 3, 5, 6, 1, 6, 1, 3, 3, 2, 13, 2]

/-- Least positive multipliers for n = 2883 through 2946. -/
def witnessChunk45 : List ℕ :=
  [3, 4, 11, 7, 1, 8, 2, 1, 9, 1, 12, 2, 2, 1, 11, 8,
   7, 11, 4, 1, 2, 3, 3, 3, 3, 6, 5, 1, 7, 5, 1, 3,
   6, 2, 3, 3, 1, 1, 3, 1, 1, 2, 1, 4, 3, 9, 7, 2,
   1, 3, 2, 4, 12, 5, 2, 7, 21, 1, 1, 3, 4, 3, 2, 2]

/-- Least positive multipliers for n = 2947 through 3000. -/
def witnessChunk46 : List ℕ :=
  [3, 5, 3, 1, 2, 4, 1, 9, 3, 3, 2, 1, 3, 3, 1, 3,
   5, 1, 3, 5, 1, 3, 3, 3, 6, 2, 7, 1, 6, 1, 6, 2,
   2, 15, 2, 5, 3, 3, 1, 6, 3, 1, 3, 8, 5, 1, 6, 3,
   10, 2, 4, 4, 2, 3]

/-- Each chunk starts at its listed input n. -/
def witnessChunks : List (ℕ × List ℕ) :=
  [(3, witnessChunk00), (67, witnessChunk01), (131, witnessChunk02),
   (195, witnessChunk03), (259, witnessChunk04), (323, witnessChunk05),
   (387, witnessChunk06), (451, witnessChunk07), (515, witnessChunk08),
   (579, witnessChunk09), (643, witnessChunk10), (707, witnessChunk11),
   (771, witnessChunk12), (835, witnessChunk13), (899, witnessChunk14),
   (963, witnessChunk15), (1027, witnessChunk16), (1091, witnessChunk17),
   (1155, witnessChunk18), (1219, witnessChunk19), (1283, witnessChunk20),
   (1347, witnessChunk21), (1411, witnessChunk22), (1475, witnessChunk23),
   (1539, witnessChunk24), (1603, witnessChunk25), (1667, witnessChunk26),
   (1731, witnessChunk27), (1795, witnessChunk28), (1859, witnessChunk29),
   (1923, witnessChunk30), (1987, witnessChunk31), (2051, witnessChunk32),
   (2115, witnessChunk33), (2179, witnessChunk34), (2243, witnessChunk35),
   (2307, witnessChunk36), (2371, witnessChunk37), (2435, witnessChunk38),
   (2499, witnessChunk39), (2563, witnessChunk40), (2627, witnessChunk41),
   (2691, witnessChunk42), (2755, witnessChunk43), (2819, witnessChunk44),
   (2883, witnessChunk45), (2947, witnessChunk46)]

end A089348

namespace A089348

/- Each computation checks one consecutive block of at most 64 witnesses. -/
private theorem checked_chunk_00 : rangeCheck 3 witnessChunk00 = true := by
  decide +kernel

private theorem checked_chunk_01 : rangeCheck 67 witnessChunk01 = true := by
  decide +kernel

private theorem checked_chunk_02 : rangeCheck 131 witnessChunk02 = true := by
  decide +kernel

private theorem checked_chunk_03 : rangeCheck 195 witnessChunk03 = true := by
  decide +kernel

private theorem checked_chunk_04 : rangeCheck 259 witnessChunk04 = true := by
  decide +kernel

private theorem checked_chunk_05 : rangeCheck 323 witnessChunk05 = true := by
  decide +kernel

private theorem checked_chunk_06 : rangeCheck 387 witnessChunk06 = true := by
  decide +kernel

private theorem checked_chunk_07 : rangeCheck 451 witnessChunk07 = true := by
  decide +kernel

private theorem checked_chunk_08 : rangeCheck 515 witnessChunk08 = true := by
  decide +kernel

private theorem checked_chunk_09 : rangeCheck 579 witnessChunk09 = true := by
  decide +kernel

private theorem checked_chunk_10 : rangeCheck 643 witnessChunk10 = true := by
  decide +kernel

private theorem checked_chunk_11 : rangeCheck 707 witnessChunk11 = true := by
  decide +kernel

private theorem checked_chunk_12 : rangeCheck 771 witnessChunk12 = true := by
  decide +kernel

private theorem checked_chunk_13 : rangeCheck 835 witnessChunk13 = true := by
  decide +kernel

private theorem checked_chunk_14 : rangeCheck 899 witnessChunk14 = true := by
  decide +kernel

private theorem checked_chunk_15 : rangeCheck 963 witnessChunk15 = true := by
  decide +kernel

private theorem checked_chunk_16 : rangeCheck 1027 witnessChunk16 = true := by
  decide +kernel

private theorem checked_chunk_17 : rangeCheck 1091 witnessChunk17 = true := by
  decide +kernel

private theorem checked_chunk_18 : rangeCheck 1155 witnessChunk18 = true := by
  decide +kernel

private theorem checked_chunk_19 : rangeCheck 1219 witnessChunk19 = true := by
  decide +kernel

private theorem checked_chunk_20 : rangeCheck 1283 witnessChunk20 = true := by
  decide +kernel

private theorem checked_chunk_21 : rangeCheck 1347 witnessChunk21 = true := by
  decide +kernel

private theorem checked_chunk_22 : rangeCheck 1411 witnessChunk22 = true := by
  decide +kernel

private theorem checked_chunk_23 : rangeCheck 1475 witnessChunk23 = true := by
  decide +kernel

private theorem checked_chunk_24 : rangeCheck 1539 witnessChunk24 = true := by
  decide +kernel

private theorem checked_chunk_25 : rangeCheck 1603 witnessChunk25 = true := by
  decide +kernel

private theorem checked_chunk_26 : rangeCheck 1667 witnessChunk26 = true := by
  decide +kernel

private theorem checked_chunk_27 : rangeCheck 1731 witnessChunk27 = true := by
  decide +kernel

private theorem checked_chunk_28 : rangeCheck 1795 witnessChunk28 = true := by
  decide +kernel

private theorem checked_chunk_29 : rangeCheck 1859 witnessChunk29 = true := by
  decide +kernel

private theorem checked_chunk_30 : rangeCheck 1923 witnessChunk30 = true := by
  decide +kernel

private theorem checked_chunk_31 : rangeCheck 1987 witnessChunk31 = true := by
  decide +kernel

private theorem checked_chunk_32 : rangeCheck 2051 witnessChunk32 = true := by
  decide +kernel

private theorem checked_chunk_33 : rangeCheck 2115 witnessChunk33 = true := by
  decide +kernel

private theorem checked_chunk_34 : rangeCheck 2179 witnessChunk34 = true := by
  decide +kernel

private theorem checked_chunk_35 : rangeCheck 2243 witnessChunk35 = true := by
  decide +kernel

private theorem checked_chunk_36 : rangeCheck 2307 witnessChunk36 = true := by
  decide +kernel

private theorem checked_chunk_37 : rangeCheck 2371 witnessChunk37 = true := by
  decide +kernel

private theorem checked_chunk_38 : rangeCheck 2435 witnessChunk38 = true := by
  decide +kernel

private theorem checked_chunk_39 : rangeCheck 2499 witnessChunk39 = true := by
  decide +kernel

private theorem checked_chunk_40 : rangeCheck 2563 witnessChunk40 = true := by
  decide +kernel

private theorem checked_chunk_41 : rangeCheck 2627 witnessChunk41 = true := by
  decide +kernel

private theorem checked_chunk_42 : rangeCheck 2691 witnessChunk42 = true := by
  decide +kernel

private theorem checked_chunk_43 : rangeCheck 2755 witnessChunk43 = true := by
  decide +kernel

private theorem checked_chunk_44 : rangeCheck 2819 witnessChunk44 = true := by
  decide +kernel

private theorem checked_chunk_45 : rangeCheck 2883 witnessChunk45 = true := by
  decide +kernel

private theorem checked_chunk_46 : rangeCheck 2947 witnessChunk46 = true := by
  decide +kernel

private theorem coverage_checked : rangeCover 3 3001 witnessChunks = true := by
  decide +kernel

private theorem data_checked :
    witnessChunks.all (fun chunk => rangeCheck chunk.1 chunk.2) = true := by
  simp only [witnessChunks, List.all_cons, List.all_nil, Bool.true_and,
    checked_chunk_00, checked_chunk_01, checked_chunk_02, checked_chunk_03,
    checked_chunk_04, checked_chunk_05, checked_chunk_06, checked_chunk_07,
    checked_chunk_08, checked_chunk_09, checked_chunk_10, checked_chunk_11,
    checked_chunk_12, checked_chunk_13, checked_chunk_14, checked_chunk_15,
    checked_chunk_16, checked_chunk_17, checked_chunk_18, checked_chunk_19,
    checked_chunk_20, checked_chunk_21, checked_chunk_22, checked_chunk_23,
    checked_chunk_24, checked_chunk_25, checked_chunk_26, checked_chunk_27,
    checked_chunk_28, checked_chunk_29, checked_chunk_30, checked_chunk_31,
    checked_chunk_32, checked_chunk_33, checked_chunk_34, checked_chunk_35,
    checked_chunk_36, checked_chunk_37, checked_chunk_38, checked_chunk_39,
    checked_chunk_40, checked_chunk_41, checked_chunk_42, checked_chunk_43,
    checked_chunk_44, checked_chunk_45, checked_chunk_46]

theorem finite_window : OMA.R_oeis_a089348_R1.H1 :=
  finite_range_of_checks coverage_checked data_checked

end A089348

theorem OMA.solution : OMA.R_oeis_a089348_R1.H1 := A089348.finite_window
