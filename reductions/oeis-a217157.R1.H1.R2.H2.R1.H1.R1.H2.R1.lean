import OMAReductions.R_oeis_a217157_R1_H1_R2_H2_R1_H1_R1

/-!
# Repeated decimal digits in powers of multiples of five

Lift the two possible residues of m modulo 2048000000 to 200 classes each.
In 390 of 400 classes, a fixed exponent and digit position work for *every*
member of the class. For 420361421, 20 witnesses repeat ten times to cover all 200 lifts.
Refine the ten remaining lifts of 10761421 by another factor of 25.
This leaves 32 out of 10000 classes modulo 10240000000000. A final
two-digit lift certifies 16 of those 32 classes in their entirety, by
checking a short list of possible digit witnesses for each of 100 lifts.
Thus only 16 classes modulo 10240000000000 still need to be considered.
The two hypotheses cover the residual classes in the lower and upper halves of
the period, respectively.

An entry (k,i) certifies equality at positions i and i+1 from the right.
Indeed a shift of m by a multiple of v changes (5m)^k by
a multiple of 5^k * v. Check divisibility by 10^(i+2) and
that both digits occur already at the smallest representative. An entry
(0,0) signals a residue handled separately.
-/

namespace OMA.R_oeis_a217157_R1_H1_R2_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a217157 (HasRepeatedDigit)
open OMA.R_oeis_a217157_R1 (digit_eq)
open OMA.R_oeis_a217157_R1_H1_R2_H2_R1_H1_R1 (digit_reduce)

private def good (v a : ℕ) (w : ℕ × ℕ) : Bool :=
  let k := w.1
  let i := w.2
  let x := (5 * a) ^ k
  decide (1 ≤ k ∧ k ≤ 15 ∧ 10 ^ (i + 2) ∣ 5 ^ k * v ∧
    10 ^ (i + 1) ≤ x ∧ x / 10 ^ i % 10 = x / 10 ^ (i + 1) % 10)

private theorem lift_digit (m v : ℕ) (w : ℕ × ℕ)
    (hw : good v (m % v) w = true) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * m) ^ k) := by
  obtain ⟨k, i⟩ := w
  simp only [good, decide_eq_true_eq] at hw
  obtain ⟨hk, hu, hd, hs, he⟩ := hw
  have hm : m ≡ m % v [MOD v] := by simp [Nat.ModEq]
  have hc := ((hm.pow k).mul_left' (5 ^ k)).of_dvd hd
  rw [← mul_pow, ← mul_pow] at hc
  have hl : i + 1 < (Nat.digits 10 ((5 * m) ^ k)).length := by
    rw [Nat.lt_digits_length_iff (by decide : 1 < 10)]
    exact hs.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left 5 (Nat.mod_le _ _)) k)
  refine ⟨k, hk, hu, i, hl, ?_⟩
  rw [digit_eq _ _ (by omega), digit_eq _ _ hl,
      digit_reduce _ i (i + 2) (by omega), digit_reduce _ (i + 1) (i + 2) (by omega),
      (show (5 * m) ^ k % 10 ^ (i + 2) =
        (5 * (m % v)) ^ k % 10 ^ (i + 2) from hc),
      ← digit_reduce _ i (i + 2) (by omega), ← digit_reduce _ (i + 1) (i + 2) (by omega)]
  exact he

private def lowerPairs : List (ℕ × ℕ) :=
  [ (11,17), (11,17), (1,6), (1,7), (5,11), (11,17), (4,10), (1,6), (2,8), (3,9),
    (12,18), (6,12), (1,6), (8,13), (4,10), (14,18), (12,18), (1,6), (6,12), (5,11),
    (14,17), (3,9), (1,6), (4,10), (5,11), (0,0), (14,17), (1,6), (1,7), (5,11),
    (14,17), (4,10), (1,6), (2,8), (3,9), (14,18), (6,12), (1,6), (8,13), (4,10),
    (13,18), (0,0), (1,6), (6,12), (5,11), (0,0), (3,9), (1,6), (4,10), (5,11),
    (14,17), (14,18), (1,6), (1,7), (5,11), (14,18), (4,10), (1,6), (2,8), (3,9),
    (12,18), (6,12), (1,6), (8,13), (4,10), (0,0), (12,18), (1,6), (6,12), (5,11),
    (14,17), (3,9), (1,6), (4,10), (5,11), (14,18), (14,17), (1,6), (1,7), (5,11),
    (13,18), (4,10), (1,6), (2,8), (3,9), (0,0), (6,12), (1,6), (8,13), (4,10),
    (14,17), (14,18), (1,6), (6,12), (5,11), (14,18), (3,9), (1,6), (4,10), (5,11),
    (11,17), (11,17), (1,6), (1,7), (5,11), (11,17), (4,10), (1,6), (2,8), (3,9),
    (12,18), (6,12), (1,6), (8,13), (4,10), (14,18), (12,18), (1,6), (6,12), (5,11),
    (13,18), (3,9), (1,6), (4,10), (5,11), (0,0), (14,17), (1,6), (1,7), (5,11),
    (14,17), (4,10), (1,6), (2,8), (3,9), (14,18), (6,12), (1,6), (8,13), (4,10),
    (14,17), (0,0), (1,6), (6,12), (5,11), (0,0), (3,9), (1,6), (4,10), (5,11),
    (14,17), (14,18), (1,6), (1,7), (5,11), (14,18), (4,10), (1,6), (2,8), (3,9),
    (12,18), (6,12), (1,6), (8,13), (4,10), (0,0), (12,18), (1,6), (6,12), (5,11),
    (14,17), (3,9), (1,6), (4,10), (5,11), (14,18), (14,17), (1,6), (1,7), (5,11),
    (14,17), (4,10), (1,6), (2,8), (3,9), (0,0), (6,12), (1,6), (8,13), (4,10),
    (14,17), (14,18), (1,6), (6,12), (5,11), (14,18), (3,9), (1,6), (4,10), (5,11) ]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem lower : ∀ j ∈ List.range 200,
    j ∈ ([25, 41, 45, 65, 85] : List ℕ) ∨
    j ∈ ([125, 141, 145, 165, 185] : List ℕ) ∨
    good 409600000000 (10761421 + 2048000000 * j) (lowerPairs.getD j (0, 0)) = true := by
  decide +kernel

private def upperPairs : List (ℕ × ℕ) :=
  [ (6,11), (7,12), (12,17), (3,8), (2,7), (6,11), (7,12), (11,16), (3,8), (2,7),
    (6,11), (7,12), (12,17), (3,8), (2,7), (6,11), (7,12), (11,16), (3,8), (2,7) ]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 800000 in
private theorem upper : ∀ j ∈ List.range 200,
    good 409600000000 (420361421 + 2048000000 * j) (upperPairs.getD (j % 20) (0, 0)) = true := by
  decide +kernel

private def finePairs : List (ℕ × ℕ) :=
  [ (10,17), (2,9), (3,10), (1,8), (5,13), (10,17), (1,9), (3,10), (1,8), (1,9),
    (8,16), (2,9), (3,10), (1,8), (5,13), (3,11), (2,9), (3,10), (1,8), (5,13),
    (10,17), (2,9), (3,10), (1,8), (2,10), (7,15), (6,14), (5,13), (3,10), (1,9),
    (0,0), (0,0), (1,9), (2,10), (0,0), (1,9), (7,15), (4,12), (3,10), (8,16),
    (2,10), (3,11), (5,13), (3,10), (0,0), (0,0), (0,0), (3,11), (3,10), (0,0),
    (3,10), (1,8), (2,10), (5,13), (4,11), (1,9), (1,8), (0,0), (1,9), (4,11),
    (3,10), (1,8), (4,12), (5,13), (4,11), (3,10), (1,8), (7,15), (5,13), (3,11),
    (2,10), (1,8), (0,0), (5,13), (4,11), (7,14), (4,11), (4,12), (3,10), (2,9),
    (7,14), (4,11), (0,0), (3,10), (2,9), (3,11), (4,11), (0,0), (3,10), (2,9),
    (7,14), (1,9), (6,14), (3,10), (1,9), (7,14), (4,11), (0,0), (2,10), (2,9),
    (2,9), (2,10), (1,9), (1,8), (4,12), (2,9), (10,18), (3,11), (1,8), (9,17),
    (2,9), (10,18), (0,0), (1,8), (0,0), (2,9), (10,18), (6,14), (1,8), (0,0),
    (2,9), (10,18), (0,0), (1,8), (1,9), (1,8), (5,13), (3,11), (2,9), (3,10),
    (1,8), (5,13), (10,17), (2,9), (3,10), (1,8), (2,10), (10,17), (2,9), (3,10),
    (1,8), (5,13), (10,17), (1,9), (3,10), (1,8), (1,9), (8,16), (2,9), (3,10),
    (3,10), (8,16), (2,10), (3,11), (5,13), (3,10), (0,0), (0,0), (0,0), (3,11),
    (3,10), (0,0), (7,15), (6,14), (5,13), (3,10), (1,9), (0,0), (0,0), (1,9),
    (2,10), (0,0), (1,9), (7,15), (4,12), (5,13), (4,11), (3,10), (1,8), (7,15),
    (5,13), (3,11), (2,10), (1,8), (0,0), (5,13), (4,11), (3,10), (1,8), (2,10),
    (5,13), (4,11), (1,9), (1,8), (0,0), (1,9), (4,11), (3,10), (1,8), (4,12),
    (3,10), (2,9), (7,14), (1,9), (6,14), (3,10), (1,9), (7,14), (4,11), (0,0),
    (2,10), (2,9), (7,14), (4,11), (4,12), (3,10), (2,9), (7,14), (4,11), (0,0),
    (3,10), (2,9), (3,11), (4,11), (0,0), (1,8), (0,0), (2,9), (10,18), (6,14),
    (1,8), (0,0), (2,9), (10,18), (0,0), (1,8), (1,9), (2,9), (2,10), (1,9),
    (1,8), (4,12), (2,9), (10,18), (3,11), (1,8), (9,17), (2,9), (10,18), (0,0) ]

private def survivors : List ℕ := [25, 41, 45, 65, 85, 125, 141, 145, 165, 185]

private def witness (j t : ℕ) : ℕ × ℕ :=
  finePairs.getD (survivors.idxOf j * 25 + t) (0, 0)

-- For an index j left by the first two tables, test the next two digits.
private def extraClasses : List ℕ :=
  [385, 1041, 1341, 1541, 1945, 2341, 2465, 2485, 2885, 3541, 3841, 3945, 4241, 4465, 4485, 4965]

private def options : ℕ → List (ℕ × ℕ)
  | 385 => [(12, 20)]
  | 1041 => [(11, 19), (13, 20), (6, 15), (5, 15), (11, 20), (10, 20), (9, 18)]
  | 1341 => [(5, 14)]
  | 1541 => [(14, 20), (11, 19)]
  | 1945 => [(10, 19)]
  | 2341 => [(12, 20)]
  | 2465 => [(12, 20)]
  | 2485 => [(10, 19)]
  | 2885 => [(5, 14)]
  | 3541 => [(12, 20)]
  | 3841 => [(5, 14)]
  | 3945 => [(12, 20)]
  | 4241 => [(10, 19)]
  | 4465 => [(10, 19)]
  | 4485 => [(11, 19), (14, 20)]
  | 4965 => [(9, 18), (4, 13), (7, 16), (1, 10), (6, 15)]
  | _ => []

set_option maxRecDepth 5000 in
set_option maxHeartbeats 5000000 in
private theorem extra : ∀ j ∈ extraClasses, ∀ u ∈ List.range 100,
    (options j).any (good 1024000000000000
      (10761421 + 2048000000 * j + 10240000000000 * u)) = true := by
  decide +kernel

private theorem extra_lift (m : ℕ) (h : m % 2048000000 = 10761421)
    (hj : m / 2048000000 % 5000 ∈ extraClasses) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * m) ^ k) := by
  let u := m / 10240000000000 % 100
  have hu : u ∈ List.range 100 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  obtain ⟨w, _, hw⟩ := List.any_eq_true.mp (extra _ hj u hu)
  apply lift_digit m 1024000000000000 w
  have he : m % 1024000000000000 =
      10761421 + 2048000000 * (m / 2048000000 % 5000) + 10240000000000 * u := by
    dsimp [u]
    omega
  rwa [he]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private theorem fine : ∀ j ∈ survivors, ∀ t ∈ List.range 25,
    j + 200 * t ∈ ([1241, 1385, 1445, 1465, 1741, 1841, 1965, 1985] : List ℕ) ∨
    j + 200 * t ∈ ([3741, 3885, 3965, 4041, 4341, 4445, 4841, 4985] : List ℕ) ∨
    j + 200 * t ∈ extraClasses ∨
    good 10240000000000 (10761421 + 2048000000 * (j + 200 * t)) (witness j t) = true := by
  decide +kernel

/-- The residual lifts in the lower half of the period. -/
def H1 : Prop :=
  ∀ m : ℕ, m % 2048000000 = 10761421 →
    m / 2048000000 % 5000 ∈ ([1241, 1385, 1445, 1465, 1741, 1841, 1965, 1985] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * m) ^ k)

/-- The residual lifts in the upper half of the period. -/
def H2 : Prop :=
  ∀ m : ℕ, m % 2048000000 = 10761421 →
    m / 2048000000 % 5000 ∈ ([3741, 3885, 3965, 4041, 4341, 4445, 4841, 4985] : List ℕ) →
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit ((5 * m) ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a217157_R1_H1_R2_H2_R1_H1_R1.H2 := by
  intro h₁ h₂ m hm
  let j := m / 2048000000 % 200
  have hj : j ∈ List.range 200 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have eq : m % 409600000000 = m % 2048000000 + 2048000000 * j := by
    dsimp [j]
    omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h
  · by_cases rem : j ∈ survivors
    · let t := m / 409600000000 % 25
      have ht : t ∈ List.range 25 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
      have eq' : m / 2048000000 % 5000 = j + 200 * t := by
        dsimp [j, t]
        omega
      rcases fine j rem t ht with e | e | e | e
      · exact h₁ m h (by rwa [eq'])
      · exact h₂ m h (by rwa [eq'])
      · exact extra_lift m h (by rwa [eq'])
      · apply lift_digit m 10240000000000 (witness j t)
        have eq'' : m % 10240000000000 = 10761421 + 2048000000 * (j + 200 * t) := by
          omega
        rwa [eq'']
    · apply lift_digit m 409600000000 (lowerPairs.getD j (0, 0))
      rw [eq, h]
      rcases lower j hj with e | e | e
      · exact (rem (List.mem_append_left [125, 141, 145, 165, 185] e)).elim
      · exact (rem (List.mem_append_right [25, 41, 45, 65, 85] e)).elim
      · exact e
  · apply lift_digit m 409600000000 (upperPairs.getD (j % 20) (0, 0))
    rw [eq, h]
    exact upper j hj

end OMA.R_oeis_a217157_R1_H1_R2_H2_R1_H1_R1_H2_R1
