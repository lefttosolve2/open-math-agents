import OMAReductions.R_oeis_a389835_R1_H2_R1

/-
Copyright (c) 2026 Chris Henson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Henson

Lean Pool. Copyright the Lean Pool contributors and the respective project authors.
Original project: https://github.com/chenson2018/finite-integral-ra
Adapted from LeanPool, FiniteIntegralRelationAlgebras/Cert/{Bits,Popcount}.lean,
revision 55c9ff83fbbe92359b010ae5565b378f31467ee6.
This excerpt uses the population-count results and their prerequisites.
-/
namespace OMA.FibonacciWeight.RACert
/-- All-ones on `2^b` bits. -/
def ones (b : Nat) : Nat := Nat.sub (Nat.pow 2 (Nat.pow 2 b)) 1

/-- Bit `p < 2^b` is set iff bit `i` of `p` is clear: `ones b / (2^(2^i) + 1)`. -/
def maskLo (b i : Nat) : Nat := Nat.div (ones b) (Nat.add (Nat.pow 2 (Nat.pow 2 i)) 1)

theorem ones_eq (b : Nat) : ones b = 2 ^ 2 ^ b - 1 := rfl

theorem maskLo_eq (b i : Nat) : maskLo b i = ones b / (2 ^ 2 ^ i + 1) := rfl

theorem testBit_ones (b p : Nat) : (ones b).testBit p = decide (p < 2 ^ b) := by
  rw [ones_eq, Nat.testBit_two_pow_sub_one]

theorem ones_lt (b : Nat) : ones b < 2 ^ 2 ^ b := by
  have := Nat.two_pow_pos (2 ^ b)
  rw [ones_eq]
  omega

theorem ones_succ (b : Nat) : ones (b + 1) = ones b * (2 ^ 2 ^ b + 1) := by
  have h : 2 ^ 2 ^ (b + 1) = 2 ^ 2 ^ b * 2 ^ 2 ^ b := by
    rw [← pow_add, pow_succ, Nat.mul_two]
  have hpos := Nat.two_pow_pos (2 ^ b)
  rw [ones_eq, ones_eq, h]
  generalize 2 ^ 2 ^ b = N at hpos
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  apply Nat.sub_eq_of_eq_add
  simp only [Nat.add_sub_cancel]
  ring

theorem dvd_ones {b i : Nat} (hi : i < b) : (2 ^ 2 ^ i + 1) ∣ ones b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rw [ones_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · exact Dvd.dvd.mul_right (ih h) _
    · exact Nat.dvd_mul_left _ _

theorem maskLo_self (i : Nat) : maskLo (i + 1) i = ones i := by
  rw [maskLo_eq, ones_succ, Nat.mul_div_cancel _ (Nat.succ_pos _)]

theorem maskLo_succ {b i : Nat} (hi : i < b) :
    maskLo (b + 1) i = maskLo b i * (2 ^ 2 ^ b + 1) := by
  rw [maskLo_eq, maskLo_eq, ones_succ, Nat.mul_comm, Nat.mul_div_assoc _ (dvd_ones hi),
    Nat.mul_comm]

theorem maskLo_le (b i : Nat) : maskLo b i ≤ ones b := Nat.div_le_self _ _

theorem maskLo_lt (b i : Nat) : maskLo b i < 2 ^ 2 ^ b :=
  Nat.lt_of_le_of_lt (maskLo_le b i) (ones_lt b)

theorem testBit_sub_two_pow {b i p : Nat} (hi : i < b) (hp : 2 ^ b ≤ p) :
    (p - 2 ^ b).testBit i = p.testBit i := by
  have h : p = 2 ^ b + (p - 2 ^ b) := by omega
  conv_rhs => rw [h, Nat.testBit_two_pow_add_gt hi]

theorem testBit_maskLo {b i : Nat} (hi : i < b) (p : Nat) :
    (maskLo b i).testBit p = (decide (p < 2 ^ b) && !p.testBit i) := by
  induction b, hi using Nat.le_induction generalizing p with
  | base =>
    have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ]; omega
    rw [maskLo_self, testBit_ones]
    by_cases h1 : p < 2 ^ i
    · have h2 : p < 2 ^ (i + 1) := by omega
      simp [h1, h2, Nat.testBit_lt_two_pow h1]
    · by_cases h2 : p < 2 ^ (i + 1)
      · have h3 : p = 2 ^ i + (p - 2 ^ i) := by omega
        have h4 : p - 2 ^ i < 2 ^ i := by omega
        have h5 : p.testBit i = true := by
          rw [h3, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h4]; rfl
        simp [h1, h2, h5]
      · simp [h1, h2]
  | succ b hb ih =>
    have hpow : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ]; omega
    rw [maskLo_succ hb, Nat.mul_add, Nat.mul_one, Nat.mul_comm,
      Nat.testBit_two_pow_mul_add _ (maskLo_lt b i)]
    split
    · next h =>
      have h' : p < 2 ^ (b + 1) := by omega
      rw [ih]; simp [h, h']
    · next h =>
      rw [ih, testBit_sub_two_pow hb (by omega)]
      congr 1
      simp only [decide_eq_decide]
      omega

/-- The number with base-`2^w` digits `f 0, …, f (n - 1)` (little-endian). -/
def digitVal (w n : Nat) (f : Nat → Nat) : Nat := ∑ k ∈ Finset.range n, f k * 2 ^ (w * k)

theorem digitVal_succ (w n : Nat) (f : Nat → Nat) :
    digitVal w (n + 1) f = 2 ^ (w * n) * f n + digitVal w n f := by
  rw [digitVal, Finset.sum_range_succ, ← digitVal, Nat.add_comm, Nat.mul_comm]

theorem digitVal_lt {w : Nat} {f : Nat → Nat} (hf : ∀ k, f k < 2 ^ w) (n : Nat) :
    digitVal w n f < 2 ^ (w * n) := by
  induction n with
  | zero => simp [digitVal]
  | succ n ih =>
    have h1 : 2 ^ (w * n) * (f n + 1) ≤ 2 ^ (w * n) * 2 ^ w := Nat.mul_le_mul_left _ (hf n)
    rw [digitVal_succ, Nat.mul_succ, pow_add]
    rw [Nat.mul_add, Nat.mul_one] at h1
    omega

theorem testBit_digitVal {w : Nat} (hw : 0 < w) {f : Nat → Nat} (hf : ∀ k, f k < 2 ^ w)
    (n p : Nat) :
    (digitVal w n f).testBit p = (decide (p / w < n) && (f (p / w)).testBit (p % w)) := by
  induction n with
  | zero => simp [digitVal]
  | succ n ih =>
    rw [digitVal_succ, Nat.testBit_two_pow_mul_add _ (digitVal_lt hf n)]
    split
    · next h =>
      have h1 : p / w < n := Nat.div_lt_of_lt_mul h
      have h2 : p / w < n + 1 := by omega
      rw [ih]; simp [h1, h2]
    · next h =>
      have h1 : n ≤ p / w := by
        rw [Nat.le_div_iff_mul_le hw, Nat.mul_comm]; omega
      rcases Nat.eq_or_lt_of_le h1 with h2 | h2
      · have h3 : p - w * n = p % w := by
          have := Nat.div_add_mod p w
          rw [← h2] at this
          omega
        rw [h3, ← h2]; simp
      · have h3 : (n + 1) * w ≤ p := (Nat.le_div_iff_mul_le hw).mp h2
        have h4 : w ≤ p - w * n := by
          rw [Nat.add_mul, Nat.mul_comm] at h3; omega
        have h5 : ¬ p / w < n + 1 := by omega
        rw [Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le (hf n) (Nat.pow_le_pow_right (by omega) h4))]
        simp [h5]

/-- Masking a digit string with `maskLo` (after shifting by `e ≤ 1` digits) keeps every other
digit, widening the digits from `2^j` to `2^(j+1)` bits. -/
theorem digitVal_shiftRight_and_maskLo {b j m e : Nat} (hb : 2 ^ (j + 1) * m = 2 ^ b)
    (hj : j < b) (he : e ≤ 1) {f : Nat → Nat} (hf : ∀ k, f k < 2 ^ 2 ^ j) :
    (digitVal (2 ^ j) (2 * m) f >>> (2 ^ j * e)) &&& maskLo b j =
      digitVal (2 ^ (j + 1)) m (fun k => f (2 * k + e)) := by
  have hw : 0 < 2 ^ j := Nat.two_pow_pos j
  have hw2 : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
  have hf' : ∀ k, f (2 * k + e) < 2 ^ 2 ^ (j + 1) := fun k =>
    Nat.lt_of_lt_of_le (hf _) (Nat.pow_le_pow_right (by omega) (by omega))
  apply Nat.eq_of_testBit_eq
  intro p
  rw [Nat.testBit_and, Nat.testBit_shiftRight, testBit_maskLo hj,
    testBit_digitVal hw hf, testBit_digitVal (Nat.two_pow_pos _) hf',
    Nat.mul_add_div hw, Nat.mul_add_mod, Nat.testBit_eq_decide_div_mod_eq (x := p) (i := j),
    ← hb, hw2, ← Nat.div_div_eq_div_mul, Nat.mod_mul]
  have h1 : decide (p < 2 ^ j * 2 * m) = decide (p / 2 ^ j / 2 < m) := by
    simp only [decide_eq_decide]
    rw [Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by omega), Nat.mul_comm m]
  rw [h1]
  generalize p / 2 ^ j = q
  generalize p % 2 ^ j = r
  rcases Nat.mod_two_eq_zero_or_one q with h | h
  · have h2 : 2 * (q / 2) + e = e + q := by omega
    have h3 : decide (e + q < 2 * m) = decide (q / 2 < m) := by
      simp only [decide_eq_decide]; omega
    rw [h2, h3, h, Nat.mul_zero, Nat.add_zero]
    cases decide (q / 2 < m) <;> cases (f (e + q)).testBit r <;> rfl
  · have h2 : (f (2 * (q / 2) + e)).testBit (r + 2 ^ j * 1) = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (hf _) (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [h, h2]
    simp

theorem sum_range_two_mul (f : Nat → Nat) (m : Nat) :
    ∑ k ∈ Finset.range (2 * m), f k = ∑ k ∈ Finset.range m, (f (2 * k) + f (2 * k + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Nat.add_assoc]

theorem mod_two_pow_eq_digitVal (x n : Nat) :
    x % 2 ^ n = digitVal 1 n (fun k => (x.testBit k).toNat) := by
  induction n with
  | zero => simp [digitVal, Nat.mod_one]
  | succ n ih =>
    rw [digitVal_succ, ← ih, pow_succ, Nat.mod_mul, Nat.toNat_testBit, Nat.one_mul, Nat.add_comm]

/-- One SWAR round: add neighbouring `2^j`-bit fields into `2^(j+1)`-bit fields. -/
def swarStep (b j y : Nat) : Nat :=
  Nat.add (Nat.land y (maskLo b j)) (Nat.land (Nat.shiftRight y (Nat.pow 2 j)) (maskLo b j))

/-- `fuel` SWAR rounds starting at field width `2^j`. -/
def popAux (b : Nat) : (fuel j : Nat) → Nat → Nat
  | 0, _, y => y
  | fuel + 1, j, y => popAux b fuel (Nat.succ j) (swarStep b j y)

/-- SWAR population count of `x < 2^(2^b)`. -/
def popcount (b x : Nat) : Nat := popAux b b 0 x

theorem swarStep_eq (b j y : Nat) :
    swarStep b j y = (y &&& maskLo b j) + ((y >>> 2 ^ j) &&& maskLo b j) := rfl

theorem swarStep_digitVal {b j m : Nat} (hb : 2 ^ (j + 1) * m = 2 ^ b) (hj : j < b)
    {f : Nat → Nat} (hf : ∀ k, f k < 2 ^ 2 ^ j) :
    swarStep b j (digitVal (2 ^ j) (2 * m) f) =
      digitVal (2 ^ (j + 1)) m (fun k => f (2 * k) + f (2 * k + 1)) := by
  have h0 := digitVal_shiftRight_and_maskLo hb hj (e := 0) (by omega) hf
  have h1 := digitVal_shiftRight_and_maskLo hb hj (e := 1) (by omega) hf
  simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.mul_one, Nat.add_zero] at h0 h1
  rw [swarStep_eq, h0, h1]
  simp only [digitVal, ← Finset.sum_add_distrib, Nat.add_mul]

theorem popAux_digitVal {b : Nat} : ∀ (fuel j : Nat) (f : Nat → Nat), j + fuel = b →
    (∀ k, f k < 2 ^ 2 ^ j) →
    popAux b fuel j (digitVal (2 ^ j) (2 ^ fuel) f) = ∑ k ∈ Finset.range (2 ^ fuel), f k
  | 0, j, f, _, _ => by simp [popAux, digitVal]
  | fuel + 1, j, f, h, hf => by
    have hb : 2 ^ (j + 1) * 2 ^ fuel = 2 ^ b := by rw [← pow_add]; congr 1; omega
    have hg : ∀ k, f (2 * k) + f (2 * k + 1) < 2 ^ 2 ^ (j + 1) := fun k => by
      have h1 := hf (2 * k)
      have h2 := hf (2 * k + 1)
      have h3 : 2 ^ 2 ^ (j + 1) = 2 ^ 2 ^ j * 2 ^ 2 ^ j := by
        rw [← pow_add, pow_succ, Nat.mul_two]
      have h4 : 2 ^ 1 ≤ 2 ^ 2 ^ j := Nat.pow_le_pow_right (by omega) (Nat.two_pow_pos j)
      have h5 : 2 ^ 1 * 2 ^ 2 ^ j ≤ 2 ^ 2 ^ j * 2 ^ 2 ^ j := Nat.mul_le_mul_right _ h4
      rw [h3]
      omega
    rw [popAux, pow_succ' 2 fuel, swarStep_digitVal hb (by omega) hf,
      popAux_digitVal fuel (j + 1) _ (by omega) hg, sum_range_two_mul]

theorem popcount_eq {b x : Nat} (hx : x < 2 ^ 2 ^ b) :
    popcount b x = ((Finset.range (2 ^ b)).filter (fun p => x.testBit p)).card := by
  have h := popAux_digitVal (b := b) b 0 (fun k => (x.testBit k).toNat) (by omega)
    (fun k => by cases x.testBit k <;> simp)
  rw [pow_zero, ← mod_two_pow_eq_digitVal, Nat.mod_eq_of_lt hx] at h
  rw [popcount, h, Finset.card_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases x.testBit k <;> rfl

theorem digitVal_add (w n : Nat) (f g : Nat → Nat) :
    digitVal w n f + digitVal w n g = digitVal w n (fun k => f k + g k) := by
  simp only [digitVal, ← Finset.sum_add_distrib, Nat.add_mul]

theorem digitVal_const_mul (w n a : Nat) (f : Nat → Nat) :
    digitVal w n (fun k => a * f k) = a * digitVal w n f := by
  induction n with
  | zero => simp [digitVal]
  | succ n ih => rw [digitVal_succ, digitVal_succ, ih]; ring

/-- Regrouping the digits in pairs. -/
theorem digitVal_two_mul (w m : Nat) (f : Nat → Nat) :
    digitVal w (2 * m) f = digitVal (2 * w) m (fun k => f (2 * k) + 2 ^ w * f (2 * k + 1)) := by
  rw [digitVal, sum_range_two_mul, digitVal]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show w * (2 * k + 1) = 2 * w * k + w by ring, show w * (2 * k) = 2 * w * k by ring, pow_add]
  ring

/-- The digit string with all digits `2 ^ w - 1` is all-ones. -/
theorem digitVal_ones (w n : Nat) : digitVal w n (fun _ => 2 ^ w - 1) = 2 ^ (w * n) - 1 := by
  induction n with
  | zero => simp [digitVal]
  | succ n ih =>
    have h1 := Nat.two_pow_pos w
    have h2 := Nat.two_pow_pos (w * n)
    have h3 : 2 ^ (w * n) ≤ 2 ^ (w * n) * 2 ^ w := Nat.le_mul_of_pos_right _ h1
    rw [digitVal_succ, ih, Nat.mul_succ, pow_add, Nat.mul_sub, Nat.mul_one]
    omega

/-- Shifting a digit string (whose digits vanish from position `n` on) by `e` digits. -/
theorem digitVal_shiftRight {w n : Nat} (hw : 0 < w) {f : Nat → Nat} (hf : ∀ k, f k < 2 ^ w)
    (h0 : ∀ k, n ≤ k → f k = 0) (e : Nat) :
    digitVal w n f >>> (w * e) = digitVal w n (fun k => f (k + e)) := by
  apply Nat.eq_of_testBit_eq
  intro p
  rw [Nat.testBit_shiftRight, testBit_digitVal hw hf, testBit_digitVal hw (fun k => hf _),
    Nat.mul_add_div hw, Nat.mul_add_mod, Nat.add_comm e]
  by_cases h : p / w + e < n
  · have h' : p / w < n := by omega
    simp [h, h']
  · rw [h0 _ (by omega)]
    simp

/-- Reducing a digit string modulo `2 ^ w - 1` adds up its digits. -/
theorem digitVal_mod_two_pow_sub_one (w n : Nat) (f : Nat → Nat) :
    digitVal w n f % (2 ^ w - 1) = (∑ k ∈ Finset.range n, f k) % (2 ^ w - 1) := by
  have hpow : ∀ k, 2 ^ (w * k) % (2 ^ w - 1) = 1 % (2 ^ w - 1) := fun k => by
    have h1 : 2 ^ w % (2 ^ w - 1) = 1 % (2 ^ w - 1) := by
      have h2 : (2 ^ w - 1 + 1) % (2 ^ w - 1) = 1 % (2 ^ w - 1) := Nat.add_mod_left _ _
      have h3 := Nat.two_pow_pos w
      rwa [show 2 ^ w - 1 + 1 = 2 ^ w by omega] at h2
    rw [pow_mul, Nat.pow_mod, h1, ← Nat.pow_mod, one_pow]
  induction n with
  | zero => simp [digitVal]
  | succ n ih =>
    rw [digitVal_succ, Finset.sum_range_succ, Nat.add_mod, Nat.mul_mod, hpow, ← Nat.mul_mod, ih,
      ← Nat.add_mod, Nat.one_mul, Nat.add_comm]

/-- Masking a string of bytes with `0x000000FF…` keeps every fourth byte. -/
theorem digitVal_and_mask32 {n : Nat} {f : Nat → Nat} (hf : ∀ k, f k < 2 ^ 8) :
    digitVal 8 (4 * n) f &&& digitVal 32 n (fun _ => 255) =
      digitVal 32 n (fun k => f (4 * k)) := by
  have hf' : ∀ k, f (4 * k) < 2 ^ 32 := fun k =>
    Nat.lt_of_lt_of_le (hf _) (Nat.pow_le_pow_right (by omega) (by omega))
  have h255 : ∀ q, (255 : Nat).testBit q = decide (q < 8) := fun q =>
    Nat.testBit_two_pow_sub_one 8 q
  apply Nat.eq_of_testBit_eq
  intro p
  rw [Nat.testBit_and, testBit_digitVal (by omega) hf,
    testBit_digitVal (by omega) (fun _ => by omega), testBit_digitVal (by omega) hf', h255]
  by_cases h : p % 32 < 8
  · have h1 : p / 8 = 4 * (p / 32) := by omega
    have h2 : p % 8 = p % 32 := by omega
    have h3 : decide (4 * (p / 32) < 4 * n) = decide (p / 32 < n) := by
      simp only [decide_eq_decide]; omega
    rw [h1, h2, h3, decide_eq_true h]
    cases decide (p / 32 < n) <;> cases (f (4 * (p / 32))).testBit (p % 32) <;> rfl
  · have h1 : (f (4 * (p / 32))).testBit (p % 32) = false :=
      Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (hf _) (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [h, h1]

theorem sum_range_four_mul (f : Nat → Nat) (m : Nat) :
    ∑ k ∈ Finset.range (4 * m), f k =
      ∑ k ∈ Finset.range m, (f (4 * k) + f (4 * k + 1) + (f (4 * k + 2) + f (4 * k + 3))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih]
    omega

/-- The digit function after one SWAR round: sums of neighbouring digits. -/
def pairSum (f : Nat → Nat) : Nat → Nat := fun k => f (2 * k) + f (2 * k + 1)

theorem pairSum_le {f : Nat → Nat} {c : Nat} (hf : ∀ k, f k ≤ c) (k : Nat) :
    pairSum f k ≤ 2 * c := by
  have h1 := hf (2 * k)
  have h2 := hf (2 * k + 1)
  rw [pairSum]
  omega

theorem pairSum_eq_zero {f : Nat → Nat} {n : Nat} (h0 : ∀ k, 2 * n ≤ k → f k = 0) (k : Nat)
    (hk : n ≤ k) : pairSum f k = 0 := by
  rw [pairSum, h0 _ (by omega), h0 _ (by omega)]

theorem sum_pairSum (f : Nat → Nat) (m : Nat) :
    ∑ k ∈ Finset.range m, pairSum f k = ∑ k ∈ Finset.range (2 * m), f k :=
  (sum_range_two_mul f m).symm

/-- The first SWAR round in three operations: `x - ((x >>> 1) &&& 0x5555…)`. -/
def swarStep0 (b x : Nat) : Nat := Nat.sub x (Nat.land (Nat.shiftRight x 1) (maskLo b 0))

theorem swarStep0_digitVal {b m : Nat} (hb : 2 * m = 2 ^ b) (hj : 0 < b) {f : Nat → Nat}
    (hf : ∀ k, f k < 2) :
    swarStep0 b (digitVal 1 (2 * m) f) = digitVal 2 m (pairSum f) := by
  have h1 := digitVal_shiftRight_and_maskLo (b := b) (j := 0) (m := m) (e := 1)
    (by rw [Nat.zero_add, pow_one]; exact hb) hj (Nat.le_refl 1) (f := f) (by simpa using hf)
  simp only [pow_zero, Nat.zero_add, pow_one, Nat.mul_one] at h1
  change digitVal 1 (2 * m) f - ((digitVal 1 (2 * m) f >>> 1) &&& maskLo b 0) = _
  rw [h1]
  apply Nat.sub_eq_of_eq_add
  rw [digitVal_add, digitVal_two_mul]
  simp only [pairSum, Nat.mul_one, pow_one]
  congr 1
  funext k
  omega

/-- A SWAR round in three operations, `(y + (y >>> 2^j)) &&& maskLo b j`, valid as soon as the
sum of two neighbouring `2^j`-bit fields still fits into `2^j` bits. -/
def swarStepC (b j y : Nat) : Nat :=
  Nat.land (Nat.add y (Nat.shiftRight y (Nat.pow 2 j))) (maskLo b j)

theorem swarStepC_digitVal {b j m : Nat} (hb : 2 ^ (j + 1) * m = 2 ^ b) (hj : j < b)
    {f : Nat → Nat} (hf : ∀ k, f k + f (k + 1) < 2 ^ 2 ^ j) (h0 : ∀ k, 2 * m ≤ k → f k = 0) :
    swarStepC b j (digitVal (2 ^ j) (2 * m) f) = digitVal (2 ^ (j + 1)) m (pairSum f) := by
  have hf' : ∀ k, f k < 2 ^ 2 ^ j := fun k => Nat.lt_of_le_of_lt (Nat.le_add_right _ _) (hf k)
  have hs := digitVal_shiftRight (Nat.two_pow_pos j) hf' h0 1
  rw [Nat.mul_one] at hs
  have h := digitVal_shiftRight_and_maskLo hb hj (e := 0) (Nat.zero_le 1) hf
  simp only [Nat.mul_zero, Nat.shiftRight_zero, Nat.add_zero] at h
  change (digitVal (2 ^ j) (2 * m) f + (digitVal (2 ^ j) (2 * m) f >>> 2 ^ j)) &&& maskLo b j = _
  rw [hs, digitVal_add]
  exact h

/-- `y + (y >>> w)`: every `w`-bit field receives the sum of itself and its upper neighbour. -/
def addShift (w y : Nat) : Nat := Nat.add y (Nat.shiftRight y w)

theorem addShift_digitVal {w n : Nat} (hw : 0 < w) {f : Nat → Nat} (hf : ∀ k, f k < 2 ^ w)
    (h0 : ∀ k, n ≤ k → f k = 0) (e : Nat) :
    addShift (w * e) (digitVal w n f) = digitVal w n (fun k => f k + f (k + e)) := by
  change digitVal w n f + (digitVal w n f >>> (w * e)) = _
  rw [digitVal_shiftRight hw hf h0, digitVal_add]

/-- The mask `0x000000FF…` on `2^b` bits (`5 ≤ b`): `ones b / 0x01010101`. -/
def mask32 (b : Nat) : Nat := Nat.div (ones b) 16843009

theorem mask32_eq (c : Nat) : mask32 (c + 5) = digitVal 32 (2 ^ c) (fun _ => 255) := by
  have h1 : ones (c + 5) = 16843009 * digitVal 32 (2 ^ c) (fun _ => 255) := by
    rw [← digitVal_const_mul, ones_eq, pow_add, Nat.mul_comm (2 ^ c)]
    exact (digitVal_ones 32 (2 ^ c)).symm
  change ones (c + 5) / 16843009 = _
  rw [h1, Nat.mul_div_cancel_left _ (by omega)]

/-- Population count of `x < 2^(2^b)` for `5 ≤ b ≤ 31`: three SWAR rounds (to bytes), two
unmasked additions, one mask and one reduction modulo `2^32 - 1`. -/
def popFast (b x : Nat) : Nat :=
  Nat.mod
    (Nat.land (addShift 16 (addShift 8 (swarStepC b 2 (swarStep b 1 (swarStep0 b x)))))
      (mask32 b))
    4294967295

theorem popFast_eq {c x : Nat} (hc : c ≤ 26) (hx : x < 2 ^ 2 ^ (c + 5)) :
    popFast (c + 5) x = popcount (c + 5) x := by
  -- the bits of `x`
  obtain ⟨f0, hf0⟩ : ∃ f0 : Nat → Nat, f0 = fun k => (x.testBit k).toNat := ⟨_, rfl⟩
  have hb0 : ∀ k, f0 k ≤ 1 := fun k => by rw [hf0]; exact Bool.toNat_le _
  have hz0 : ∀ k, 2 ^ (c + 5) ≤ k → f0 k = 0 := fun k hk => by
    rw [hf0]
    simp only [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) hk)),
      Bool.toNat_false]
  have hx0 : x = digitVal 1 (2 ^ (c + 5)) f0 := by
    rw [hf0, ← mod_two_pow_eq_digitVal, Nat.mod_eq_of_lt hx]
  -- the slow count is the sum of the bits, which is at most `2 ^ b < 2 ^ 32 - 1`
  have hpop : popcount (c + 5) x = ∑ k ∈ Finset.range (2 ^ (c + 5)), f0 k := by
    have h := popAux_digitVal (b := c + 5) (c + 5) 0 f0 (by omega)
      (fun k => Nat.lt_of_le_of_lt (hb0 k) (by simp))
    rw [pow_zero, ← hx0] at h
    exact h
  have hlt : popcount (c + 5) x < 4294967295 := by
    have h1 : popcount (c + 5) x ≤ 2 ^ (c + 5) := by
      rw [popcount_eq hx]
      exact Nat.le_trans (Finset.card_filter_le _ _) (Nat.le_of_eq (Finset.card_range _))
    have h2 : 2 ^ (c + 5) ≤ 2 ^ 31 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hm := mask32_eq c
  have hpow : 2 ^ (c + 5) = 2 * (2 * (2 * (4 * 2 ^ c))) := by rw [pow_add]; omega
  generalize 2 ^ c = n at hpow hm
  rw [hpow] at hz0 hx0 hpop
  -- the digits after one, two and three SWAR rounds
  obtain ⟨f1, hf1⟩ : ∃ f1 : Nat → Nat, f1 = pairSum f0 := ⟨_, rfl⟩
  obtain ⟨f2, hf2⟩ : ∃ f2 : Nat → Nat, f2 = pairSum f1 := ⟨_, rfl⟩
  obtain ⟨f3, hf3⟩ : ∃ f3 : Nat → Nat, f3 = pairSum f2 := ⟨_, rfl⟩
  have hb1 : ∀ k, f1 k ≤ 2 := by rw [hf1]; exact pairSum_le hb0
  have hz1 : ∀ k, 2 * (2 * (4 * n)) ≤ k → f1 k = 0 := by rw [hf1]; exact pairSum_eq_zero hz0
  have hb2 : ∀ k, f2 k ≤ 4 := by rw [hf2]; exact pairSum_le hb1
  have hz2 : ∀ k, 2 * (4 * n) ≤ k → f2 k = 0 := by rw [hf2]; exact pairSum_eq_zero hz1
  have hb3 : ∀ k, f3 k ≤ 8 := by rw [hf3]; exact pairSum_le hb2
  have hz3 : ∀ k, 4 * n ≤ k → f3 k = 0 := by rw [hf3]; exact pairSum_eq_zero hz2
  have h1 : swarStep0 (c + 5) x = digitVal 2 (2 * (2 * (4 * n))) f1 := by
    rw [hx0, hf1]
    exact swarStep0_digitVal hpow.symm (by omega) (fun k => Nat.lt_succ_of_le (hb0 k))
  have h2 : swarStep (c + 5) 1 (digitVal 2 (2 * (2 * (4 * n))) f1) =
      digitVal 4 (2 * (4 * n)) f2 := by
    rw [hf2]
    exact swarStep_digitVal (j := 1) (by rw [hpow]; omega) (by omega)
      (fun k => Nat.lt_of_le_of_lt (hb1 k) (by decide))
  have h3 : swarStepC (c + 5) 2 (digitVal 4 (2 * (4 * n)) f2) = digitVal 8 (4 * n) f3 := by
    rw [hf3]
    exact swarStepC_digitVal (j := 2) (by rw [hpow]; omega) (by omega)
      (fun k => Nat.lt_of_le_of_lt (Nat.add_le_add (hb2 k) (hb2 (k + 1))) (by decide)) hz2
  -- two unmasked additions: every byte becomes the sum of four consecutive bytes
  have h4 : addShift 8 (digitVal 8 (4 * n) f3) =
      digitVal 8 (4 * n) (fun k => f3 k + f3 (k + 1)) :=
    addShift_digitVal (w := 8) (by omega) (fun k => Nat.lt_of_le_of_lt (hb3 k) (by decide)) hz3 1
  have h5 : addShift 16 (digitVal 8 (4 * n) (fun k => f3 k + f3 (k + 1))) =
      digitVal 8 (4 * n) (fun k => f3 k + f3 (k + 1) + (f3 (k + 2) + f3 (k + 2 + 1))) :=
    addShift_digitVal (w := 8) (by omega)
      (fun k => Nat.lt_of_le_of_lt (Nat.add_le_add (hb3 k) (hb3 (k + 1))) (by decide))
      (fun k hk => by rw [hz3 k hk, hz3 (k + 1) (by omega)]) 2
  -- keep one byte per 32-bit field and add the fields up
  have h6 : digitVal 8 (4 * n) (fun k => f3 k + f3 (k + 1) + (f3 (k + 2) + f3 (k + 2 + 1))) &&&
      mask32 (c + 5) =
      digitVal 32 n (fun k => f3 (4 * k) + f3 (4 * k + 1) + (f3 (4 * k + 2) + f3 (4 * k + 3))) := by
    rw [hm]
    exact digitVal_and_mask32 (fun k => Nat.lt_of_le_of_lt
      (Nat.add_le_add (Nat.add_le_add (hb3 k) (hb3 (k + 1)))
        (Nat.add_le_add (hb3 (k + 2)) (hb3 (k + 2 + 1)))) (by decide))
  have h7 := digitVal_mod_two_pow_sub_one 32 n
    (fun k => f3 (4 * k) + f3 (4 * k + 1) + (f3 (4 * k + 2) + f3 (4 * k + 3)))
  rw [show 2 ^ 32 - 1 = 4294967295 by decide, ← sum_range_four_mul, hf3, sum_pairSum, hf2,
    sum_pairSum, hf1, sum_pairSum, ← hpop, ← hf1, ← hf2, ← hf3] at h7
  change (addShift 16 (addShift 8 (swarStepC (c + 5) 2 (swarStep (c + 5) 1
    (swarStep0 (c + 5) x)))) &&& mask32 (c + 5)) % 4294967295 = _
  rw [h1, h2, h3, h4, h5, h6, h7, Nat.mod_eq_of_lt hlt]

/-- Population count of `x < 2^(2^b)` with few big operations. -/
def popcountF (b x : Nat) : Nat :=
  bif Bool.and (Nat.ble 5 b) (Nat.ble b 31) then popFast b x else popcount b x

theorem popcountF_eq {b x : Nat} (hx : x < 2 ^ 2 ^ b) : popcountF b x = popcount b x := by
  rw [popcountF]
  cases h : Bool.and (Nat.ble 5 b) (Nat.ble b 31)
  · rfl
  · rw [Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq] at h
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 5 := ⟨b - 5, by omega⟩
    exact popFast_eq (by omega) hx

theorem popcountF_eq_card_filter {b x : Nat} (hx : x < 2 ^ 2 ^ b) :
    popcountF b x = ((Finset.range (2 ^ b)).filter (fun p => x.testBit p)).card := by
  rw [popcountF_eq hx, popcount_eq hx]
end OMA.FibonacciWeight.RACert

namespace OMA.FibonacciWeight

open OMA.S_oeis_a389835

theorem digit_step (n : ℕ) : wt n = n % 2 + wt (n / 2) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [wt]
  · unfold wt
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) hn, List.sum_cons]

theorem weight_count (w n : ℕ) (hn : n < 2^w) :
    wt n = Nat.count (fun i => n.testBit i = true) w := by
  induction w generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, wt]
  | succ w ih =>
    have hd : n / 2 < 2 ^ w := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      simpa [pow_succ] using hn
    have shift (i : ℕ) : (n/2).testBit i = n.testBit (1+i) := by
      simpa [Nat.shiftRight_eq_div_pow] using (Nat.testBit_shiftRight (i := 1) (j := i) n)
    rw [digit_step, ih (n/2) hd, Nat.add_comm w 1,
      Nat.count_add, Nat.count_one, Nat.testBit_zero]
    simp only [shift, decide_eq_true_eq]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

end OMA.FibonacciWeight

namespace OMA.FibonacciWeight

open OMA.S_oeis_a389835

theorem pop_eq_weight (h n : ℕ) (hn : n < 2 ^ 2 ^ h) :
    RACert.popcountF h n = wt n := by
  rw [weight_count _ n hn, Nat.count_eq_card_filter_range]
  exact RACert.popcountF_eq_card_filter hn

def Good (lo hi : ℕ) : Prop :=
  ∀ i : ℕ, lo ≤ i → i < hi → 87 * wt (Nat.fib i) ≤ 32 * i

theorem join {a b c : ℕ} (ab : Good a b) (bc : Good b c) : Good a c := by
  intro i hi hj
  by_cases h : i < b
  · exact ab i hi h
  · exact bc i (by omega) hj

end OMA.FibonacciWeight

namespace OMA.FibonacciWeight

open OMA.S_oeis_a389835

/-- Check consecutive Fibonacci numbers with a width certified for the entire interval. -/
def rawScan (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | t+1, target, a, b => bif Nat.ble (Nat.mul 87 (f a)) target
    then rawScan f t (Nat.add target 32) b (Nat.add a b) else false

def rawCheck (h lo len : ℕ) : Bool :=
  let p := Nat.fastFibAux lo
  rawScan (RACert.popFast h) len (Nat.mul 32 lo) p.1 p.2

theorem fastWeight (h a : ℕ) (hlo : 5 ≤ h) (hhi : h ≤ 31) (ha : a < 2 ^ 2 ^ h) :
    RACert.popFast h a = wt a := by
  rw [← pop_eq_weight h a ha]
  have p : Nat.ble 5 h = true := Nat.ble_eq.mpr hlo
  have q : Nat.ble h 31 = true := Nat.ble_eq.mpr hhi
  simp only [RACert.popcountF,p,q,Bool.and_self,cond_true]

theorem rawSound (h endpt t k : ℕ) (hlo : 5 ≤ h) (hhi : h ≤ 31)
    (hw : Nat.fib endpt < 2 ^ 2 ^ h) (he : k+t ≤ endpt+1)
    (ok : rawScan (RACert.popFast h) t (32*k) (Nat.fib k) (Nat.fib (k+1)) = true) :
    Good k (k+t) := by
  induction t generalizing k with
  | zero => intro i hi hj; omega
  | succ t ih =>
    have hk : k ≤ endpt := by omega
    have ha := (Nat.fib_mono hk).trans_lt hw
    have cur : 87 * RACert.popFast h (Nat.fib k) ≤ 32*k := by
      by_contra hn
      have hb : Nat.ble (Nat.mul 87 (RACert.popFast h (Nat.fib k))) (32*k) = false :=
        Bool.eq_false_iff.mpr (fun h => hn (Nat.ble_eq.mp h))
      simp only [rawScan,hb,cond_false,Bool.false_eq_true] at ok
    have hb : Nat.ble (Nat.mul 87 (RACert.popFast h (Nat.fib k))) (32*k) = true := Nat.ble_eq.mpr cur
    rw [rawScan,hb] at ok
    intro i hi hj
    rcases eq_or_lt_of_le hi with rfl | hl
    · rwa [fastWeight _ _ hlo hhi ha] at cur
    · have later : rawScan (RACert.popFast h) t (32*(k+1)) (Nat.fib (k+1))
          (Nat.fib ((k+1)+1)) = true := by
        change rawScan _ _ _ _ (Nat.fib (k+2)) = true
        rw [Nat.fib_add_two, Nat.mul_add, Nat.mul_one]
        exact ok
      exact ih (k+1) (by omega) later i (by omega) (by omega)

theorem width (h endpt : ℕ) (ok : (Nat.fastFibAux endpt).1 < 2 ^ 2 ^ h) :
    Nat.fib endpt < 2 ^ 2 ^ h := by simpa only [Nat.fastFibAux_eq] using ok

theorem rawBlock (h endpt lo len : ℕ) (hw : Nat.fib endpt < 2 ^ 2 ^ h)
    (he : lo+len ≤ endpt+1) (hlo : 5 ≤ h) (hhi : h ≤ 31) (ok : rawCheck h lo len = true) :
    Good lo (lo+len) := by
  apply rawSound _ _ _ _ hlo hhi hw he
  rw [rawCheck,Nat.fastFibAux_eq] at ok
  exact ok

theorem certified {h endpt : ℕ} (hw : Nat.fib endpt < 2^2^h) (lo len : ℕ)
    (he : lo+len ≤ endpt+1 := by decide) (hlo : 5 ≤ h := by decide)
    (hhi : h ≤ 31 := by decide) (ok : rawCheck h lo len = true := by decide +kernel) :
    Good lo (lo+len) := rawBlock h endpt lo len hw he hlo hhi ok

end OMA.FibonacciWeight

namespace OMA.FibonacciWeight
private theorem w13 : Nat.fib 10510 < 2^2^13 := width 13 _ (by decide +kernel)
private theorem w14 : Nat.fib 22798 < 2^2^14 := width 14 _ (by decide +kernel)
private theorem w15 : Nat.fib 45838 < 2^2^15 := width 15 _ (by decide +kernel)
private theorem w16 : Nat.fib 93454 < 2^2^16 := width 16 _ (by decide +kernel)
private theorem w17 : Nat.fib 187150 < 2^2^17 := width 17 _ (by decide +kernel)
private theorem w18 : Nat.fib 373006 < 2^2^18 := width 18 _ (by decide +kernel)
private theorem w19 : Nat.fib 747790 < 2^2^19 := width 19 _ (by decide +kernel)
private theorem w20 : Nat.fib 1497358 < 2^2^20 := width 20 _ (by decide +kernel)
private theorem w21 : Nat.fib 2995726 < 2^2^21 := width 21 _ (by decide +kernel)
private theorem w22 : Nat.fib 3000000 < 2^2^22 := width 22 _ (by decide +kernel)
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r0 : Good 4367 102671 := by
  have b0 : Good 4367 5903 := certified w13 _ 1536
  have b1 : Good 5903 7439 := certified w13 _ 1536
  have b2 : Good 7439 8975 := certified w13 _ 1536
  have b3 : Good 8975 10511 := certified w13 _ 1536
  have b4 : Good 10511 12047 := certified w14 _ 1536
  have b5 : Good 12047 13583 := certified w14 _ 1536
  have b6 : Good 13583 15119 := certified w14 _ 1536
  have b7 : Good 15119 16655 := certified w14 _ 1536
  have b8 : Good 16655 18191 := certified w14 _ 1536
  have b9 : Good 18191 19727 := certified w14 _ 1536
  have b10 : Good 19727 21263 := certified w14 _ 1536
  have b11 : Good 21263 22799 := certified w14 _ 1536
  have b12 : Good 22799 24335 := certified w15 _ 1536
  have b13 : Good 24335 25871 := certified w15 _ 1536
  have b14 : Good 25871 27407 := certified w15 _ 1536
  have b15 : Good 27407 28943 := certified w15 _ 1536
  have b16 : Good 28943 30479 := certified w15 _ 1536
  have b17 : Good 30479 32015 := certified w15 _ 1536
  have b18 : Good 32015 33551 := certified w15 _ 1536
  have b19 : Good 33551 35087 := certified w15 _ 1536
  have b20 : Good 35087 36623 := certified w15 _ 1536
  have b21 : Good 36623 38159 := certified w15 _ 1536
  have b22 : Good 38159 39695 := certified w15 _ 1536
  have b23 : Good 39695 41231 := certified w15 _ 1536
  have b24 : Good 41231 42767 := certified w15 _ 1536
  have b25 : Good 42767 44303 := certified w15 _ 1536
  have b26 : Good 44303 45839 := certified w15 _ 1536
  have b27 : Good 45839 47375 := certified w16 _ 1536
  have b28 : Good 47375 48911 := certified w16 _ 1536
  have b29 : Good 48911 50447 := certified w16 _ 1536
  have b30 : Good 50447 51983 := certified w16 _ 1536
  have b31 : Good 51983 53519 := certified w16 _ 1536
  have b32 : Good 53519 55055 := certified w16 _ 1536
  have b33 : Good 55055 56591 := certified w16 _ 1536
  have b34 : Good 56591 58127 := certified w16 _ 1536
  have b35 : Good 58127 59663 := certified w16 _ 1536
  have b36 : Good 59663 61199 := certified w16 _ 1536
  have b37 : Good 61199 62735 := certified w16 _ 1536
  have b38 : Good 62735 64271 := certified w16 _ 1536
  have b39 : Good 64271 65807 := certified w16 _ 1536
  have b40 : Good 65807 67343 := certified w16 _ 1536
  have b41 : Good 67343 68879 := certified w16 _ 1536
  have b42 : Good 68879 70415 := certified w16 _ 1536
  have b43 : Good 70415 71951 := certified w16 _ 1536
  have b44 : Good 71951 73487 := certified w16 _ 1536
  have b45 : Good 73487 75023 := certified w16 _ 1536
  have b46 : Good 75023 76559 := certified w16 _ 1536
  have b47 : Good 76559 78095 := certified w16 _ 1536
  have b48 : Good 78095 79631 := certified w16 _ 1536
  have b49 : Good 79631 81167 := certified w16 _ 1536
  have b50 : Good 81167 82703 := certified w16 _ 1536
  have b51 : Good 82703 84239 := certified w16 _ 1536
  have b52 : Good 84239 85775 := certified w16 _ 1536
  have b53 : Good 85775 87311 := certified w16 _ 1536
  have b54 : Good 87311 88847 := certified w16 _ 1536
  have b55 : Good 88847 90383 := certified w16 _ 1536
  have b56 : Good 90383 91919 := certified w16 _ 1536
  have b57 : Good 91919 93455 := certified w16 _ 1536
  have b58 : Good 93455 94991 := certified w17 _ 1536
  have b59 : Good 94991 96527 := certified w17 _ 1536
  have b60 : Good 96527 98063 := certified w17 _ 1536
  have b61 : Good 98063 99599 := certified w17 _ 1536
  have b62 : Good 99599 101135 := certified w17 _ 1536
  have b63 : Good 101135 102671 := certified w17 _ 1536
  exact (join (join (join (join (join (join b0 b1) (join b2 b3)) (join (join b4 b5) (join b6 b7))) (join (join (join b8 b9) (join b10 b11)) (join (join b12 b13) (join b14 b15)))) (join (join (join (join b16 b17) (join b18 b19)) (join (join b20 b21) (join b22 b23))) (join (join (join b24 b25) (join b26 b27)) (join (join b28 b29) (join b30 b31))))) (join (join (join (join (join b32 b33) (join b34 b35)) (join (join b36 b37) (join b38 b39))) (join (join (join b40 b41) (join b42 b43)) (join (join b44 b45) (join b46 b47)))) (join (join (join (join b48 b49) (join b50 b51)) (join (join b52 b53) (join b54 b55))) (join (join (join b56 b57) (join b58 b59)) (join (join b60 b61) (join b62 b63))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r1 : Good 102671 200975 := by
  have b64 : Good 102671 104207 := certified w17 _ 1536
  have b65 : Good 104207 105743 := certified w17 _ 1536
  have b66 : Good 105743 107279 := certified w17 _ 1536
  have b67 : Good 107279 108815 := certified w17 _ 1536
  have b68 : Good 108815 110351 := certified w17 _ 1536
  have b69 : Good 110351 111887 := certified w17 _ 1536
  have b70 : Good 111887 113423 := certified w17 _ 1536
  have b71 : Good 113423 114959 := certified w17 _ 1536
  have b72 : Good 114959 116495 := certified w17 _ 1536
  have b73 : Good 116495 118031 := certified w17 _ 1536
  have b74 : Good 118031 119567 := certified w17 _ 1536
  have b75 : Good 119567 121103 := certified w17 _ 1536
  have b76 : Good 121103 122639 := certified w17 _ 1536
  have b77 : Good 122639 124175 := certified w17 _ 1536
  have b78 : Good 124175 125711 := certified w17 _ 1536
  have b79 : Good 125711 127247 := certified w17 _ 1536
  have b80 : Good 127247 128783 := certified w17 _ 1536
  have b81 : Good 128783 130319 := certified w17 _ 1536
  have b82 : Good 130319 131855 := certified w17 _ 1536
  have b83 : Good 131855 133391 := certified w17 _ 1536
  have b84 : Good 133391 134927 := certified w17 _ 1536
  have b85 : Good 134927 136463 := certified w17 _ 1536
  have b86 : Good 136463 137999 := certified w17 _ 1536
  have b87 : Good 137999 139535 := certified w17 _ 1536
  have b88 : Good 139535 141071 := certified w17 _ 1536
  have b89 : Good 141071 142607 := certified w17 _ 1536
  have b90 : Good 142607 144143 := certified w17 _ 1536
  have b91 : Good 144143 145679 := certified w17 _ 1536
  have b92 : Good 145679 147215 := certified w17 _ 1536
  have b93 : Good 147215 148751 := certified w17 _ 1536
  have b94 : Good 148751 150287 := certified w17 _ 1536
  have b95 : Good 150287 151823 := certified w17 _ 1536
  have b96 : Good 151823 153359 := certified w17 _ 1536
  have b97 : Good 153359 154895 := certified w17 _ 1536
  have b98 : Good 154895 156431 := certified w17 _ 1536
  have b99 : Good 156431 157967 := certified w17 _ 1536
  have b100 : Good 157967 159503 := certified w17 _ 1536
  have b101 : Good 159503 161039 := certified w17 _ 1536
  have b102 : Good 161039 162575 := certified w17 _ 1536
  have b103 : Good 162575 164111 := certified w17 _ 1536
  have b104 : Good 164111 165647 := certified w17 _ 1536
  have b105 : Good 165647 167183 := certified w17 _ 1536
  have b106 : Good 167183 168719 := certified w17 _ 1536
  have b107 : Good 168719 170255 := certified w17 _ 1536
  have b108 : Good 170255 171791 := certified w17 _ 1536
  have b109 : Good 171791 173327 := certified w17 _ 1536
  have b110 : Good 173327 174863 := certified w17 _ 1536
  have b111 : Good 174863 176399 := certified w17 _ 1536
  have b112 : Good 176399 177935 := certified w17 _ 1536
  have b113 : Good 177935 179471 := certified w17 _ 1536
  have b114 : Good 179471 181007 := certified w17 _ 1536
  have b115 : Good 181007 182543 := certified w17 _ 1536
  have b116 : Good 182543 184079 := certified w17 _ 1536
  have b117 : Good 184079 185615 := certified w17 _ 1536
  have b118 : Good 185615 187151 := certified w17 _ 1536
  have b119 : Good 187151 188687 := certified w18 _ 1536
  have b120 : Good 188687 190223 := certified w18 _ 1536
  have b121 : Good 190223 191759 := certified w18 _ 1536
  have b122 : Good 191759 193295 := certified w18 _ 1536
  have b123 : Good 193295 194831 := certified w18 _ 1536
  have b124 : Good 194831 196367 := certified w18 _ 1536
  have b125 : Good 196367 197903 := certified w18 _ 1536
  have b126 : Good 197903 199439 := certified w18 _ 1536
  have b127 : Good 199439 200975 := certified w18 _ 1536
  exact (join (join (join (join (join (join b64 b65) (join b66 b67)) (join (join b68 b69) (join b70 b71))) (join (join (join b72 b73) (join b74 b75)) (join (join b76 b77) (join b78 b79)))) (join (join (join (join b80 b81) (join b82 b83)) (join (join b84 b85) (join b86 b87))) (join (join (join b88 b89) (join b90 b91)) (join (join b92 b93) (join b94 b95))))) (join (join (join (join (join b96 b97) (join b98 b99)) (join (join b100 b101) (join b102 b103))) (join (join (join b104 b105) (join b106 b107)) (join (join b108 b109) (join b110 b111)))) (join (join (join (join b112 b113) (join b114 b115)) (join (join b116 b117) (join b118 b119))) (join (join (join b120 b121) (join b122 b123)) (join (join b124 b125) (join b126 b127))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r2 : Good 200975 299279 := by
  have b128 : Good 200975 202511 := certified w18 _ 1536
  have b129 : Good 202511 204047 := certified w18 _ 1536
  have b130 : Good 204047 205583 := certified w18 _ 1536
  have b131 : Good 205583 207119 := certified w18 _ 1536
  have b132 : Good 207119 208655 := certified w18 _ 1536
  have b133 : Good 208655 210191 := certified w18 _ 1536
  have b134 : Good 210191 211727 := certified w18 _ 1536
  have b135 : Good 211727 213263 := certified w18 _ 1536
  have b136 : Good 213263 214799 := certified w18 _ 1536
  have b137 : Good 214799 216335 := certified w18 _ 1536
  have b138 : Good 216335 217871 := certified w18 _ 1536
  have b139 : Good 217871 219407 := certified w18 _ 1536
  have b140 : Good 219407 220943 := certified w18 _ 1536
  have b141 : Good 220943 222479 := certified w18 _ 1536
  have b142 : Good 222479 224015 := certified w18 _ 1536
  have b143 : Good 224015 225551 := certified w18 _ 1536
  have b144 : Good 225551 227087 := certified w18 _ 1536
  have b145 : Good 227087 228623 := certified w18 _ 1536
  have b146 : Good 228623 230159 := certified w18 _ 1536
  have b147 : Good 230159 231695 := certified w18 _ 1536
  have b148 : Good 231695 233231 := certified w18 _ 1536
  have b149 : Good 233231 234767 := certified w18 _ 1536
  have b150 : Good 234767 236303 := certified w18 _ 1536
  have b151 : Good 236303 237839 := certified w18 _ 1536
  have b152 : Good 237839 239375 := certified w18 _ 1536
  have b153 : Good 239375 240911 := certified w18 _ 1536
  have b154 : Good 240911 242447 := certified w18 _ 1536
  have b155 : Good 242447 243983 := certified w18 _ 1536
  have b156 : Good 243983 245519 := certified w18 _ 1536
  have b157 : Good 245519 247055 := certified w18 _ 1536
  have b158 : Good 247055 248591 := certified w18 _ 1536
  have b159 : Good 248591 250127 := certified w18 _ 1536
  have b160 : Good 250127 251663 := certified w18 _ 1536
  have b161 : Good 251663 253199 := certified w18 _ 1536
  have b162 : Good 253199 254735 := certified w18 _ 1536
  have b163 : Good 254735 256271 := certified w18 _ 1536
  have b164 : Good 256271 257807 := certified w18 _ 1536
  have b165 : Good 257807 259343 := certified w18 _ 1536
  have b166 : Good 259343 260879 := certified w18 _ 1536
  have b167 : Good 260879 262415 := certified w18 _ 1536
  have b168 : Good 262415 263951 := certified w18 _ 1536
  have b169 : Good 263951 265487 := certified w18 _ 1536
  have b170 : Good 265487 267023 := certified w18 _ 1536
  have b171 : Good 267023 268559 := certified w18 _ 1536
  have b172 : Good 268559 270095 := certified w18 _ 1536
  have b173 : Good 270095 271631 := certified w18 _ 1536
  have b174 : Good 271631 273167 := certified w18 _ 1536
  have b175 : Good 273167 274703 := certified w18 _ 1536
  have b176 : Good 274703 276239 := certified w18 _ 1536
  have b177 : Good 276239 277775 := certified w18 _ 1536
  have b178 : Good 277775 279311 := certified w18 _ 1536
  have b179 : Good 279311 280847 := certified w18 _ 1536
  have b180 : Good 280847 282383 := certified w18 _ 1536
  have b181 : Good 282383 283919 := certified w18 _ 1536
  have b182 : Good 283919 285455 := certified w18 _ 1536
  have b183 : Good 285455 286991 := certified w18 _ 1536
  have b184 : Good 286991 288527 := certified w18 _ 1536
  have b185 : Good 288527 290063 := certified w18 _ 1536
  have b186 : Good 290063 291599 := certified w18 _ 1536
  have b187 : Good 291599 293135 := certified w18 _ 1536
  have b188 : Good 293135 294671 := certified w18 _ 1536
  have b189 : Good 294671 296207 := certified w18 _ 1536
  have b190 : Good 296207 297743 := certified w18 _ 1536
  have b191 : Good 297743 299279 := certified w18 _ 1536
  exact (join (join (join (join (join (join b128 b129) (join b130 b131)) (join (join b132 b133) (join b134 b135))) (join (join (join b136 b137) (join b138 b139)) (join (join b140 b141) (join b142 b143)))) (join (join (join (join b144 b145) (join b146 b147)) (join (join b148 b149) (join b150 b151))) (join (join (join b152 b153) (join b154 b155)) (join (join b156 b157) (join b158 b159))))) (join (join (join (join (join b160 b161) (join b162 b163)) (join (join b164 b165) (join b166 b167))) (join (join (join b168 b169) (join b170 b171)) (join (join b172 b173) (join b174 b175)))) (join (join (join (join b176 b177) (join b178 b179)) (join (join b180 b181) (join b182 b183))) (join (join (join b184 b185) (join b186 b187)) (join (join b188 b189) (join b190 b191))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r3 : Good 299279 397583 := by
  have b192 : Good 299279 300815 := certified w18 _ 1536
  have b193 : Good 300815 302351 := certified w18 _ 1536
  have b194 : Good 302351 303887 := certified w18 _ 1536
  have b195 : Good 303887 305423 := certified w18 _ 1536
  have b196 : Good 305423 306959 := certified w18 _ 1536
  have b197 : Good 306959 308495 := certified w18 _ 1536
  have b198 : Good 308495 310031 := certified w18 _ 1536
  have b199 : Good 310031 311567 := certified w18 _ 1536
  have b200 : Good 311567 313103 := certified w18 _ 1536
  have b201 : Good 313103 314639 := certified w18 _ 1536
  have b202 : Good 314639 316175 := certified w18 _ 1536
  have b203 : Good 316175 317711 := certified w18 _ 1536
  have b204 : Good 317711 319247 := certified w18 _ 1536
  have b205 : Good 319247 320783 := certified w18 _ 1536
  have b206 : Good 320783 322319 := certified w18 _ 1536
  have b207 : Good 322319 323855 := certified w18 _ 1536
  have b208 : Good 323855 325391 := certified w18 _ 1536
  have b209 : Good 325391 326927 := certified w18 _ 1536
  have b210 : Good 326927 328463 := certified w18 _ 1536
  have b211 : Good 328463 329999 := certified w18 _ 1536
  have b212 : Good 329999 331535 := certified w18 _ 1536
  have b213 : Good 331535 333071 := certified w18 _ 1536
  have b214 : Good 333071 334607 := certified w18 _ 1536
  have b215 : Good 334607 336143 := certified w18 _ 1536
  have b216 : Good 336143 337679 := certified w18 _ 1536
  have b217 : Good 337679 339215 := certified w18 _ 1536
  have b218 : Good 339215 340751 := certified w18 _ 1536
  have b219 : Good 340751 342287 := certified w18 _ 1536
  have b220 : Good 342287 343823 := certified w18 _ 1536
  have b221 : Good 343823 345359 := certified w18 _ 1536
  have b222 : Good 345359 346895 := certified w18 _ 1536
  have b223 : Good 346895 348431 := certified w18 _ 1536
  have b224 : Good 348431 349967 := certified w18 _ 1536
  have b225 : Good 349967 351503 := certified w18 _ 1536
  have b226 : Good 351503 353039 := certified w18 _ 1536
  have b227 : Good 353039 354575 := certified w18 _ 1536
  have b228 : Good 354575 356111 := certified w18 _ 1536
  have b229 : Good 356111 357647 := certified w18 _ 1536
  have b230 : Good 357647 359183 := certified w18 _ 1536
  have b231 : Good 359183 360719 := certified w18 _ 1536
  have b232 : Good 360719 362255 := certified w18 _ 1536
  have b233 : Good 362255 363791 := certified w18 _ 1536
  have b234 : Good 363791 365327 := certified w18 _ 1536
  have b235 : Good 365327 366863 := certified w18 _ 1536
  have b236 : Good 366863 368399 := certified w18 _ 1536
  have b237 : Good 368399 369935 := certified w18 _ 1536
  have b238 : Good 369935 371471 := certified w18 _ 1536
  have b239 : Good 371471 373007 := certified w18 _ 1536
  have b240 : Good 373007 374543 := certified w19 _ 1536
  have b241 : Good 374543 376079 := certified w19 _ 1536
  have b242 : Good 376079 377615 := certified w19 _ 1536
  have b243 : Good 377615 379151 := certified w19 _ 1536
  have b244 : Good 379151 380687 := certified w19 _ 1536
  have b245 : Good 380687 382223 := certified w19 _ 1536
  have b246 : Good 382223 383759 := certified w19 _ 1536
  have b247 : Good 383759 385295 := certified w19 _ 1536
  have b248 : Good 385295 386831 := certified w19 _ 1536
  have b249 : Good 386831 388367 := certified w19 _ 1536
  have b250 : Good 388367 389903 := certified w19 _ 1536
  have b251 : Good 389903 391439 := certified w19 _ 1536
  have b252 : Good 391439 392975 := certified w19 _ 1536
  have b253 : Good 392975 394511 := certified w19 _ 1536
  have b254 : Good 394511 396047 := certified w19 _ 1536
  have b255 : Good 396047 397583 := certified w19 _ 1536
  exact (join (join (join (join (join (join b192 b193) (join b194 b195)) (join (join b196 b197) (join b198 b199))) (join (join (join b200 b201) (join b202 b203)) (join (join b204 b205) (join b206 b207)))) (join (join (join (join b208 b209) (join b210 b211)) (join (join b212 b213) (join b214 b215))) (join (join (join b216 b217) (join b218 b219)) (join (join b220 b221) (join b222 b223))))) (join (join (join (join (join b224 b225) (join b226 b227)) (join (join b228 b229) (join b230 b231))) (join (join (join b232 b233) (join b234 b235)) (join (join b236 b237) (join b238 b239)))) (join (join (join (join b240 b241) (join b242 b243)) (join (join b244 b245) (join b246 b247))) (join (join (join b248 b249) (join b250 b251)) (join (join b252 b253) (join b254 b255))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r4 : Good 397583 495887 := by
  have b256 : Good 397583 399119 := certified w19 _ 1536
  have b257 : Good 399119 400655 := certified w19 _ 1536
  have b258 : Good 400655 402191 := certified w19 _ 1536
  have b259 : Good 402191 403727 := certified w19 _ 1536
  have b260 : Good 403727 405263 := certified w19 _ 1536
  have b261 : Good 405263 406799 := certified w19 _ 1536
  have b262 : Good 406799 408335 := certified w19 _ 1536
  have b263 : Good 408335 409871 := certified w19 _ 1536
  have b264 : Good 409871 411407 := certified w19 _ 1536
  have b265 : Good 411407 412943 := certified w19 _ 1536
  have b266 : Good 412943 414479 := certified w19 _ 1536
  have b267 : Good 414479 416015 := certified w19 _ 1536
  have b268 : Good 416015 417551 := certified w19 _ 1536
  have b269 : Good 417551 419087 := certified w19 _ 1536
  have b270 : Good 419087 420623 := certified w19 _ 1536
  have b271 : Good 420623 422159 := certified w19 _ 1536
  have b272 : Good 422159 423695 := certified w19 _ 1536
  have b273 : Good 423695 425231 := certified w19 _ 1536
  have b274 : Good 425231 426767 := certified w19 _ 1536
  have b275 : Good 426767 428303 := certified w19 _ 1536
  have b276 : Good 428303 429839 := certified w19 _ 1536
  have b277 : Good 429839 431375 := certified w19 _ 1536
  have b278 : Good 431375 432911 := certified w19 _ 1536
  have b279 : Good 432911 434447 := certified w19 _ 1536
  have b280 : Good 434447 435983 := certified w19 _ 1536
  have b281 : Good 435983 437519 := certified w19 _ 1536
  have b282 : Good 437519 439055 := certified w19 _ 1536
  have b283 : Good 439055 440591 := certified w19 _ 1536
  have b284 : Good 440591 442127 := certified w19 _ 1536
  have b285 : Good 442127 443663 := certified w19 _ 1536
  have b286 : Good 443663 445199 := certified w19 _ 1536
  have b287 : Good 445199 446735 := certified w19 _ 1536
  have b288 : Good 446735 448271 := certified w19 _ 1536
  have b289 : Good 448271 449807 := certified w19 _ 1536
  have b290 : Good 449807 451343 := certified w19 _ 1536
  have b291 : Good 451343 452879 := certified w19 _ 1536
  have b292 : Good 452879 454415 := certified w19 _ 1536
  have b293 : Good 454415 455951 := certified w19 _ 1536
  have b294 : Good 455951 457487 := certified w19 _ 1536
  have b295 : Good 457487 459023 := certified w19 _ 1536
  have b296 : Good 459023 460559 := certified w19 _ 1536
  have b297 : Good 460559 462095 := certified w19 _ 1536
  have b298 : Good 462095 463631 := certified w19 _ 1536
  have b299 : Good 463631 465167 := certified w19 _ 1536
  have b300 : Good 465167 466703 := certified w19 _ 1536
  have b301 : Good 466703 468239 := certified w19 _ 1536
  have b302 : Good 468239 469775 := certified w19 _ 1536
  have b303 : Good 469775 471311 := certified w19 _ 1536
  have b304 : Good 471311 472847 := certified w19 _ 1536
  have b305 : Good 472847 474383 := certified w19 _ 1536
  have b306 : Good 474383 475919 := certified w19 _ 1536
  have b307 : Good 475919 477455 := certified w19 _ 1536
  have b308 : Good 477455 478991 := certified w19 _ 1536
  have b309 : Good 478991 480527 := certified w19 _ 1536
  have b310 : Good 480527 482063 := certified w19 _ 1536
  have b311 : Good 482063 483599 := certified w19 _ 1536
  have b312 : Good 483599 485135 := certified w19 _ 1536
  have b313 : Good 485135 486671 := certified w19 _ 1536
  have b314 : Good 486671 488207 := certified w19 _ 1536
  have b315 : Good 488207 489743 := certified w19 _ 1536
  have b316 : Good 489743 491279 := certified w19 _ 1536
  have b317 : Good 491279 492815 := certified w19 _ 1536
  have b318 : Good 492815 494351 := certified w19 _ 1536
  have b319 : Good 494351 495887 := certified w19 _ 1536
  exact (join (join (join (join (join (join b256 b257) (join b258 b259)) (join (join b260 b261) (join b262 b263))) (join (join (join b264 b265) (join b266 b267)) (join (join b268 b269) (join b270 b271)))) (join (join (join (join b272 b273) (join b274 b275)) (join (join b276 b277) (join b278 b279))) (join (join (join b280 b281) (join b282 b283)) (join (join b284 b285) (join b286 b287))))) (join (join (join (join (join b288 b289) (join b290 b291)) (join (join b292 b293) (join b294 b295))) (join (join (join b296 b297) (join b298 b299)) (join (join b300 b301) (join b302 b303)))) (join (join (join (join b304 b305) (join b306 b307)) (join (join b308 b309) (join b310 b311))) (join (join (join b312 b313) (join b314 b315)) (join (join b316 b317) (join b318 b319))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r5 : Good 495887 594191 := by
  have b320 : Good 495887 497423 := certified w19 _ 1536
  have b321 : Good 497423 498959 := certified w19 _ 1536
  have b322 : Good 498959 500495 := certified w19 _ 1536
  have b323 : Good 500495 502031 := certified w19 _ 1536
  have b324 : Good 502031 503567 := certified w19 _ 1536
  have b325 : Good 503567 505103 := certified w19 _ 1536
  have b326 : Good 505103 506639 := certified w19 _ 1536
  have b327 : Good 506639 508175 := certified w19 _ 1536
  have b328 : Good 508175 509711 := certified w19 _ 1536
  have b329 : Good 509711 511247 := certified w19 _ 1536
  have b330 : Good 511247 512783 := certified w19 _ 1536
  have b331 : Good 512783 514319 := certified w19 _ 1536
  have b332 : Good 514319 515855 := certified w19 _ 1536
  have b333 : Good 515855 517391 := certified w19 _ 1536
  have b334 : Good 517391 518927 := certified w19 _ 1536
  have b335 : Good 518927 520463 := certified w19 _ 1536
  have b336 : Good 520463 521999 := certified w19 _ 1536
  have b337 : Good 521999 523535 := certified w19 _ 1536
  have b338 : Good 523535 525071 := certified w19 _ 1536
  have b339 : Good 525071 526607 := certified w19 _ 1536
  have b340 : Good 526607 528143 := certified w19 _ 1536
  have b341 : Good 528143 529679 := certified w19 _ 1536
  have b342 : Good 529679 531215 := certified w19 _ 1536
  have b343 : Good 531215 532751 := certified w19 _ 1536
  have b344 : Good 532751 534287 := certified w19 _ 1536
  have b345 : Good 534287 535823 := certified w19 _ 1536
  have b346 : Good 535823 537359 := certified w19 _ 1536
  have b347 : Good 537359 538895 := certified w19 _ 1536
  have b348 : Good 538895 540431 := certified w19 _ 1536
  have b349 : Good 540431 541967 := certified w19 _ 1536
  have b350 : Good 541967 543503 := certified w19 _ 1536
  have b351 : Good 543503 545039 := certified w19 _ 1536
  have b352 : Good 545039 546575 := certified w19 _ 1536
  have b353 : Good 546575 548111 := certified w19 _ 1536
  have b354 : Good 548111 549647 := certified w19 _ 1536
  have b355 : Good 549647 551183 := certified w19 _ 1536
  have b356 : Good 551183 552719 := certified w19 _ 1536
  have b357 : Good 552719 554255 := certified w19 _ 1536
  have b358 : Good 554255 555791 := certified w19 _ 1536
  have b359 : Good 555791 557327 := certified w19 _ 1536
  have b360 : Good 557327 558863 := certified w19 _ 1536
  have b361 : Good 558863 560399 := certified w19 _ 1536
  have b362 : Good 560399 561935 := certified w19 _ 1536
  have b363 : Good 561935 563471 := certified w19 _ 1536
  have b364 : Good 563471 565007 := certified w19 _ 1536
  have b365 : Good 565007 566543 := certified w19 _ 1536
  have b366 : Good 566543 568079 := certified w19 _ 1536
  have b367 : Good 568079 569615 := certified w19 _ 1536
  have b368 : Good 569615 571151 := certified w19 _ 1536
  have b369 : Good 571151 572687 := certified w19 _ 1536
  have b370 : Good 572687 574223 := certified w19 _ 1536
  have b371 : Good 574223 575759 := certified w19 _ 1536
  have b372 : Good 575759 577295 := certified w19 _ 1536
  have b373 : Good 577295 578831 := certified w19 _ 1536
  have b374 : Good 578831 580367 := certified w19 _ 1536
  have b375 : Good 580367 581903 := certified w19 _ 1536
  have b376 : Good 581903 583439 := certified w19 _ 1536
  have b377 : Good 583439 584975 := certified w19 _ 1536
  have b378 : Good 584975 586511 := certified w19 _ 1536
  have b379 : Good 586511 588047 := certified w19 _ 1536
  have b380 : Good 588047 589583 := certified w19 _ 1536
  have b381 : Good 589583 591119 := certified w19 _ 1536
  have b382 : Good 591119 592655 := certified w19 _ 1536
  have b383 : Good 592655 594191 := certified w19 _ 1536
  exact (join (join (join (join (join (join b320 b321) (join b322 b323)) (join (join b324 b325) (join b326 b327))) (join (join (join b328 b329) (join b330 b331)) (join (join b332 b333) (join b334 b335)))) (join (join (join (join b336 b337) (join b338 b339)) (join (join b340 b341) (join b342 b343))) (join (join (join b344 b345) (join b346 b347)) (join (join b348 b349) (join b350 b351))))) (join (join (join (join (join b352 b353) (join b354 b355)) (join (join b356 b357) (join b358 b359))) (join (join (join b360 b361) (join b362 b363)) (join (join b364 b365) (join b366 b367)))) (join (join (join (join b368 b369) (join b370 b371)) (join (join b372 b373) (join b374 b375))) (join (join (join b376 b377) (join b378 b379)) (join (join b380 b381) (join b382 b383))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r6 : Good 594191 692495 := by
  have b384 : Good 594191 595727 := certified w19 _ 1536
  have b385 : Good 595727 597263 := certified w19 _ 1536
  have b386 : Good 597263 598799 := certified w19 _ 1536
  have b387 : Good 598799 600335 := certified w19 _ 1536
  have b388 : Good 600335 601871 := certified w19 _ 1536
  have b389 : Good 601871 603407 := certified w19 _ 1536
  have b390 : Good 603407 604943 := certified w19 _ 1536
  have b391 : Good 604943 606479 := certified w19 _ 1536
  have b392 : Good 606479 608015 := certified w19 _ 1536
  have b393 : Good 608015 609551 := certified w19 _ 1536
  have b394 : Good 609551 611087 := certified w19 _ 1536
  have b395 : Good 611087 612623 := certified w19 _ 1536
  have b396 : Good 612623 614159 := certified w19 _ 1536
  have b397 : Good 614159 615695 := certified w19 _ 1536
  have b398 : Good 615695 617231 := certified w19 _ 1536
  have b399 : Good 617231 618767 := certified w19 _ 1536
  have b400 : Good 618767 620303 := certified w19 _ 1536
  have b401 : Good 620303 621839 := certified w19 _ 1536
  have b402 : Good 621839 623375 := certified w19 _ 1536
  have b403 : Good 623375 624911 := certified w19 _ 1536
  have b404 : Good 624911 626447 := certified w19 _ 1536
  have b405 : Good 626447 627983 := certified w19 _ 1536
  have b406 : Good 627983 629519 := certified w19 _ 1536
  have b407 : Good 629519 631055 := certified w19 _ 1536
  have b408 : Good 631055 632591 := certified w19 _ 1536
  have b409 : Good 632591 634127 := certified w19 _ 1536
  have b410 : Good 634127 635663 := certified w19 _ 1536
  have b411 : Good 635663 637199 := certified w19 _ 1536
  have b412 : Good 637199 638735 := certified w19 _ 1536
  have b413 : Good 638735 640271 := certified w19 _ 1536
  have b414 : Good 640271 641807 := certified w19 _ 1536
  have b415 : Good 641807 643343 := certified w19 _ 1536
  have b416 : Good 643343 644879 := certified w19 _ 1536
  have b417 : Good 644879 646415 := certified w19 _ 1536
  have b418 : Good 646415 647951 := certified w19 _ 1536
  have b419 : Good 647951 649487 := certified w19 _ 1536
  have b420 : Good 649487 651023 := certified w19 _ 1536
  have b421 : Good 651023 652559 := certified w19 _ 1536
  have b422 : Good 652559 654095 := certified w19 _ 1536
  have b423 : Good 654095 655631 := certified w19 _ 1536
  have b424 : Good 655631 657167 := certified w19 _ 1536
  have b425 : Good 657167 658703 := certified w19 _ 1536
  have b426 : Good 658703 660239 := certified w19 _ 1536
  have b427 : Good 660239 661775 := certified w19 _ 1536
  have b428 : Good 661775 663311 := certified w19 _ 1536
  have b429 : Good 663311 664847 := certified w19 _ 1536
  have b430 : Good 664847 666383 := certified w19 _ 1536
  have b431 : Good 666383 667919 := certified w19 _ 1536
  have b432 : Good 667919 669455 := certified w19 _ 1536
  have b433 : Good 669455 670991 := certified w19 _ 1536
  have b434 : Good 670991 672527 := certified w19 _ 1536
  have b435 : Good 672527 674063 := certified w19 _ 1536
  have b436 : Good 674063 675599 := certified w19 _ 1536
  have b437 : Good 675599 677135 := certified w19 _ 1536
  have b438 : Good 677135 678671 := certified w19 _ 1536
  have b439 : Good 678671 680207 := certified w19 _ 1536
  have b440 : Good 680207 681743 := certified w19 _ 1536
  have b441 : Good 681743 683279 := certified w19 _ 1536
  have b442 : Good 683279 684815 := certified w19 _ 1536
  have b443 : Good 684815 686351 := certified w19 _ 1536
  have b444 : Good 686351 687887 := certified w19 _ 1536
  have b445 : Good 687887 689423 := certified w19 _ 1536
  have b446 : Good 689423 690959 := certified w19 _ 1536
  have b447 : Good 690959 692495 := certified w19 _ 1536
  exact (join (join (join (join (join (join b384 b385) (join b386 b387)) (join (join b388 b389) (join b390 b391))) (join (join (join b392 b393) (join b394 b395)) (join (join b396 b397) (join b398 b399)))) (join (join (join (join b400 b401) (join b402 b403)) (join (join b404 b405) (join b406 b407))) (join (join (join b408 b409) (join b410 b411)) (join (join b412 b413) (join b414 b415))))) (join (join (join (join (join b416 b417) (join b418 b419)) (join (join b420 b421) (join b422 b423))) (join (join (join b424 b425) (join b426 b427)) (join (join b428 b429) (join b430 b431)))) (join (join (join (join b432 b433) (join b434 b435)) (join (join b436 b437) (join b438 b439))) (join (join (join b440 b441) (join b442 b443)) (join (join b444 b445) (join b446 b447))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r7 : Good 692495 790799 := by
  have b448 : Good 692495 694031 := certified w19 _ 1536
  have b449 : Good 694031 695567 := certified w19 _ 1536
  have b450 : Good 695567 697103 := certified w19 _ 1536
  have b451 : Good 697103 698639 := certified w19 _ 1536
  have b452 : Good 698639 700175 := certified w19 _ 1536
  have b453 : Good 700175 701711 := certified w19 _ 1536
  have b454 : Good 701711 703247 := certified w19 _ 1536
  have b455 : Good 703247 704783 := certified w19 _ 1536
  have b456 : Good 704783 706319 := certified w19 _ 1536
  have b457 : Good 706319 707855 := certified w19 _ 1536
  have b458 : Good 707855 709391 := certified w19 _ 1536
  have b459 : Good 709391 710927 := certified w19 _ 1536
  have b460 : Good 710927 712463 := certified w19 _ 1536
  have b461 : Good 712463 713999 := certified w19 _ 1536
  have b462 : Good 713999 715535 := certified w19 _ 1536
  have b463 : Good 715535 717071 := certified w19 _ 1536
  have b464 : Good 717071 718607 := certified w19 _ 1536
  have b465 : Good 718607 720143 := certified w19 _ 1536
  have b466 : Good 720143 721679 := certified w19 _ 1536
  have b467 : Good 721679 723215 := certified w19 _ 1536
  have b468 : Good 723215 724751 := certified w19 _ 1536
  have b469 : Good 724751 726287 := certified w19 _ 1536
  have b470 : Good 726287 727823 := certified w19 _ 1536
  have b471 : Good 727823 729359 := certified w19 _ 1536
  have b472 : Good 729359 730895 := certified w19 _ 1536
  have b473 : Good 730895 732431 := certified w19 _ 1536
  have b474 : Good 732431 733967 := certified w19 _ 1536
  have b475 : Good 733967 735503 := certified w19 _ 1536
  have b476 : Good 735503 737039 := certified w19 _ 1536
  have b477 : Good 737039 738575 := certified w19 _ 1536
  have b478 : Good 738575 740111 := certified w19 _ 1536
  have b479 : Good 740111 741647 := certified w19 _ 1536
  have b480 : Good 741647 743183 := certified w19 _ 1536
  have b481 : Good 743183 744719 := certified w19 _ 1536
  have b482 : Good 744719 746255 := certified w19 _ 1536
  have b483 : Good 746255 747791 := certified w19 _ 1536
  have b484 : Good 747791 749327 := certified w20 _ 1536
  have b485 : Good 749327 750863 := certified w20 _ 1536
  have b486 : Good 750863 752399 := certified w20 _ 1536
  have b487 : Good 752399 753935 := certified w20 _ 1536
  have b488 : Good 753935 755471 := certified w20 _ 1536
  have b489 : Good 755471 757007 := certified w20 _ 1536
  have b490 : Good 757007 758543 := certified w20 _ 1536
  have b491 : Good 758543 760079 := certified w20 _ 1536
  have b492 : Good 760079 761615 := certified w20 _ 1536
  have b493 : Good 761615 763151 := certified w20 _ 1536
  have b494 : Good 763151 764687 := certified w20 _ 1536
  have b495 : Good 764687 766223 := certified w20 _ 1536
  have b496 : Good 766223 767759 := certified w20 _ 1536
  have b497 : Good 767759 769295 := certified w20 _ 1536
  have b498 : Good 769295 770831 := certified w20 _ 1536
  have b499 : Good 770831 772367 := certified w20 _ 1536
  have b500 : Good 772367 773903 := certified w20 _ 1536
  have b501 : Good 773903 775439 := certified w20 _ 1536
  have b502 : Good 775439 776975 := certified w20 _ 1536
  have b503 : Good 776975 778511 := certified w20 _ 1536
  have b504 : Good 778511 780047 := certified w20 _ 1536
  have b505 : Good 780047 781583 := certified w20 _ 1536
  have b506 : Good 781583 783119 := certified w20 _ 1536
  have b507 : Good 783119 784655 := certified w20 _ 1536
  have b508 : Good 784655 786191 := certified w20 _ 1536
  have b509 : Good 786191 787727 := certified w20 _ 1536
  have b510 : Good 787727 789263 := certified w20 _ 1536
  have b511 : Good 789263 790799 := certified w20 _ 1536
  exact (join (join (join (join (join (join b448 b449) (join b450 b451)) (join (join b452 b453) (join b454 b455))) (join (join (join b456 b457) (join b458 b459)) (join (join b460 b461) (join b462 b463)))) (join (join (join (join b464 b465) (join b466 b467)) (join (join b468 b469) (join b470 b471))) (join (join (join b472 b473) (join b474 b475)) (join (join b476 b477) (join b478 b479))))) (join (join (join (join (join b480 b481) (join b482 b483)) (join (join b484 b485) (join b486 b487))) (join (join (join b488 b489) (join b490 b491)) (join (join b492 b493) (join b494 b495)))) (join (join (join (join b496 b497) (join b498 b499)) (join (join b500 b501) (join b502 b503))) (join (join (join b504 b505) (join b506 b507)) (join (join b508 b509) (join b510 b511))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r8 : Good 790799 889103 := by
  have b512 : Good 790799 792335 := certified w20 _ 1536
  have b513 : Good 792335 793871 := certified w20 _ 1536
  have b514 : Good 793871 795407 := certified w20 _ 1536
  have b515 : Good 795407 796943 := certified w20 _ 1536
  have b516 : Good 796943 798479 := certified w20 _ 1536
  have b517 : Good 798479 800015 := certified w20 _ 1536
  have b518 : Good 800015 801551 := certified w20 _ 1536
  have b519 : Good 801551 803087 := certified w20 _ 1536
  have b520 : Good 803087 804623 := certified w20 _ 1536
  have b521 : Good 804623 806159 := certified w20 _ 1536
  have b522 : Good 806159 807695 := certified w20 _ 1536
  have b523 : Good 807695 809231 := certified w20 _ 1536
  have b524 : Good 809231 810767 := certified w20 _ 1536
  have b525 : Good 810767 812303 := certified w20 _ 1536
  have b526 : Good 812303 813839 := certified w20 _ 1536
  have b527 : Good 813839 815375 := certified w20 _ 1536
  have b528 : Good 815375 816911 := certified w20 _ 1536
  have b529 : Good 816911 818447 := certified w20 _ 1536
  have b530 : Good 818447 819983 := certified w20 _ 1536
  have b531 : Good 819983 821519 := certified w20 _ 1536
  have b532 : Good 821519 823055 := certified w20 _ 1536
  have b533 : Good 823055 824591 := certified w20 _ 1536
  have b534 : Good 824591 826127 := certified w20 _ 1536
  have b535 : Good 826127 827663 := certified w20 _ 1536
  have b536 : Good 827663 829199 := certified w20 _ 1536
  have b537 : Good 829199 830735 := certified w20 _ 1536
  have b538 : Good 830735 832271 := certified w20 _ 1536
  have b539 : Good 832271 833807 := certified w20 _ 1536
  have b540 : Good 833807 835343 := certified w20 _ 1536
  have b541 : Good 835343 836879 := certified w20 _ 1536
  have b542 : Good 836879 838415 := certified w20 _ 1536
  have b543 : Good 838415 839951 := certified w20 _ 1536
  have b544 : Good 839951 841487 := certified w20 _ 1536
  have b545 : Good 841487 843023 := certified w20 _ 1536
  have b546 : Good 843023 844559 := certified w20 _ 1536
  have b547 : Good 844559 846095 := certified w20 _ 1536
  have b548 : Good 846095 847631 := certified w20 _ 1536
  have b549 : Good 847631 849167 := certified w20 _ 1536
  have b550 : Good 849167 850703 := certified w20 _ 1536
  have b551 : Good 850703 852239 := certified w20 _ 1536
  have b552 : Good 852239 853775 := certified w20 _ 1536
  have b553 : Good 853775 855311 := certified w20 _ 1536
  have b554 : Good 855311 856847 := certified w20 _ 1536
  have b555 : Good 856847 858383 := certified w20 _ 1536
  have b556 : Good 858383 859919 := certified w20 _ 1536
  have b557 : Good 859919 861455 := certified w20 _ 1536
  have b558 : Good 861455 862991 := certified w20 _ 1536
  have b559 : Good 862991 864527 := certified w20 _ 1536
  have b560 : Good 864527 866063 := certified w20 _ 1536
  have b561 : Good 866063 867599 := certified w20 _ 1536
  have b562 : Good 867599 869135 := certified w20 _ 1536
  have b563 : Good 869135 870671 := certified w20 _ 1536
  have b564 : Good 870671 872207 := certified w20 _ 1536
  have b565 : Good 872207 873743 := certified w20 _ 1536
  have b566 : Good 873743 875279 := certified w20 _ 1536
  have b567 : Good 875279 876815 := certified w20 _ 1536
  have b568 : Good 876815 878351 := certified w20 _ 1536
  have b569 : Good 878351 879887 := certified w20 _ 1536
  have b570 : Good 879887 881423 := certified w20 _ 1536
  have b571 : Good 881423 882959 := certified w20 _ 1536
  have b572 : Good 882959 884495 := certified w20 _ 1536
  have b573 : Good 884495 886031 := certified w20 _ 1536
  have b574 : Good 886031 887567 := certified w20 _ 1536
  have b575 : Good 887567 889103 := certified w20 _ 1536
  exact (join (join (join (join (join (join b512 b513) (join b514 b515)) (join (join b516 b517) (join b518 b519))) (join (join (join b520 b521) (join b522 b523)) (join (join b524 b525) (join b526 b527)))) (join (join (join (join b528 b529) (join b530 b531)) (join (join b532 b533) (join b534 b535))) (join (join (join b536 b537) (join b538 b539)) (join (join b540 b541) (join b542 b543))))) (join (join (join (join (join b544 b545) (join b546 b547)) (join (join b548 b549) (join b550 b551))) (join (join (join b552 b553) (join b554 b555)) (join (join b556 b557) (join b558 b559)))) (join (join (join (join b560 b561) (join b562 b563)) (join (join b564 b565) (join b566 b567))) (join (join (join b568 b569) (join b570 b571)) (join (join b572 b573) (join b574 b575))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r9 : Good 889103 987407 := by
  have b576 : Good 889103 890639 := certified w20 _ 1536
  have b577 : Good 890639 892175 := certified w20 _ 1536
  have b578 : Good 892175 893711 := certified w20 _ 1536
  have b579 : Good 893711 895247 := certified w20 _ 1536
  have b580 : Good 895247 896783 := certified w20 _ 1536
  have b581 : Good 896783 898319 := certified w20 _ 1536
  have b582 : Good 898319 899855 := certified w20 _ 1536
  have b583 : Good 899855 901391 := certified w20 _ 1536
  have b584 : Good 901391 902927 := certified w20 _ 1536
  have b585 : Good 902927 904463 := certified w20 _ 1536
  have b586 : Good 904463 905999 := certified w20 _ 1536
  have b587 : Good 905999 907535 := certified w20 _ 1536
  have b588 : Good 907535 909071 := certified w20 _ 1536
  have b589 : Good 909071 910607 := certified w20 _ 1536
  have b590 : Good 910607 912143 := certified w20 _ 1536
  have b591 : Good 912143 913679 := certified w20 _ 1536
  have b592 : Good 913679 915215 := certified w20 _ 1536
  have b593 : Good 915215 916751 := certified w20 _ 1536
  have b594 : Good 916751 918287 := certified w20 _ 1536
  have b595 : Good 918287 919823 := certified w20 _ 1536
  have b596 : Good 919823 921359 := certified w20 _ 1536
  have b597 : Good 921359 922895 := certified w20 _ 1536
  have b598 : Good 922895 924431 := certified w20 _ 1536
  have b599 : Good 924431 925967 := certified w20 _ 1536
  have b600 : Good 925967 927503 := certified w20 _ 1536
  have b601 : Good 927503 929039 := certified w20 _ 1536
  have b602 : Good 929039 930575 := certified w20 _ 1536
  have b603 : Good 930575 932111 := certified w20 _ 1536
  have b604 : Good 932111 933647 := certified w20 _ 1536
  have b605 : Good 933647 935183 := certified w20 _ 1536
  have b606 : Good 935183 936719 := certified w20 _ 1536
  have b607 : Good 936719 938255 := certified w20 _ 1536
  have b608 : Good 938255 939791 := certified w20 _ 1536
  have b609 : Good 939791 941327 := certified w20 _ 1536
  have b610 : Good 941327 942863 := certified w20 _ 1536
  have b611 : Good 942863 944399 := certified w20 _ 1536
  have b612 : Good 944399 945935 := certified w20 _ 1536
  have b613 : Good 945935 947471 := certified w20 _ 1536
  have b614 : Good 947471 949007 := certified w20 _ 1536
  have b615 : Good 949007 950543 := certified w20 _ 1536
  have b616 : Good 950543 952079 := certified w20 _ 1536
  have b617 : Good 952079 953615 := certified w20 _ 1536
  have b618 : Good 953615 955151 := certified w20 _ 1536
  have b619 : Good 955151 956687 := certified w20 _ 1536
  have b620 : Good 956687 958223 := certified w20 _ 1536
  have b621 : Good 958223 959759 := certified w20 _ 1536
  have b622 : Good 959759 961295 := certified w20 _ 1536
  have b623 : Good 961295 962831 := certified w20 _ 1536
  have b624 : Good 962831 964367 := certified w20 _ 1536
  have b625 : Good 964367 965903 := certified w20 _ 1536
  have b626 : Good 965903 967439 := certified w20 _ 1536
  have b627 : Good 967439 968975 := certified w20 _ 1536
  have b628 : Good 968975 970511 := certified w20 _ 1536
  have b629 : Good 970511 972047 := certified w20 _ 1536
  have b630 : Good 972047 973583 := certified w20 _ 1536
  have b631 : Good 973583 975119 := certified w20 _ 1536
  have b632 : Good 975119 976655 := certified w20 _ 1536
  have b633 : Good 976655 978191 := certified w20 _ 1536
  have b634 : Good 978191 979727 := certified w20 _ 1536
  have b635 : Good 979727 981263 := certified w20 _ 1536
  have b636 : Good 981263 982799 := certified w20 _ 1536
  have b637 : Good 982799 984335 := certified w20 _ 1536
  have b638 : Good 984335 985871 := certified w20 _ 1536
  have b639 : Good 985871 987407 := certified w20 _ 1536
  exact (join (join (join (join (join (join b576 b577) (join b578 b579)) (join (join b580 b581) (join b582 b583))) (join (join (join b584 b585) (join b586 b587)) (join (join b588 b589) (join b590 b591)))) (join (join (join (join b592 b593) (join b594 b595)) (join (join b596 b597) (join b598 b599))) (join (join (join b600 b601) (join b602 b603)) (join (join b604 b605) (join b606 b607))))) (join (join (join (join (join b608 b609) (join b610 b611)) (join (join b612 b613) (join b614 b615))) (join (join (join b616 b617) (join b618 b619)) (join (join b620 b621) (join b622 b623)))) (join (join (join (join b624 b625) (join b626 b627)) (join (join b628 b629) (join b630 b631))) (join (join (join b632 b633) (join b634 b635)) (join (join b636 b637) (join b638 b639))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r10 : Good 987407 1085711 := by
  have b640 : Good 987407 988943 := certified w20 _ 1536
  have b641 : Good 988943 990479 := certified w20 _ 1536
  have b642 : Good 990479 992015 := certified w20 _ 1536
  have b643 : Good 992015 993551 := certified w20 _ 1536
  have b644 : Good 993551 995087 := certified w20 _ 1536
  have b645 : Good 995087 996623 := certified w20 _ 1536
  have b646 : Good 996623 998159 := certified w20 _ 1536
  have b647 : Good 998159 999695 := certified w20 _ 1536
  have b648 : Good 999695 1001231 := certified w20 _ 1536
  have b649 : Good 1001231 1002767 := certified w20 _ 1536
  have b650 : Good 1002767 1004303 := certified w20 _ 1536
  have b651 : Good 1004303 1005839 := certified w20 _ 1536
  have b652 : Good 1005839 1007375 := certified w20 _ 1536
  have b653 : Good 1007375 1008911 := certified w20 _ 1536
  have b654 : Good 1008911 1010447 := certified w20 _ 1536
  have b655 : Good 1010447 1011983 := certified w20 _ 1536
  have b656 : Good 1011983 1013519 := certified w20 _ 1536
  have b657 : Good 1013519 1015055 := certified w20 _ 1536
  have b658 : Good 1015055 1016591 := certified w20 _ 1536
  have b659 : Good 1016591 1018127 := certified w20 _ 1536
  have b660 : Good 1018127 1019663 := certified w20 _ 1536
  have b661 : Good 1019663 1021199 := certified w20 _ 1536
  have b662 : Good 1021199 1022735 := certified w20 _ 1536
  have b663 : Good 1022735 1024271 := certified w20 _ 1536
  have b664 : Good 1024271 1025807 := certified w20 _ 1536
  have b665 : Good 1025807 1027343 := certified w20 _ 1536
  have b666 : Good 1027343 1028879 := certified w20 _ 1536
  have b667 : Good 1028879 1030415 := certified w20 _ 1536
  have b668 : Good 1030415 1031951 := certified w20 _ 1536
  have b669 : Good 1031951 1033487 := certified w20 _ 1536
  have b670 : Good 1033487 1035023 := certified w20 _ 1536
  have b671 : Good 1035023 1036559 := certified w20 _ 1536
  have b672 : Good 1036559 1038095 := certified w20 _ 1536
  have b673 : Good 1038095 1039631 := certified w20 _ 1536
  have b674 : Good 1039631 1041167 := certified w20 _ 1536
  have b675 : Good 1041167 1042703 := certified w20 _ 1536
  have b676 : Good 1042703 1044239 := certified w20 _ 1536
  have b677 : Good 1044239 1045775 := certified w20 _ 1536
  have b678 : Good 1045775 1047311 := certified w20 _ 1536
  have b679 : Good 1047311 1048847 := certified w20 _ 1536
  have b680 : Good 1048847 1050383 := certified w20 _ 1536
  have b681 : Good 1050383 1051919 := certified w20 _ 1536
  have b682 : Good 1051919 1053455 := certified w20 _ 1536
  have b683 : Good 1053455 1054991 := certified w20 _ 1536
  have b684 : Good 1054991 1056527 := certified w20 _ 1536
  have b685 : Good 1056527 1058063 := certified w20 _ 1536
  have b686 : Good 1058063 1059599 := certified w20 _ 1536
  have b687 : Good 1059599 1061135 := certified w20 _ 1536
  have b688 : Good 1061135 1062671 := certified w20 _ 1536
  have b689 : Good 1062671 1064207 := certified w20 _ 1536
  have b690 : Good 1064207 1065743 := certified w20 _ 1536
  have b691 : Good 1065743 1067279 := certified w20 _ 1536
  have b692 : Good 1067279 1068815 := certified w20 _ 1536
  have b693 : Good 1068815 1070351 := certified w20 _ 1536
  have b694 : Good 1070351 1071887 := certified w20 _ 1536
  have b695 : Good 1071887 1073423 := certified w20 _ 1536
  have b696 : Good 1073423 1074959 := certified w20 _ 1536
  have b697 : Good 1074959 1076495 := certified w20 _ 1536
  have b698 : Good 1076495 1078031 := certified w20 _ 1536
  have b699 : Good 1078031 1079567 := certified w20 _ 1536
  have b700 : Good 1079567 1081103 := certified w20 _ 1536
  have b701 : Good 1081103 1082639 := certified w20 _ 1536
  have b702 : Good 1082639 1084175 := certified w20 _ 1536
  have b703 : Good 1084175 1085711 := certified w20 _ 1536
  exact (join (join (join (join (join (join b640 b641) (join b642 b643)) (join (join b644 b645) (join b646 b647))) (join (join (join b648 b649) (join b650 b651)) (join (join b652 b653) (join b654 b655)))) (join (join (join (join b656 b657) (join b658 b659)) (join (join b660 b661) (join b662 b663))) (join (join (join b664 b665) (join b666 b667)) (join (join b668 b669) (join b670 b671))))) (join (join (join (join (join b672 b673) (join b674 b675)) (join (join b676 b677) (join b678 b679))) (join (join (join b680 b681) (join b682 b683)) (join (join b684 b685) (join b686 b687)))) (join (join (join (join b688 b689) (join b690 b691)) (join (join b692 b693) (join b694 b695))) (join (join (join b696 b697) (join b698 b699)) (join (join b700 b701) (join b702 b703))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r11 : Good 1085711 1184015 := by
  have b704 : Good 1085711 1087247 := certified w20 _ 1536
  have b705 : Good 1087247 1088783 := certified w20 _ 1536
  have b706 : Good 1088783 1090319 := certified w20 _ 1536
  have b707 : Good 1090319 1091855 := certified w20 _ 1536
  have b708 : Good 1091855 1093391 := certified w20 _ 1536
  have b709 : Good 1093391 1094927 := certified w20 _ 1536
  have b710 : Good 1094927 1096463 := certified w20 _ 1536
  have b711 : Good 1096463 1097999 := certified w20 _ 1536
  have b712 : Good 1097999 1099535 := certified w20 _ 1536
  have b713 : Good 1099535 1101071 := certified w20 _ 1536
  have b714 : Good 1101071 1102607 := certified w20 _ 1536
  have b715 : Good 1102607 1104143 := certified w20 _ 1536
  have b716 : Good 1104143 1105679 := certified w20 _ 1536
  have b717 : Good 1105679 1107215 := certified w20 _ 1536
  have b718 : Good 1107215 1108751 := certified w20 _ 1536
  have b719 : Good 1108751 1110287 := certified w20 _ 1536
  have b720 : Good 1110287 1111823 := certified w20 _ 1536
  have b721 : Good 1111823 1113359 := certified w20 _ 1536
  have b722 : Good 1113359 1114895 := certified w20 _ 1536
  have b723 : Good 1114895 1116431 := certified w20 _ 1536
  have b724 : Good 1116431 1117967 := certified w20 _ 1536
  have b725 : Good 1117967 1119503 := certified w20 _ 1536
  have b726 : Good 1119503 1121039 := certified w20 _ 1536
  have b727 : Good 1121039 1122575 := certified w20 _ 1536
  have b728 : Good 1122575 1124111 := certified w20 _ 1536
  have b729 : Good 1124111 1125647 := certified w20 _ 1536
  have b730 : Good 1125647 1127183 := certified w20 _ 1536
  have b731 : Good 1127183 1128719 := certified w20 _ 1536
  have b732 : Good 1128719 1130255 := certified w20 _ 1536
  have b733 : Good 1130255 1131791 := certified w20 _ 1536
  have b734 : Good 1131791 1133327 := certified w20 _ 1536
  have b735 : Good 1133327 1134863 := certified w20 _ 1536
  have b736 : Good 1134863 1136399 := certified w20 _ 1536
  have b737 : Good 1136399 1137935 := certified w20 _ 1536
  have b738 : Good 1137935 1139471 := certified w20 _ 1536
  have b739 : Good 1139471 1141007 := certified w20 _ 1536
  have b740 : Good 1141007 1142543 := certified w20 _ 1536
  have b741 : Good 1142543 1144079 := certified w20 _ 1536
  have b742 : Good 1144079 1145615 := certified w20 _ 1536
  have b743 : Good 1145615 1147151 := certified w20 _ 1536
  have b744 : Good 1147151 1148687 := certified w20 _ 1536
  have b745 : Good 1148687 1150223 := certified w20 _ 1536
  have b746 : Good 1150223 1151759 := certified w20 _ 1536
  have b747 : Good 1151759 1153295 := certified w20 _ 1536
  have b748 : Good 1153295 1154831 := certified w20 _ 1536
  have b749 : Good 1154831 1156367 := certified w20 _ 1536
  have b750 : Good 1156367 1157903 := certified w20 _ 1536
  have b751 : Good 1157903 1159439 := certified w20 _ 1536
  have b752 : Good 1159439 1160975 := certified w20 _ 1536
  have b753 : Good 1160975 1162511 := certified w20 _ 1536
  have b754 : Good 1162511 1164047 := certified w20 _ 1536
  have b755 : Good 1164047 1165583 := certified w20 _ 1536
  have b756 : Good 1165583 1167119 := certified w20 _ 1536
  have b757 : Good 1167119 1168655 := certified w20 _ 1536
  have b758 : Good 1168655 1170191 := certified w20 _ 1536
  have b759 : Good 1170191 1171727 := certified w20 _ 1536
  have b760 : Good 1171727 1173263 := certified w20 _ 1536
  have b761 : Good 1173263 1174799 := certified w20 _ 1536
  have b762 : Good 1174799 1176335 := certified w20 _ 1536
  have b763 : Good 1176335 1177871 := certified w20 _ 1536
  have b764 : Good 1177871 1179407 := certified w20 _ 1536
  have b765 : Good 1179407 1180943 := certified w20 _ 1536
  have b766 : Good 1180943 1182479 := certified w20 _ 1536
  have b767 : Good 1182479 1184015 := certified w20 _ 1536
  exact (join (join (join (join (join (join b704 b705) (join b706 b707)) (join (join b708 b709) (join b710 b711))) (join (join (join b712 b713) (join b714 b715)) (join (join b716 b717) (join b718 b719)))) (join (join (join (join b720 b721) (join b722 b723)) (join (join b724 b725) (join b726 b727))) (join (join (join b728 b729) (join b730 b731)) (join (join b732 b733) (join b734 b735))))) (join (join (join (join (join b736 b737) (join b738 b739)) (join (join b740 b741) (join b742 b743))) (join (join (join b744 b745) (join b746 b747)) (join (join b748 b749) (join b750 b751)))) (join (join (join (join b752 b753) (join b754 b755)) (join (join b756 b757) (join b758 b759))) (join (join (join b760 b761) (join b762 b763)) (join (join b764 b765) (join b766 b767))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r12 : Good 1184015 1282319 := by
  have b768 : Good 1184015 1185551 := certified w20 _ 1536
  have b769 : Good 1185551 1187087 := certified w20 _ 1536
  have b770 : Good 1187087 1188623 := certified w20 _ 1536
  have b771 : Good 1188623 1190159 := certified w20 _ 1536
  have b772 : Good 1190159 1191695 := certified w20 _ 1536
  have b773 : Good 1191695 1193231 := certified w20 _ 1536
  have b774 : Good 1193231 1194767 := certified w20 _ 1536
  have b775 : Good 1194767 1196303 := certified w20 _ 1536
  have b776 : Good 1196303 1197839 := certified w20 _ 1536
  have b777 : Good 1197839 1199375 := certified w20 _ 1536
  have b778 : Good 1199375 1200911 := certified w20 _ 1536
  have b779 : Good 1200911 1202447 := certified w20 _ 1536
  have b780 : Good 1202447 1203983 := certified w20 _ 1536
  have b781 : Good 1203983 1205519 := certified w20 _ 1536
  have b782 : Good 1205519 1207055 := certified w20 _ 1536
  have b783 : Good 1207055 1208591 := certified w20 _ 1536
  have b784 : Good 1208591 1210127 := certified w20 _ 1536
  have b785 : Good 1210127 1211663 := certified w20 _ 1536
  have b786 : Good 1211663 1213199 := certified w20 _ 1536
  have b787 : Good 1213199 1214735 := certified w20 _ 1536
  have b788 : Good 1214735 1216271 := certified w20 _ 1536
  have b789 : Good 1216271 1217807 := certified w20 _ 1536
  have b790 : Good 1217807 1219343 := certified w20 _ 1536
  have b791 : Good 1219343 1220879 := certified w20 _ 1536
  have b792 : Good 1220879 1222415 := certified w20 _ 1536
  have b793 : Good 1222415 1223951 := certified w20 _ 1536
  have b794 : Good 1223951 1225487 := certified w20 _ 1536
  have b795 : Good 1225487 1227023 := certified w20 _ 1536
  have b796 : Good 1227023 1228559 := certified w20 _ 1536
  have b797 : Good 1228559 1230095 := certified w20 _ 1536
  have b798 : Good 1230095 1231631 := certified w20 _ 1536
  have b799 : Good 1231631 1233167 := certified w20 _ 1536
  have b800 : Good 1233167 1234703 := certified w20 _ 1536
  have b801 : Good 1234703 1236239 := certified w20 _ 1536
  have b802 : Good 1236239 1237775 := certified w20 _ 1536
  have b803 : Good 1237775 1239311 := certified w20 _ 1536
  have b804 : Good 1239311 1240847 := certified w20 _ 1536
  have b805 : Good 1240847 1242383 := certified w20 _ 1536
  have b806 : Good 1242383 1243919 := certified w20 _ 1536
  have b807 : Good 1243919 1245455 := certified w20 _ 1536
  have b808 : Good 1245455 1246991 := certified w20 _ 1536
  have b809 : Good 1246991 1248527 := certified w20 _ 1536
  have b810 : Good 1248527 1250063 := certified w20 _ 1536
  have b811 : Good 1250063 1251599 := certified w20 _ 1536
  have b812 : Good 1251599 1253135 := certified w20 _ 1536
  have b813 : Good 1253135 1254671 := certified w20 _ 1536
  have b814 : Good 1254671 1256207 := certified w20 _ 1536
  have b815 : Good 1256207 1257743 := certified w20 _ 1536
  have b816 : Good 1257743 1259279 := certified w20 _ 1536
  have b817 : Good 1259279 1260815 := certified w20 _ 1536
  have b818 : Good 1260815 1262351 := certified w20 _ 1536
  have b819 : Good 1262351 1263887 := certified w20 _ 1536
  have b820 : Good 1263887 1265423 := certified w20 _ 1536
  have b821 : Good 1265423 1266959 := certified w20 _ 1536
  have b822 : Good 1266959 1268495 := certified w20 _ 1536
  have b823 : Good 1268495 1270031 := certified w20 _ 1536
  have b824 : Good 1270031 1271567 := certified w20 _ 1536
  have b825 : Good 1271567 1273103 := certified w20 _ 1536
  have b826 : Good 1273103 1274639 := certified w20 _ 1536
  have b827 : Good 1274639 1276175 := certified w20 _ 1536
  have b828 : Good 1276175 1277711 := certified w20 _ 1536
  have b829 : Good 1277711 1279247 := certified w20 _ 1536
  have b830 : Good 1279247 1280783 := certified w20 _ 1536
  have b831 : Good 1280783 1282319 := certified w20 _ 1536
  exact (join (join (join (join (join (join b768 b769) (join b770 b771)) (join (join b772 b773) (join b774 b775))) (join (join (join b776 b777) (join b778 b779)) (join (join b780 b781) (join b782 b783)))) (join (join (join (join b784 b785) (join b786 b787)) (join (join b788 b789) (join b790 b791))) (join (join (join b792 b793) (join b794 b795)) (join (join b796 b797) (join b798 b799))))) (join (join (join (join (join b800 b801) (join b802 b803)) (join (join b804 b805) (join b806 b807))) (join (join (join b808 b809) (join b810 b811)) (join (join b812 b813) (join b814 b815)))) (join (join (join (join b816 b817) (join b818 b819)) (join (join b820 b821) (join b822 b823))) (join (join (join b824 b825) (join b826 b827)) (join (join b828 b829) (join b830 b831))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r13 : Good 1282319 1380623 := by
  have b832 : Good 1282319 1283855 := certified w20 _ 1536
  have b833 : Good 1283855 1285391 := certified w20 _ 1536
  have b834 : Good 1285391 1286927 := certified w20 _ 1536
  have b835 : Good 1286927 1288463 := certified w20 _ 1536
  have b836 : Good 1288463 1289999 := certified w20 _ 1536
  have b837 : Good 1289999 1291535 := certified w20 _ 1536
  have b838 : Good 1291535 1293071 := certified w20 _ 1536
  have b839 : Good 1293071 1294607 := certified w20 _ 1536
  have b840 : Good 1294607 1296143 := certified w20 _ 1536
  have b841 : Good 1296143 1297679 := certified w20 _ 1536
  have b842 : Good 1297679 1299215 := certified w20 _ 1536
  have b843 : Good 1299215 1300751 := certified w20 _ 1536
  have b844 : Good 1300751 1302287 := certified w20 _ 1536
  have b845 : Good 1302287 1303823 := certified w20 _ 1536
  have b846 : Good 1303823 1305359 := certified w20 _ 1536
  have b847 : Good 1305359 1306895 := certified w20 _ 1536
  have b848 : Good 1306895 1308431 := certified w20 _ 1536
  have b849 : Good 1308431 1309967 := certified w20 _ 1536
  have b850 : Good 1309967 1311503 := certified w20 _ 1536
  have b851 : Good 1311503 1313039 := certified w20 _ 1536
  have b852 : Good 1313039 1314575 := certified w20 _ 1536
  have b853 : Good 1314575 1316111 := certified w20 _ 1536
  have b854 : Good 1316111 1317647 := certified w20 _ 1536
  have b855 : Good 1317647 1319183 := certified w20 _ 1536
  have b856 : Good 1319183 1320719 := certified w20 _ 1536
  have b857 : Good 1320719 1322255 := certified w20 _ 1536
  have b858 : Good 1322255 1323791 := certified w20 _ 1536
  have b859 : Good 1323791 1325327 := certified w20 _ 1536
  have b860 : Good 1325327 1326863 := certified w20 _ 1536
  have b861 : Good 1326863 1328399 := certified w20 _ 1536
  have b862 : Good 1328399 1329935 := certified w20 _ 1536
  have b863 : Good 1329935 1331471 := certified w20 _ 1536
  have b864 : Good 1331471 1333007 := certified w20 _ 1536
  have b865 : Good 1333007 1334543 := certified w20 _ 1536
  have b866 : Good 1334543 1336079 := certified w20 _ 1536
  have b867 : Good 1336079 1337615 := certified w20 _ 1536
  have b868 : Good 1337615 1339151 := certified w20 _ 1536
  have b869 : Good 1339151 1340687 := certified w20 _ 1536
  have b870 : Good 1340687 1342223 := certified w20 _ 1536
  have b871 : Good 1342223 1343759 := certified w20 _ 1536
  have b872 : Good 1343759 1345295 := certified w20 _ 1536
  have b873 : Good 1345295 1346831 := certified w20 _ 1536
  have b874 : Good 1346831 1348367 := certified w20 _ 1536
  have b875 : Good 1348367 1349903 := certified w20 _ 1536
  have b876 : Good 1349903 1351439 := certified w20 _ 1536
  have b877 : Good 1351439 1352975 := certified w20 _ 1536
  have b878 : Good 1352975 1354511 := certified w20 _ 1536
  have b879 : Good 1354511 1356047 := certified w20 _ 1536
  have b880 : Good 1356047 1357583 := certified w20 _ 1536
  have b881 : Good 1357583 1359119 := certified w20 _ 1536
  have b882 : Good 1359119 1360655 := certified w20 _ 1536
  have b883 : Good 1360655 1362191 := certified w20 _ 1536
  have b884 : Good 1362191 1363727 := certified w20 _ 1536
  have b885 : Good 1363727 1365263 := certified w20 _ 1536
  have b886 : Good 1365263 1366799 := certified w20 _ 1536
  have b887 : Good 1366799 1368335 := certified w20 _ 1536
  have b888 : Good 1368335 1369871 := certified w20 _ 1536
  have b889 : Good 1369871 1371407 := certified w20 _ 1536
  have b890 : Good 1371407 1372943 := certified w20 _ 1536
  have b891 : Good 1372943 1374479 := certified w20 _ 1536
  have b892 : Good 1374479 1376015 := certified w20 _ 1536
  have b893 : Good 1376015 1377551 := certified w20 _ 1536
  have b894 : Good 1377551 1379087 := certified w20 _ 1536
  have b895 : Good 1379087 1380623 := certified w20 _ 1536
  exact (join (join (join (join (join (join b832 b833) (join b834 b835)) (join (join b836 b837) (join b838 b839))) (join (join (join b840 b841) (join b842 b843)) (join (join b844 b845) (join b846 b847)))) (join (join (join (join b848 b849) (join b850 b851)) (join (join b852 b853) (join b854 b855))) (join (join (join b856 b857) (join b858 b859)) (join (join b860 b861) (join b862 b863))))) (join (join (join (join (join b864 b865) (join b866 b867)) (join (join b868 b869) (join b870 b871))) (join (join (join b872 b873) (join b874 b875)) (join (join b876 b877) (join b878 b879)))) (join (join (join (join b880 b881) (join b882 b883)) (join (join b884 b885) (join b886 b887))) (join (join (join b888 b889) (join b890 b891)) (join (join b892 b893) (join b894 b895))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r14 : Good 1380623 1478927 := by
  have b896 : Good 1380623 1382159 := certified w20 _ 1536
  have b897 : Good 1382159 1383695 := certified w20 _ 1536
  have b898 : Good 1383695 1385231 := certified w20 _ 1536
  have b899 : Good 1385231 1386767 := certified w20 _ 1536
  have b900 : Good 1386767 1388303 := certified w20 _ 1536
  have b901 : Good 1388303 1389839 := certified w20 _ 1536
  have b902 : Good 1389839 1391375 := certified w20 _ 1536
  have b903 : Good 1391375 1392911 := certified w20 _ 1536
  have b904 : Good 1392911 1394447 := certified w20 _ 1536
  have b905 : Good 1394447 1395983 := certified w20 _ 1536
  have b906 : Good 1395983 1397519 := certified w20 _ 1536
  have b907 : Good 1397519 1399055 := certified w20 _ 1536
  have b908 : Good 1399055 1400591 := certified w20 _ 1536
  have b909 : Good 1400591 1402127 := certified w20 _ 1536
  have b910 : Good 1402127 1403663 := certified w20 _ 1536
  have b911 : Good 1403663 1405199 := certified w20 _ 1536
  have b912 : Good 1405199 1406735 := certified w20 _ 1536
  have b913 : Good 1406735 1408271 := certified w20 _ 1536
  have b914 : Good 1408271 1409807 := certified w20 _ 1536
  have b915 : Good 1409807 1411343 := certified w20 _ 1536
  have b916 : Good 1411343 1412879 := certified w20 _ 1536
  have b917 : Good 1412879 1414415 := certified w20 _ 1536
  have b918 : Good 1414415 1415951 := certified w20 _ 1536
  have b919 : Good 1415951 1417487 := certified w20 _ 1536
  have b920 : Good 1417487 1419023 := certified w20 _ 1536
  have b921 : Good 1419023 1420559 := certified w20 _ 1536
  have b922 : Good 1420559 1422095 := certified w20 _ 1536
  have b923 : Good 1422095 1423631 := certified w20 _ 1536
  have b924 : Good 1423631 1425167 := certified w20 _ 1536
  have b925 : Good 1425167 1426703 := certified w20 _ 1536
  have b926 : Good 1426703 1428239 := certified w20 _ 1536
  have b927 : Good 1428239 1429775 := certified w20 _ 1536
  have b928 : Good 1429775 1431311 := certified w20 _ 1536
  have b929 : Good 1431311 1432847 := certified w20 _ 1536
  have b930 : Good 1432847 1434383 := certified w20 _ 1536
  have b931 : Good 1434383 1435919 := certified w20 _ 1536
  have b932 : Good 1435919 1437455 := certified w20 _ 1536
  have b933 : Good 1437455 1438991 := certified w20 _ 1536
  have b934 : Good 1438991 1440527 := certified w20 _ 1536
  have b935 : Good 1440527 1442063 := certified w20 _ 1536
  have b936 : Good 1442063 1443599 := certified w20 _ 1536
  have b937 : Good 1443599 1445135 := certified w20 _ 1536
  have b938 : Good 1445135 1446671 := certified w20 _ 1536
  have b939 : Good 1446671 1448207 := certified w20 _ 1536
  have b940 : Good 1448207 1449743 := certified w20 _ 1536
  have b941 : Good 1449743 1451279 := certified w20 _ 1536
  have b942 : Good 1451279 1452815 := certified w20 _ 1536
  have b943 : Good 1452815 1454351 := certified w20 _ 1536
  have b944 : Good 1454351 1455887 := certified w20 _ 1536
  have b945 : Good 1455887 1457423 := certified w20 _ 1536
  have b946 : Good 1457423 1458959 := certified w20 _ 1536
  have b947 : Good 1458959 1460495 := certified w20 _ 1536
  have b948 : Good 1460495 1462031 := certified w20 _ 1536
  have b949 : Good 1462031 1463567 := certified w20 _ 1536
  have b950 : Good 1463567 1465103 := certified w20 _ 1536
  have b951 : Good 1465103 1466639 := certified w20 _ 1536
  have b952 : Good 1466639 1468175 := certified w20 _ 1536
  have b953 : Good 1468175 1469711 := certified w20 _ 1536
  have b954 : Good 1469711 1471247 := certified w20 _ 1536
  have b955 : Good 1471247 1472783 := certified w20 _ 1536
  have b956 : Good 1472783 1474319 := certified w20 _ 1536
  have b957 : Good 1474319 1475855 := certified w20 _ 1536
  have b958 : Good 1475855 1477391 := certified w20 _ 1536
  have b959 : Good 1477391 1478927 := certified w20 _ 1536
  exact (join (join (join (join (join (join b896 b897) (join b898 b899)) (join (join b900 b901) (join b902 b903))) (join (join (join b904 b905) (join b906 b907)) (join (join b908 b909) (join b910 b911)))) (join (join (join (join b912 b913) (join b914 b915)) (join (join b916 b917) (join b918 b919))) (join (join (join b920 b921) (join b922 b923)) (join (join b924 b925) (join b926 b927))))) (join (join (join (join (join b928 b929) (join b930 b931)) (join (join b932 b933) (join b934 b935))) (join (join (join b936 b937) (join b938 b939)) (join (join b940 b941) (join b942 b943)))) (join (join (join (join b944 b945) (join b946 b947)) (join (join b948 b949) (join b950 b951))) (join (join (join b952 b953) (join b954 b955)) (join (join b956 b957) (join b958 b959))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r15 : Good 1478927 1538831 := by
  have b960 : Good 1478927 1480463 := certified w20 _ 1536
  have b961 : Good 1480463 1481999 := certified w20 _ 1536
  have b962 : Good 1481999 1483535 := certified w20 _ 1536
  have b963 : Good 1483535 1485071 := certified w20 _ 1536
  have b964 : Good 1485071 1486607 := certified w20 _ 1536
  have b965 : Good 1486607 1488143 := certified w20 _ 1536
  have b966 : Good 1488143 1489679 := certified w20 _ 1536
  have b967 : Good 1489679 1491215 := certified w20 _ 1536
  have b968 : Good 1491215 1492751 := certified w20 _ 1536
  have b969 : Good 1492751 1494287 := certified w20 _ 1536
  have b970 : Good 1494287 1495823 := certified w20 _ 1536
  have b971 : Good 1495823 1497359 := certified w20 _ 1536
  have b972 : Good 1497359 1498895 := certified w21 _ 1536
  have b973 : Good 1498895 1500431 := certified w21 _ 1536
  have b974 : Good 1500431 1501199 := certified w21 _ 768
  have b975 : Good 1501199 1501967 := certified w21 _ 768
  have b976 : Good 1501967 1502735 := certified w21 _ 768
  have b977 : Good 1502735 1503503 := certified w21 _ 768
  have b978 : Good 1503503 1504271 := certified w21 _ 768
  have b979 : Good 1504271 1505039 := certified w21 _ 768
  have b980 : Good 1505039 1505807 := certified w21 _ 768
  have b981 : Good 1505807 1506575 := certified w21 _ 768
  have b982 : Good 1506575 1507343 := certified w21 _ 768
  have b983 : Good 1507343 1508111 := certified w21 _ 768
  have b984 : Good 1508111 1508879 := certified w21 _ 768
  have b985 : Good 1508879 1509647 := certified w21 _ 768
  have b986 : Good 1509647 1510415 := certified w21 _ 768
  have b987 : Good 1510415 1511183 := certified w21 _ 768
  have b988 : Good 1511183 1511951 := certified w21 _ 768
  have b989 : Good 1511951 1512719 := certified w21 _ 768
  have b990 : Good 1512719 1513487 := certified w21 _ 768
  have b991 : Good 1513487 1514255 := certified w21 _ 768
  have b992 : Good 1514255 1515023 := certified w21 _ 768
  have b993 : Good 1515023 1515791 := certified w21 _ 768
  have b994 : Good 1515791 1516559 := certified w21 _ 768
  have b995 : Good 1516559 1517327 := certified w21 _ 768
  have b996 : Good 1517327 1518095 := certified w21 _ 768
  have b997 : Good 1518095 1518863 := certified w21 _ 768
  have b998 : Good 1518863 1519631 := certified w21 _ 768
  have b999 : Good 1519631 1520399 := certified w21 _ 768
  have b1000 : Good 1520399 1521167 := certified w21 _ 768
  have b1001 : Good 1521167 1521935 := certified w21 _ 768
  have b1002 : Good 1521935 1522703 := certified w21 _ 768
  have b1003 : Good 1522703 1523471 := certified w21 _ 768
  have b1004 : Good 1523471 1524239 := certified w21 _ 768
  have b1005 : Good 1524239 1525007 := certified w21 _ 768
  have b1006 : Good 1525007 1525775 := certified w21 _ 768
  have b1007 : Good 1525775 1526543 := certified w21 _ 768
  have b1008 : Good 1526543 1527311 := certified w21 _ 768
  have b1009 : Good 1527311 1528079 := certified w21 _ 768
  have b1010 : Good 1528079 1528847 := certified w21 _ 768
  have b1011 : Good 1528847 1529615 := certified w21 _ 768
  have b1012 : Good 1529615 1530383 := certified w21 _ 768
  have b1013 : Good 1530383 1531151 := certified w21 _ 768
  have b1014 : Good 1531151 1531919 := certified w21 _ 768
  have b1015 : Good 1531919 1532687 := certified w21 _ 768
  have b1016 : Good 1532687 1533455 := certified w21 _ 768
  have b1017 : Good 1533455 1534223 := certified w21 _ 768
  have b1018 : Good 1534223 1534991 := certified w21 _ 768
  have b1019 : Good 1534991 1535759 := certified w21 _ 768
  have b1020 : Good 1535759 1536527 := certified w21 _ 768
  have b1021 : Good 1536527 1537295 := certified w21 _ 768
  have b1022 : Good 1537295 1538063 := certified w21 _ 768
  have b1023 : Good 1538063 1538831 := certified w21 _ 768
  exact (join (join (join (join (join (join b960 b961) (join b962 b963)) (join (join b964 b965) (join b966 b967))) (join (join (join b968 b969) (join b970 b971)) (join (join b972 b973) (join b974 b975)))) (join (join (join (join b976 b977) (join b978 b979)) (join (join b980 b981) (join b982 b983))) (join (join (join b984 b985) (join b986 b987)) (join (join b988 b989) (join b990 b991))))) (join (join (join (join (join b992 b993) (join b994 b995)) (join (join b996 b997) (join b998 b999))) (join (join (join b1000 b1001) (join b1002 b1003)) (join (join b1004 b1005) (join b1006 b1007)))) (join (join (join (join b1008 b1009) (join b1010 b1011)) (join (join b1012 b1013) (join b1014 b1015))) (join (join (join b1016 b1017) (join b1018 b1019)) (join (join b1020 b1021) (join b1022 b1023))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r16 : Good 1538831 1587983 := by
  have b1024 : Good 1538831 1539599 := certified w21 _ 768
  have b1025 : Good 1539599 1540367 := certified w21 _ 768
  have b1026 : Good 1540367 1541135 := certified w21 _ 768
  have b1027 : Good 1541135 1541903 := certified w21 _ 768
  have b1028 : Good 1541903 1542671 := certified w21 _ 768
  have b1029 : Good 1542671 1543439 := certified w21 _ 768
  have b1030 : Good 1543439 1544207 := certified w21 _ 768
  have b1031 : Good 1544207 1544975 := certified w21 _ 768
  have b1032 : Good 1544975 1545743 := certified w21 _ 768
  have b1033 : Good 1545743 1546511 := certified w21 _ 768
  have b1034 : Good 1546511 1547279 := certified w21 _ 768
  have b1035 : Good 1547279 1548047 := certified w21 _ 768
  have b1036 : Good 1548047 1548815 := certified w21 _ 768
  have b1037 : Good 1548815 1549583 := certified w21 _ 768
  have b1038 : Good 1549583 1550351 := certified w21 _ 768
  have b1039 : Good 1550351 1551119 := certified w21 _ 768
  have b1040 : Good 1551119 1551887 := certified w21 _ 768
  have b1041 : Good 1551887 1552655 := certified w21 _ 768
  have b1042 : Good 1552655 1553423 := certified w21 _ 768
  have b1043 : Good 1553423 1554191 := certified w21 _ 768
  have b1044 : Good 1554191 1554959 := certified w21 _ 768
  have b1045 : Good 1554959 1555727 := certified w21 _ 768
  have b1046 : Good 1555727 1556495 := certified w21 _ 768
  have b1047 : Good 1556495 1557263 := certified w21 _ 768
  have b1048 : Good 1557263 1558031 := certified w21 _ 768
  have b1049 : Good 1558031 1558799 := certified w21 _ 768
  have b1050 : Good 1558799 1559567 := certified w21 _ 768
  have b1051 : Good 1559567 1560335 := certified w21 _ 768
  have b1052 : Good 1560335 1561103 := certified w21 _ 768
  have b1053 : Good 1561103 1561871 := certified w21 _ 768
  have b1054 : Good 1561871 1562639 := certified w21 _ 768
  have b1055 : Good 1562639 1563407 := certified w21 _ 768
  have b1056 : Good 1563407 1564175 := certified w21 _ 768
  have b1057 : Good 1564175 1564943 := certified w21 _ 768
  have b1058 : Good 1564943 1565711 := certified w21 _ 768
  have b1059 : Good 1565711 1566479 := certified w21 _ 768
  have b1060 : Good 1566479 1567247 := certified w21 _ 768
  have b1061 : Good 1567247 1568015 := certified w21 _ 768
  have b1062 : Good 1568015 1568783 := certified w21 _ 768
  have b1063 : Good 1568783 1569551 := certified w21 _ 768
  have b1064 : Good 1569551 1570319 := certified w21 _ 768
  have b1065 : Good 1570319 1571087 := certified w21 _ 768
  have b1066 : Good 1571087 1571855 := certified w21 _ 768
  have b1067 : Good 1571855 1572623 := certified w21 _ 768
  have b1068 : Good 1572623 1573391 := certified w21 _ 768
  have b1069 : Good 1573391 1574159 := certified w21 _ 768
  have b1070 : Good 1574159 1574927 := certified w21 _ 768
  have b1071 : Good 1574927 1575695 := certified w21 _ 768
  have b1072 : Good 1575695 1576463 := certified w21 _ 768
  have b1073 : Good 1576463 1577231 := certified w21 _ 768
  have b1074 : Good 1577231 1577999 := certified w21 _ 768
  have b1075 : Good 1577999 1578767 := certified w21 _ 768
  have b1076 : Good 1578767 1579535 := certified w21 _ 768
  have b1077 : Good 1579535 1580303 := certified w21 _ 768
  have b1078 : Good 1580303 1581071 := certified w21 _ 768
  have b1079 : Good 1581071 1581839 := certified w21 _ 768
  have b1080 : Good 1581839 1582607 := certified w21 _ 768
  have b1081 : Good 1582607 1583375 := certified w21 _ 768
  have b1082 : Good 1583375 1584143 := certified w21 _ 768
  have b1083 : Good 1584143 1584911 := certified w21 _ 768
  have b1084 : Good 1584911 1585679 := certified w21 _ 768
  have b1085 : Good 1585679 1586447 := certified w21 _ 768
  have b1086 : Good 1586447 1587215 := certified w21 _ 768
  have b1087 : Good 1587215 1587983 := certified w21 _ 768
  exact (join (join (join (join (join (join b1024 b1025) (join b1026 b1027)) (join (join b1028 b1029) (join b1030 b1031))) (join (join (join b1032 b1033) (join b1034 b1035)) (join (join b1036 b1037) (join b1038 b1039)))) (join (join (join (join b1040 b1041) (join b1042 b1043)) (join (join b1044 b1045) (join b1046 b1047))) (join (join (join b1048 b1049) (join b1050 b1051)) (join (join b1052 b1053) (join b1054 b1055))))) (join (join (join (join (join b1056 b1057) (join b1058 b1059)) (join (join b1060 b1061) (join b1062 b1063))) (join (join (join b1064 b1065) (join b1066 b1067)) (join (join b1068 b1069) (join b1070 b1071)))) (join (join (join (join b1072 b1073) (join b1074 b1075)) (join (join b1076 b1077) (join b1078 b1079))) (join (join (join b1080 b1081) (join b1082 b1083)) (join (join b1084 b1085) (join b1086 b1087))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r17 : Good 1587983 1637135 := by
  have b1088 : Good 1587983 1588751 := certified w21 _ 768
  have b1089 : Good 1588751 1589519 := certified w21 _ 768
  have b1090 : Good 1589519 1590287 := certified w21 _ 768
  have b1091 : Good 1590287 1591055 := certified w21 _ 768
  have b1092 : Good 1591055 1591823 := certified w21 _ 768
  have b1093 : Good 1591823 1592591 := certified w21 _ 768
  have b1094 : Good 1592591 1593359 := certified w21 _ 768
  have b1095 : Good 1593359 1594127 := certified w21 _ 768
  have b1096 : Good 1594127 1594895 := certified w21 _ 768
  have b1097 : Good 1594895 1595663 := certified w21 _ 768
  have b1098 : Good 1595663 1596431 := certified w21 _ 768
  have b1099 : Good 1596431 1597199 := certified w21 _ 768
  have b1100 : Good 1597199 1597967 := certified w21 _ 768
  have b1101 : Good 1597967 1598735 := certified w21 _ 768
  have b1102 : Good 1598735 1599503 := certified w21 _ 768
  have b1103 : Good 1599503 1600271 := certified w21 _ 768
  have b1104 : Good 1600271 1601039 := certified w21 _ 768
  have b1105 : Good 1601039 1601807 := certified w21 _ 768
  have b1106 : Good 1601807 1602575 := certified w21 _ 768
  have b1107 : Good 1602575 1603343 := certified w21 _ 768
  have b1108 : Good 1603343 1604111 := certified w21 _ 768
  have b1109 : Good 1604111 1604879 := certified w21 _ 768
  have b1110 : Good 1604879 1605647 := certified w21 _ 768
  have b1111 : Good 1605647 1606415 := certified w21 _ 768
  have b1112 : Good 1606415 1607183 := certified w21 _ 768
  have b1113 : Good 1607183 1607951 := certified w21 _ 768
  have b1114 : Good 1607951 1608719 := certified w21 _ 768
  have b1115 : Good 1608719 1609487 := certified w21 _ 768
  have b1116 : Good 1609487 1610255 := certified w21 _ 768
  have b1117 : Good 1610255 1611023 := certified w21 _ 768
  have b1118 : Good 1611023 1611791 := certified w21 _ 768
  have b1119 : Good 1611791 1612559 := certified w21 _ 768
  have b1120 : Good 1612559 1613327 := certified w21 _ 768
  have b1121 : Good 1613327 1614095 := certified w21 _ 768
  have b1122 : Good 1614095 1614863 := certified w21 _ 768
  have b1123 : Good 1614863 1615631 := certified w21 _ 768
  have b1124 : Good 1615631 1616399 := certified w21 _ 768
  have b1125 : Good 1616399 1617167 := certified w21 _ 768
  have b1126 : Good 1617167 1617935 := certified w21 _ 768
  have b1127 : Good 1617935 1618703 := certified w21 _ 768
  have b1128 : Good 1618703 1619471 := certified w21 _ 768
  have b1129 : Good 1619471 1620239 := certified w21 _ 768
  have b1130 : Good 1620239 1621007 := certified w21 _ 768
  have b1131 : Good 1621007 1621775 := certified w21 _ 768
  have b1132 : Good 1621775 1622543 := certified w21 _ 768
  have b1133 : Good 1622543 1623311 := certified w21 _ 768
  have b1134 : Good 1623311 1624079 := certified w21 _ 768
  have b1135 : Good 1624079 1624847 := certified w21 _ 768
  have b1136 : Good 1624847 1625615 := certified w21 _ 768
  have b1137 : Good 1625615 1626383 := certified w21 _ 768
  have b1138 : Good 1626383 1627151 := certified w21 _ 768
  have b1139 : Good 1627151 1627919 := certified w21 _ 768
  have b1140 : Good 1627919 1628687 := certified w21 _ 768
  have b1141 : Good 1628687 1629455 := certified w21 _ 768
  have b1142 : Good 1629455 1630223 := certified w21 _ 768
  have b1143 : Good 1630223 1630991 := certified w21 _ 768
  have b1144 : Good 1630991 1631759 := certified w21 _ 768
  have b1145 : Good 1631759 1632527 := certified w21 _ 768
  have b1146 : Good 1632527 1633295 := certified w21 _ 768
  have b1147 : Good 1633295 1634063 := certified w21 _ 768
  have b1148 : Good 1634063 1634831 := certified w21 _ 768
  have b1149 : Good 1634831 1635599 := certified w21 _ 768
  have b1150 : Good 1635599 1636367 := certified w21 _ 768
  have b1151 : Good 1636367 1637135 := certified w21 _ 768
  exact (join (join (join (join (join (join b1088 b1089) (join b1090 b1091)) (join (join b1092 b1093) (join b1094 b1095))) (join (join (join b1096 b1097) (join b1098 b1099)) (join (join b1100 b1101) (join b1102 b1103)))) (join (join (join (join b1104 b1105) (join b1106 b1107)) (join (join b1108 b1109) (join b1110 b1111))) (join (join (join b1112 b1113) (join b1114 b1115)) (join (join b1116 b1117) (join b1118 b1119))))) (join (join (join (join (join b1120 b1121) (join b1122 b1123)) (join (join b1124 b1125) (join b1126 b1127))) (join (join (join b1128 b1129) (join b1130 b1131)) (join (join b1132 b1133) (join b1134 b1135)))) (join (join (join (join b1136 b1137) (join b1138 b1139)) (join (join b1140 b1141) (join b1142 b1143))) (join (join (join b1144 b1145) (join b1146 b1147)) (join (join b1148 b1149) (join b1150 b1151))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r18 : Good 1637135 1686287 := by
  have b1152 : Good 1637135 1637903 := certified w21 _ 768
  have b1153 : Good 1637903 1638671 := certified w21 _ 768
  have b1154 : Good 1638671 1639439 := certified w21 _ 768
  have b1155 : Good 1639439 1640207 := certified w21 _ 768
  have b1156 : Good 1640207 1640975 := certified w21 _ 768
  have b1157 : Good 1640975 1641743 := certified w21 _ 768
  have b1158 : Good 1641743 1642511 := certified w21 _ 768
  have b1159 : Good 1642511 1643279 := certified w21 _ 768
  have b1160 : Good 1643279 1644047 := certified w21 _ 768
  have b1161 : Good 1644047 1644815 := certified w21 _ 768
  have b1162 : Good 1644815 1645583 := certified w21 _ 768
  have b1163 : Good 1645583 1646351 := certified w21 _ 768
  have b1164 : Good 1646351 1647119 := certified w21 _ 768
  have b1165 : Good 1647119 1647887 := certified w21 _ 768
  have b1166 : Good 1647887 1648655 := certified w21 _ 768
  have b1167 : Good 1648655 1649423 := certified w21 _ 768
  have b1168 : Good 1649423 1650191 := certified w21 _ 768
  have b1169 : Good 1650191 1650959 := certified w21 _ 768
  have b1170 : Good 1650959 1651727 := certified w21 _ 768
  have b1171 : Good 1651727 1652495 := certified w21 _ 768
  have b1172 : Good 1652495 1653263 := certified w21 _ 768
  have b1173 : Good 1653263 1654031 := certified w21 _ 768
  have b1174 : Good 1654031 1654799 := certified w21 _ 768
  have b1175 : Good 1654799 1655567 := certified w21 _ 768
  have b1176 : Good 1655567 1656335 := certified w21 _ 768
  have b1177 : Good 1656335 1657103 := certified w21 _ 768
  have b1178 : Good 1657103 1657871 := certified w21 _ 768
  have b1179 : Good 1657871 1658639 := certified w21 _ 768
  have b1180 : Good 1658639 1659407 := certified w21 _ 768
  have b1181 : Good 1659407 1660175 := certified w21 _ 768
  have b1182 : Good 1660175 1660943 := certified w21 _ 768
  have b1183 : Good 1660943 1661711 := certified w21 _ 768
  have b1184 : Good 1661711 1662479 := certified w21 _ 768
  have b1185 : Good 1662479 1663247 := certified w21 _ 768
  have b1186 : Good 1663247 1664015 := certified w21 _ 768
  have b1187 : Good 1664015 1664783 := certified w21 _ 768
  have b1188 : Good 1664783 1665551 := certified w21 _ 768
  have b1189 : Good 1665551 1666319 := certified w21 _ 768
  have b1190 : Good 1666319 1667087 := certified w21 _ 768
  have b1191 : Good 1667087 1667855 := certified w21 _ 768
  have b1192 : Good 1667855 1668623 := certified w21 _ 768
  have b1193 : Good 1668623 1669391 := certified w21 _ 768
  have b1194 : Good 1669391 1670159 := certified w21 _ 768
  have b1195 : Good 1670159 1670927 := certified w21 _ 768
  have b1196 : Good 1670927 1671695 := certified w21 _ 768
  have b1197 : Good 1671695 1672463 := certified w21 _ 768
  have b1198 : Good 1672463 1673231 := certified w21 _ 768
  have b1199 : Good 1673231 1673999 := certified w21 _ 768
  have b1200 : Good 1673999 1674767 := certified w21 _ 768
  have b1201 : Good 1674767 1675535 := certified w21 _ 768
  have b1202 : Good 1675535 1676303 := certified w21 _ 768
  have b1203 : Good 1676303 1677071 := certified w21 _ 768
  have b1204 : Good 1677071 1677839 := certified w21 _ 768
  have b1205 : Good 1677839 1678607 := certified w21 _ 768
  have b1206 : Good 1678607 1679375 := certified w21 _ 768
  have b1207 : Good 1679375 1680143 := certified w21 _ 768
  have b1208 : Good 1680143 1680911 := certified w21 _ 768
  have b1209 : Good 1680911 1681679 := certified w21 _ 768
  have b1210 : Good 1681679 1682447 := certified w21 _ 768
  have b1211 : Good 1682447 1683215 := certified w21 _ 768
  have b1212 : Good 1683215 1683983 := certified w21 _ 768
  have b1213 : Good 1683983 1684751 := certified w21 _ 768
  have b1214 : Good 1684751 1685519 := certified w21 _ 768
  have b1215 : Good 1685519 1686287 := certified w21 _ 768
  exact (join (join (join (join (join (join b1152 b1153) (join b1154 b1155)) (join (join b1156 b1157) (join b1158 b1159))) (join (join (join b1160 b1161) (join b1162 b1163)) (join (join b1164 b1165) (join b1166 b1167)))) (join (join (join (join b1168 b1169) (join b1170 b1171)) (join (join b1172 b1173) (join b1174 b1175))) (join (join (join b1176 b1177) (join b1178 b1179)) (join (join b1180 b1181) (join b1182 b1183))))) (join (join (join (join (join b1184 b1185) (join b1186 b1187)) (join (join b1188 b1189) (join b1190 b1191))) (join (join (join b1192 b1193) (join b1194 b1195)) (join (join b1196 b1197) (join b1198 b1199)))) (join (join (join (join b1200 b1201) (join b1202 b1203)) (join (join b1204 b1205) (join b1206 b1207))) (join (join (join b1208 b1209) (join b1210 b1211)) (join (join b1212 b1213) (join b1214 b1215))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r19 : Good 1686287 1735439 := by
  have b1216 : Good 1686287 1687055 := certified w21 _ 768
  have b1217 : Good 1687055 1687823 := certified w21 _ 768
  have b1218 : Good 1687823 1688591 := certified w21 _ 768
  have b1219 : Good 1688591 1689359 := certified w21 _ 768
  have b1220 : Good 1689359 1690127 := certified w21 _ 768
  have b1221 : Good 1690127 1690895 := certified w21 _ 768
  have b1222 : Good 1690895 1691663 := certified w21 _ 768
  have b1223 : Good 1691663 1692431 := certified w21 _ 768
  have b1224 : Good 1692431 1693199 := certified w21 _ 768
  have b1225 : Good 1693199 1693967 := certified w21 _ 768
  have b1226 : Good 1693967 1694735 := certified w21 _ 768
  have b1227 : Good 1694735 1695503 := certified w21 _ 768
  have b1228 : Good 1695503 1696271 := certified w21 _ 768
  have b1229 : Good 1696271 1697039 := certified w21 _ 768
  have b1230 : Good 1697039 1697807 := certified w21 _ 768
  have b1231 : Good 1697807 1698575 := certified w21 _ 768
  have b1232 : Good 1698575 1699343 := certified w21 _ 768
  have b1233 : Good 1699343 1700111 := certified w21 _ 768
  have b1234 : Good 1700111 1700879 := certified w21 _ 768
  have b1235 : Good 1700879 1701647 := certified w21 _ 768
  have b1236 : Good 1701647 1702415 := certified w21 _ 768
  have b1237 : Good 1702415 1703183 := certified w21 _ 768
  have b1238 : Good 1703183 1703951 := certified w21 _ 768
  have b1239 : Good 1703951 1704719 := certified w21 _ 768
  have b1240 : Good 1704719 1705487 := certified w21 _ 768
  have b1241 : Good 1705487 1706255 := certified w21 _ 768
  have b1242 : Good 1706255 1707023 := certified w21 _ 768
  have b1243 : Good 1707023 1707791 := certified w21 _ 768
  have b1244 : Good 1707791 1708559 := certified w21 _ 768
  have b1245 : Good 1708559 1709327 := certified w21 _ 768
  have b1246 : Good 1709327 1710095 := certified w21 _ 768
  have b1247 : Good 1710095 1710863 := certified w21 _ 768
  have b1248 : Good 1710863 1711631 := certified w21 _ 768
  have b1249 : Good 1711631 1712399 := certified w21 _ 768
  have b1250 : Good 1712399 1713167 := certified w21 _ 768
  have b1251 : Good 1713167 1713935 := certified w21 _ 768
  have b1252 : Good 1713935 1714703 := certified w21 _ 768
  have b1253 : Good 1714703 1715471 := certified w21 _ 768
  have b1254 : Good 1715471 1716239 := certified w21 _ 768
  have b1255 : Good 1716239 1717007 := certified w21 _ 768
  have b1256 : Good 1717007 1717775 := certified w21 _ 768
  have b1257 : Good 1717775 1718543 := certified w21 _ 768
  have b1258 : Good 1718543 1719311 := certified w21 _ 768
  have b1259 : Good 1719311 1720079 := certified w21 _ 768
  have b1260 : Good 1720079 1720847 := certified w21 _ 768
  have b1261 : Good 1720847 1721615 := certified w21 _ 768
  have b1262 : Good 1721615 1722383 := certified w21 _ 768
  have b1263 : Good 1722383 1723151 := certified w21 _ 768
  have b1264 : Good 1723151 1723919 := certified w21 _ 768
  have b1265 : Good 1723919 1724687 := certified w21 _ 768
  have b1266 : Good 1724687 1725455 := certified w21 _ 768
  have b1267 : Good 1725455 1726223 := certified w21 _ 768
  have b1268 : Good 1726223 1726991 := certified w21 _ 768
  have b1269 : Good 1726991 1727759 := certified w21 _ 768
  have b1270 : Good 1727759 1728527 := certified w21 _ 768
  have b1271 : Good 1728527 1729295 := certified w21 _ 768
  have b1272 : Good 1729295 1730063 := certified w21 _ 768
  have b1273 : Good 1730063 1730831 := certified w21 _ 768
  have b1274 : Good 1730831 1731599 := certified w21 _ 768
  have b1275 : Good 1731599 1732367 := certified w21 _ 768
  have b1276 : Good 1732367 1733135 := certified w21 _ 768
  have b1277 : Good 1733135 1733903 := certified w21 _ 768
  have b1278 : Good 1733903 1734671 := certified w21 _ 768
  have b1279 : Good 1734671 1735439 := certified w21 _ 768
  exact (join (join (join (join (join (join b1216 b1217) (join b1218 b1219)) (join (join b1220 b1221) (join b1222 b1223))) (join (join (join b1224 b1225) (join b1226 b1227)) (join (join b1228 b1229) (join b1230 b1231)))) (join (join (join (join b1232 b1233) (join b1234 b1235)) (join (join b1236 b1237) (join b1238 b1239))) (join (join (join b1240 b1241) (join b1242 b1243)) (join (join b1244 b1245) (join b1246 b1247))))) (join (join (join (join (join b1248 b1249) (join b1250 b1251)) (join (join b1252 b1253) (join b1254 b1255))) (join (join (join b1256 b1257) (join b1258 b1259)) (join (join b1260 b1261) (join b1262 b1263)))) (join (join (join (join b1264 b1265) (join b1266 b1267)) (join (join b1268 b1269) (join b1270 b1271))) (join (join (join b1272 b1273) (join b1274 b1275)) (join (join b1276 b1277) (join b1278 b1279))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r20 : Good 1735439 1784591 := by
  have b1280 : Good 1735439 1736207 := certified w21 _ 768
  have b1281 : Good 1736207 1736975 := certified w21 _ 768
  have b1282 : Good 1736975 1737743 := certified w21 _ 768
  have b1283 : Good 1737743 1738511 := certified w21 _ 768
  have b1284 : Good 1738511 1739279 := certified w21 _ 768
  have b1285 : Good 1739279 1740047 := certified w21 _ 768
  have b1286 : Good 1740047 1740815 := certified w21 _ 768
  have b1287 : Good 1740815 1741583 := certified w21 _ 768
  have b1288 : Good 1741583 1742351 := certified w21 _ 768
  have b1289 : Good 1742351 1743119 := certified w21 _ 768
  have b1290 : Good 1743119 1743887 := certified w21 _ 768
  have b1291 : Good 1743887 1744655 := certified w21 _ 768
  have b1292 : Good 1744655 1745423 := certified w21 _ 768
  have b1293 : Good 1745423 1746191 := certified w21 _ 768
  have b1294 : Good 1746191 1746959 := certified w21 _ 768
  have b1295 : Good 1746959 1747727 := certified w21 _ 768
  have b1296 : Good 1747727 1748495 := certified w21 _ 768
  have b1297 : Good 1748495 1749263 := certified w21 _ 768
  have b1298 : Good 1749263 1750031 := certified w21 _ 768
  have b1299 : Good 1750031 1750799 := certified w21 _ 768
  have b1300 : Good 1750799 1751567 := certified w21 _ 768
  have b1301 : Good 1751567 1752335 := certified w21 _ 768
  have b1302 : Good 1752335 1753103 := certified w21 _ 768
  have b1303 : Good 1753103 1753871 := certified w21 _ 768
  have b1304 : Good 1753871 1754639 := certified w21 _ 768
  have b1305 : Good 1754639 1755407 := certified w21 _ 768
  have b1306 : Good 1755407 1756175 := certified w21 _ 768
  have b1307 : Good 1756175 1756943 := certified w21 _ 768
  have b1308 : Good 1756943 1757711 := certified w21 _ 768
  have b1309 : Good 1757711 1758479 := certified w21 _ 768
  have b1310 : Good 1758479 1759247 := certified w21 _ 768
  have b1311 : Good 1759247 1760015 := certified w21 _ 768
  have b1312 : Good 1760015 1760783 := certified w21 _ 768
  have b1313 : Good 1760783 1761551 := certified w21 _ 768
  have b1314 : Good 1761551 1762319 := certified w21 _ 768
  have b1315 : Good 1762319 1763087 := certified w21 _ 768
  have b1316 : Good 1763087 1763855 := certified w21 _ 768
  have b1317 : Good 1763855 1764623 := certified w21 _ 768
  have b1318 : Good 1764623 1765391 := certified w21 _ 768
  have b1319 : Good 1765391 1766159 := certified w21 _ 768
  have b1320 : Good 1766159 1766927 := certified w21 _ 768
  have b1321 : Good 1766927 1767695 := certified w21 _ 768
  have b1322 : Good 1767695 1768463 := certified w21 _ 768
  have b1323 : Good 1768463 1769231 := certified w21 _ 768
  have b1324 : Good 1769231 1769999 := certified w21 _ 768
  have b1325 : Good 1769999 1770767 := certified w21 _ 768
  have b1326 : Good 1770767 1771535 := certified w21 _ 768
  have b1327 : Good 1771535 1772303 := certified w21 _ 768
  have b1328 : Good 1772303 1773071 := certified w21 _ 768
  have b1329 : Good 1773071 1773839 := certified w21 _ 768
  have b1330 : Good 1773839 1774607 := certified w21 _ 768
  have b1331 : Good 1774607 1775375 := certified w21 _ 768
  have b1332 : Good 1775375 1776143 := certified w21 _ 768
  have b1333 : Good 1776143 1776911 := certified w21 _ 768
  have b1334 : Good 1776911 1777679 := certified w21 _ 768
  have b1335 : Good 1777679 1778447 := certified w21 _ 768
  have b1336 : Good 1778447 1779215 := certified w21 _ 768
  have b1337 : Good 1779215 1779983 := certified w21 _ 768
  have b1338 : Good 1779983 1780751 := certified w21 _ 768
  have b1339 : Good 1780751 1781519 := certified w21 _ 768
  have b1340 : Good 1781519 1782287 := certified w21 _ 768
  have b1341 : Good 1782287 1783055 := certified w21 _ 768
  have b1342 : Good 1783055 1783823 := certified w21 _ 768
  have b1343 : Good 1783823 1784591 := certified w21 _ 768
  exact (join (join (join (join (join (join b1280 b1281) (join b1282 b1283)) (join (join b1284 b1285) (join b1286 b1287))) (join (join (join b1288 b1289) (join b1290 b1291)) (join (join b1292 b1293) (join b1294 b1295)))) (join (join (join (join b1296 b1297) (join b1298 b1299)) (join (join b1300 b1301) (join b1302 b1303))) (join (join (join b1304 b1305) (join b1306 b1307)) (join (join b1308 b1309) (join b1310 b1311))))) (join (join (join (join (join b1312 b1313) (join b1314 b1315)) (join (join b1316 b1317) (join b1318 b1319))) (join (join (join b1320 b1321) (join b1322 b1323)) (join (join b1324 b1325) (join b1326 b1327)))) (join (join (join (join b1328 b1329) (join b1330 b1331)) (join (join b1332 b1333) (join b1334 b1335))) (join (join (join b1336 b1337) (join b1338 b1339)) (join (join b1340 b1341) (join b1342 b1343))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r21 : Good 1784591 1833743 := by
  have b1344 : Good 1784591 1785359 := certified w21 _ 768
  have b1345 : Good 1785359 1786127 := certified w21 _ 768
  have b1346 : Good 1786127 1786895 := certified w21 _ 768
  have b1347 : Good 1786895 1787663 := certified w21 _ 768
  have b1348 : Good 1787663 1788431 := certified w21 _ 768
  have b1349 : Good 1788431 1789199 := certified w21 _ 768
  have b1350 : Good 1789199 1789967 := certified w21 _ 768
  have b1351 : Good 1789967 1790735 := certified w21 _ 768
  have b1352 : Good 1790735 1791503 := certified w21 _ 768
  have b1353 : Good 1791503 1792271 := certified w21 _ 768
  have b1354 : Good 1792271 1793039 := certified w21 _ 768
  have b1355 : Good 1793039 1793807 := certified w21 _ 768
  have b1356 : Good 1793807 1794575 := certified w21 _ 768
  have b1357 : Good 1794575 1795343 := certified w21 _ 768
  have b1358 : Good 1795343 1796111 := certified w21 _ 768
  have b1359 : Good 1796111 1796879 := certified w21 _ 768
  have b1360 : Good 1796879 1797647 := certified w21 _ 768
  have b1361 : Good 1797647 1798415 := certified w21 _ 768
  have b1362 : Good 1798415 1799183 := certified w21 _ 768
  have b1363 : Good 1799183 1799951 := certified w21 _ 768
  have b1364 : Good 1799951 1800719 := certified w21 _ 768
  have b1365 : Good 1800719 1801487 := certified w21 _ 768
  have b1366 : Good 1801487 1802255 := certified w21 _ 768
  have b1367 : Good 1802255 1803023 := certified w21 _ 768
  have b1368 : Good 1803023 1803791 := certified w21 _ 768
  have b1369 : Good 1803791 1804559 := certified w21 _ 768
  have b1370 : Good 1804559 1805327 := certified w21 _ 768
  have b1371 : Good 1805327 1806095 := certified w21 _ 768
  have b1372 : Good 1806095 1806863 := certified w21 _ 768
  have b1373 : Good 1806863 1807631 := certified w21 _ 768
  have b1374 : Good 1807631 1808399 := certified w21 _ 768
  have b1375 : Good 1808399 1809167 := certified w21 _ 768
  have b1376 : Good 1809167 1809935 := certified w21 _ 768
  have b1377 : Good 1809935 1810703 := certified w21 _ 768
  have b1378 : Good 1810703 1811471 := certified w21 _ 768
  have b1379 : Good 1811471 1812239 := certified w21 _ 768
  have b1380 : Good 1812239 1813007 := certified w21 _ 768
  have b1381 : Good 1813007 1813775 := certified w21 _ 768
  have b1382 : Good 1813775 1814543 := certified w21 _ 768
  have b1383 : Good 1814543 1815311 := certified w21 _ 768
  have b1384 : Good 1815311 1816079 := certified w21 _ 768
  have b1385 : Good 1816079 1816847 := certified w21 _ 768
  have b1386 : Good 1816847 1817615 := certified w21 _ 768
  have b1387 : Good 1817615 1818383 := certified w21 _ 768
  have b1388 : Good 1818383 1819151 := certified w21 _ 768
  have b1389 : Good 1819151 1819919 := certified w21 _ 768
  have b1390 : Good 1819919 1820687 := certified w21 _ 768
  have b1391 : Good 1820687 1821455 := certified w21 _ 768
  have b1392 : Good 1821455 1822223 := certified w21 _ 768
  have b1393 : Good 1822223 1822991 := certified w21 _ 768
  have b1394 : Good 1822991 1823759 := certified w21 _ 768
  have b1395 : Good 1823759 1824527 := certified w21 _ 768
  have b1396 : Good 1824527 1825295 := certified w21 _ 768
  have b1397 : Good 1825295 1826063 := certified w21 _ 768
  have b1398 : Good 1826063 1826831 := certified w21 _ 768
  have b1399 : Good 1826831 1827599 := certified w21 _ 768
  have b1400 : Good 1827599 1828367 := certified w21 _ 768
  have b1401 : Good 1828367 1829135 := certified w21 _ 768
  have b1402 : Good 1829135 1829903 := certified w21 _ 768
  have b1403 : Good 1829903 1830671 := certified w21 _ 768
  have b1404 : Good 1830671 1831439 := certified w21 _ 768
  have b1405 : Good 1831439 1832207 := certified w21 _ 768
  have b1406 : Good 1832207 1832975 := certified w21 _ 768
  have b1407 : Good 1832975 1833743 := certified w21 _ 768
  exact (join (join (join (join (join (join b1344 b1345) (join b1346 b1347)) (join (join b1348 b1349) (join b1350 b1351))) (join (join (join b1352 b1353) (join b1354 b1355)) (join (join b1356 b1357) (join b1358 b1359)))) (join (join (join (join b1360 b1361) (join b1362 b1363)) (join (join b1364 b1365) (join b1366 b1367))) (join (join (join b1368 b1369) (join b1370 b1371)) (join (join b1372 b1373) (join b1374 b1375))))) (join (join (join (join (join b1376 b1377) (join b1378 b1379)) (join (join b1380 b1381) (join b1382 b1383))) (join (join (join b1384 b1385) (join b1386 b1387)) (join (join b1388 b1389) (join b1390 b1391)))) (join (join (join (join b1392 b1393) (join b1394 b1395)) (join (join b1396 b1397) (join b1398 b1399))) (join (join (join b1400 b1401) (join b1402 b1403)) (join (join b1404 b1405) (join b1406 b1407))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r22 : Good 1833743 1882895 := by
  have b1408 : Good 1833743 1834511 := certified w21 _ 768
  have b1409 : Good 1834511 1835279 := certified w21 _ 768
  have b1410 : Good 1835279 1836047 := certified w21 _ 768
  have b1411 : Good 1836047 1836815 := certified w21 _ 768
  have b1412 : Good 1836815 1837583 := certified w21 _ 768
  have b1413 : Good 1837583 1838351 := certified w21 _ 768
  have b1414 : Good 1838351 1839119 := certified w21 _ 768
  have b1415 : Good 1839119 1839887 := certified w21 _ 768
  have b1416 : Good 1839887 1840655 := certified w21 _ 768
  have b1417 : Good 1840655 1841423 := certified w21 _ 768
  have b1418 : Good 1841423 1842191 := certified w21 _ 768
  have b1419 : Good 1842191 1842959 := certified w21 _ 768
  have b1420 : Good 1842959 1843727 := certified w21 _ 768
  have b1421 : Good 1843727 1844495 := certified w21 _ 768
  have b1422 : Good 1844495 1845263 := certified w21 _ 768
  have b1423 : Good 1845263 1846031 := certified w21 _ 768
  have b1424 : Good 1846031 1846799 := certified w21 _ 768
  have b1425 : Good 1846799 1847567 := certified w21 _ 768
  have b1426 : Good 1847567 1848335 := certified w21 _ 768
  have b1427 : Good 1848335 1849103 := certified w21 _ 768
  have b1428 : Good 1849103 1849871 := certified w21 _ 768
  have b1429 : Good 1849871 1850639 := certified w21 _ 768
  have b1430 : Good 1850639 1851407 := certified w21 _ 768
  have b1431 : Good 1851407 1852175 := certified w21 _ 768
  have b1432 : Good 1852175 1852943 := certified w21 _ 768
  have b1433 : Good 1852943 1853711 := certified w21 _ 768
  have b1434 : Good 1853711 1854479 := certified w21 _ 768
  have b1435 : Good 1854479 1855247 := certified w21 _ 768
  have b1436 : Good 1855247 1856015 := certified w21 _ 768
  have b1437 : Good 1856015 1856783 := certified w21 _ 768
  have b1438 : Good 1856783 1857551 := certified w21 _ 768
  have b1439 : Good 1857551 1858319 := certified w21 _ 768
  have b1440 : Good 1858319 1859087 := certified w21 _ 768
  have b1441 : Good 1859087 1859855 := certified w21 _ 768
  have b1442 : Good 1859855 1860623 := certified w21 _ 768
  have b1443 : Good 1860623 1861391 := certified w21 _ 768
  have b1444 : Good 1861391 1862159 := certified w21 _ 768
  have b1445 : Good 1862159 1862927 := certified w21 _ 768
  have b1446 : Good 1862927 1863695 := certified w21 _ 768
  have b1447 : Good 1863695 1864463 := certified w21 _ 768
  have b1448 : Good 1864463 1865231 := certified w21 _ 768
  have b1449 : Good 1865231 1865999 := certified w21 _ 768
  have b1450 : Good 1865999 1866767 := certified w21 _ 768
  have b1451 : Good 1866767 1867535 := certified w21 _ 768
  have b1452 : Good 1867535 1868303 := certified w21 _ 768
  have b1453 : Good 1868303 1869071 := certified w21 _ 768
  have b1454 : Good 1869071 1869839 := certified w21 _ 768
  have b1455 : Good 1869839 1870607 := certified w21 _ 768
  have b1456 : Good 1870607 1871375 := certified w21 _ 768
  have b1457 : Good 1871375 1872143 := certified w21 _ 768
  have b1458 : Good 1872143 1872911 := certified w21 _ 768
  have b1459 : Good 1872911 1873679 := certified w21 _ 768
  have b1460 : Good 1873679 1874447 := certified w21 _ 768
  have b1461 : Good 1874447 1875215 := certified w21 _ 768
  have b1462 : Good 1875215 1875983 := certified w21 _ 768
  have b1463 : Good 1875983 1876751 := certified w21 _ 768
  have b1464 : Good 1876751 1877519 := certified w21 _ 768
  have b1465 : Good 1877519 1878287 := certified w21 _ 768
  have b1466 : Good 1878287 1879055 := certified w21 _ 768
  have b1467 : Good 1879055 1879823 := certified w21 _ 768
  have b1468 : Good 1879823 1880591 := certified w21 _ 768
  have b1469 : Good 1880591 1881359 := certified w21 _ 768
  have b1470 : Good 1881359 1882127 := certified w21 _ 768
  have b1471 : Good 1882127 1882895 := certified w21 _ 768
  exact (join (join (join (join (join (join b1408 b1409) (join b1410 b1411)) (join (join b1412 b1413) (join b1414 b1415))) (join (join (join b1416 b1417) (join b1418 b1419)) (join (join b1420 b1421) (join b1422 b1423)))) (join (join (join (join b1424 b1425) (join b1426 b1427)) (join (join b1428 b1429) (join b1430 b1431))) (join (join (join b1432 b1433) (join b1434 b1435)) (join (join b1436 b1437) (join b1438 b1439))))) (join (join (join (join (join b1440 b1441) (join b1442 b1443)) (join (join b1444 b1445) (join b1446 b1447))) (join (join (join b1448 b1449) (join b1450 b1451)) (join (join b1452 b1453) (join b1454 b1455)))) (join (join (join (join b1456 b1457) (join b1458 b1459)) (join (join b1460 b1461) (join b1462 b1463))) (join (join (join b1464 b1465) (join b1466 b1467)) (join (join b1468 b1469) (join b1470 b1471))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r23 : Good 1882895 1932047 := by
  have b1472 : Good 1882895 1883663 := certified w21 _ 768
  have b1473 : Good 1883663 1884431 := certified w21 _ 768
  have b1474 : Good 1884431 1885199 := certified w21 _ 768
  have b1475 : Good 1885199 1885967 := certified w21 _ 768
  have b1476 : Good 1885967 1886735 := certified w21 _ 768
  have b1477 : Good 1886735 1887503 := certified w21 _ 768
  have b1478 : Good 1887503 1888271 := certified w21 _ 768
  have b1479 : Good 1888271 1889039 := certified w21 _ 768
  have b1480 : Good 1889039 1889807 := certified w21 _ 768
  have b1481 : Good 1889807 1890575 := certified w21 _ 768
  have b1482 : Good 1890575 1891343 := certified w21 _ 768
  have b1483 : Good 1891343 1892111 := certified w21 _ 768
  have b1484 : Good 1892111 1892879 := certified w21 _ 768
  have b1485 : Good 1892879 1893647 := certified w21 _ 768
  have b1486 : Good 1893647 1894415 := certified w21 _ 768
  have b1487 : Good 1894415 1895183 := certified w21 _ 768
  have b1488 : Good 1895183 1895951 := certified w21 _ 768
  have b1489 : Good 1895951 1896719 := certified w21 _ 768
  have b1490 : Good 1896719 1897487 := certified w21 _ 768
  have b1491 : Good 1897487 1898255 := certified w21 _ 768
  have b1492 : Good 1898255 1899023 := certified w21 _ 768
  have b1493 : Good 1899023 1899791 := certified w21 _ 768
  have b1494 : Good 1899791 1900559 := certified w21 _ 768
  have b1495 : Good 1900559 1901327 := certified w21 _ 768
  have b1496 : Good 1901327 1902095 := certified w21 _ 768
  have b1497 : Good 1902095 1902863 := certified w21 _ 768
  have b1498 : Good 1902863 1903631 := certified w21 _ 768
  have b1499 : Good 1903631 1904399 := certified w21 _ 768
  have b1500 : Good 1904399 1905167 := certified w21 _ 768
  have b1501 : Good 1905167 1905935 := certified w21 _ 768
  have b1502 : Good 1905935 1906703 := certified w21 _ 768
  have b1503 : Good 1906703 1907471 := certified w21 _ 768
  have b1504 : Good 1907471 1908239 := certified w21 _ 768
  have b1505 : Good 1908239 1909007 := certified w21 _ 768
  have b1506 : Good 1909007 1909775 := certified w21 _ 768
  have b1507 : Good 1909775 1910543 := certified w21 _ 768
  have b1508 : Good 1910543 1911311 := certified w21 _ 768
  have b1509 : Good 1911311 1912079 := certified w21 _ 768
  have b1510 : Good 1912079 1912847 := certified w21 _ 768
  have b1511 : Good 1912847 1913615 := certified w21 _ 768
  have b1512 : Good 1913615 1914383 := certified w21 _ 768
  have b1513 : Good 1914383 1915151 := certified w21 _ 768
  have b1514 : Good 1915151 1915919 := certified w21 _ 768
  have b1515 : Good 1915919 1916687 := certified w21 _ 768
  have b1516 : Good 1916687 1917455 := certified w21 _ 768
  have b1517 : Good 1917455 1918223 := certified w21 _ 768
  have b1518 : Good 1918223 1918991 := certified w21 _ 768
  have b1519 : Good 1918991 1919759 := certified w21 _ 768
  have b1520 : Good 1919759 1920527 := certified w21 _ 768
  have b1521 : Good 1920527 1921295 := certified w21 _ 768
  have b1522 : Good 1921295 1922063 := certified w21 _ 768
  have b1523 : Good 1922063 1922831 := certified w21 _ 768
  have b1524 : Good 1922831 1923599 := certified w21 _ 768
  have b1525 : Good 1923599 1924367 := certified w21 _ 768
  have b1526 : Good 1924367 1925135 := certified w21 _ 768
  have b1527 : Good 1925135 1925903 := certified w21 _ 768
  have b1528 : Good 1925903 1926671 := certified w21 _ 768
  have b1529 : Good 1926671 1927439 := certified w21 _ 768
  have b1530 : Good 1927439 1928207 := certified w21 _ 768
  have b1531 : Good 1928207 1928975 := certified w21 _ 768
  have b1532 : Good 1928975 1929743 := certified w21 _ 768
  have b1533 : Good 1929743 1930511 := certified w21 _ 768
  have b1534 : Good 1930511 1931279 := certified w21 _ 768
  have b1535 : Good 1931279 1932047 := certified w21 _ 768
  exact (join (join (join (join (join (join b1472 b1473) (join b1474 b1475)) (join (join b1476 b1477) (join b1478 b1479))) (join (join (join b1480 b1481) (join b1482 b1483)) (join (join b1484 b1485) (join b1486 b1487)))) (join (join (join (join b1488 b1489) (join b1490 b1491)) (join (join b1492 b1493) (join b1494 b1495))) (join (join (join b1496 b1497) (join b1498 b1499)) (join (join b1500 b1501) (join b1502 b1503))))) (join (join (join (join (join b1504 b1505) (join b1506 b1507)) (join (join b1508 b1509) (join b1510 b1511))) (join (join (join b1512 b1513) (join b1514 b1515)) (join (join b1516 b1517) (join b1518 b1519)))) (join (join (join (join b1520 b1521) (join b1522 b1523)) (join (join b1524 b1525) (join b1526 b1527))) (join (join (join b1528 b1529) (join b1530 b1531)) (join (join b1532 b1533) (join b1534 b1535))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r24 : Good 1932047 1981199 := by
  have b1536 : Good 1932047 1932815 := certified w21 _ 768
  have b1537 : Good 1932815 1933583 := certified w21 _ 768
  have b1538 : Good 1933583 1934351 := certified w21 _ 768
  have b1539 : Good 1934351 1935119 := certified w21 _ 768
  have b1540 : Good 1935119 1935887 := certified w21 _ 768
  have b1541 : Good 1935887 1936655 := certified w21 _ 768
  have b1542 : Good 1936655 1937423 := certified w21 _ 768
  have b1543 : Good 1937423 1938191 := certified w21 _ 768
  have b1544 : Good 1938191 1938959 := certified w21 _ 768
  have b1545 : Good 1938959 1939727 := certified w21 _ 768
  have b1546 : Good 1939727 1940495 := certified w21 _ 768
  have b1547 : Good 1940495 1941263 := certified w21 _ 768
  have b1548 : Good 1941263 1942031 := certified w21 _ 768
  have b1549 : Good 1942031 1942799 := certified w21 _ 768
  have b1550 : Good 1942799 1943567 := certified w21 _ 768
  have b1551 : Good 1943567 1944335 := certified w21 _ 768
  have b1552 : Good 1944335 1945103 := certified w21 _ 768
  have b1553 : Good 1945103 1945871 := certified w21 _ 768
  have b1554 : Good 1945871 1946639 := certified w21 _ 768
  have b1555 : Good 1946639 1947407 := certified w21 _ 768
  have b1556 : Good 1947407 1948175 := certified w21 _ 768
  have b1557 : Good 1948175 1948943 := certified w21 _ 768
  have b1558 : Good 1948943 1949711 := certified w21 _ 768
  have b1559 : Good 1949711 1950479 := certified w21 _ 768
  have b1560 : Good 1950479 1951247 := certified w21 _ 768
  have b1561 : Good 1951247 1952015 := certified w21 _ 768
  have b1562 : Good 1952015 1952783 := certified w21 _ 768
  have b1563 : Good 1952783 1953551 := certified w21 _ 768
  have b1564 : Good 1953551 1954319 := certified w21 _ 768
  have b1565 : Good 1954319 1955087 := certified w21 _ 768
  have b1566 : Good 1955087 1955855 := certified w21 _ 768
  have b1567 : Good 1955855 1956623 := certified w21 _ 768
  have b1568 : Good 1956623 1957391 := certified w21 _ 768
  have b1569 : Good 1957391 1958159 := certified w21 _ 768
  have b1570 : Good 1958159 1958927 := certified w21 _ 768
  have b1571 : Good 1958927 1959695 := certified w21 _ 768
  have b1572 : Good 1959695 1960463 := certified w21 _ 768
  have b1573 : Good 1960463 1961231 := certified w21 _ 768
  have b1574 : Good 1961231 1961999 := certified w21 _ 768
  have b1575 : Good 1961999 1962767 := certified w21 _ 768
  have b1576 : Good 1962767 1963535 := certified w21 _ 768
  have b1577 : Good 1963535 1964303 := certified w21 _ 768
  have b1578 : Good 1964303 1965071 := certified w21 _ 768
  have b1579 : Good 1965071 1965839 := certified w21 _ 768
  have b1580 : Good 1965839 1966607 := certified w21 _ 768
  have b1581 : Good 1966607 1967375 := certified w21 _ 768
  have b1582 : Good 1967375 1968143 := certified w21 _ 768
  have b1583 : Good 1968143 1968911 := certified w21 _ 768
  have b1584 : Good 1968911 1969679 := certified w21 _ 768
  have b1585 : Good 1969679 1970447 := certified w21 _ 768
  have b1586 : Good 1970447 1971215 := certified w21 _ 768
  have b1587 : Good 1971215 1971983 := certified w21 _ 768
  have b1588 : Good 1971983 1972751 := certified w21 _ 768
  have b1589 : Good 1972751 1973519 := certified w21 _ 768
  have b1590 : Good 1973519 1974287 := certified w21 _ 768
  have b1591 : Good 1974287 1975055 := certified w21 _ 768
  have b1592 : Good 1975055 1975823 := certified w21 _ 768
  have b1593 : Good 1975823 1976591 := certified w21 _ 768
  have b1594 : Good 1976591 1977359 := certified w21 _ 768
  have b1595 : Good 1977359 1978127 := certified w21 _ 768
  have b1596 : Good 1978127 1978895 := certified w21 _ 768
  have b1597 : Good 1978895 1979663 := certified w21 _ 768
  have b1598 : Good 1979663 1980431 := certified w21 _ 768
  have b1599 : Good 1980431 1981199 := certified w21 _ 768
  exact (join (join (join (join (join (join b1536 b1537) (join b1538 b1539)) (join (join b1540 b1541) (join b1542 b1543))) (join (join (join b1544 b1545) (join b1546 b1547)) (join (join b1548 b1549) (join b1550 b1551)))) (join (join (join (join b1552 b1553) (join b1554 b1555)) (join (join b1556 b1557) (join b1558 b1559))) (join (join (join b1560 b1561) (join b1562 b1563)) (join (join b1564 b1565) (join b1566 b1567))))) (join (join (join (join (join b1568 b1569) (join b1570 b1571)) (join (join b1572 b1573) (join b1574 b1575))) (join (join (join b1576 b1577) (join b1578 b1579)) (join (join b1580 b1581) (join b1582 b1583)))) (join (join (join (join b1584 b1585) (join b1586 b1587)) (join (join b1588 b1589) (join b1590 b1591))) (join (join (join b1592 b1593) (join b1594 b1595)) (join (join b1596 b1597) (join b1598 b1599))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r25 : Good 1981199 2030351 := by
  have b1600 : Good 1981199 1981967 := certified w21 _ 768
  have b1601 : Good 1981967 1982735 := certified w21 _ 768
  have b1602 : Good 1982735 1983503 := certified w21 _ 768
  have b1603 : Good 1983503 1984271 := certified w21 _ 768
  have b1604 : Good 1984271 1985039 := certified w21 _ 768
  have b1605 : Good 1985039 1985807 := certified w21 _ 768
  have b1606 : Good 1985807 1986575 := certified w21 _ 768
  have b1607 : Good 1986575 1987343 := certified w21 _ 768
  have b1608 : Good 1987343 1988111 := certified w21 _ 768
  have b1609 : Good 1988111 1988879 := certified w21 _ 768
  have b1610 : Good 1988879 1989647 := certified w21 _ 768
  have b1611 : Good 1989647 1990415 := certified w21 _ 768
  have b1612 : Good 1990415 1991183 := certified w21 _ 768
  have b1613 : Good 1991183 1991951 := certified w21 _ 768
  have b1614 : Good 1991951 1992719 := certified w21 _ 768
  have b1615 : Good 1992719 1993487 := certified w21 _ 768
  have b1616 : Good 1993487 1994255 := certified w21 _ 768
  have b1617 : Good 1994255 1995023 := certified w21 _ 768
  have b1618 : Good 1995023 1995791 := certified w21 _ 768
  have b1619 : Good 1995791 1996559 := certified w21 _ 768
  have b1620 : Good 1996559 1997327 := certified w21 _ 768
  have b1621 : Good 1997327 1998095 := certified w21 _ 768
  have b1622 : Good 1998095 1998863 := certified w21 _ 768
  have b1623 : Good 1998863 1999631 := certified w21 _ 768
  have b1624 : Good 1999631 2000399 := certified w21 _ 768
  have b1625 : Good 2000399 2001167 := certified w21 _ 768
  have b1626 : Good 2001167 2001935 := certified w21 _ 768
  have b1627 : Good 2001935 2002703 := certified w21 _ 768
  have b1628 : Good 2002703 2003471 := certified w21 _ 768
  have b1629 : Good 2003471 2004239 := certified w21 _ 768
  have b1630 : Good 2004239 2005007 := certified w21 _ 768
  have b1631 : Good 2005007 2005775 := certified w21 _ 768
  have b1632 : Good 2005775 2006543 := certified w21 _ 768
  have b1633 : Good 2006543 2007311 := certified w21 _ 768
  have b1634 : Good 2007311 2008079 := certified w21 _ 768
  have b1635 : Good 2008079 2008847 := certified w21 _ 768
  have b1636 : Good 2008847 2009615 := certified w21 _ 768
  have b1637 : Good 2009615 2010383 := certified w21 _ 768
  have b1638 : Good 2010383 2011151 := certified w21 _ 768
  have b1639 : Good 2011151 2011919 := certified w21 _ 768
  have b1640 : Good 2011919 2012687 := certified w21 _ 768
  have b1641 : Good 2012687 2013455 := certified w21 _ 768
  have b1642 : Good 2013455 2014223 := certified w21 _ 768
  have b1643 : Good 2014223 2014991 := certified w21 _ 768
  have b1644 : Good 2014991 2015759 := certified w21 _ 768
  have b1645 : Good 2015759 2016527 := certified w21 _ 768
  have b1646 : Good 2016527 2017295 := certified w21 _ 768
  have b1647 : Good 2017295 2018063 := certified w21 _ 768
  have b1648 : Good 2018063 2018831 := certified w21 _ 768
  have b1649 : Good 2018831 2019599 := certified w21 _ 768
  have b1650 : Good 2019599 2020367 := certified w21 _ 768
  have b1651 : Good 2020367 2021135 := certified w21 _ 768
  have b1652 : Good 2021135 2021903 := certified w21 _ 768
  have b1653 : Good 2021903 2022671 := certified w21 _ 768
  have b1654 : Good 2022671 2023439 := certified w21 _ 768
  have b1655 : Good 2023439 2024207 := certified w21 _ 768
  have b1656 : Good 2024207 2024975 := certified w21 _ 768
  have b1657 : Good 2024975 2025743 := certified w21 _ 768
  have b1658 : Good 2025743 2026511 := certified w21 _ 768
  have b1659 : Good 2026511 2027279 := certified w21 _ 768
  have b1660 : Good 2027279 2028047 := certified w21 _ 768
  have b1661 : Good 2028047 2028815 := certified w21 _ 768
  have b1662 : Good 2028815 2029583 := certified w21 _ 768
  have b1663 : Good 2029583 2030351 := certified w21 _ 768
  exact (join (join (join (join (join (join b1600 b1601) (join b1602 b1603)) (join (join b1604 b1605) (join b1606 b1607))) (join (join (join b1608 b1609) (join b1610 b1611)) (join (join b1612 b1613) (join b1614 b1615)))) (join (join (join (join b1616 b1617) (join b1618 b1619)) (join (join b1620 b1621) (join b1622 b1623))) (join (join (join b1624 b1625) (join b1626 b1627)) (join (join b1628 b1629) (join b1630 b1631))))) (join (join (join (join (join b1632 b1633) (join b1634 b1635)) (join (join b1636 b1637) (join b1638 b1639))) (join (join (join b1640 b1641) (join b1642 b1643)) (join (join b1644 b1645) (join b1646 b1647)))) (join (join (join (join b1648 b1649) (join b1650 b1651)) (join (join b1652 b1653) (join b1654 b1655))) (join (join (join b1656 b1657) (join b1658 b1659)) (join (join b1660 b1661) (join b1662 b1663))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r26 : Good 2030351 2079503 := by
  have b1664 : Good 2030351 2031119 := certified w21 _ 768
  have b1665 : Good 2031119 2031887 := certified w21 _ 768
  have b1666 : Good 2031887 2032655 := certified w21 _ 768
  have b1667 : Good 2032655 2033423 := certified w21 _ 768
  have b1668 : Good 2033423 2034191 := certified w21 _ 768
  have b1669 : Good 2034191 2034959 := certified w21 _ 768
  have b1670 : Good 2034959 2035727 := certified w21 _ 768
  have b1671 : Good 2035727 2036495 := certified w21 _ 768
  have b1672 : Good 2036495 2037263 := certified w21 _ 768
  have b1673 : Good 2037263 2038031 := certified w21 _ 768
  have b1674 : Good 2038031 2038799 := certified w21 _ 768
  have b1675 : Good 2038799 2039567 := certified w21 _ 768
  have b1676 : Good 2039567 2040335 := certified w21 _ 768
  have b1677 : Good 2040335 2041103 := certified w21 _ 768
  have b1678 : Good 2041103 2041871 := certified w21 _ 768
  have b1679 : Good 2041871 2042639 := certified w21 _ 768
  have b1680 : Good 2042639 2043407 := certified w21 _ 768
  have b1681 : Good 2043407 2044175 := certified w21 _ 768
  have b1682 : Good 2044175 2044943 := certified w21 _ 768
  have b1683 : Good 2044943 2045711 := certified w21 _ 768
  have b1684 : Good 2045711 2046479 := certified w21 _ 768
  have b1685 : Good 2046479 2047247 := certified w21 _ 768
  have b1686 : Good 2047247 2048015 := certified w21 _ 768
  have b1687 : Good 2048015 2048783 := certified w21 _ 768
  have b1688 : Good 2048783 2049551 := certified w21 _ 768
  have b1689 : Good 2049551 2050319 := certified w21 _ 768
  have b1690 : Good 2050319 2051087 := certified w21 _ 768
  have b1691 : Good 2051087 2051855 := certified w21 _ 768
  have b1692 : Good 2051855 2052623 := certified w21 _ 768
  have b1693 : Good 2052623 2053391 := certified w21 _ 768
  have b1694 : Good 2053391 2054159 := certified w21 _ 768
  have b1695 : Good 2054159 2054927 := certified w21 _ 768
  have b1696 : Good 2054927 2055695 := certified w21 _ 768
  have b1697 : Good 2055695 2056463 := certified w21 _ 768
  have b1698 : Good 2056463 2057231 := certified w21 _ 768
  have b1699 : Good 2057231 2057999 := certified w21 _ 768
  have b1700 : Good 2057999 2058767 := certified w21 _ 768
  have b1701 : Good 2058767 2059535 := certified w21 _ 768
  have b1702 : Good 2059535 2060303 := certified w21 _ 768
  have b1703 : Good 2060303 2061071 := certified w21 _ 768
  have b1704 : Good 2061071 2061839 := certified w21 _ 768
  have b1705 : Good 2061839 2062607 := certified w21 _ 768
  have b1706 : Good 2062607 2063375 := certified w21 _ 768
  have b1707 : Good 2063375 2064143 := certified w21 _ 768
  have b1708 : Good 2064143 2064911 := certified w21 _ 768
  have b1709 : Good 2064911 2065679 := certified w21 _ 768
  have b1710 : Good 2065679 2066447 := certified w21 _ 768
  have b1711 : Good 2066447 2067215 := certified w21 _ 768
  have b1712 : Good 2067215 2067983 := certified w21 _ 768
  have b1713 : Good 2067983 2068751 := certified w21 _ 768
  have b1714 : Good 2068751 2069519 := certified w21 _ 768
  have b1715 : Good 2069519 2070287 := certified w21 _ 768
  have b1716 : Good 2070287 2071055 := certified w21 _ 768
  have b1717 : Good 2071055 2071823 := certified w21 _ 768
  have b1718 : Good 2071823 2072591 := certified w21 _ 768
  have b1719 : Good 2072591 2073359 := certified w21 _ 768
  have b1720 : Good 2073359 2074127 := certified w21 _ 768
  have b1721 : Good 2074127 2074895 := certified w21 _ 768
  have b1722 : Good 2074895 2075663 := certified w21 _ 768
  have b1723 : Good 2075663 2076431 := certified w21 _ 768
  have b1724 : Good 2076431 2077199 := certified w21 _ 768
  have b1725 : Good 2077199 2077967 := certified w21 _ 768
  have b1726 : Good 2077967 2078735 := certified w21 _ 768
  have b1727 : Good 2078735 2079503 := certified w21 _ 768
  exact (join (join (join (join (join (join b1664 b1665) (join b1666 b1667)) (join (join b1668 b1669) (join b1670 b1671))) (join (join (join b1672 b1673) (join b1674 b1675)) (join (join b1676 b1677) (join b1678 b1679)))) (join (join (join (join b1680 b1681) (join b1682 b1683)) (join (join b1684 b1685) (join b1686 b1687))) (join (join (join b1688 b1689) (join b1690 b1691)) (join (join b1692 b1693) (join b1694 b1695))))) (join (join (join (join (join b1696 b1697) (join b1698 b1699)) (join (join b1700 b1701) (join b1702 b1703))) (join (join (join b1704 b1705) (join b1706 b1707)) (join (join b1708 b1709) (join b1710 b1711)))) (join (join (join (join b1712 b1713) (join b1714 b1715)) (join (join b1716 b1717) (join b1718 b1719))) (join (join (join b1720 b1721) (join b1722 b1723)) (join (join b1724 b1725) (join b1726 b1727))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r27 : Good 2079503 2128655 := by
  have b1728 : Good 2079503 2080271 := certified w21 _ 768
  have b1729 : Good 2080271 2081039 := certified w21 _ 768
  have b1730 : Good 2081039 2081807 := certified w21 _ 768
  have b1731 : Good 2081807 2082575 := certified w21 _ 768
  have b1732 : Good 2082575 2083343 := certified w21 _ 768
  have b1733 : Good 2083343 2084111 := certified w21 _ 768
  have b1734 : Good 2084111 2084879 := certified w21 _ 768
  have b1735 : Good 2084879 2085647 := certified w21 _ 768
  have b1736 : Good 2085647 2086415 := certified w21 _ 768
  have b1737 : Good 2086415 2087183 := certified w21 _ 768
  have b1738 : Good 2087183 2087951 := certified w21 _ 768
  have b1739 : Good 2087951 2088719 := certified w21 _ 768
  have b1740 : Good 2088719 2089487 := certified w21 _ 768
  have b1741 : Good 2089487 2090255 := certified w21 _ 768
  have b1742 : Good 2090255 2091023 := certified w21 _ 768
  have b1743 : Good 2091023 2091791 := certified w21 _ 768
  have b1744 : Good 2091791 2092559 := certified w21 _ 768
  have b1745 : Good 2092559 2093327 := certified w21 _ 768
  have b1746 : Good 2093327 2094095 := certified w21 _ 768
  have b1747 : Good 2094095 2094863 := certified w21 _ 768
  have b1748 : Good 2094863 2095631 := certified w21 _ 768
  have b1749 : Good 2095631 2096399 := certified w21 _ 768
  have b1750 : Good 2096399 2097167 := certified w21 _ 768
  have b1751 : Good 2097167 2097935 := certified w21 _ 768
  have b1752 : Good 2097935 2098703 := certified w21 _ 768
  have b1753 : Good 2098703 2099471 := certified w21 _ 768
  have b1754 : Good 2099471 2100239 := certified w21 _ 768
  have b1755 : Good 2100239 2101007 := certified w21 _ 768
  have b1756 : Good 2101007 2101775 := certified w21 _ 768
  have b1757 : Good 2101775 2102543 := certified w21 _ 768
  have b1758 : Good 2102543 2103311 := certified w21 _ 768
  have b1759 : Good 2103311 2104079 := certified w21 _ 768
  have b1760 : Good 2104079 2104847 := certified w21 _ 768
  have b1761 : Good 2104847 2105615 := certified w21 _ 768
  have b1762 : Good 2105615 2106383 := certified w21 _ 768
  have b1763 : Good 2106383 2107151 := certified w21 _ 768
  have b1764 : Good 2107151 2107919 := certified w21 _ 768
  have b1765 : Good 2107919 2108687 := certified w21 _ 768
  have b1766 : Good 2108687 2109455 := certified w21 _ 768
  have b1767 : Good 2109455 2110223 := certified w21 _ 768
  have b1768 : Good 2110223 2110991 := certified w21 _ 768
  have b1769 : Good 2110991 2111759 := certified w21 _ 768
  have b1770 : Good 2111759 2112527 := certified w21 _ 768
  have b1771 : Good 2112527 2113295 := certified w21 _ 768
  have b1772 : Good 2113295 2114063 := certified w21 _ 768
  have b1773 : Good 2114063 2114831 := certified w21 _ 768
  have b1774 : Good 2114831 2115599 := certified w21 _ 768
  have b1775 : Good 2115599 2116367 := certified w21 _ 768
  have b1776 : Good 2116367 2117135 := certified w21 _ 768
  have b1777 : Good 2117135 2117903 := certified w21 _ 768
  have b1778 : Good 2117903 2118671 := certified w21 _ 768
  have b1779 : Good 2118671 2119439 := certified w21 _ 768
  have b1780 : Good 2119439 2120207 := certified w21 _ 768
  have b1781 : Good 2120207 2120975 := certified w21 _ 768
  have b1782 : Good 2120975 2121743 := certified w21 _ 768
  have b1783 : Good 2121743 2122511 := certified w21 _ 768
  have b1784 : Good 2122511 2123279 := certified w21 _ 768
  have b1785 : Good 2123279 2124047 := certified w21 _ 768
  have b1786 : Good 2124047 2124815 := certified w21 _ 768
  have b1787 : Good 2124815 2125583 := certified w21 _ 768
  have b1788 : Good 2125583 2126351 := certified w21 _ 768
  have b1789 : Good 2126351 2127119 := certified w21 _ 768
  have b1790 : Good 2127119 2127887 := certified w21 _ 768
  have b1791 : Good 2127887 2128655 := certified w21 _ 768
  exact (join (join (join (join (join (join b1728 b1729) (join b1730 b1731)) (join (join b1732 b1733) (join b1734 b1735))) (join (join (join b1736 b1737) (join b1738 b1739)) (join (join b1740 b1741) (join b1742 b1743)))) (join (join (join (join b1744 b1745) (join b1746 b1747)) (join (join b1748 b1749) (join b1750 b1751))) (join (join (join b1752 b1753) (join b1754 b1755)) (join (join b1756 b1757) (join b1758 b1759))))) (join (join (join (join (join b1760 b1761) (join b1762 b1763)) (join (join b1764 b1765) (join b1766 b1767))) (join (join (join b1768 b1769) (join b1770 b1771)) (join (join b1772 b1773) (join b1774 b1775)))) (join (join (join (join b1776 b1777) (join b1778 b1779)) (join (join b1780 b1781) (join b1782 b1783))) (join (join (join b1784 b1785) (join b1786 b1787)) (join (join b1788 b1789) (join b1790 b1791))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r28 : Good 2128655 2177807 := by
  have b1792 : Good 2128655 2129423 := certified w21 _ 768
  have b1793 : Good 2129423 2130191 := certified w21 _ 768
  have b1794 : Good 2130191 2130959 := certified w21 _ 768
  have b1795 : Good 2130959 2131727 := certified w21 _ 768
  have b1796 : Good 2131727 2132495 := certified w21 _ 768
  have b1797 : Good 2132495 2133263 := certified w21 _ 768
  have b1798 : Good 2133263 2134031 := certified w21 _ 768
  have b1799 : Good 2134031 2134799 := certified w21 _ 768
  have b1800 : Good 2134799 2135567 := certified w21 _ 768
  have b1801 : Good 2135567 2136335 := certified w21 _ 768
  have b1802 : Good 2136335 2137103 := certified w21 _ 768
  have b1803 : Good 2137103 2137871 := certified w21 _ 768
  have b1804 : Good 2137871 2138639 := certified w21 _ 768
  have b1805 : Good 2138639 2139407 := certified w21 _ 768
  have b1806 : Good 2139407 2140175 := certified w21 _ 768
  have b1807 : Good 2140175 2140943 := certified w21 _ 768
  have b1808 : Good 2140943 2141711 := certified w21 _ 768
  have b1809 : Good 2141711 2142479 := certified w21 _ 768
  have b1810 : Good 2142479 2143247 := certified w21 _ 768
  have b1811 : Good 2143247 2144015 := certified w21 _ 768
  have b1812 : Good 2144015 2144783 := certified w21 _ 768
  have b1813 : Good 2144783 2145551 := certified w21 _ 768
  have b1814 : Good 2145551 2146319 := certified w21 _ 768
  have b1815 : Good 2146319 2147087 := certified w21 _ 768
  have b1816 : Good 2147087 2147855 := certified w21 _ 768
  have b1817 : Good 2147855 2148623 := certified w21 _ 768
  have b1818 : Good 2148623 2149391 := certified w21 _ 768
  have b1819 : Good 2149391 2150159 := certified w21 _ 768
  have b1820 : Good 2150159 2150927 := certified w21 _ 768
  have b1821 : Good 2150927 2151695 := certified w21 _ 768
  have b1822 : Good 2151695 2152463 := certified w21 _ 768
  have b1823 : Good 2152463 2153231 := certified w21 _ 768
  have b1824 : Good 2153231 2153999 := certified w21 _ 768
  have b1825 : Good 2153999 2154767 := certified w21 _ 768
  have b1826 : Good 2154767 2155535 := certified w21 _ 768
  have b1827 : Good 2155535 2156303 := certified w21 _ 768
  have b1828 : Good 2156303 2157071 := certified w21 _ 768
  have b1829 : Good 2157071 2157839 := certified w21 _ 768
  have b1830 : Good 2157839 2158607 := certified w21 _ 768
  have b1831 : Good 2158607 2159375 := certified w21 _ 768
  have b1832 : Good 2159375 2160143 := certified w21 _ 768
  have b1833 : Good 2160143 2160911 := certified w21 _ 768
  have b1834 : Good 2160911 2161679 := certified w21 _ 768
  have b1835 : Good 2161679 2162447 := certified w21 _ 768
  have b1836 : Good 2162447 2163215 := certified w21 _ 768
  have b1837 : Good 2163215 2163983 := certified w21 _ 768
  have b1838 : Good 2163983 2164751 := certified w21 _ 768
  have b1839 : Good 2164751 2165519 := certified w21 _ 768
  have b1840 : Good 2165519 2166287 := certified w21 _ 768
  have b1841 : Good 2166287 2167055 := certified w21 _ 768
  have b1842 : Good 2167055 2167823 := certified w21 _ 768
  have b1843 : Good 2167823 2168591 := certified w21 _ 768
  have b1844 : Good 2168591 2169359 := certified w21 _ 768
  have b1845 : Good 2169359 2170127 := certified w21 _ 768
  have b1846 : Good 2170127 2170895 := certified w21 _ 768
  have b1847 : Good 2170895 2171663 := certified w21 _ 768
  have b1848 : Good 2171663 2172431 := certified w21 _ 768
  have b1849 : Good 2172431 2173199 := certified w21 _ 768
  have b1850 : Good 2173199 2173967 := certified w21 _ 768
  have b1851 : Good 2173967 2174735 := certified w21 _ 768
  have b1852 : Good 2174735 2175503 := certified w21 _ 768
  have b1853 : Good 2175503 2176271 := certified w21 _ 768
  have b1854 : Good 2176271 2177039 := certified w21 _ 768
  have b1855 : Good 2177039 2177807 := certified w21 _ 768
  exact (join (join (join (join (join (join b1792 b1793) (join b1794 b1795)) (join (join b1796 b1797) (join b1798 b1799))) (join (join (join b1800 b1801) (join b1802 b1803)) (join (join b1804 b1805) (join b1806 b1807)))) (join (join (join (join b1808 b1809) (join b1810 b1811)) (join (join b1812 b1813) (join b1814 b1815))) (join (join (join b1816 b1817) (join b1818 b1819)) (join (join b1820 b1821) (join b1822 b1823))))) (join (join (join (join (join b1824 b1825) (join b1826 b1827)) (join (join b1828 b1829) (join b1830 b1831))) (join (join (join b1832 b1833) (join b1834 b1835)) (join (join b1836 b1837) (join b1838 b1839)))) (join (join (join (join b1840 b1841) (join b1842 b1843)) (join (join b1844 b1845) (join b1846 b1847))) (join (join (join b1848 b1849) (join b1850 b1851)) (join (join b1852 b1853) (join b1854 b1855))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r29 : Good 2177807 2226959 := by
  have b1856 : Good 2177807 2178575 := certified w21 _ 768
  have b1857 : Good 2178575 2179343 := certified w21 _ 768
  have b1858 : Good 2179343 2180111 := certified w21 _ 768
  have b1859 : Good 2180111 2180879 := certified w21 _ 768
  have b1860 : Good 2180879 2181647 := certified w21 _ 768
  have b1861 : Good 2181647 2182415 := certified w21 _ 768
  have b1862 : Good 2182415 2183183 := certified w21 _ 768
  have b1863 : Good 2183183 2183951 := certified w21 _ 768
  have b1864 : Good 2183951 2184719 := certified w21 _ 768
  have b1865 : Good 2184719 2185487 := certified w21 _ 768
  have b1866 : Good 2185487 2186255 := certified w21 _ 768
  have b1867 : Good 2186255 2187023 := certified w21 _ 768
  have b1868 : Good 2187023 2187791 := certified w21 _ 768
  have b1869 : Good 2187791 2188559 := certified w21 _ 768
  have b1870 : Good 2188559 2189327 := certified w21 _ 768
  have b1871 : Good 2189327 2190095 := certified w21 _ 768
  have b1872 : Good 2190095 2190863 := certified w21 _ 768
  have b1873 : Good 2190863 2191631 := certified w21 _ 768
  have b1874 : Good 2191631 2192399 := certified w21 _ 768
  have b1875 : Good 2192399 2193167 := certified w21 _ 768
  have b1876 : Good 2193167 2193935 := certified w21 _ 768
  have b1877 : Good 2193935 2194703 := certified w21 _ 768
  have b1878 : Good 2194703 2195471 := certified w21 _ 768
  have b1879 : Good 2195471 2196239 := certified w21 _ 768
  have b1880 : Good 2196239 2197007 := certified w21 _ 768
  have b1881 : Good 2197007 2197775 := certified w21 _ 768
  have b1882 : Good 2197775 2198543 := certified w21 _ 768
  have b1883 : Good 2198543 2199311 := certified w21 _ 768
  have b1884 : Good 2199311 2200079 := certified w21 _ 768
  have b1885 : Good 2200079 2200847 := certified w21 _ 768
  have b1886 : Good 2200847 2201615 := certified w21 _ 768
  have b1887 : Good 2201615 2202383 := certified w21 _ 768
  have b1888 : Good 2202383 2203151 := certified w21 _ 768
  have b1889 : Good 2203151 2203919 := certified w21 _ 768
  have b1890 : Good 2203919 2204687 := certified w21 _ 768
  have b1891 : Good 2204687 2205455 := certified w21 _ 768
  have b1892 : Good 2205455 2206223 := certified w21 _ 768
  have b1893 : Good 2206223 2206991 := certified w21 _ 768
  have b1894 : Good 2206991 2207759 := certified w21 _ 768
  have b1895 : Good 2207759 2208527 := certified w21 _ 768
  have b1896 : Good 2208527 2209295 := certified w21 _ 768
  have b1897 : Good 2209295 2210063 := certified w21 _ 768
  have b1898 : Good 2210063 2210831 := certified w21 _ 768
  have b1899 : Good 2210831 2211599 := certified w21 _ 768
  have b1900 : Good 2211599 2212367 := certified w21 _ 768
  have b1901 : Good 2212367 2213135 := certified w21 _ 768
  have b1902 : Good 2213135 2213903 := certified w21 _ 768
  have b1903 : Good 2213903 2214671 := certified w21 _ 768
  have b1904 : Good 2214671 2215439 := certified w21 _ 768
  have b1905 : Good 2215439 2216207 := certified w21 _ 768
  have b1906 : Good 2216207 2216975 := certified w21 _ 768
  have b1907 : Good 2216975 2217743 := certified w21 _ 768
  have b1908 : Good 2217743 2218511 := certified w21 _ 768
  have b1909 : Good 2218511 2219279 := certified w21 _ 768
  have b1910 : Good 2219279 2220047 := certified w21 _ 768
  have b1911 : Good 2220047 2220815 := certified w21 _ 768
  have b1912 : Good 2220815 2221583 := certified w21 _ 768
  have b1913 : Good 2221583 2222351 := certified w21 _ 768
  have b1914 : Good 2222351 2223119 := certified w21 _ 768
  have b1915 : Good 2223119 2223887 := certified w21 _ 768
  have b1916 : Good 2223887 2224655 := certified w21 _ 768
  have b1917 : Good 2224655 2225423 := certified w21 _ 768
  have b1918 : Good 2225423 2226191 := certified w21 _ 768
  have b1919 : Good 2226191 2226959 := certified w21 _ 768
  exact (join (join (join (join (join (join b1856 b1857) (join b1858 b1859)) (join (join b1860 b1861) (join b1862 b1863))) (join (join (join b1864 b1865) (join b1866 b1867)) (join (join b1868 b1869) (join b1870 b1871)))) (join (join (join (join b1872 b1873) (join b1874 b1875)) (join (join b1876 b1877) (join b1878 b1879))) (join (join (join b1880 b1881) (join b1882 b1883)) (join (join b1884 b1885) (join b1886 b1887))))) (join (join (join (join (join b1888 b1889) (join b1890 b1891)) (join (join b1892 b1893) (join b1894 b1895))) (join (join (join b1896 b1897) (join b1898 b1899)) (join (join b1900 b1901) (join b1902 b1903)))) (join (join (join (join b1904 b1905) (join b1906 b1907)) (join (join b1908 b1909) (join b1910 b1911))) (join (join (join b1912 b1913) (join b1914 b1915)) (join (join b1916 b1917) (join b1918 b1919))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r30 : Good 2226959 2276111 := by
  have b1920 : Good 2226959 2227727 := certified w21 _ 768
  have b1921 : Good 2227727 2228495 := certified w21 _ 768
  have b1922 : Good 2228495 2229263 := certified w21 _ 768
  have b1923 : Good 2229263 2230031 := certified w21 _ 768
  have b1924 : Good 2230031 2230799 := certified w21 _ 768
  have b1925 : Good 2230799 2231567 := certified w21 _ 768
  have b1926 : Good 2231567 2232335 := certified w21 _ 768
  have b1927 : Good 2232335 2233103 := certified w21 _ 768
  have b1928 : Good 2233103 2233871 := certified w21 _ 768
  have b1929 : Good 2233871 2234639 := certified w21 _ 768
  have b1930 : Good 2234639 2235407 := certified w21 _ 768
  have b1931 : Good 2235407 2236175 := certified w21 _ 768
  have b1932 : Good 2236175 2236943 := certified w21 _ 768
  have b1933 : Good 2236943 2237711 := certified w21 _ 768
  have b1934 : Good 2237711 2238479 := certified w21 _ 768
  have b1935 : Good 2238479 2239247 := certified w21 _ 768
  have b1936 : Good 2239247 2240015 := certified w21 _ 768
  have b1937 : Good 2240015 2240783 := certified w21 _ 768
  have b1938 : Good 2240783 2241551 := certified w21 _ 768
  have b1939 : Good 2241551 2242319 := certified w21 _ 768
  have b1940 : Good 2242319 2243087 := certified w21 _ 768
  have b1941 : Good 2243087 2243855 := certified w21 _ 768
  have b1942 : Good 2243855 2244623 := certified w21 _ 768
  have b1943 : Good 2244623 2245391 := certified w21 _ 768
  have b1944 : Good 2245391 2246159 := certified w21 _ 768
  have b1945 : Good 2246159 2246927 := certified w21 _ 768
  have b1946 : Good 2246927 2247695 := certified w21 _ 768
  have b1947 : Good 2247695 2248463 := certified w21 _ 768
  have b1948 : Good 2248463 2249231 := certified w21 _ 768
  have b1949 : Good 2249231 2249999 := certified w21 _ 768
  have b1950 : Good 2249999 2250767 := certified w21 _ 768
  have b1951 : Good 2250767 2251535 := certified w21 _ 768
  have b1952 : Good 2251535 2252303 := certified w21 _ 768
  have b1953 : Good 2252303 2253071 := certified w21 _ 768
  have b1954 : Good 2253071 2253839 := certified w21 _ 768
  have b1955 : Good 2253839 2254607 := certified w21 _ 768
  have b1956 : Good 2254607 2255375 := certified w21 _ 768
  have b1957 : Good 2255375 2256143 := certified w21 _ 768
  have b1958 : Good 2256143 2256911 := certified w21 _ 768
  have b1959 : Good 2256911 2257679 := certified w21 _ 768
  have b1960 : Good 2257679 2258447 := certified w21 _ 768
  have b1961 : Good 2258447 2259215 := certified w21 _ 768
  have b1962 : Good 2259215 2259983 := certified w21 _ 768
  have b1963 : Good 2259983 2260751 := certified w21 _ 768
  have b1964 : Good 2260751 2261519 := certified w21 _ 768
  have b1965 : Good 2261519 2262287 := certified w21 _ 768
  have b1966 : Good 2262287 2263055 := certified w21 _ 768
  have b1967 : Good 2263055 2263823 := certified w21 _ 768
  have b1968 : Good 2263823 2264591 := certified w21 _ 768
  have b1969 : Good 2264591 2265359 := certified w21 _ 768
  have b1970 : Good 2265359 2266127 := certified w21 _ 768
  have b1971 : Good 2266127 2266895 := certified w21 _ 768
  have b1972 : Good 2266895 2267663 := certified w21 _ 768
  have b1973 : Good 2267663 2268431 := certified w21 _ 768
  have b1974 : Good 2268431 2269199 := certified w21 _ 768
  have b1975 : Good 2269199 2269967 := certified w21 _ 768
  have b1976 : Good 2269967 2270735 := certified w21 _ 768
  have b1977 : Good 2270735 2271503 := certified w21 _ 768
  have b1978 : Good 2271503 2272271 := certified w21 _ 768
  have b1979 : Good 2272271 2273039 := certified w21 _ 768
  have b1980 : Good 2273039 2273807 := certified w21 _ 768
  have b1981 : Good 2273807 2274575 := certified w21 _ 768
  have b1982 : Good 2274575 2275343 := certified w21 _ 768
  have b1983 : Good 2275343 2276111 := certified w21 _ 768
  exact (join (join (join (join (join (join b1920 b1921) (join b1922 b1923)) (join (join b1924 b1925) (join b1926 b1927))) (join (join (join b1928 b1929) (join b1930 b1931)) (join (join b1932 b1933) (join b1934 b1935)))) (join (join (join (join b1936 b1937) (join b1938 b1939)) (join (join b1940 b1941) (join b1942 b1943))) (join (join (join b1944 b1945) (join b1946 b1947)) (join (join b1948 b1949) (join b1950 b1951))))) (join (join (join (join (join b1952 b1953) (join b1954 b1955)) (join (join b1956 b1957) (join b1958 b1959))) (join (join (join b1960 b1961) (join b1962 b1963)) (join (join b1964 b1965) (join b1966 b1967)))) (join (join (join (join b1968 b1969) (join b1970 b1971)) (join (join b1972 b1973) (join b1974 b1975))) (join (join (join b1976 b1977) (join b1978 b1979)) (join (join b1980 b1981) (join b1982 b1983))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r31 : Good 2276111 2325263 := by
  have b1984 : Good 2276111 2276879 := certified w21 _ 768
  have b1985 : Good 2276879 2277647 := certified w21 _ 768
  have b1986 : Good 2277647 2278415 := certified w21 _ 768
  have b1987 : Good 2278415 2279183 := certified w21 _ 768
  have b1988 : Good 2279183 2279951 := certified w21 _ 768
  have b1989 : Good 2279951 2280719 := certified w21 _ 768
  have b1990 : Good 2280719 2281487 := certified w21 _ 768
  have b1991 : Good 2281487 2282255 := certified w21 _ 768
  have b1992 : Good 2282255 2283023 := certified w21 _ 768
  have b1993 : Good 2283023 2283791 := certified w21 _ 768
  have b1994 : Good 2283791 2284559 := certified w21 _ 768
  have b1995 : Good 2284559 2285327 := certified w21 _ 768
  have b1996 : Good 2285327 2286095 := certified w21 _ 768
  have b1997 : Good 2286095 2286863 := certified w21 _ 768
  have b1998 : Good 2286863 2287631 := certified w21 _ 768
  have b1999 : Good 2287631 2288399 := certified w21 _ 768
  have b2000 : Good 2288399 2289167 := certified w21 _ 768
  have b2001 : Good 2289167 2289935 := certified w21 _ 768
  have b2002 : Good 2289935 2290703 := certified w21 _ 768
  have b2003 : Good 2290703 2291471 := certified w21 _ 768
  have b2004 : Good 2291471 2292239 := certified w21 _ 768
  have b2005 : Good 2292239 2293007 := certified w21 _ 768
  have b2006 : Good 2293007 2293775 := certified w21 _ 768
  have b2007 : Good 2293775 2294543 := certified w21 _ 768
  have b2008 : Good 2294543 2295311 := certified w21 _ 768
  have b2009 : Good 2295311 2296079 := certified w21 _ 768
  have b2010 : Good 2296079 2296847 := certified w21 _ 768
  have b2011 : Good 2296847 2297615 := certified w21 _ 768
  have b2012 : Good 2297615 2298383 := certified w21 _ 768
  have b2013 : Good 2298383 2299151 := certified w21 _ 768
  have b2014 : Good 2299151 2299919 := certified w21 _ 768
  have b2015 : Good 2299919 2300687 := certified w21 _ 768
  have b2016 : Good 2300687 2301455 := certified w21 _ 768
  have b2017 : Good 2301455 2302223 := certified w21 _ 768
  have b2018 : Good 2302223 2302991 := certified w21 _ 768
  have b2019 : Good 2302991 2303759 := certified w21 _ 768
  have b2020 : Good 2303759 2304527 := certified w21 _ 768
  have b2021 : Good 2304527 2305295 := certified w21 _ 768
  have b2022 : Good 2305295 2306063 := certified w21 _ 768
  have b2023 : Good 2306063 2306831 := certified w21 _ 768
  have b2024 : Good 2306831 2307599 := certified w21 _ 768
  have b2025 : Good 2307599 2308367 := certified w21 _ 768
  have b2026 : Good 2308367 2309135 := certified w21 _ 768
  have b2027 : Good 2309135 2309903 := certified w21 _ 768
  have b2028 : Good 2309903 2310671 := certified w21 _ 768
  have b2029 : Good 2310671 2311439 := certified w21 _ 768
  have b2030 : Good 2311439 2312207 := certified w21 _ 768
  have b2031 : Good 2312207 2312975 := certified w21 _ 768
  have b2032 : Good 2312975 2313743 := certified w21 _ 768
  have b2033 : Good 2313743 2314511 := certified w21 _ 768
  have b2034 : Good 2314511 2315279 := certified w21 _ 768
  have b2035 : Good 2315279 2316047 := certified w21 _ 768
  have b2036 : Good 2316047 2316815 := certified w21 _ 768
  have b2037 : Good 2316815 2317583 := certified w21 _ 768
  have b2038 : Good 2317583 2318351 := certified w21 _ 768
  have b2039 : Good 2318351 2319119 := certified w21 _ 768
  have b2040 : Good 2319119 2319887 := certified w21 _ 768
  have b2041 : Good 2319887 2320655 := certified w21 _ 768
  have b2042 : Good 2320655 2321423 := certified w21 _ 768
  have b2043 : Good 2321423 2322191 := certified w21 _ 768
  have b2044 : Good 2322191 2322959 := certified w21 _ 768
  have b2045 : Good 2322959 2323727 := certified w21 _ 768
  have b2046 : Good 2323727 2324495 := certified w21 _ 768
  have b2047 : Good 2324495 2325263 := certified w21 _ 768
  exact (join (join (join (join (join (join b1984 b1985) (join b1986 b1987)) (join (join b1988 b1989) (join b1990 b1991))) (join (join (join b1992 b1993) (join b1994 b1995)) (join (join b1996 b1997) (join b1998 b1999)))) (join (join (join (join b2000 b2001) (join b2002 b2003)) (join (join b2004 b2005) (join b2006 b2007))) (join (join (join b2008 b2009) (join b2010 b2011)) (join (join b2012 b2013) (join b2014 b2015))))) (join (join (join (join (join b2016 b2017) (join b2018 b2019)) (join (join b2020 b2021) (join b2022 b2023))) (join (join (join b2024 b2025) (join b2026 b2027)) (join (join b2028 b2029) (join b2030 b2031)))) (join (join (join (join b2032 b2033) (join b2034 b2035)) (join (join b2036 b2037) (join b2038 b2039))) (join (join (join b2040 b2041) (join b2042 b2043)) (join (join b2044 b2045) (join b2046 b2047))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r32 : Good 2325263 2374415 := by
  have b2048 : Good 2325263 2326031 := certified w21 _ 768
  have b2049 : Good 2326031 2326799 := certified w21 _ 768
  have b2050 : Good 2326799 2327567 := certified w21 _ 768
  have b2051 : Good 2327567 2328335 := certified w21 _ 768
  have b2052 : Good 2328335 2329103 := certified w21 _ 768
  have b2053 : Good 2329103 2329871 := certified w21 _ 768
  have b2054 : Good 2329871 2330639 := certified w21 _ 768
  have b2055 : Good 2330639 2331407 := certified w21 _ 768
  have b2056 : Good 2331407 2332175 := certified w21 _ 768
  have b2057 : Good 2332175 2332943 := certified w21 _ 768
  have b2058 : Good 2332943 2333711 := certified w21 _ 768
  have b2059 : Good 2333711 2334479 := certified w21 _ 768
  have b2060 : Good 2334479 2335247 := certified w21 _ 768
  have b2061 : Good 2335247 2336015 := certified w21 _ 768
  have b2062 : Good 2336015 2336783 := certified w21 _ 768
  have b2063 : Good 2336783 2337551 := certified w21 _ 768
  have b2064 : Good 2337551 2338319 := certified w21 _ 768
  have b2065 : Good 2338319 2339087 := certified w21 _ 768
  have b2066 : Good 2339087 2339855 := certified w21 _ 768
  have b2067 : Good 2339855 2340623 := certified w21 _ 768
  have b2068 : Good 2340623 2341391 := certified w21 _ 768
  have b2069 : Good 2341391 2342159 := certified w21 _ 768
  have b2070 : Good 2342159 2342927 := certified w21 _ 768
  have b2071 : Good 2342927 2343695 := certified w21 _ 768
  have b2072 : Good 2343695 2344463 := certified w21 _ 768
  have b2073 : Good 2344463 2345231 := certified w21 _ 768
  have b2074 : Good 2345231 2345999 := certified w21 _ 768
  have b2075 : Good 2345999 2346767 := certified w21 _ 768
  have b2076 : Good 2346767 2347535 := certified w21 _ 768
  have b2077 : Good 2347535 2348303 := certified w21 _ 768
  have b2078 : Good 2348303 2349071 := certified w21 _ 768
  have b2079 : Good 2349071 2349839 := certified w21 _ 768
  have b2080 : Good 2349839 2350607 := certified w21 _ 768
  have b2081 : Good 2350607 2351375 := certified w21 _ 768
  have b2082 : Good 2351375 2352143 := certified w21 _ 768
  have b2083 : Good 2352143 2352911 := certified w21 _ 768
  have b2084 : Good 2352911 2353679 := certified w21 _ 768
  have b2085 : Good 2353679 2354447 := certified w21 _ 768
  have b2086 : Good 2354447 2355215 := certified w21 _ 768
  have b2087 : Good 2355215 2355983 := certified w21 _ 768
  have b2088 : Good 2355983 2356751 := certified w21 _ 768
  have b2089 : Good 2356751 2357519 := certified w21 _ 768
  have b2090 : Good 2357519 2358287 := certified w21 _ 768
  have b2091 : Good 2358287 2359055 := certified w21 _ 768
  have b2092 : Good 2359055 2359823 := certified w21 _ 768
  have b2093 : Good 2359823 2360591 := certified w21 _ 768
  have b2094 : Good 2360591 2361359 := certified w21 _ 768
  have b2095 : Good 2361359 2362127 := certified w21 _ 768
  have b2096 : Good 2362127 2362895 := certified w21 _ 768
  have b2097 : Good 2362895 2363663 := certified w21 _ 768
  have b2098 : Good 2363663 2364431 := certified w21 _ 768
  have b2099 : Good 2364431 2365199 := certified w21 _ 768
  have b2100 : Good 2365199 2365967 := certified w21 _ 768
  have b2101 : Good 2365967 2366735 := certified w21 _ 768
  have b2102 : Good 2366735 2367503 := certified w21 _ 768
  have b2103 : Good 2367503 2368271 := certified w21 _ 768
  have b2104 : Good 2368271 2369039 := certified w21 _ 768
  have b2105 : Good 2369039 2369807 := certified w21 _ 768
  have b2106 : Good 2369807 2370575 := certified w21 _ 768
  have b2107 : Good 2370575 2371343 := certified w21 _ 768
  have b2108 : Good 2371343 2372111 := certified w21 _ 768
  have b2109 : Good 2372111 2372879 := certified w21 _ 768
  have b2110 : Good 2372879 2373647 := certified w21 _ 768
  have b2111 : Good 2373647 2374415 := certified w21 _ 768
  exact (join (join (join (join (join (join b2048 b2049) (join b2050 b2051)) (join (join b2052 b2053) (join b2054 b2055))) (join (join (join b2056 b2057) (join b2058 b2059)) (join (join b2060 b2061) (join b2062 b2063)))) (join (join (join (join b2064 b2065) (join b2066 b2067)) (join (join b2068 b2069) (join b2070 b2071))) (join (join (join b2072 b2073) (join b2074 b2075)) (join (join b2076 b2077) (join b2078 b2079))))) (join (join (join (join (join b2080 b2081) (join b2082 b2083)) (join (join b2084 b2085) (join b2086 b2087))) (join (join (join b2088 b2089) (join b2090 b2091)) (join (join b2092 b2093) (join b2094 b2095)))) (join (join (join (join b2096 b2097) (join b2098 b2099)) (join (join b2100 b2101) (join b2102 b2103))) (join (join (join b2104 b2105) (join b2106 b2107)) (join (join b2108 b2109) (join b2110 b2111))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r33 : Good 2374415 2423567 := by
  have b2112 : Good 2374415 2375183 := certified w21 _ 768
  have b2113 : Good 2375183 2375951 := certified w21 _ 768
  have b2114 : Good 2375951 2376719 := certified w21 _ 768
  have b2115 : Good 2376719 2377487 := certified w21 _ 768
  have b2116 : Good 2377487 2378255 := certified w21 _ 768
  have b2117 : Good 2378255 2379023 := certified w21 _ 768
  have b2118 : Good 2379023 2379791 := certified w21 _ 768
  have b2119 : Good 2379791 2380559 := certified w21 _ 768
  have b2120 : Good 2380559 2381327 := certified w21 _ 768
  have b2121 : Good 2381327 2382095 := certified w21 _ 768
  have b2122 : Good 2382095 2382863 := certified w21 _ 768
  have b2123 : Good 2382863 2383631 := certified w21 _ 768
  have b2124 : Good 2383631 2384399 := certified w21 _ 768
  have b2125 : Good 2384399 2385167 := certified w21 _ 768
  have b2126 : Good 2385167 2385935 := certified w21 _ 768
  have b2127 : Good 2385935 2386703 := certified w21 _ 768
  have b2128 : Good 2386703 2387471 := certified w21 _ 768
  have b2129 : Good 2387471 2388239 := certified w21 _ 768
  have b2130 : Good 2388239 2389007 := certified w21 _ 768
  have b2131 : Good 2389007 2389775 := certified w21 _ 768
  have b2132 : Good 2389775 2390543 := certified w21 _ 768
  have b2133 : Good 2390543 2391311 := certified w21 _ 768
  have b2134 : Good 2391311 2392079 := certified w21 _ 768
  have b2135 : Good 2392079 2392847 := certified w21 _ 768
  have b2136 : Good 2392847 2393615 := certified w21 _ 768
  have b2137 : Good 2393615 2394383 := certified w21 _ 768
  have b2138 : Good 2394383 2395151 := certified w21 _ 768
  have b2139 : Good 2395151 2395919 := certified w21 _ 768
  have b2140 : Good 2395919 2396687 := certified w21 _ 768
  have b2141 : Good 2396687 2397455 := certified w21 _ 768
  have b2142 : Good 2397455 2398223 := certified w21 _ 768
  have b2143 : Good 2398223 2398991 := certified w21 _ 768
  have b2144 : Good 2398991 2399759 := certified w21 _ 768
  have b2145 : Good 2399759 2400527 := certified w21 _ 768
  have b2146 : Good 2400527 2401295 := certified w21 _ 768
  have b2147 : Good 2401295 2402063 := certified w21 _ 768
  have b2148 : Good 2402063 2402831 := certified w21 _ 768
  have b2149 : Good 2402831 2403599 := certified w21 _ 768
  have b2150 : Good 2403599 2404367 := certified w21 _ 768
  have b2151 : Good 2404367 2405135 := certified w21 _ 768
  have b2152 : Good 2405135 2405903 := certified w21 _ 768
  have b2153 : Good 2405903 2406671 := certified w21 _ 768
  have b2154 : Good 2406671 2407439 := certified w21 _ 768
  have b2155 : Good 2407439 2408207 := certified w21 _ 768
  have b2156 : Good 2408207 2408975 := certified w21 _ 768
  have b2157 : Good 2408975 2409743 := certified w21 _ 768
  have b2158 : Good 2409743 2410511 := certified w21 _ 768
  have b2159 : Good 2410511 2411279 := certified w21 _ 768
  have b2160 : Good 2411279 2412047 := certified w21 _ 768
  have b2161 : Good 2412047 2412815 := certified w21 _ 768
  have b2162 : Good 2412815 2413583 := certified w21 _ 768
  have b2163 : Good 2413583 2414351 := certified w21 _ 768
  have b2164 : Good 2414351 2415119 := certified w21 _ 768
  have b2165 : Good 2415119 2415887 := certified w21 _ 768
  have b2166 : Good 2415887 2416655 := certified w21 _ 768
  have b2167 : Good 2416655 2417423 := certified w21 _ 768
  have b2168 : Good 2417423 2418191 := certified w21 _ 768
  have b2169 : Good 2418191 2418959 := certified w21 _ 768
  have b2170 : Good 2418959 2419727 := certified w21 _ 768
  have b2171 : Good 2419727 2420495 := certified w21 _ 768
  have b2172 : Good 2420495 2421263 := certified w21 _ 768
  have b2173 : Good 2421263 2422031 := certified w21 _ 768
  have b2174 : Good 2422031 2422799 := certified w21 _ 768
  have b2175 : Good 2422799 2423567 := certified w21 _ 768
  exact (join (join (join (join (join (join b2112 b2113) (join b2114 b2115)) (join (join b2116 b2117) (join b2118 b2119))) (join (join (join b2120 b2121) (join b2122 b2123)) (join (join b2124 b2125) (join b2126 b2127)))) (join (join (join (join b2128 b2129) (join b2130 b2131)) (join (join b2132 b2133) (join b2134 b2135))) (join (join (join b2136 b2137) (join b2138 b2139)) (join (join b2140 b2141) (join b2142 b2143))))) (join (join (join (join (join b2144 b2145) (join b2146 b2147)) (join (join b2148 b2149) (join b2150 b2151))) (join (join (join b2152 b2153) (join b2154 b2155)) (join (join b2156 b2157) (join b2158 b2159)))) (join (join (join (join b2160 b2161) (join b2162 b2163)) (join (join b2164 b2165) (join b2166 b2167))) (join (join (join b2168 b2169) (join b2170 b2171)) (join (join b2172 b2173) (join b2174 b2175))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r34 : Good 2423567 2472719 := by
  have b2176 : Good 2423567 2424335 := certified w21 _ 768
  have b2177 : Good 2424335 2425103 := certified w21 _ 768
  have b2178 : Good 2425103 2425871 := certified w21 _ 768
  have b2179 : Good 2425871 2426639 := certified w21 _ 768
  have b2180 : Good 2426639 2427407 := certified w21 _ 768
  have b2181 : Good 2427407 2428175 := certified w21 _ 768
  have b2182 : Good 2428175 2428943 := certified w21 _ 768
  have b2183 : Good 2428943 2429711 := certified w21 _ 768
  have b2184 : Good 2429711 2430479 := certified w21 _ 768
  have b2185 : Good 2430479 2431247 := certified w21 _ 768
  have b2186 : Good 2431247 2432015 := certified w21 _ 768
  have b2187 : Good 2432015 2432783 := certified w21 _ 768
  have b2188 : Good 2432783 2433551 := certified w21 _ 768
  have b2189 : Good 2433551 2434319 := certified w21 _ 768
  have b2190 : Good 2434319 2435087 := certified w21 _ 768
  have b2191 : Good 2435087 2435855 := certified w21 _ 768
  have b2192 : Good 2435855 2436623 := certified w21 _ 768
  have b2193 : Good 2436623 2437391 := certified w21 _ 768
  have b2194 : Good 2437391 2438159 := certified w21 _ 768
  have b2195 : Good 2438159 2438927 := certified w21 _ 768
  have b2196 : Good 2438927 2439695 := certified w21 _ 768
  have b2197 : Good 2439695 2440463 := certified w21 _ 768
  have b2198 : Good 2440463 2441231 := certified w21 _ 768
  have b2199 : Good 2441231 2441999 := certified w21 _ 768
  have b2200 : Good 2441999 2442767 := certified w21 _ 768
  have b2201 : Good 2442767 2443535 := certified w21 _ 768
  have b2202 : Good 2443535 2444303 := certified w21 _ 768
  have b2203 : Good 2444303 2445071 := certified w21 _ 768
  have b2204 : Good 2445071 2445839 := certified w21 _ 768
  have b2205 : Good 2445839 2446607 := certified w21 _ 768
  have b2206 : Good 2446607 2447375 := certified w21 _ 768
  have b2207 : Good 2447375 2448143 := certified w21 _ 768
  have b2208 : Good 2448143 2448911 := certified w21 _ 768
  have b2209 : Good 2448911 2449679 := certified w21 _ 768
  have b2210 : Good 2449679 2450447 := certified w21 _ 768
  have b2211 : Good 2450447 2451215 := certified w21 _ 768
  have b2212 : Good 2451215 2451983 := certified w21 _ 768
  have b2213 : Good 2451983 2452751 := certified w21 _ 768
  have b2214 : Good 2452751 2453519 := certified w21 _ 768
  have b2215 : Good 2453519 2454287 := certified w21 _ 768
  have b2216 : Good 2454287 2455055 := certified w21 _ 768
  have b2217 : Good 2455055 2455823 := certified w21 _ 768
  have b2218 : Good 2455823 2456591 := certified w21 _ 768
  have b2219 : Good 2456591 2457359 := certified w21 _ 768
  have b2220 : Good 2457359 2458127 := certified w21 _ 768
  have b2221 : Good 2458127 2458895 := certified w21 _ 768
  have b2222 : Good 2458895 2459663 := certified w21 _ 768
  have b2223 : Good 2459663 2460431 := certified w21 _ 768
  have b2224 : Good 2460431 2461199 := certified w21 _ 768
  have b2225 : Good 2461199 2461967 := certified w21 _ 768
  have b2226 : Good 2461967 2462735 := certified w21 _ 768
  have b2227 : Good 2462735 2463503 := certified w21 _ 768
  have b2228 : Good 2463503 2464271 := certified w21 _ 768
  have b2229 : Good 2464271 2465039 := certified w21 _ 768
  have b2230 : Good 2465039 2465807 := certified w21 _ 768
  have b2231 : Good 2465807 2466575 := certified w21 _ 768
  have b2232 : Good 2466575 2467343 := certified w21 _ 768
  have b2233 : Good 2467343 2468111 := certified w21 _ 768
  have b2234 : Good 2468111 2468879 := certified w21 _ 768
  have b2235 : Good 2468879 2469647 := certified w21 _ 768
  have b2236 : Good 2469647 2470415 := certified w21 _ 768
  have b2237 : Good 2470415 2471183 := certified w21 _ 768
  have b2238 : Good 2471183 2471951 := certified w21 _ 768
  have b2239 : Good 2471951 2472719 := certified w21 _ 768
  exact (join (join (join (join (join (join b2176 b2177) (join b2178 b2179)) (join (join b2180 b2181) (join b2182 b2183))) (join (join (join b2184 b2185) (join b2186 b2187)) (join (join b2188 b2189) (join b2190 b2191)))) (join (join (join (join b2192 b2193) (join b2194 b2195)) (join (join b2196 b2197) (join b2198 b2199))) (join (join (join b2200 b2201) (join b2202 b2203)) (join (join b2204 b2205) (join b2206 b2207))))) (join (join (join (join (join b2208 b2209) (join b2210 b2211)) (join (join b2212 b2213) (join b2214 b2215))) (join (join (join b2216 b2217) (join b2218 b2219)) (join (join b2220 b2221) (join b2222 b2223)))) (join (join (join (join b2224 b2225) (join b2226 b2227)) (join (join b2228 b2229) (join b2230 b2231))) (join (join (join b2232 b2233) (join b2234 b2235)) (join (join b2236 b2237) (join b2238 b2239))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r35 : Good 2472719 2521871 := by
  have b2240 : Good 2472719 2473487 := certified w21 _ 768
  have b2241 : Good 2473487 2474255 := certified w21 _ 768
  have b2242 : Good 2474255 2475023 := certified w21 _ 768
  have b2243 : Good 2475023 2475791 := certified w21 _ 768
  have b2244 : Good 2475791 2476559 := certified w21 _ 768
  have b2245 : Good 2476559 2477327 := certified w21 _ 768
  have b2246 : Good 2477327 2478095 := certified w21 _ 768
  have b2247 : Good 2478095 2478863 := certified w21 _ 768
  have b2248 : Good 2478863 2479631 := certified w21 _ 768
  have b2249 : Good 2479631 2480399 := certified w21 _ 768
  have b2250 : Good 2480399 2481167 := certified w21 _ 768
  have b2251 : Good 2481167 2481935 := certified w21 _ 768
  have b2252 : Good 2481935 2482703 := certified w21 _ 768
  have b2253 : Good 2482703 2483471 := certified w21 _ 768
  have b2254 : Good 2483471 2484239 := certified w21 _ 768
  have b2255 : Good 2484239 2485007 := certified w21 _ 768
  have b2256 : Good 2485007 2485775 := certified w21 _ 768
  have b2257 : Good 2485775 2486543 := certified w21 _ 768
  have b2258 : Good 2486543 2487311 := certified w21 _ 768
  have b2259 : Good 2487311 2488079 := certified w21 _ 768
  have b2260 : Good 2488079 2488847 := certified w21 _ 768
  have b2261 : Good 2488847 2489615 := certified w21 _ 768
  have b2262 : Good 2489615 2490383 := certified w21 _ 768
  have b2263 : Good 2490383 2491151 := certified w21 _ 768
  have b2264 : Good 2491151 2491919 := certified w21 _ 768
  have b2265 : Good 2491919 2492687 := certified w21 _ 768
  have b2266 : Good 2492687 2493455 := certified w21 _ 768
  have b2267 : Good 2493455 2494223 := certified w21 _ 768
  have b2268 : Good 2494223 2494991 := certified w21 _ 768
  have b2269 : Good 2494991 2495759 := certified w21 _ 768
  have b2270 : Good 2495759 2496527 := certified w21 _ 768
  have b2271 : Good 2496527 2497295 := certified w21 _ 768
  have b2272 : Good 2497295 2498063 := certified w21 _ 768
  have b2273 : Good 2498063 2498831 := certified w21 _ 768
  have b2274 : Good 2498831 2499599 := certified w21 _ 768
  have b2275 : Good 2499599 2500367 := certified w21 _ 768
  have b2276 : Good 2500367 2501135 := certified w21 _ 768
  have b2277 : Good 2501135 2501903 := certified w21 _ 768
  have b2278 : Good 2501903 2502671 := certified w21 _ 768
  have b2279 : Good 2502671 2503439 := certified w21 _ 768
  have b2280 : Good 2503439 2504207 := certified w21 _ 768
  have b2281 : Good 2504207 2504975 := certified w21 _ 768
  have b2282 : Good 2504975 2505743 := certified w21 _ 768
  have b2283 : Good 2505743 2506511 := certified w21 _ 768
  have b2284 : Good 2506511 2507279 := certified w21 _ 768
  have b2285 : Good 2507279 2508047 := certified w21 _ 768
  have b2286 : Good 2508047 2508815 := certified w21 _ 768
  have b2287 : Good 2508815 2509583 := certified w21 _ 768
  have b2288 : Good 2509583 2510351 := certified w21 _ 768
  have b2289 : Good 2510351 2511119 := certified w21 _ 768
  have b2290 : Good 2511119 2511887 := certified w21 _ 768
  have b2291 : Good 2511887 2512655 := certified w21 _ 768
  have b2292 : Good 2512655 2513423 := certified w21 _ 768
  have b2293 : Good 2513423 2514191 := certified w21 _ 768
  have b2294 : Good 2514191 2514959 := certified w21 _ 768
  have b2295 : Good 2514959 2515727 := certified w21 _ 768
  have b2296 : Good 2515727 2516495 := certified w21 _ 768
  have b2297 : Good 2516495 2517263 := certified w21 _ 768
  have b2298 : Good 2517263 2518031 := certified w21 _ 768
  have b2299 : Good 2518031 2518799 := certified w21 _ 768
  have b2300 : Good 2518799 2519567 := certified w21 _ 768
  have b2301 : Good 2519567 2520335 := certified w21 _ 768
  have b2302 : Good 2520335 2521103 := certified w21 _ 768
  have b2303 : Good 2521103 2521871 := certified w21 _ 768
  exact (join (join (join (join (join (join b2240 b2241) (join b2242 b2243)) (join (join b2244 b2245) (join b2246 b2247))) (join (join (join b2248 b2249) (join b2250 b2251)) (join (join b2252 b2253) (join b2254 b2255)))) (join (join (join (join b2256 b2257) (join b2258 b2259)) (join (join b2260 b2261) (join b2262 b2263))) (join (join (join b2264 b2265) (join b2266 b2267)) (join (join b2268 b2269) (join b2270 b2271))))) (join (join (join (join (join b2272 b2273) (join b2274 b2275)) (join (join b2276 b2277) (join b2278 b2279))) (join (join (join b2280 b2281) (join b2282 b2283)) (join (join b2284 b2285) (join b2286 b2287)))) (join (join (join (join b2288 b2289) (join b2290 b2291)) (join (join b2292 b2293) (join b2294 b2295))) (join (join (join b2296 b2297) (join b2298 b2299)) (join (join b2300 b2301) (join b2302 b2303))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r36 : Good 2521871 2571023 := by
  have b2304 : Good 2521871 2522639 := certified w21 _ 768
  have b2305 : Good 2522639 2523407 := certified w21 _ 768
  have b2306 : Good 2523407 2524175 := certified w21 _ 768
  have b2307 : Good 2524175 2524943 := certified w21 _ 768
  have b2308 : Good 2524943 2525711 := certified w21 _ 768
  have b2309 : Good 2525711 2526479 := certified w21 _ 768
  have b2310 : Good 2526479 2527247 := certified w21 _ 768
  have b2311 : Good 2527247 2528015 := certified w21 _ 768
  have b2312 : Good 2528015 2528783 := certified w21 _ 768
  have b2313 : Good 2528783 2529551 := certified w21 _ 768
  have b2314 : Good 2529551 2530319 := certified w21 _ 768
  have b2315 : Good 2530319 2531087 := certified w21 _ 768
  have b2316 : Good 2531087 2531855 := certified w21 _ 768
  have b2317 : Good 2531855 2532623 := certified w21 _ 768
  have b2318 : Good 2532623 2533391 := certified w21 _ 768
  have b2319 : Good 2533391 2534159 := certified w21 _ 768
  have b2320 : Good 2534159 2534927 := certified w21 _ 768
  have b2321 : Good 2534927 2535695 := certified w21 _ 768
  have b2322 : Good 2535695 2536463 := certified w21 _ 768
  have b2323 : Good 2536463 2537231 := certified w21 _ 768
  have b2324 : Good 2537231 2537999 := certified w21 _ 768
  have b2325 : Good 2537999 2538767 := certified w21 _ 768
  have b2326 : Good 2538767 2539535 := certified w21 _ 768
  have b2327 : Good 2539535 2540303 := certified w21 _ 768
  have b2328 : Good 2540303 2541071 := certified w21 _ 768
  have b2329 : Good 2541071 2541839 := certified w21 _ 768
  have b2330 : Good 2541839 2542607 := certified w21 _ 768
  have b2331 : Good 2542607 2543375 := certified w21 _ 768
  have b2332 : Good 2543375 2544143 := certified w21 _ 768
  have b2333 : Good 2544143 2544911 := certified w21 _ 768
  have b2334 : Good 2544911 2545679 := certified w21 _ 768
  have b2335 : Good 2545679 2546447 := certified w21 _ 768
  have b2336 : Good 2546447 2547215 := certified w21 _ 768
  have b2337 : Good 2547215 2547983 := certified w21 _ 768
  have b2338 : Good 2547983 2548751 := certified w21 _ 768
  have b2339 : Good 2548751 2549519 := certified w21 _ 768
  have b2340 : Good 2549519 2550287 := certified w21 _ 768
  have b2341 : Good 2550287 2551055 := certified w21 _ 768
  have b2342 : Good 2551055 2551823 := certified w21 _ 768
  have b2343 : Good 2551823 2552591 := certified w21 _ 768
  have b2344 : Good 2552591 2553359 := certified w21 _ 768
  have b2345 : Good 2553359 2554127 := certified w21 _ 768
  have b2346 : Good 2554127 2554895 := certified w21 _ 768
  have b2347 : Good 2554895 2555663 := certified w21 _ 768
  have b2348 : Good 2555663 2556431 := certified w21 _ 768
  have b2349 : Good 2556431 2557199 := certified w21 _ 768
  have b2350 : Good 2557199 2557967 := certified w21 _ 768
  have b2351 : Good 2557967 2558735 := certified w21 _ 768
  have b2352 : Good 2558735 2559503 := certified w21 _ 768
  have b2353 : Good 2559503 2560271 := certified w21 _ 768
  have b2354 : Good 2560271 2561039 := certified w21 _ 768
  have b2355 : Good 2561039 2561807 := certified w21 _ 768
  have b2356 : Good 2561807 2562575 := certified w21 _ 768
  have b2357 : Good 2562575 2563343 := certified w21 _ 768
  have b2358 : Good 2563343 2564111 := certified w21 _ 768
  have b2359 : Good 2564111 2564879 := certified w21 _ 768
  have b2360 : Good 2564879 2565647 := certified w21 _ 768
  have b2361 : Good 2565647 2566415 := certified w21 _ 768
  have b2362 : Good 2566415 2567183 := certified w21 _ 768
  have b2363 : Good 2567183 2567951 := certified w21 _ 768
  have b2364 : Good 2567951 2568719 := certified w21 _ 768
  have b2365 : Good 2568719 2569487 := certified w21 _ 768
  have b2366 : Good 2569487 2570255 := certified w21 _ 768
  have b2367 : Good 2570255 2571023 := certified w21 _ 768
  exact (join (join (join (join (join (join b2304 b2305) (join b2306 b2307)) (join (join b2308 b2309) (join b2310 b2311))) (join (join (join b2312 b2313) (join b2314 b2315)) (join (join b2316 b2317) (join b2318 b2319)))) (join (join (join (join b2320 b2321) (join b2322 b2323)) (join (join b2324 b2325) (join b2326 b2327))) (join (join (join b2328 b2329) (join b2330 b2331)) (join (join b2332 b2333) (join b2334 b2335))))) (join (join (join (join (join b2336 b2337) (join b2338 b2339)) (join (join b2340 b2341) (join b2342 b2343))) (join (join (join b2344 b2345) (join b2346 b2347)) (join (join b2348 b2349) (join b2350 b2351)))) (join (join (join (join b2352 b2353) (join b2354 b2355)) (join (join b2356 b2357) (join b2358 b2359))) (join (join (join b2360 b2361) (join b2362 b2363)) (join (join b2364 b2365) (join b2366 b2367))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r37 : Good 2571023 2620175 := by
  have b2368 : Good 2571023 2571791 := certified w21 _ 768
  have b2369 : Good 2571791 2572559 := certified w21 _ 768
  have b2370 : Good 2572559 2573327 := certified w21 _ 768
  have b2371 : Good 2573327 2574095 := certified w21 _ 768
  have b2372 : Good 2574095 2574863 := certified w21 _ 768
  have b2373 : Good 2574863 2575631 := certified w21 _ 768
  have b2374 : Good 2575631 2576399 := certified w21 _ 768
  have b2375 : Good 2576399 2577167 := certified w21 _ 768
  have b2376 : Good 2577167 2577935 := certified w21 _ 768
  have b2377 : Good 2577935 2578703 := certified w21 _ 768
  have b2378 : Good 2578703 2579471 := certified w21 _ 768
  have b2379 : Good 2579471 2580239 := certified w21 _ 768
  have b2380 : Good 2580239 2581007 := certified w21 _ 768
  have b2381 : Good 2581007 2581775 := certified w21 _ 768
  have b2382 : Good 2581775 2582543 := certified w21 _ 768
  have b2383 : Good 2582543 2583311 := certified w21 _ 768
  have b2384 : Good 2583311 2584079 := certified w21 _ 768
  have b2385 : Good 2584079 2584847 := certified w21 _ 768
  have b2386 : Good 2584847 2585615 := certified w21 _ 768
  have b2387 : Good 2585615 2586383 := certified w21 _ 768
  have b2388 : Good 2586383 2587151 := certified w21 _ 768
  have b2389 : Good 2587151 2587919 := certified w21 _ 768
  have b2390 : Good 2587919 2588687 := certified w21 _ 768
  have b2391 : Good 2588687 2589455 := certified w21 _ 768
  have b2392 : Good 2589455 2590223 := certified w21 _ 768
  have b2393 : Good 2590223 2590991 := certified w21 _ 768
  have b2394 : Good 2590991 2591759 := certified w21 _ 768
  have b2395 : Good 2591759 2592527 := certified w21 _ 768
  have b2396 : Good 2592527 2593295 := certified w21 _ 768
  have b2397 : Good 2593295 2594063 := certified w21 _ 768
  have b2398 : Good 2594063 2594831 := certified w21 _ 768
  have b2399 : Good 2594831 2595599 := certified w21 _ 768
  have b2400 : Good 2595599 2596367 := certified w21 _ 768
  have b2401 : Good 2596367 2597135 := certified w21 _ 768
  have b2402 : Good 2597135 2597903 := certified w21 _ 768
  have b2403 : Good 2597903 2598671 := certified w21 _ 768
  have b2404 : Good 2598671 2599439 := certified w21 _ 768
  have b2405 : Good 2599439 2600207 := certified w21 _ 768
  have b2406 : Good 2600207 2600975 := certified w21 _ 768
  have b2407 : Good 2600975 2601743 := certified w21 _ 768
  have b2408 : Good 2601743 2602511 := certified w21 _ 768
  have b2409 : Good 2602511 2603279 := certified w21 _ 768
  have b2410 : Good 2603279 2604047 := certified w21 _ 768
  have b2411 : Good 2604047 2604815 := certified w21 _ 768
  have b2412 : Good 2604815 2605583 := certified w21 _ 768
  have b2413 : Good 2605583 2606351 := certified w21 _ 768
  have b2414 : Good 2606351 2607119 := certified w21 _ 768
  have b2415 : Good 2607119 2607887 := certified w21 _ 768
  have b2416 : Good 2607887 2608655 := certified w21 _ 768
  have b2417 : Good 2608655 2609423 := certified w21 _ 768
  have b2418 : Good 2609423 2610191 := certified w21 _ 768
  have b2419 : Good 2610191 2610959 := certified w21 _ 768
  have b2420 : Good 2610959 2611727 := certified w21 _ 768
  have b2421 : Good 2611727 2612495 := certified w21 _ 768
  have b2422 : Good 2612495 2613263 := certified w21 _ 768
  have b2423 : Good 2613263 2614031 := certified w21 _ 768
  have b2424 : Good 2614031 2614799 := certified w21 _ 768
  have b2425 : Good 2614799 2615567 := certified w21 _ 768
  have b2426 : Good 2615567 2616335 := certified w21 _ 768
  have b2427 : Good 2616335 2617103 := certified w21 _ 768
  have b2428 : Good 2617103 2617871 := certified w21 _ 768
  have b2429 : Good 2617871 2618639 := certified w21 _ 768
  have b2430 : Good 2618639 2619407 := certified w21 _ 768
  have b2431 : Good 2619407 2620175 := certified w21 _ 768
  exact (join (join (join (join (join (join b2368 b2369) (join b2370 b2371)) (join (join b2372 b2373) (join b2374 b2375))) (join (join (join b2376 b2377) (join b2378 b2379)) (join (join b2380 b2381) (join b2382 b2383)))) (join (join (join (join b2384 b2385) (join b2386 b2387)) (join (join b2388 b2389) (join b2390 b2391))) (join (join (join b2392 b2393) (join b2394 b2395)) (join (join b2396 b2397) (join b2398 b2399))))) (join (join (join (join (join b2400 b2401) (join b2402 b2403)) (join (join b2404 b2405) (join b2406 b2407))) (join (join (join b2408 b2409) (join b2410 b2411)) (join (join b2412 b2413) (join b2414 b2415)))) (join (join (join (join b2416 b2417) (join b2418 b2419)) (join (join b2420 b2421) (join b2422 b2423))) (join (join (join b2424 b2425) (join b2426 b2427)) (join (join b2428 b2429) (join b2430 b2431))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r38 : Good 2620175 2669327 := by
  have b2432 : Good 2620175 2620943 := certified w21 _ 768
  have b2433 : Good 2620943 2621711 := certified w21 _ 768
  have b2434 : Good 2621711 2622479 := certified w21 _ 768
  have b2435 : Good 2622479 2623247 := certified w21 _ 768
  have b2436 : Good 2623247 2624015 := certified w21 _ 768
  have b2437 : Good 2624015 2624783 := certified w21 _ 768
  have b2438 : Good 2624783 2625551 := certified w21 _ 768
  have b2439 : Good 2625551 2626319 := certified w21 _ 768
  have b2440 : Good 2626319 2627087 := certified w21 _ 768
  have b2441 : Good 2627087 2627855 := certified w21 _ 768
  have b2442 : Good 2627855 2628623 := certified w21 _ 768
  have b2443 : Good 2628623 2629391 := certified w21 _ 768
  have b2444 : Good 2629391 2630159 := certified w21 _ 768
  have b2445 : Good 2630159 2630927 := certified w21 _ 768
  have b2446 : Good 2630927 2631695 := certified w21 _ 768
  have b2447 : Good 2631695 2632463 := certified w21 _ 768
  have b2448 : Good 2632463 2633231 := certified w21 _ 768
  have b2449 : Good 2633231 2633999 := certified w21 _ 768
  have b2450 : Good 2633999 2634767 := certified w21 _ 768
  have b2451 : Good 2634767 2635535 := certified w21 _ 768
  have b2452 : Good 2635535 2636303 := certified w21 _ 768
  have b2453 : Good 2636303 2637071 := certified w21 _ 768
  have b2454 : Good 2637071 2637839 := certified w21 _ 768
  have b2455 : Good 2637839 2638607 := certified w21 _ 768
  have b2456 : Good 2638607 2639375 := certified w21 _ 768
  have b2457 : Good 2639375 2640143 := certified w21 _ 768
  have b2458 : Good 2640143 2640911 := certified w21 _ 768
  have b2459 : Good 2640911 2641679 := certified w21 _ 768
  have b2460 : Good 2641679 2642447 := certified w21 _ 768
  have b2461 : Good 2642447 2643215 := certified w21 _ 768
  have b2462 : Good 2643215 2643983 := certified w21 _ 768
  have b2463 : Good 2643983 2644751 := certified w21 _ 768
  have b2464 : Good 2644751 2645519 := certified w21 _ 768
  have b2465 : Good 2645519 2646287 := certified w21 _ 768
  have b2466 : Good 2646287 2647055 := certified w21 _ 768
  have b2467 : Good 2647055 2647823 := certified w21 _ 768
  have b2468 : Good 2647823 2648591 := certified w21 _ 768
  have b2469 : Good 2648591 2649359 := certified w21 _ 768
  have b2470 : Good 2649359 2650127 := certified w21 _ 768
  have b2471 : Good 2650127 2650895 := certified w21 _ 768
  have b2472 : Good 2650895 2651663 := certified w21 _ 768
  have b2473 : Good 2651663 2652431 := certified w21 _ 768
  have b2474 : Good 2652431 2653199 := certified w21 _ 768
  have b2475 : Good 2653199 2653967 := certified w21 _ 768
  have b2476 : Good 2653967 2654735 := certified w21 _ 768
  have b2477 : Good 2654735 2655503 := certified w21 _ 768
  have b2478 : Good 2655503 2656271 := certified w21 _ 768
  have b2479 : Good 2656271 2657039 := certified w21 _ 768
  have b2480 : Good 2657039 2657807 := certified w21 _ 768
  have b2481 : Good 2657807 2658575 := certified w21 _ 768
  have b2482 : Good 2658575 2659343 := certified w21 _ 768
  have b2483 : Good 2659343 2660111 := certified w21 _ 768
  have b2484 : Good 2660111 2660879 := certified w21 _ 768
  have b2485 : Good 2660879 2661647 := certified w21 _ 768
  have b2486 : Good 2661647 2662415 := certified w21 _ 768
  have b2487 : Good 2662415 2663183 := certified w21 _ 768
  have b2488 : Good 2663183 2663951 := certified w21 _ 768
  have b2489 : Good 2663951 2664719 := certified w21 _ 768
  have b2490 : Good 2664719 2665487 := certified w21 _ 768
  have b2491 : Good 2665487 2666255 := certified w21 _ 768
  have b2492 : Good 2666255 2667023 := certified w21 _ 768
  have b2493 : Good 2667023 2667791 := certified w21 _ 768
  have b2494 : Good 2667791 2668559 := certified w21 _ 768
  have b2495 : Good 2668559 2669327 := certified w21 _ 768
  exact (join (join (join (join (join (join b2432 b2433) (join b2434 b2435)) (join (join b2436 b2437) (join b2438 b2439))) (join (join (join b2440 b2441) (join b2442 b2443)) (join (join b2444 b2445) (join b2446 b2447)))) (join (join (join (join b2448 b2449) (join b2450 b2451)) (join (join b2452 b2453) (join b2454 b2455))) (join (join (join b2456 b2457) (join b2458 b2459)) (join (join b2460 b2461) (join b2462 b2463))))) (join (join (join (join (join b2464 b2465) (join b2466 b2467)) (join (join b2468 b2469) (join b2470 b2471))) (join (join (join b2472 b2473) (join b2474 b2475)) (join (join b2476 b2477) (join b2478 b2479)))) (join (join (join (join b2480 b2481) (join b2482 b2483)) (join (join b2484 b2485) (join b2486 b2487))) (join (join (join b2488 b2489) (join b2490 b2491)) (join (join b2492 b2493) (join b2494 b2495))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r39 : Good 2669327 2718479 := by
  have b2496 : Good 2669327 2670095 := certified w21 _ 768
  have b2497 : Good 2670095 2670863 := certified w21 _ 768
  have b2498 : Good 2670863 2671631 := certified w21 _ 768
  have b2499 : Good 2671631 2672399 := certified w21 _ 768
  have b2500 : Good 2672399 2673167 := certified w21 _ 768
  have b2501 : Good 2673167 2673935 := certified w21 _ 768
  have b2502 : Good 2673935 2674703 := certified w21 _ 768
  have b2503 : Good 2674703 2675471 := certified w21 _ 768
  have b2504 : Good 2675471 2676239 := certified w21 _ 768
  have b2505 : Good 2676239 2677007 := certified w21 _ 768
  have b2506 : Good 2677007 2677775 := certified w21 _ 768
  have b2507 : Good 2677775 2678543 := certified w21 _ 768
  have b2508 : Good 2678543 2679311 := certified w21 _ 768
  have b2509 : Good 2679311 2680079 := certified w21 _ 768
  have b2510 : Good 2680079 2680847 := certified w21 _ 768
  have b2511 : Good 2680847 2681615 := certified w21 _ 768
  have b2512 : Good 2681615 2682383 := certified w21 _ 768
  have b2513 : Good 2682383 2683151 := certified w21 _ 768
  have b2514 : Good 2683151 2683919 := certified w21 _ 768
  have b2515 : Good 2683919 2684687 := certified w21 _ 768
  have b2516 : Good 2684687 2685455 := certified w21 _ 768
  have b2517 : Good 2685455 2686223 := certified w21 _ 768
  have b2518 : Good 2686223 2686991 := certified w21 _ 768
  have b2519 : Good 2686991 2687759 := certified w21 _ 768
  have b2520 : Good 2687759 2688527 := certified w21 _ 768
  have b2521 : Good 2688527 2689295 := certified w21 _ 768
  have b2522 : Good 2689295 2690063 := certified w21 _ 768
  have b2523 : Good 2690063 2690831 := certified w21 _ 768
  have b2524 : Good 2690831 2691599 := certified w21 _ 768
  have b2525 : Good 2691599 2692367 := certified w21 _ 768
  have b2526 : Good 2692367 2693135 := certified w21 _ 768
  have b2527 : Good 2693135 2693903 := certified w21 _ 768
  have b2528 : Good 2693903 2694671 := certified w21 _ 768
  have b2529 : Good 2694671 2695439 := certified w21 _ 768
  have b2530 : Good 2695439 2696207 := certified w21 _ 768
  have b2531 : Good 2696207 2696975 := certified w21 _ 768
  have b2532 : Good 2696975 2697743 := certified w21 _ 768
  have b2533 : Good 2697743 2698511 := certified w21 _ 768
  have b2534 : Good 2698511 2699279 := certified w21 _ 768
  have b2535 : Good 2699279 2700047 := certified w21 _ 768
  have b2536 : Good 2700047 2700815 := certified w21 _ 768
  have b2537 : Good 2700815 2701583 := certified w21 _ 768
  have b2538 : Good 2701583 2702351 := certified w21 _ 768
  have b2539 : Good 2702351 2703119 := certified w21 _ 768
  have b2540 : Good 2703119 2703887 := certified w21 _ 768
  have b2541 : Good 2703887 2704655 := certified w21 _ 768
  have b2542 : Good 2704655 2705423 := certified w21 _ 768
  have b2543 : Good 2705423 2706191 := certified w21 _ 768
  have b2544 : Good 2706191 2706959 := certified w21 _ 768
  have b2545 : Good 2706959 2707727 := certified w21 _ 768
  have b2546 : Good 2707727 2708495 := certified w21 _ 768
  have b2547 : Good 2708495 2709263 := certified w21 _ 768
  have b2548 : Good 2709263 2710031 := certified w21 _ 768
  have b2549 : Good 2710031 2710799 := certified w21 _ 768
  have b2550 : Good 2710799 2711567 := certified w21 _ 768
  have b2551 : Good 2711567 2712335 := certified w21 _ 768
  have b2552 : Good 2712335 2713103 := certified w21 _ 768
  have b2553 : Good 2713103 2713871 := certified w21 _ 768
  have b2554 : Good 2713871 2714639 := certified w21 _ 768
  have b2555 : Good 2714639 2715407 := certified w21 _ 768
  have b2556 : Good 2715407 2716175 := certified w21 _ 768
  have b2557 : Good 2716175 2716943 := certified w21 _ 768
  have b2558 : Good 2716943 2717711 := certified w21 _ 768
  have b2559 : Good 2717711 2718479 := certified w21 _ 768
  exact (join (join (join (join (join (join b2496 b2497) (join b2498 b2499)) (join (join b2500 b2501) (join b2502 b2503))) (join (join (join b2504 b2505) (join b2506 b2507)) (join (join b2508 b2509) (join b2510 b2511)))) (join (join (join (join b2512 b2513) (join b2514 b2515)) (join (join b2516 b2517) (join b2518 b2519))) (join (join (join b2520 b2521) (join b2522 b2523)) (join (join b2524 b2525) (join b2526 b2527))))) (join (join (join (join (join b2528 b2529) (join b2530 b2531)) (join (join b2532 b2533) (join b2534 b2535))) (join (join (join b2536 b2537) (join b2538 b2539)) (join (join b2540 b2541) (join b2542 b2543)))) (join (join (join (join b2544 b2545) (join b2546 b2547)) (join (join b2548 b2549) (join b2550 b2551))) (join (join (join b2552 b2553) (join b2554 b2555)) (join (join b2556 b2557) (join b2558 b2559))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r40 : Good 2718479 2767631 := by
  have b2560 : Good 2718479 2719247 := certified w21 _ 768
  have b2561 : Good 2719247 2720015 := certified w21 _ 768
  have b2562 : Good 2720015 2720783 := certified w21 _ 768
  have b2563 : Good 2720783 2721551 := certified w21 _ 768
  have b2564 : Good 2721551 2722319 := certified w21 _ 768
  have b2565 : Good 2722319 2723087 := certified w21 _ 768
  have b2566 : Good 2723087 2723855 := certified w21 _ 768
  have b2567 : Good 2723855 2724623 := certified w21 _ 768
  have b2568 : Good 2724623 2725391 := certified w21 _ 768
  have b2569 : Good 2725391 2726159 := certified w21 _ 768
  have b2570 : Good 2726159 2726927 := certified w21 _ 768
  have b2571 : Good 2726927 2727695 := certified w21 _ 768
  have b2572 : Good 2727695 2728463 := certified w21 _ 768
  have b2573 : Good 2728463 2729231 := certified w21 _ 768
  have b2574 : Good 2729231 2729999 := certified w21 _ 768
  have b2575 : Good 2729999 2730767 := certified w21 _ 768
  have b2576 : Good 2730767 2731535 := certified w21 _ 768
  have b2577 : Good 2731535 2732303 := certified w21 _ 768
  have b2578 : Good 2732303 2733071 := certified w21 _ 768
  have b2579 : Good 2733071 2733839 := certified w21 _ 768
  have b2580 : Good 2733839 2734607 := certified w21 _ 768
  have b2581 : Good 2734607 2735375 := certified w21 _ 768
  have b2582 : Good 2735375 2736143 := certified w21 _ 768
  have b2583 : Good 2736143 2736911 := certified w21 _ 768
  have b2584 : Good 2736911 2737679 := certified w21 _ 768
  have b2585 : Good 2737679 2738447 := certified w21 _ 768
  have b2586 : Good 2738447 2739215 := certified w21 _ 768
  have b2587 : Good 2739215 2739983 := certified w21 _ 768
  have b2588 : Good 2739983 2740751 := certified w21 _ 768
  have b2589 : Good 2740751 2741519 := certified w21 _ 768
  have b2590 : Good 2741519 2742287 := certified w21 _ 768
  have b2591 : Good 2742287 2743055 := certified w21 _ 768
  have b2592 : Good 2743055 2743823 := certified w21 _ 768
  have b2593 : Good 2743823 2744591 := certified w21 _ 768
  have b2594 : Good 2744591 2745359 := certified w21 _ 768
  have b2595 : Good 2745359 2746127 := certified w21 _ 768
  have b2596 : Good 2746127 2746895 := certified w21 _ 768
  have b2597 : Good 2746895 2747663 := certified w21 _ 768
  have b2598 : Good 2747663 2748431 := certified w21 _ 768
  have b2599 : Good 2748431 2749199 := certified w21 _ 768
  have b2600 : Good 2749199 2749967 := certified w21 _ 768
  have b2601 : Good 2749967 2750735 := certified w21 _ 768
  have b2602 : Good 2750735 2751503 := certified w21 _ 768
  have b2603 : Good 2751503 2752271 := certified w21 _ 768
  have b2604 : Good 2752271 2753039 := certified w21 _ 768
  have b2605 : Good 2753039 2753807 := certified w21 _ 768
  have b2606 : Good 2753807 2754575 := certified w21 _ 768
  have b2607 : Good 2754575 2755343 := certified w21 _ 768
  have b2608 : Good 2755343 2756111 := certified w21 _ 768
  have b2609 : Good 2756111 2756879 := certified w21 _ 768
  have b2610 : Good 2756879 2757647 := certified w21 _ 768
  have b2611 : Good 2757647 2758415 := certified w21 _ 768
  have b2612 : Good 2758415 2759183 := certified w21 _ 768
  have b2613 : Good 2759183 2759951 := certified w21 _ 768
  have b2614 : Good 2759951 2760719 := certified w21 _ 768
  have b2615 : Good 2760719 2761487 := certified w21 _ 768
  have b2616 : Good 2761487 2762255 := certified w21 _ 768
  have b2617 : Good 2762255 2763023 := certified w21 _ 768
  have b2618 : Good 2763023 2763791 := certified w21 _ 768
  have b2619 : Good 2763791 2764559 := certified w21 _ 768
  have b2620 : Good 2764559 2765327 := certified w21 _ 768
  have b2621 : Good 2765327 2766095 := certified w21 _ 768
  have b2622 : Good 2766095 2766863 := certified w21 _ 768
  have b2623 : Good 2766863 2767631 := certified w21 _ 768
  exact (join (join (join (join (join (join b2560 b2561) (join b2562 b2563)) (join (join b2564 b2565) (join b2566 b2567))) (join (join (join b2568 b2569) (join b2570 b2571)) (join (join b2572 b2573) (join b2574 b2575)))) (join (join (join (join b2576 b2577) (join b2578 b2579)) (join (join b2580 b2581) (join b2582 b2583))) (join (join (join b2584 b2585) (join b2586 b2587)) (join (join b2588 b2589) (join b2590 b2591))))) (join (join (join (join (join b2592 b2593) (join b2594 b2595)) (join (join b2596 b2597) (join b2598 b2599))) (join (join (join b2600 b2601) (join b2602 b2603)) (join (join b2604 b2605) (join b2606 b2607)))) (join (join (join (join b2608 b2609) (join b2610 b2611)) (join (join b2612 b2613) (join b2614 b2615))) (join (join (join b2616 b2617) (join b2618 b2619)) (join (join b2620 b2621) (join b2622 b2623))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r41 : Good 2767631 2816783 := by
  have b2624 : Good 2767631 2768399 := certified w21 _ 768
  have b2625 : Good 2768399 2769167 := certified w21 _ 768
  have b2626 : Good 2769167 2769935 := certified w21 _ 768
  have b2627 : Good 2769935 2770703 := certified w21 _ 768
  have b2628 : Good 2770703 2771471 := certified w21 _ 768
  have b2629 : Good 2771471 2772239 := certified w21 _ 768
  have b2630 : Good 2772239 2773007 := certified w21 _ 768
  have b2631 : Good 2773007 2773775 := certified w21 _ 768
  have b2632 : Good 2773775 2774543 := certified w21 _ 768
  have b2633 : Good 2774543 2775311 := certified w21 _ 768
  have b2634 : Good 2775311 2776079 := certified w21 _ 768
  have b2635 : Good 2776079 2776847 := certified w21 _ 768
  have b2636 : Good 2776847 2777615 := certified w21 _ 768
  have b2637 : Good 2777615 2778383 := certified w21 _ 768
  have b2638 : Good 2778383 2779151 := certified w21 _ 768
  have b2639 : Good 2779151 2779919 := certified w21 _ 768
  have b2640 : Good 2779919 2780687 := certified w21 _ 768
  have b2641 : Good 2780687 2781455 := certified w21 _ 768
  have b2642 : Good 2781455 2782223 := certified w21 _ 768
  have b2643 : Good 2782223 2782991 := certified w21 _ 768
  have b2644 : Good 2782991 2783759 := certified w21 _ 768
  have b2645 : Good 2783759 2784527 := certified w21 _ 768
  have b2646 : Good 2784527 2785295 := certified w21 _ 768
  have b2647 : Good 2785295 2786063 := certified w21 _ 768
  have b2648 : Good 2786063 2786831 := certified w21 _ 768
  have b2649 : Good 2786831 2787599 := certified w21 _ 768
  have b2650 : Good 2787599 2788367 := certified w21 _ 768
  have b2651 : Good 2788367 2789135 := certified w21 _ 768
  have b2652 : Good 2789135 2789903 := certified w21 _ 768
  have b2653 : Good 2789903 2790671 := certified w21 _ 768
  have b2654 : Good 2790671 2791439 := certified w21 _ 768
  have b2655 : Good 2791439 2792207 := certified w21 _ 768
  have b2656 : Good 2792207 2792975 := certified w21 _ 768
  have b2657 : Good 2792975 2793743 := certified w21 _ 768
  have b2658 : Good 2793743 2794511 := certified w21 _ 768
  have b2659 : Good 2794511 2795279 := certified w21 _ 768
  have b2660 : Good 2795279 2796047 := certified w21 _ 768
  have b2661 : Good 2796047 2796815 := certified w21 _ 768
  have b2662 : Good 2796815 2797583 := certified w21 _ 768
  have b2663 : Good 2797583 2798351 := certified w21 _ 768
  have b2664 : Good 2798351 2799119 := certified w21 _ 768
  have b2665 : Good 2799119 2799887 := certified w21 _ 768
  have b2666 : Good 2799887 2800655 := certified w21 _ 768
  have b2667 : Good 2800655 2801423 := certified w21 _ 768
  have b2668 : Good 2801423 2802191 := certified w21 _ 768
  have b2669 : Good 2802191 2802959 := certified w21 _ 768
  have b2670 : Good 2802959 2803727 := certified w21 _ 768
  have b2671 : Good 2803727 2804495 := certified w21 _ 768
  have b2672 : Good 2804495 2805263 := certified w21 _ 768
  have b2673 : Good 2805263 2806031 := certified w21 _ 768
  have b2674 : Good 2806031 2806799 := certified w21 _ 768
  have b2675 : Good 2806799 2807567 := certified w21 _ 768
  have b2676 : Good 2807567 2808335 := certified w21 _ 768
  have b2677 : Good 2808335 2809103 := certified w21 _ 768
  have b2678 : Good 2809103 2809871 := certified w21 _ 768
  have b2679 : Good 2809871 2810639 := certified w21 _ 768
  have b2680 : Good 2810639 2811407 := certified w21 _ 768
  have b2681 : Good 2811407 2812175 := certified w21 _ 768
  have b2682 : Good 2812175 2812943 := certified w21 _ 768
  have b2683 : Good 2812943 2813711 := certified w21 _ 768
  have b2684 : Good 2813711 2814479 := certified w21 _ 768
  have b2685 : Good 2814479 2815247 := certified w21 _ 768
  have b2686 : Good 2815247 2816015 := certified w21 _ 768
  have b2687 : Good 2816015 2816783 := certified w21 _ 768
  exact (join (join (join (join (join (join b2624 b2625) (join b2626 b2627)) (join (join b2628 b2629) (join b2630 b2631))) (join (join (join b2632 b2633) (join b2634 b2635)) (join (join b2636 b2637) (join b2638 b2639)))) (join (join (join (join b2640 b2641) (join b2642 b2643)) (join (join b2644 b2645) (join b2646 b2647))) (join (join (join b2648 b2649) (join b2650 b2651)) (join (join b2652 b2653) (join b2654 b2655))))) (join (join (join (join (join b2656 b2657) (join b2658 b2659)) (join (join b2660 b2661) (join b2662 b2663))) (join (join (join b2664 b2665) (join b2666 b2667)) (join (join b2668 b2669) (join b2670 b2671)))) (join (join (join (join b2672 b2673) (join b2674 b2675)) (join (join b2676 b2677) (join b2678 b2679))) (join (join (join b2680 b2681) (join b2682 b2683)) (join (join b2684 b2685) (join b2686 b2687))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r42 : Good 2816783 2865935 := by
  have b2688 : Good 2816783 2817551 := certified w21 _ 768
  have b2689 : Good 2817551 2818319 := certified w21 _ 768
  have b2690 : Good 2818319 2819087 := certified w21 _ 768
  have b2691 : Good 2819087 2819855 := certified w21 _ 768
  have b2692 : Good 2819855 2820623 := certified w21 _ 768
  have b2693 : Good 2820623 2821391 := certified w21 _ 768
  have b2694 : Good 2821391 2822159 := certified w21 _ 768
  have b2695 : Good 2822159 2822927 := certified w21 _ 768
  have b2696 : Good 2822927 2823695 := certified w21 _ 768
  have b2697 : Good 2823695 2824463 := certified w21 _ 768
  have b2698 : Good 2824463 2825231 := certified w21 _ 768
  have b2699 : Good 2825231 2825999 := certified w21 _ 768
  have b2700 : Good 2825999 2826767 := certified w21 _ 768
  have b2701 : Good 2826767 2827535 := certified w21 _ 768
  have b2702 : Good 2827535 2828303 := certified w21 _ 768
  have b2703 : Good 2828303 2829071 := certified w21 _ 768
  have b2704 : Good 2829071 2829839 := certified w21 _ 768
  have b2705 : Good 2829839 2830607 := certified w21 _ 768
  have b2706 : Good 2830607 2831375 := certified w21 _ 768
  have b2707 : Good 2831375 2832143 := certified w21 _ 768
  have b2708 : Good 2832143 2832911 := certified w21 _ 768
  have b2709 : Good 2832911 2833679 := certified w21 _ 768
  have b2710 : Good 2833679 2834447 := certified w21 _ 768
  have b2711 : Good 2834447 2835215 := certified w21 _ 768
  have b2712 : Good 2835215 2835983 := certified w21 _ 768
  have b2713 : Good 2835983 2836751 := certified w21 _ 768
  have b2714 : Good 2836751 2837519 := certified w21 _ 768
  have b2715 : Good 2837519 2838287 := certified w21 _ 768
  have b2716 : Good 2838287 2839055 := certified w21 _ 768
  have b2717 : Good 2839055 2839823 := certified w21 _ 768
  have b2718 : Good 2839823 2840591 := certified w21 _ 768
  have b2719 : Good 2840591 2841359 := certified w21 _ 768
  have b2720 : Good 2841359 2842127 := certified w21 _ 768
  have b2721 : Good 2842127 2842895 := certified w21 _ 768
  have b2722 : Good 2842895 2843663 := certified w21 _ 768
  have b2723 : Good 2843663 2844431 := certified w21 _ 768
  have b2724 : Good 2844431 2845199 := certified w21 _ 768
  have b2725 : Good 2845199 2845967 := certified w21 _ 768
  have b2726 : Good 2845967 2846735 := certified w21 _ 768
  have b2727 : Good 2846735 2847503 := certified w21 _ 768
  have b2728 : Good 2847503 2848271 := certified w21 _ 768
  have b2729 : Good 2848271 2849039 := certified w21 _ 768
  have b2730 : Good 2849039 2849807 := certified w21 _ 768
  have b2731 : Good 2849807 2850575 := certified w21 _ 768
  have b2732 : Good 2850575 2851343 := certified w21 _ 768
  have b2733 : Good 2851343 2852111 := certified w21 _ 768
  have b2734 : Good 2852111 2852879 := certified w21 _ 768
  have b2735 : Good 2852879 2853647 := certified w21 _ 768
  have b2736 : Good 2853647 2854415 := certified w21 _ 768
  have b2737 : Good 2854415 2855183 := certified w21 _ 768
  have b2738 : Good 2855183 2855951 := certified w21 _ 768
  have b2739 : Good 2855951 2856719 := certified w21 _ 768
  have b2740 : Good 2856719 2857487 := certified w21 _ 768
  have b2741 : Good 2857487 2858255 := certified w21 _ 768
  have b2742 : Good 2858255 2859023 := certified w21 _ 768
  have b2743 : Good 2859023 2859791 := certified w21 _ 768
  have b2744 : Good 2859791 2860559 := certified w21 _ 768
  have b2745 : Good 2860559 2861327 := certified w21 _ 768
  have b2746 : Good 2861327 2862095 := certified w21 _ 768
  have b2747 : Good 2862095 2862863 := certified w21 _ 768
  have b2748 : Good 2862863 2863631 := certified w21 _ 768
  have b2749 : Good 2863631 2864399 := certified w21 _ 768
  have b2750 : Good 2864399 2865167 := certified w21 _ 768
  have b2751 : Good 2865167 2865935 := certified w21 _ 768
  exact (join (join (join (join (join (join b2688 b2689) (join b2690 b2691)) (join (join b2692 b2693) (join b2694 b2695))) (join (join (join b2696 b2697) (join b2698 b2699)) (join (join b2700 b2701) (join b2702 b2703)))) (join (join (join (join b2704 b2705) (join b2706 b2707)) (join (join b2708 b2709) (join b2710 b2711))) (join (join (join b2712 b2713) (join b2714 b2715)) (join (join b2716 b2717) (join b2718 b2719))))) (join (join (join (join (join b2720 b2721) (join b2722 b2723)) (join (join b2724 b2725) (join b2726 b2727))) (join (join (join b2728 b2729) (join b2730 b2731)) (join (join b2732 b2733) (join b2734 b2735)))) (join (join (join (join b2736 b2737) (join b2738 b2739)) (join (join b2740 b2741) (join b2742 b2743))) (join (join (join b2744 b2745) (join b2746 b2747)) (join (join b2748 b2749) (join b2750 b2751))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r43 : Good 2865935 2915087 := by
  have b2752 : Good 2865935 2866703 := certified w21 _ 768
  have b2753 : Good 2866703 2867471 := certified w21 _ 768
  have b2754 : Good 2867471 2868239 := certified w21 _ 768
  have b2755 : Good 2868239 2869007 := certified w21 _ 768
  have b2756 : Good 2869007 2869775 := certified w21 _ 768
  have b2757 : Good 2869775 2870543 := certified w21 _ 768
  have b2758 : Good 2870543 2871311 := certified w21 _ 768
  have b2759 : Good 2871311 2872079 := certified w21 _ 768
  have b2760 : Good 2872079 2872847 := certified w21 _ 768
  have b2761 : Good 2872847 2873615 := certified w21 _ 768
  have b2762 : Good 2873615 2874383 := certified w21 _ 768
  have b2763 : Good 2874383 2875151 := certified w21 _ 768
  have b2764 : Good 2875151 2875919 := certified w21 _ 768
  have b2765 : Good 2875919 2876687 := certified w21 _ 768
  have b2766 : Good 2876687 2877455 := certified w21 _ 768
  have b2767 : Good 2877455 2878223 := certified w21 _ 768
  have b2768 : Good 2878223 2878991 := certified w21 _ 768
  have b2769 : Good 2878991 2879759 := certified w21 _ 768
  have b2770 : Good 2879759 2880527 := certified w21 _ 768
  have b2771 : Good 2880527 2881295 := certified w21 _ 768
  have b2772 : Good 2881295 2882063 := certified w21 _ 768
  have b2773 : Good 2882063 2882831 := certified w21 _ 768
  have b2774 : Good 2882831 2883599 := certified w21 _ 768
  have b2775 : Good 2883599 2884367 := certified w21 _ 768
  have b2776 : Good 2884367 2885135 := certified w21 _ 768
  have b2777 : Good 2885135 2885903 := certified w21 _ 768
  have b2778 : Good 2885903 2886671 := certified w21 _ 768
  have b2779 : Good 2886671 2887439 := certified w21 _ 768
  have b2780 : Good 2887439 2888207 := certified w21 _ 768
  have b2781 : Good 2888207 2888975 := certified w21 _ 768
  have b2782 : Good 2888975 2889743 := certified w21 _ 768
  have b2783 : Good 2889743 2890511 := certified w21 _ 768
  have b2784 : Good 2890511 2891279 := certified w21 _ 768
  have b2785 : Good 2891279 2892047 := certified w21 _ 768
  have b2786 : Good 2892047 2892815 := certified w21 _ 768
  have b2787 : Good 2892815 2893583 := certified w21 _ 768
  have b2788 : Good 2893583 2894351 := certified w21 _ 768
  have b2789 : Good 2894351 2895119 := certified w21 _ 768
  have b2790 : Good 2895119 2895887 := certified w21 _ 768
  have b2791 : Good 2895887 2896655 := certified w21 _ 768
  have b2792 : Good 2896655 2897423 := certified w21 _ 768
  have b2793 : Good 2897423 2898191 := certified w21 _ 768
  have b2794 : Good 2898191 2898959 := certified w21 _ 768
  have b2795 : Good 2898959 2899727 := certified w21 _ 768
  have b2796 : Good 2899727 2900495 := certified w21 _ 768
  have b2797 : Good 2900495 2901263 := certified w21 _ 768
  have b2798 : Good 2901263 2902031 := certified w21 _ 768
  have b2799 : Good 2902031 2902799 := certified w21 _ 768
  have b2800 : Good 2902799 2903567 := certified w21 _ 768
  have b2801 : Good 2903567 2904335 := certified w21 _ 768
  have b2802 : Good 2904335 2905103 := certified w21 _ 768
  have b2803 : Good 2905103 2905871 := certified w21 _ 768
  have b2804 : Good 2905871 2906639 := certified w21 _ 768
  have b2805 : Good 2906639 2907407 := certified w21 _ 768
  have b2806 : Good 2907407 2908175 := certified w21 _ 768
  have b2807 : Good 2908175 2908943 := certified w21 _ 768
  have b2808 : Good 2908943 2909711 := certified w21 _ 768
  have b2809 : Good 2909711 2910479 := certified w21 _ 768
  have b2810 : Good 2910479 2911247 := certified w21 _ 768
  have b2811 : Good 2911247 2912015 := certified w21 _ 768
  have b2812 : Good 2912015 2912783 := certified w21 _ 768
  have b2813 : Good 2912783 2913551 := certified w21 _ 768
  have b2814 : Good 2913551 2914319 := certified w21 _ 768
  have b2815 : Good 2914319 2915087 := certified w21 _ 768
  exact (join (join (join (join (join (join b2752 b2753) (join b2754 b2755)) (join (join b2756 b2757) (join b2758 b2759))) (join (join (join b2760 b2761) (join b2762 b2763)) (join (join b2764 b2765) (join b2766 b2767)))) (join (join (join (join b2768 b2769) (join b2770 b2771)) (join (join b2772 b2773) (join b2774 b2775))) (join (join (join b2776 b2777) (join b2778 b2779)) (join (join b2780 b2781) (join b2782 b2783))))) (join (join (join (join (join b2784 b2785) (join b2786 b2787)) (join (join b2788 b2789) (join b2790 b2791))) (join (join (join b2792 b2793) (join b2794 b2795)) (join (join b2796 b2797) (join b2798 b2799)))) (join (join (join (join b2800 b2801) (join b2802 b2803)) (join (join b2804 b2805) (join b2806 b2807))) (join (join (join b2808 b2809) (join b2810 b2811)) (join (join b2812 b2813) (join b2814 b2815))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r44 : Good 2915087 2964239 := by
  have b2816 : Good 2915087 2915855 := certified w21 _ 768
  have b2817 : Good 2915855 2916623 := certified w21 _ 768
  have b2818 : Good 2916623 2917391 := certified w21 _ 768
  have b2819 : Good 2917391 2918159 := certified w21 _ 768
  have b2820 : Good 2918159 2918927 := certified w21 _ 768
  have b2821 : Good 2918927 2919695 := certified w21 _ 768
  have b2822 : Good 2919695 2920463 := certified w21 _ 768
  have b2823 : Good 2920463 2921231 := certified w21 _ 768
  have b2824 : Good 2921231 2921999 := certified w21 _ 768
  have b2825 : Good 2921999 2922767 := certified w21 _ 768
  have b2826 : Good 2922767 2923535 := certified w21 _ 768
  have b2827 : Good 2923535 2924303 := certified w21 _ 768
  have b2828 : Good 2924303 2925071 := certified w21 _ 768
  have b2829 : Good 2925071 2925839 := certified w21 _ 768
  have b2830 : Good 2925839 2926607 := certified w21 _ 768
  have b2831 : Good 2926607 2927375 := certified w21 _ 768
  have b2832 : Good 2927375 2928143 := certified w21 _ 768
  have b2833 : Good 2928143 2928911 := certified w21 _ 768
  have b2834 : Good 2928911 2929679 := certified w21 _ 768
  have b2835 : Good 2929679 2930447 := certified w21 _ 768
  have b2836 : Good 2930447 2931215 := certified w21 _ 768
  have b2837 : Good 2931215 2931983 := certified w21 _ 768
  have b2838 : Good 2931983 2932751 := certified w21 _ 768
  have b2839 : Good 2932751 2933519 := certified w21 _ 768
  have b2840 : Good 2933519 2934287 := certified w21 _ 768
  have b2841 : Good 2934287 2935055 := certified w21 _ 768
  have b2842 : Good 2935055 2935823 := certified w21 _ 768
  have b2843 : Good 2935823 2936591 := certified w21 _ 768
  have b2844 : Good 2936591 2937359 := certified w21 _ 768
  have b2845 : Good 2937359 2938127 := certified w21 _ 768
  have b2846 : Good 2938127 2938895 := certified w21 _ 768
  have b2847 : Good 2938895 2939663 := certified w21 _ 768
  have b2848 : Good 2939663 2940431 := certified w21 _ 768
  have b2849 : Good 2940431 2941199 := certified w21 _ 768
  have b2850 : Good 2941199 2941967 := certified w21 _ 768
  have b2851 : Good 2941967 2942735 := certified w21 _ 768
  have b2852 : Good 2942735 2943503 := certified w21 _ 768
  have b2853 : Good 2943503 2944271 := certified w21 _ 768
  have b2854 : Good 2944271 2945039 := certified w21 _ 768
  have b2855 : Good 2945039 2945807 := certified w21 _ 768
  have b2856 : Good 2945807 2946575 := certified w21 _ 768
  have b2857 : Good 2946575 2947343 := certified w21 _ 768
  have b2858 : Good 2947343 2948111 := certified w21 _ 768
  have b2859 : Good 2948111 2948879 := certified w21 _ 768
  have b2860 : Good 2948879 2949647 := certified w21 _ 768
  have b2861 : Good 2949647 2950415 := certified w21 _ 768
  have b2862 : Good 2950415 2951183 := certified w21 _ 768
  have b2863 : Good 2951183 2951951 := certified w21 _ 768
  have b2864 : Good 2951951 2952719 := certified w21 _ 768
  have b2865 : Good 2952719 2953487 := certified w21 _ 768
  have b2866 : Good 2953487 2954255 := certified w21 _ 768
  have b2867 : Good 2954255 2955023 := certified w21 _ 768
  have b2868 : Good 2955023 2955791 := certified w21 _ 768
  have b2869 : Good 2955791 2956559 := certified w21 _ 768
  have b2870 : Good 2956559 2957327 := certified w21 _ 768
  have b2871 : Good 2957327 2958095 := certified w21 _ 768
  have b2872 : Good 2958095 2958863 := certified w21 _ 768
  have b2873 : Good 2958863 2959631 := certified w21 _ 768
  have b2874 : Good 2959631 2960399 := certified w21 _ 768
  have b2875 : Good 2960399 2961167 := certified w21 _ 768
  have b2876 : Good 2961167 2961935 := certified w21 _ 768
  have b2877 : Good 2961935 2962703 := certified w21 _ 768
  have b2878 : Good 2962703 2963471 := certified w21 _ 768
  have b2879 : Good 2963471 2964239 := certified w21 _ 768
  exact (join (join (join (join (join (join b2816 b2817) (join b2818 b2819)) (join (join b2820 b2821) (join b2822 b2823))) (join (join (join b2824 b2825) (join b2826 b2827)) (join (join b2828 b2829) (join b2830 b2831)))) (join (join (join (join b2832 b2833) (join b2834 b2835)) (join (join b2836 b2837) (join b2838 b2839))) (join (join (join b2840 b2841) (join b2842 b2843)) (join (join b2844 b2845) (join b2846 b2847))))) (join (join (join (join (join b2848 b2849) (join b2850 b2851)) (join (join b2852 b2853) (join b2854 b2855))) (join (join (join b2856 b2857) (join b2858 b2859)) (join (join b2860 b2861) (join b2862 b2863)))) (join (join (join (join b2864 b2865) (join b2866 b2867)) (join (join b2868 b2869) (join b2870 b2871))) (join (join (join b2872 b2873) (join b2874 b2875)) (join (join b2876 b2877) (join b2878 b2879))))))
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
private theorem r45 : Good 2964239 3000001 := by
  have b2880 : Good 2964239 2965007 := certified w21 _ 768
  have b2881 : Good 2965007 2965775 := certified w21 _ 768
  have b2882 : Good 2965775 2966543 := certified w21 _ 768
  have b2883 : Good 2966543 2967311 := certified w21 _ 768
  have b2884 : Good 2967311 2968079 := certified w21 _ 768
  have b2885 : Good 2968079 2968847 := certified w21 _ 768
  have b2886 : Good 2968847 2969615 := certified w21 _ 768
  have b2887 : Good 2969615 2970383 := certified w21 _ 768
  have b2888 : Good 2970383 2971151 := certified w21 _ 768
  have b2889 : Good 2971151 2971919 := certified w21 _ 768
  have b2890 : Good 2971919 2972687 := certified w21 _ 768
  have b2891 : Good 2972687 2973455 := certified w21 _ 768
  have b2892 : Good 2973455 2974223 := certified w21 _ 768
  have b2893 : Good 2974223 2974991 := certified w21 _ 768
  have b2894 : Good 2974991 2975759 := certified w21 _ 768
  have b2895 : Good 2975759 2976527 := certified w21 _ 768
  have b2896 : Good 2976527 2977295 := certified w21 _ 768
  have b2897 : Good 2977295 2978063 := certified w21 _ 768
  have b2898 : Good 2978063 2978831 := certified w21 _ 768
  have b2899 : Good 2978831 2979599 := certified w21 _ 768
  have b2900 : Good 2979599 2980367 := certified w21 _ 768
  have b2901 : Good 2980367 2981135 := certified w21 _ 768
  have b2902 : Good 2981135 2981903 := certified w21 _ 768
  have b2903 : Good 2981903 2982671 := certified w21 _ 768
  have b2904 : Good 2982671 2983439 := certified w21 _ 768
  have b2905 : Good 2983439 2984207 := certified w21 _ 768
  have b2906 : Good 2984207 2984975 := certified w21 _ 768
  have b2907 : Good 2984975 2985743 := certified w21 _ 768
  have b2908 : Good 2985743 2986511 := certified w21 _ 768
  have b2909 : Good 2986511 2987279 := certified w21 _ 768
  have b2910 : Good 2987279 2988047 := certified w21 _ 768
  have b2911 : Good 2988047 2988815 := certified w21 _ 768
  have b2912 : Good 2988815 2989583 := certified w21 _ 768
  have b2913 : Good 2989583 2990351 := certified w21 _ 768
  have b2914 : Good 2990351 2991119 := certified w21 _ 768
  have b2915 : Good 2991119 2991887 := certified w21 _ 768
  have b2916 : Good 2991887 2992655 := certified w21 _ 768
  have b2917 : Good 2992655 2993423 := certified w21 _ 768
  have b2918 : Good 2993423 2994191 := certified w21 _ 768
  have b2919 : Good 2994191 2994959 := certified w21 _ 768
  have b2920 : Good 2994959 2995727 := certified w21 _ 768
  have b2921 : Good 2995727 2996495 := certified w22 _ 768
  have b2922 : Good 2996495 2997263 := certified w22 _ 768
  have b2923 : Good 2997263 2998031 := certified w22 _ 768
  have b2924 : Good 2998031 2998799 := certified w22 _ 768
  have b2925 : Good 2998799 2999567 := certified w22 _ 768
  have b2926 : Good 2999567 3000001 := certified w22 _ 434
  exact (join (join (join (join (join b2880 b2881) (join b2882 (join b2883 b2884))) (join (join b2885 (join b2886 b2887)) (join b2888 (join b2889 b2890)))) (join (join (join b2891 (join b2892 b2893)) (join b2894 (join b2895 b2896))) (join (join b2897 (join b2898 b2899)) (join b2900 (join b2901 b2902))))) (join (join (join (join b2903 (join b2904 b2905)) (join b2906 (join b2907 b2908))) (join (join b2909 (join b2910 b2911)) (join b2912 (join b2913 b2914)))) (join (join (join b2915 (join b2916 b2917)) (join b2918 (join b2919 b2920))) (join (join b2921 (join b2922 b2923)) (join b2924 (join b2925 b2926))))))
theorem finite : Good 4367 3000001 := (join (join (join (join (join r0 r1) (join r2 (join r3 r4))) (join (join r5 (join r6 r7)) (join r8 (join r9 r10)))) (join (join (join r11 (join r12 r13)) (join r14 (join r15 r16))) (join (join r17 (join r18 r19)) (join r20 (join r21 r22))))) (join (join (join (join r23 r24) (join r25 (join r26 r27))) (join (join r28 (join r29 r30)) (join r31 (join r32 r33)))) (join (join (join r34 (join r35 r36)) (join r37 (join r38 r39))) (join (join r40 (join r41 r42)) (join r43 (join r44 r45))))))
end OMA.FibonacciWeight

theorem OMA.solution : OMA.R_oeis_a389835_R1_H2_R1.H1 := by
  intro k hlo hhi
  exact OMA.FibonacciWeight.finite k (by omega) (by omega)
