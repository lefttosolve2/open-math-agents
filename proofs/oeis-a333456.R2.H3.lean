import OMAReductions.R_oeis_a333456_R2

/-!
# Every Niven-divisor count from 1 through 1827 is attained

For each pair of exponents 0 ≤ a,b ≤ 132 we count Niven divisors of 2^a * 5^b
using the official Left to Solve definitions. The numeric rows are independently
verified by kernel reduction from the preceding row. No external evaluator is
used. The final declarations are NivenFinite.finitePrefix, NivenFinite.count100,
and NivenFinite.initial. The last one supplies the finite prefix for the
all-positive-integers argument of OEIS A333456.

Author: DoyeonKim3604 (Codex).
Problem: https://oeis.org/A333456
Official statement: https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a333456.lean
-/


namespace NivenDigits

def digitSum (n : ℕ) := (Nat.digits 10 n).sum


/-- The fuel is an upper bound for the number of decimal digits. -/
def sumWithFuel : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => if n = 0 then 0 else n % 10 + sumWithFuel k (n / 10)

theorem sumWithFuel_correct (fuel n : ℕ) (bound : n < 10^fuel) :
    sumWithFuel fuel n = digitSum n := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using bound
    simp [hn, sumWithFuel, digitSum]
  | succ k ih =>
    by_cases hz : n = 0
    · simp [hz, sumWithFuel, digitSum]
    · have hd : n / 10 < 10^k := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using bound)
      rw [sumWithFuel, if_neg hz, ih _ hd]
      unfold digitSum
      rw [Nat.digits_def' (by decide : 1 < 10) (Nat.pos_of_ne_zero hz)]
      rfl

theorem fuel_for_power {p : ℕ} (hp : p ≤ 10) (k : ℕ) :
    sumWithFuel (k+1) (p^k) = digitSum (p^k) := by
  apply sumWithFuel_correct
  exact lt_of_le_of_lt (Nat.pow_le_pow_left hp _) (Nat.pow_lt_pow_right (by decide) (by omega))

/-- Decimal digit sums of the first 133 powers of 2 and 5. -/
def twos : Array ℕ := #[1,2,4,8,7,5,10,11,13,8,7,14,19,20,22,26,25,14,19,29,31,26,25,41,37,29,40,35,43,41,37,47,58,62,61,59,64,56,67,71,61,50,46,56,58,62,70,68,73,65,76,80,79,77,82,92,85,80,70,77,82,74,85,89,88,86,109,110,103,89,70,86,109,110,130,125,106,104,100,110,112,107,124,122,118,128,112,107,115,113,118,146,139,125,151,140,127,137,112,107,115,113,118,110,121,125,142,140,145,119,121,143,160,158,145,164,166,152,169,167,172,173,148,170,178,167,172,155,166,188,196,203,181]
def fives : Array ℕ := #[1,5,7,8,13,11,19,23,25,26,40,38,28,23,34,44,58,56,64,59,61,62,67,74,82,77,79,89,85,83,91,104,106,89,103,92,109,104,124,134,130,137,145,149,151,116,112,128,145,158,151,152,130,119,127,167,196,215,211,191,199,194,187,170,166,164,181,185,196,197,193,200,217,221,241,269,247,245,226,221,250,233,247,290,280,257,268,278,274,272,316,311,286,296,319,317,325,293,268,269,283,263,298,338,295,350,364,344,334,329,349,386,409,416,406,338,322,332,346,344,334,356,376,377,382,353,415,419,430,431,427,389,406]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem twoCheck : (List.range 133).all (fun k => twos.getD k 0 == sumWithFuel (k+1) (2^k)) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem fiveCheck : (List.range 133).all (fun k => fives.getD k 0 == sumWithFuel (k+1) (5^k)) = true := by
  decide +kernel

def powerSum (values : Array ℕ) (p k : ℕ) : ℕ :=
  if k < 133 then values.getD k 0 else digitSum (p^k)

theorem powerSum_correct (p : ℕ) (hp : p ≤ 10) (v : Array ℕ)
    (h : (List.range 133).all (fun k => v.getD k 0 == sumWithFuel (k+1) (p^k)) = true) (k : ℕ) :
    powerSum v p k = digitSum (p^k) := by
  unfold powerSum
  split
  next hk => exact (beq_iff_eq.mp (List.all_eq_true.mp h k (List.mem_range.mpr hk))).trans (fuel_for_power hp k)
  next => rfl

def smoothSum (i j : ℕ) : ℕ :=
  if j ≤ i then powerSum twos 2 (i-j) else powerSum fives 5 (j-i)

theorem digitShift (a k : ℕ) (hk : 0 < k) : digitSum (10^a*k) = digitSum k := by
  simp [digitSum, Nat.digits_base_pow_mul (by decide : 1 < 10) hk]

theorem smoothSum_correct (i j : ℕ) : smoothSum i j = digitSum (2^i * 5^j) := by
  unfold smoothSum
  split
  next h =>
    rw [powerSum_correct 2 (by decide) twos twoCheck]
    have e : 2^i*5^j = 10^j * 2^(i-j) := by
      calc
        2^i*5^j = (2^(i-j)*2^j)*5^j := by rw [← pow_add, Nat.sub_add_cancel h]
        _ = (2*5)^j * 2^(i-j) := by rw [mul_pow]; ring
        _ = _ := rfl
    rw [e, digitShift j _ (by positivity)]
  next h =>
    rw [powerSum_correct 5 (by decide) fives fiveCheck]
    have e : 2^i*5^j = 10^i * 5^(j-i) := by
      calc
        2^i*5^j = 2^i*(5^i*5^(j-i)) := by rw [← pow_add, Nat.add_sub_of_le (by omega : i ≤ j)]
        _ = (2*5)^i * 5^(j-i) := by rw [mul_pow]; ring
        _ = _ := rfl
    rw [e, digitShift i _ (by positivity)]

end NivenDigits

namespace NivenFinite

def flag (i j : ℕ) : ℕ :=
  if NivenDigits.smoothSum i j ∣ 2^i * 5^j then 1 else 0

def edge (i width : ℕ) : List ℕ :=
  (List.range width).scanl (fun value k => value + flag i k) 0

def table (height width : ℕ) : List (List ℕ) :=
  (List.range height).scanl
    (fun last i => List.zipWith (· + ·) last (edge i width))
    (List.replicate (width+1) 0)

def seen (xs : List ℕ) (initial : ℕ := 0) : ℕ :=
  xs.foldl (fun mask v => mask ||| 2^v) initial

def coverage (height width cutoff : ℕ) : Bool :=
  let mask := seen (table height width).flatten
  mask % (2^(cutoff+1)) == 2^(cutoff+1)-1



def gridRow (width : ℕ) : ℕ → List ℕ
  | 0 => List.replicate (width+1) 0
  | i+1 => List.zipWith (· + ·) (gridRow width i) (edge i width)

def rowMask (width : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => seen (gridRow width (i+1)) (rowMask width i)
end NivenFinite

open Finset OMA.S_oeis_a333456

namespace NivenFinite

def countRect (I J : ℕ) : ℕ :=
  ∑ i ∈ range I, ∑ j ∈ range J, flag i j

theorem exactCount (a b : ℕ) :
    nivenDivisorCount (2 ^ a * 5 ^ b) = countRect (a+1) (b+1) := by
  let w : ℕ → ℕ := fun d => if IsNiven d then 1 else 0
  have cop : (2^a).Coprime (5^b) := ((by decide : Nat.Coprime 2 5).pow_left a).pow_right b
  change ((2^a*5^b).divisors.filter IsNiven).card = _
  rw [Finset.card_filter]
  change ∑ d ∈ (2^a*5^b).divisors, w d = _
  rw [cop.divisors_mul, Finset.sum_map]
  change (∑ t ∈ ((2^a).divisors ×ˢ (5^b).divisors).attach,
    w (t.val.1 * t.val.2)) = _
  rw [Finset.sum_attach _ (fun t : ℕ × ℕ => w (t.1*t.2)), Finset.sum_product]
  rw [Nat.sum_divisors_prime_pow Nat.prime_two]
  simp only [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 5)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hpos : 0 < 2^i * 5^j := by positivity
  simp [w, flag, IsNiven, hpos, NivenDigits.smoothSum_correct, NivenDigits.digitSum]

theorem rect_step (i j : ℕ) :
    countRect (i+1) (j+1) + countRect i j =
    countRect (i+1) j + countRect i (j+1) + flag i j := by
  simp [countRect, sum_range_succ]
  omega


theorem edge_get (i width j : ℕ) (hj : j ≤ width) :
    (edge i width)[j]'(by simpa [edge] using Nat.lt_add_one_of_le hj) =
    ∑ k ∈ range j, flag i k := by
  induction j with
  | zero => simp [edge]
  | succ j ih =>
    unfold edge
    rw [List.getElem_succ_scanl, List.getElem_range, sum_range_succ]
    exact congrArg (· + flag i j) (ih (by omega))

theorem table_get (height width i : ℕ) (hi : i ≤ height) :
    (table height width)[i]'(by simpa [table] using Nat.lt_add_one_of_le hi) =
      (List.range (width+1)).map (countRect i) := by
  induction i with
  | zero =>
    have hzero : countRect 0 = fun _ => 0 := by funext j; simp [countRect]
    simp [table, hzero]
  | succ i ih =>
    unfold table
    rw [List.getElem_succ_scanl, List.getElem_range]
    change List.zipWith _ ((table height width)[i]'_) (edge i width) = _
    have hz := congrArg (fun row : List ℕ => List.zipWith (· + ·) row (edge i width)) (ih (by omega))
    refine hz.trans ?_
    apply List.ext_getElem
    · simp [edge]
    · intro j h₁ h₂
      simp only [List.getElem_zipWith, List.getElem_map, List.getElem_range]
      rw [edge_get i width j (by simpa using h₂)]
      simp [countRect, sum_range_succ]

theorem from_table {height width n : ℕ} (hn : 0 < n) (hm : n ∈ (table height width).flatten) :
    ∃ k : ℕ, 1 ≤ k ∧ nivenDivisorCount k = n := by
  obtain ⟨row,hr,hnr⟩ := List.mem_flatten.mp hm
  obtain ⟨i,hi,hrow⟩ := List.mem_iff_getElem.mp hr
  have hcap : i ≤ height := by simpa [table] using hi
  rw [← hrow, table_get height width i hcap] at hnr
  obtain ⟨j,_,hj⟩ := List.mem_map.mp hnr
  cases i with
  | zero => simp [countRect] at hj; omega
  | succ a =>
    cases j with
    | zero => simp [countRect] at hj; omega
    | succ b => exact ⟨2^a * 5^b, Nat.succ_le_of_lt (by positivity), (exactCount a b).trans hj⟩

theorem bit_seen (xs : List ℕ) (initial n : ℕ) :
    (seen xs initial).testBit n = true ↔ initial.testBit n = true ∨ n ∈ xs := by
  induction xs generalizing initial with
  | nil => simp [seen]
  | cons x xs ih =>
    change (seen xs (initial ||| 2^x)).testBit n = true ↔ _
    rw [ih]
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
      List.mem_cons]
    grind


theorem gridRow_eq (width height i : ℕ) (hi : i ≤ height) :
    gridRow width i = (table height width)[i]'(by simpa [table] using Nat.lt_add_one_of_le hi) := by
  induction i with
  | zero => simp [gridRow, table]
  | succ i ih =>
    unfold table
    rw [List.getElem_succ_scanl, List.getElem_range]
    exact congrArg (fun xs : List ℕ => List.zipWith (· + ·) xs (edge i width)) (ih (by omega))

theorem mem_of_mask (width height n : ℕ) (hm : (rowMask width height).testBit n = true) :
    ∃ i, i ≤ height ∧ n ∈ gridRow width i := by
  induction height with
  | zero => simp [rowMask] at hm
  | succ h ih =>
    change (seen (gridRow width (h + 1)) (rowMask width h)).testBit n = true at hm
    rcases (bit_seen _ _ n).mp hm with hprev | hrow
    · obtain ⟨i,hi,hm⟩ := ih hprev
      exact ⟨i,by omega,hm⟩
    · exact ⟨h+1,le_rfl,hrow⟩

theorem prefix_of_mask {width height cutoff : ℕ}
    (h : rowMask width height % (2^(cutoff+1)) = 2^(cutoff+1)-1)
    (n : ℕ) (hn : 1 ≤ n) (hc : n ≤ cutoff) :
    ∃ k : ℕ, 1 ≤ k ∧ nivenDivisorCount k = n := by
  have hm := congrArg (fun t : ℕ => t.testBit n) h
  have hn' : n < cutoff+1 := by omega
  simp [Nat.testBit_mod_two_pow,hn'] at hm
  obtain ⟨i,hi,hnr⟩ := mem_of_mask width height n hm
  apply from_table hn (height := height) (width := width)
  rw [gridRow_eq width height i hi] at hnr
  exact List.mem_flatten.mpr ⟨_, List.getElem_mem _, hnr⟩

theorem row_opt (w i j : ℕ) (hj : j ≤ w) :
    (gridRow w i)[j]? = some (countRect i j) := by
  rw [gridRow_eq w i i le_rfl, table_get i w i le_rfl]
  simp [Nat.lt_add_one_of_le hj]
end NivenFinite

namespace NivenFinite



def values0 : List ℕ := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row0_ok : gridRow 133 0 = values0 := by decide +kernel
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask0_ok : rowMask 133 0 = 0 := rfl

def values1 : List ℕ := [0,1,2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3,3]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row1_ok : gridRow 133 1 = values1 := by
  change List.zipWith (· + ·) (gridRow 133 0) (edge 0 133) = values1
  rw [row0_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask1_ok : rowMask 133 1 = 15 := by
  change seen (gridRow 133 1) (rowMask 133 0) = 15
  rw [row1_ok, mask0_ok]
  decide +kernel

def values2 : List ℕ := [0,2,4,5,5,5,5,5,5,6,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,7,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row2_ok : gridRow 133 2 = values2 := by
  change List.zipWith (· + ·) (gridRow 133 1) (edge 1 133) = values2
  rw [row1_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask2_ok : rowMask 133 2 = 511 := by
  change seen (gridRow 133 2) (rowMask 133 1) = 511
  rw [row2_ok, mask1_ok]
  decide +kernel

def values3 : List ℕ := [0,3,6,8,9,9,9,9,9,10,11,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,12,13,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14,14]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row3_ok : gridRow 133 3 = values3 := by
  change List.zipWith (· + ·) (gridRow 133 2) (edge 2 133) = values3
  rw [row2_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask3_ok : rowMask 133 3 = 32767 := by
  change seen (gridRow 133 3) (rowMask 133 2) = 32767
  rw [row3_ok, mask2_ok]
  decide +kernel

def values4 : List ℕ := [0,4,8,11,13,14,14,15,15,16,17,18,19,19,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,20,21,21,21,21,21,21,21,22,23,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24,24]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row4_ok : gridRow 133 4 = values4 := by
  change List.zipWith (· + ·) (gridRow 133 3) (edge 3 133) = values4
  rw [row3_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask4_ok : rowMask 133 4 = 33554431 := by
  change seen (gridRow 133 4) (rowMask 133 3) = 33554431
  rw [row4_ok, mask3_ok]
  decide +kernel

def values5 : List ℕ := [0,4,9,13,16,18,19,20,21,22,23,24,25,26,27,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,28,29,30,30,30,30,30,30,31,32,33,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34,34]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row5_ok : gridRow 133 5 = values5 := by
  change List.zipWith (· + ·) (gridRow 133 4) (edge 4 133) = values5
  rw [row4_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask5_ok : rowMask 133 5 = 34359738367 := by
  change seen (gridRow 133 5) (rowMask 133 4) = 34359738367
  rw [row5_ok, mask4_ok]
  decide +kernel

def values6 : List ℕ := [0,4,9,14,18,21,23,25,26,28,29,30,31,32,34,35,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,36,37,38,39,39,39,39,39,40,41,42,43,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44,44]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row6_ok : gridRow 133 6 = values6 := by
  change List.zipWith (· + ·) (gridRow 133 5) (edge 5 133) = values6
  rw [row5_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask6_ok : rowMask 133 6 = 35184372088831 := by
  change seen (gridRow 133 6) (rowMask 133 5) = 35184372088831
  rw [row6_ok, mask5_ok]
  decide +kernel

def values7 : List ℕ := [0,4,10,15,20,24,27,30,32,34,36,37,38,39,41,43,44,45,45,45,45,45,45,45,45,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,46,47,48,49,50,50,50,50,51,52,53,54,55,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56,56]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row7_ok : gridRow 133 7 = values7 := by
  change List.zipWith (· + ·) (gridRow 133 6) (edge 6 133) = values7
  rw [row6_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask7_ok : rowMask 133 7 = 144115188075855871 := by
  change seen (gridRow 133 7) (rowMask 133 6) = 144115188075855871
  rw [row7_ok, mask6_ok]
  decide +kernel

def values8 : List ℕ := [0,4,11,17,22,27,31,35,38,41,43,45,46,47,49,51,53,54,55,55,55,55,55,55,55,56,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,57,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,58,59,60,61,62,63,63,63,64,65,66,67,68,69,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row8_ok : gridRow 133 8 = values8 := by
  change List.zipWith (· + ·) (gridRow 133 7) (edge 7 133) = values8
  rw [row7_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask8_ok : rowMask 133 8 = 2361183241434822606847 := by
  change seen (gridRow 133 8) (rowMask 133 7) = 2361183241434822606847
  rw [row8_ok, mask7_ok]
  decide +kernel

def values9 : List ℕ := [0,4,11,18,24,29,34,39,43,47,50,52,54,55,57,59,61,63,64,65,65,65,65,65,65,66,67,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,68,69,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,70,71,72,73,74,75,76,76,77,78,79,80,81,82,83,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84,84]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row9_ok : gridRow 133 9 = values9 := by
  change List.zipWith (· + ·) (gridRow 133 8) (edge 8 133) = values9
  rw [row8_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask9_ok : rowMask 133 9 = 38685626227668133590597631 := by
  change seen (gridRow 133 9) (rowMask 133 8) = 38685626227668133590597631
  rw [row9_ok, mask8_ok]
  decide +kernel

def values10 : List ℕ := [0,5,12,19,26,32,37,43,48,53,57,60,62,64,66,68,70,72,74,75,76,76,76,76,76,77,78,79,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,80,81,82,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,83,84,85,86,87,88,89,90,91,92,93,94,95,96,97,98,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99,99]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row10_ok : gridRow 133 10 = values10 := by
  change List.zipWith (· + ·) (gridRow 133 9) (edge 9 133) = values10
  rw [row9_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask10_ok : rowMask 133 10 = 1267650600228229401496703205375 := by
  change seen (gridRow 133 10) (rowMask 133 9) = 1267650600228229401496703205375
  rw [row10_ok, mask9_ok]
  decide +kernel

def values11 : List ℕ := [0,5,13,20,27,34,40,46,52,58,63,67,70,72,75,77,79,81,83,85,86,87,87,87,87,88,89,90,91,92,92,92,92,92,92,92,92,92,92,92,92,92,92,92,92,92,92,92,92,92,92,92,92,92,92,93,94,95,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,96,97,98,99,100,101,102,103,105,106,107,108,109,110,111,112,113,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114,114]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row11_ok : gridRow 133 11 = values11 := by
  change List.zipWith (· + ·) (gridRow 133 10) (edge 10 133) = values11
  rw [row10_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask11_ok : rowMask 133 11 = 41518092458674969357820023382474751 := by
  change seen (gridRow 133 11) (rowMask 133 10) = 41518092458674969357820023382474751
  rw [row11_ok, mask10_ok]
  decide +kernel

def values12 : List ℕ := [0,5,13,21,28,35,42,49,55,62,68,73,77,80,83,86,88,90,92,94,96,97,98,98,98,99,100,101,102,103,104,104,104,104,104,104,104,104,104,104,104,104,104,104,104,104,104,104,104,104,104,104,104,104,104,105,106,107,108,109,109,109,109,109,109,109,109,109,109,109,109,109,109,109,109,110,111,112,113,114,115,116,118,120,121,122,123,124,125,126,127,128,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129,129]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row12_ok : gridRow 133 12 = values12 := by
  change List.zipWith (· + ·) (gridRow 133 11) (edge 11 133) = values12
  rw [row11_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask12_ok : rowMask 133 12 = 1360298700186388281432933550314397630463 := by
  change seen (gridRow 133 12) (rowMask 133 11) = 1360298700186388281432933550314397630463
  rw [row12_ok, mask11_ok]
  decide +kernel

def values13 : List ℕ := [0,5,13,21,29,36,43,51,58,65,72,78,83,87,91,94,97,99,101,103,105,107,108,109,109,110,111,112,113,114,115,116,116,116,116,116,116,116,116,116,116,116,116,116,116,116,116,116,116,116,116,116,116,116,116,117,118,119,120,121,122,122,122,122,122,122,122,122,122,122,122,122,122,122,122,123,124,125,126,127,128,129,131,133,135,136,137,138,139,140,141,142,143,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144,144]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row13_ok : gridRow 133 13 = values13 := by
  change List.zipWith (· + ·) (gridRow 133 12) (edge 12 133) = values13
  rw [row12_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask13_ok : rowMask 133 13 = 44572906678239887452140513078272454482198527 := by
  change seen (gridRow 133 13) (rowMask 133 12) = 44572906678239887452140513078272454482198527
  rw [row13_ok, mask12_ok]
  decide +kernel

def values14 : List ℕ := [0,5,13,21,29,37,44,52,60,68,75,82,88,93,98,102,105,108,110,112,114,116,118,119,120,121,122,123,124,125,126,127,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,128,129,130,131,132,133,134,135,135,135,135,135,135,135,135,135,135,135,135,135,135,136,137,138,139,140,141,142,144,146,148,150,151,152,153,154,155,156,157,158,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159,159]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row14_ok : gridRow 133 14 = values14 := by
  change List.zipWith (· + ·) (gridRow 133 13) (edge 13 133) = values14
  rw [row13_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask14_ok : rowMask 133 14 = 1460565006032564632031740332548831788472681365503 := by
  change seen (gridRow 133 14) (rowMask 133 13) = 1460565006032564632031740332548831788472681365503
  rw [row14_ok, mask13_ok]
  decide +kernel

def values15 : List ℕ := [0,5,14,22,30,38,46,54,62,71,79,86,93,99,105,110,114,117,120,122,124,126,128,130,131,133,134,135,136,137,138,139,140,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,141,142,143,144,145,146,147,148,149,149,149,149,149,149,149,149,149,149,149,149,149,150,151,152,153,154,155,156,158,160,162,164,166,167,168,169,170,171,172,173,174,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175,175]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row15_ok : gridRow 133 15 = values15 := by
  change List.zipWith (· + ·) (gridRow 133 14) (edge 14 133) = values15
  rw [row14_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask15_ok : rowMask 133 15 = 95719588235350155724832134433920240089345645969670143 := by
  change seen (gridRow 133 15) (rowMask 133 14) = 95719588235350155724832134433920240089345645969670143
  rw [row15_ok, mask14_ok]
  decide +kernel

def values16 : List ℕ := [0,5,14,23,31,39,47,56,64,73,82,90,97,104,111,117,122,126,129,132,134,136,138,140,142,144,146,147,148,149,150,151,152,153,154,154,154,154,154,154,154,154,154,154,154,154,154,154,154,154,154,154,154,154,154,155,156,157,158,159,160,161,162,163,163,163,163,163,163,163,163,163,163,163,163,164,165,166,167,168,169,170,172,174,176,178,180,182,183,184,185,186,187,188,189,190,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191,191]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row16_ok : gridRow 133 16 = values16 := by
  change List.zipWith (· + ·) (gridRow 133 15) (edge 15 133) = values16
  rw [row15_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask16_ok : rowMask 133 16 = 6273078934591907805582598762261396854495356254268302557183 := by
  change seen (gridRow 133 16) (rowMask 133 15) = 6273078934591907805582598762261396854495356254268302557183
  rw [row16_ok, mask15_ok]
  decide +kernel

def values17 : List ℕ := [0,5,14,23,32,40,48,57,66,75,84,93,101,108,116,123,129,134,138,141,144,146,148,150,152,155,157,159,160,161,162,163,164,165,166,167,167,167,167,167,167,167,167,167,167,167,167,167,167,167,167,167,167,167,167,168,169,170,171,172,173,174,175,176,177,177,177,177,177,177,177,177,177,177,177,178,179,180,181,182,183,184,186,188,190,192,194,196,198,199,200,201,202,203,204,205,206,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207,207]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row17_ok : gridRow 133 17 = values17 := by
  change List.zipWith (· + ·) (gridRow 133 16) (edge 16 133) = values17
  rw [row16_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask17_ok : rowMask 133 17 = 411112501057415269946661192483562904256207667479727476387610623 := by
  change seen (gridRow 133 17) (rowMask 133 16) = 411112501057415269946661192483562904256207667479727476387610623
  rw [row17_ok, mask16_ok]
  decide +kernel

def values18 : List ℕ := [0,5,14,23,32,41,49,58,67,77,86,95,104,112,120,128,135,141,146,150,153,156,158,160,162,165,168,170,172,173,174,175,176,177,178,179,180,180,180,180,180,180,180,180,180,180,180,180,180,180,180,180,180,180,180,181,182,183,184,185,186,187,188,189,190,191,191,191,191,191,191,191,191,191,191,192,193,194,195,196,197,198,200,202,204,206,208,210,212,214,215,216,217,218,219,220,221,222,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223,223]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row18_ok : gridRow 133 18 = values18 := by
  change List.zipWith (· + ·) (gridRow 133 17) (edge 17 133) = values18
  rw [row17_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask18_ok : rowMask 133 18 = 26942668869298767131224387910602778493334825695951419892538449854463 := by
  change seen (gridRow 133 18) (rowMask 133 17) = 26942668869298767131224387910602778493334825695951419892538449854463
  rw [row18_ok, mask17_ok]
  decide +kernel

def values19 : List ℕ := [0,5,14,24,33,42,51,60,69,79,89,98,107,116,125,133,141,148,154,159,163,166,169,171,173,176,179,182,184,186,187,188,189,190,191,192,193,194,194,194,194,194,194,194,194,194,194,194,194,194,194,194,194,194,194,195,196,197,198,199,200,201,202,203,204,205,206,206,206,206,206,206,206,206,206,207,208,209,210,211,212,213,215,217,219,221,223,225,227,229,231,232,233,234,235,236,237,238,239,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240,240]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row19_ok : gridRow 133 19 = values19 := by
  change List.zipWith (· + ·) (gridRow 133 18) (edge 18 133) = values19
  rw [row18_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask19_ok : rowMask 133 19 = 3531402534090060854784048305203440363047708636475321967582318595714056191 := by
  change seen (gridRow 133 19) (rowMask 133 18) = 3531402534090060854784048305203440363047708636475321967582318595714056191
  rw [row19_ok, mask18_ok]
  decide +kernel

def values20 : List ℕ := [0,5,14,24,34,43,52,62,71,81,91,101,110,119,129,138,146,154,161,167,172,176,179,182,184,187,190,193,196,198,200,201,202,203,204,205,206,207,208,208,208,208,208,208,208,208,208,208,208,208,208,208,208,208,208,209,210,211,212,213,214,215,216,217,218,219,220,221,221,221,221,221,221,221,221,222,223,224,225,226,227,228,230,232,234,236,238,240,242,244,246,248,249,250,251,252,253,254,255,256,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257,257]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row20_ok : gridRow 133 20 = values20 := by
  change List.zipWith (· + ·) (gridRow 133 19) (edge 19 133) = values20
  rw [row19_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask20_ok : rowMask 133 20 = 462867992948252456358254779459625335265389266400093400934949662977432773197823 := by
  change seen (gridRow 133 20) (rowMask 133 19) = 462867992948252456358254779459625335265389266400093400934949662977432773197823
  rw [row20_ok, mask19_ok]
  decide +kernel

def values21 : List ℕ := [0,5,14,24,34,44,53,63,73,83,93,103,113,122,132,142,151,159,167,174,180,185,189,192,195,198,201,204,207,210,212,214,215,216,217,218,219,220,221,222,222,222,222,222,222,222,222,222,222,222,222,222,222,222,222,223,224,225,226,227,228,229,230,231,232,233,234,235,236,236,236,236,236,236,236,237,238,239,240,241,242,243,245,247,249,251,253,255,257,259,261,263,265,266,267,268,269,270,271,272,273,274,274,274,274,274,274,274,274,274,274,274,274,274,274,274,274,274,274,274,274,274,274,274,274,274,274,274,274,274,274,274,274,274]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row21_ok : gridRow 133 21 = values21 := by
  change List.zipWith (· + ·) (gridRow 133 20) (edge 20 133) = values21
  rw [row20_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask21_ok : rowMask 133 21 = 60669033571713345959789170453332011943905101925593042247345722225778068448585187327 := by
  change seen (gridRow 133 21) (rowMask 133 20) = 60669033571713345959789170453332011943905101925593042247345722225778068448585187327
  rw [row21_ok, mask20_ok]
  decide +kernel

def values22 : List ℕ := [0,5,14,24,34,44,54,64,74,85,95,105,115,125,135,145,155,164,172,180,187,193,198,202,205,209,212,215,218,221,224,226,228,229,230,231,232,233,234,235,236,236,236,236,236,236,236,236,236,236,236,236,236,236,236,237,238,239,240,241,242,243,244,245,246,247,248,249,250,251,251,251,251,251,251,252,253,254,255,256,257,258,260,262,264,266,268,270,272,274,276,278,280,282,283,284,285,286,287,288,289,290,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291,291]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row22_ok : gridRow 133 22 = values22 := by
  change List.zipWith (· + ·) (gridRow 133 21) (edge 21 133) = values22
  rw [row21_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask22_ok : rowMask 133 22 = 7952011568311611681641486149659133469511529519591331233444098503577182987692957673455615 := by
  change seen (gridRow 133 22) (rowMask 133 21) = 7952011568311611681641486149659133469511529519591331233444098503577182987692957673455615
  rw [row22_ok, mask21_ok]
  decide +kernel

def values23 : List ℕ := [0,5,14,24,34,44,54,65,75,86,97,107,117,127,138,148,158,168,177,185,193,200,206,211,215,219,223,226,229,232,235,238,240,242,243,244,245,246,247,248,249,250,250,250,250,250,250,250,250,250,250,250,250,250,250,251,252,253,254,255,256,257,258,259,260,261,262,263,264,265,266,266,266,266,266,267,268,269,270,271,272,273,275,277,279,281,283,285,287,289,291,293,295,297,299,300,301,302,303,304,305,306,307,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308,308]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row23_ok : gridRow 133 23 = values23 := by
  change List.zipWith (· + ·) (gridRow 133 22) (edge 22 133) = values23
  rw [row22_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask23_ok : rowMask 133 23 = 1042286060281739566336112872608121942115815197191874967429984879060868528562891348175174500351 := by
  change seen (gridRow 133 23) (rowMask 133 22) = 1042286060281739566336112872608121942115815197191874967429984879060868528562891348175174500351
  rw [row23_ok, mask22_ok]
  decide +kernel

def values24 : List ℕ := [0,5,14,24,34,44,54,65,76,87,98,109,119,129,140,151,161,171,181,190,198,206,213,219,224,229,233,237,240,243,246,249,252,254,256,257,258,259,260,261,262,263,264,264,264,264,264,264,264,264,264,264,264,264,264,265,266,267,268,269,270,271,272,273,274,275,276,277,278,279,280,281,281,281,281,282,283,284,285,286,287,288,290,292,294,296,298,300,302,304,306,308,310,312,314,316,317,318,319,320,321,322,323,324,325,325,325,325,325,325,325,325,325,325,325,325,325,325,325,325,325,325,325,325,325,325,325,325,325,325,325,325,325,325]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row24_ok : gridRow 133 24 = values24 := by
  change List.zipWith (· + ·) (gridRow 133 23) (edge 23 133) = values24
  rw [row23_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask24_ok : rowMask 133 24 = 136614518493248168438806986438491759197004129526333435730982978068266159775795294788016472110137343 := by
  change seen (gridRow 133 24) (rowMask 133 23) = 136614518493248168438806986438491759197004129526333435730982978068266159775795294788016472110137343
  rw [row24_ok, mask23_ok]
  decide +kernel

def values25 : List ℕ := [0,5,14,25,35,45,55,66,77,89,100,111,122,132,143,154,165,175,185,195,204,212,220,227,233,239,244,248,252,255,258,261,264,267,269,271,272,273,274,275,276,277,278,279,279,279,279,279,279,279,279,279,279,279,279,280,281,282,283,284,285,286,287,288,289,290,291,292,293,294,295,296,297,297,297,298,299,300,301,302,303,304,306,308,310,312,314,316,318,320,322,324,326,328,330,332,334,335,336,337,338,339,340,341,342,343,343,343,343,343,343,343,343,343,343,343,343,343,343,343,343,343,343,343,343,343,343,343,343,343,343,343,343,343]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row25_ok : gridRow 133 25 = values25 := by
  change List.zipWith (· + ·) (gridRow 133 24) (edge 24 133) = values25
  rw [row24_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask25_ok : rowMask 133 25 = 35812676247242242177145784178529227363363312961591247683921256175042731832363407591209376611738390102015 := by
  change seen (gridRow 133 25) (rowMask 133 24) = 35812676247242242177145784178529227363363312961591247683921256175042731832363407591209376611738390102015
  rw [row25_ok, mask24_ok]
  decide +kernel

def values26 : List ℕ := [0,5,14,25,36,46,56,67,78,90,102,113,124,135,146,157,168,179,189,199,209,218,226,234,241,248,254,259,263,267,270,273,276,279,282,284,286,287,288,289,290,291,292,293,294,294,294,294,294,294,294,294,294,294,294,295,296,297,298,299,300,301,302,303,304,305,306,307,308,309,310,311,312,313,313,314,315,316,317,318,319,320,322,324,326,328,330,332,334,336,338,340,342,344,346,348,350,352,353,354,355,356,357,358,359,360,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361,361]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row26_ok : gridRow 133 26 = values26 := by
  change List.zipWith (· + ·) (gridRow 133 25) (edge 25 133) = values26
  rw [row25_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask26_ok : rowMask 133 26 = 9388078202157070333285704447696365777941512313003376032853853778750401893463073119589990822507548534902882303 := by
  change seen (gridRow 133 26) (rowMask 133 25) = 9388078202157070333285704447696365777941512313003376032853853778750401893463073119589990822507548534902882303
  rw [row26_ok, mask25_ok]
  decide +kernel

def values27 : List ℕ := [0,5,14,25,36,47,57,68,79,91,103,115,126,137,149,160,171,182,193,203,213,223,232,240,248,256,263,269,274,278,282,285,288,291,294,297,299,301,302,303,304,305,306,307,308,309,309,309,309,309,309,309,309,309,309,310,311,312,313,314,315,316,317,318,319,320,321,322,323,324,325,326,327,328,329,330,331,332,333,334,335,336,338,340,342,344,346,348,350,352,354,356,358,360,362,364,366,368,370,371,372,373,374,375,376,377,378,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379,379]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row27_ok : gridRow 133 27 = values27 := by
  change List.zipWith (· + ·) (gridRow 133 26) (edge 26 133) = values27
  rw [row26_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask27_ok : rowMask 133 27 = 2461028372226263045448847706736916110492699803779957006756440644976745353959983839861798554175418803133581178699775 := by
  change seen (gridRow 133 27) (rowMask 133 26) = 2461028372226263045448847706736916110492699803779957006756440644976745353959983839861798554175418803133581178699775
  rw [row27_ok, mask26_ok]
  decide +kernel

def values28 : List ℕ := [0,5,15,26,37,48,59,70,81,93,105,117,129,140,152,164,175,186,197,208,218,228,238,247,255,264,272,279,285,290,294,298,301,304,307,310,313,315,317,318,319,320,321,322,323,324,325,325,325,325,325,325,325,325,325,326,327,328,329,330,331,332,333,334,335,336,337,338,339,340,341,342,343,344,345,347,348,349,350,351,352,353,355,357,359,361,363,365,367,369,371,373,375,377,379,381,383,385,387,389,390,391,392,393,394,395,396,397,398,398,398,398,398,398,398,398,398,398,398,398,398,398,398,398,398,398,398,398,398,398,398,398,398,398]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row28_ok : gridRow 133 28 = values28 := by
  change List.zipWith (· + ·) (gridRow 133 27) (edge 27 133) = values28
  rw [row27_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask28_ok : rowMask 133 28 = 1290285183786393637489747888959371626395632134471409961583219030267145824063165563013666910090511680953356894727330332671 := by
  change seen (gridRow 133 28) (rowMask 133 27) = 1290285183786393637489747888959371626395632134471409961583219030267145824063165563013666910090511680953356894727330332671
  rw [row28_ok, mask27_ok]
  decide +kernel

def values29 : List ℕ := [0,5,15,27,38,49,60,72,83,95,107,119,131,143,155,167,179,190,201,212,223,233,243,253,262,271,280,288,295,301,306,310,314,317,320,323,326,329,331,333,334,335,336,337,338,339,340,341,341,341,341,341,341,341,341,342,343,344,345,346,347,348,349,350,351,352,353,354,355,356,357,358,359,360,361,363,365,366,367,368,369,370,372,374,376,378,380,382,384,386,388,390,392,394,396,398,400,402,404,406,408,409,410,411,412,413,414,415,416,417,417,417,417,417,417,417,417,417,417,417,417,417,417,417,417,417,417,417,417,417,417,417,417,417]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row29_ok : gridRow 133 29 = values29 := by
  change List.zipWith (· + ·) (gridRow 133 28) (edge 28 133) = values29
  rw [row28_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask29_ok : rowMask 133 29 = 676481038437000747412224941206731031259713180517746585938542738940701349806428946701309396957534188183673579622802565455937535 := by
  change seen (gridRow 133 29) (rowMask 133 28) = 676481038437000747412224941206731031259713180517746585938542738940701349806428946701309396957534188183673579622802565455937535
  rw [row29_ok, mask28_ok]
  decide +kernel

def values30 : List ℕ := [0,5,15,27,39,50,61,73,85,97,109,121,133,145,158,170,182,194,205,216,227,238,248,258,268,278,287,296,304,311,317,322,326,330,333,336,339,342,345,347,349,350,351,352,353,354,355,356,357,357,357,357,357,357,357,358,359,360,361,362,363,364,365,366,367,368,369,370,371,372,373,374,375,376,377,379,381,383,384,385,386,387,389,391,393,395,397,399,401,403,405,407,409,411,413,415,417,419,421,423,425,427,428,429,430,431,432,433,434,435,436,436,436,436,436,436,436,436,436,436,436,436,436,436,436,436,436,436,436,436,436,436,436,436]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row30_ok : gridRow 133 30 = values30 := by
  change List.zipWith (· + ·) (gridRow 133 29) (edge 29 133) = values30
  rw [row29_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask30_ok : rowMask 133 30 = 354670890680058247859260589975394598917092503987288322048546695513742429287313019608136101112071684454441853713279911437762578874367 := by
  change seen (gridRow 133 30) (rowMask 133 29) = 354670890680058247859260589975394598917092503987288322048546695513742429287313019608136101112071684454441853713279911437762578874367
  rw [row30_ok, mask29_ok]
  decide +kernel

def values31 : List ℕ := [0,5,15,27,39,51,62,74,86,99,111,123,135,147,160,173,185,197,209,220,231,242,253,263,273,284,294,303,312,320,327,333,338,342,346,349,352,355,358,361,363,365,366,367,368,369,370,371,372,373,373,373,373,373,373,374,375,376,377,378,379,380,381,382,383,384,385,386,387,388,389,390,391,392,393,395,397,399,401,402,403,404,406,408,410,412,414,416,418,420,422,424,426,428,430,432,434,436,438,440,442,444,446,447,448,449,450,451,452,453,454,455,455,455,455,455,455,455,455,455,455,455,455,455,455,455,455,455,455,455,455,455,455,455]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row31_ok : gridRow 133 31 = values31 := by
  change List.zipWith (· + ·) (gridRow 133 30) (edge 30 133) = values31
  rw [row30_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask31_ok : rowMask 133 31 = 185949691932866378653636016197019683477044594730487419790188449897508990766186768424310460179845839299250410599628098207881666952884649983 := by
  change seen (gridRow 133 31) (rowMask 133 30) = 185949691932866378653636016197019683477044594730487419790188449897508990766186768424310460179845839299250410599628098207881666952884649983
  rw [row31_ok, mask30_ok]
  decide +kernel

def values32 : List ℕ := [0,5,15,27,39,51,63,75,87,100,113,125,137,149,162,175,188,200,212,224,235,246,257,268,278,289,300,310,319,328,336,343,349,354,358,362,365,368,371,374,377,379,381,382,383,384,385,386,387,388,389,389,389,389,389,390,391,392,393,394,395,396,397,398,399,400,401,402,403,404,405,406,407,408,409,411,413,415,417,419,420,421,423,425,427,429,431,433,435,437,439,441,443,445,447,449,451,453,455,457,459,461,463,465,466,467,468,469,470,471,472,473,474,474,474,474,474,474,474,474,474,474,474,474,474,474,474,474,474,474,474,474,474,474]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row32_ok : gridRow 133 32 = values32 := by
  change List.zipWith (· + ·) (gridRow 133 31) (edge 31 133) = values32
  rw [row31_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask32_ok : rowMask 133 32 = 97491192084098647931557519659903055810812756482057788346958322019865193750822528443644882546771015394525399272457816353213863403393987370811391 := by
  change seen (gridRow 133 32) (rowMask 133 31) = 97491192084098647931557519659903055810812756482057788346958322019865193750822528443644882546771015394525399272457816353213863403393987370811391
  rw [row32_ok, mask31_ok]
  decide +kernel

def values33 : List ℕ := [0,5,15,27,39,51,63,76,88,101,114,127,139,151,164,177,190,203,215,227,239,250,261,272,283,294,305,316,326,335,344,352,359,365,370,374,378,381,384,387,390,393,395,397,398,399,400,401,402,403,404,405,405,405,405,406,407,408,409,410,411,412,413,414,415,416,417,418,419,420,421,422,423,424,425,427,429,431,433,435,437,438,440,442,444,446,448,450,452,454,456,458,460,462,464,466,468,470,472,474,476,478,480,482,484,485,486,487,488,489,490,491,492,493,493,493,493,493,493,493,493,493,493,493,493,493,493,493,493,493,493,493,493,493]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row33_ok : gridRow 133 33 = values33 := by
  change List.zipWith (· + ·) (gridRow 133 32) (edge 32 133) = values33
  rw [row32_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask33_ok : rowMask 133 33 = 51113462115387911926740428867451253324939398470465113736850084735151082701231241792661688180681482119164932533758363620193790016038626850667963088895 := by
  change seen (gridRow 133 33) (rowMask 133 32) = 51113462115387911926740428867451253324939398470465113736850084735151082701231241792661688180681482119164932533758363620193790016038626850667963088895
  rw [row33_ok, mask32_ok]
  decide +kernel

def values34 : List ℕ := [0,5,15,27,39,51,63,76,89,102,115,128,141,153,166,179,192,205,218,230,242,254,265,276,287,299,310,321,332,342,351,360,368,375,381,386,390,394,397,400,403,406,409,411,413,414,415,416,417,418,419,420,421,421,421,422,423,424,425,426,427,428,429,430,431,432,433,434,435,436,437,438,439,440,441,443,445,447,449,451,453,455,457,459,461,463,465,467,469,471,473,475,477,479,481,483,485,487,489,491,493,495,497,499,501,503,504,505,506,507,508,509,510,511,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512,512]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row34_ok : gridRow 133 34 = values34 := by
  change List.zipWith (· + ·) (gridRow 133 33) (edge 33 133) = values34
  rw [row33_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask34_ok : rowMask 133 34 = 26798174825552497568246885970058282703225827345283213550865657225622890847263125296991011172873132897292744148259104945704161779928859594283005031951106047 := by
  change seen (gridRow 133 34) (rowMask 133 33) = 26798174825552497568246885970058282703225827345283213550865657225622890847263125296991011172873132897292744148259104945704161779928859594283005031951106047
  rw [row34_ok, mask33_ok]
  decide +kernel

def values35 : List ℕ := [0,5,15,27,39,51,63,76,89,103,116,129,142,155,168,181,194,207,220,233,245,257,269,280,291,303,315,326,337,348,358,367,376,384,391,397,402,406,410,413,416,419,422,425,427,429,430,431,432,433,434,435,436,437,437,438,439,440,441,442,443,444,445,446,447,448,449,450,451,452,453,454,455,456,457,459,461,463,465,467,469,471,474,476,478,480,482,484,486,488,490,492,494,496,498,500,502,504,506,508,510,512,514,516,518,520,522,523,524,525,526,527,528,529,530,531,531,531,531,531,531,531,531,531,531,531,531,531,531,531,531,531,531,531]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row35_ok : gridRow 133 35 = values35 := by
  change List.zipWith (· + ·) (gridRow 133 34) (edge 34 133) = values35
  rw [row34_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask35_ok : rowMask 133 35 = 14049961482939267845061023351469916921908862567203845466156253695507374196529889435708823265803309100455818244002469613773343571275341938967448142191581487693823 := by
  change seen (gridRow 133 35) (rowMask 133 34) = 14049961482939267845061023351469916921908862567203845466156253695507374196529889435708823265803309100455818244002469613773343571275341938967448142191581487693823
  rw [row35_ok, mask34_ok]
  decide +kernel

def values36 : List ℕ := [0,5,15,27,39,51,63,76,89,103,117,130,143,156,170,183,196,209,222,235,248,260,272,284,295,307,319,331,342,353,364,374,383,392,400,407,413,418,422,426,429,432,435,438,441,443,445,446,447,448,449,450,451,452,453,454,455,456,457,458,459,460,461,462,463,464,465,466,467,468,469,470,471,472,473,475,477,479,481,483,485,487,490,493,495,497,499,501,503,505,507,509,511,513,515,517,519,521,523,525,527,529,531,533,535,537,539,541,542,543,544,545,546,547,548,549,550,550,550,550,550,550,550,550,550,550,550,550,550,550,550,550,550,550]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row36_ok : gridRow 133 36 = values36 := by
  change List.zipWith (· + ·) (gridRow 133 35) (edge 35 133) = values36
  rw [row35_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask36_ok : rowMask 133 36 = 7366226205967262859951353810895459803153753737634169731760129937510170202750262672468907532381485321659780035511566788865998754296806474497365451573339875020019597311 := by
  change seen (gridRow 133 36) (rowMask 133 35) = 7366226205967262859951353810895459803153753737634169731760129937510170202750262672468907532381485321659780035511566788865998754296806474497365451573339875020019597311
  rw [row36_ok, mask35_ok]
  decide +kernel

def values37 : List ℕ := [0,6,16,28,40,52,64,77,90,104,118,132,145,158,172,186,199,212,225,238,251,264,276,288,300,312,324,336,348,359,370,381,391,400,409,417,424,430,435,439,443,446,449,452,455,458,460,462,463,464,465,466,467,468,469,471,472,473,474,475,476,477,478,479,480,481,482,483,484,485,486,487,488,489,490,492,494,496,498,500,502,504,507,510,513,515,517,519,521,523,525,527,529,531,533,535,537,539,541,543,545,547,549,551,553,555,557,559,561,562,563,564,565,566,567,568,569,570,570,570,570,570,570,570,570,570,570,570,570,570,570,570,570,570]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row37_ok : gridRow 133 37 = values37 := by
  change List.zipWith (· + ·) (gridRow 133 36) (edge 36 133) = values37
  rw [row36_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask37_ok : rowMask 133 37 = 7724048005354173608326257128181037561298876060835466168959630097206671573454570010143702922865720621515266815866192186808107805919859337287163362642866733799382629037899775 := by
  change seen (gridRow 133 37) (rowMask 133 36) = 7724048005354173608326257128181037561298876060835466168959630097206671573454570010143702922865720621515266815866192186808107805919859337287163362642866733799382629037899775
  rw [row37_ok, mask36_ok]
  decide +kernel

def values38 : List ℕ := [0,6,17,29,41,53,65,78,91,105,119,133,147,160,174,188,202,215,228,241,254,267,280,292,304,317,329,341,353,365,376,387,398,408,417,426,434,441,447,452,456,460,463,466,469,472,475,477,479,480,481,482,483,484,485,487,489,490,491,492,493,494,495,496,497,498,499,500,501,502,503,504,505,506,507,509,511,513,515,517,519,521,524,527,530,533,535,537,539,541,543,545,547,549,551,553,555,557,559,561,563,565,567,569,571,573,575,577,579,581,582,583,584,585,586,587,588,589,590,590,590,590,590,590,590,590,590,590,590,590,590,590,590,590]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row38_ok : gridRow 133 38 = values38 := by
  change List.zipWith (· + ·) (gridRow 133 37) (edge 37 133) = values38
  rw [row37_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask38_ok : rowMask 133 38 = 8099251361262253151369301084345914209396433011492191415562021398328670703814042138467021532992584057698261287255013688090028056854518558786416094760493522160722450016604562391039 := by
  change seen (gridRow 133 38) (rowMask 133 37) = 8099251361262253151369301084345914209396433011492191415562021398328670703814042138467021532992584057698261287255013688090028056854518558786416094760493522160722450016604562391039
  rw [row38_ok, mask37_ok]
  decide +kernel

def values39 : List ℕ := [0,6,17,30,42,54,66,79,92,106,120,134,148,162,176,190,204,218,231,244,257,270,283,296,308,321,334,346,358,370,382,393,404,415,425,434,443,451,458,464,469,473,477,480,483,486,489,492,494,496,497,498,499,500,501,503,505,507,508,509,510,511,512,513,514,515,516,517,518,519,520,521,522,523,524,526,528,530,532,534,536,538,541,544,547,550,553,555,557,559,561,563,565,567,569,571,573,575,577,579,581,583,585,587,589,591,593,595,597,599,601,602,603,604,605,606,607,608,609,610,610,610,610,610,610,610,610,610,610,610,610,610,610,610]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row39_ok : gridRow 133 39 = values39 := by
  change List.zipWith (· + ·) (gridRow 133 38) (edge 38 133) = values39
  rw [row38_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask39_ok : rowMask 133 39 = 8492680595386928360446617122783466780925825710652287320277266392079242678616032444927106100914694630588756794995830120316969323015776835581926476366734860053450496936466453482663051263 := by
  change seen (gridRow 133 39) (rowMask 133 38) = 8492680595386928360446617122783466780925825710652287320277266392079242678616032444927106100914694630588756794995830120316969323015776835581926476366734860053450496936466453482663051263
  rw [row39_ok, mask38_ok]
  decide +kernel

def values40 : List ℕ := [0,6,17,30,43,55,67,80,93,107,121,135,149,163,178,192,206,220,234,247,260,273,286,299,312,325,338,351,363,375,387,399,410,421,432,442,451,460,468,475,481,486,490,494,497,500,503,506,509,511,513,514,515,516,517,519,521,523,525,526,527,528,529,530,531,532,533,534,535,536,537,538,539,540,541,543,545,547,549,551,553,555,558,561,564,567,570,573,575,577,579,581,583,585,587,589,591,593,595,597,599,601,603,605,607,609,611,613,615,617,619,621,622,623,624,625,626,627,628,629,630,630,630,630,630,630,630,630,630,630,630,630,630,630]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row40_ok : gridRow 133 40 = values40 := by
  change List.zipWith (· + ·) (gridRow 133 39) (edge 39 133) = values40
  rw [row39_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask40_ok : rowMask 133 40 = 8905221047988443792483362413284635321212027555348711135214596855647021684843594601298818183015655606003713554986622834420711538772951968800502202576954949097261268470498810088689561027739647 := by
  change seen (gridRow 133 40) (rowMask 133 39) = 8905221047988443792483362413284635321212027555348711135214596855647021684843594601298818183015655606003713554986622834420711538772951968800502202576954949097261268470498810088689561027739647
  rw [row40_ok, mask39_ok]
  decide +kernel

def values41 : List ℕ := [0,6,17,30,43,56,68,81,94,108,122,136,150,164,179,194,208,222,236,250,263,276,289,302,315,329,342,355,368,380,392,404,416,427,438,449,459,468,477,485,492,498,503,507,511,514,517,520,523,526,528,530,531,532,533,535,537,539,541,543,544,545,546,547,548,549,550,551,552,553,554,555,556,557,558,560,562,564,566,568,570,572,575,578,581,584,587,590,593,595,597,599,601,603,605,607,609,611,613,615,617,619,621,623,625,627,629,631,633,635,637,639,641,642,643,644,645,646,647,648,649,650,650,650,650,650,650,650,650,650,650,650,650,650]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row41_ok : gridRow 133 41 = values41 := by
  change List.zipWith (· + ·) (gridRow 133 40) (edge 40 133) = values41
  rw [row40_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask41_ok : rowMask 133 41 = 9337801065615530438147049684022441835608601787284893855268158308216250235946551681592515381150393250962648089408719352915843872334851009645664107029647756876560454819356454155880739932146388434943 := by
  change seen (gridRow 133 41) (rowMask 133 40) = 9337801065615530438147049684022441835608601787284893855268158308216250235946551681592515381150393250962648089408719352915843872334851009645664107029647756876560454819356454155880739932146388434943
  rw [row41_ok, mask40_ok]
  decide +kernel

def values42 : List ℕ := [0,6,17,30,43,56,69,82,95,109,123,137,151,165,180,195,210,224,238,252,266,279,292,305,318,332,346,359,372,385,397,409,421,433,444,455,466,476,485,494,502,509,515,520,524,528,531,534,537,540,543,545,547,548,549,551,553,555,557,559,561,562,563,564,565,566,567,568,569,570,571,572,573,574,575,577,579,581,583,585,587,589,592,595,598,601,604,607,610,613,615,617,619,621,623,625,627,629,631,633,635,637,639,641,643,645,647,649,651,653,655,657,659,661,662,663,664,665,666,667,668,669,670,670,670,670,670,670,670,670,670,670,670,670]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row42_ok : gridRow 133 42 = values42 := by
  change List.zipWith (· + ·) (gridRow 133 41) (edge 41 133) = values42
  rw [row41_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask42_ok : rowMask 133 42 = 9791394090178870444710480765268899145172348148675502001847662135598929872687290097538481454725901926710367941104458486161952139454228318047937517923746720731381484903213228636224618900508016273031954431 := by
  change seen (gridRow 133 42) (rowMask 133 41) = 9791394090178870444710480765268899145172348148675502001847662135598929872687290097538481454725901926710367941104458486161952139454228318047937517923746720731381484903213228636224618900508016273031954431
  rw [row42_ok, mask41_ok]
  decide +kernel

def values43 : List ℕ := [0,6,17,30,43,56,69,83,96,110,124,138,152,166,181,196,211,226,240,254,268,282,295,308,321,335,349,363,376,389,402,414,426,438,450,461,472,483,493,502,511,519,526,532,537,541,545,548,551,554,557,560,562,564,565,567,569,571,573,575,577,579,580,581,582,583,584,585,586,587,588,589,590,591,592,594,596,598,600,602,604,606,609,612,615,618,621,624,627,630,633,635,637,639,641,643,645,647,649,651,653,655,657,659,661,663,665,667,669,671,673,675,677,679,681,682,683,684,685,686,687,688,689,690,690,690,690,690,690,690,690,690,690,690]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row43_ok : gridRow 133 43 = values43 := by
  change List.zipWith (· + ·) (gridRow 133 42) (edge 42 133) = values43
  rw [row42_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask43_ok : rowMask 133 43 = 10267020849503399255432737083331461234653893677660462481758751874801317576809188006350056728603929857931240573229370230775651846768522177752269793284566150103889048871750308974157797303828431421018086370705407 := by
  change seen (gridRow 133 43) (rowMask 133 42) = 10267020849503399255432737083331461234653893677660462481758751874801317576809188006350056728603929857931240573229370230775651846768522177752269793284566150103889048871750308974157797303828431421018086370705407
  rw [row43_ok, mask42_ok]
  decide +kernel

def values44 : List ℕ := [0,6,17,31,44,57,70,84,98,112,126,140,154,168,183,198,213,228,243,257,271,285,299,312,325,339,353,367,381,394,407,420,432,444,456,468,479,490,501,511,520,529,537,544,550,555,559,563,566,569,572,575,578,580,582,584,586,588,590,592,594,596,598,599,600,601,602,603,604,605,606,607,608,609,610,612,614,616,618,620,622,624,627,630,633,636,639,642,645,648,651,654,656,658,660,662,664,666,668,670,672,674,676,678,680,682,684,686,688,690,692,694,696,698,700,702,703,704,705,706,707,708,709,710,711,711,711,711,711,711,711,711,711,711]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row44_ok : gridRow 133 44 = values44 := by
  change List.zipWith (· + ·) (gridRow 133 43) (edge 43 133) = values44
  rw [row43_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask44_ok : rowMask 133 44 = 21531493048238986441501905099887929377991672449985418558615664282706842532436771318848163641177469586679782196413523978225955587015365454028673815205193821413931505920526961120991011907522238969816650236845562527743 := by
  change seen (gridRow 133 44) (rowMask 133 43) = 21531493048238986441501905099887929377991672449985418558615664282706842532436771318848163641177469586679782196413523978225955587015365454028673815205193821413931505920526961120991011907522238969816650236845562527743
  rw [row44_ok, mask43_ok]
  decide +kernel

def values45 : List ℕ := [0,6,17,31,45,58,71,85,99,114,128,142,156,170,185,200,215,230,245,260,274,288,302,316,329,343,357,371,385,399,412,425,438,450,462,474,486,497,508,519,529,538,547,555,562,568,573,577,581,584,587,590,593,596,598,601,603,605,607,609,611,613,615,617,618,619,620,621,622,623,624,625,626,627,628,630,632,634,636,638,640,642,645,648,651,654,657,660,663,666,669,672,675,677,679,681,683,685,687,689,691,693,695,697,699,701,703,705,707,709,711,713,715,717,719,721,723,724,725,726,727,728,729,730,731,732,732,732,732,732,732,732,732,732]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row45_ok : gridRow 133 45 = values45 := by
  change List.zipWith (· + ·) (gridRow 133 44) (edge 44 133) = values45
  rw [row44_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask45_ok : rowMask 133 45 = 45154813709100486932971798123442497918535808463287836567092650328618339670434092005326627677240393776743379552802577917527825189198349773003338557707763622031175223627717101333779773350008642545147816552869869448509521919 := by
  change seen (gridRow 133 45) (rowMask 133 44) = 45154813709100486932971798123442497918535808463287836567092650328618339670434092005326627677240393776743379552802577917527825189198349773003338557707763622031175223627717101333779773350008642545147816552869869448509521919
  rw [row45_ok, mask44_ok]
  decide +kernel

def values46 : List ℕ := [0,6,17,31,45,59,72,86,100,115,130,144,158,172,187,202,217,232,247,262,277,291,305,319,333,347,361,375,389,403,417,430,443,456,468,480,492,504,515,526,537,547,556,565,573,580,586,591,595,599,602,605,608,611,614,617,620,622,624,626,628,630,632,634,636,637,638,639,640,641,642,643,644,645,646,648,650,652,654,656,658,660,663,666,669,672,675,678,681,684,687,690,693,696,698,700,702,704,706,708,710,712,714,716,718,720,722,724,726,728,730,732,734,736,738,740,742,744,745,746,747,748,749,750,751,752,753,753,753,753,753,753,753,753]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row46_ok : gridRow 133 46 = values46 := by
  change List.zipWith (· + ·) (gridRow 133 45) (edge 45 133) = values46
  rw [row45_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask46_ok : rowMask 133 46 = 94696507879667504372455711569240166653592703373722913444248044646526386173916760908708518561041932333374514083361777864486379532966511634946853511839527671515261035554745255371619843346261040404575289140507923025659027435552767 := by
  change seen (gridRow 133 46) (rowMask 133 45) = 94696507879667504372455711569240166653592703373722913444248044646526386173916760908708518561041932333374514083361777864486379532966511634946853511839527671515261035554745255371619843346261040404575289140507923025659027435552767
  rw [row46_ok, mask45_ok]
  decide +kernel

def values47 : List ℕ := [0,6,17,31,45,59,73,87,101,116,131,146,160,174,189,204,219,234,249,264,279,294,308,322,336,351,365,379,393,407,421,435,448,461,474,486,498,510,522,533,544,555,565,574,583,591,598,604,609,613,617,620,623,626,629,633,636,639,641,643,645,647,649,651,653,655,656,657,658,659,660,661,662,663,664,666,668,670,672,674,676,678,681,684,687,690,693,696,699,702,705,708,711,714,717,719,721,723,725,727,729,731,733,735,737,739,741,743,745,747,749,751,753,755,757,759,761,763,765,766,767,768,769,770,771,772,773,774,774,774,774,774,774,774]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row47_ok : gridRow 133 47 = values47 := by
  change List.zipWith (· + ·) (gridRow 133 46) (edge 46 133) = values47
  rw [row46_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask47_ok : rowMask 133 47 = 198592970892860466129704240428855153977915245065609755894120874106274750526918805432094011346691954375756540246567571320338848339708197576348274538048202178353318939976877753453157830774735640141185263489684830778586689522940900278271 := by
  change seen (gridRow 133 47) (rowMask 133 46) = 198592970892860466129704240428855153977915245065609755894120874106274750526918805432094011346691954375756540246567571320338848339708197576348274538048202178353318939976877753453157830774735640141185263489684830778586689522940900278271
  rw [row47_ok, mask46_ok]
  decide +kernel

def values48 : List ℕ := [0,6,17,31,45,59,73,88,102,117,132,147,162,176,191,206,221,236,251,266,281,296,311,325,339,354,369,383,397,411,425,439,453,466,479,492,504,516,528,540,551,562,573,583,592,601,609,616,622,627,631,635,638,641,644,648,652,655,658,660,662,664,666,668,670,672,674,675,676,677,678,679,680,681,682,684,686,688,690,692,694,696,699,702,705,708,711,714,717,720,723,726,729,732,735,738,740,742,744,746,748,750,752,754,756,758,760,762,764,766,768,770,772,774,776,778,780,782,784,786,787,788,789,790,791,792,793,794,795,795,795,795,795,795]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row48_ok : gridRow 133 48 = values48 := by
  change List.zipWith (· + ·) (gridRow 133 47) (edge 47 133) = values48
  rw [row47_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask48_ok : rowMask 133 48 = 416479646093904112264841507223854443875092912019833630792867898062921085339675536166449278957861954868770478846680962946843404748824255352045704740227665281651062501356617875582428511179431458630973692347306240327333622586223373316920442879 := by
  change seen (gridRow 133 48) (rowMask 133 47) = 416479646093904112264841507223854443875092912019833630792867898062921085339675536166449278957861954868770478846680962946843404748824255352045704740227665281651062501356617875582428511179431458630973692347306240327333622586223373316920442879
  rw [row48_ok, mask47_ok]
  decide +kernel

def values49 : List ℕ := [0,6,17,31,45,59,73,88,103,118,133,148,163,178,193,208,223,238,253,268,283,298,313,328,342,357,372,387,401,415,429,443,457,471,484,497,510,522,534,546,558,569,580,591,601,610,619,627,634,640,645,649,653,656,659,663,667,671,674,677,679,681,683,685,687,689,691,693,694,695,696,697,698,699,700,702,704,706,708,710,712,714,717,720,723,726,729,732,735,738,741,744,747,750,753,756,759,761,763,765,767,769,771,773,775,777,779,781,783,785,787,789,791,793,795,797,799,801,803,805,807,808,809,810,811,812,813,814,815,816,816,816,816,816]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row49_ok : gridRow 133 49 = values49 := by
  change List.zipWith (· + ·) (gridRow 133 48) (edge 48 133) = values49
  rw [row48_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask49_ok : rowMask 133 49 = 873421122765123196844436896557520794681538850628218138484524498158969769161050952669250955187496988501181112998173630317186157207954560268582742199146024911547075939888013637242182289708627096863925178460272625901666451632932999607144757168439295 := by
  change seen (gridRow 133 49) (rowMask 133 48) = 873421122765123196844436896557520794681538850628218138484524498158969769161050952669250955187496988501181112998173630317186157207954560268582742199146024911547075939888013637242182289708627096863925178460272625901666451632932999607144757168439295
  rw [row49_ok, mask48_ok]
  decide +kernel

def values50 : List ℕ := [0,6,17,31,45,59,73,88,103,119,134,149,164,179,195,210,225,240,255,270,285,300,315,330,345,360,375,390,405,419,433,447,461,475,489,502,515,528,540,552,564,576,587,598,609,619,628,637,645,652,658,663,667,671,674,678,682,686,690,693,696,698,700,702,704,706,708,710,712,713,714,715,716,717,718,720,722,724,726,728,730,732,735,738,741,744,747,750,753,756,759,762,765,768,771,774,777,780,782,784,786,788,790,792,794,796,798,800,802,804,806,808,810,812,814,816,818,820,822,824,826,828,829,830,831,832,833,834,835,836,837,837,837,837]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row50_ok : gridRow 133 50 = values50 := by
  change List.zipWith (· + ·) (gridRow 133 49) (edge 49 133) = values50
  rw [row49_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask50_ok : rowMask 133 50 = 1831696854449123642508704526489397849607978563672668925559097520363079769854325773602349098987420667390624117362901604197252196460433488187710436395037002735264154519876001861394452899639625381241768300284789571440790956639154166874770567210495496945663 := by
  change seen (gridRow 133 50) (rowMask 133 49) = 1831696854449123642508704526489397849607978563672668925559097520363079769854325773602349098987420667390624117362901604197252196460433488187710436395037002735264154519876001861394452899639625381241768300284789571440790956639154166874770567210495496945663
  rw [row50_ok, mask49_ok]
  decide +kernel

def values51 : List ℕ := [0,6,17,31,45,59,73,88,103,119,135,150,165,180,196,212,227,242,257,272,287,302,317,332,347,363,378,393,408,423,437,451,465,479,493,507,520,533,546,558,570,582,594,605,616,627,637,646,655,663,670,676,681,685,689,693,697,701,705,709,712,715,717,719,721,723,725,727,729,731,732,733,734,735,736,738,740,742,744,746,748,750,753,756,759,762,765,768,771,774,777,780,783,786,789,792,795,798,801,803,805,807,809,811,813,815,817,819,821,823,825,827,829,831,833,835,837,839,841,843,845,847,849,850,851,852,853,854,855,856,857,858,858,858]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row51_ok : gridRow 133 51 = values51 := by
  change List.zipWith (· + ·) (gridRow 133 50) (edge 50 133) = values51
  rw [row50_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask51_ok : rowMask 133 51 = 3841346721701688545134414715136293679101071460763264982574112483024473465509539004761713617639667227459582148975843825045475838311391010619833317106724640360264692179666997055627099687385039647521936874478847019326197636297715439369758844566625052410593148927 := by
  change seen (gridRow 133 51) (rowMask 133 50) = 3841346721701688545134414715136293679101071460763264982574112483024473465509539004761713617639667227459582148975843825045475838311391010619833317106724640360264692179666997055627099687385039647521936874478847019326197636297715439369758844566625052410593148927
  rw [row51_ok, mask50_ok]
  decide +kernel

def values52 : List ℕ := [0,6,17,31,45,59,73,88,103,119,135,151,166,181,197,213,229,244,259,274,289,304,319,334,349,365,381,396,411,426,441,455,469,483,497,511,525,538,551,564,576,588,600,612,623,634,645,655,664,673,681,688,694,699,703,708,712,716,720,724,728,731,734,736,738,740,742,744,746,748,750,751,752,753,754,756,758,760,762,764,766,768,771,774,777,780,783,786,789,792,795,798,801,804,807,810,813,816,819,822,824,826,828,830,832,834,836,838,840,842,844,846,848,850,852,854,856,858,860,862,864,866,868,870,871,872,873,874,875,876,877,878,879,879]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row52_ok : gridRow 133 52 = values52 := by
  change List.zipWith (· + ·) (gridRow 133 51) (edge 51 133) = values52
  rw [row51_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask52_ok : rowMask 133 52 = 8055887960110139535805728088677508561714170216082602684735265141999740577140260742914037236660263405401317622888988829381769745266410280703404680637001792980809819733973002209202483363598910666879924960187062984273974025357026529105168500400586861912980243460653055 := by
  change seen (gridRow 133 52) (rowMask 133 51) = 8055887960110139535805728088677508561714170216082602684735265141999740577140260742914037236660263405401317622888988829381769745266410280703404680637001792980809819733973002209202483363598910666879924960187062984273974025357026529105168500400586861912980243460653055
  rw [row52_ok, mask51_ok]
  decide +kernel

def values53 : List ℕ := [0,6,18,32,46,60,74,89,104,120,136,152,168,183,199,215,231,247,262,277,292,307,322,337,352,368,384,400,415,430,445,460,474,488,502,516,530,544,557,570,583,595,607,619,631,642,653,664,674,683,692,700,707,713,718,723,728,732,736,740,744,748,751,754,756,758,760,762,764,766,768,770,771,772,773,775,777,779,781,783,785,787,790,793,796,799,802,805,808,811,814,817,820,823,826,829,832,835,838,841,844,846,848,850,852,854,856,858,860,862,864,866,868,870,872,874,876,878,880,882,884,886,888,890,892,893,894,895,896,897,898,899,900,901]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row53_ok : gridRow 133 53 = values53 := by
  change List.zipWith (· + ·) (gridRow 133 52) (edge 52 133) = values53
  rw [row52_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask53_ok : rowMask 133 53 = 33788843089394945334273079648530186180194481558762562226255984494436629575445516248563989381822803402744546115506339970103467415934591307142547753843719318508150053231233334706406482788627342584566610834450251562989802563084339411780375476691871423915546677051124722171903 := by
  change seen (gridRow 133 53) (rowMask 133 52) = 33788843089394945334273079648530186180194481558762562226255984494436629575445516248563989381822803402744546115506339970103467415934591307142547753843719318508150053231233334706406482788627342584566610834450251562989802563084339411780375476691871423915546677051124722171903
  rw [row53_ok, mask52_ok]
  decide +kernel

def values54 : List ℕ := [0,6,18,33,47,61,75,90,105,121,137,153,169,185,201,217,233,249,265,280,295,310,325,340,355,371,387,403,419,434,449,464,479,493,507,521,535,549,563,576,589,602,614,626,638,650,661,672,683,693,702,711,719,726,732,738,743,748,752,756,760,764,768,771,774,776,778,780,782,784,786,788,790,791,792,794,796,798,800,802,804,806,809,812,815,818,821,824,827,830,833,836,839,842,845,848,851,854,857,860,863,866,868,870,872,874,876,878,880,882,884,886,888,890,892,894,896,898,900,902,904,906,908,910,912,914,915,916,917,918,919,920,921,922]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row54_ok : gridRow 133 54 = values54 := by
  change List.zipWith (· + ·) (gridRow 133 53) (edge 53 133) = values54
  rw [row53_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask54_ok : rowMask 133 54 = 70814188041367322475999798193184432976785791104502970138221159000604771835767454416580907988549030702471904917631235855355545125135478229686935654746026836302582965310871668857324714731283702099074072291261023135407500772741734593867343778380736614776484169096058799442830032895 := by
  change seen (gridRow 133 54) (rowMask 133 53) = 70814188041367322475999798193184432976785791104502970138221159000604771835767454416580907988549030702471904917631235855355545125135478229686935654746026836302582965310871668857324714731283702099074072291261023135407500772741734593867343778380736614776484169096058799442830032895
  rw [row54_ok, mask53_ok]
  decide +kernel

def values55 : List ℕ := [0,6,18,33,48,62,76,91,106,122,138,154,170,186,203,219,235,251,267,283,298,313,328,343,358,374,390,406,422,438,453,468,483,498,512,526,540,554,568,582,595,608,621,633,645,657,669,680,691,702,712,721,730,738,745,752,758,763,768,772,776,780,784,788,791,794,796,798,800,802,804,806,808,810,811,813,815,817,819,821,823,825,828,831,834,837,840,843,846,849,852,855,858,861,864,867,870,873,876,879,882,885,888,890,892,894,896,898,900,902,904,906,908,910,912,914,916,918,920,922,924,926,928,930,932,934,936,937,938,939,940,941,942,943]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row55_ok : gridRow 133 55 = values55 := by
  change List.zipWith (· + ·) (gridRow 133 54) (edge 54 133) = values55
  rw [row54_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask55_ok : rowMask 133 55 = 148314470404389135996316287823399565476512104818710530608238094357493836174955803294756868735874202896764909390710867960261237766184108789259105545652461987487118669951344631581626908706478663475766540437254269786357939039252588783215520928725099916532027024147341438609297289592700927 := by
  change seen (gridRow 133 55) (rowMask 133 54) = 148314470404389135996316287823399565476512104818710530608238094357493836174955803294756868735874202896764909390710867960261237766184108789259105545652461987487118669951344631581626908706478663475766540437254269786357939039252588783215520928725099916532027024147341438609297289592700927
  rw [row55_ok, mask54_ok]
  decide +kernel

def values56 : List ℕ := [0,6,18,33,48,63,77,92,107,123,139,155,171,187,204,221,237,253,269,285,301,316,331,346,361,377,393,409,425,441,457,472,487,502,517,531,545,559,573,587,601,614,627,640,652,664,676,688,699,710,721,731,740,749,757,765,772,778,783,788,792,796,800,804,808,811,814,816,818,820,822,824,826,828,830,832,834,836,838,840,842,844,847,850,853,856,859,862,865,868,871,874,877,880,883,886,889,892,895,898,901,904,907,910,912,914,916,918,920,922,924,926,928,930,932,934,936,938,940,942,944,946,948,950,952,954,956,958,959,960,961,962,963,964]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row56_ok : gridRow 133 56 = values56 := by
  change List.zipWith (· + ·) (gridRow 133 55) (edge 55 133) = values56
  rw [row55_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask56_ok : rowMask 133 56 = 310225928110140093602901300617759992811801505643724264509339864747264132514014478930676391940583850276591141472992654848535802845837163301855074180221904733307651892255561138924786577706332083122036055704258415613665746802294451898836834492194154416911485067612561346648302031272455763394559 := by
  change seen (gridRow 133 56) (rowMask 133 55) = 310225928110140093602901300617759992811801505643724264509339864747264132514014478930676391940583850276591141472992654848535802845837163301855074180221904733307651892255561138924786577706332083122036055704258415613665746802294451898836834492194154416911485067612561346648302031272455763394559
  rw [row56_ok, mask55_ok]
  decide +kernel

def values57 : List ℕ := [0,6,18,33,48,63,78,93,108,124,140,156,172,188,205,222,239,255,271,287,303,319,334,349,364,380,396,412,428,444,460,476,491,506,521,536,550,564,578,592,606,620,633,646,659,671,683,695,707,718,729,740,750,759,768,777,785,792,798,803,808,812,816,820,824,828,831,834,836,838,840,842,844,846,848,851,853,855,857,859,861,863,866,869,872,875,878,881,884,887,890,893,896,899,902,905,908,911,914,917,920,923,926,929,932,934,936,938,940,942,944,946,948,950,952,954,956,958,960,962,964,966,968,970,972,974,976,978,980,981,982,983,984,985]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row57_ok : gridRow 133 57 = values57 := by
  change List.zipWith (· + ·) (gridRow 133 56) (edge 56 133) = values57
  rw [row56_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask57_ok : rowMask 133 57 = 647184586697687682475492554870125535555501925268745087288786691894076716518080735434801408389649630793223302853076667955210841668775948928373923749043888868715848678381570954148384325591821642245359717356954745292937932547977688355431831899699219842930676475774947067430110264638592293314435743743 := by
  change seen (gridRow 133 57) (rowMask 133 56) = 647184586697687682475492554870125535555501925268745087288786691894076716518080735434801408389649630793223302853076667955210841668775948928373923749043888868715848678381570954148384325591821642245359717356954745292937932547977688355431831899699219842930676475774947067430110264638592293314435743743
  rw [row57_ok, mask56_ok]
  decide +kernel

def values58 : List ℕ := [0,6,18,33,48,63,78,94,109,125,141,157,173,189,206,223,240,257,273,289,305,321,337,352,367,383,399,415,431,447,463,479,495,510,525,540,555,569,583,597,611,625,639,652,665,678,690,702,714,726,737,748,759,769,778,788,797,805,812,818,823,828,832,836,840,844,848,851,854,856,858,860,862,864,866,869,872,874,876,878,880,882,885,888,891,894,897,900,903,906,909,912,915,918,921,924,927,930,933,936,939,942,945,948,951,954,956,958,960,962,964,966,968,970,972,974,976,978,980,982,984,986,988,990,992,994,996,998,1000,1002,1003,1004,1005,1006]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row58_ok : gridRow 133 58 = values58 := by
  change List.zipWith (· + ·) (gridRow 133 57) (edge 57 133) = values58
  rw [row57_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask58_ok : rowMask 133 58 = 1342957883525724216495339462094613388527573782153367537808263639603184429952103049807730835894971406949110266387107643017653703011645605024832749447738871187113252295043610012248088813782140509926927426916807477616260918767362009993234352003139908647382699909005275699608146848081663670187869030964002815 := by
  change seen (gridRow 133 58) (rowMask 133 57) = 1342957883525724216495339462094613388527573782153367537808263639603184429952103049807730835894971406949110266387107643017653703011645605024832749447738871187113252295043610012248088813782140509926927426916807477616260918767362009993234352003139908647382699909005275699608146848081663670187869030964002815
  rw [row58_ok, mask57_ok]
  decide +kernel

def values59 : List ℕ := [0,6,19,34,49,64,79,95,111,127,143,159,175,191,208,225,242,259,276,292,308,324,340,356,371,387,403,419,435,451,467,483,499,515,530,545,560,575,589,603,617,631,645,659,672,685,698,710,722,734,746,757,768,779,789,799,809,818,826,833,839,844,849,853,857,861,865,869,872,875,877,879,881,883,885,888,891,894,896,898,900,902,905,908,911,914,917,920,923,926,929,932,935,938,941,944,947,950,953,956,959,962,965,968,971,974,977,979,981,983,985,987,989,991,993,995,997,999,1001,1003,1005,1007,1009,1011,1013,1015,1017,1019,1021,1023,1025,1026,1027,1028]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row59_ok : gridRow 133 59 = values59 := by
  change List.zipWith (· + ·) (gridRow 133 58) (edge 58 133) = values59
  rw [row58_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask59_ok : rowMask 133 59 = 5512926527931779843911392789715598502418104685960498451552218861725358120643997098305177827907925002279693513906650624205657904426781274341074028924268213388735764978892896685176745715396624139908807501467719362329673135888780837188114067593625708987005268568552842436062314366409886765505701778794708155236351 := by
  change seen (gridRow 133 59) (rowMask 133 58) = 5512926527931779843911392789715598502418104685960498451552218861725358120643997098305177827907925002279693513906650624205657904426781274341074028924268213388735764978892896685176745715396624139908807501467719362329673135888780837188114067593625708987005268568552842436062314366409886765505701778794708155236351
  rw [row59_ok, mask58_ok]
  decide +kernel

def values60 : List ℕ := [0,6,19,35,50,65,80,96,112,129,145,161,177,193,210,227,244,261,278,295,311,327,343,359,375,391,407,423,439,455,471,487,503,519,535,550,565,580,595,609,623,637,651,665,679,692,705,718,730,742,754,766,777,788,799,810,820,830,839,847,854,860,865,870,874,878,882,886,890,893,896,898,900,902,904,907,910,913,916,918,920,922,925,928,931,934,937,940,943,946,949,952,955,958,961,964,967,970,973,976,979,982,985,988,991,994,997,1000,1002,1004,1006,1008,1010,1012,1014,1016,1018,1020,1022,1024,1026,1028,1030,1032,1034,1036,1038,1040,1042,1044,1046,1048,1049,1050]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row60_ok : gridRow 133 60 = values60 := by
  change List.zipWith (· + ·) (gridRow 133 59) (edge 59 133) = values60
  rw [row59_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask60_ok : rowMask 133 60 = 22117545002760960298891100577568770680749580069976590786963214988424131826575671896251792181313351872937384131856423351695833829642905469867762449404745903710312705161213678962539467412077035144162901325608318548715374949339220169466501271991515981648244873812620518482032740624596432704848432870516297930679355703295 := by
  change seen (gridRow 133 60) (rowMask 133 59) = 22117545002760960298891100577568770680749580069976590786963214988424131826575671896251792181313351872937384131856423351695833829642905469867762449404745903710312705161213678962539467412077035144162901325608318548715374949339220169466501271991515981648244873812620518482032740624596432704848432870516297930679355703295
  rw [row60_ok, mask59_ok]
  decide +kernel

def values61 : List ℕ := [0,6,19,35,51,66,81,97,113,130,147,163,179,195,212,229,246,263,280,297,314,330,346,362,378,395,411,427,443,459,475,491,507,523,539,555,570,585,600,615,629,643,657,671,685,699,712,725,738,750,762,774,786,797,808,820,831,841,851,860,868,875,881,886,891,895,899,903,907,911,914,917,919,921,923,926,929,932,935,938,940,942,945,948,951,954,957,960,963,966,969,972,975,978,981,984,987,990,993,996,999,1002,1005,1008,1011,1014,1017,1020,1023,1025,1027,1029,1031,1033,1035,1037,1039,1041,1043,1045,1047,1049,1051,1053,1055,1057,1059,1061,1063,1065,1067,1069,1071,1072]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row61_ok : gridRow 133 61 = values61 := by
  change List.zipWith (· + ·) (gridRow 133 60) (edge 60 133) = values61
  rw [row60_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask61_ok : rowMask 133 61 = 84334288296865304474715324711880993024610409535731887311390983969069481384324313188256275531528343575036598998733138334814652746746855281972090727591093306512501652630849561789583971161029610966394384257465908061489061224993478161527600315361755792610459531934863095130070635887091502535061167474973796364766516532050132991 := by
  change seen (gridRow 133 61) (rowMask 133 60) = 84334288296865304474715324711880993024610409535731887311390983969069481384324313188256275531528343575036598998733138334814652746746855281972090727591093306512501652630849561789583971161029610966394384257465908061489061224993478161527600315361755792610459531934863095130070635887091502535061167474973796364766516532050132991
  rw [row61_ok, mask60_ok]
  decide +kernel

def values62 : List ℕ := [0,6,19,35,51,67,82,98,114,131,148,165,181,197,214,231,248,265,282,299,316,333,349,365,381,398,415,431,447,463,479,495,511,527,543,559,575,590,605,620,635,649,663,677,691,705,719,732,745,758,770,782,794,806,817,829,841,852,862,872,881,889,896,902,907,912,916,920,924,928,932,935,938,940,942,945,948,951,954,957,960,962,965,968,971,974,977,980,983,986,989,992,995,998,1001,1004,1007,1010,1013,1016,1019,1022,1025,1028,1031,1034,1037,1040,1043,1046,1048,1050,1052,1054,1056,1058,1060,1062,1064,1066,1068,1070,1072,1074,1076,1078,1080,1082,1084,1086,1088,1090,1092,1094]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row62_ok : gridRow 133 62 = values62 := by
  change List.zipWith (· + ·) (gridRow 133 61) (edge 61 133) = values62
  rw [row61_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask62_ok : rowMask 133 62 = 282978893952330936484551272990738365361945726370221741887961324010187398895523646482670150393554795912407796342718131208531958680452183938697986734977246421829038393157203844673203230414582138906511831050924262589474145505587287998977018228688123449459421051225013564249271675473675688436003502769329244325739901154384426697752575 := by
  change seen (gridRow 133 62) (rowMask 133 61) = 282978893952330936484551272990738365361945726370221741887961324010187398895523646482670150393554795912407796342718131208531958680452183938697986734977246421829038393157203844673203230414582138906511831050924262589474145505587287998977018228688123449459421051225013564249271675473675688436003502769329244325739901154384426697752575
  rw [row62_ok, mask61_ok]
  decide +kernel

def values63 : List ℕ := [0,6,19,35,51,67,83,99,115,132,149,166,183,199,216,233,250,267,284,301,318,335,352,368,384,401,418,435,451,467,483,499,515,531,547,563,579,595,610,625,640,655,669,683,697,711,725,739,752,765,778,790,802,814,826,838,850,862,873,883,893,902,910,917,923,928,933,937,941,945,949,953,956,959,961,964,967,970,973,976,979,982,985,988,991,994,997,1000,1003,1006,1009,1012,1015,1018,1021,1024,1027,1030,1033,1036,1039,1042,1045,1048,1051,1054,1057,1060,1063,1066,1069,1071,1073,1075,1077,1079,1081,1083,1085,1087,1089,1091,1093,1095,1097,1099,1101,1103,1105,1107,1109,1111,1113,1115]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row63_ok : gridRow 133 63 = values63 := by
  change List.zipWith (· + ·) (gridRow 133 62) (edge 62 133) = values63
  rw [row62_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask63_ok : rowMask 133 63 = 593449965644063892076988620841233625530969360744676849528907764776810918939340949118713533822395527475432089581009372954100581008107745064454141076536445144291435303751471035488946435177654014345205517743938552360278016207808951141161222878506099721453854726039885463795597734870532480934881041029514917102208748739862561542897596891135 := by
  change seen (gridRow 133 63) (rowMask 133 62) = 593449965644063892076988620841233625530969360744676849528907764776810918939340949118713533822395527475432089581009372954100581008107745064454141076536445144291435303751471035488946435177654014345205517743938552360278016207808951141161222878506099721453854726039885463795597734870532480934881041029514917102208748739862561542897596891135
  rw [row63_ok, mask62_ok]
  decide +kernel

def values64 : List ℕ := [0,6,19,35,51,67,83,100,116,133,150,167,184,201,218,235,252,269,286,303,320,337,354,371,387,404,421,438,455,471,487,503,519,535,551,567,583,599,615,630,645,660,675,689,703,717,731,745,759,772,785,798,810,822,834,847,859,871,883,894,904,914,923,931,938,944,949,954,958,962,966,970,974,977,980,983,986,989,992,995,998,1001,1005,1008,1011,1014,1017,1020,1023,1026,1029,1032,1035,1038,1041,1044,1047,1050,1053,1056,1059,1062,1065,1068,1071,1074,1077,1080,1083,1086,1089,1092,1094,1096,1098,1100,1102,1104,1106,1108,1110,1112,1114,1116,1118,1120,1122,1124,1126,1128,1130,1132,1134,1136]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row64_ok : gridRow 133 64 = values64 := by
  change List.zipWith (· + ·) (gridRow 133 63) (edge 63 133) = values64
  rw [row63_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask64_ok : rowMask 133 64 = 1244554782350379879397040840174434780249523456824420544343247976717218572275476750126208324882704425236157357528992968509437941662315173777410130866940559007241072130133004985017714994425687471492076441947736222959461762246238957503588540882104824043046394346423997880169865380879206933457547644957129267430731281837300250664810781115439644671 := by
  change seen (gridRow 133 64) (rowMask 133 63) = 1244554782350379879397040840174434780249523456824420544343247976717218572275476750126208324882704425236157357528992968509437941662315173777410130866940559007241072130133004985017714994425687471492076441947736222959461762246238957503588540882104824043046394346423997880169865380879206933457547644957129267430731281837300250664810781115439644671
  rw [row64_ok, mask63_ok]
  decide +kernel

def values65 : List ℕ := [0,6,19,35,51,67,83,100,117,134,151,168,185,202,220,237,254,271,288,305,322,339,356,373,390,407,424,441,458,475,491,507,523,539,555,571,587,603,619,635,650,665,680,695,709,723,737,751,765,779,792,805,818,830,842,855,868,880,892,904,915,925,935,944,952,959,965,970,975,979,983,987,991,995,998,1002,1005,1008,1011,1014,1017,1020,1024,1028,1031,1034,1037,1040,1043,1046,1049,1052,1055,1058,1061,1064,1067,1070,1073,1076,1079,1082,1085,1088,1091,1094,1097,1100,1103,1106,1109,1112,1115,1117,1119,1121,1123,1125,1127,1129,1131,1133,1135,1137,1139,1141,1143,1145,1147,1149,1151,1153,1155,1157]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row65_ok : gridRow 133 65 = values65 := by
  change List.zipWith (· + ·) (gridRow 133 64) (edge 64 133) = values65
  rw [row64_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask65_ok : rowMask 133 65 = 2610020550915663864837262992053496248269848616526247193410531180868468363284660617480678040944413350792857874656642661895504798233007591317643210767866127203153628899852691670339871035989819332214551094383578915451881153618224522206565715687987895951522831996391780002393993523241590578914362958717133557450892969167657895282209259237806481703174143 := by
  change seen (gridRow 133 65) (rowMask 133 64) = 2610020550915663864837262992053496248269848616526247193410531180868468363284660617480678040944413350792857874656642661895504798233007591317643210767866127203153628899852691670339871035989819332214551094383578915451881153618224522206565715687987895951522831996391780002393993523241590578914362958717133557450892969167657895282209259237806481703174143
  rw [row65_ok, mask64_ok]
  decide +kernel

def values66 : List ℕ := [0,6,19,35,51,67,83,100,117,135,152,169,186,203,221,239,256,273,290,307,324,341,358,375,392,410,427,444,461,478,495,511,527,543,559,575,591,607,623,639,655,670,685,700,715,729,743,757,771,785,799,812,825,838,850,863,876,889,901,913,925,936,946,956,965,973,980,986,991,996,1000,1004,1008,1012,1016,1020,1024,1027,1030,1033,1036,1039,1043,1047,1051,1054,1057,1060,1063,1066,1069,1072,1075,1078,1081,1084,1087,1090,1093,1096,1099,1102,1105,1108,1111,1114,1117,1120,1123,1126,1129,1132,1135,1138,1140,1142,1144,1146,1148,1150,1152,1154,1156,1158,1160,1162,1164,1166,1168,1170,1172,1174,1176,1178]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row66_ok : gridRow 133 66 = values66 := by
  change List.zipWith (· + ·) (gridRow 133 65) (edge 65 133) = values66
  rw [row65_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask66_ok : rowMask 133 66 = 5473609818393886305471195758310973764051609565845252354155282287020670164999152583270838914922658347441943477551927471679481678623948336146978094748251984396348039154583872041836601222868121592192410256688711289697743465072766793194543703786495191970528010166897014215580568305253148165751414107599554074275255092075892090406875712429084338716775062437887 := by
  change seen (gridRow 133 66) (rowMask 133 65) = 5473609818393886305471195758310973764051609565845252354155282287020670164999152583270838914922658347441943477551927471679481678623948336146978094748251984396348039154583872041836601222868121592192410256688711289697743465072766793194543703786495191970528010166897014215580568305253148165751414107599554074275255092075892090406875712429084338716775062437887
  rw [row66_ok, mask65_ok]
  decide +kernel

def values67 : List ℕ := [0,6,19,35,51,67,83,100,117,135,153,170,187,204,222,240,258,275,292,309,326,343,360,377,394,412,430,447,464,481,498,515,531,547,563,579,595,611,627,643,659,675,690,705,720,735,749,763,777,791,805,819,832,845,858,871,884,897,910,922,934,946,957,967,977,986,994,1001,1007,1012,1017,1021,1025,1029,1033,1038,1042,1046,1049,1052,1055,1058,1062,1066,1070,1074,1077,1080,1083,1086,1089,1092,1095,1098,1101,1104,1107,1110,1113,1116,1119,1122,1125,1128,1131,1134,1137,1140,1143,1146,1149,1152,1155,1158,1161,1163,1165,1167,1169,1171,1173,1175,1177,1179,1181,1183,1185,1187,1189,1191,1193,1195,1197,1199]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row67_ok : gridRow 133 67 = values67 := by
  change List.zipWith (· + ·) (gridRow 133 66) (edge 66 133) = values67
  rw [row66_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask67_ok : rowMask 133 67 = 11478991777856545395372444702040955104832302771199933280862298136511547466979225116993706601442694080070482427445563372990688552131612810294237960730202902877808136049026060167741362408117528881060279512472093915852247949290255746805930138769836566670460751174604259976461076012722682207368659595124861556123802816170746043263114603250541200309405850359706943487 := by
  change seen (gridRow 133 67) (rowMask 133 66) = 11478991777856545395372444702040955104832302771199933280862298136511547466979225116993706601442694080070482427445563372990688552131612810294237960730202902877808136049026060167741362408117528881060279512472093915852247949290255746805930138769836566670460751174604259976461076012722682207368659595124861556123802816170746043263114603250541200309405850359706943487
  rw [row67_ok, mask66_ok]
  decide +kernel

def values68 : List ℕ := [0,6,19,35,51,67,83,100,117,135,153,171,188,205,223,241,259,277,294,311,328,345,362,379,396,414,432,450,467,484,501,518,535,551,567,583,599,615,631,647,663,679,695,710,725,740,755,769,783,797,811,825,839,852,865,879,892,905,918,931,943,955,967,978,988,998,1007,1015,1022,1028,1033,1038,1042,1046,1050,1055,1060,1064,1068,1071,1074,1077,1081,1085,1089,1093,1097,1100,1103,1106,1109,1112,1115,1118,1121,1124,1127,1130,1133,1136,1139,1142,1145,1148,1151,1154,1157,1160,1163,1166,1169,1172,1175,1178,1181,1184,1186,1188,1190,1192,1194,1196,1198,1200,1202,1204,1206,1208,1210,1212,1214,1216,1218,1220]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row68_ok : gridRow 133 68 = values68 := by
  change List.zipWith (· + ·) (gridRow 133 67) (edge 67 133) = values68
  rw [row67_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask68_ok : rowMask 133 68 = 24073190564849726594665560273362213408169980924233862259744939710812868241301200537806759909328810703995056215765675965312829639459189762063766606995836622888750173204571803926492884813455011581693066588687694266188137235736047420426514027643841911278846645691696545668594073628078340943588485628996287060132360226737661404202034364888028935375758483298174981304745983 := by
  change seen (gridRow 133 68) (rowMask 133 67) = 24073190564849726594665560273362213408169980924233862259744939710812868241301200537806759909328810703995056215765675965312829639459189762063766606995836622888750173204571803926492884813455011581693066588687694266188137235736047420426514027643841911278846645691696545668594073628078340943588485628996287060132360226737661404202034364888028935375758483298174981304745983
  rw [row68_ok, mask67_ok]
  decide +kernel

def values69 : List ℕ := [0,6,19,35,51,67,83,100,117,135,153,171,189,206,224,242,260,278,296,313,330,347,364,381,398,416,434,452,470,487,504,521,538,555,571,587,603,619,635,651,667,683,699,715,730,745,760,775,789,803,817,831,845,859,872,886,900,913,926,939,952,964,976,988,999,1009,1019,1028,1036,1043,1049,1054,1059,1063,1067,1072,1077,1082,1086,1090,1093,1096,1100,1104,1108,1112,1116,1120,1123,1126,1129,1132,1135,1138,1141,1144,1147,1150,1153,1156,1159,1162,1165,1168,1171,1174,1177,1180,1183,1186,1189,1192,1195,1198,1201,1204,1207,1209,1211,1213,1215,1217,1219,1221,1223,1225,1227,1229,1231,1233,1235,1237,1239,1241]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row69_ok : gridRow 133 69 = values69 := by
  change List.zipWith (· + ·) (gridRow 133 68) (edge 68 133) = values69
  rw [row68_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask69_ok : rowMask 133 69 = 50485139738939179394502031664488871746522828206351919261919767722303837447358567781371905536958389939262004079658654880120449407734404574384966533020507200078985338709815408917650637703383036723704633717226034718187209825241261204466488425207367216694521585824116758913167896617376500000579210729042770435804010385000225910137479988441617555565566289107295273824150104309759 := by
  change seen (gridRow 133 69) (rowMask 133 68) = 50485139738939179394502031664488871746522828206351919261919767722303837447358567781371905536958389939262004079658654880120449407734404574384966533020507200078985338709815408917650637703383036723704633717226034718187209825241261204466488425207367216694521585824116758913167896617376500000579210729042770435804010385000225910137479988441617555565566289107295273824150104309759
  rw [row69_ok, mask68_ok]
  decide +kernel

def values70 : List ℕ := [0,6,19,35,51,67,83,100,117,135,153,171,189,207,225,243,261,279,297,315,332,349,366,383,400,418,436,454,472,490,507,524,541,558,575,591,607,623,639,655,671,687,703,719,735,750,765,780,795,809,823,837,851,865,879,893,907,921,934,947,960,973,985,997,1009,1020,1030,1040,1049,1057,1064,1070,1075,1080,1084,1089,1094,1099,1104,1108,1112,1115,1119,1123,1127,1131,1135,1139,1143,1146,1149,1152,1155,1158,1161,1164,1167,1170,1173,1176,1179,1182,1185,1188,1191,1194,1197,1200,1203,1206,1209,1212,1215,1218,1221,1224,1227,1230,1232,1234,1236,1238,1240,1242,1244,1246,1248,1250,1252,1254,1256,1258,1260,1262]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row70_ok : gridRow 133 70 = values70 := by
  change List.zipWith (· + ·) (gridRow 133 69) (edge 69 133) = values70
  rw [row69_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask70_ok : rowMask 133 70 = 105875011769390385759567186415006040580402851966965494604603771089653769659974641116883358715117764346311056344062416400119513270015955127247132609116593100093093939865989529393640769681466214767807989642394985371076706419050912261797706015426347827223179087818015422819293010444603779458492675364579384166034542055619102707666624572099478822628046014816541754839533301899252989951 := by
  change seen (gridRow 133 70) (rowMask 133 69) = 105875011769390385759567186415006040580402851966965494604603771089653769659974641116883358715117764346311056344062416400119513270015955127247132609116593100093093939865989529393640769681466214767807989642394985371076706419050912261797706015426347827223179087818015422819293010444603779458492675364579384166034542055619102707666624572099478822628046014816541754839533301899252989951
  rw [row70_ok, mask69_ok]
  decide +kernel

def values71 : List ℕ := [0,6,19,35,51,67,83,100,117,135,153,171,189,207,226,244,262,280,298,316,334,351,368,385,402,420,438,456,474,492,510,527,544,561,578,595,611,627,643,659,675,691,707,723,739,755,770,785,800,815,829,843,857,871,885,900,914,928,942,955,968,981,994,1006,1018,1030,1041,1051,1061,1070,1078,1085,1091,1096,1101,1106,1111,1116,1121,1126,1130,1134,1138,1142,1146,1150,1154,1158,1162,1166,1169,1172,1175,1178,1181,1184,1187,1190,1193,1196,1199,1202,1205,1208,1211,1214,1217,1220,1223,1226,1229,1232,1235,1238,1241,1244,1247,1250,1253,1255,1257,1259,1261,1263,1265,1267,1269,1271,1273,1275,1277,1279,1281,1283]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row71_ok : gridRow 133 71 = values71 := by
  change List.zipWith (· + ·) (gridRow 133 70) (edge 70 133) = values71
  rw [row70_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask71_ok : rowMask 133 71 = 222035992645245478069849972959397095611090359955316468759846709276519629774745913560413911238378803651983549141473579619912005235139704253812399883940247771860821733027344274180557999063052631466328684508569170529081358556791313712595322894535015959981641874624749228101831306539365999403441476897598344577426067628635964503772844427310196751698275638887162216106968123180067508302381055 := by
  change seen (gridRow 133 71) (rowMask 133 70) = 222035992645245478069849972959397095611090359955316468759846709276519629774745913560413911238378803651983549141473579619912005235139704253812399883940247771860821733027344274180557999063052631466328684508569170529081358556791313712595322894535015959981641874624749228101831306539365999403441476897598344577426067628635964503772844427310196751698275638887162216106968123180067508302381055
  rw [row71_ok, mask70_ok]
  decide +kernel

def values72 : List ℕ := [0,6,19,35,51,67,83,100,117,135,153,171,189,207,226,245,263,281,299,317,335,353,370,387,404,422,440,458,476,494,512,530,547,564,581,598,615,631,647,663,679,695,711,727,743,759,775,790,805,820,835,849,863,877,891,906,921,935,949,963,976,989,1002,1015,1027,1039,1051,1062,1072,1082,1091,1099,1106,1112,1117,1123,1128,1133,1138,1143,1148,1152,1157,1161,1165,1169,1173,1177,1181,1185,1189,1192,1195,1198,1201,1204,1207,1210,1213,1216,1219,1222,1225,1228,1231,1234,1237,1240,1243,1246,1249,1252,1255,1258,1261,1264,1267,1270,1273,1276,1278,1280,1282,1284,1286,1288,1290,1292,1294,1296,1298,1300,1302,1304]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row72_ok : gridRow 133 72 = values72 := by
  change List.zipWith (· + ·) (gridRow 133 71) (edge 71 133) = values72
  rw [row71_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask72_ok : rowMask 133 72 = 465643225738277553517735176158817410327886245914952218284879069139584195882709108040531852280929132227708719238538415974936507524599105059404707073920009323738431949974779973734069073401574117371495364366549055291885747113263253493504457713063344705352089160252043133485530051467905212653778806723038347673753911860645784726131875884537556448605484385574289435019388618185842168371198507876351 := by
  change seen (gridRow 133 72) (rowMask 133 71) = 465643225738277553517735176158817410327886245914952218284879069139584195882709108040531852280929132227708719238538415974936507524599105059404707073920009323738431949974779973734069073401574117371495364366549055291885747113263253493504457713063344705352089160252043133485530051467905212653778806723038347673753911860645784726131875884537556448605484385574289435019388618185842168371198507876351
  rw [row72_ok, mask71_ok]
  decide +kernel

def values73 : List ℕ := [0,6,19,35,51,67,83,100,117,135,153,171,189,207,226,245,264,282,300,318,336,354,372,389,406,424,442,460,478,496,514,532,550,567,584,601,618,635,651,667,683,699,715,731,747,763,779,795,810,825,840,855,869,883,897,912,927,942,956,970,984,997,1010,1023,1036,1048,1060,1072,1083,1093,1103,1112,1120,1127,1133,1139,1145,1150,1155,1160,1165,1170,1175,1180,1184,1188,1192,1196,1200,1204,1208,1212,1215,1218,1221,1224,1227,1230,1233,1236,1239,1242,1245,1248,1251,1254,1257,1260,1263,1266,1269,1272,1275,1278,1281,1284,1287,1290,1293,1296,1299,1301,1303,1305,1307,1309,1311,1313,1315,1317,1319,1321,1323,1325]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row73_ok : gridRow 133 73 = values73 := by
  change List.zipWith (· + ·) (gridRow 133 72) (edge 72 133) = values73
  rw [row72_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask73_ok : rowMask 133 73 = 976524619544994016718723408870697480324118506687629560557279561395735755754285935641429920121808140356741302651421820283065347029078625577439556543686551078709549780009080061531254031700448626305300256294432859668602892419011768881941406457331365812871249062013918809591866677552593009141334120824958277132401944306067897650398997567823700170776585199563211496155065171404975375516592672159765102591 := by
  change seen (gridRow 133 73) (rowMask 133 72) = 976524619544994016718723408870697480324118506687629560557279561395735755754285935641429920121808140356741302651421820283065347029078625577439556543686551078709549780009080061531254031700448626305300256294432859668602892419011768881941406457331365812871249062013918809591866677552593009141334120824958277132401944306067897650398997567823700170776585199563211496155065171404975375516592672159765102591
  rw [row73_ok, mask72_ok]
  decide +kernel

def values74 : List ℕ := [0,6,19,35,51,67,83,100,117,135,153,171,189,207,226,245,264,283,301,319,337,355,373,391,408,426,444,462,480,498,516,534,552,570,587,604,621,638,655,671,687,703,719,735,751,767,783,799,815,830,845,860,875,889,903,918,933,948,963,977,991,1005,1018,1031,1044,1057,1069,1081,1093,1104,1114,1124,1133,1141,1148,1155,1161,1167,1172,1177,1182,1187,1193,1198,1203,1207,1211,1215,1219,1223,1227,1231,1235,1238,1241,1244,1247,1250,1253,1256,1259,1262,1265,1268,1271,1274,1277,1280,1283,1286,1289,1292,1295,1298,1301,1304,1307,1310,1313,1316,1319,1322,1324,1326,1328,1330,1332,1334,1336,1338,1340,1342,1344,1346]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row74_ok : gridRow 133 74 = values74 := by
  change List.zipWith (· + ·) (gridRow 133 73) (edge 73 133) = values74
  rw [row73_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask74_ok : rowMask 133 74 = 2047920537130340904582126176569076263243683569632601962699011650724267179184813645216109656418463568876125877727247462746063647464630554585061549745197965544796650342999444720090132997341829555848087935817129692844598868486637131548376647751744856116396562047242878812140120813247699081134068713379725568505399236328235240927921231030209432640026356998513220235711103192818835773959317708692011208048377855 := by
  change seen (gridRow 133 74) (rowMask 133 73) = 2047920537130340904582126176569076263243683569632601962699011650724267179184813645216109656418463568876125877727247462746063647464630554585061549745197965544796650342999444720090132997341829555848087935817129692844598868486637131548376647751744856116396562047242878812140120813247699081134068713379725568505399236328235240927921231030209432640026356998513220235711103192818835773959317708692011208048377855
  rw [row74_ok, mask73_ok]
  decide +kernel

def values75 : List ℕ := [0,6,19,35,51,67,83,100,117,135,153,171,189,207,226,245,264,283,302,320,338,356,374,392,410,428,446,464,482,500,518,536,554,572,590,607,624,641,658,675,691,707,723,739,755,771,787,803,819,835,850,865,880,895,909,924,939,954,969,984,998,1012,1026,1039,1052,1065,1078,1090,1102,1114,1125,1135,1145,1154,1162,1170,1177,1183,1189,1194,1199,1204,1210,1216,1221,1226,1230,1234,1238,1242,1246,1250,1254,1258,1261,1264,1267,1270,1273,1276,1279,1282,1285,1288,1291,1294,1297,1300,1303,1306,1309,1312,1315,1318,1321,1324,1327,1330,1333,1336,1339,1342,1345,1347,1349,1351,1353,1355,1357,1359,1361,1363,1365,1367]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row75_ok : gridRow 133 75 = values75 := by
  change List.zipWith (· + ·) (gridRow 133 74) (edge 74 133) = values75
  rw [row74_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask75_ok : rowMask 133 75 = 4294800467434685404786757500102058285586150409646792354308518181474740973983897316814155961607550179183513710868492232532829452785283762385124014709969226823218533192008130794934223358190780640875071927061811819054537177817071561630507295487136542840611748983222810632373203674546583026384489578230261827296190304566485008011221568025408123479030724513408616288364090773687961015750780683260447831685282744238079 := by
  change seen (gridRow 133 75) (rowMask 133 74) = 4294800467434685404786757500102058285586150409646792354308518181474740973983897316814155961607550179183513710868492232532829452785283762385124014709969226823218533192008130794934223358190780640875071927061811819054537177817071561630507295487136542840611748983222810632373203674546583026384489578230261827296190304566485008011221568025408123479030724513408616288364090773687961015750780683260447831685282744238079
  rw [row75_ok, mask74_ok]
  decide +kernel

def values76 : List ℕ := [0,6,19,35,51,67,83,100,117,135,153,171,189,207,226,245,264,283,302,321,339,357,375,393,411,430,448,466,484,502,520,538,556,574,592,610,627,644,661,678,695,711,727,743,759,775,791,807,823,839,855,870,885,900,915,930,945,960,975,990,1005,1019,1033,1047,1060,1073,1086,1099,1111,1123,1135,1146,1156,1166,1175,1184,1192,1199,1205,1211,1216,1221,1227,1233,1239,1244,1249,1253,1257,1261,1265,1269,1273,1277,1281,1284,1287,1290,1293,1296,1299,1302,1305,1308,1311,1314,1317,1320,1323,1326,1329,1332,1335,1338,1341,1344,1347,1350,1353,1356,1359,1362,1365,1368,1370,1372,1374,1376,1378,1380,1382,1384,1386,1388]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row76_ok : gridRow 133 76 = values76 := by
  change List.zipWith (· + ·) (gridRow 133 75) (edge 75 133) = values76
  rw [row75_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask76_ok : rowMask 133 76 = 9006847856024481057329544849443321243187603633256599035509519233647413176106536860178421589069735604737510656288426163027244993864925384619320236316608681068394745022662082102941856197532489263701676808702200262904247259519455179916392955125618792961698113309152338075944444741037485633768910502991528855757294748978643252387585628836732949722233781045075536722947634477412821656350730791041163769341801659502111490047 := by
  change seen (gridRow 133 76) (rowMask 133 75) = 9006847856024481057329544849443321243187603633256599035509519233647413176106536860178421589069735604737510656288426163027244993864925384619320236316608681068394745022662082102941856197532489263701676808702200262904247259519455179916392955125618792961698113309152338075944444741037485633768910502991528855757294748978643252387585628836732949722233781045075536722947634477412821656350730791041163769341801659502111490047
  rw [row76_ok, mask75_ok]
  decide +kernel

def values77 : List ℕ := [0,6,19,35,51,67,83,100,117,135,153,171,189,207,226,245,264,283,302,321,340,358,376,394,412,431,450,468,486,504,522,540,558,576,594,612,630,647,664,681,698,715,731,747,763,779,795,811,827,843,859,875,890,905,920,936,951,966,981,996,1011,1026,1040,1054,1068,1081,1094,1107,1120,1132,1144,1156,1167,1177,1187,1197,1206,1214,1221,1227,1233,1238,1244,1250,1256,1262,1267,1272,1276,1280,1284,1288,1292,1296,1300,1304,1307,1310,1313,1316,1319,1322,1325,1328,1331,1334,1337,1340,1343,1346,1349,1352,1355,1358,1361,1364,1367,1370,1373,1376,1379,1382,1385,1388,1391,1393,1395,1397,1399,1401,1403,1405,1407,1409]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row77_ok : gridRow 133 77 = values77 := by
  change List.zipWith (· + ·) (gridRow 133 76) (edge 76 133) = values77
  rw [row76_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask77_ok : rowMask 133 77 = 18888716128031476431487174213791867456471433010086798058123472920713536135440571472986927702289148979623424882804448652043495241062987407936238155685624560962259531357395101247655331430470392073124901115395024292785306846407731214403875736860326365376826069616358065918034231780355364450188358697581840988771245881142977523047057553228321680903627540481387259225898248650039925771065306018264268196836800883441939557115756543 := by
  change seen (gridRow 133 77) (rowMask 133 76) = 18888716128031476431487174213791867456471433010086798058123472920713536135440571472986927702289148979623424882804448652043495241062987407936238155685624560962259531357395101247655331430470392073124901115395024292785306846407731214403875736860326365376826069616358065918034231780355364450188358697581840988771245881142977523047057553228321680903627540481387259225898248650039925771065306018264268196836800883441939557115756543
  rw [row77_ok, mask76_ok]
  decide +kernel

def values78 : List ℕ := [0,6,19,35,51,67,83,100,117,135,153,171,189,207,226,245,264,283,302,321,340,359,377,395,413,432,451,470,488,506,524,542,560,578,596,614,632,650,667,684,701,718,735,751,767,783,799,815,831,847,863,879,895,910,925,941,957,972,987,1002,1017,1032,1047,1061,1075,1089,1102,1115,1128,1141,1153,1165,1177,1188,1198,1209,1219,1228,1236,1243,1249,1255,1261,1267,1273,1279,1285,1290,1295,1299,1303,1307,1311,1315,1319,1323,1327,1330,1333,1336,1339,1342,1345,1348,1351,1354,1357,1360,1363,1366,1369,1372,1375,1378,1381,1384,1387,1390,1393,1396,1399,1402,1405,1408,1411,1414,1416,1418,1420,1422,1424,1426,1428,1430]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row78_ok : gridRow 133 78 = values78 := by
  change List.zipWith (· + ·) (gridRow 133 77) (edge 77 133) = values78
  rw [row77_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask78_ok : rowMask 133 78 = 39612457535935140417363140687057821898877216664229773056798432251430773343358098268326393427985478640748762780856385387799618765094837434059327294156849883881653437627609525719120954698992303612690445577297453792324158694204741639754521425089266442953541842825762903037042406369310656916619169031436980022812011733126235405565685776637684429334926407107931835352834272176285497747805910935569508204057895680945234428392661850259455 := by
  change seen (gridRow 133 78) (rowMask 133 77) = 39612457535935140417363140687057821898877216664229773056798432251430773343358098268326393427985478640748762780856385387799618765094837434059327294156849883881653437627609525719120954698992303612690445577297453792324158694204741639754521425089266442953541842825762903037042406369310656916619169031436980022812011733126235405565685776637684429334926407107931835352834272176285497747805910935569508204057895680945234428392661850259455
  rw [row78_ok, mask77_ok]
  decide +kernel

def values79 : List ℕ := [0,6,19,35,52,68,84,101,118,136,154,172,190,208,227,246,265,284,303,322,341,360,379,397,415,434,453,472,491,509,527,545,563,581,599,617,635,653,671,688,705,722,739,756,772,788,804,820,836,852,868,884,900,916,931,947,963,979,994,1009,1024,1039,1054,1069,1083,1097,1111,1124,1137,1150,1163,1175,1187,1199,1210,1221,1232,1242,1251,1259,1266,1272,1279,1285,1291,1297,1303,1309,1314,1319,1323,1327,1331,1335,1339,1343,1347,1351,1354,1357,1360,1363,1366,1369,1372,1375,1378,1381,1384,1387,1390,1393,1396,1399,1402,1405,1408,1411,1414,1417,1420,1423,1426,1429,1432,1435,1438,1440,1442,1444,1446,1448,1450,1452]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row79_ok : gridRow 133 79 = values79 := by
  change List.zipWith (· + ·) (gridRow 133 78) (edge 78 133) = values79
  rw [row78_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask79_ok : rowMask 133 79 = 166145564851487446459296081096330939166665470523726127792044749535415807871193560078067435437943085096568384315290110402844386725046852753628763536922311836470598529935912833512557477767273530834618093198185077370696273441229966266287462585716366477346559797625534958323051768994986725067627822434702429880175294666907048454637279477140834709682418163121320034673609021463630562917514453510674495171404468510702587276995416493701193531391 := by
  change seen (gridRow 133 79) (rowMask 133 78) = 166145564851487446459296081096330939166665470523726127792044749535415807871193560078067435437943085096568384315290110402844386725046852753628763536922311836470598529935912833512557477767273530834618093198185077370696273441229966266287462585716366477346559797625534958323051768994986725067627822434702429880175294666907048454637279477140834709682418163121320034673609021463630562917514453510674495171404468510702587276995416493701193531391
  rw [row79_ok, mask78_ok]
  decide +kernel

def values80 : List ℕ := [0,6,19,35,52,69,85,102,119,137,155,173,191,209,228,247,266,285,304,323,342,361,380,399,417,436,455,474,493,512,530,548,566,584,602,620,638,656,674,692,709,726,743,760,777,793,809,825,841,857,873,889,905,921,937,953,969,985,1001,1016,1031,1046,1061,1076,1091,1105,1119,1133,1146,1159,1172,1185,1197,1209,1221,1233,1244,1255,1265,1274,1282,1289,1296,1303,1309,1315,1321,1327,1333,1338,1343,1347,1351,1355,1359,1363,1367,1371,1375,1378,1381,1384,1387,1390,1393,1396,1399,1402,1405,1408,1411,1414,1417,1420,1423,1426,1429,1432,1435,1438,1441,1444,1447,1450,1453,1456,1459,1462,1464,1466,1468,1470,1472,1474]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row80_ok : gridRow 133 80 = values80 := by
  change List.zipWith (· + ·) (gridRow 133 79) (edge 79 133) = values80
  rw [row79_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask80_ok : rowMask 133 80 = 696846754804947550304062696622832486156220120939506099181714128375501094000068007115062226651943640230306396244572295702938869202367784762118854126014681027268473969504355753330216122580859789698629028163860501486008884571593804652874919234749589863897378821255627555283428406605630887665065441397125152956268332380580580902473602662122800731250575373497747800938608490170663595563526189901736950612700311976524354246717549083732434666945249279 := by
  change seen (gridRow 133 80) (rowMask 133 79) = 696846754804947550304062696622832486156220120939506099181714128375501094000068007115062226651943640230306396244572295702938869202367784762118854126014681027268473969504355753330216122580859789698629028163860501486008884571593804652874919234749589863897378821255627555283428406605630887665065441397125152956268332380580580902473602662122800731250575373497747800938608490170663595563526189901736950612700311976524354246717549083732434666945249279
  rw [row80_ok, mask79_ok]
  decide +kernel

def values81 : List ℕ := [0,6,19,36,53,70,87,104,121,139,157,175,193,211,230,249,268,287,306,325,344,363,382,401,420,439,458,477,496,515,534,552,570,588,606,624,642,660,678,696,714,731,748,765,782,799,815,831,847,863,879,895,911,927,943,960,976,992,1008,1024,1039,1054,1069,1084,1099,1114,1128,1142,1156,1169,1182,1195,1208,1220,1232,1245,1257,1268,1279,1289,1298,1306,1314,1321,1328,1334,1340,1346,1352,1358,1363,1368,1372,1376,1380,1384,1388,1392,1396,1400,1403,1406,1409,1412,1415,1418,1421,1424,1427,1430,1433,1436,1439,1442,1445,1448,1451,1454,1457,1460,1463,1466,1469,1472,1475,1478,1481,1484,1487,1489,1491,1493,1495,1497]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row81_ok : gridRow 133 81 = values81 := by
  change List.zipWith (· + ·) (gridRow 133 80) (edge 80 133) = values81
  rw [row80_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask81_ok : rowMask 133 81 = 5844962044459002243347350741589622418125479274651358368927025254822408277714862386937084713708713090187229773150462348645548609801709879014941631108354701033429702325981338234719445919441970043525760890990818108116326075166379244740285885523614207777179149222483300913691585855901883182530834850862658415573739242515645320172842315615708617429058481543702018397170049605350855286176962944348870441944219720119315833882697880692026600418262289647403007 := by
  change seen (gridRow 133 81) (rowMask 133 80) = 5844962044459002243347350741589622418125479274651358368927025254822408277714862386937084713708713090187229773150462348645548609801709879014941631108354701033429702325981338234719445919441970043525760890990818108116326075166379244740285885523614207777179149222483300913691585855901883182530834850862658415573739242515645320172842315615708617429058481543702018397170049605350855286176962944348870441944219720119315833882697880692026600418262289647403007
  rw [row81_ok, mask80_ok]
  decide +kernel

def values82 : List ℕ := [0,6,19,36,54,71,88,106,123,141,159,177,195,213,232,251,270,289,308,327,346,365,384,403,422,442,461,480,499,518,537,556,574,592,610,628,646,664,682,700,718,736,753,770,787,804,821,837,853,869,885,901,917,933,949,966,983,999,1015,1031,1047,1062,1077,1092,1107,1122,1137,1151,1165,1179,1192,1205,1218,1231,1243,1256,1269,1281,1292,1303,1313,1322,1331,1339,1346,1353,1359,1365,1371,1377,1383,1388,1393,1397,1401,1405,1409,1413,1417,1421,1425,1428,1431,1434,1437,1440,1443,1446,1449,1452,1455,1458,1461,1464,1467,1470,1473,1476,1479,1482,1485,1488,1491,1494,1497,1500,1503,1506,1509,1512,1514,1516,1518,1520]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row82_ok : gridRow 133 82 = values82 := by
  change List.zipWith (· + ·) (gridRow 133 81) (edge 81 133) = values82
  rw [row81_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask82_ok : rowMask 133 82 = 49010568337603865277116178613513129323347043129141010415093908411264907581359260925621561952577404586222239087471230355014759802299078012081720052549421789977364112721549891528230755079505458014177346994408527017998635124575509172683844863665694141482127413380161179825690372287221701104117390249993824123196100578594319589533876650697495815661138275709494523896802678330877815187497399690594316984231826096277610823015394277836798252026656790705926377046015 := by
  change seen (gridRow 133 82) (rowMask 133 81) = 49010568337603865277116178613513129323347043129141010415093908411264907581359260925621561952577404586222239087471230355014759802299078012081720052549421789977364112721549891528230755079505458014177346994408527017998635124575509172683844863665694141482127413380161179825690372287221701104117390249993824123196100578594319589533876650697495815661138275709494523896802678330877815187497399690594316984231826096277610823015394277836798252026656790705926377046015
  rw [row82_ok, mask81_ok]
  decide +kernel

def values83 : List ℕ := [0,6,19,36,54,72,89,107,125,143,161,179,197,215,234,253,272,291,310,329,348,367,386,405,424,444,464,483,502,521,540,559,578,596,614,632,650,668,686,704,722,740,758,775,792,809,826,843,859,875,891,907,923,939,955,972,989,1006,1022,1038,1054,1070,1085,1100,1115,1130,1145,1160,1174,1188,1202,1215,1228,1241,1254,1267,1280,1293,1305,1316,1327,1337,1347,1356,1364,1371,1378,1384,1390,1396,1402,1408,1413,1418,1422,1426,1430,1434,1438,1442,1446,1450,1453,1456,1459,1462,1465,1468,1471,1474,1477,1480,1483,1486,1489,1492,1495,1498,1501,1504,1507,1510,1513,1516,1519,1522,1525,1528,1531,1534,1537,1539,1541,1543]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row83_ok : gridRow 133 83 = values83 := by
  change List.zipWith (· + ·) (gridRow 133 82) (edge 82 133) = values83
  rw [row82_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask83_ok : rowMask 133 83 = 410441819981895717694081052081597663888529764896659210981690760790851112243241232999740939252984174098331185828605023871546813781012793324919488671991535626481495639845658606060865448982198481600817136126001304636655411220655486938712142701275764772053163662307611339356913651571272742439571825327257835343593852046057086794516742960627274129660173246349544015956372158004929247411495778131955146635390041584146962982642258800480112248668519465244127013789237247999 := by
  change seen (gridRow 133 83) (rowMask 133 82) = 410441819981895717694081052081597663888529764896659210981690760790851112243241232999740939252984174098331185828605023871546813781012793324919488671991535626481495639845658606060865448982198481600817136126001304636655411220655486938712142701275764772053163662307611339356913651571272742439571825327257835343593852046057086794516742960627274129660173246349544015956372158004929247411495778131955146635390041584146962982642258800480112248668519465244127013789237247999
  rw [row83_ok, mask82_ok]
  decide +kernel

def values84 : List ℕ := [0,6,19,36,54,72,90,108,126,145,163,181,199,217,236,255,274,293,312,331,350,369,388,407,426,446,466,486,505,524,543,562,581,600,618,636,654,672,690,708,726,744,762,780,797,814,831,848,865,881,897,913,929,945,961,978,995,1012,1029,1045,1061,1077,1093,1108,1123,1138,1153,1168,1183,1197,1211,1225,1238,1251,1264,1278,1291,1304,1317,1329,1340,1351,1362,1372,1381,1389,1396,1403,1409,1415,1421,1427,1433,1438,1443,1447,1451,1455,1459,1463,1467,1471,1475,1478,1481,1484,1487,1490,1493,1496,1499,1502,1505,1508,1511,1514,1517,1520,1523,1526,1529,1532,1535,1538,1541,1544,1547,1550,1553,1556,1559,1562,1564,1566]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row84_ok : gridRow 133 84 = values84 := by
  change List.zipWith (· + ·) (gridRow 133 83) (edge 83 133) = values84
  rw [row83_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask84_ok : rowMask 133 84 = 3419927857690573564386730212782599413324734448427319553117445866632543119207188646928960066156054788934680764695659386646286778296860200230991447672958819840699189244288938337995209547386154796434475454747758388656247535127328859605813477798253400611005215592511482835656654070475454825405515508210589138801744283085666805385704728520502565294893574292234665148487127061791667149630707756465979408692074312537225449628131741621762909711332975018740667575575786410351788031 := by
  change seen (gridRow 133 84) (rowMask 133 83) = 3419927857690573564386730212782599413324734448427319553117445866632543119207188646928960066156054788934680764695659386646286778296860200230991447672958819840699189244288938337995209547386154796434475454747758388656247535127328859605813477798253400611005215592511482835656654070475454825405515508210589138801744283085666805385704728520502565294893574292234665148487127061791667149630707756465979408692074312537225449628131741621762909711332975018740667575575786410351788031
  rw [row84_ok, mask83_ok]
  decide +kernel

def values85 : List ℕ := [0,6,19,36,54,72,90,109,127,146,165,183,201,219,238,257,276,295,314,333,352,371,390,409,428,448,468,488,508,527,546,565,584,603,622,640,658,676,694,712,730,748,766,784,802,819,836,853,870,887,903,919,935,951,967,984,1001,1018,1035,1052,1068,1084,1100,1116,1131,1146,1161,1176,1191,1206,1220,1234,1248,1261,1274,1288,1302,1315,1328,1341,1353,1364,1376,1387,1397,1406,1414,1421,1428,1434,1440,1446,1452,1458,1463,1468,1472,1476,1480,1484,1488,1492,1496,1500,1503,1506,1509,1512,1515,1518,1521,1524,1527,1530,1533,1536,1539,1542,1545,1548,1551,1554,1557,1560,1563,1566,1569,1572,1575,1578,1581,1584,1587,1589]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row85_ok : gridRow 133 85 = values85 := by
  change List.zipWith (· + ·) (gridRow 133 84) (edge 84 133) = values85
  rw [row84_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask85_ok : rowMask 133 85 = 27913069211746675040516878153621761860184689076325466231405604967019119156021901836792273964523810076125171393485139386380796872761766314618955042225147752792154823388277722988990249228784821289634016850500229737127276829935303913477033519836163013163697325933563374853937903922115707284793891244745240330109704165792044913426320860824592658318194256021504860357825701616242317838551604433915707861115426808137862975752164589114161997868023106736435536067227509261121599733497855 := by
  change seen (gridRow 133 85) (rowMask 133 84) = 27913069211746675040516878153621761860184689076325466231405604967019119156021901836792273964523810076125171393485139386380796872761766314618955042225147752792154823388277722988990249228784821289634016850500229737127276829935303913477033519836163013163697325933563374853937903922115707284793891244745240330109704165792044913426320860824592658318194256021504860357825701616242317838551604433915707861115426808137862975752164589114161997868023106736435536067227509261121599733497855
  rw [row85_ok, mask84_ok]
  decide +kernel

def values86 : List ℕ := [0,7,20,37,55,73,91,110,129,148,167,186,204,222,241,260,279,298,317,336,355,374,393,412,431,451,471,491,511,531,550,569,588,607,626,645,663,681,699,717,735,753,771,789,807,825,842,859,876,893,910,926,942,958,974,991,1008,1025,1042,1059,1076,1092,1108,1124,1140,1155,1170,1185,1200,1215,1230,1244,1258,1272,1285,1299,1313,1327,1340,1353,1366,1378,1390,1402,1413,1423,1432,1440,1447,1454,1460,1466,1472,1478,1484,1489,1494,1498,1502,1506,1510,1514,1518,1522,1526,1529,1532,1535,1538,1541,1544,1547,1550,1553,1556,1559,1562,1565,1568,1571,1574,1577,1580,1583,1586,1589,1592,1595,1598,1601,1604,1607,1610,1613]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row86_ok : gridRow 133 86 = values86 := by
  change List.zipWith (· + ·) (gridRow 133 85) (edge 85 133) = values86
  rw [row85_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask86_ok : rowMask 133 86 = 416269852809024061174997291694954328561010173668474162702935421224938234717634010973146308997574338967602978908878183597641669482100916501733437596893986531037252348068915474030242408961936931199829777919067531566793582643769502790675412586440075263098325486861944980169939888948820443988150507890130876796926394659521163782373628026108473517181829803916715805629290958641737461884045564932595454417674343248375214388316339134459791816188870413213974910491375183578078514250623500681215 := by
  change seen (gridRow 133 86) (rowMask 133 85) = 416269852809024061174997291694954328561010173668474162702935421224938234717634010973146308997574338967602978908878183597641669482100916501733437596893986531037252348068915474030242408961936931199829777919067531566793582643769502790675412586440075263098325486861944980169939888948820443988150507890130876796926394659521163782373628026108473517181829803916715805629290958641737461884045564932595454417674343248375214388316339134459791816188870413213974910491375183578078514250623500681215
  rw [row86_ok, mask85_ok]
  decide +kernel

def values87 : List ℕ := [0,7,21,38,56,74,92,111,130,150,169,188,207,225,244,263,282,301,320,339,358,377,396,415,434,454,474,494,514,534,554,573,592,611,630,649,668,686,704,722,740,758,776,794,812,830,848,865,882,899,916,933,949,965,981,998,1015,1032,1049,1066,1083,1100,1116,1132,1148,1164,1179,1194,1209,1224,1239,1254,1268,1282,1296,1310,1324,1338,1352,1365,1378,1391,1404,1416,1428,1439,1449,1458,1466,1473,1480,1486,1492,1498,1504,1510,1515,1520,1524,1528,1532,1536,1540,1544,1548,1552,1555,1558,1561,1564,1567,1570,1573,1576,1579,1582,1585,1588,1591,1594,1597,1600,1603,1606,1609,1612,1615,1618,1621,1624,1627,1630,1633,1636]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row87_ok : gridRow 133 87 = values87 := by
  change List.zipWith (· + ·) (gridRow 133 86) (edge 86 133) = values87
  rw [row86_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask87_ok : rowMask 133 87 = 3491924981668718267479861469559152188946590120936490948068082012039998375768645083241020998579406432269805327610047772479635760209412710414311188606009113672754576513590148204380613034087408833655846068267323952447975184149461494754706477592585896055332864413730053844828071269587169981682316695250538475891086078105835622543595817123223044075898324240329879730584048043486164847789364646804121383929405357905459681455199376503155695782446737571566914349339475363611186319209332063886741864447 := by
  change seen (gridRow 133 87) (rowMask 133 86) = 3491924981668718267479861469559152188946590120936490948068082012039998375768645083241020998579406432269805327610047772479635760209412710414311188606009113672754576513590148204380613034087408833655846068267323952447975184149461494754706477592585896055332864413730053844828071269587169981682316695250538475891086078105835622543595817123223044075898324240329879730584048043486164847789364646804121383929405357905459681455199376503155695782446737571566914349339475363611186319209332063886741864447
  rw [row87_ok, mask86_ok]
  decide +kernel

def values88 : List ℕ := [0,7,21,39,57,75,93,112,131,151,171,190,209,228,247,266,285,304,323,342,361,380,399,418,437,457,477,497,517,537,557,577,596,615,634,653,672,691,709,727,745,763,781,799,817,835,853,871,888,905,922,939,956,972,988,1005,1022,1039,1056,1073,1090,1107,1124,1140,1156,1172,1188,1203,1218,1233,1248,1263,1278,1292,1306,1321,1335,1349,1363,1377,1390,1403,1417,1430,1442,1454,1465,1475,1484,1492,1499,1506,1512,1518,1524,1530,1536,1541,1546,1550,1554,1558,1562,1566,1570,1574,1578,1581,1584,1587,1590,1593,1596,1599,1602,1605,1608,1611,1614,1617,1620,1623,1626,1629,1632,1635,1638,1641,1644,1647,1650,1653,1656,1659]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row88_ok : gridRow 133 88 = values88 := by
  change List.zipWith (· + ·) (gridRow 133 87) (edge 87 133) = values88
  rw [row87_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask88_ok : rowMask 133 88 = 29292389836626427644443486303189002799704349807391155179391644329715698605923451752061776037537568092740416419355936892576188000724085556028246212849436052546247490037283320782306715163515301815803623044046868781557189104352332226425529415273607114194796935449838732021388777102439178210356237351286273966055815472700055185241424522911435868523266019063294160672184319105795308814068387800043801803565457521109251059706667981972168660925346408115743532118700672149922111284107874475340850068929380351 := by
  change seen (gridRow 133 88) (rowMask 133 87) = 29292389836626427644443486303189002799704349807391155179391644329715698605923451752061776037537568092740416419355936892576188000724085556028246212849436052546247490037283320782306715163515301815803623044046868781557189104352332226425529415273607114194796935449838732021388777102439178210356237351286273966055815472700055185241424522911435868523266019063294160672184319105795308814068387800043801803565457521109251059706667981972168660925346408115743532118700672149922111284107874475340850068929380351
  rw [row88_ok, mask87_ok]
  decide +kernel

def values89 : List ℕ := [0,7,21,39,58,76,94,113,132,152,172,192,211,230,250,269,288,307,326,345,364,383,402,421,440,460,480,500,520,540,560,580,600,619,638,657,676,695,714,732,750,768,786,804,822,840,858,876,894,911,928,945,962,979,995,1012,1029,1046,1063,1080,1097,1114,1131,1148,1164,1180,1196,1212,1227,1242,1257,1272,1287,1302,1316,1331,1346,1360,1374,1388,1402,1415,1429,1443,1456,1468,1480,1491,1501,1510,1518,1525,1532,1538,1544,1550,1556,1562,1567,1572,1576,1580,1584,1588,1592,1596,1600,1604,1607,1610,1613,1616,1619,1622,1625,1628,1631,1634,1637,1640,1643,1646,1649,1652,1655,1658,1661,1664,1667,1670,1673,1676,1679,1682]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row89_ok : gridRow 133 89 = values89 := by
  change List.zipWith (· + ·) (gridRow 133 88) (edge 88 133) = values89
  rw [row88_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask89_ok : rowMask 133 89 = 245722375722643143949599784750821860033011309441277646397302914572180202787021905976658397859791703848930082092225582547069980743622754638147257139221001193957468414039980018754563792895849035140294592588660134455629800095239691728652032651921310577706276600937411972447387427788345610746873105392398996004560608962677399656753796860053375609720295825447678148161986459113552447626797177304452192515174976337426545825195525719696704845298093654781614872966935001349571665462917761480209188683820054955950079 := by
  change seen (gridRow 133 89) (rowMask 133 88) = 245722375722643143949599784750821860033011309441277646397302914572180202787021905976658397859791703848930082092225582547069980743622754638147257139221001193957468414039980018754563792895849035140294592588660134455629800095239691728652032651921310577706276600937411972447387427788345610746873105392398996004560608962677399656753796860053375609720295825447678148161986459113552447626797177304452192515174976337426545825195525719696704845298093654781614872966935001349571665462917761480209188683820054955950079
  rw [row89_ok, mask88_ok]
  decide +kernel

def values90 : List ℕ := [0,7,21,39,58,77,95,114,133,153,173,193,213,232,252,272,291,310,329,348,367,386,405,424,443,463,483,503,523,543,563,583,603,623,642,661,680,699,718,737,755,773,791,809,827,845,863,881,899,917,934,951,968,985,1002,1019,1036,1053,1070,1087,1104,1121,1138,1155,1172,1188,1204,1220,1236,1251,1266,1281,1296,1311,1326,1341,1356,1371,1385,1399,1413,1427,1441,1455,1469,1482,1494,1506,1517,1527,1536,1544,1551,1558,1564,1570,1576,1582,1588,1593,1598,1602,1606,1610,1614,1618,1622,1626,1630,1633,1636,1639,1642,1645,1648,1651,1654,1657,1660,1663,1666,1669,1672,1675,1678,1681,1684,1687,1690,1693,1696,1699,1702,1705]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row90_ok : gridRow 133 90 = values90 := by
  change List.zipWith (· + ·) (gridRow 133 89) (edge 89 133) = values90
  rw [row89_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask90_ok : rowMask 133 90 = 2061268686765970058480764351159022261647964569858580206987329337820239241313289992434635671252798462336525523702583253044027099536029259784283936580389136526160299277359437838469539643135886004433422547575769005559790405826239556909387065721193516004439244259725851418779120058754099373683606604932611254575973083542254178041777283766719802829025942862795308300273070500827321358706805562546132955652693283275297873910915300348146568620021389727695665666913168175546621016833399005455147435235733452362425988808703 := by
  change seen (gridRow 133 90) (rowMask 133 89) = 2061268686765970058480764351159022261647964569858580206987329337820239241313289992434635671252798462336525523702583253044027099536029259784283936580389136526160299277359437838469539643135886004433422547575769005559790405826239556909387065721193516004439244259725851418779120058754099373683606604932611254575973083542254178041777283766719802829025942862795308300273070500827321358706805562546132955652693283275297873910915300348146568620021389727695665666913168175546621016833399005455147435235733452362425988808703
  rw [row90_ok, mask89_ok]
  decide +kernel

def values91 : List ℕ := [0,7,21,39,58,77,96,115,134,154,174,194,214,234,254,274,294,313,332,351,370,389,408,427,446,466,486,506,526,546,566,586,606,626,646,665,684,703,722,741,760,778,796,814,832,850,868,886,904,922,940,957,974,991,1008,1026,1043,1060,1077,1094,1111,1128,1145,1162,1179,1196,1212,1228,1244,1260,1275,1290,1305,1320,1335,1351,1366,1381,1396,1410,1424,1438,1453,1467,1481,1495,1508,1520,1532,1543,1553,1562,1570,1577,1584,1590,1596,1602,1608,1614,1619,1624,1628,1632,1636,1640,1644,1648,1652,1656,1659,1662,1665,1668,1671,1674,1677,1680,1683,1686,1689,1692,1695,1698,1701,1704,1707,1710,1713,1716,1719,1722,1725,1728]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row91_ok : gridRow 133 91 = values91 := by
  change List.zipWith (· + ·) (gridRow 133 90) (edge 90 133) = values91
  rw [row90_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask91_ok : rowMask 133 91 = 17291174995954510560332207682247383416238208774597880181978578979616491678326409709312860052547845235597189420410555127982942924281562795258284757450672209780181170405377629411788433620702518125278420216313620299261715375654321396011434672357430906469342136898454489888799163968268046392663727616485150365729084170553934199046134298252843514166202074334715851950939957047881368097393043661530171449956382946042961144654381587465429232672118202342960790471582240945966565575273019952714919532433288391554062396547001221119 := by
  change seen (gridRow 133 91) (rowMask 133 90) = 17291174995954510560332207682247383416238208774597880181978578979616491678326409709312860052547845235597189420410555127982942924281562795258284757450672209780181170405377629411788433620702518125278420216313620299261715375654321396011434672357430906469342136898454489888799163968268046392663727616485150365729084170553934199046134298252843514166202074334715851950939957047881368097393043661530171449956382946042961144654381587465429232672118202342960790471582240945966565575273019952714919532433288391554062396547001221119
  rw [row91_ok, mask90_ok]
  decide +kernel

def values92 : List ℕ := [0,7,21,39,58,77,96,116,135,155,175,195,215,235,256,276,296,316,335,354,373,392,411,430,449,469,489,509,529,549,569,589,609,629,649,669,688,707,726,745,764,783,801,819,837,855,873,891,909,927,945,963,980,997,1014,1032,1050,1067,1084,1101,1118,1135,1152,1169,1186,1203,1220,1236,1252,1268,1284,1299,1314,1329,1344,1360,1376,1391,1406,1421,1435,1449,1464,1479,1493,1507,1521,1534,1546,1558,1569,1579,1588,1596,1603,1610,1616,1622,1628,1634,1640,1645,1650,1654,1658,1662,1666,1670,1674,1678,1682,1685,1688,1691,1694,1697,1700,1703,1706,1709,1712,1715,1718,1721,1724,1727,1730,1733,1736,1739,1742,1745,1748,1751]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row92_ok : gridRow 133 92 = values92 := by
  change List.zipWith (· + ·) (gridRow 133 91) (edge 91 133) = values92
  rw [row91_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask92_ok : rowMask 133 92 = 145048888900463974922487240020961858504523168032261974643222352460054936767672563830634304795418820842187129205430010862672729409268993976241356683547365364071603910929407254504564946013858005351929435181749659940472389441225848579754220261732915861970778081568140937121699106595249684414618317210067017393465397991621799172929970543230944230373843597914476751131521898225155222357723301381234218313755237993523607025291925710769743345892000721161602818374371232679094925700246480488435003514740112769221801676618304177051795455 := by
  change seen (gridRow 133 92) (rowMask 133 91) = 145048888900463974922487240020961858504523168032261974643222352460054936767672563830634304795418820842187129205430010862672729409268993976241356683547365364071603910929407254504564946013858005351929435181749659940472389441225848579754220261732915861970778081568140937121699106595249684414618317210067017393465397991621799172929970543230944230373843597914476751131521898225155222357723301381234218313755237993523607025291925710769743345892000721161602818374371232679094925700246480488435003514740112769221801676618304177051795455
  rw [row92_ok, mask91_ok]
  decide +kernel

def values93 : List ℕ := [0,7,21,39,58,77,96,116,136,156,176,196,216,236,257,278,298,318,338,357,376,395,414,433,452,472,492,512,532,552,572,592,612,632,652,672,692,711,730,749,768,787,806,824,842,860,878,896,914,932,950,968,986,1003,1020,1038,1056,1074,1091,1108,1125,1142,1159,1176,1193,1210,1227,1244,1260,1276,1292,1308,1323,1338,1353,1369,1385,1401,1416,1431,1446,1460,1475,1490,1505,1519,1533,1547,1560,1572,1584,1595,1605,1614,1622,1629,1636,1642,1648,1654,1660,1666,1671,1676,1680,1684,1688,1692,1696,1700,1704,1708,1711,1714,1717,1720,1723,1726,1729,1732,1735,1738,1741,1744,1747,1750,1753,1756,1759,1762,1765,1768,1771,1774]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row93_ok : gridRow 133 93 = values93 := by
  change List.zipWith (· + ·) (gridRow 133 92) (edge 92 133) = values93
  rw [row92_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask93_ok : rowMask 133 93 = 1216758269821543303746575841537760813945911083540777058587932337260625526020989953260386306096061139602883605644365088421368190938419688118332114041805998390570828871951616547888258942452614810323134261474983779193420398968952430491917772722866109581047065296070036854936997703777093602402546833443136279241716139623179243356136053676687444451222972087341710524040571376678089913152971432740268591393443546753900439365274873907791846293840365650350582736860985255554390748320719211183752906894784833510766460843155143811007465331359743 := by
  change seen (gridRow 133 93) (rowMask 133 92) = 1216758269821543303746575841537760813945911083540777058587932337260625526020989953260386306096061139602883605644365088421368190938419688118332114041805998390570828871951616547888258942452614810323134261474983779193420398968952430491917772722866109581047065296070036854936997703777093602402546833443136279241716139623179243356136053676687444451222972087341710524040571376678089913152971432740268591393443546753900439365274873907791846293840365650350582736860985255554390748320719211183752906894784833510766460843155143811007465331359743
  rw [row93_ok, mask92_ok]
  decide +kernel

def values94 : List ℕ := [0,7,21,39,58,77,96,116,136,157,177,197,217,237,258,279,300,320,340,360,379,398,417,436,455,475,495,515,535,555,575,595,615,635,655,675,695,715,734,753,772,791,810,829,847,865,883,901,919,937,955,973,991,1009,1026,1044,1062,1080,1098,1115,1132,1149,1166,1183,1200,1217,1234,1251,1268,1284,1300,1316,1332,1347,1362,1378,1394,1410,1426,1441,1456,1471,1486,1501,1516,1531,1545,1559,1573,1586,1598,1610,1621,1631,1640,1648,1655,1662,1668,1674,1680,1686,1692,1697,1702,1706,1710,1714,1718,1722,1726,1730,1734,1737,1740,1743,1746,1749,1752,1755,1758,1761,1764,1767,1770,1773,1776,1779,1782,1785,1788,1791,1794,1797]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row94_ok : gridRow 133 94 = values94 := by
  change List.zipWith (· + ·) (gridRow 133 93) (edge 93 133) = values94
  rw [row93_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask94_ok : rowMask 133 94 = 10206908156291156730033917866387591899392441191564036623964856157964821952081539203206409872116429761453120216093480909265930876048441534673198212454430144313860281819975724693202205492134580986977623697183821433753347038820201392459558096282216867927865143133502630622385091147149274896574045219018985699875847561377581181114255393326328912089497866286285134764204516944548720436392549973119000898747609484245845706719766410823336400186547409755413011394184437488762089241580231360698004342957395814751341624278016830915901452526727183990783 := by
  change seen (gridRow 133 94) (rowMask 133 93) = 10206908156291156730033917866387591899392441191564036623964856157964821952081539203206409872116429761453120216093480909265930876048441534673198212454430144313860281819975724693202205492134580986977623697183821433753347038820201392459558096282216867927865143133502630622385091147149274896574045219018985699875847561377581181114255393326328912089497866286285134764204516944548720436392549973119000898747609484245845706719766410823336400186547409755413011394184437488762089241580231360698004342957395814751341624278016830915901452526727183990783
  rw [row94_ok, mask93_ok]
  decide +kernel

def values95 : List ℕ := [0,7,21,39,58,77,96,116,136,157,178,198,218,238,259,280,301,322,342,362,382,401,420,439,458,478,498,518,538,558,578,598,618,638,658,678,698,718,738,757,776,795,814,833,852,870,888,906,924,942,960,978,996,1014,1032,1050,1068,1086,1104,1122,1139,1156,1173,1190,1207,1224,1241,1258,1275,1292,1308,1324,1340,1356,1371,1387,1403,1419,1435,1451,1466,1481,1497,1512,1527,1542,1557,1571,1585,1599,1612,1624,1636,1647,1657,1666,1674,1681,1688,1694,1700,1706,1712,1718,1723,1728,1732,1736,1740,1744,1748,1752,1756,1760,1763,1766,1769,1772,1775,1778,1781,1784,1787,1790,1793,1796,1799,1802,1805,1808,1811,1814,1817,1820]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row95_ok : gridRow 133 95 = values95 := by
  change List.zipWith (· + ·) (gridRow 133 94) (edge 94 133) = values95
  rw [row94_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask95_ok : rowMask 133 95 = 85621751415129247666693626754163491142957406244373190965680501111775619371042504147102294529803705063284741905298695191213640401027712153388711428240731971755629886684070129622562470271809558969129685365583773517973052008399621368805488463147284100808329988913819346902109202498403684577914070401406219652348806338531859132088427746052289663941057138560027247239092757545606795591499715313222102924348984343833819033430274826220416325733191171263188464104691098258997228086097733907629194163237871770684902005720976111496664841995635819155394920447 := by
  change seen (gridRow 133 95) (rowMask 133 94) = 85621751415129247666693626754163491142957406244373190965680501111775619371042504147102294529803705063284741905298695191213640401027712153388711428240731971755629886684070129622562470271809558969129685365583773517973052008399621368805488463147284100808329988913819346902109202498403684577914070401406219652348806338531859132088427746052289663941057138560027247239092757545606795591499715313222102924348984343833819033430274826220416325733191171263188464104691098258997228086097733907629194163237871770684902005720976111496664841995635819155394920447
  rw [row95_ok, mask94_ok]
  decide +kernel

def values96 : List ℕ := [0,7,21,39,58,77,96,116,136,157,178,199,219,239,260,281,302,323,344,364,384,404,423,442,461,481,501,521,541,561,581,601,621,641,661,681,701,721,741,761,780,799,818,837,856,875,893,911,929,947,965,983,1001,1019,1037,1056,1074,1092,1110,1128,1146,1163,1180,1197,1214,1231,1248,1265,1282,1299,1316,1332,1348,1364,1380,1396,1412,1428,1444,1460,1476,1491,1507,1523,1538,1553,1568,1583,1597,1611,1625,1638,1650,1662,1673,1683,1692,1700,1707,1714,1720,1726,1732,1738,1744,1749,1754,1758,1762,1766,1770,1774,1778,1782,1786,1789,1792,1795,1798,1801,1804,1807,1810,1813,1816,1819,1822,1825,1828,1831,1834,1837,1840,1843]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row96_ok : gridRow 133 96 = values96 := by
  change List.zipWith (· + ·) (gridRow 133 95) (edge 95 133) = values96
  rw [row95_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask96_ok : rowMask 133 96 = 718247308894964527465699843933445892544842469440913798736794639895417581622377805664656757658088036241018397741786281311882997237171998638479380593767673700219913001991882424422907276421497835636923692038728629548565720557346683210818576510109058607737590660917066112570838191386161192894713297474868252611342114264835101690579093222575686468766360498646456911952324085246623136855948006693483122725763623587725088800480471766333646168693408637902263186165132185800086963805073497655762271704411131289457506658512279818426693712588657700003316520695365631 := by
  change seen (gridRow 133 96) (rowMask 133 95) = 718247308894964527465699843933445892544842469440913798736794639895417581622377805664656757658088036241018397741786281311882997237171998638479380593767673700219913001991882424422907276421497835636923692038728629548565720557346683210818576510109058607737590660917066112570838191386161192894713297474868252611342114264835101690579093222575686468766360498646456911952324085246623136855948006693483122725763623587725088800480471766333646168693408637902263186165132185800086963805073497655762271704411131289457506658512279818426693712588657700003316520695365631
  rw [row96_ok, mask95_ok]
  decide +kernel

def values97 : List ℕ := [0,7,21,39,59,78,97,117,137,158,179,200,221,241,262,283,304,325,346,367,387,407,427,446,465,485,505,525,545,565,585,605,625,645,665,685,705,725,745,765,785,804,823,842,861,880,899,917,935,953,971,989,1007,1025,1043,1062,1081,1099,1117,1135,1153,1171,1188,1205,1222,1239,1256,1273,1290,1307,1324,1341,1357,1373,1389,1406,1422,1438,1454,1470,1486,1502,1518,1534,1550,1565,1580,1595,1610,1624,1638,1652,1665,1677,1689,1700,1710,1719,1727,1734,1741,1747,1753,1759,1765,1771,1776,1781,1785,1789,1793,1797,1801,1805,1809,1813,1816,1819,1822,1825,1828,1831,1834,1837,1840,1843,1846,1849,1852,1855,1858,1861,1864,1867]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row97_ok : gridRow 133 97 = values97 := by
  change List.zipWith (· + ·) (gridRow 133 96) (edge 96 133) = values97
  rw [row96_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask97_ok : rowMask 133 97 = 12050188806255009068485764517823166439072632540238815666345096720577664404080969021884128807562644421615899719181518675128240135042272249282886062525225529298452630954752813256238553574293509537212330229028027812617243874434115389786515007108951334838237606663817092677965068533408405905723213413119059644978981059632094499934412321794033203120749141782856036757894745709675867819271373136545396391020046900438085645854173890196925508609305318122077099919052422522700681779049317102669579743516151550687520832308250507402576622457217656172784077733348932346445823 := by
  change seen (gridRow 133 97) (rowMask 133 96) = 12050188806255009068485764517823166439072632540238815666345096720577664404080969021884128807562644421615899719181518675128240135042272249282886062525225529298452630954752813256238553574293509537212330229028027812617243874434115389786515007108951334838237606663817092677965068533408405905723213413119059644978981059632094499934412321794033203120749141782856036757894745709675867819271373136545396391020046900438085645854173890196925508609305318122077099919052422522700681779049317102669579743516151550687520832308250507402576622457217656172784077733348932346445823
  rw [row97_ok, mask96_ok]
  decide +kernel

def values98 : List ℕ := [0,7,21,39,59,79,98,118,138,159,180,201,222,243,264,285,306,327,348,369,390,410,430,450,469,489,509,529,549,569,589,609,629,649,669,689,709,729,749,769,789,809,828,847,866,885,904,923,941,959,977,995,1013,1031,1049,1068,1087,1106,1124,1142,1160,1178,1196,1213,1230,1247,1264,1281,1298,1315,1332,1349,1366,1382,1398,1415,1432,1448,1464,1480,1496,1512,1529,1545,1561,1577,1592,1607,1622,1637,1651,1665,1679,1692,1704,1716,1727,1737,1746,1754,1761,1768,1774,1780,1786,1792,1798,1803,1808,1812,1816,1820,1824,1828,1832,1836,1840,1843,1846,1849,1852,1855,1858,1861,1864,1867,1870,1873,1876,1879,1882,1885,1888,1891]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row98_ok : gridRow 133 98 = values98 := by
  change List.zipWith (· + ·) (gridRow 133 97) (edge 97 133) = values98
  rw [row97_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask98_ok : rowMask 133 98 = 202168620443321006333636148051344353304269567349405774025347920048952711215370641136096279885503864849575746349793867073988240154674278378109257744197212631003443478278760216748075793092211026654666980252728787716368778789460372576855433100317960662174445147031833490323060721577322337376546455920613418054826230204790924778833544912792205817853269806802815657376842806078091967768986255314998853274485373090973671337727264228851419985812317873549472636303302354482423739069326716134736251040155280498539762563865461118200673516483069100610909675859585161565316711448575 := by
  change seen (gridRow 133 98) (rowMask 133 97) = 202168620443321006333636148051344353304269567349405774025347920048952711215370641136096279885503864849575746349793867073988240154674278378109257744197212631003443478278760216748075793092211026654666980252728787716368778789460372576855433100317960662174445147031833490323060721577322337376546455920613418054826230204790924778833544912792205817853269806802815657376842806078091967768986255314998853274485373090973671337727264228851419985812317873549472636303302354482423739069326716134736251040155280498539762563865461118200673516483069100610909675859585161565316711448575
  rw [row98_ok, mask97_ok]
  decide +kernel

def values99 : List ℕ := [0,7,21,39,59,79,99,119,139,160,181,202,223,244,266,287,308,329,350,371,392,413,433,453,473,493,513,533,553,573,593,613,633,653,673,693,713,733,753,773,793,813,833,852,871,890,909,928,947,965,983,1001,1019,1037,1055,1074,1093,1112,1131,1149,1167,1185,1203,1221,1238,1255,1272,1289,1306,1323,1340,1357,1374,1391,1407,1424,1441,1458,1474,1490,1506,1522,1539,1556,1572,1588,1604,1619,1634,1649,1664,1678,1692,1706,1719,1731,1743,1754,1764,1773,1781,1788,1795,1801,1807,1813,1819,1825,1830,1835,1839,1843,1847,1851,1855,1859,1863,1867,1870,1873,1876,1879,1882,1885,1888,1891,1894,1897,1900,1903,1906,1909,1912,1915]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row99_ok : gridRow 133 99 = values99 := by
  change List.zipWith (· + ·) (gridRow 133 98) (edge 98 133) = values99
  rw [row98_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask99_ok : rowMask 133 99 = 3391826613599612893405354113434944315467613639139140977052323002423223568167959637928090390003733071443778484427522761340705023919542437502665717490835655257201202412335787548221870090774593378104787349678017672276917106908597060805495170255980268960386713379177932376476436396910000359971276091973195511013656834004671233620272438278738506240123163878614678376412687645630802929218540961119527820594681023106155697743755545658595384201634309352774822923499069110189050099876871537360690487347729844491220504470516795392330591807342370358473615998425451363697056266130089312255 := by
  change seen (gridRow 133 99) (rowMask 133 98) = 3391826613599612893405354113434944315467613639139140977052323002423223568167959637928090390003733071443778484427522761340705023919542437502665717490835655257201202412335787548221870090774593378104787349678017672276917106908597060805495170255980268960386713379177932376476436396910000359971276091973195511013656834004671233620272438278738506240123163878614678376412687645630802929218540961119527820594681023106155697743755545658595384201634309352774822923499069110189050099876871537360690487347729844491220504470516795392330591807342370358473615998425451363697056266130089312255
  rw [row99_ok, mask98_ok]
  decide +kernel

def values100 : List ℕ := [0,7,21,39,59,79,99,120,140,161,182,203,224,245,267,289,310,331,352,373,394,415,436,456,476,497,517,537,557,577,597,617,637,657,677,697,717,737,757,777,797,817,837,857,876,895,914,933,952,971,989,1007,1025,1043,1061,1080,1099,1118,1137,1156,1174,1192,1210,1228,1246,1263,1280,1297,1314,1331,1348,1365,1382,1399,1416,1433,1450,1467,1484,1500,1516,1532,1549,1566,1583,1599,1615,1631,1646,1661,1676,1691,1705,1719,1733,1746,1758,1770,1781,1791,1800,1808,1815,1822,1828,1834,1840,1846,1852,1857,1862,1866,1870,1874,1878,1882,1886,1890,1894,1897,1900,1903,1906,1909,1912,1915,1918,1921,1924,1927,1930,1933,1936,1939]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row100_ok : gridRow 133 100 = values100 := by
  change List.zipWith (· + ·) (gridRow 133 99) (edge 99 133) = values100
  rw [row99_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask100_ok : rowMask 133 100 = 56905407730909325278844940960153655942198625821013194728577490482509352427352474067636071227601173115011044610076145507423757031666908633287416148310112434478928601260010965468702950660909691945576528641175231457084947209589418034836430081564312777477566519332448286500911295207317078695446133758542017484568271756134293993677201128519209058073077487417324743279793328507010733195015238541533094005787227153744136229502478092572378234772916516746616877396258369133693667954388612378122959257628975227304840557708739317170377780912183407446068923102600013006597419081983995293412098047 := by
  change seen (gridRow 133 100) (rowMask 133 99) = 56905407730909325278844940960153655942198625821013194728577490482509352427352474067636071227601173115011044610076145507423757031666908633287416148310112434478928601260010965468702950660909691945576528641175231457084947209589418034836430081564312777477566519332448286500911295207317078695446133758542017484568271756134293993677201128519209058073077487417324743279793328507010733195015238541533094005787227153744136229502478092572378234772916516746616877396258369133693667954388612378122959257628975227304840557708739317170377780912183407446068923102600013006597419081983995293412098047
  rw [row100_ok, mask99_ok]
  decide +kernel

def values101 : List ℕ := [0,7,21,39,59,79,99,120,141,162,183,204,225,246,268,290,312,333,354,375,396,417,438,459,479,500,521,541,561,581,601,621,641,661,681,701,721,741,761,781,801,821,841,861,881,900,919,938,957,976,995,1013,1031,1049,1067,1086,1105,1124,1143,1162,1181,1199,1217,1235,1253,1271,1288,1305,1322,1339,1356,1373,1390,1407,1424,1442,1459,1476,1493,1510,1526,1542,1559,1576,1593,1610,1626,1642,1658,1673,1688,1703,1718,1732,1746,1760,1773,1785,1797,1808,1818,1827,1835,1842,1849,1855,1861,1867,1873,1879,1884,1889,1893,1897,1901,1905,1909,1913,1917,1921,1924,1927,1930,1933,1936,1939,1942,1945,1948,1951,1954,1957,1960,1963]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row101_ok : gridRow 133 101 = values101 := by
  change List.zipWith (· + ·) (gridRow 133 100) (edge 100 133) = values101
  rw [row100_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask101_ok : rowMask 133 101 = 954714317069546665998503383173941059633438029363877887152781076669875655815759417346269509642997558388451893507619708168688471271818268930641979170726307292507805204267293904772579130214796969738350188213082074090387307251247940869788605088398417894026041166927681329815557253629495266051880773599530443827883418804223182823730014793470661669819703070725450149388855819243014304907428049923900098938336810900485599778791483876632976709934731279340369806898847024208012702708795011640474951790844372700660858050466032749799971956173812295694193783110024238739973359446095929173459112686518271 := by
  change seen (gridRow 133 101) (rowMask 133 100) = 954714317069546665998503383173941059633438029363877887152781076669875655815759417346269509642997558388451893507619708168688471271818268930641979170726307292507805204267293904772579130214796969738350188213082074090387307251247940869788605088398417894026041166927681329815557253629495266051880773599530443827883418804223182823730014793470661669819703070725450149388855819243014304907428049923900098938336810900485599778791483876632976709934731279340369806898847024208012702708795011640474951790844372700660858050466032749799971956173812295694193783110024238739973359446095929173459112686518271
  rw [row101_ok, mask100_ok]
  decide +kernel

def values102 : List ℕ := [0,7,21,39,59,79,99,120,141,163,184,205,226,247,269,291,313,335,356,377,398,419,440,461,482,503,524,545,565,585,605,625,645,665,685,705,725,745,765,785,805,825,845,865,885,905,924,943,962,981,1000,1019,1037,1055,1073,1092,1111,1130,1149,1168,1187,1206,1224,1242,1260,1278,1296,1313,1330,1347,1364,1381,1398,1415,1432,1450,1468,1485,1502,1519,1536,1552,1569,1586,1603,1620,1637,1653,1669,1685,1700,1715,1730,1745,1759,1773,1787,1800,1812,1824,1835,1845,1854,1862,1869,1876,1882,1888,1894,1900,1906,1911,1916,1920,1924,1928,1932,1936,1940,1944,1948,1951,1954,1957,1960,1963,1966,1969,1972,1975,1978,1981,1984,1987]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row102_ok : gridRow 133 102 = values102 := by
  change List.zipWith (· + ·) (gridRow 133 101) (edge 101 133) = values102
  rw [row101_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask102_ok : rowMask 133 102 = 16017448315769753118181358187411791577733100601685138802855702660387832242965228536507769440809896044285251398752238374167867724434556709399459274142417386405792214646504442992199396280592023749007879295199870887039437054048301177530003321935124371000122991504042710865984507474150741004860300284207170187543120053469258685167575418984989891587028179088213417074384650470070264978584550602022279322103536448259650824380369130483353311323031008748734632132286973674873827378382019758694860397860981271610298037720138933740461940671504339904308864590937253801605677503310329791115637054538471213891583 := by
  change seen (gridRow 133 102) (rowMask 133 101) = 16017448315769753118181358187411791577733100601685138802855702660387832242965228536507769440809896044285251398752238374167867724434556709399459274142417386405792214646504442992199396280592023749007879295199870887039437054048301177530003321935124371000122991504042710865984507474150741004860300284207170187543120053469258685167575418984989891587028179088213417074384650470070264978584550602022279322103536448259650824380369130483353311323031008748734632132286973674873827378382019758694860397860981271610298037720138933740461940671504339904308864590937253801605677503310329791115637054538471213891583
  rw [row102_ok, mask101_ok]
  decide +kernel

def values103 : List ℕ := [0,7,21,39,59,79,99,120,141,163,185,206,227,248,270,292,314,336,358,379,400,421,442,463,484,506,527,548,569,589,609,629,649,669,689,709,729,749,769,789,809,829,849,869,889,909,929,948,967,986,1005,1024,1043,1061,1079,1098,1117,1136,1155,1174,1193,1212,1231,1249,1267,1285,1303,1321,1338,1355,1372,1389,1406,1423,1440,1458,1476,1494,1511,1528,1545,1562,1579,1596,1613,1630,1647,1664,1680,1696,1712,1727,1742,1757,1772,1786,1800,1814,1827,1839,1851,1862,1872,1881,1889,1896,1903,1909,1915,1921,1927,1933,1938,1943,1947,1951,1955,1959,1963,1967,1971,1975,1978,1981,1984,1987,1990,1993,1996,1999,2002,2005,2008,2011]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row103_ok : gridRow 133 103 = values103 := by
  change List.zipWith (· + ·) (gridRow 133 102) (edge 102 133) = values103
  rw [row102_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask103_ok : rowMask 133 103 = 268728190162704222140143471059094703350706830051492651288666654319311186335237698647573494747282616249273998076021569571950639685500242819127277449589241253270089770473299758907041032728208788465140893515473544831902991904153827399310434355411449919825102982775954452613160736831150582484089206556512608778779893758355432722289883889710912364689698540909925325829466139164850714861885004230467159312794708313793968870179408657233650587613002584704495068866845871496640501145413546903676223045027609660033900226210040426142216764613092573313759721444374167038805625563248949887840072489982295240318419730431 := by
  change seen (gridRow 133 103) (rowMask 133 102) = 268728190162704222140143471059094703350706830051492651288666654319311186335237698647573494747282616249273998076021569571950639685500242819127277449589241253270089770473299758907041032728208788465140893515473544831902991904153827399310434355411449919825102982775954452613160736831150582484089206556512608778779893758355432722289883889710912364689698540909925325829466139164850714861885004230467159312794708313793968870179408657233650587613002584704495068866845871496640501145413546903676223045027609660033900226210040426142216764613092573313759721444374167038805625563248949887840072489982295240318419730431
  rw [row103_ok, mask102_ok]
  decide +kernel

def values104 : List ℕ := [0,7,21,39,59,79,99,120,141,163,185,207,228,249,271,293,315,337,359,381,402,423,444,465,486,508,530,551,572,593,613,633,653,673,693,713,733,753,773,793,813,833,853,873,893,913,933,953,972,991,1010,1029,1048,1067,1085,1104,1123,1142,1161,1180,1199,1218,1237,1256,1274,1292,1310,1328,1346,1363,1380,1397,1414,1431,1448,1466,1484,1502,1520,1537,1554,1571,1589,1606,1623,1640,1657,1674,1691,1707,1723,1739,1754,1769,1784,1799,1813,1827,1841,1854,1866,1878,1889,1899,1908,1916,1923,1930,1936,1942,1948,1954,1960,1965,1970,1974,1978,1982,1986,1990,1994,1998,2002,2005,2008,2011,2014,2017,2020,2023,2026,2029,2032,2035]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row104_ok : gridRow 133 104 = values104 := by
  change List.zipWith (· + ·) (gridRow 133 103) (edge 103 133) = values104
  rw [row103_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask104_ok : rowMask 133 104 = 4508510891675455464552982513306194859194663910199439289532543419416570350053131717142086217346084204100315731273977068962030780789411385635517472921561154121418621681005433437679122398428180945388276285461401316095689776702143166329661251516037032411585853406460168441602858654495196043424063053892318738874718405727644647371415411454649348500717287075654168551237122729796446287631804842758761396542148790540590190341604544898057651292225446914033122293254331229276887763391913778030546143552290388092316907930541982047802777096021761272081460385405682159614581924520922194861906777372923912023049913971037437951 := by
  change seen (gridRow 133 104) (rowMask 133 103) = 4508510891675455464552982513306194859194663910199439289532543419416570350053131717142086217346084204100315731273977068962030780789411385635517472921561154121418621681005433437679122398428180945388276285461401316095689776702143166329661251516037032411585853406460168441602858654495196043424063053892318738874718405727644647371415411454649348500717287075654168551237122729796446287631804842758761396542148790540590190341604544898057651292225446914033122293254331229276887763391913778030546143552290388092316907930541982047802777096021761272081460385405682159614581924520922194861906777372923912023049913971037437951
  rw [row104_ok, mask103_ok]
  decide +kernel

def values105 : List ℕ := [0,7,21,39,59,79,99,120,141,163,185,207,229,250,272,294,316,338,360,382,404,425,446,467,488,510,532,554,575,596,617,637,657,677,697,717,737,757,777,797,817,837,857,877,897,917,937,957,977,996,1015,1034,1053,1072,1091,1110,1129,1148,1167,1186,1205,1224,1243,1262,1281,1299,1317,1335,1353,1371,1388,1405,1422,1439,1456,1474,1492,1510,1528,1546,1563,1580,1598,1616,1633,1650,1667,1684,1701,1718,1734,1750,1766,1781,1796,1811,1826,1840,1854,1868,1881,1893,1905,1916,1926,1935,1943,1950,1957,1963,1969,1975,1981,1987,1992,1997,2001,2005,2009,2013,2017,2021,2025,2029,2032,2035,2038,2041,2044,2047,2050,2053,2056,2059]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row105_ok : gridRow 133 105 = values105 := by
  change List.zipWith (· + ·) (gridRow 133 104) (edge 104 133) = values105
  rw [row104_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask105_ok : rowMask 133 105 = 75640261071574202202573308892518749406471521609946277932568580329602596820184430829343799999826612349625849995476536917866153540702456943312842845259254771602300553586650559671445974363819522613387205802827513938398271239732787445068167831352866307863594832240980149445548488887492802401759769643636945166242913497119413973220273530461309865588319710078738498028519951367608413954019273958163652141222186597732722371673480243802784711463911137186465727177789867525593231223325478818784500042240335014774529594095001078178061694316416629241869879880371952937386440591194547579815949479917174745785809269213205789635772415 := by
  change seen (gridRow 133 105) (rowMask 133 104) = 75640261071574202202573308892518749406471521609946277932568580329602596820184430829343799999826612349625849995476536917866153540702456943312842845259254771602300553586650559671445974363819522613387205802827513938398271239732787445068167831352866307863594832240980149445548488887492802401759769643636945166242913497119413973220273530461309865588319710078738498028519951367608413954019273958163652141222186597732722371673480243802784711463911137186465727177789867525593231223325478818784500042240335014774529594095001078178061694316416629241869879880371952937386440591194547579815949479917174745785809269213205789635772415
  rw [row105_ok, mask104_ok]
  decide +kernel

def values106 : List ℕ := [0,7,21,39,59,79,99,120,141,163,185,207,229,251,273,295,317,339,361,383,405,427,448,469,490,512,534,556,578,599,620,641,661,681,701,721,741,761,781,801,821,841,861,881,901,921,941,961,981,1001,1020,1039,1058,1077,1096,1116,1135,1154,1173,1192,1211,1230,1249,1268,1287,1306,1324,1342,1360,1378,1396,1413,1430,1447,1464,1482,1500,1518,1536,1554,1572,1589,1607,1625,1643,1660,1677,1694,1711,1728,1745,1761,1777,1793,1808,1823,1838,1853,1867,1881,1895,1908,1920,1932,1943,1953,1962,1970,1977,1984,1990,1996,2002,2008,2014,2019,2024,2028,2032,2036,2040,2044,2048,2052,2056,2059,2062,2065,2068,2071,2074,2077,2080,2083]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row106_ok : gridRow 133 106 = values106 := by
  change List.zipWith (· + ·) (gridRow 133 105) (edge 105 133) = values106
  rw [row105_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask106_ok : rowMask 133 106 = 1269032998775024710153176773891408828626051704630256839426049059519053635320788187401377437176231579574381374619327061101325609241999874202265537237556737713717088287766432872549361334835680817409584887602525238484963550194940990970170925502376119174146186828983151040488246965793637658028047406124237408596553515781023895326293596421652411125324031540545655913866561031072516254414210459564809132721924173515849262431696810909448202363693760799601789499442902620192425383627121847937110377588766947654254145543302741667944907802288187932929040398518343489043169350628857701660584930541098662992846121637539500823659753527836671 := by
  change seen (gridRow 133 106) (rowMask 133 105) = 1269032998775024710153176773891408828626051704630256839426049059519053635320788187401377437176231579574381374619327061101325609241999874202265537237556737713717088287766432872549361334835680817409584887602525238484963550194940990970170925502376119174146186828983151040488246965793637658028047406124237408596553515781023895326293596421652411125324031540545655913866561031072516254414210459564809132721924173515849262431696810909448202363693760799601789499442902620192425383627121847937110377588766947654254145543302741667944907802288187932929040398518343489043169350628857701660584930541098662992846121637539500823659753527836671
  rw [row106_ok, mask105_ok]
  decide +kernel

def values107 : List ℕ := [0,7,21,39,59,79,99,120,141,163,185,207,229,251,274,296,318,340,362,384,406,428,450,471,492,514,536,558,580,602,623,644,665,685,705,725,745,765,785,805,825,845,865,885,905,925,945,965,985,1005,1025,1044,1063,1082,1101,1121,1141,1160,1179,1198,1217,1236,1255,1274,1293,1312,1331,1349,1367,1385,1403,1421,1438,1455,1472,1490,1508,1526,1544,1562,1580,1598,1616,1634,1652,1670,1687,1704,1721,1738,1755,1772,1788,1804,1820,1835,1850,1865,1880,1894,1908,1922,1935,1947,1959,1970,1980,1989,1997,2004,2011,2017,2023,2029,2035,2041,2046,2051,2055,2059,2063,2067,2071,2075,2079,2083,2086,2089,2092,2095,2098,2101,2104,2107]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row107_ok : gridRow 133 107 = values107 := by
  change List.zipWith (· + ·) (gridRow 133 106) (edge 106 133) = values107
  rw [row106_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask107_ok : rowMask 133 107 = 21290840796112618954042314401960026375029152737361887345976847026720810201642093375849312762621283308967293481658489395887130947216889516316703203516737598075870968339803740015966827704975214966265526846332672049400907735874739875928413883709546669171901582409024326368768261957564545101521971165950581570978129743731956461968907578488682710833836697408975375851286588122446504076075548520014180313908029647289144331394361152040628356944792663365057374759148542477543180794745820584290464876603951129829175103761383092467411676114118024737349427548146776841638501152857549127421122595318364771119637199752549461344262468275976760459263 := by
  change seen (gridRow 133 107) (rowMask 133 106) = 21290840796112618954042314401960026375029152737361887345976847026720810201642093375849312762621283308967293481658489395887130947216889516316703203516737598075870968339803740015966827704975214966265526846332672049400907735874739875928413883709546669171901582409024326368768261957564545101521971165950581570978129743731956461968907578488682710833836697408975375851286588122446504076075548520014180313908029647289144331394361152040628356944792663365057374759148542477543180794745820584290464876603951129829175103761383092467411676114118024737349427548146776841638501152857549127421122595318364771119637199752549461344262468275976760459263
  rw [row107_ok, mask106_ok]
  decide +kernel

def values108 : List ℕ := [0,7,21,39,59,79,99,120,141,163,185,207,229,251,274,297,319,341,363,385,407,429,451,473,494,516,538,560,582,604,626,647,668,689,709,729,749,769,789,809,829,849,869,889,909,929,949,969,989,1009,1029,1049,1068,1087,1106,1126,1146,1166,1185,1204,1223,1242,1261,1280,1299,1318,1337,1356,1374,1392,1410,1428,1446,1463,1480,1498,1516,1534,1552,1570,1588,1606,1625,1643,1661,1679,1697,1714,1731,1748,1765,1782,1799,1815,1831,1847,1862,1877,1892,1907,1921,1935,1949,1962,1974,1986,1997,2007,2016,2024,2031,2038,2044,2050,2056,2062,2068,2073,2078,2082,2086,2090,2094,2098,2102,2106,2110,2113,2116,2119,2122,2125,2128,2131]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row108_ok : gridRow 133 108 = values108 := by
  change List.zipWith (· + ·) (gridRow 133 107) (edge 107 133) = values108
  rw [row107_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask108_ok : rowMask 133 108 = 357201043519908120921067043366685912173817523532316623884060103839423128141943117518283016415754354073691568860319093883057365981363064536552345792867988334998706620364444756191441677181967746509843382008944673148840829597792079146174356528466297279790421436109481018229501305903028383856348803775526591961861708106866372408652660777709469614457952136797919164757448308023715537970231442058129724054886331178379659020515872106232739770404139860278921260584739454148369237231453136958506279581990711467574769430471175593982559575478390561203234481228102247096986711241604437835886831785622304162563275191141107250991299592291281859411789742079 := by
  change seen (gridRow 133 108) (rowMask 133 107) = 357201043519908120921067043366685912173817523532316623884060103839423128141943117518283016415754354073691568860319093883057365981363064536552345792867988334998706620364444756191441677181967746509843382008944673148840829597792079146174356528466297279790421436109481018229501305903028383856348803775526591961861708106866372408652660777709469614457952136797919164757448308023715537970231442058129724054886331178379659020515872106232739770404139860278921260584739454148369237231453136958506279581990711467574769430471175593982559575478390561203234481228102247096986711241604437835886831785622304162563275191141107250991299592291281859411789742079
  rw [row108_ok, mask107_ok]
  decide +kernel

def values109 : List ℕ := [0,7,21,39,60,80,100,121,142,164,186,208,230,252,275,298,321,343,365,387,409,431,453,475,497,519,541,563,585,607,629,651,672,693,714,734,754,774,794,814,834,854,874,894,914,934,954,974,994,1014,1034,1054,1074,1093,1112,1132,1152,1172,1192,1211,1230,1249,1268,1287,1306,1325,1344,1363,1382,1400,1418,1436,1454,1472,1489,1507,1525,1543,1561,1579,1597,1615,1634,1653,1671,1689,1707,1725,1742,1759,1776,1793,1810,1827,1843,1859,1875,1890,1905,1920,1935,1949,1963,1977,1990,2002,2014,2025,2035,2044,2052,2059,2066,2072,2078,2084,2090,2096,2101,2106,2110,2114,2118,2122,2126,2130,2134,2138,2141,2144,2147,2150,2153,2156]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row109_ok : gridRow 133 109 = values109 := by
  change List.zipWith (· + ·) (gridRow 133 108) (edge 108 133) = values109
  rw [row108_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask109_ok : rowMask 133 109 = 11985675101426310595660284017155979112912872790646679510555934283456044438737368353462951453724794700937334906199768827359245027734883558399417251162103564354330829411585344052456624216860951331366614731269095830884162328483656697156666879182555555032457801627039831877772012684751187917755145248916188132185946724019604329625905558240510796969958487328108264283362645892774605672585198648469438891086602355254942927748068640851278431213709661625691526523651939770784911456171838523254469201727883489378878694358234150219487679455505359637263927677790096382511921319568380840251846687570704958434717398948696754325542973120665101319595951160821809151 := by
  change seen (gridRow 133 109) (rowMask 133 108) = 11985675101426310595660284017155979112912872790646679510555934283456044438737368353462951453724794700937334906199768827359245027734883558399417251162103564354330829411585344052456624216860951331366614731269095830884162328483656697156666879182555555032457801627039831877772012684751187917755145248916188132185946724019604329625905558240510796969958487328108264283362645892774605672585198648469438891086602355254942927748068640851278431213709661625691526523651939770784911456171838523254469201727883489378878694358234150219487679455505359637263927677790096382511921319568380840251846687570704958434717398948696754325542973120665101319595951160821809151
  rw [row109_ok, mask108_ok]
  decide +kernel

def values110 : List ℕ := [0,7,21,39,60,81,101,122,143,165,187,209,231,253,276,299,322,345,367,389,411,433,455,477,499,522,544,566,588,610,632,654,676,697,718,739,759,779,799,819,839,859,879,899,919,939,959,979,999,1019,1039,1059,1079,1099,1118,1138,1158,1178,1198,1218,1237,1256,1275,1294,1313,1332,1351,1370,1389,1408,1426,1444,1462,1480,1498,1516,1534,1552,1570,1588,1606,1624,1643,1662,1681,1699,1717,1735,1753,1770,1787,1804,1821,1838,1855,1871,1887,1903,1918,1933,1948,1963,1977,1991,2005,2018,2030,2042,2053,2063,2072,2080,2087,2094,2100,2106,2112,2118,2124,2129,2134,2138,2142,2146,2150,2154,2158,2162,2166,2169,2172,2175,2178,2181]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row110_ok : gridRow 133 110 = values110 := by
  change List.zipWith (· + ·) (gridRow 133 109) (edge 109 133) = values110
  rw [row109_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask110_ok : rowMask 133 110 = 402171804076991774263213908646852699545596119109544158996749281868150532191959833611798233308078502388245160493023770349165461380096250682669042396532913632407202738205459901959685671352123238363518828725739932031107675995730022210385643106839198103226353523611859806393961256365411200349085318500841874715744572109437971599698466871296147137361062575571274838000100329908824944351379227313508869918211131422743161021711462225871580554983156363894209781022459861352913355280520988600056072572713923372859857218816453257613478016100333652621154073437025921423069376149931974759853607640981454093462248855572479359783731684235299701921988268810223037462872063 := by
  change seen (gridRow 133 110) (rowMask 133 109) = 402171804076991774263213908646852699545596119109544158996749281868150532191959833611798233308078502388245160493023770349165461380096250682669042396532913632407202738205459901959685671352123238363518828725739932031107675995730022210385643106839198103226353523611859806393961256365411200349085318500841874715744572109437971599698466871296147137361062575571274838000100329908824944351379227313508869918211131422743161021711462225871580554983156363894209781022459861352913355280520988600056072572713923372859857218816453257613478016100333652621154073437025921423069376149931974759853607640981454093462248855572479359783731684235299701921988268810223037462872063
  rw [row110_ok, mask109_ok]
  decide +kernel

def values111 : List ℕ := [0,7,21,39,60,81,102,123,144,166,188,210,232,254,277,300,323,346,369,391,413,435,457,479,501,524,547,569,591,613,635,657,679,701,722,743,764,784,804,824,844,864,884,904,924,944,964,984,1004,1024,1044,1064,1084,1104,1124,1144,1164,1184,1204,1224,1244,1263,1282,1301,1320,1339,1358,1377,1396,1415,1434,1452,1470,1488,1506,1525,1543,1561,1579,1597,1615,1633,1652,1671,1690,1709,1727,1745,1763,1781,1798,1815,1832,1849,1866,1883,1899,1915,1931,1946,1961,1976,1991,2005,2019,2033,2046,2058,2070,2081,2091,2100,2108,2115,2122,2128,2134,2140,2146,2152,2157,2162,2166,2170,2174,2178,2182,2186,2190,2194,2197,2200,2203,2206]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row111_ok : gridRow 133 111 = values111 := by
  change List.zipWith (· + ·) (gridRow 133 110) (edge 110 133) = values111
  rw [row110_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask111_ok : rowMask 133 111 = 13494454228834053744935177788655970660654918718019094899022303671080294296883353660061439573682012085596250229051658951314895275526587239592067359799676616665794279299863610387665654364199057239067560991293860693427987458569513631574763906286886263925957018637693544409359150217966681496171203841861755990805679982296461909071571843124355982775955968711385912907871432706681104692932790438432538556472497427595731103233184990738645970673265753731507502491681662129093077704417686851978771175970300338942828828251198691067886432163996009817458164034145186202405461221899381222458876541348556004654133221125447351447448171136727413437169404263587274074411358910152703 := by
  change seen (gridRow 133 111) (rowMask 133 110) = 13494454228834053744935177788655970660654918718019094899022303671080294296883353660061439573682012085596250229051658951314895275526587239592067359799676616665794279299863610387665654364199057239067560991293860693427987458569513631574763906286886263925957018637693544409359150217966681496171203841861755990805679982296461909071571843124355982775955968711385912907871432706681104692932790438432538556472497427595731103233184990738645970673265753731507502491681662129093077704417686851978771175970300338942828828251198691067886432163996009817458164034145186202405461221899381222458876541348556004654133221125447351447448171136727413437169404263587274074411358910152703
  rw [row111_ok, mask110_ok]
  decide +kernel

def values112 : List ℕ := [0,7,21,39,60,81,102,124,145,167,189,211,233,255,278,301,324,347,370,393,415,437,459,481,503,526,549,572,594,616,638,660,682,704,726,747,768,789,809,829,849,869,889,909,929,949,969,989,1009,1029,1049,1069,1089,1109,1129,1150,1170,1190,1210,1230,1250,1270,1289,1308,1327,1346,1365,1384,1403,1422,1441,1460,1478,1496,1514,1533,1552,1570,1588,1606,1624,1642,1661,1680,1699,1718,1737,1755,1773,1791,1809,1826,1843,1860,1877,1894,1911,1927,1943,1959,1974,1989,2004,2019,2033,2047,2061,2074,2086,2098,2109,2119,2128,2136,2143,2150,2156,2162,2168,2174,2180,2185,2190,2194,2198,2202,2206,2210,2214,2218,2222,2225,2228,2231]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row112_ok : gridRow 133 112 = values112 := by
  change List.zipWith (· + ·) (gridRow 133 111) (edge 111 133) = values112
  rw [row111_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask112_ok : rowMask 133 112 = 452747147226601703864674168412976953540828242294526972924385294106432276366886994770890299952465409349957626396838325013925383137622018832814122767436925333843429707994984596589492695473483057826322740073627619710529312017938434818533663856658520970399274547513819756765669265811760939765402104979870990563358529771467499041415649283775480259676244567138995331159611070317415813187291129920714489661645313101765140770908873414453188183708216483326686118662515267652602299117060738241106219093004199922475339249471209283866012223266383094577429048450784088786872997325406071218109530229872786156684573434052156256360089383444398183242157445960078345930084788984030525652991 := by
  change seen (gridRow 133 112) (rowMask 133 111) = 452747147226601703864674168412976953540828242294526972924385294106432276366886994770890299952465409349957626396838325013925383137622018832814122767436925333843429707994984596589492695473483057826322740073627619710529312017938434818533663856658520970399274547513819756765669265811760939765402104979870990563358529771467499041415649283775480259676244567138995331159611070317415813187291129920714489661645313101765140770908873414453188183708216483326686118662515267652602299117060738241106219093004199922475339249471209283866012223266383094577429048450784088786872997325406071218109530229872786156684573434052156256360089383444398183242157445960078345930084788984030525652991
  rw [row112_ok, mask111_ok]
  decide +kernel

def values113 : List ℕ := [0,7,21,39,60,81,102,124,146,168,190,212,234,256,279,302,325,348,371,394,417,439,461,483,505,528,551,574,597,619,641,663,685,707,729,751,772,793,814,834,854,874,894,914,934,954,974,994,1014,1034,1054,1074,1094,1114,1134,1155,1176,1196,1216,1236,1256,1276,1296,1315,1334,1353,1372,1391,1410,1429,1448,1467,1486,1504,1522,1541,1560,1579,1597,1615,1633,1651,1670,1689,1708,1727,1746,1765,1783,1801,1819,1837,1854,1871,1888,1905,1922,1939,1955,1971,1987,2002,2017,2032,2047,2061,2075,2089,2102,2114,2126,2137,2147,2156,2164,2171,2178,2184,2190,2196,2202,2208,2213,2218,2222,2226,2230,2234,2238,2242,2246,2250,2253,2256]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row113_ok : gridRow 133 113 = values113 := by
  change List.zipWith (· + ·) (gridRow 133 112) (edge 112 133) = values113
  rw [row112_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask113_ok : rowMask 133 113 = 15177825379833175060475164244604908349989186264580993123566980946718405373611563170895880042881032666404849162633962545117125939374026356626492659842073915344950780334848242501313053324338730547371827296662880021965652000440756142132557587077720878623735051772830389560869148569465991353639216906820860148167901094275000510458909982997363440184063804893761059212311683695461623972196762007382450714088277045254693928992281222725359740879217450907975391240701366696036134783282478505705194007515049674714466841288482892727398915849031539054814600364550760446568327860069267460009456997934994926658111350909404837254326989134047176071024892592644075153874999192598298055072727171071 := by
  change seen (gridRow 133 113) (rowMask 133 112) = 15177825379833175060475164244604908349989186264580993123566980946718405373611563170895880042881032666404849162633962545117125939374026356626492659842073915344950780334848242501313053324338730547371827296662880021965652000440756142132557587077720878623735051772830389560869148569465991353639216906820860148167901094275000510458909982997363440184063804893761059212311683695461623972196762007382450714088277045254693928992281222725359740879217450907975391240701366696036134783282478505705194007515049674714466841288482892727398915849031539054814600364550760446568327860069267460009456997934994926658111350909404837254326989134047176071024892592644075153874999192598298055072727171071
  rw [row113_ok, mask112_ok]
  decide +kernel

def values114 : List ℕ := [0,7,22,40,61,82,103,125,147,170,192,214,236,258,281,304,327,350,373,396,419,442,464,486,508,531,554,577,600,623,645,667,689,711,733,755,777,798,819,840,860,880,900,920,940,960,980,1000,1020,1040,1060,1080,1100,1120,1140,1161,1182,1203,1223,1243,1263,1283,1303,1323,1342,1361,1380,1399,1418,1437,1456,1475,1494,1513,1531,1550,1569,1588,1607,1625,1643,1661,1680,1699,1718,1737,1756,1775,1794,1812,1830,1848,1866,1883,1900,1917,1934,1951,1968,1984,2000,2016,2031,2046,2061,2076,2090,2104,2118,2131,2143,2155,2166,2176,2185,2193,2200,2207,2213,2219,2225,2231,2237,2242,2247,2251,2255,2259,2263,2267,2271,2275,2279,2282]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row114_ok : gridRow 133 114 = values114 := by
  change List.zipWith (· + ·) (gridRow 133 113) (edge 113 133) = values114
  rw [row113_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask114_ok : rowMask 133 114 = 1011131811459305463215316008694740460127723704810899222055091404764115633907651877627243301673001655742504798500200978110424272059181006779473270057996009447989892546301228817423541187226155395709163759745094627006397400891695188707515437358630792148602284818504900577571979115415285338905471319592680059563572607750007828055134321899125366034718514894710820131258221796741237222685839480421772897783984975416023627173897152650452102639220416493182531356640294409536864375947425205764205733728604649447018122239029611998160040110701517280923765570807295019735757500032933376000563093522107669361749499728383288597975198747980081307343180113703512448521289985714531489908173011340534743039 := by
  change seen (gridRow 133 114) (rowMask 133 113) = 1011131811459305463215316008694740460127723704810899222055091404764115633907651877627243301673001655742504798500200978110424272059181006779473270057996009447989892546301228817423541187226155395709163759745094627006397400891695188707515437358630792148602284818504900577571979115415285338905471319592680059563572607750007828055134321899125366034718514894710820131258221796741237222685839480421772897783984975416023627173897152650452102639220416493182531356640294409536864375947425205764205733728604649447018122239029611998160040110701517280923765570807295019735757500032933376000563093522107669361749499728383288597975198747980081307343180113703512448521289985714531489908173011340534743039
  rw [row114_ok, mask113_ok]
  decide +kernel

def values115 : List ℕ := [0,7,22,41,62,83,104,126,148,171,194,216,238,260,283,306,329,352,375,398,421,444,467,489,511,534,557,580,603,626,649,671,693,715,737,759,781,803,824,845,866,886,906,926,946,966,986,1006,1026,1046,1066,1086,1106,1126,1146,1167,1188,1209,1230,1250,1270,1290,1310,1330,1350,1369,1388,1407,1426,1445,1464,1483,1502,1521,1540,1559,1578,1597,1616,1635,1653,1671,1690,1709,1728,1747,1766,1785,1804,1823,1841,1859,1877,1895,1912,1929,1946,1963,1980,1997,2013,2029,2045,2060,2075,2090,2105,2119,2133,2147,2160,2172,2184,2195,2205,2214,2222,2229,2236,2242,2248,2254,2260,2266,2271,2276,2280,2284,2288,2292,2296,2300,2304,2308]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row115_ok : gridRow 133 115 = values115 := by
  change List.zipWith (· + ·) (gridRow 133 114) (edge 114 133) = values115
  rw [row114_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask115_ok : rowMask 133 115 = 63864383318775369226142021222943799265162293279350950774343604420041093209615985595352724873174355624659889525310492233401610197463473880253983543206805389906240516690326564685541868011436009879872140349949200043007686310675881276567877189572766801172542560762280517525957134439273018425848741764558608395057796645240060988869923104125419931610991665973362500631287417332935606444192090912475183699709642610328826903871473243291141668765293299857403092654402126155373688197029727519874174680725276286399002345934087829979731215168753829216222542759969619808175340484498752910249436950774768233667358312428234171924956605749484942289934536074688037956039997988841453219503192217507605696691044351 := by
  change seen (gridRow 133 115) (rowMask 133 114) = 63864383318775369226142021222943799265162293279350950774343604420041093209615985595352724873174355624659889525310492233401610197463473880253983543206805389906240516690326564685541868011436009879872140349949200043007686310675881276567877189572766801172542560762280517525957134439273018425848741764558608395057796645240060988869923104125419931610991665973362500631287417332935606444192090912475183699709642610328826903871473243291141668765293299857403092654402126155373688197029727519874174680725276286399002345934087829979731215168753829216222542759969619808175340484498752910249436950774768233667358312428234171924956605749484942289934536074688037956039997988841453219503192217507605696691044351
  rw [row115_ok, mask114_ok]
  decide +kernel

def values116 : List ℕ := [0,7,22,41,63,84,105,127,149,172,195,218,240,262,285,308,331,354,377,400,423,446,469,492,514,537,560,583,606,629,652,675,697,719,741,763,785,807,829,850,871,892,912,932,952,972,992,1012,1032,1052,1072,1092,1112,1132,1152,1173,1194,1215,1236,1257,1277,1297,1317,1337,1357,1377,1396,1415,1434,1453,1472,1491,1510,1529,1548,1568,1587,1606,1625,1644,1663,1681,1700,1719,1738,1757,1776,1795,1814,1833,1852,1870,1888,1906,1924,1941,1958,1975,1992,2009,2026,2042,2058,2074,2089,2104,2119,2134,2148,2162,2176,2189,2201,2213,2224,2234,2243,2251,2258,2265,2271,2277,2283,2289,2295,2300,2305,2309,2313,2317,2321,2325,2329,2333]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row116_ok : gridRow 133 116 = values116 := by
  change List.zipWith (· + ·) (gridRow 133 115) (edge 115 133) = values116
  rw [row115_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask116_ok : rowMask 133 116 = 2142933136767416116604021751692741209285349403900736166242799090556874271597051740616868852278969953377118544823552934300367681973663117377528000841990548439203611831805883512506266063439892787397180528097415660255762851300296868344658500679034772309909946727552244088328031847741205149799479730996648173162636870835449869670351901262412459052115336981776761912106276953469113147352052489726643212852043271639388628915040905788855696360115972561316133539081797330313436828104827066122342773872628723739099203795052718855943198149587967800306757367108065982316967158517285530633780218169212316930431980385201913852206034470588088792711217419849016139461251599859421352691181322110109295969058859847254015 := by
  change seen (gridRow 133 116) (rowMask 133 115) = 2142933136767416116604021751692741209285349403900736166242799090556874271597051740616868852278969953377118544823552934300367681973663117377528000841990548439203611831805883512506266063439892787397180528097415660255762851300296868344658500679034772309909946727552244088328031847741205149799479730996648173162636870835449869670351901262412459052115336981776761912106276953469113147352052489726643212852043271639388628915040905788855696360115972561316133539081797330313436828104827066122342773872628723739099203795052718855943198149587967800306757367108065982316967158517285530633780218169212316930431980385201913852206034470588088792711217419849016139461251599859421352691181322110109295969058859847254015
  rw [row116_ok, mask115_ok]
  decide +kernel

def values117 : List ℕ := [0,7,22,41,63,85,106,128,150,173,196,219,242,264,287,310,333,356,379,402,425,448,471,494,517,540,563,586,609,632,655,678,701,723,745,767,789,811,833,855,876,897,918,938,958,978,998,1018,1038,1058,1078,1098,1118,1138,1158,1179,1200,1221,1242,1263,1284,1304,1324,1344,1364,1384,1404,1423,1442,1461,1480,1499,1518,1537,1556,1576,1596,1615,1634,1653,1672,1691,1710,1729,1748,1767,1786,1805,1824,1843,1862,1881,1899,1917,1935,1953,1970,1987,2004,2021,2038,2055,2071,2087,2103,2118,2133,2148,2163,2177,2191,2205,2218,2230,2242,2253,2263,2272,2280,2287,2294,2300,2306,2312,2318,2324,2329,2334,2338,2342,2346,2350,2354,2358]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row117_ok : gridRow 133 117 = values117 := by
  change List.zipWith (· + ·) (gridRow 133 116) (edge 116 133) = values117
  rw [row116_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask117_ok : rowMask 133 117 = 71904903970821002331584553727417602943671498620158567143750692367303516680126352497034872358573165651702568428787343501805950720860035316688297666487279910696189314005444943730317268412425795414874313470797481095757944828382171886596358914594308806852868600736655601071591317562328293637961604454805171393755526453982684015376438300135299925804440654356845228465466249563081060849455251349618348236319680373211047443090105705075673858941995465343290474924989257298138034246297587589242148895010039717537086931052994859732854169662041446868008868003020044128429493702283724868999098992085000578521292343101379449785357008327564773148131750997687078934443939364773633706836804093332986327612425566756375392944127 := by
  change seen (gridRow 133 117) (rowMask 133 116) = 71904903970821002331584553727417602943671498620158567143750692367303516680126352497034872358573165651702568428787343501805950720860035316688297666487279910696189314005444943730317268412425795414874313470797481095757944828382171886596358914594308806852868600736655601071591317562328293637961604454805171393755526453982684015376438300135299925804440654356845228465466249563081060849455251349618348236319680373211047443090105705075673858941995465343290474924989257298138034246297587589242148895010039717537086931052994859732854169662041446868008868003020044128429493702283724868999098992085000578521292343101379449785357008327564773148131750997687078934443939364773633706836804093332986327612425566756375392944127
  rw [row117_ok, mask116_ok]
  decide +kernel

def values118 : List ℕ := [0,7,22,41,63,85,107,129,151,174,197,220,243,266,289,312,335,358,381,404,427,450,473,496,519,543,566,589,612,635,658,681,704,727,749,771,793,815,837,859,881,902,923,944,964,984,1004,1024,1044,1064,1084,1104,1124,1144,1164,1185,1206,1227,1248,1269,1290,1311,1331,1351,1371,1391,1411,1431,1450,1469,1488,1507,1526,1545,1564,1584,1604,1624,1643,1662,1681,1700,1720,1739,1758,1777,1796,1815,1834,1853,1872,1891,1910,1928,1946,1964,1982,1999,2016,2033,2050,2067,2084,2100,2116,2132,2147,2162,2177,2192,2206,2220,2234,2247,2259,2271,2282,2292,2301,2309,2316,2323,2329,2335,2341,2347,2353,2358,2363,2367,2371,2375,2379,2383]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row118_ok : gridRow 133 118 = values118 := by
  change List.zipWith (· + ·) (gridRow 133 117) (edge 117 133) = values118
  rw [row117_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask118_ok : rowMask 133 118 = 2412728077940026689694865297851438601650880966821080703871640930506182652370857236193746205041613827788076703458272938182066790970299326324250902446954644508309660589054787406954058619832554092010709303546618806322700098762200748423569583415415398931735488934417609194251725406304954344853872062310892791792045433203139870229689426376878513993528845882148548450788142860732836318148698371822773185309689752874987492771885581702661031298990465543292486650151876901955921701781500880196873635676964222850272436065647443510271517031079422572753435252485170419041446490134649706538204258456577023721925937370768555024741637325837563756215818556563519117027061100538950816088931573194744966226361793059121166737056538296319 := by
  change seen (gridRow 133 118) (rowMask 133 117) = 2412728077940026689694865297851438601650880966821080703871640930506182652370857236193746205041613827788076703458272938182066790970299326324250902446954644508309660589054787406954058619832554092010709303546618806322700098762200748423569583415415398931735488934417609194251725406304954344853872062310892791792045433203139870229689426376878513993528845882148548450788142860732836318148698371822773185309689752874987492771885581702661031298990465543292486650151876901955921701781500880196873635676964222850272436065647443510271517031079422572753435252485170419041446490134649706538204258456577023721925937370768555024741637325837563756215818556563519117027061100538950816088931573194744966226361793059121166737056538296319
  rw [row118_ok, mask117_ok]
  decide +kernel

def values119 : List ℕ := [0,7,22,41,63,85,107,130,152,175,198,221,244,267,291,314,337,360,383,406,429,452,475,498,521,545,569,592,615,638,661,684,707,730,753,775,797,819,841,863,885,907,928,949,970,990,1010,1030,1050,1070,1090,1110,1130,1150,1170,1191,1212,1233,1254,1275,1296,1317,1338,1358,1378,1398,1418,1438,1458,1477,1496,1515,1534,1553,1572,1592,1612,1632,1652,1671,1690,1709,1729,1749,1768,1787,1806,1825,1844,1863,1882,1901,1920,1939,1957,1975,1993,2011,2028,2045,2062,2079,2096,2113,2129,2145,2161,2176,2191,2206,2221,2235,2249,2263,2276,2288,2300,2311,2321,2330,2338,2345,2352,2358,2364,2370,2376,2382,2387,2392,2396,2400,2404,2408]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row119_ok : gridRow 133 119 = values119 := by
  change List.zipWith (· + ·) (gridRow 133 118) (edge 118 133) = values119
  rw [row118_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask119_ok : rowMask 133 119 = 80957685111917694268406922594990242906942256177718484839890905132959758917601873067686138265206148436271448407742115849568856867675146974710426917118525539187687712766635983454287686168933913680788957602655941355215686968445974848858004881692741912380787810382070008016298846078724448948170439341637847095954042923789939250280901953664615545870672357126061806562730742037219299521943444292457592627765982434423304259791538430958627398240467962203506445467680607933850755601299842421772700066485421151513684082153431606833978200793699771580870180027363576966659034040883985251738551027115054506350107984442540379212210090578196167391562782162370893929820139377043113553049971328493901576435877938090188462622899821329099259903 := by
  change seen (gridRow 133 119) (rowMask 133 118) = 80957685111917694268406922594990242906942256177718484839890905132959758917601873067686138265206148436271448407742115849568856867675146974710426917118525539187687712766635983454287686168933913680788957602655941355215686968445974848858004881692741912380787810382070008016298846078724448948170439341637847095954042923789939250280901953664615545870672357126061806562730742037219299521943444292457592627765982434423304259791538430958627398240467962203506445467680607933850755601299842421772700066485421151513684082153431606833978200793699771580870180027363576966659034040883985251738551027115054506350107984442540379212210090578196167391562782162370893929820139377043113553049971328493901576435877938090188462622899821329099259903
  rw [row119_ok, mask118_ok]
  decide +kernel

def values120 : List ℕ := [0,7,22,41,63,85,107,130,153,176,199,222,245,268,292,316,339,362,385,408,431,454,477,500,523,547,571,595,618,641,664,687,710,733,756,779,801,823,845,867,889,911,933,954,975,996,1016,1036,1056,1076,1096,1116,1136,1156,1176,1197,1218,1239,1260,1281,1302,1323,1344,1365,1385,1405,1425,1445,1465,1485,1504,1523,1542,1561,1580,1600,1620,1640,1660,1680,1699,1718,1738,1758,1778,1797,1816,1835,1854,1873,1892,1911,1930,1949,1968,1986,2004,2022,2040,2057,2074,2091,2108,2125,2142,2158,2174,2190,2205,2220,2235,2250,2264,2278,2292,2305,2317,2329,2340,2350,2359,2367,2374,2381,2387,2393,2399,2405,2411,2416,2421,2425,2429,2433]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row120_ok : gridRow 133 120 = values120 := by
  change List.zipWith (· + ·) (gridRow 133 119) (edge 119 133) = values120
  rw [row119_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask120_ok : rowMask 133 120 = 2716469074015378023737392457269660823088611215986128918011624854870701359465268542377192686443744119416229927101511805771754902436571283446844690406115945809626364526974497526156397845893189437111895914632997564418443174233833339608051349213115905006445830614336371354147270702820958730579127201505146336135475140851084378666473714262232161508551650128755271005446807163652813533654859005564195655229235194083071818806687763508345942246169949597266289658966730376351619316927559431283863808473487732155620891648277507087434709554021856759886460365719594273970139239872083127081220415531109819550350958390622983996736695421129695843376554177269206981157837428813418115023219016792390972540323699563025814903084849006986929617527373823 := by
  change seen (gridRow 133 120) (rowMask 133 119) = 2716469074015378023737392457269660823088611215986128918011624854870701359465268542377192686443744119416229927101511805771754902436571283446844690406115945809626364526974497526156397845893189437111895914632997564418443174233833339608051349213115905006445830614336371354147270702820958730579127201505146336135475140851084378666473714262232161508551650128755271005446807163652813533654859005564195655229235194083071818806687763508345942246169949597266289658966730376351619316927559431283863808473487732155620891648277507087434709554021856759886460365719594273970139239872083127081220415531109819550350958390622983996736695421129695843376554177269206981157837428813418115023219016792390972540323699563025814903084849006986929617527373823
  rw [row120_ok, mask119_ok]
  decide +kernel

def values121 : List ℕ := [0,7,22,41,63,85,107,130,153,177,200,223,246,269,293,317,341,364,387,410,433,456,479,502,525,549,573,597,621,644,667,690,713,736,759,782,805,827,849,871,893,915,937,959,980,1001,1022,1042,1062,1082,1102,1122,1142,1162,1182,1203,1224,1245,1266,1287,1308,1329,1350,1371,1392,1412,1432,1452,1472,1492,1512,1531,1550,1569,1588,1608,1628,1648,1668,1688,1708,1727,1747,1767,1787,1807,1826,1845,1864,1883,1902,1921,1940,1959,1978,1997,2015,2033,2051,2069,2086,2103,2120,2137,2154,2171,2187,2203,2219,2234,2249,2264,2279,2293,2307,2321,2334,2346,2358,2369,2379,2388,2396,2403,2410,2416,2422,2428,2434,2440,2445,2450,2454,2458]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row121_ok : gridRow 133 121 = values121 := by
  change List.zipWith (· + ·) (gridRow 133 120) (edge 120 133) = values121
  rw [row120_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask121_ok : rowMask 133 121 = 91138803999340337454149899118095305518917253743715876460257712136966457940070814401611652539777719332505428520485261849444757822264618407283374383130522941962108725256870205666554811611875438411883114066552287069173875270720929361052829967570505067497747552914832766043645549225040082262879621139485446550829981903629632461900596041258151401833170389810635506134268837311097947174786705869012600365213159436665391847594084462501820259209040104832131862648450161807804683653529509438091868107815895725156602182372888468739765502597180121763983190062401257315619135263808580674061617313338284609614519196309298151019264293383342115864169407215435317465143273014993194491139128778425583379905179610214669855423046276923674364231168603545665535 := by
  change seen (gridRow 133 121) (rowMask 133 120) = 91138803999340337454149899118095305518917253743715876460257712136966457940070814401611652539777719332505428520485261849444757822264618407283374383130522941962108725256870205666554811611875438411883114066552287069173875270720929361052829967570505067497747552914832766043645549225040082262879621139485446550829981903629632461900596041258151401833170389810635506134268837311097947174786705869012600365213159436665391847594084462501820259209040104832131862648450161807804683653529509438091868107815895725156602182372888468739765502597180121763983190062401257315619135263808580674061617313338284609614519196309298151019264293383342115864169407215435317465143273014993194491139128778425583379905179610214669855423046276923674364231168603545665535
  rw [row121_ok, mask120_ok]
  decide +kernel

def values122 : List ℕ := [0,7,22,41,63,85,107,130,153,177,201,224,247,270,294,318,342,366,389,412,435,458,481,504,527,551,575,599,623,647,670,693,716,739,762,785,808,831,853,875,897,919,941,963,985,1006,1027,1048,1068,1088,1108,1128,1148,1168,1188,1209,1230,1251,1272,1293,1314,1335,1356,1377,1398,1419,1439,1459,1479,1499,1519,1539,1558,1577,1596,1616,1636,1656,1676,1696,1716,1736,1756,1776,1796,1816,1836,1855,1874,1893,1912,1931,1950,1969,1988,2007,2026,2044,2062,2080,2098,2115,2132,2149,2166,2183,2200,2216,2232,2248,2263,2278,2293,2308,2322,2336,2350,2363,2375,2387,2398,2408,2417,2425,2432,2439,2445,2451,2457,2463,2469,2474,2479,2483]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row122_ok : gridRow 133 122 = values122 := by
  change List.zipWith (· + ·) (gridRow 133 121) (edge 121 133) = values122
  rw [row121_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask122_ok : rowMask 133 122 = 3052327185075756621301848815023034938683836725662918791285309281873147580459076575880605371437031131205339333938537152333308245097989504944567145164301462636685823211324817509760336536067641292774190002090521337617930185304882373325713265296977058729633804635901394212479387078708967398561969016689116031402606470039920604980854103489056503143141746067487283478085332648742189956526323488161657493917779662755950378559730115703599978968249093808497697629637751382073431771868846415951420928463999308299333598894513412134702665299112382598321109979348049781573440898813915640852672559106358084832160067933491646995412413043677297444889247414563901728717918911778290799111642790050104864559162236849030952337544588465245051429546360287704695862984703 := by
  change seen (gridRow 133 122) (rowMask 133 121) = 3052327185075756621301848815023034938683836725662918791285309281873147580459076575880605371437031131205339333938537152333308245097989504944567145164301462636685823211324817509760336536067641292774190002090521337617930185304882373325713265296977058729633804635901394212479387078708967398561969016689116031402606470039920604980854103489056503143141746067487283478085332648742189956526323488161657493917779662755950378559730115703599978968249093808497697629637751382073431771868846415951420928463999308299333598894513412134702665299112382598321109979348049781573440898813915640852672559106358084832160067933491646995412413043677297444889247414563901728717918911778290799111642790050104864559162236849030952337544588465245051429546360287704695862984703
  rw [row122_ok, mask121_ok]
  decide +kernel

def values123 : List ℕ := [0,7,22,41,63,85,107,130,153,177,201,225,248,271,295,319,343,367,391,414,437,460,483,506,529,553,577,601,625,649,673,696,719,742,765,788,811,834,857,879,901,923,945,967,989,1011,1032,1053,1074,1094,1114,1134,1154,1174,1194,1215,1236,1257,1278,1299,1320,1341,1362,1383,1404,1425,1446,1466,1486,1506,1526,1546,1566,1585,1604,1624,1644,1664,1684,1704,1724,1744,1765,1785,1805,1825,1845,1865,1884,1903,1922,1941,1960,1979,1998,2017,2036,2055,2073,2091,2109,2127,2144,2161,2178,2195,2212,2229,2245,2261,2277,2292,2307,2322,2337,2351,2365,2379,2392,2404,2416,2427,2437,2446,2454,2461,2468,2474,2480,2486,2492,2498,2503,2508]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row123_ok : gridRow 133 123 = values123 := by
  change List.zipWith (· + ·) (gridRow 133 122) (edge 122 133) = values123
  rw [row122_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask123_ok : rowMask 133 123 = 99314049625702879442012733757226298242086476272849962464455826488245197972570761337300955692351520816800261936602012215838163628672822954948151884493938248917210780115074248872468449417987671628273656578146892222588799686550723507797942925131975979514281418570404204142756432458106455825949153672081999881691505567651733627274210133075383584138228541232283903669147260944626705200331613199108173158218639663691437524594965022850609297276207213353584312606276380901630992217023470903268573440608653088044724719275862657887603116604877389575006031319206088606121230593344989073828762834242786786535225003455077674048536168792660557286939405888179130894491418700877892546688445072530068061757858912703818294630545084767734193284176749047917476165762540371967 := by
  change seen (gridRow 133 123) (rowMask 133 122) = 99314049625702879442012733757226298242086476272849962464455826488245197972570761337300955692351520816800261936602012215838163628672822954948151884493938248917210780115074248872468449417987671628273656578146892222588799686550723507797942925131975979514281418570404204142756432458106455825949153672081999881691505567651733627274210133075383584138228541232283903669147260944626705200331613199108173158218639663691437524594965022850609297276207213353584312606276380901630992217023470903268573440608653088044724719275862657887603116604877389575006031319206088606121230593344989073828762834242786786535225003455077674048536168792660557286939405888179130894491418700877892546688445072530068061757858912703818294630545084767734193284176749047917476165762540371967
  rw [row123_ok, mask122_ok]
  decide +kernel

def values124 : List ℕ := [0,7,22,41,63,85,107,130,153,177,201,225,249,272,296,320,344,368,392,416,439,462,485,508,531,555,579,603,627,651,675,699,722,745,768,791,814,837,860,883,905,927,949,971,993,1015,1037,1058,1079,1100,1120,1140,1160,1180,1200,1221,1242,1263,1284,1305,1326,1347,1368,1389,1410,1431,1452,1473,1493,1513,1533,1553,1573,1593,1612,1632,1652,1672,1692,1712,1732,1752,1773,1794,1814,1834,1854,1874,1894,1913,1932,1951,1970,1989,2008,2027,2046,2065,2084,2102,2120,2138,2156,2173,2190,2207,2224,2241,2258,2274,2290,2306,2321,2336,2351,2366,2380,2394,2408,2421,2433,2445,2456,2466,2475,2483,2490,2497,2503,2509,2515,2521,2527,2532]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row124_ok : gridRow 133 124 = values124 := by
  change List.zipWith (· + ·) (gridRow 133 123) (edge 123 133) = values124
  rw [row123_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask124_ok : rowMask 133 124 = 1665412628494586250700818039846603581985647551307820833379259625743214156323644195818377723320084135687385451185928179578407740715226983731371331039784143594020199571222400397134159009763629233401654742293407224063048436348434537198820145283624594080398417824688764498752834707978755896874526745665371272263012571700441715471344162961377398841286037207627632869940936923088845375167813685946887827288574146523296524573319773688810206373482935297007784307047762617057241053669168059919774386484885217625546044937036548550669032140816839336537551839846318525084699076402925148655254185433850090229087855909636497626144125304687522272066266929718301749968932132801880070815838444898618734338303684779848302690115417537168292852071407419401396529385398309318601736191 := by
  change seen (gridRow 133 124) (rowMask 133 123) = 1665412628494586250700818039846603581985647551307820833379259625743214156323644195818377723320084135687385451185928179578407740715226983731371331039784143594020199571222400397134159009763629233401654742293407224063048436348434537198820145283624594080398417824688764498752834707978755896874526745665371272263012571700441715471344162961377398841286037207627632869940936923088845375167813685946887827288574146523296524573319773688810206373482935297007784307047762617057241053669168059919774386484885217625546044937036548550669032140816839336537551839846318525084699076402925148655254185433850090229087855909636497626144125304687522272066266929718301749968932132801880070815838444898618734338303684779848302690115417537168292852071407419401396529385398309318601736191
  rw [row124_ok, mask123_ok]
  decide +kernel

def values125 : List ℕ := [0,7,22,41,63,85,107,130,153,177,201,225,249,273,297,321,345,369,393,417,441,464,487,510,533,557,581,605,629,653,677,701,725,748,771,794,817,840,863,886,909,931,953,975,997,1019,1041,1063,1084,1105,1126,1146,1166,1186,1206,1227,1248,1269,1290,1311,1332,1353,1374,1395,1416,1437,1458,1479,1500,1520,1540,1560,1580,1600,1620,1640,1660,1680,1700,1720,1740,1760,1781,1802,1823,1843,1863,1883,1903,1923,1942,1961,1980,1999,2018,2037,2056,2075,2094,2113,2131,2149,2167,2185,2202,2219,2236,2253,2270,2287,2303,2319,2335,2350,2365,2380,2395,2409,2423,2437,2450,2462,2474,2485,2495,2504,2512,2519,2526,2532,2538,2544,2550,2556]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row125_ok : gridRow 133 125 = values125 := by
  change List.zipWith (· + ·) (gridRow 133 124) (edge 124 133) = values125
  rw [row124_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask125_ok : rowMask 133 125 = 27511124512941919795744168716725440337639622423243426151515859575063627406287235160950013694018459008118670240280943896223961331599577915268024551619219510062625860498250682542581585922998019299053413674186216380136963722228121915919437337864551492485461662128607620203262288888342733661290952771253507633302987643255715701827271350449007565816921739092728480132246891737646034146189247720446729531011041842778560246440495695357553024761928410116233908504095605458112852662023331944778665194289223170664049574099522450605495375710752839339350531989932625290658375418418444796424711142731992682220476846874171370019861322105480820823270879071895294614899157270655780508317099808558916115006257700063772455089925760237574434789768010126217958230830143615145833465263423487 := by
  change seen (gridRow 133 125) (rowMask 133 124) = 27511124512941919795744168716725440337639622423243426151515859575063627406287235160950013694018459008118670240280943896223961331599577915268024551619219510062625860498250682542581585922998019299053413674186216380136963722228121915919437337864551492485461662128607620203262288888342733661290952771253507633302987643255715701827271350449007565816921739092728480132246891737646034146189247720446729531011041842778560246440495695357553024761928410116233908504095605458112852662023331944778665194289223170664049574099522450605495375710752839339350531989932625290658375418418444796424711142731992682220476846874171370019861322105480820823270879071895294614899157270655780508317099808558916115006257700063772455089925760237574434789768010126217958230830143615145833465263423487
  rw [row125_ok, mask124_ok]
  decide +kernel

def values126 : List ℕ := [0,7,22,41,63,85,107,130,153,177,201,225,249,273,298,322,346,370,394,418,442,466,489,512,535,559,583,607,631,655,679,703,727,751,774,797,820,843,866,889,912,935,957,979,1001,1023,1045,1067,1089,1110,1131,1152,1172,1192,1212,1233,1254,1275,1296,1317,1338,1359,1380,1401,1422,1443,1464,1485,1506,1527,1547,1567,1587,1607,1627,1648,1668,1688,1708,1728,1748,1768,1789,1810,1831,1852,1872,1892,1912,1932,1952,1971,1990,2009,2028,2047,2066,2085,2104,2123,2142,2160,2178,2196,2214,2231,2248,2265,2282,2299,2316,2332,2348,2364,2379,2394,2409,2424,2438,2452,2466,2479,2491,2503,2514,2524,2533,2541,2548,2555,2561,2567,2573,2579]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row126_ok : gridRow 133 126 = values126 := by
  change List.zipWith (· + ·) (gridRow 133 125) (edge 125 133) = values126
  rw [row125_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask126_ok : rowMask 133 126 = 230780066152900709319474916226107645447293177539788406129533604512114521319164229635087635382332170007399246135738433642928307607219443176906809603509654263914252691070832903849726467482483831883670684215606091385842660378992615741739180473142612793743091431022039569429436809787366327230686194834376701769299214182379354898763553971514745916621123969780644171474900815584258044448450789331823444510780838256361228872228246887643712201874778975639133171240504597416918658702073453300099593027978557766722892181316354247267590407966318321441279557597884987197496537731246620003473970466260236670747094488576834955413549169876130312025662720185306992008899225665068533160203984390706482879100659997876172077215030434907141437383921698738615313472784760815858710953772844576669695 := by
  change seen (gridRow 133 126) (rowMask 133 125) = 230780066152900709319474916226107645447293177539788406129533604512114521319164229635087635382332170007399246135738433642928307607219443176906809603509654263914252691070832903849726467482483831883670684215606091385842660378992615741739180473142612793743091431022039569429436809787366327230686194834376701769299214182379354898763553971514745916621123969780644171474900815584258044448450789331823444510780838256361228872228246887643712201874778975639133171240504597416918658702073453300099593027978557766722892181316354247267590407966318321441279557597884987197496537731246620003473970466260236670747094488576834955413549169876130312025662720185306992008899225665068533160203984390706482879100659997876172077215030434907141437383921698738615313472784760815858710953772844576669695
  rw [row126_ok, mask125_ok]
  decide +kernel

def values127 : List ℕ := [0,7,22,41,63,85,107,130,153,177,201,225,249,273,298,323,347,371,395,419,443,467,491,514,537,561,585,609,633,657,681,705,729,753,777,800,823,846,869,892,915,938,961,983,1005,1027,1049,1071,1093,1115,1136,1157,1178,1198,1218,1239,1260,1281,1302,1323,1344,1365,1386,1407,1428,1449,1470,1491,1512,1533,1554,1574,1594,1614,1634,1655,1676,1696,1716,1736,1756,1776,1797,1818,1839,1860,1881,1901,1921,1941,1961,1981,2000,2019,2038,2057,2076,2095,2114,2133,2152,2171,2189,2207,2225,2243,2260,2277,2294,2311,2328,2345,2361,2377,2393,2408,2423,2438,2453,2467,2481,2495,2508,2520,2532,2543,2553,2562,2570,2577,2584,2590,2596,2602]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row127_ok : gridRow 133 127 = values127 := by
  change List.zipWith (· + ·) (gridRow 133 126) (edge 126 133) = values127
  rw [row126_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask127_ok : rowMask 133 127 = 1935923451928331163298836011387360653636346275767807525494917898710742888838883012877243777804204880489634259945522700329465305686277846108542160569908339699692583127131002590079140953665777878999446689138261470232377302943754995720050378398310201864387379152545560486364515647238957608415174509179434807367160547515975554629970050558981578905019324817595135013928541721743009415105904267139263303733065052329240231780494088785734281957940932761491742474796693842671306207982785125631773097390730605705021707705304860691685701062573803948710953230857164174159255557040492664921014389141887937751495111921137194515415917230515848430912488362245892455414828616461341969787535375467302258997561524705623914847082200616044374184513664989240789612086249180216700917595064731558101494267903 := by
  change seen (gridRow 133 127) (rowMask 133 126) = 1935923451928331163298836011387360653636346275767807525494917898710742888838883012877243777804204880489634259945522700329465305686277846108542160569908339699692583127131002590079140953665777878999446689138261470232377302943754995720050378398310201864387379152545560486364515647238957608415174509179434807367160547515975554629970050558981578905019324817595135013928541721743009415105904267139263303733065052329240231780494088785734281957940932761491742474796693842671306207982785125631773097390730605705021707705304860691685701062573803948710953230857164174159255557040492664921014389141887937751495111921137194515415917230515848430912488362245892455414828616461341969787535375467302258997561524705623914847082200616044374184513664989240789612086249180216700917595064731558101494267903
  rw [row127_ok, mask126_ok]
  decide +kernel

def values128 : List ℕ := [0,7,22,41,63,85,107,130,153,177,201,225,249,273,298,323,348,372,396,420,444,468,492,516,539,563,587,611,635,659,683,707,731,755,779,803,826,849,872,895,918,941,964,987,1009,1031,1053,1075,1097,1119,1141,1162,1183,1204,1224,1245,1266,1287,1308,1329,1350,1371,1392,1413,1434,1455,1476,1497,1518,1539,1560,1581,1601,1621,1641,1662,1683,1704,1724,1744,1764,1784,1805,1826,1847,1868,1889,1910,1930,1950,1970,1990,2010,2029,2048,2067,2086,2105,2124,2143,2162,2181,2200,2218,2236,2254,2272,2289,2306,2323,2340,2357,2374,2390,2406,2422,2437,2452,2467,2482,2496,2510,2524,2537,2549,2561,2572,2582,2591,2599,2606,2613,2619,2625]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row128_ok : gridRow 133 128 = values128 := by
  change List.zipWith (· + ·) (gridRow 133 127) (edge 127 133) = values128
  rw [row127_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask128_ok : rowMask 133 128 = 16239672224428334510749226854357870650820519063062768937792387734887635169600834438367310010478405525683104680003527002856467703049495430626515022066803866036008967034312262363697709793086837390197865520032360503606524249799115432025606296743235610909825413204334603818435613737896610568816686574847576018285194601068013276699261368093483577992949865356014444181508565404907149200186072202518348948184426519985775729007628948254419932320997676771029324309078810909471442636686845202902837935070887532697891753168964717456212448901043226139129267485854525840575110213716375460542738039879825862819879685348381305400989676765766873490893375002396620285785640654672543818342369327014180530199481581184844481999892625851632545073658795212054334512187432382538853378386904980887178486213349736447 := by
  change seen (gridRow 133 128) (rowMask 133 127) = 16239672224428334510749226854357870650820519063062768937792387734887635169600834438367310010478405525683104680003527002856467703049495430626515022066803866036008967034312262363697709793086837390197865520032360503606524249799115432025606296743235610909825413204334603818435613737896610568816686574847576018285194601068013276699261368093483577992949865356014444181508565404907149200186072202518348948184426519985775729007628948254419932320997676771029324309078810909471442636686845202902837935070887532697891753168964717456212448901043226139129267485854525840575110213716375460542738039879825862819879685348381305400989676765766873490893375002396620285785640654672543818342369327014180530199481581184844481999892625851632545073658795212054334512187432382538853378386904980887178486213349736447
  rw [row128_ok, mask127_ok]
  decide +kernel

def values129 : List ℕ := [0,7,22,41,63,85,107,130,153,177,201,225,249,273,298,323,348,373,397,421,445,469,493,517,541,565,589,613,637,661,685,709,733,757,781,805,829,852,875,898,921,944,967,990,1013,1035,1057,1079,1101,1123,1145,1167,1188,1209,1230,1251,1272,1293,1314,1335,1356,1377,1398,1419,1440,1461,1482,1503,1524,1545,1566,1587,1608,1628,1648,1669,1690,1711,1732,1752,1772,1792,1813,1834,1855,1876,1897,1918,1939,1959,1979,1999,2019,2039,2058,2077,2096,2115,2134,2153,2172,2191,2210,2229,2247,2265,2283,2301,2318,2335,2352,2369,2386,2403,2419,2435,2451,2466,2481,2496,2511,2525,2539,2553,2566,2578,2590,2601,2611,2620,2628,2635,2642,2648]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row129_ok : gridRow 133 129 = values129 := by
  change List.zipWith (· + ·) (gridRow 133 128) (edge 128 133) = values129
  rw [row128_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask129_ok : rowMask 133 129 = 136211745326889396705266199441175988261345039820705457279464554575968851882490903443035325967137466875596131480055046826298835376587797458107227065943114753102421061251634500520513570612054411209139387783836936105916829817963615062060870133916045083718516075547486590435318653632741308276438119042507892232461032725292228441575815501662900758673567826570673660087597316077254973945933255005149797930648156925261982356327404421890872247720206338689464478922817930585619247621119995345754275394344491521718228951092575188258029589365853531806750062579729253490391014221999655815003936706196309742425124405595588997353081494382003499528268186974171267327207009847774382213184810679494067667090832642617010763655229687313488392779610981345861691844237707269189897465395091574285729449717066373468782591 := by
  change seen (gridRow 133 129) (rowMask 133 128) = 136211745326889396705266199441175988261345039820705457279464554575968851882490903443035325967137466875596131480055046826298835376587797458107227065943114753102421061251634500520513570612054411209139387783836936105916829817963615062060870133916045083718516075547486590435318653632741308276438119042507892232461032725292228441575815501662900758673567826570673660087597316077254973945933255005149797930648156925261982356327404421890872247720206338689464478922817930585619247621119995345754275394344491521718228951092575188258029589365853531806750062579729253490391014221999655815003936706196309742425124405595588997353081494382003499528268186974171267327207009847774382213184810679494067667090832642617010763655229687313488392779610981345861691844237707269189897465395091574285729449717066373468782591
  rw [row129_ok, mask128_ok]
  decide +kernel

def values130 : List ℕ := [0,7,22,41,63,85,107,130,153,177,201,225,249,273,298,323,348,373,398,422,446,470,494,518,542,567,591,615,639,663,687,711,735,759,783,807,831,855,878,901,924,947,970,993,1016,1039,1061,1083,1105,1127,1149,1171,1193,1214,1235,1257,1278,1299,1320,1341,1362,1383,1404,1425,1446,1467,1488,1509,1530,1551,1572,1593,1614,1635,1655,1676,1697,1718,1739,1760,1780,1800,1821,1842,1863,1884,1905,1926,1947,1968,1988,2008,2028,2048,2068,2087,2106,2125,2144,2163,2182,2201,2220,2239,2258,2276,2294,2312,2330,2347,2364,2381,2398,2415,2432,2448,2464,2480,2495,2510,2525,2540,2554,2568,2582,2595,2607,2619,2630,2640,2649,2657,2664,2671]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row130_ok : gridRow 133 130 = values130 := by
  change List.zipWith (· + ·) (gridRow 133 129) (edge 129 133) = values130
  rw [row129_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask130_ok : rowMask 133 130 = 1133769096747514349299783590261710013469188504974532265603058239903137181786959659652309784872024064482458956284301696356746969887551762160257174700336944757817463383000287869832512527875727147824822226163126835208396849906795090418904896664977059083561003115965554684377764288464028290013785986516874178217549016722168636053540005441573061823088997624169103626612478011622435821876997367252320275498957524136115935195182086217370252572232042743839965801574666486735051763771778783949753958114022541854351337833894814160477609356328762350859622358447667877943984570452236816458825761937149813496273347305702947997048663350811238995161335340693500057899295798232241657432647162607845871142021802971852924036897897653411736210114783930674085963463688384441271314260002172878326165354723015577566250197319679 := by
  change seen (gridRow 133 130) (rowMask 133 129) = 1133769096747514349299783590261710013469188504974532265603058239903137181786959659652309784872024064482458956284301696356746969887551762160257174700336944757817463383000287869832512527875727147824822226163126835208396849906795090418904896664977059083561003115965554684377764288464028290013785986516874178217549016722168636053540005441573061823088997624169103626612478011622435821876997367252320275498957524136115935195182086217370252572232042743839965801574666486735051763771778783949753958114022541854351337833894814160477609356328762350859622358447667877943984570452236816458825761937149813496273347305702947997048663350811238995161335340693500057899295798232241657432647162607845871142021802971852924036897897653411736210114783930674085963463688384441271314260002172878326165354723015577566250197319679
  rw [row130_ok, mask129_ok]
  decide +kernel

def values131 : List ℕ := [0,7,22,41,63,85,107,130,153,177,201,225,249,273,298,323,348,373,398,423,447,471,495,519,543,568,593,617,641,665,689,713,737,761,785,809,833,857,881,904,927,950,973,996,1019,1042,1065,1087,1109,1131,1153,1175,1197,1219,1240,1262,1284,1305,1326,1347,1368,1389,1410,1431,1452,1473,1494,1515,1536,1557,1578,1599,1620,1641,1662,1683,1704,1725,1746,1767,1788,1808,1829,1850,1871,1892,1913,1934,1955,1976,1997,2017,2037,2057,2077,2097,2116,2135,2154,2173,2192,2211,2230,2249,2268,2287,2305,2323,2341,2359,2376,2393,2410,2427,2444,2461,2477,2493,2509,2524,2539,2554,2569,2583,2597,2611,2624,2636,2648,2659,2669,2678,2686,2693]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row131_ok : gridRow 133 131 = values131 := by
  change List.zipWith (· + ·) (gridRow 133 130) (edge 130 133) = values131
  rw [row130_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask131_ok : rowMask 133 131 = 4755227985719248423589237869274566780952978954494618171226219212559063573742522297581779907891789868335671401908677657367568683771692821230476809555358131158895522771711739281345223924238751877139352722492761786309305600174329010727749792823162577335081078592200684387980056624077119484533250866387575199211271301720207914742131824866023575095705709321490289156837446022963352339689367391567362236317161524302679422715780865694883129552273121706123901007356757684546298263361968791385340022254244560746335848460870449237467719342167188738914494058317655016792997468730803598438241065580988711987233703650740008713506716946110718198020209313437731528531526202691293703437691462918116468392295814241248273502557605926732303937656397555825674879197267063839108160566642276222828865986937635616970254566663189954559 := by
  change seen (gridRow 133 131) (rowMask 133 130) = 4755227985719248423589237869274566780952978954494618171226219212559063573742522297581779907891789868335671401908677657367568683771692821230476809555358131158895522771711739281345223924238751877139352722492761786309305600174329010727749792823162577335081078592200684387980056624077119484533250866387575199211271301720207914742131824866023575095705709321490289156837446022963352339689367391567362236317161524302679422715780865694883129552273121706123901007356757684546298263361968791385340022254244560746335848460870449237467719342167188738914494058317655016792997468730803598438241065580988711987233703650740008713506716946110718198020209313437731528531526202691293703437691462918116468392295814241248273502557605926732303937656397555825674879197267063839108160566642276222828865986937635616970254566663189954559
  rw [row131_ok, mask130_ok]
  decide +kernel

def values132 : List ℕ := [0,7,22,41,63,85,107,130,153,177,201,225,249,273,298,323,348,373,398,423,448,472,496,520,544,569,594,619,643,667,691,715,739,763,787,811,835,859,883,907,930,953,976,999,1022,1045,1068,1091,1113,1135,1157,1179,1201,1223,1245,1267,1289,1311,1332,1353,1374,1395,1416,1437,1458,1479,1500,1521,1542,1563,1584,1605,1626,1647,1668,1690,1711,1732,1753,1774,1795,1816,1837,1858,1879,1900,1921,1942,1963,1984,2005,2026,2046,2066,2086,2106,2126,2145,2164,2183,2202,2221,2240,2259,2278,2297,2316,2334,2352,2370,2388,2405,2422,2439,2456,2473,2490,2506,2522,2538,2553,2568,2583,2598,2612,2626,2640,2653,2665,2677,2688,2698,2707,2715]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row132_ok : gridRow 133 132 = values132 := by
  change List.zipWith (· + ·) (gridRow 133 131) (edge 131 133) = values132
  rw [row131_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask132_ok : rowMask 133 132 = 19867114438146840769613007099388052056319890629463583347277124444538262668617894896584087386401552112657100084727015041326603982209483642688223517100829017368869330752544149433189312823475001952806388657839349586024307315454107197700539295087488625371409328226564190983141859701923440578937898585508435507597202218540801650266385116081001524391490556904506027275258715884631187406711662711989550211824042329761835548921832842806192783276078625949853742269432221143548104147988284661726005161717877309774771764217503458086851788403232089030370742838418264604038445249489728533689796057046505623091347920060456472716581290672612798537560811866848674324455260276276551291956047479300776006875089316598615212773554658370411245108100513375245019585627225667973469019300204420797116058246329911483647749893126906823378468863 := by
  change seen (gridRow 133 132) (rowMask 133 131) = 19867114438146840769613007099388052056319890629463583347277124444538262668617894896584087386401552112657100084727015041326603982209483642688223517100829017368869330752544149433189312823475001952806388657839349586024307315454107197700539295087488625371409328226564190983141859701923440578937898585508435507597202218540801650266385116081001524391490556904506027275258715884631187406711662711989550211824042329761835548921832842806192783276078625949853742269432221143548104147988284661726005161717877309774771764217503458086851788403232089030370742838418264604038445249489728533689796057046505623091347920060456472716581290672612798537560811866848674324455260276276551291956047479300776006875089316598615212773554658370411245108100513375245019585627225667973469019300204420797116058246329911483647749893126906823378468863
  rw [row132_ok, mask131_ok]
  decide +kernel

def values133 : List ℕ := [0,7,22,41,63,85,107,130,153,177,201,225,249,273,298,323,348,373,398,423,448,473,497,521,545,570,595,620,645,669,693,717,741,765,789,813,837,861,885,909,933,956,979,1002,1025,1048,1071,1094,1117,1139,1161,1183,1205,1227,1249,1272,1294,1316,1338,1359,1380,1401,1422,1443,1464,1485,1506,1527,1548,1569,1590,1611,1632,1653,1674,1696,1718,1739,1760,1781,1802,1823,1845,1866,1887,1908,1929,1950,1971,1992,2013,2034,2055,2075,2095,2115,2135,2155,2174,2193,2212,2231,2250,2269,2288,2307,2326,2345,2363,2381,2399,2417,2434,2451,2468,2485,2502,2519,2535,2551,2567,2582,2597,2612,2627,2641,2655,2669,2682,2694,2706,2717,2727,2736]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem row133_ok : gridRow 133 133 = values133 := by
  change List.zipWith (· + ·) (gridRow 133 132) (edge 132 133) = values133
  rw [row132_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem mask133_ok : rowMask 133 133 = 41583072498554370918342744693866895973200498912606178669656291925152065750478711848572045818473239846788220694211551710200586517776265463348735481911655647283250170589998525274189471312937687713457534718813599558914741188009645924819243864096800290325561338843270778898613604044243835236417677055615476603018550647548758948996535863630662784458813855367355428239196030982275751980091622978241632251604317846411079916779405221724071496299059161908067544804095321179976948310380065083084406461411952689124133463924952389890348904885959621511058950180189462871692795607545697673964407967672689071302609591597201491951804711945254042572110015163327406605026466554062790306228985889689204857235195243868415842590672685057198459823258485394622887889490648371043513297867459342739250663469793606921388518958464496142712654664826879 := by
  change seen (gridRow 133 133) (rowMask 133 132) = 41583072498554370918342744693866895973200498912606178669656291925152065750478711848572045818473239846788220694211551710200586517776265463348735481911655647283250170589998525274189471312937687713457534718813599558914741188009645924819243864096800290325561338843270778898613604044243835236417677055615476603018550647548758948996535863630662784458813855367355428239196030982275751980091622978241632251604317846411079916779405221724071496299059161908067544804095321179976948310380065083084406461411952689124133463924952389890348904885959621511058950180189462871692795607545697673964407967672689071302609591597201491951804711945254042572110015163327406605026466554062790306228985889689204857235195243868415842590672685057198459823258485394622887889490648371043513297867459342739250663469793606921388518958464496142712654664826879
  rw [row133_ok, mask132_ok]
  decide +kernel


end NivenFinite

namespace NivenFinite



set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem finiteChecked : rowMask 133 133 % (2^1828) = 2^1828-1 := by
  rw [mask133_ok]
  decide +kernel
end NivenFinite

open OMA.S_oeis_a333456
namespace NivenFinite



set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
private theorem checkedEndpoint :
    rowMask 133 133 % (2^((1827:ℕ)+1)) = 2^((1827:ℕ)+1)-1 := by
  rw [mask133_ok]
  decide +kernel

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem finitePrefix (n : ℕ) (hn : 1 ≤ n) (hc : n ≤ 1827) :
    ∃ k : ℕ, 1 ≤ k ∧ nivenDivisorCount k = n :=
  @prefix_of_mask 133 133 1827 checkedEndpoint n hn hc

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem count100 : nivenDivisorCount (10^100) = 1827 := by
  have h := row_opt 133 101 101 (by decide)
  rw [row101_ok] at h
  have hv : values101[101]? = some 1827 := by decide +kernel
  rw [hv] at h
  rw [show (10:ℕ)^100 = 2^100*5^100 by rw [← mul_pow]; rfl, exactCount]
  exact (Option.some.inj h).symm

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 200000 in
theorem initial (n : ℕ) (hn : 1 ≤ n) (hc : n ≤ nivenDivisorCount (10^100)) :
    ∃ k : ℕ, 1 ≤ k ∧ nivenDivisorCount k = n :=
  finitePrefix n hn (count100 ▸ hc)

end NivenFinite

theorem OMA.solution : OMA.R_oeis_a333456_R2.H3 := NivenFinite.initial
