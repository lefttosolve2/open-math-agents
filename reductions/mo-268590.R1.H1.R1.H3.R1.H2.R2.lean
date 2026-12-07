import OMAReductions.R_mo_268590_R1_H1_R1_H3_R1
import Mathlib

/-!
For four equal nineteen-digit palindromes in bases `q-1,q,q+1,q+2`, compare the
reciprocal digit polynomials in three adjacent pairs. Integer carry bounds and
fourteen exact null relations force a signed combination of the carry equations
to be independent of `q`. The shared prefix supplies the lower bound for the
first interior leading digit. The checked signed combination disagrees with it
for every `q ≥ 4765228`.

The bounded nineteen-digit search and the other odd digit lengths are the two
remaining hypotheses. This uses the odd-length split by @parton69 and
the shared-prefix construction by @davidNbreslauer. The predecessor
reductions are by @wtho704 and @PanoramicaSystems. The original question
is by Denis Veselovac.
-/

open scoped BigOperators

namespace FourBasePalindromes

/-- A reciprocal polynomial of degree at most `2 * k` is determined by
the coefficients up to its middle term. -/
private def reciprocalIndex (k : ℕ) (a : Fin (2 * k + 1)) : Fin (k + 1) :=
  ⟨min a.val (2 * k - a.val), by have := a.isLt; omega⟩

/-- The binomial coefficient matrix that translates a reciprocal
polynomial from the first interior base to a different base. -/
private def translatedCoefficientRow (k : ℕ) (shift : ℤ) (i : ℕ) (j : Fin (k + 1)) : ℤ :=
  ∑ a : Fin (2 * k + 1), if reciprocalIndex k a = j then
    (a.val.choose i : ℤ) * (-shift)^(a.val - i) else 0

private def columnDigit (j : Fin 40) : Fin 10 := ⟨j.val % 10, Nat.mod_lt _ (by decide)⟩

private def digitBase (j : Fin 40) : ℤ := (j.val / 10 : ℕ) - (1 : ℤ)

/-- The signed coefficient of one digit in an adjacent-base polynomial
difference. Its variable is the local reference base. -/
private def nineteenCarryDigitRow (reference neighbor : ℤ) (power : ℕ) (j : Fin 40) : ℤ :=
  if power < 19 then
    (if digitBase j = reference ∧ j.val % 10 = min power (18 - power) then 1 else 0) -
      (if digitBase j = neighbor then
        translatedCoefficientRow 9 (reference - neighbor) power (columnDigit j) else 0)
  else 0

private def reciprocalBasisValue (digit : Fin 10) (base : ℤ) : ℤ :=
  ∑ p : Fin 19, if reciprocalIndex 9 p = digit then base^p.val else 0

/-- Evaluate the reciprocal digit row belonging to one of the four
bases. The four digit rows are flattened in increasing base order. -/
private def nineteenRepresentation (offset base : ℤ) (digit : Fin 40 → ℤ) : ℤ :=
  ∑ j, (if digitBase j = offset then reciprocalBasisValue (columnDigit j) base else 0) * digit j

private def nineteenRepresentationDigit (h : Fin 4) (p : Fin 19) : Fin 40 :=
  ⟨10 * h.val + (reciprocalIndex 9 p).val, by
    have first := h.isLt
    have second := (reciprocalIndex 9 p).isLt
    omega⟩

theorem nineteenRepresentation_eq_sum (h : Fin 4) (base : ℤ) (digit : Fin 40 → ℤ) :
    nineteenRepresentation ((h.val : ℤ) - 1) base digit =
      ∑ p : Fin 19, digit (nineteenRepresentationDigit h p) * base^p.val := by
  let offset : ℤ := (h.val : ℤ) - 1
  calc
    _ = ∑ j : Fin 40, ∑ p : Fin 19,
        if digitBase j = offset ∧ reciprocalIndex 9 p = columnDigit j then digit j * base^p.val else 0 := by
      unfold nineteenRepresentation
      apply Finset.sum_congr rfl
      intro j _
      by_cases at_base : digitBase j = offset
      · change (if digitBase j = offset then reciprocalBasisValue (columnDigit j) base else 0) * digit j = _
        simp only [at_base, if_true, true_and, reciprocalBasisValue, Finset.sum_mul, ite_mul, zero_mul]
        apply Finset.sum_congr rfl
        intro p _
        simp only [mul_comm (digit j)]
      · simp [at_base, offset]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      let j := nineteenRepresentationDigit h p
      have small := (reciprocalIndex 9 p).isLt
      have base_index : j.val / 10 = h.val := by dsimp [j, nineteenRepresentationDigit]; omega
      have column_index : j.val % 10 = (reciprocalIndex 9 p).val := by
        dsimp [j, nineteenRepresentationDigit]
        omega
      rw [Finset.sum_eq_single j]
      · have same_column : reciprocalIndex 9 p = columnDigit j := Fin.ext column_index.symm
        have at_base : digitBase j = offset := by simp [digitBase, base_index, offset]
        rw [if_pos ⟨at_base, same_column⟩]
      · intro a _ avoid
        rw [if_neg]
        rintro ⟨base_eq, col_eq⟩
        have div_eq : a.val / 10 = h.val := by dsimp [digitBase, offset] at base_eq; omega
        have mod_eq : a.val % 10 = (reciprocalIndex 9 p).val := (congrArg Fin.val col_eq).symm
        exact avoid (Fin.ext (by omega))
      · simp

private theorem translated_basis_evaluates (j : Fin 10) (translation base : ℤ) :
    (∑ p : Fin 19, translatedCoefficientRow 9 (-translation) p.val j * base^p.val) =
      reciprocalBasisValue j (base + translation) := by
  unfold translatedCoefficientRow reciprocalBasisValue
  simp_rw [neg_neg, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  by_cases at_index : reciprocalIndex 9 a = j
  · simp only [at_index, if_true]
    rw [Fin.sum_univ_eq_sum_range (fun p : ℕ => (a.val.choose p : ℤ) * translation^(a.val - p) * base^p), add_pow]
    calc
      _ = ∑ p ∈ Finset.range (a.val + 1), (a.val.choose p : ℤ) * translation^(a.val - p) * base^p := by
        symm
        apply Finset.sum_subset (Finset.range_subset_range.mpr a.isLt)
        intro p _ missing
        have larger : a.val < p := by simpa [Finset.mem_range] using missing
        simp [Nat.choose_eq_zero_of_lt larger]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro p _
        ring
  · simp [at_index]

/-- The exact coefficient rows evaluate to the difference of the two
adjacent reciprocal representations at one common base parameter. -/
theorem nineteenCarryDigitRow_evaluates (reference neighbor base : ℤ) (digit : Fin 40 → ℤ) :
    (∑ i ∈ Finset.range 19, (∑ j, nineteenCarryDigitRow reference neighbor i j * digit j) * base^i) =
      nineteenRepresentation reference base digit -
        nineteenRepresentation neighbor (base + (neighbor - reference)) digit := by
  have basis (j : Fin 40) : (∑ p : Fin 19, nineteenCarryDigitRow reference neighbor p.val j * base^p.val) =
      (if digitBase j = reference then reciprocalBasisValue (columnDigit j) base else 0) -
        (if digitBase j = neighbor then reciprocalBasisValue (columnDigit j) (base + (neighbor - reference)) else 0) := by
    have side (p : Fin 19) : (j.val % 10 = min p.val (18 - p.val)) ↔
        reciprocalIndex 9 p = columnDigit j := by
      rw [Fin.ext_iff]
      exact eq_comm
    have row (p : Fin 19) : nineteenCarryDigitRow reference neighbor p.val j =
        (if digitBase j = reference then if reciprocalIndex 9 p = columnDigit j then 1 else 0 else 0) -
          (if digitBase j = neighbor then translatedCoefficientRow 9 (reference - neighbor) p.val (columnDigit j) else 0) := by
      unfold nineteenCarryDigitRow
      rw [if_pos p.isLt]
      by_cases at_reference : digitBase j = reference <;> simp [at_reference, side]
    simp_rw [row, sub_mul, Finset.sum_sub_distrib]
    congr 1
    · by_cases at_reference : digitBase j = reference <;> simp [at_reference, reciprocalBasisValue, ite_mul]
    · by_cases at_neighbor : digitBase j = neighbor
      · simp only [at_neighbor, if_true]
        rw [show reference - neighbor = -(neighbor - reference) by ring, translated_basis_evaluates]
      · simp [at_neighbor]
  rw [← Fin.sum_univ_eq_sum_range]
  unfold nineteenRepresentation
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ p : Fin 19, ∑ j, (nineteenCarryDigitRow reference neighbor p.val j * base^p.val) * digit j := by
      simp_rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, basis, sub_mul]

/-- The magnitude of a fixed integer combination of carries is bounded
by the same combination of their individual bounds with absolute weights. -/
theorem weighted_carry_bound {ι : Type*} [Fintype ι] (weight carry bound : ι → ℤ)
    (bounds : ∀ i, |carry i| ≤ bound i) :
    |∑ i, weight i * carry i| ≤ ∑ i, |weight i| * bound i := by
  calc
    _ ≤ ∑ i, |weight i * carry i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (bounds i) (abs_nonneg _)

/-- A row of a scaled left inverse recovers the affine numerator of
one digit from the fixed carry equations. -/
theorem recover_affine_digit_from_carries {ι κ : Type*} [Fintype ι] [Fintype κ]
    (matrix : ι → κ → ℤ) (weight : ι → ℤ) (digit : κ → ℤ) (next current : ι → ℤ)
    (coordinate : κ) [DecidableEq κ] (q scale : ℤ)
    (inverse : ∀ j, (∑ i, weight i * matrix i j) = if j = coordinate then scale else 0)
    (carry : ∀ i, (∑ j, matrix i j * digit j) = q * next i - current i) :
    scale * digit coordinate = (∑ i, weight i * next i) * q - ∑ i, weight i * current i := by
  have shape : (∑ j, (∑ i, weight i * matrix i j) * digit j) = scale * digit coordinate := by
    simp_rw [inverse, ite_mul, zero_mul]
    simp
  rw [← shape]
  calc
    _ = ∑ j, ∑ i, weight i * (matrix i j * digit j) := by simp_rw [Finset.sum_mul, mul_assoc]
    _ = ∑ i, weight i * ∑ j, matrix i j * digit j := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = (∑ i, (weight i * next i) * q) - ∑ i, weight i * current i := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [carry]
      ring
    _ = _ := by rw [Finset.sum_mul]

/-- An integer affine relation that vanishes at a positive argument
larger than the absolute value of its constant term vanishes identically. -/
theorem affine_relation_zero_above_constant {q slope intercept : ℤ}
    (large : |intercept| < q) (zero : slope * q + intercept = 0) :
    slope = 0 ∧ intercept = 0 := by
  have q_pos : 0 < q := (abs_nonneg _).trans_lt large
  have slope_zero : slope = 0 := by
    by_contra nonzero
    have positive : 0 < |slope| := abs_pos.mpr nonzero
    have product : q ≤ |slope| * q := by
      simpa using mul_le_mul_of_nonneg_right (by omega : 1 ≤ |slope|) q_pos.le
    have eq : slope * q = -intercept := by linarith only [zero]
    have abs_product : q ≤ |slope * q| := by
      rw [abs_mul, abs_of_nonneg q_pos.le]
      exact product
    rw [eq, abs_neg] at abs_product
    exact (not_le_of_gt large) abs_product
  exact ⟨slope_zero, by simpa [slope_zero] using zero⟩

/-- Above the weighted carry bound, any left-null relation of the
digit matrix holds separately on the slope and constant right sides. -/
theorem large_carry_relation_zero {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (matrix : ι → κ → ℤ) (weight : ι → ℤ) (digit : κ → ℤ)
    (next constant bounds : ι → ℤ) (coordinate : κ) (q : ℤ)
    (kernel : ∀ j, (∑ i, weight i * matrix i j) = 0)
    (carry : ∀ i, (∑ j, matrix i j * digit j) = q * next i - constant i)
    (absolute : ∀ i, |constant i| ≤ bounds i)
    (large : (∑ i, |weight i| * bounds i) < q) :
    (∑ i, weight i * next i) = 0 ∧ (∑ i, weight i * constant i) = 0 := by
  have eq := recover_affine_digit_from_carries matrix weight digit next constant coordinate q 0
    (fun j => by rw [kernel j]; split <;> rfl) carry
  have signed : (∑ i, weight i * next i) * q + -(∑ i, weight i * constant i) = 0 := by
    linarith only [eq]
  have bound : |-(∑ i, weight i * constant i)| < q := by
    rw [abs_neg]
    exact (weighted_carry_bound weight constant bounds absolute).trans_lt large
  obtain ⟨slope_zero, constant_zero⟩ := affine_relation_zero_above_constant bound signed
  exact ⟨slope_zero, neg_eq_zero.mp constant_zero⟩

/-- A slope dual can bound the base before the other digit slopes have
entered the unit interval. The error is the carry-dependent intercept of
one signed combination of the actual digits. -/
theorem base_bound_of_digit_dual {ι : Type*} [Fintype ι]
    (q slope error carry_error : ℚ) (lead : ι) (weight digit offset : ι → ℚ)
    (valid : ∀ i, 0 ≤ digit i ∧ digit i ≤ q + offset i - 1)
    (large_lead : q * slope - error ≤ digit lead)
    (combination : digit lead - ∑ i, weight i * digit i ≤ carry_error)
    (margin : 0 < slope - ∑ i, max (weight i) 0) :
    q ≤ (error + carry_error + ∑ i, max (weight i) 0 * (offset i - 1)) /
      (slope - ∑ i, max (weight i) 0) := by
  have weighted_upper : (∑ i, weight i * digit i) ≤ ∑ i, max (weight i) 0 * (q + offset i - 1) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases positive : 0 ≤ weight i
    · rw [max_eq_left positive]
      exact mul_le_mul_of_nonneg_left (valid i).2 positive
    · rw [max_eq_right (le_of_not_ge positive), zero_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge positive) (valid i).1
  have split : (∑ i, max (weight i) 0 * (q + offset i - 1)) =
      q * (∑ i, max (weight i) 0) + ∑ i, max (weight i) 0 * (offset i - 1) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [split] at weighted_upper
  apply (le_div_iff₀ margin).mpr
  linarith only [large_lead, combination, weighted_upper]

/-- The signed gain of a coefficient row bounds its contribution
when every contributing digit is in a common nonnegative interval. -/
theorem signed_row_gain_bound {ι : Type*} [Fintype ι] (weight digit : ι → ℤ)
    {limit : ℤ} (nonnegative : 0 ≤ limit)
    (valid : ∀ i, weight i ≠ 0 → 0 ≤ digit i ∧ digit i ≤ limit) :
    |∑ i, weight i * digit i| ≤
      max (∑ i, max (weight i) 0) (∑ i, max (-weight i) 0) * limit := by
  have one_side (w : ι → ℤ) (in_range : ∀ i, w i ≠ 0 → 0 ≤ digit i ∧ digit i ≤ limit) :
      (∑ i, w i * digit i) ≤ (∑ i, max (w i) 0) * limit := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    by_cases zero : w i = 0
    · simp [zero]
    obtain ⟨lower, upper⟩ := in_range i zero
    by_cases positive : 0 ≤ w i
    · rw [max_eq_left positive]
      exact mul_le_mul_of_nonneg_left upper positive
    · rw [max_eq_right (le_of_not_ge positive), zero_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge positive) lower
  rw [abs_le]
  constructor
  · have neg_side := one_side (fun i => -weight i) (fun i hi => valid i (by simpa using hi))
    simp_rw [neg_mul, Finset.sum_neg_distrib] at neg_side
    exact neg_le.mp (neg_side.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) nonnegative))
  · exact (one_side weight valid).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) nonnegative)

/-- Bound a carry from the previous carry and the signed gain of the
next coefficient row. -/
theorem carry_bound_step {q minimum gain digit_sum previous following previous_bound : ℤ}
    (minimum_pos : 0 < minimum) (q_large : minimum ≤ q)
    (coefficient : |digit_sum| ≤ gain * q) (previous_ok : |previous| ≤ previous_bound)
    (recurrence : q * following = digit_sum + previous) :
    |following| ≤ gain + previous_bound / minimum := by
  have q_nonnegative : 0 ≤ q := minimum_pos.le.trans q_large
  have product : q * |following| ≤ gain * q + previous_bound := by
    calc
      _ = |q * following| := by rw [abs_mul, abs_of_nonneg q_nonnegative]
      _ = |digit_sum + previous| := by rw [recurrence]
      _ ≤ |digit_sum| + |previous| := abs_add_le _ _
      _ ≤ _ := add_le_add coefficient previous_ok
  have previous_nonnegative : 0 ≤ previous_bound := (abs_nonneg _).trans previous_ok
  have small : |following| - gain ≤ previous_bound / minimum := by
    apply (Int.le_ediv_iff_mul_le minimum_pos).mpr
    by_cases difference : 0 ≤ |following| - gain
    · have le := mul_le_mul_of_nonneg_left q_large difference
      nlinarith only [product, le]
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge difference) minimum_pos.le).trans previous_nonnegative
  omega

/-- Vanishing of a signed base expansion gives carries bounded independently
of the base when each coefficient is bounded by a constant times the base. -/
theorem bounded_carries_of_zero_expansion {q C : ℤ} (hq : 2 ≤ q) (hC : 0 ≤ C)
    {n : ℕ} {a : ℕ → ℤ} {initial : ℤ}
    (initialBound : -2 * C ≤ initial ∧ initial ≤ 2 * C)
    (bounds : ∀ i < n, -C * q ≤ a i ∧ a i ≤ C * q)
    (zero : initial + ∑ i ∈ Finset.range n, a i * q^i = 0) :
    ∃ carry : ℕ → ℤ, carry 0 = initial ∧ carry n = 0 ∧
      ∀ i < n, q * carry (i + 1) = a i + carry i ∧ -2 * C ≤ carry (i + 1) ∧ carry (i + 1) ≤ 2 * C := by
  induction n generalizing a initial with
  | zero =>
    refine ⟨fun _ => initial, rfl, ?_, fun i hi => (Nat.not_lt_zero i hi).elim⟩
    simpa using zero
  | succ n ih =>
    let rest := ∑ i ∈ Finset.range n, a (i + 1) * q^i
    let next := -rest
    have equation : q * next = a 0 + initial := by
      rw [Finset.sum_range_succ'] at zero
      simp_rw [pow_succ, ← mul_assoc, ← Finset.sum_mul, pow_zero, mul_one] at zero
      change initial + (rest * q + a 0) = 0 at zero
      dsimp [next]
      linear_combination -zero
    have first := bounds 0 (Nat.zero_lt_succ n)
    have big : 2 * C ≤ C * q := by nlinarith only [mul_le_mul_of_nonneg_left hq hC]
    have nextBound : -2 * C ≤ next ∧ next ≤ 2 * C := by
      constructor
      · apply le_of_mul_le_mul_left _ (show 0 < q by omega)
        rw [equation]
        nlinarith only [first.1, initialBound.1, big]
      · apply le_of_mul_le_mul_left _ (show 0 < q by omega)
        rw [equation]
        nlinarith only [first.2, initialBound.2, big]
    obtain ⟨tail, origin, ending, step⟩ :=
      ih (a := fun i => a (i + 1)) (initial := next) nextBound
        (fun i hi => bounds (i + 1) (Nat.succ_lt_succ hi)) (by dsimp [next, rest]; ring)
    let carry : ℕ → ℤ
      | 0 => initial
      | i + 1 => tail i
    refine ⟨carry, rfl, ending, ?_⟩
    intro i hi
    cases i with
    | zero => simpa [carry, origin] using And.intro equation nextBound
    | succ i => exact step i (Nat.lt_of_succ_lt_succ hi)

private def referenceBase (r : Fin 57) : ℤ := if r.val / 19 = 2 then 1 else 0

private def neighborBase (r : Fin 57) : ℤ := if r.val / 19 = 0 then -1 else if r.val / 19 = 1 then 1 else 2

private def nineteenDigitMatrix (r : Fin 57) (j : Fin 40) : ℤ :=
  nineteenCarryDigitRow (referenceBase r) (neighborBase r) (r.val % 19) j

private def nineteenCarryBound (r : Fin 57) : ℤ := ([0, 10, 91, 525, 2161, 6675, 16057, 30767, 47673, 60260, 62404, 52949, 36666, 20543, 9180, 3197, 838, 155, 19, 0, 19, 171, 969, 3877, 11635, 27153, 50438, 75675, 92517, 92549, 75753, 50528, 27225, 11678, 3897, 976, 172, 19, 19, 190, 1140, 4846, 15512, 38788, 77591, 126113, 168192, 185065, 168300, 126279, 77752, 38903, 15575, 4873, 1148, 191, 19] : List ℤ).getD r.val 0

private def nullWeight (i : Fin 14) (r : Fin 57) : ℤ :=
  (([[-9, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -18, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 27, 9, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [816, 68, -8, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -816, 136, -16, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 24, -204, 0, -816, 68, 8, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, -1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, -36, -36, -22, -8, 0, 2, 1, 0, 0, 0, -1, -2, 0, 8, 22, 36, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, -6, -6, -6, -6, -5, -3, -1, 0, 0, 0, 1, 3, 5, 6, 6, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -36, 36, -22, 8, 0, -2, 1, 0, 0, 0, -1, 2, 0, -8, 22, -36, 36, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42, -42, 28, -14, 5, -1, 0, 0, 0, 0, 0, 1, -5, 14, -28, 42, -42, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -36, 36, -22, 8, 0, -2, 1, 0, 0, 0, -1, 2, 0, -8, 22, -36, 36, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -42, 42, -28, 14, -5, 1, 0, 0, 0, 0, 0, -1, 5, -14, 28, -42, 42, 0], [-7905, -17, 276, 17, -7, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 25806, 17, -975, 82, 21, 0, -5, 0, 3, 0, -3, 0, 5, 1, -14, -99, 699, 0, -17901, 7905, -17, -276, 17, 7, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [-208845, 14, 6750, 9, -273, 1, 15, 0, -1, 0, 0, 0, 0, -1, -4, -9, -14, -14, 0, 208845, 14, -6750, 9, 273, 1, -15, 0, 1, 0, 0, 0, 0, -1, 4, -9, 14, -14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [7511, -1, -299, -13, 28, 9, -5, -5, 0, 2, 1, 0, 0, 0, -1, -3, -5, -5, 0, -10886, -49, 349, 19, -21, -5, 5, 1, -1, -2, 0, 4, 0, -4, -6, -3, -45, 55, 3375, -7511, 0, 298, -13, -27, 8, 5, -4, -1, 2, 0, -1, 0, 1, 0, -3, 6, -6, 0]] : List (List ℤ)).getD i.val []).getD r.val 0

private def dualWeight (r : Fin 57) : ℤ :=
  ([2335191128402663251931, 690421082871868902855, -123710245174566363733, -255191505973770617944, 0, 317670630019014676299, 451375563636722341015, 310769680324408127326, -15270136688146085592, -318365557265995004241, -413200221916357127035, -280083159335941950534, -64948786410949969444, 86268479972418321529, 173568639814162922385, 260868799655907523241, 260868799655907523241, 0, -5751424319990009723230, -1543439906592341579374, 269360180138524536502, 123710245174566363733, -181483088553939789253, 0, 290229733056539873002, -451375563636722341015, 321920479961019566361, 15270136688146085592, -314324603019432689446, 413200221916357127035, -327817203739612598767, 64948786410949969444, 350406114555292085668, -173568639814162922385, -1220650062666300962598, -1052620021466229195798, -10288619798609380776408, 399411945393193587443211, -2817519633046158622246, 0, -2293659848815273730442, 3183638693772482804250, -2652102992500759099904, 1505286697738364887458, -411284084518977792430, -154795667653368297024, 117258686097394655170, 155434027817759869150, -124255394277076125840, -487634767959708220390, 1478513253047780131994, -2407375161599788885008, 3053718043922059117450, -3558801413129460089606, 3811343097733160575684, -1905671548866580287842, -4360307519072288706342] : List ℤ).getD r.val 0

private def cutoffSlopeWeights (i : Fin 40) : ℤ :=
  ([0, -568565881990493943001, 353629823287879061652, -139803909674498164657, 0, 38251565460111638092, -19082778776093196518, 0, 0, 1972449064142711299, 0, 1332691219371283905293, 113107317401474524651, 199493693934014835222, 0, -149224993943323565214, 0, -3541399601410449198, 0, 90384308612203956241, 0, 0, 19795831602961506419, -330957123614991983481, -218131069955048111464, 30429788416982360772, -284203486339325452360, 0, 0, 0, 0, 295880733939424494570, 264095775190952741934, 0, -197978208783885219302, -275684840784913508162, -296187586152277669512, -325293896904216627682, -369686607601952652678, -196031712284315660094] : List ℤ).getD i.val 0

private def rightWeight (i : Fin 14) : ℤ :=
  ([1924083868155974449764, -8266611208546058844, 310730488921921961445, -325625089076554936606, -27326039647363546236, 75143693347071619354, 118115406216094361613, 72752247878886796941, -140163891129613783558, 148437319638078398480, -174851631831013765712, 3766828685707415720, 39191402486165881, 7635068344073042796] : List ℤ).getD i.val 0

private def nextCoefficient (r : Fin 57) (i : Fin 54) : ℤ :=
  if r.val % 19 < 18 ∧ i.val = (r.val / 19) * 18 + r.val % 19 then 1 else 0

private def currentCoefficient (r : Fin 57) (i : Fin 54) : ℤ :=
  if 0 < r.val % 19 ∧ i.val = (r.val / 19) * 18 + (r.val % 19 - 1) then 1 else 0

private def constantCoefficient (r : Fin 57) (i : Fin 54) : ℤ :=
  referenceBase r * nextCoefficient r i - currentCoefficient r i

private def nineteenNextCarry (carry : Fin 54 → ℤ) (r : Fin 57) : ℤ :=
  ∑ i, nextCoefficient r i * carry i

private def nineteenConstantCarry (carry : Fin 54 → ℤ) (r : Fin 57) : ℤ :=
  ∑ i, constantCoefficient r i * carry i

private def digitOffset (j : Fin 40) : ℤ := (j.val / 10 : ℕ) - (1 : ℤ)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem null_rows : ∀ i j, (∑ r, nullWeight i r * nineteenDigitMatrix r j) = 0 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem compatibility_bounds : ∀ i, (∑ r, |nullWeight i r| * nineteenCarryBound r) ≤ 4765227 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem dual_rows : ∀ j, (∑ r, dualWeight r * nineteenDigitMatrix r j) =
    7 * ((if j.val = 10 then 56350324613573414198934 else 0) - cutoffSlopeWeights j) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem dual_carry_formula : ∀ j, 1 * (∑ r, dualWeight r * nextCoefficient r j) =
    (∑ i, rightWeight i * (∑ r, nullWeight i r * constantCoefficient r j)) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem error_bound : (∑ r, |dualWeight r| * nineteenCarryBound r) ≤ 820263891215820768070100383 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem sum_matrix_flip {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℤ) (m : ι → κ → ℤ) (b : κ → ℤ) :
    (∑ i, a i * ∑ j, m i j * b j) = ∑ j, (∑ i, a i * m i j) * b j := by
  simp_rw [Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
  rw [Finset.sum_comm]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem dual_next_zero (carry : Fin 54 → ℤ)
    (constant : ∀ i, (∑ r, nullWeight i r * nineteenConstantCarry carry r) = 0) :
    (∑ r, dualWeight r * nineteenNextCarry carry r) = 0 := by
  have second (i : Fin 14) : (∑ j, (∑ r, nullWeight i r * constantCoefficient r j) * carry j) = 0 := by
    rw [← sum_matrix_flip]
    exact constant i
  have right_zero : (∑ j, (∑ i, rightWeight i * (∑ r, nullWeight i r * constantCoefficient r j)) * carry j) = 0 := by
    rw [← sum_matrix_flip]
    simp [second]
  have equation : 1 * (∑ r, dualWeight r * nineteenNextCarry carry r) = 0 := by
    unfold nineteenNextCarry
    rw [sum_matrix_flip, Finset.mul_sum]
    simp_rw [← mul_assoc, dual_carry_formula]
    exact right_zero
  exact (mul_eq_zero.mp equation).resolve_left (by decide : (1 : ℤ) ≠ 0)

private def realWeight (i : Fin 40) : ℚ := (cutoffSlopeWeights i : ℚ) / 56350324613573414198934

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The exact carry equations and the shared leading digit bound exclude
nineteen-digit solutions above the explicit interior base cutoff. -/
theorem nineteen_digit_carry_cutoff {q : ℤ} (large : 4765228 ≤ q)
    (digit : Fin 40 → ℤ) (carry : Fin 54 → ℤ)
    (valid : ∀ i, 0 ≤ digit i ∧ digit i ≤ q + digitOffset i - 1)
    (leading : q - 45 ≤ 18 * digit 10)
    (equations : ∀ r, (∑ j, nineteenDigitMatrix r j * digit j) =
      q * nineteenNextCarry carry r + nineteenConstantCarry carry r)
    (carry_bounds : ∀ r, |nineteenConstantCarry carry r| ≤ nineteenCarryBound r) :
    False := by
  have compatible (i : Fin 14) :
      (∑ r, nullWeight i r * nineteenNextCarry carry r) = 0 ∧
      (∑ r, nullWeight i r * nineteenConstantCarry carry r) = 0 := by
    obtain ⟨next_zero, constant_zero⟩ := large_carry_relation_zero nineteenDigitMatrix (nullWeight i) digit
      (nineteenNextCarry carry) (fun r => -(nineteenConstantCarry carry r)) nineteenCarryBound 0 q
      (null_rows i) (fun r => by rw [equations, sub_neg_eq_add])
      (fun r => by rw [abs_neg]; exact carry_bounds r)
      ((compatibility_bounds i).trans_lt (by omega))
    exact ⟨next_zero, neg_eq_zero.mp (by simpa only [mul_neg, Finset.sum_neg_distrib] using constant_zero)⟩
  have zero := dual_next_zero carry (fun i => (compatible i).2)
  have value : 7 * (56350324613573414198934 * digit 10 - ∑ j, cutoffSlopeWeights j * digit j) =
      ∑ r, dualWeight r * nineteenConstantCarry carry r := by
    calc
      _ = 7 * ∑ j, ((if j = (10 : Fin 40) then 56350324613573414198934 else 0) -
          cutoffSlopeWeights j) * digit j := by
        congr 1
        simp [sub_mul, Finset.sum_sub_distrib, ite_mul]
      _ = ∑ j, (∑ r, dualWeight r * nineteenDigitMatrix r j) * digit j := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [dual_rows, mul_assoc]
        by_cases at_lead : j = (10 : Fin 40)
        · subst j
          rfl
        · have at_position : j.val ≠ 10 := fun eq => at_lead (Fin.ext eq)
          rw [if_neg at_lead, if_neg at_position]
      _ = ∑ r, dualWeight r * (∑ j, nineteenDigitMatrix r j * digit j) :=
        (sum_matrix_flip _ _ _).symm
      _ = _ := by
        simp_rw [equations, mul_add, Finset.sum_add_distrib,
          show ∀ a b : ℤ, a * (q * b) = q * (a * b) by intro a b; ring]
        rw [← Finset.mul_sum, zero, mul_zero, zero_add]
  have upper : 7 * (56350324613573414198934 * digit 10 - ∑ j, cutoffSlopeWeights j * digit j) ≤ 820263891215820768070100383 := by
    rw [value]
    exact (le_abs_self _).trans ((weighted_carry_bound _ _ _ carry_bounds).trans error_bound)
  have digits_real (i : Fin 40) :
      0 ≤ (digit i : ℚ) ∧ (digit i : ℚ) ≤ (q : ℚ) + (digitOffset i : ℚ) - 1 := by exact_mod_cast valid i
  have lead_real : (q : ℚ) * (1/18) - 5/2 ≤ (digit 10 : ℚ) := by
    have : (q : ℚ) - 45 ≤ 18 * (digit 10 : ℚ) := by exact_mod_cast leading
    linarith
  have combine_real : (digit 10 : ℚ) - ∑ j, realWeight j * (digit j : ℚ) ≤ 820263891215820768070100383 / (7 * 56350324613573414198934 : ℚ) := by
    apply (le_div_iff₀ (by norm_num : 0 < (7 * 56350324613573414198934 : ℚ))).mpr
    have sum_eq : (∑ j, realWeight j * (digit j : ℚ)) =
        (∑ j, (cutoffSlopeWeights j : ℚ) * (digit j : ℚ)) / 56350324613573414198934 := by
      simp [realWeight, Finset.sum_div, div_mul_eq_mul_div]
    rw [sum_eq]
    have cast_upper : (7 : ℚ) * ((56350324613573414198934 : ℚ) * (digit 10 : ℚ) -
        ∑ j, (cutoffSlopeWeights j : ℚ) * (digit j : ℚ)) ≤ 820263891215820768070100383 := by exact_mod_cast upper
    calc
      _ = (7 : ℚ) * ((56350324613573414198934 : ℚ) * (digit 10 : ℚ) -
          ∑ j, (cutoffSlopeWeights j : ℚ) * (digit j : ℚ)) := by ring
      _ ≤ _ := cast_upper
  have slope_margin : 0 < (1/18 : ℚ) - ∑ i, max (realWeight i) 0 := by decide +kernel
  have bound := base_bound_of_digit_dual (q : ℚ) (1/18) (5/2) (820263891215820768070100383 / (7 * 56350324613573414198934))
    (10 : Fin 40) realWeight (fun i => digit i) (fun i => digitOffset i)
    digits_real lead_real combine_real slope_margin
  have final_bound : ((5/2 : ℚ) + 820263891215820768070100383 / (7 * 56350324613573414198934) +
      ∑ i, max (realWeight i) 0 * ((digitOffset i : ℚ) - 1)) /
      ((1/18 : ℚ) - ∑ i, max (realWeight i) 0) < 4765228 := by decide +kernel
  exact (not_lt_of_ge (by exact_mod_cast large : (4765228 : ℚ) ≤ q)) (bound.trans_lt final_bound)


private def nextBound (r : Fin 57) : ℤ := ([10, 91, 525, 2161, 6675, 16057, 30767, 47673, 60260, 62404, 52949, 36666, 20543, 9180, 3197, 838, 155, 19, 0, 19, 171, 969, 3877, 11635, 27153, 50438, 75675, 92517, 92549, 75753, 50528, 27225, 11678, 3897, 976, 172, 19, 0, 19, 171, 969, 3877, 11635, 27153, 50438, 75675, 92517, 92548, 75752, 50527, 27225, 11678, 3897, 976, 172, 19, 0] : List ℤ).getD r.val 0

private def currentBound (r : Fin 57) : ℤ := ([0, 10, 91, 525, 2161, 6675, 16057, 30767, 47673, 60260, 62404, 52949, 36666, 20543, 9180, 3197, 838, 155, 19, 0, 19, 171, 969, 3877, 11635, 27153, 50438, 75675, 92517, 92549, 75753, 50528, 27225, 11678, 3897, 976, 172, 19, 0, 19, 171, 969, 3877, 11635, 27153, 50438, 75675, 92517, 92548, 75752, 50527, 27225, 11678, 3897, 976, 172, 19] : List ℤ).getD r.val 0

private def previousRow (r : Fin 57) : Fin 57 := ⟨r.val - 1, by have := r.isLt; omega⟩

private def currentCarry (carry : Fin 54 → ℤ) (r : Fin 57) : ℤ :=
  ∑ i, currentCoefficient r i * carry i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem constant_carry_eq (carry : Fin 54 → ℤ) (r : Fin 57) :
    nineteenConstantCarry carry r = referenceBase r * nineteenNextCarry carry r - currentCarry carry r := by
  simp_rw [nineteenConstantCarry, nineteenNextCarry, currentCarry, constantCoefficient,
    sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

private def rowGain (r : Fin 57) : ℤ :=
  max (∑ j, max (nineteenDigitMatrix r j) 0) (∑ j, max (-(nineteenDigitMatrix r j)) 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem current_coefficient_eq : ∀ r j, currentCoefficient r j =
    if r.val % 19 = 0 then 0 else nextCoefficient (previousRow r) j := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem current_bound_eq : ∀ r, currentBound r =
    if r.val % 19 = 0 then 0 else nextBound (previousRow r) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem last_next_coefficient_zero : ∀ r, r.val % 19 = 18 → ∀ j, nextCoefficient r j = 0 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem last_next_bound_nonneg : ∀ r, r.val % 19 = 18 → 0 ≤ nextBound r := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem next_bound_eq : ∀ r, r.val % 19 ≠ 18 →
    nextBound r = rowGain r + currentBound r / (541 + referenceBase r) := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem carry_bound_eq : ∀ r, |referenceBase r| * nextBound r + currentBound r = nineteenCarryBound r := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem reference_pos : ∀ r, 0 < 541 + referenceBase r := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem digit_offset_bound : ∀ r j,
    nineteenDigitMatrix r j ≠ 0 → digitOffset j ≤ referenceBase r + 1 := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The carry bounds follow from the digit ranges and adjacent-base
coefficient identities at every first interior base at least 541. -/
theorem nineteen_actual_carry_bounds {q : ℤ} (hq : 541 ≤ q) (digit : Fin 40 → ℤ) (carry : Fin 54 → ℤ)
    (valid : ∀ i, 0 ≤ digit i ∧ digit i ≤ q + digitOffset i - 1)
    (equations : ∀ r, (∑ j, nineteenDigitMatrix r j * digit j) =
      q * nineteenNextCarry carry r + nineteenConstantCarry carry r) :
    ∀ r, |nineteenConstantCarry carry r| ≤ nineteenCarryBound r := by
  have current_identity (r : Fin 57) : currentCarry carry r =
      if r.val % 19 = 0 then 0 else nineteenNextCarry carry (previousRow r) := by
    by_cases first : r.val % 19 = 0 <;>
      simp [currentCarry, nineteenNextCarry, current_coefficient_eq, first]
  have induction_bound (n : ℕ) : ∀ r : Fin 57, r.val = n →
      |nineteenNextCarry carry r| ≤ nextBound r := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro r index
      by_cases last : r.val % 19 = 18
      · have eq : nineteenNextCarry carry r = 0 := by
          simp [nineteenNextCarry, last_next_coefficient_zero r last]
        simpa [eq] using last_next_bound_nonneg r last
      have before : |currentCarry carry r| ≤ currentBound r := by
        rw [current_identity, current_bound_eq]
        by_cases first : r.val % 19 = 0
        · simp [first]
        · rw [if_neg first, if_neg first]
          have precedes : (previousRow r).val < n := by
            dsimp [previousRow]
            have neq : r.val ≠ 0 := by intro h; simp [h] at first
            omega
          exact ih (previousRow r).val precedes (previousRow r) rfl
      have gain : |∑ j, nineteenDigitMatrix r j * digit j| ≤ rowGain r * (q + referenceBase r) := by
        apply signed_row_gain_bound _ digit (by linarith [reference_pos r])
        intro j supported
        exact ⟨(valid j).1, by linarith [(valid j).2, digit_offset_bound r j supported]⟩
      have recurrence : (q + referenceBase r) * nineteenNextCarry carry r =
          (∑ j, nineteenDigitMatrix r j * digit j) + currentCarry carry r := by
        rw [equations, constant_carry_eq]
        ring
      rw [next_bound_eq r last]
      exact carry_bound_step (reference_pos r) (by omega) gain before recurrence
  have all_next (r : Fin 57) : |nineteenNextCarry carry r| ≤ nextBound r := induction_bound r.val r rfl
  intro r
  have before : |currentCarry carry r| ≤ currentBound r := by
    rw [current_identity, current_bound_eq]
    by_cases first : r.val % 19 = 0
    · simp [first]
    · simpa only [if_neg first] using all_next (previousRow r)
  rw [constant_carry_eq, ← carry_bound_eq]
  calc
    _ ≤ |referenceBase r * nineteenNextCarry carry r| + |currentCarry carry r| := by
      rw [sub_eq_add_neg]
      simpa only [abs_neg] using abs_add_le (referenceBase r * nineteenNextCarry carry r) (-currentCarry carry r)
    _ ≤ _ := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (all_next r) (abs_nonneg _)) before

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The carry-side cutoff with only the digit bounds and the carry
equations supplied by the original representations. -/
theorem no_nineteen_large_interior_base {q : ℤ} (large : 4765228 ≤ q)
    (digit : Fin 40 → ℤ) (carry : Fin 54 → ℤ)
    (valid : ∀ i, 0 ≤ digit i ∧ digit i ≤ q + digitOffset i - 1)
    (leading : q - 45 ≤ 18 * digit 10)
    (equations : ∀ r, (∑ j, nineteenDigitMatrix r j * digit j) =
      q * nineteenNextCarry carry r + nineteenConstantCarry carry r) : False :=
  nineteen_digit_carry_cutoff large digit carry valid leading equations
    (nineteen_actual_carry_bounds (by omega) digit carry valid equations)

/-- Index the coefficient row for a local adjacent-base comparison. -/
private def nineteenComparisonRow (g : Fin 3) (i : ℕ) : Fin 57 :=
  ⟨19 * g.val + i % 19, by have := g.isLt; have := Nat.mod_lt i (by decide : 0 < 19); omega⟩

private def nineteenComparisonBase (q : ℤ) (g : Fin 3) : ℤ := q + if g.val = 2 then 1 else 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem compare_row_group (g : Fin 3) (i : ℕ) : (nineteenComparisonRow g i).val / 19 = g.val := by
  dsimp [nineteenComparisonRow]
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem compare_row_base (q : ℤ) (g : Fin 3) (i : ℕ) :
    q + referenceBase (nineteenComparisonRow g i) = nineteenComparisonBase q g := by
  simp [referenceBase, nineteenComparisonBase, compare_row_group]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The cutoff applied directly to vanishing adjacent-base difference
polynomials at the proposed first interior base. -/
theorem no_nineteen_large_with_equal_evaluations {q : ℤ} (large : 4765228 ≤ q)
    (digit : Fin 40 → ℤ)
    (valid : ∀ i, 0 ≤ digit i ∧ digit i ≤ q + digitOffset i - 1)
    (leading : q - 45 ≤ 18 * digit 10)
    (evaluations : ∀ g, (∑ i ∈ Finset.range 19,
      (∑ j, nineteenDigitMatrix (nineteenComparisonRow g i) j * digit j) * (nineteenComparisonBase q g)^i) = 0) :
    False := by
  let bound := ∑ r : Fin 57, rowGain r
  have gain_nonnegative (r : Fin 57) : 0 ≤ rowGain r :=
    (Finset.sum_nonneg (fun _ _ => le_max_right _ _)).trans (le_max_left _ _)
  have bound_nonnegative : 0 ≤ bound := Finset.sum_nonneg (fun r _ => gain_nonnegative r)
  have sums (g : Fin 3) (i : ℕ) :
      |∑ j, nineteenDigitMatrix (nineteenComparisonRow g i) j * digit j| ≤ bound * nineteenComparisonBase q g := by
    let r := nineteenComparisonRow g i
    rw [← compare_row_base q g i]
    have nonnegative : 0 ≤ q + referenceBase r := by linarith [reference_pos r]
    have coefficients := signed_row_gain_bound (nineteenDigitMatrix r) digit nonnegative
      (fun j supported => ⟨(valid j).1, by linarith [(valid j).2, digit_offset_bound r j supported]⟩)
    exact coefficients.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun r _ => gain_nonnegative r) (Finset.mem_univ r)) nonnegative)
  have row_carries (g : Fin 3) : ∃ c : ℕ → ℤ, c 0 = 0 ∧ c 19 = 0 ∧
      ∀ i < 19, nineteenComparisonBase q g * c (i + 1) =
        (∑ j, nineteenDigitMatrix (nineteenComparisonRow g i) j * digit j) + c i := by
    have qpos : 2 ≤ nineteenComparisonBase q g := by
      rw [← compare_row_base q g 0]
      linarith [reference_pos (nineteenComparisonRow g 0)]
    obtain ⟨c, left, right, recurrence⟩ := bounded_carries_of_zero_expansion qpos bound_nonnegative
      (initial := 0) (by constructor <;> linarith)
      (fun i (_ : i < 19) => by
        obtain ⟨lo, hi⟩ := abs_le.mp (sums g i)
        exact ⟨by simpa only [neg_mul] using lo, hi⟩)
      (by simpa only [zero_add] using evaluations g)
    exact ⟨c, left, right, fun i hi => (recurrence i hi).1⟩
  choose c c_start c_end c_step using row_carries
  let g (r : Fin 57) : Fin 3 := ⟨r.val / 19, by have := r.isLt; omega⟩
  let data (j : Fin 54) := c ⟨j.val / 18, by have := j.isLt; omega⟩ (j.val % 18 + 1)
  have next (r : Fin 57) : nineteenNextCarry data r = c (g r) (r.val % 19 + 1) := by
    by_cases last : r.val % 19 = 18
    · simp [nineteenNextCarry, last_next_coefficient_zero r last, last, c_end]
    have short : r.val % 19 < 18 := by omega
    let j : Fin 54 := ⟨(r.val / 19) * 18 + r.val % 19, by have := r.isLt; omega⟩
    have div_value : j.val / 18 = (g r).val := by dsimp [j, g]; omega
    have mod_value : j.val % 18 = r.val % 19 := by dsimp [j]; omega
    unfold nineteenNextCarry
    rw [Finset.sum_eq_single j]
    · simp [nextCoefficient, j, short, data, show (r.val / 19 * 18 + r.val % 19) / 18 = (g r).val from div_value,
        show (r.val / 19 * 18 + r.val % 19) % 18 = r.val % 19 from mod_value]
    · intro i _ different
      have neq : i.val ≠ (r.val / 19) * 18 + r.val % 19 := fun eq => different (Fin.ext eq)
      simp [nextCoefficient, neq]
    · simp
  have previous (r : Fin 57) : currentCarry data r = c (g r) (r.val % 19) := by
    by_cases first : r.val % 19 = 0
    · simp [currentCarry, current_coefficient_eq, first, c_start]
    have same_group : g (previousRow r) = g r := by
      apply Fin.ext
      dsimp [g, previousRow]
      omega
    have previous_pos : (previousRow r).val % 19 + 1 = r.val % 19 := by
      dsimp [previousRow]
      omega
    simpa only [currentCarry, current_coefficient_eq, if_neg first, nineteenNextCarry] using
      (show nineteenNextCarry data (previousRow r) = c (g r) (r.val % 19) by
        rw [next, same_group, previous_pos])
  apply no_nineteen_large_interior_base large digit data valid leading
  intro r
  have index : nineteenComparisonRow (g r) (r.val % 19) = r := by
    apply Fin.ext
    dsimp [nineteenComparisonRow, g]
    omega
  have recurrence := c_step (g r) (r.val % 19) (by omega)
  rw [index, ← compare_row_base q (g r) (r.val % 19), index, ← next, ← previous] at recurrence
  rw [constant_carry_eq]
  linear_combination -recurrence

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- Four equal nineteen-digit reciprocal representations satisfying
the shared leading digit estimate have first interior base below
4765228. -/
theorem no_nineteen_large_equal_representations {q : ℤ} (large : 4765228 ≤ q)
    (digit : Fin 40 → ℤ) (number : ℤ)
    (valid : ∀ i, 0 ≤ digit i ∧ digit i ≤ q + digitOffset i - 1)
    (leading : q - 45 ≤ 18 * digit 10)
    (same : ∀ h : Fin 4,
      nineteenRepresentation ((h.val : ℤ) - 1) (q + (h.val : ℤ) - 1) digit = number) : False := by
  have at_left : nineteenRepresentation (-1) (q + -1) digit = number := by
    simpa [sub_eq_add_neg] using same 0
  have at_center : nineteenRepresentation 0 q digit = number := by simpa using same 1
  have at_right : nineteenRepresentation 1 (q + 1) digit = number := by
    simpa [show q + 2 - 1 = q + 1 by ring] using same 2
  have at_end : nineteenRepresentation 2 (q + 2) digit = number := by
    simpa [show q + 3 - 1 = q + 2 by ring] using same 3
  apply no_nineteen_large_with_equal_evaluations large digit valid leading
  intro g
  let reference : ℤ := if g.val = 2 then 1 else 0
  let neighbor : ℤ := if g.val = 0 then -1 else if g.val = 1 then 1 else 2
  let base := nineteenComparisonBase q g
  calc
    _ = ∑ i ∈ Finset.range 19, (∑ j, nineteenCarryDigitRow reference neighbor i j * digit j) * base^i := by
      apply Finset.sum_congr rfl
      intro i in_range
      have hi : i < 19 := Finset.mem_range.mp in_range
      have residue : (nineteenComparisonRow g i).val % 19 = i := by
        dsimp [nineteenComparisonRow]
        omega
      simp [nineteenDigitMatrix, referenceBase, neighborBase, compare_row_group, residue, reference, neighbor, base]
    _ = nineteenRepresentation reference base digit -
        nineteenRepresentation neighbor (base + (neighbor - reference)) digit :=
      nineteenCarryDigitRow_evaluates reference neighbor base digit
    _ = 0 := by
      fin_cases g <;> simp [reference, neighbor, base, nineteenComparisonBase, at_center, at_left, at_right,
        at_end, sub_eq_add_neg, show q + 1 + 1 = q + 2 by ring]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
/-- The explicit cutoff for four ordinary reciprocal rows of nineteen
digits, with a leading digit in the shared-index range. -/
theorem no_nineteen_large_palindromic_rows {q : ℤ} (large : 4765228 ≤ q)
    (digit : Fin 4 → Fin 19 → ℤ) (number : ℤ)
    (pal : ∀ h (i : Fin 19), digit h ⟨18 - i.val, by omega⟩ = digit h i)
    (valid : ∀ h i, 0 ≤ digit h i ∧ digit h i ≤ q + (h.val : ℤ) - 2)
    (leading : q - 45 ≤ 18 * digit 1 0)
    (same : ∀ h : Fin 4, (∑ i : Fin 19, digit h i * (q + (h.val : ℤ) - 1)^i.val) = number) :
    False := by
  let group (i : Fin 40) : Fin 4 := ⟨i.val / 10, by have := i.isLt; omega⟩
  let index (i : Fin 40) : Fin 19 := ⟨i.val % 10, by have := Nat.mod_lt i.val (by decide : 0 < 10); omega⟩
  let row (i : Fin 40) := digit (group i) (index i)
  have bounds (i : Fin 40) : 0 ≤ row i ∧ row i ≤ q + digitOffset i - 1 := by
    obtain ⟨lo, hi⟩ := valid (group i) (index i)
    exact ⟨lo, by dsimp [row, digitOffset, group] at hi ⊢; omega⟩
  have row_eq (h : Fin 4) (p : Fin 19) : row (nineteenRepresentationDigit h p) = digit h p := by
    have group_eq : group (nineteenRepresentationDigit h p) = h := by
      apply Fin.ext
      dsimp [group, nineteenRepresentationDigit]
      have := (reciprocalIndex 9 p).isLt
      omega
    have index_eq : (index (nineteenRepresentationDigit h p)).val = min p.val (18 - p.val) := by
      dsimp [index, nineteenRepresentationDigit, reciprocalIndex]
      have := (reciprocalIndex 9 p).isLt
      dsimp [reciprocalIndex] at this
      omega
    unfold row
    rw [group_eq]
    by_cases first : p.val ≤ 18 - p.val
    · have eq : index (nineteenRepresentationDigit h p) = p :=
        Fin.ext (index_eq.trans (min_eq_left first))
      rw [eq]
    · have eq : index (nineteenRepresentationDigit h p) = ⟨18 - p.val, by omega⟩ :=
        Fin.ext (index_eq.trans (min_eq_right (by omega)))
      rw [eq]
      exact pal h p
  apply no_nineteen_large_equal_representations large row number bounds
  · exact leading
  · intro h
    rw [nineteenRepresentation_eq_sum]
    simpa only [row_eq] using same h

theorem nineteen_leading_digit_of_prefix {q number j e t : ℕ} (base_valid : 2 ≤ q)
    (length : (q.digits number).length = 19)
    (palindrome : (q.digits number).reverse = q.digits number)
    (positive_index : 1 ≤ j) (offset : e ≤ 2)
    (top_digits :
      let first := (q * j + 9) / 18 - e
      number / q^17 = q * first + (9 * first + t) % q) :
    (q : ℤ) - 45 ≤ 18 * ((q.digits number).getD 0 0 : ℤ) := by
  let first := (q * j + 9) / 18 - e
  change number / q^17 = q * first + (9 * first + t) % q at top_digits
  have base_pos : 0 < q := by omega
  have highest : number / q^18 = first := by
    calc
      number / q^18 = number / q^17 / q := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ]
      _ = first := by
        rw [top_digits, Nat.mul_add_div base_pos, Nat.div_eq_of_lt (Nat.mod_lt _ base_pos), add_zero]
  have upper := Nat.lt_base_pow_length_digits (m := number) (by omega : 1 < q)
  rw [length, pow_succ] at upper
  have digit_lt : number / q^18 < q := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by
    simpa only [Nat.mul_comm] using upper)
  have within : 0 < (q.digits number).reverse.length := by simp [length]
  have reflected := List.getElem_of_eq palindrome within
  rw [List.getElem_reverse] at reflected
  have least_eq : (q.digits number).getD 0 0 = (q.digits number).getD 18 0 := by
    have zero_in_range : 0 < (q.digits number).length := by omega
    have eighteen_in_range : 18 < (q.digits number).length := by omega
    rw [List.getD_eq_getElem _ _ zero_in_range, List.getD_eq_getElem _ _ eighteen_in_range]
    simpa [length] using reflected.symm
  rw [least_eq, Nat.getD_digits number 18 base_valid, Nat.mod_eq_of_lt digit_lt, highest]
  have index_bound := Nat.mul_le_mul_left q positive_index
  rw [Nat.mul_one] at index_bound
  have rounded : q ≤ 18 * first + 45 := by dsimp [first]; omega
  have cast_bound : (q : ℤ) ≤ 18 * (first : ℤ) + 45 := by exact_mod_cast rounded
  linarith

/-- The finite interior-base cutoff for actual natural-number digit
lists of length nineteen with the shared-index leading digit estimate. -/
theorem no_large_nineteen_digit_palindromes {q number : ℕ} (large : 4765228 ≤ q)
    (lengths : ∀ h : Fin 4, ((q - 1 + h.val).digits number).length = 19)
    (palindrome : ∀ h : Fin 4, ((q - 1 + h.val).digits number).reverse = (q - 1 + h.val).digits number)
    (leading : (q : ℤ) - 45 ≤ 18 * ((q.digits number).getD 0 0 : ℤ)) : False := by
  let base (h : Fin 4) := q - 1 + h.val
  let entries (h : Fin 4) (i : Fin 19) : ℕ :=
    (base h).digits number |>.get ⟨i.val, by rw [lengths h]; exact i.isLt⟩
  have base_value (h : Fin 4) : (base h : ℤ) = (q : ℤ) + (h.val : ℤ) - 1 := by
    dsimp [base]
    rw [Nat.cast_sub (by omega : 1 ≤ q)]
    omega
  have rows_pal (h : Fin 4) (i : Fin 19) : entries h ⟨18 - i.val, by omega⟩ = entries h i := by
    have revIndex : i.val < ((base h).digits number).reverse.length := by
      rw [List.length_reverse, lengths h]
      exact i.isLt
    have same := List.getElem_of_eq (palindrome h) revIndex
    rw [List.getElem_reverse] at same
    simpa [entries, lengths h] using same
  have rows_range (h : Fin 4) (i : Fin 19) :
      0 ≤ (entries h i : ℤ) ∧ (entries h i : ℤ) ≤ (q : ℤ) + (h.val : ℤ) - 2 := by
    have base_gt : 1 < base h := by dsimp [base]; omega
    have member : entries h i ∈ (base h).digits number := List.get_mem _ _
    have upper := Nat.digits_lt_base base_gt member
    have upper_cast : (entries h i : ℤ) < (base h : ℤ) := by exact_mod_cast upper
    rw [base_value] at upper_cast
    exact ⟨by positivity, by omega⟩
  have base_one : base 1 = q := by dsimp [base]; omega
  have length_q : (q.digits number).length = 19 := by
    have length_one : ((base 1).digits number).length = 19 := lengths 1
    simpa only [base_one] using length_one
  have first : entries 1 0 = (q.digits number).getD 0 0 := by
    have in_range : 0 < (q.digits number).length := by omega
    rw [List.getD_eq_getElem _ _ in_range]
    simp [entries, base_one]
  have reconstructed (h : Fin 4) : List.ofFn (entries h) = (base h).digits number := by
    apply List.ext_getElem
    · rw [List.length_ofFn]
      exact (lengths h).symm
    · intro i left right
      rw [List.getElem_ofFn]
      rfl
  have value (h : Fin 4) : (∑ i : Fin 19, entries h i * (base h)^i.val) = number := by
    calc
      _ = Nat.ofDigits (base h) (List.ofFn (entries h)) := by
        simp only [Nat.ofDigits_eq_sum_mapIdx, List.mapIdx_eq_ofFn, List.get_ofFn, List.length_ofFn,
          Fin.val_cast, List.sum_ofFn]
        apply Finset.sum_congr rfl
        intro i _
        congr 2
      _ = _ := by rw [reconstructed, Nat.ofDigits_digits]
  have row_value (h : Fin 4) : (∑ i : Fin 19, (entries h i : ℤ) *
      ((q : ℤ) + (h.val : ℤ) - 1)^i.val) = (number : ℤ) := by
    rw [← base_value]
    exact_mod_cast value h
  apply no_nineteen_large_palindromic_rows (q := (q : ℤ)) (by exact_mod_cast large)
    (fun h i => entries h i) (number : ℤ)
  · intro h i
    exact_mod_cast rows_pal h i
  · exact rows_range
  · simpa only [first] using leading
  · exact row_value

theorem no_large_shared_prefix_nineteen_digit_palindromes {q number j e t : ℕ}
    (large : 4765228 ≤ q)
    (lengths : ∀ h : Fin 4, ((q - 1 + h.val).digits number).length = 19)
    (palindrome : ∀ h : Fin 4,
      ((q - 1 + h.val).digits number).reverse = (q - 1 + h.val).digits number)
    (positive_index : 1 ≤ j) (offset : e ≤ 2)
    (top_digits :
      let first := (q * j + 9) / 18 - e
      number / q^17 = q * first + (9 * first + t) % q) : False := by
  have interior : q - 1 + (1 : Fin 4).val = q := by omega
  apply no_large_nineteen_digit_palindromes large lengths palindrome
  exact nineteen_leading_digit_of_prefix (by omega)
    (by simpa only [interior] using lengths 1) (by simpa only [interior] using palindrome 1)
    positive_index offset top_digits

end FourBasePalindromes

namespace OMA.R_mo_268590_R1_H1_R1_H3_R1_H2_R2

open OMA.S_mo_268590 FourBasePalindromes

private theorem digitLength {b number : ℕ} (hb : 2 ≤ b)
    (lo : (b + 3)^18 ≤ number) (hi : number < b^19) (i : Fin 4) :
    ((b + i.val).digits number).length = 19 := by
  have base_valid : 1 < b + i.val := by omega
  have lower : (b + i.val)^18 ≤ number :=
    (Nat.pow_le_pow_left (by omega : b + i.val ≤ b + 3) 18).trans lo
  have upper : number < (b + i.val)^19 :=
    hi.trans_le (Nat.pow_le_pow_left (by omega : b ≤ b + i.val) 19)
  have lower_len := (Nat.lt_digits_length_iff base_valid number).mpr lower
  have upper_len := (Nat.digits_length_le_iff base_valid number).mpr upper
  omega

/-- Shared-index candidates at the other odd digit lengths. -/
def H1 : Prop := ∀ k b j e E t T z : ℕ, 4 ≤ k → k ≠ 9 → 2 ≤ b →
  let B := b + 1
  let C := B + 1
  let x (q j e : ℕ) := (q*j+k)/(2*k)-e
  let y (q j e t : ℕ) := (k*x q j e+t)%q
  let low (q j e t : ℕ) := x q j e + q*y q j e t
  let top (q j e t : ℕ) := q*x q j e + y q j e t
  let co : (B^2).Coprime (C^2) :=
    ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right B)).pow_left 2).pow_right 2
  let N := (Nat.chineseRemainder co (low B j e t) (low C j E T)).val + B^2*C^2*z
  6*k*(k+1) < B → 0 < j → B*j ≤ 2*k*B+k → C*j ≤ 2*k*C+k →
  e ≤ 2 → E ≤ 2 → t ≤ 2*k → T ≤ 2*k →
  (b+3)^(2*k) ≤ N → N < b^(2*k+1) →
  N/B^(2*k-1) = top B j e t → N/C^(2*k-1) = top C j E T →
  ¬ (∀ i < 4, NontrivPalindrome (b+i) N)

/-- A finite search for equal nineteen-digit palindromes. -/
def H2 : Prop := ∀ b number : ℕ, 2 ≤ b → 540 < b + 1 → b + 1 < 4765228 →
  (b + 3)^18 ≤ number → number < b^19 →
  ¬ (∀ i < 4, NontrivPalindrome (b+i) number)

theorem main : H1 → H2 → OMA.R_mo_268590_R1_H1_R1_H3_R1.H2 := by
  intro other finite_case k hk b j e E t T z hb
  by_cases len : k = 9
  · subst k
    dsimp only
    intro big jpos _ _ e2 _ _ _ lo hi topB _
    by_cases below : b + 1 < 4765228
    · exact finite_case b _ hb big below lo hi
    · intro palindrome
      refine no_large_shared_prefix_nineteen_digit_palindromes
        (q := b+1) (j := j) (e := e) (t := t) (by omega) ?_ ?_ jpos e2 topB
      · intro i
        simpa only [Nat.add_sub_cancel] using digitLength hb lo hi i
      · intro i
        simpa only [Nat.add_sub_cancel] using (palindrome i.val i.isLt).2
  · exact other k b j e E t T z hk len hb

end OMA.R_mo_268590_R1_H1_R1_H3_R1_H2_R2
