import OMAStatements.S_mo_390459

namespace OMA.R_mo_390459_R1

private theorem reduce_form (height : ℕ) : ∀ first middle last left right : ℤ,
    first.toNat = height → 0 < first → first * last - middle ^ 2 = 21 →
    ∃ small cross large horizontal vertical : ℤ, 0 < small ∧ small ≤ large ∧
      -small ≤ 2 * cross ∧ 2 * cross ≤ small ∧ small * large - cross ^ 2 = 21 ∧
      small * horizontal ^ 2 + 2 * cross * horizontal * vertical + large * vertical ^ 2 =
        first * left ^ 2 + 2 * middle * left * right + last * right ^ 2 := by
  induction height using Nat.strong_induction_on with
  | h height descent =>
    intro first middle last left right length positive determinant
    let shift := (middle + first / 2) / first
    let center := middle - first * shift
    let other := first * shift ^ 2 - 2 * middle * shift + last
    let translated := left + shift * right
    have remainder := Int.emod_add_mul_ediv (middle + first / 2) first
    have lower := Int.emod_nonneg (middle + first / 2) (ne_of_gt positive)
    have upper := Int.emod_lt_of_pos (middle + first / 2) positive
    have centered : -first ≤ 2 * center ∧ 2 * center ≤ first := by
      dsimp [center, shift]; omega
    have newdet : first * other - center ^ 2 = 21 := by
      dsimp [other, center]; linear_combination determinant
    have value : first * translated ^ 2 + 2 * center * translated * right + other * right ^ 2 =
        first * left ^ 2 + 2 * middle * left * right + last * right ^ 2 := by
      dsimp [translated, other, center]; ring
    by_cases ordered : first ≤ other
    · exact ⟨first, center, other, translated, right, positive, ordered,
        centered.1, centered.2, newdet, value⟩
    · have other_pos : 0 < other := by
        by_contra! nonpositive
        nlinarith [mul_nonpos_of_nonneg_of_nonpos positive.le nonpositive, sq_nonneg center]
      obtain ⟨small, cross, large, horizontal, vertical, pos, order, lo, hi, det, same⟩ :=
        descent other.toNat (by omega) other center first right translated rfl other_pos
          (by nlinarith only [newdet])
      exact ⟨small, cross, large, horizontal, vertical, pos, order, lo, hi, det,
        by linear_combination same + value⟩

private theorem select_class {target small cross large horizontal vertical : ℤ}
    (pos : 0 < small) (order : small ≤ large) (lo : -small ≤ 2 * cross)
    (hi : 2 * cross ≤ small) (det : small * large - cross ^ 2 = 21)
    (value : small * horizontal ^ 2 + 2 * cross * horizontal * vertical + large * vertical ^ 2 =
      84 * target + 5) : ∃ left right : ℤ,
      5 * left ^ 2 + 4 * left * right + 5 * right ^ 2 = 84 * target + 5 := by
  have cap : small ≤ 5 := by
    have discriminant := mul_nonneg (show 0 ≤ small + 2 * cross by omega)
      (show 0 ≤ small - 2 * cross by omega)
    have area := mul_nonneg pos.le (sub_nonneg.mpr order)
    by_contra! oversized
    have : 36 ≤ small ^ 2 := by nlinarith [sq_nonneg (small - 6)]
    nlinarith only [discriminant, area, det, this]
  have low_cross : -2 ≤ cross := by omega
  have high_cross : cross ≤ 2 := by omega
  have options : (small = 1 ∧ cross = 0 ∧ large = 21) ∨
      (small = 2 ∧ cross = -1 ∧ large = 11) ∨ (small = 2 ∧ cross = 1 ∧ large = 11) ∨
      (small = 3 ∧ cross = 0 ∧ large = 7) ∨ (small = 5 ∧ cross = -2 ∧ large = 5) ∨
      (small = 5 ∧ cross = 2 ∧ large = 5) := by
    interval_cases small <;> interval_cases cross <;> norm_num at det ⊢ <;> omega
  have at_mod (modulus : ℕ) (zero : (84 : ZMod modulus) = 0) :
      (small : ZMod modulus) * (horizontal : ZMod modulus) ^ 2 +
      2 * (cross : ZMod modulus) * (horizontal : ZMod modulus) * (vertical : ZMod modulus) +
      (large : ZMod modulus) * (vertical : ZMod modulus) ^ 2 = 5 := by
    have image := congrArg (fun term : ℤ => (term : ZMod modulus)) value
    push_cast at image
    simpa only [zero, zero_mul, zero_add] using image
  rcases options with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have impossible : ∀ left right : ZMod 3, left ^ 2 + 21 * right ^ 2 ≠ 5 := by decide
    exact (impossible _ _ (by simpa using at_mod 3 (by decide))).elim
  · have impossible : ∀ left right : ZMod 7,
        2 * left ^ 2 + 2 * (-1) * left * right + 11 * right ^ 2 ≠ 5 := by decide
    exact (impossible _ _ (by simpa using at_mod 7 (by decide))).elim
  · have impossible : ∀ left right : ZMod 7,
        2 * left ^ 2 + 2 * left * right + 11 * right ^ 2 ≠ 5 := by decide
    exact (impossible _ _ (by simpa using at_mod 7 (by decide))).elim
  · have impossible : ∀ left right : ZMod 3, 3 * left ^ 2 + 7 * right ^ 2 ≠ 5 := by decide
    exact (impossible _ _ (by simpa using at_mod 3 (by decide))).elim
  · exact ⟨horizontal, -vertical, by linear_combination value⟩
  · exact ⟨horizontal, vertical, by linear_combination value⟩

private theorem signed_coordinate {period term : ℤ}
    (residue : term % period = 1 ∨ term % period = period - 1) :
    ∃ axis : ℤ, (period * axis + 1) ^ 2 = term ^ 2 := by
  have division := Int.emod_add_mul_ediv term period
  rcases residue with normal | reverse
  · refine ⟨term / period, ?_⟩
    rw [show period * (term / period) + 1 = term by omega]
  · refine ⟨-(term / period) - 1, ?_⟩
    rw [show period * (-(term / period) - 1) + 1 = -term by
      rw [reverse] at division; nlinarith only [division]]
    ring

private theorem to_polynomial {target left right : ℤ}
    (value : 5 * left ^ 2 + 4 * left * right + 5 * right ^ 2 = 84 * target + 5) :
    ∃ horizontal vertical : ℤ,
      3 * horizontal ^ 2 + horizontal + 7 * vertical ^ 2 + vertical = 2 * target := by
  have at_mod (modulus : ℕ) (zero : (84 : ZMod modulus) = 0) :
      5 * (left : ZMod modulus) ^ 2 + 4 * (left : ZMod modulus) * (right : ZMod modulus) +
      5 * (right : ZMod modulus) ^ 2 = 5 := by
    have image := congrArg (fun term : ℤ => (term : ZMod modulus)) value
    push_cast at image
    simpa only [zero, zero_mul, zero_add] using image
  have six : ∀ first second : ZMod 6, 5 * first ^ 2 + 4 * first * second + 5 * second ^ 2 = 5 →
      (first + second).val = 1 ∨ (first + second).val = 5 := by decide
  have fourteen : ∀ first second : ZMod 14,
      5 * first ^ 2 + 4 * first * second + 5 * second ^ 2 = 5 →
      (first - second).val = 1 ∨ (first - second).val = 13 := by decide
  have first_residue : (left + right) % 6 = 1 ∨ (left + right) % 6 = 6 - 1 := by
    have lift : (((left : ZMod 6) + (right : ZMod 6)).val : ℤ) = (left + right) % 6 := by
      simpa only [Int.cast_add, Nat.cast_ofNat] using ZMod.val_intCast (n := 6) (left + right)
    rcases six _ _ (at_mod 6 (by decide)) with yes | yes <;> omega
  have second_residue : (left - right) % 14 = 1 ∨ (left - right) % 14 = 14 - 1 := by
    have lift : (((left : ZMod 14) - (right : ZMod 14)).val : ℤ) = (left - right) % 14 := by
      simpa only [Int.cast_sub, Nat.cast_ofNat] using ZMod.val_intCast (n := 14) (left - right)
    rcases fourteen _ _ (at_mod 14 (by decide)) with yes | yes <;> omega
  obtain ⟨horizontal, horizontal_square⟩ := signed_coordinate first_residue
  obtain ⟨vertical, vertical_square⟩ := signed_coordinate second_residue
  exact ⟨horizontal, vertical, by nlinarith only [horizontal_square, vertical_square, value]⟩

private theorem consecutive_nonnegative (term : ℤ) : 0 ≤ term ^ 2 + term := by
  by_cases positive : 0 ≤ term
  · nlinarith [sq_nonneg term]
  · nlinarith [mul_nonneg_of_nonpos_of_nonpos (by omega : term ≤ 0) (by omega : term + 1 ≤ 0)]

def H1 : Prop := ∀ target : ℕ, 0 < target → ∃ exponent remainder : ℕ,
  remainder + 2 ^ exponent = target ∧ ∀ prime : ℕ, prime.Prime →
    (¬ ∃ root : ℤ, (prime : ℤ) ∣ root ^ 2 + 21) →
    Even ((84 * remainder + 5).factorization prime)

def H2 : Prop := ∀ number : ℕ, 0 < number →
  (∀ prime : ℕ, prime.Prime → (¬ ∃ root : ℤ, (prime : ℤ) ∣ root ^ 2 + 21) →
    Even (number.factorization prime)) → ∃ scale primitive : ℕ, 0 < primitive ∧
    number = scale ^ 2 * primitive ∧ ∃ root : ℤ, (primitive : ℤ) ∣ root ^ 2 + 21

theorem main : H1 → H2 → type_of% @OMA.S_mo_390459.main := by
  intro shifting primitive_root
  refine ⟨3 / 2, 0, 7 / 2, 1 / 2, 1 / 2, 0, Or.inl (by norm_num), ?_, ?_⟩
  · intro horizontal vertical
    obtain ⟨half_horizontal, first_eq⟩ := Int.even_mul_succ_self horizontal
    obtain ⟨half_vertical, second_eq⟩ := Int.even_mul_succ_self vertical
    refine ⟨horizontal ^ 2 + half_horizontal + 3 * vertical ^ 2 + half_vertical, ?_⟩
    have first : (horizontal : ℚ) * ((horizontal : ℚ) + 1) =
        (half_horizontal : ℚ) + (half_horizontal : ℚ) := by exact_mod_cast first_eq
    have second : (vertical : ℚ) * ((vertical : ℚ) + 1) =
        (half_vertical : ℚ) + (half_vertical : ℚ) := by exact_mod_cast second_eq
    push_cast
    nlinarith only [first, second]
  · intro target
    constructor
    · intro positive
      obtain ⟨exponent, remainder, sum, usable⟩ := shifting target.toNat (by omega)
      obtain ⟨scale, primitive, pos, factors, root, quotient, root_eq⟩ :=
        primitive_root (84 * remainder + 5) (by omega) usable
      have det : (primitive : ℤ) * quotient - root ^ 2 = 21 := by linarith
      obtain ⟨small, cross, large, horizontal, vertical, ps, ord, lo, hi, determinant, value⟩ :=
        reduce_form primitive primitive root quotient scale 0 (by simp) (by exact_mod_cast pos) det
      have factor_eq : 84 * (remainder : ℤ) + 5 = (scale : ℤ) ^ 2 * (primitive : ℤ) := by
        exact_mod_cast factors
      obtain ⟨left, right, class_eq⟩ := select_class ps ord lo hi determinant
        (by linear_combination value - factor_eq :
          small * horizontal ^ 2 + 2 * cross * horizontal * vertical + large * vertical ^ 2 =
          84 * (remainder : ℤ) + 5)
      obtain ⟨first, second, poly_eq⟩ := to_polynomial class_eq
      have poly_rat : 3 * (first : ℚ) ^ 2 + first + 7 * (second : ℚ) ^ 2 + second =
          2 * (remainder : ℚ) := by exact_mod_cast poly_eq
      have sum_int : (remainder : ℤ) + (2 : ℤ) ^ exponent = target := by
        have lifted : (remainder : ℤ) + (2 : ℤ) ^ exponent = (target.toNat : ℤ) := by exact_mod_cast sum
        omega
      have total : (remainder : ℚ) + (2 : ℚ) ^ exponent = target := by exact_mod_cast sum_int
      exact ⟨first, second, exponent, by nlinarith only [total, poly_rat]⟩
    · rintro ⟨horizontal, vertical, exponent, value⟩
      have first : 0 ≤ (horizontal : ℚ) ^ 2 + horizontal := by exact_mod_cast consecutive_nonnegative horizontal
      have second : 0 ≤ (vertical : ℚ) ^ 2 + vertical := by exact_mod_cast consecutive_nonnegative vertical
      have power_pos : 0 < (2 : ℚ) ^ exponent := by positivity
      have positive : 0 < (target : ℚ) := by
        nlinarith only [value, first, second, power_pos, sq_nonneg (horizontal : ℚ), sq_nonneg (vertical : ℚ)]
      exact_mod_cast positive

end OMA.R_mo_390459_R1
