import OMAStatements.S_oeis_a083834
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e6b493726f50111fb5801cd6e3c361e951ffe5fe/proofs/oeis-a083834.lean (via LTS Wiki)
-- The digit lookup and reflection lemmas adapt getD_digits and pal_to_IsPal.

namespace OMA.DecimalReflection

private def digit (p i : ℕ) := p / 10 ^ i % 10

private lemma lookup (p i : ℕ) : (Nat.digits 10 p).getD i 0 = digit p i := by
  unfold digit
  induction i generalizing p with
  | zero =>
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hp]
      simp
  | succ i ih =>
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hp,
        List.getD_cons_succ, ih, pow_succ', Nat.div_div_eq_div_mul]

private lemma reflect_digit {p i : ℕ} (h : List.Palindrome (Nat.digits 10 p))
    (hi : i < (Nat.digits 10 p).length) :
    digit p i = digit p ((Nat.digits 10 p).length - 1 - i) := by
  have hr := List.Palindrome.iff_reverse_eq.mp h
  have hj : (Nat.digits 10 p).length - 1 - i < (Nat.digits 10 p).length := by omega
  have e : (Nat.digits 10 p).reverse[i]? =
      (Nat.digits 10 p)[(Nat.digits 10 p).length - 1 - i]? := by
    apply List.getElem?_reverse'
    omega
  rw [hr, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at e
  rw [← lookup, ← lookup, List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
  exact Option.some_injective _ e

private lemma outside {p i : ℕ} (hi : (Nat.digits 10 p).length ≤ i) : digit p i = 0 := by
  have h : p < 10 ^ i :=
    lt_of_lt_of_le (Nat.lt_base_pow_length_digits (by decide : 1 < 10))
      (pow_le_pow_right₀ (by norm_num) hi)
  unfold digit
  rw [Nat.div_eq_of_lt h, Nat.zero_mod]

private lemma length_bound (p : ℕ) :
    (Nat.digits 10 (5 * p + 1)).length ≤ (Nat.digits 10 p).length + 1 := by
  have hp : p < 10 ^ (Nat.digits 10 p).length := Nat.lt_base_pow_length_digits (by decide)
  have hq : 5 * p + 1 < 10 ^ ((Nat.digits 10 p).length + 1) := by
    rw [pow_succ]
    omega
  have hn : 5 * p + 1 ≠ 0 := by omega
  rw [Nat.length_digits 10 _ (by decide) hn]
  by_contra h
  have hle : 10 ^ ((Nat.digits 10 p).length + 1) ≤ 10 ^ Nat.log 10 (5 * p + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have := Nat.pow_log_le_self 10 hn
  omega

/-- Dropping the units digit of 5p+1 gives p/2. Modulo 5 the next
digit therefore depends only on the preceding digit of p. -/
private lemma half_digit (p i : ℕ) :
    digit (5 * p + 1) (i + 1) % 5 = digit p i / 2 := by
  have h : (5 * p + 1) / 10 ^ (i + 1) = p / 10 ^ i / 2 := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul, show (5 * p + 1) / 10 = p / 2 by omega,
      Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm 2]
  unfold digit
  rw [h]
  omega

/-- Reflect first in p and then in 5p+1. The latter has at most one
extra digit, so the second reflection returns to a strictly smaller index. -/
private lemma residue {p : ℕ} (hp : List.Palindrome (Nat.digits 10 p))
    (hq : List.Palindrome (Nat.digits 10 (5 * p + 1))) (i : ℕ) :
    digit (5 * p + 1) i % 5 ≤ 1 := by
  have hl := length_bound p
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : (Nat.digits 10 (5 * p + 1)).length ≤ i
    · rw [outside hi]
      decide
    cases i with
    | zero =>
      simp only [digit, pow_zero, Nat.div_one]
      omega
    | succ i =>
      have hip : i < (Nat.digits 10 p).length := by omega
      rw [half_digit, reflect_digit hp hip, ← half_digit]
      let j := (Nat.digits 10 p).length - 1 - i + 1
      change digit (5 * p + 1) j % 5 ≤ 1
      by_cases hj : (Nat.digits 10 (5 * p + 1)).length ≤ j
      · rw [outside hj]
        decide
      · rw [reflect_digit hq (lt_of_not_ge hj)]
        exact ih _ (by unfold j; omega)

end OMA.DecimalReflection

open OMA.DecimalReflection in
theorem OMA.solution : type_of% @OMA.S_oeis_a083834.main := by
  intro p hp hq d hd
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.mp hd
  have hdigit := lookup (5 * p + 1) i
  rw [List.getD_eq_getElem _ _ hi, he] at hdigit
  rw [hdigit]
  have hs := residue hp hq i
  have hb : digit (5 * p + 1) i < 10 := Nat.mod_lt _ (by decide : 0 < 10)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega
