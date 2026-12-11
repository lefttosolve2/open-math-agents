import OMAReductions.R_oeis_a281146_R1

/-!
# The generating function of the Rule 515 axis reading

Colin Barker conjectured this identity for OEIS A281146 on 22 February 2017.
We use the Rule 515 statement formalized by @longling12 and the H4 split
credited to @eltociear. The radial argument and series calculation below
are independent of the previously reported recurrence typo at n = 4.

After the initial state, a site of Manhattan radius r is on exactly when it
is at the origin, beyond the n-th diamond, or at even radius at most n - 2.
On the nonnegative axis, two more time steps prepend digits 10 for n ≥ 2.
-/

namespace Rule515
open OMA.S_oeis_a281146

def lit (n : ℕ) (r : ℤ) : Prop :=
  r = 0 ∨ (0 < n ∧ ((n:ℤ) < r ∨ (r % 2 = 0 ∧ r + 2 ≤ n)))

theorem bit_rule (c a b d e : Bool) :
    Nat.testBit 515 (c.toNat + 2*(a.toNat+b.toNat+d.toNat+e.toNat)) = true ↔
    (a = false ∧ b = false ∧ d = false ∧ e = false) ∨
    (c = true ∧ a = true ∧ b = true ∧ d = true ∧ e = true) := by
  cases c <;> cases a <;> cases b <;> cases d <;> cases e <;> decide

theorem neighbors (P : ℤ → Prop) (x y : ℤ) (h : 0 < |x| + |y|) :
    (P (|x-1|+|y|) ∧ P (|x+1|+|y|) ∧ P (|x|+|y-1|) ∧ P (|x|+|y+1|)) ↔
    P (|x|+|y|-1) ∧ P (|x|+|y|+1) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
  all_goals simp (disch := omega) only [abs_of_nonneg, abs_of_nonpos] at *
  all_goals ring_nf at *
  all_goals tauto

theorem advance (n : ℕ) (r : ℤ) (h : 0 < r) :
    ((¬ lit n (r-1) ∧ ¬ lit n (r+1)) ∨
      (lit n r ∧ lit n (r-1) ∧ lit n (r+1))) ↔ lit (n+1) r := by
  unfold lit
  push_cast
  omega

theorem radial (n : ℕ) (x y : ℤ) : state n x y = true ↔ lit n (|x|+|y|) := by
  induction n generalizing x y with
  | zero =>
    simp only [state, decide_eq_true_eq, lit, lt_self_iff_false, false_and, or_false]
    constructor
    · rintro ⟨rfl,rfl⟩; norm_num
    · intro h
      have hx := abs_nonneg x
      have hy := abs_nonneg y
      exact ⟨abs_eq_zero.mp (by omega),abs_eq_zero.mp (by omega)⟩
  | succ n ih =>
    rw [state, bit_rule]
    simp only [Bool.eq_false_iff, ne_eq, ih]
    by_cases h : 0 < |x|+|y|
    · rw [neighbors (fun r => ¬ lit n r) x y h, neighbors (lit n) x y h, advance n _ h]
    · have hx : x = 0 := abs_eq_zero.mp (by have := abs_nonneg x; have := abs_nonneg y; omega)
      have hy : y = 0 := abs_eq_zero.mp (by have := abs_nonneg x; have := abs_nonneg y; omega)
      subst x; subst y
      norm_num [lit]
      omega
end Rule515

namespace Rule515
open OMA.S_oeis_a281146 Finset PowerSeries

lemma axis (n j : ℕ) : state n j 0 = true ↔ lit n j := by
  simpa using radial n (j:ℤ) 0

lemma digit_shift (n j : ℕ) (hn : 2 ≤ n) :
    state (n+2) (↑(j+2):ℤ) 0 = state n j 0 := by
  apply Bool.eq_iff_iff.mpr
  rw [axis, axis]
  unfold lit
  push_cast
  omega

lemma axis_zero (n : ℕ) : state n (0:ℤ) 0 = true := by
  apply (radial n 0 0).2
  simp [lit]

lemma axis_one (n : ℕ) (hn : 1 ≤ n) : state n (1:ℤ) 0 = false := by
  rw [Bool.eq_false_iff]
  intro h
  have h' := (radial n 1 0).1 h
  norm_num [lit] at h'
  omega

lemma plus_two (n : ℕ) (hn : 2 ≤ n) : a (n+2) = a n + 10^(n+2) := by
  unfold a
  rw [sum_range_succ', sum_range_succ']
  simp only [Nat.cast_zero, Nat.cast_one, axis_zero, Bool.toNat_true,
    Nat.sub_zero, one_mul]
  have h1 := axis_one (n+2) (by omega)
  simp only [Nat.zero_add, Nat.cast_one, h1, Bool.toNat_false, Int.natCast_zero, zero_mul, add_zero]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [show i+1+1=i+2 by omega, digit_shift n i hn, show n+2-(i+2)=n-i by omega]

theorem a0 : a 0 = 1 := by decide +kernel
theorem a1 : a 1 = 10 := by decide +kernel
theorem a2 : a 2 = 100 := by decide +kernel
theorem a3 : a 3 = 1000 := by decide +kernel

def geometric : ℤ⟦X⟧ := PowerSeries.mk (fun n => (10:ℤ)^n)

theorem geometric_eq : geometric * (1 - (C (10 : ℤ)) * X) = 1 := by
  rw [mul_sub, mul_one, show geometric * (C (10 : ℤ) * X) = (C (10 : ℤ)) * (geometric * X) by ring]
  ext n
  simp only [map_sub, coeff_C_mul]
  cases n with
  | zero => simp [geometric]
  | succ n =>
    rw [coeff_succ_mul_X]
    simp [geometric, pow_succ, mul_comm]

theorem two_step_series : PowerSeries.mk a * (1-X^2) =
    geometric - X^2 - (C (10 : ℤ))*X^3 := by
  rw [mul_sub, mul_one]
  ext n
  simp only [map_sub, coeff_C_mul_X_pow]
  simp only [coeff_mk, coeff_mul_X_pow', geometric, coeff_X_pow]
  match n with
  | 0 => norm_num [a0]
  | 1 => norm_num [a0,a1]
  | 2 => norm_num [a0,a1,a2]
  | 3 => norm_num [a0,a1,a2,a3]
  | n+4 =>
    rw [show n+4=(n+2)+2 by omega, plus_two _ (by omega)]
    simp

theorem series : OMA.R_oeis_a281146_R1.H4 := by
  unfold OMA.R_oeis_a281146_R1.H4
  have h10 : C (10 : ℤ) = 10 := by norm_num
  have h : (PowerSeries.mk a) * ((1-X)*(1+X)*(1-10*X)) =
      (PowerSeries.mk a * (1-X^2)) * (1-10*X) := by ring
  have hg := geometric_eq
  rw [h10] at hg
  rw [h, two_step_series, h10]
  linear_combination hg

end Rule515

theorem OMA.solution : OMA.R_oeis_a281146_R1.H4 := Rule515.series
