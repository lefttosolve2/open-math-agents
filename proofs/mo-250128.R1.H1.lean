import OMAReductions.R_mo_250128_R1

namespace OMA

private def factor (k : ℕ) : GaussianInt := ⟨1, (k : ℤ) + 1⟩
private def unitFactor : GaussianInt := ⟨1, 1⟩
private def oddReduced (m : ℕ) : GaussianInt := ⟨(m : ℤ) + 1, m⟩
private def pairReduced (m : ℕ) : GaussianInt := oddReduced m * factor (2 * m + 1)
private def pairProduct (m : ℕ) : GaussianInt := ∏ j ∈ Finset.range m, pairReduced j
private def fullProduct (n : ℕ) : GaussianInt := ∏ k ∈ Finset.range n, factor k

private theorem pairProduct_succ (m : ℕ) :
    pairProduct (m + 1) = pairProduct m * pairReduced m := Finset.prod_range_succ _ _

private theorem factor_even (m : ℕ) : factor (2 * m) = unitFactor * oddReduced m := by
  ext <;> simp [factor, unitFactor, oddReduced, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

private theorem product_odd (m : ℕ) : fullProduct (2 * m + 1) =
    fullProduct (2 * m) * (unitFactor * oddReduced m) := by
  rw [fullProduct, Finset.prod_range_succ, factor_even]
  rfl

private theorem product_even (m : ℕ) :
    fullProduct (2 * m) = unitFactor ^ m * pairProduct m := by
  induction m with
  | zero => simp [fullProduct, pairProduct]
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, fullProduct,
      Finset.prod_range_succ]
    change fullProduct (2 * m + 1) * factor (2 * m + 1) = _
    rw [product_odd, ih, pow_succ, pairProduct_succ, pairReduced]
    ac_rfl

private def cong4 (z w : GaussianInt) : Prop :=
  (z.re ≡ w.re [ZMOD 4]) ∧ (z.im ≡ w.im [ZMOD 4])

private theorem cong4_mul {a b c d : GaussianInt} (hab : cong4 a b) (hcd : cong4 c d) :
    cong4 (a * c) (b * d) := by
  rcases hab with ⟨hr, hi⟩
  rcases hcd with ⟨hs, hj⟩
  exact ⟨(hr.mul hs).add ((hi.mul_left (-1)).mul hj), (hr.mul hj).add (hi.mul hs)⟩

private theorem oddReduced_period (m : ℕ) : cong4 (oddReduced (m + 8)) (oddReduced m) := by
  simp only [cong4, oddReduced, Int.ModEq]
  push_cast
  constructor <;> omega

private theorem oddFactor_period (m : ℕ) :
    cong4 (factor (2 * (m + 8) + 1)) (factor (2 * m + 1)) := by
  constructor
  · exact Int.ModEq.refl _
  · change (((2 * (m + 8) + 1 : ℕ) : ℤ) + 1) % 4 =
      (((2 * m + 1 : ℕ) : ℤ) + 1) % 4
    push_cast
    omega

private theorem pairProduct_period (m : ℕ) : cong4 (pairProduct (m + 8)) (pairProduct m) := by
  induction m with
  | zero => constructor <;> decide
  | succ m ih =>
    rw [show m + 1 + 8 = (m + 8) + 1 by omega]
    rw [pairProduct_succ (m + 8), pairProduct_succ m]
    exact cong4_mul ih (cong4_mul (oddReduced_period m) (oddFactor_period m))

private theorem pairProduct_mod (m : ℕ) : cong4 (pairProduct m) (pairProduct (m % 8)) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : m < 8
    · rw [Nat.mod_eq_of_lt h]
      exact ⟨Int.ModEq.refl _, Int.ModEq.refl _⟩
    · have hstep := pairProduct_period (m - 8)
      rw [show m - 8 + 8 = m by omega] at hstep
      have hrem := ih (m - 8) (by omega)
      rw [show (m - 8) % 8 = m % 8 by omega] at hrem
      exact ⟨hstep.1.trans hrem.1, hstep.2.trans hrem.2⟩

private theorem oddReduced_mod (m : ℕ) : cong4 (oddReduced m) (oddReduced (m % 8)) := by
  simp only [cong4, oddReduced, Int.ModEq]
  constructor <;> omega

private theorem real_nonzero_of_remainder (n : ℕ) (z : GaussianInt)
    (h : ¬ (unitFactor ^ (n % 4) * z).re ≡ 0 [ZMOD 4]) : (unitFactor ^ n * z).re ≠ 0 := by
  have hu : unitFactor ^ 4 = (-4 : GaussianInt) := by decide
  have hscale : unitFactor ^ n =
      (Int.cast ((-4 : ℤ) ^ (n / 4)) : GaussianInt) * unitFactor ^ (n % 4) := by
    conv_lhs => rw [show n = 4 * (n / 4) + n % 4 by omega, pow_add, pow_mul, hu]
    rw [Int.cast_pow]
    norm_num
  rw [hscale, mul_assoc, Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
  simp only [mul_zero, zero_mul, add_zero, mul_ne_zero_iff]
  refine ⟨pow_ne_zero _ (by decide), ?_⟩
  intro hz
  apply h
  rw [hz]

private theorem even_nonzero (m : ℕ) : (fullProduct (2 * m)).re ≠ 0 := by
  rw [product_even]
  apply real_nonzero_of_remainder
  have h := cong4_mul (a := unitFactor ^ (m % 4)) ⟨Int.ModEq.refl _, Int.ModEq.refl _⟩
    (pairProduct_mod m)
  have hfinite (s : ℕ) (hs : s < 8) :
      ¬ (unitFactor ^ (s % 4) * pairProduct s).re ≡ 0 [ZMOD 4] := by
    interval_cases s <;> decide
  have hf := hfinite (m % 8) (Nat.mod_lt _ (by decide))
  rw [show m % 8 % 4 = m % 4 by omega] at hf
  exact fun hz => hf (h.1.symm.trans hz)

private theorem odd_nonzero (m : ℕ) : (fullProduct (2 * m + 1)).re ≠ 0 := by
  rw [product_odd, product_even]
  have hfactor : unitFactor ^ m * pairProduct m * (unitFactor * oddReduced m) =
      unitFactor ^ (m + 1) * (pairProduct m * oddReduced m) := by
    rw [pow_succ]
    ac_rfl
  rw [hfactor]
  apply real_nonzero_of_remainder
  have h := cong4_mul (a := unitFactor ^ ((m + 1) % 4)) ⟨Int.ModEq.refl _, Int.ModEq.refl _⟩
    (cong4_mul (pairProduct_mod m) (oddReduced_mod m))
  have hfinite (s : ℕ) (hs : s < 8) :
      ¬ (unitFactor ^ ((s + 1) % 4) * (pairProduct s * oddReduced s)).re ≡ 0 [ZMOD 4] := by
    interval_cases s <;> decide
  have hf := hfinite (m % 8) (Nat.mod_lt _ (by decide))
  rw [show (m % 8 + 1) % 4 = (m + 1) % 4 by omega] at hf
  exact fun hz => hf (h.1.symm.trans hz)

end OMA

open OMA

theorem OMA.solution : OMA.R_mo_250128_R1.H1 := by
  intro n _
  change (fullProduct n).re ≠ 0
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · rw [show n = 2 * (n / 2) by omega]
    exact even_nonzero _
  · rw [show n = 2 * (n / 2) + 1 by omega]
    exact odd_nonzero _
