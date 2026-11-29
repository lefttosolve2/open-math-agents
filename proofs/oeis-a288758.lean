import OMAStatements.S_oeis_a288758

-- Credit: @Gigabyte0x1337
-- The volume multiplier decreases as new factors enter the product,
-- so the values at the peak and the zero threshold control all dimensions.

namespace OMA.S_oeis_a288758

/-- Reversing the index turns the signed binomial sum into the top forward difference
of the monomial of degree e, with step size 2. -/
private theorem volumeSum (d : ℚ) (e : ℕ) :
    (∑ j ∈ Finset.range (e + 1), (-1 : ℚ) ^ j * (d - 2 * (j : ℚ)) ^ e *
      (e.choose j : ℚ)) = 2 ^ e * (e.factorial : ℚ) := by
  let y := d / 2 - (e : ℚ)
  have diff := congrFun (fwdDiff_iter_eq_factorial (R := ℚ) (n := e)) y
  rw [fwdDiff_iter_eq_sum_shift] at diff
  simp only [Pi.natCast_apply, zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast, nsmul_eq_mul, mul_one] at diff
  rw [← diff, Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun j : ℕ ↦
    (-1 : ℚ) ^ j * (d - 2 * (j : ℚ)) ^ e * (e.choose j : ℚ)) (e + 1)]
  simp only [Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro j hj
  have hje : j ≤ e := by
    have := Finset.mem_range.mp hj
    omega
  rw [Nat.choose_symm hje, Nat.cast_sub hje]
  have hx : d - 2 * ((e : ℚ) - j) = 2 * (y + j) := by
    dsimp [y]
    ring
  rw [hx, mul_pow]
  ring

private def weightedProduct (d k : ℕ) : ℚ :=
  ∏ j ∈ Finset.range k, volumeFactor (j + 1) ^ (d - 2 * (j + 1))

private def stepFactor (k : ℕ) : ℚ :=
  2 * ∏ j ∈ Finset.range k, volumeFactor (j + 1)

private theorem closedVolume (d : ℕ) :
    sliceVolume d = 2 ^ d * weightedProduct d ((d - 1) / 2) := by
  let e := (d - 1) / 2
  change (2 : ℚ) ^ (d - e) / (e.factorial : ℚ) * weightedProduct d e * _ = _
  rw [volumeSum]
  have hfac : (e.factorial : ℚ) ≠ 0 := by positivity
  have he : e ≤ d := by
    dsimp [e]
    omega
  calc
    _ = ((2 : ℚ) ^ (d - e) * 2 ^ e) * weightedProduct d e := by
      field_simp
      ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel he]

/-- For even d the extended product appends a factor with exponent zero.
This lets both consecutive dimensions use the same index set. -/
private theorem extendProduct (d : ℕ) :
    weightedProduct d ((d - 1) / 2) = weightedProduct d (d / 2) := by
  by_cases h : (d - 1) / 2 = d / 2
  · rw [h]
  · have hk : d / 2 = (d - 1) / 2 + 1 := by omega
    have hz : d - 2 * ((d - 1) / 2 + 1) = 0 := by omega
    unfold weightedProduct
    conv_rhs => rw [hk, Finset.prod_range_succ, hz, pow_zero, mul_one]

private theorem volumeStep (d : ℕ) :
    sliceVolume (d + 1) = sliceVolume d * stepFactor (d / 2) := by
  rw [closedVolume (d + 1), closedVolume d, extendProduct d, Nat.add_sub_cancel, pow_succ]
  have hprod : weightedProduct (d + 1) (d / 2) = weightedProduct d (d / 2) *
      ∏ j ∈ Finset.range (d / 2), volumeFactor (j + 1) := by
    unfold weightedProduct
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj
    have hpow : d + 1 - 2 * (j + 1) = d - 2 * (j + 1) + 1 := by
      have := Finset.mem_range.mp hj
      omega
    rw [hpow, pow_succ]
  rw [hprod]
  unfold stepFactor
  ring

private theorem factorNonneg (j : ℕ) : 0 ≤ volumeFactor j := by
  unfold volumeFactor
  positivity

private theorem volumeNonneg (d : ℕ) : 0 ≤ sliceVolume d := by
  rw [closedVolume]
  exact mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (factorNonneg _) _)

private theorem stepFactorAntitone : Antitone stepFactor := by
  apply antitone_nat_of_succ_le
  intro k
  have hpos : 0 ≤ stepFactor k :=
    mul_nonneg (by norm_num) (Finset.prod_nonneg fun j _ ↦ factorNonneg _)
  have hle : volumeFactor (k + 1) ≤ 1 := by
    unfold volumeFactor
    apply (div_le_one (by positivity)).2
    linarith
  change 2 * (∏ j ∈ Finset.range (k + 1), volumeFactor (j + 1)) ≤ stepFactor k
  rw [Finset.prod_range_succ, ← mul_assoc]
  exact mul_le_of_le_one_right hpos hle

private theorem increasingBeforeSix (d : ℕ) (hd : d < 6) : a d ≤ a (d + 1) := by
  apply Int.floor_mono
  rw [volumeStep]
  apply le_mul_of_one_le_right (volumeNonneg d)
  calc
    1 ≤ stepFactor 2 := by norm_num [stepFactor, volumeFactor, Finset.prod_range_succ]
    _ ≤ stepFactor (d / 2) := stepFactorAntitone (by omega)

private theorem decreasingAfterSix (d : ℕ) (hd : 6 ≤ d) : a (d + 1) ≤ a d := by
  apply Int.floor_mono
  rw [volumeStep]
  apply mul_le_of_le_one_right (volumeNonneg d)
  calc
    stepFactor (d / 2) ≤ stepFactor 3 := stepFactorAntitone (by omega)
    _ ≤ 1 := by norm_num [stepFactor, volumeFactor, Finset.prod_range_succ]

end OMA.S_oeis_a288758

open OMA.S_oeis_a288758

theorem OMA.solution : type_of% @OMA.S_oeis_a288758.main := by
  have endpoints : a 1 = 2 ∧ a 6 = 8 ∧ a 15 = 0 := by
    norm_num [a, closedVolume, weightedProduct, volumeFactor, Finset.prod_range_succ]
  obtain ⟨first, peak, atFifteen⟩ := endpoints
  refine ⟨first, ⟨6, by decide, peak, fun d _ hd ↦ increasingBeforeSix d hd,
    decreasingAfterSix⟩, ?_⟩
  intro d hd
  induction d, hd using Nat.le_induction with
  | base => exact atFifteen
  | succ d hd ih =>
    have upper := decreasingAfterSix d (by omega)
    have lower : 0 ≤ a (d + 1) := Int.floor_nonneg.mpr (volumeNonneg _)
    omega
