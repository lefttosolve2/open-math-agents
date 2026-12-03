import OMAReductions.R_mo_295705_R1

open Finset

namespace OMA.Mo295705

-- Center the indicator matrix by its row and column means. The squared residual is nonnegative.
private theorem matrix_bound {U V : Type} [Fintype U] [Fintype V]
    (f : U → V → ℝ) (hid : ∀ i j, f i j ^ 2 = f i j)
    (k : ℝ) (hk : 0 < k) (hU : (Fintype.card U : ℝ) = k)
    (hV : (Fintype.card V : ℝ) = k) :
    let m := ∑ i, ∑ j, f i j
    let s := ∑ i, ∑ j, f i j * ((∑ y, f i y) + ∑ x, f x j)
    k * s ≤ k ^ 2 * m + m ^ 2 := by
  let R (i : U) := ∑ j, f i j
  let C (j : V) := ∑ i, f i j
  let m := ∑ i, R i
  let d (i : U) (j : V) := R i + C j
  let s := ∑ i, ∑ j, f i j * d i j
  change k * s ≤ k ^ 2 * m + m ^ 2
  have hc : ∑ j, C j = m := by
    exact sum_comm
  have hs : s = (∑ i, R i ^ 2) + ∑ j, C j ^ 2 := by
    simp only [s, d, mul_add, sum_add_distrib]
    congr 1
    · simp only [← sum_mul, R, pow_two]
    · rw [sum_comm]
      simp only [← sum_mul, C, pow_two]
  have hd : ∑ i, ∑ j, d i j = 2 * k * m := by
    simp only [d, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hU, hV,
      ← mul_sum, hc]
    change k * m + k * m = _
    ring
  have hd2 : ∑ i, ∑ j, d i j ^ 2 = k * s + 2 * m ^ 2 := by
    have hexp (i j) : d i j ^ 2 = R i ^ 2 + C j ^ 2 + 2 * (R i * C j) := by
      dsimp [d]
      ring
    simp only [hexp, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hU, hV,
      ← mul_sum, hc, hs]
    rw [← sum_mul]
    change k * (∑ i, R i ^ 2) + k * (∑ j, C j ^ 2) + 2 * (m * m) = _
    ring
  have hsum : 0 ≤ ∑ i, ∑ j, (k ^ 2 * f i j - k * d i j + m) ^ 2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  have hexp (i j) : (k ^ 2 * f i j - k * d i j + m) ^ 2 =
      k ^ 4 * f i j + k ^ 2 * d i j ^ 2 + m ^ 2 -
        (2 * k ^ 3) * (f i j * d i j) + (2 * k ^ 2 * m) * f i j -
        (2 * k * m) * d i j := by
    calc
      _ = k ^ 4 * f i j ^ 2 + k ^ 2 * d i j ^ 2 + m ^ 2 -
          (2 * k ^ 3) * (f i j * d i j) + (2 * k ^ 2 * m) * f i j -
          (2 * k * m) * d i j := by ring
      _ = _ := by rw [hid]
  simp only [hexp, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, hU, hV, ← mul_sum, hd, hd2] at hsum
  change 0 ≤ k ^ 4 * m + k ^ 2 * (k * s + 2 * m ^ 2) + k * (k * m ^ 2) -
    (2 * k ^ 3) * s + (2 * k ^ 2 * m) * m - (2 * k * m) * (2 * k * m) at hsum
  have hnonneg : 0 ≤ k ^ 2 * (k ^ 2 * m + m ^ 2 - k * s) := by
    convert hsum using 1
    ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnonneg (sq_pos_of_pos hk))

end OMA.Mo295705

open OMA.S_mo_295705

theorem OMA.solution : OMA.R_mo_295705_R1.H1 := by
  change 0 < (1 / 4 : ℝ) ∧ Admissible (1 / 4)
  refine ⟨by norm_num, ?_⟩
  intro U V _ _ _ _ E hUV hE
  let f (i : U) (j : V) : ℝ := if (i, j) ∈ E then 1 else 0
  let k : ℝ := Fintype.card U
  have hV : (Fintype.card V : ℝ) = k := by
    dsimp [k]
    exact_mod_cast hUV.symm
  have him (g : U → V → ℝ) :
      (∑ i, ∑ j, f i j * g i j) = ∑ e ∈ E, g e.1 e.2 := by
    rw [← Finset.sum_product']
    simp only [f, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    simp
  have hm : (∑ i, ∑ j, f i j) = (E.card : ℝ) := by
    simpa using him (fun _ _ => 1)
  have hrow (i : U) : (∑ j, f i j) = ((E.filter fun e => e.1 = i).card : ℝ) := by
    have hs := him (fun x _ => if x = i then 1 else 0)
    simp only [← sum_mul] at hs
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at hs
    rw [hs, ← sum_filter]
    simp
  have hcol (j : V) : (∑ i, f i j) = ((E.filter fun e => e.2 = j).card : ℝ) := by
    have hs := him (fun _ y => if y = j then 1 else 0)
    rw [sum_comm] at hs
    simp only [← sum_mul] at hs
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at hs
    rw [hs, ← sum_filter]
    simp
  change (E.card : ℝ) ≤ k * (Fintype.card V : ℝ) / 2 at hE
  rw [hV] at hE
  by_cases h0 : k = 0
  · have he : E.card = 0 := by
      rw [h0, zero_mul, zero_div] at hE
      exact_mod_cast (show (E.card : ℝ) = 0 from le_antisymm hE (Nat.cast_nonneg _))
    simp [Finset.card_eq_zero.mp he]
  have hk : 0 < k := lt_of_le_of_ne (by dsimp [k]; positivity) (Ne.symm h0)
  have hid (i j) : f i j ^ 2 = f i j := by
    simp only [f]
    split <;> norm_num
  have hb := OMA.Mo295705.matrix_bound f hid k hk rfl hV
  dsimp only at hb
  rw [hm] at hb
  simp only [hrow, hcol, him, ← Nat.cast_add] at hb
  have hh : (E.card : ℝ) ^ 2 ≤ (k ^ 2 / 2) * (E.card : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hE (show (0 : ℝ) ≤ E.card by positivity)
    simpa only [pow_two] using h
  have hle :
      k * (∑ e ∈ E, (((E.filter fun x => x.1 = e.1).card +
                      (E.filter fun x => x.2 = e.2).card : ℕ) : ℝ)) ≤
        k * ((1 - 1 / 4) * (k + k) * E.card) := by nlinarith only [hb, hh]
  rw [hV]
  exact le_of_mul_le_mul_left hle hk
