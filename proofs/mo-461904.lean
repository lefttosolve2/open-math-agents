import OMAStatements.S_mo_461904
import Mathlib

namespace OMA.X_mo_461904

noncomputable def twist (x : ℚ) : ℚ := x * (2 : ℚ) ^ padicValRat 3 x

lemma twist_zero : twist 0 = 0 := by simp [twist]

lemma twist_one : twist 1 = 1 := by simp [twist]

lemma twist_two : twist 2 = 2 := by
  have h : padicValRat 3 (2 : ℚ) = 0 := by
    change padicValRat 3 ((2 : ℕ) : ℚ) = 0
    rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd (by decide : ¬ 3 ∣ (2 : ℕ))]
    rfl
  simp [twist, h]

lemma twist_three : twist 3 = 6 := by
  have h : padicValRat 3 (3 : ℚ) = 1 := padicValRat.self (by decide : 1 < (3 : ℕ))
  norm_num [twist, h]

lemma twist_pos {x : ℚ} (hx : 0 < x) : 0 < twist x := by
  unfold twist
  positivity

lemma twist_mul (x y : ℚ) : twist (x * y) = twist x * twist y := by
  by_cases hx : x = 0
  · simp [hx, twist_zero]
  by_cases hy : y = 0
  · simp [hy, twist_zero]
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [twist, padicValRat.mul hx hy, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  unfold twist
  ring

lemma twist_nat (a : ℕ) : twist (a : ℚ) = (a : ℚ) * ((2 ^ padicValNat 3 a : ℕ) : ℚ) := by
  simp [twist]

noncomputable def product (x y : ℚ) : ℚ :=
  if x < 0 then
    if y < 0 then 0 else x * twist y
  else
    if y < 0 then twist x * y else x * y

lemma prod_nn {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) : product x y = x * y := by
  simp [product, hx.not_gt, hy.not_gt]

lemma prod_neg_pos {x y : ℚ} (hx : x < 0) (hy : 0 ≤ y) : product x y = x * twist y := by
  simp [product, hx, hy.not_gt]

lemma prod_pos_neg {x y : ℚ} (hx : 0 ≤ x) (hy : y < 0) : product x y = twist x * y := by
  simp [product, hx.not_gt, hy]

lemma prod_neg_neg {x y : ℚ} (hx : x < 0) (hy : y < 0) : product x y = 0 := by
  simp [product, hx, hy]

lemma product_comm (x y : ℚ) : product x y = product y x := by
  by_cases hx : x < 0 <;> by_cases hy : y < 0 <;> simp [product, hx, hy, mul_comm]

@[simp]
lemma product_zero (x : ℚ) : product x 0 = 0 := by
  by_cases hx : x < 0 <;> simp [product, hx, twist_zero]

@[simp]
lemma zero_product (x : ℚ) : product 0 x = 0 := by rw [product_comm, product_zero]

lemma product_assoc (x y z : ℚ) : product (product x y) z = product x (product y z) := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  by_cases hz : z = 0
  · simp [hz]
  rcases lt_or_gt_of_ne hx with hx' | hx' <;>
    rcases lt_or_gt_of_ne hy with hy' | hy' <;>
    rcases lt_or_gt_of_ne hz with hz' | hz'
  · rw [prod_neg_neg hx' hy', prod_neg_neg hy' hz', zero_product, product_zero]
  · rw [prod_neg_neg hx' hy', zero_product, prod_neg_pos hy' hz'.le,
      prod_neg_neg hx' (mul_neg_of_neg_of_pos hy' (twist_pos hz'))]
  · rw [prod_neg_pos hx' hy'.le, prod_pos_neg hy'.le hz',
      prod_neg_neg (mul_neg_of_neg_of_pos hx' (twist_pos hy')) hz',
      prod_neg_neg hx' (mul_neg_of_pos_of_neg (twist_pos hy') hz')]
  · rw [prod_neg_pos hx' hy'.le, prod_nn hy'.le hz'.le,
      prod_neg_pos (mul_neg_of_neg_of_pos hx' (twist_pos hy')) hz'.le,
      prod_neg_pos hx' (mul_nonneg hy'.le hz'.le), twist_mul, mul_assoc]
  · rw [prod_pos_neg hx'.le hy', prod_neg_neg hy' hz', product_zero,
      prod_neg_neg (mul_neg_of_pos_of_neg (twist_pos hx') hy') hz']
  · rw [prod_pos_neg hx'.le hy', prod_neg_pos hy' hz'.le,
      prod_neg_pos (mul_neg_of_pos_of_neg (twist_pos hx') hy') hz'.le,
      prod_pos_neg hx'.le (mul_neg_of_neg_of_pos hy' (twist_pos hz')), mul_assoc]
  · rw [prod_nn hx'.le hy'.le, prod_pos_neg hy'.le hz',
      prod_pos_neg (mul_nonneg hx'.le hy'.le) hz',
      prod_pos_neg hx'.le (mul_neg_of_pos_of_neg (twist_pos hy') hz'), twist_mul, mul_assoc]
  · rw [prod_nn hx'.le hy'.le, prod_nn hy'.le hz'.le,
      prod_nn (mul_nonneg hx'.le hy'.le) hz'.le,
      prod_nn hx'.le (mul_nonneg hy'.le hz'.le), mul_assoc]

lemma product_strict {x y z : ℚ} (hxy : x < y) (hz : 0 < z) : product x z < product y z := by
  by_cases hy : y < 0
  · rw [prod_neg_pos (hxy.trans hy) hz.le, prod_neg_pos hy hz.le]
    exact mul_lt_mul_of_pos_right hxy (twist_pos hz)
  · have hy' : 0 ≤ y := le_of_not_gt hy
    rw [prod_nn hy' hz.le]
    by_cases hx : x < 0
    · rw [prod_neg_pos hx hz.le]
      exact (mul_neg_of_neg_of_pos hx (twist_pos hz)).trans_le (mul_nonneg hy' hz.le)
    · rw [prod_nn (le_of_not_gt hx) hz.le]
      exact mul_lt_mul_of_pos_right hxy hz

lemma clearing_denominator (x : ℚ) :
    ∃ k c : ℕ, 0 < k ∧ (product x k = c ∨ product x k + c = 0) := by
  have hd : (0 : ℚ) ≤ (x.den : ℚ) := by positivity
  have he : x * (x.den : ℚ) = (x.num : ℚ) := by
    calc
      x * (x.den : ℚ) = ((x.num : ℚ) / (x.den : ℚ)) * (x.den : ℚ) :=
        congrArg (fun q : ℚ => q * (x.den : ℚ)) (Rat.num_div_den x).symm
      _ = _ := div_mul_cancel₀ _ (by exact_mod_cast x.den_ne_zero)
  by_cases hx : x < 0
  · refine ⟨x.den, x.num.natAbs * 2 ^ padicValNat 3 x.den, x.pos, Or.inr ?_⟩
    have hn : x.num ≤ 0 := by
      have hx' : ¬ 0 ≤ x := not_le.mpr hx
      exact le_of_lt (lt_of_not_ge (fun hn => hx' (Rat.num_nonneg.mp hn)))
    rw [prod_neg_pos hx hd, twist_nat, ← mul_assoc, he, Nat.cast_mul]
    have habs : (x.num.natAbs : ℚ) = -(x.num : ℚ) := by
      have he : (x.num.natAbs : ℤ) = -x.num := (Int.natCast_natAbs x.num).trans (abs_of_nonpos hn)
      simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun z : ℤ => (z : ℚ)) he
    rw [habs]
    ring
  · refine ⟨x.den, x.num.natAbs, x.pos, Or.inl ?_⟩
    rw [prod_nn (le_of_not_gt hx) hd, he]
    have hn : 0 ≤ x.num := Rat.num_nonneg.mpr (le_of_not_gt hx)
    have he : (x.num.natAbs : ℤ) = x.num := (Int.natCast_natAbs x.num).trans (abs_of_nonneg hn)
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) he.symm

end OMA.X_mo_461904

open OMA.X_mo_461904

theorem OMA.solution : type_of% @OMA.S_mo_461904.main := by
  refine ⟨product, ?_, product_comm, product_assoc, ?_, ?_, ?_,
    fun _ _ _ => product_strict, clearing_denominator, ?_⟩
  · intro x
    by_cases hx : x < 0
    · rw [prod_neg_pos hx (by norm_num), twist_one, mul_one]
    · rw [prod_nn (le_of_not_gt hx) (by norm_num), mul_one]
  · intro a b
    refine ⟨a * b, ?_⟩
    rw [prod_nn (by positivity) (by positivity), Nat.cast_mul]
  · intro x
    by_cases hx : x < 0
    · rw [prod_neg_pos hx (by norm_num), twist_two]
      ring
    · rw [prod_nn (le_of_not_gt hx) (by norm_num)]
      ring
  · intro x
    exact ⟨x / 2, by ring⟩
  · refine ⟨-1, ?_⟩
    rw [prod_neg_pos (by norm_num) (by norm_num), twist_three]
    norm_num
