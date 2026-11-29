import OMAStatements.S_arxiv_1808_00016

/-!
The bound is due to the classical Ostrowski–Brauer inequality. See Lavi,
Corollary 1.2 and Section 6.1, https://arxiv.org/abs/2611.01763.
The proof below takes the largest and smallest coordinates of a kernel vector
and works directly with unnormalized row sums.
-/

open Finset
open scoped BigOperators

namespace SingularDiagonalProduct

private theorem rowBound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (ha : ∀ i j, 0 ≤ A i j) (hd : A.det = 0) :
    4 * (∏ i, A i i) ≤ ∏ i, ∑ j, A i j := by
  classical
  let R : Fin n → ℝ := fun i => ∑ j, A i j
  change 4 * (∏ i, A i i) ≤ ∏ i, R i
  have hR (i : Fin n) : 0 ≤ R i := Finset.sum_nonneg fun j _ => ha i j
  by_cases hdiag : ∀ i, A i i ≠ 0
  swap
  · push Not at hdiag
    obtain ⟨i, hi⟩ := hdiag
    rw [Finset.prod_eq_zero (f := fun k => A k k) (mem_univ i) hi, mul_zero]
    exact Finset.prod_nonneg fun j _ => hR j
  have hle (i : Fin n) : A i i ≤ R i := Finset.single_le_sum (fun j _ => ha i j) (mem_univ i)
  have hRp (i : Fin n) : 0 < R i := lt_of_lt_of_le (lt_of_le_of_ne (ha i i) (Ne.symm (hdiag i))) (hle i)
  obtain ⟨x, hxn, hx⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 hd
  have hne : (univ : Finset (Fin n)).Nonempty := by
    by_contra! he
    apply hxn
    funext k
    have hk : k ∈ (univ : Finset (Fin n)) := mem_univ k
    rw [he] at hk
    simpa using hk
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image univ x hne
  obtain ⟨j, _, hmin⟩ := Finset.exists_min_image univ x hne
  have hmax' (k : Fin n) : x k ≤ x i := hmax k (mem_univ k)
  have hmin' (k : Fin n) : x j ≤ x k := hmin k (mem_univ k)
  have hxzero (k : Fin n) : ∑ v, A k v * x v = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hx k
  have hil : A i i * (x i - x j) ≤ R i * (-x j) := calc
    _ ≤ ∑ k, A i k * (x k - x j) :=
      Finset.single_le_sum (fun k _ => mul_nonneg (ha i k) (sub_nonneg.mpr (hmin' k))) (mem_univ i)
    _ = _ := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, hxzero, ← Finset.sum_mul]
      simp [R]
  have hjl : A j j * (x i - x j) ≤ R j * x i := calc
    _ ≤ ∑ k, A j k * (x i - x k) :=
      Finset.single_le_sum (fun k _ => mul_nonneg (ha j k) (sub_nonneg.mpr (hmax' k))) (mem_univ j)
    _ = _ := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, hxzero, ← Finset.sum_mul, sub_zero]
  have hgap0 : 0 ≤ x i - x j := sub_nonneg.mpr (hmin' i)
  have hxi : 0 ≤ x i := by
    by_contra! h
    have hneg := mul_neg_of_pos_of_neg (hRp j) h
    have hpos := mul_nonneg (ha j j) hgap0
    linarith
  have hxj : x j ≤ 0 := by
    by_contra! h
    have hneg := mul_neg_of_pos_of_neg (hRp i) (neg_neg_of_pos h)
    have hpos := mul_nonneg (ha i i) hgap0
    linarith
  have hgap : 0 < x i - x j := by
    by_contra! hg
    have hi0 : x i = 0 := by linarith
    have hj0 : x j = 0 := by linarith
    apply hxn
    funext k
    have hk₁ := hmax' k
    have hk₂ := hmin' k
    change x k = 0
    linarith
  have hij : i ≠ j := by
    intro hij
    rw [hij, sub_self] at hgap
    exact (lt_irrefl 0) hgap
  have hp₁ := mul_le_mul hil hjl (mul_nonneg (ha j j) hgap0) (mul_nonneg (hR i) (neg_nonneg.mpr hxj))
  have hsq : 4 * ((-x j) * x i) ≤ (x i - x j) ^ 2 := by
    nlinarith [sq_nonneg (x i + x j)]
  have hp₂ : (4 * (A i i * A j j)) * (x i - x j) ^ 2 ≤
      (R i * R j) * (x i - x j) ^ 2 := calc
    _ = 4 * ((A i i * (x i - x j)) * (A j j * (x i - x j))) := by ring
    _ ≤ 4 * ((R i * (-x j)) * (R j * x i)) := mul_le_mul_of_nonneg_left hp₁ (by norm_num)
    _ = (R i * R j) * (4 * ((-x j) * x i)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (mul_nonneg (hR i) (hR j))
  have hpair : 4 * (A i i * A j j) ≤ R i * R j :=
    le_of_mul_le_mul_right hp₂ (by positivity)
  let rem := ((univ : Finset (Fin n)).erase i).erase j
  have split (f : Fin n → ℝ) :
      (∏ k, f k) = (f i * f j) * ∏ k ∈ rem, f k := by
    rw [← Finset.prod_erase_mul _ f (mem_univ i),
      ← Finset.prod_erase_mul _ f (mem_erase.mpr ⟨hij.symm, mem_univ j⟩)]
    unfold rem
    ring
  rw [split (fun k => A k k), split R, ← mul_assoc]
  apply mul_le_mul hpair
  · exact Finset.prod_le_prod (fun k _ => ha k k) (fun k _ => hle k)
  · exact Finset.prod_nonneg fun k _ => ha k k
  · exact mul_nonneg (hR i) (hR j)

private theorem permutedBound (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (σ : Equiv.Perm (Fin n)) (ha : ∀ i j, 0 ≤ A i j) (hd : A.det = 0) :
    (∏ i, A i (σ i)) ≤ (1 / 4 : ℝ) * min (∏ i, ∑ j, A i j) (∏ j, ∑ i, A i j) := by
  let B := A.submatrix id σ
  have hB (i j : Fin n) : 0 ≤ B i j := ha i (σ j)
  have hdB : B.det = 0 := by
    simp [B, Matrix.det_permute', hd]
  have hrow (i : Fin n) : (∑ j, B i j) = ∑ j, A i j := Equiv.sum_comp σ (A i)
  have hc : (∏ j, ∑ i, B.transpose j i) = ∏ j, ∑ i, A i j :=
    Equiv.prod_comp σ fun j => ∑ i, A i j
  have hr := rowBound B hB hdB
  have ht := rowBound B.transpose (fun i j => hB j i) (Matrix.det_transpose B ▸ hdB)
  simp_rw [hrow] at hr
  rw [hc] at ht
  change 4 * (∏ i, A i (σ i)) ≤ _ at hr ht
  rw [mul_min_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 4 : ℝ))]
  exact le_min (by linarith) (by linarith)

end SingularDiagonalProduct

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_00016.main :=
  SingularDiagonalProduct.permutedBound
