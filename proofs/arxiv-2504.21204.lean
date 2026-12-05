import OMAStatements.S_arxiv_2504_21204
import Mathlib

open Finset OMA.S_arxiv_2504_21204

namespace OMAaux

lemma root_prim (n : ℕ) (h : n ≠ 0) : IsPrimitiveRoot (root n) n :=
  Complex.isPrimitiveRoot_exp n h

lemma pair_zeta : pair (root 4) 0 = 2 ∧ pair (root 4) 1 = 0 ∧ pair (root 4) 2 = -2 ∧
    pair (root 4) 3 = 0 := by
  have h2 : root 4 ^ 2 = -1 :=
    ((root_prim 4 (by norm_num)).pow (by norm_num)
      (show 4 = 2 * 2 by norm_num)).eq_neg_one_of_two_right
  have hinv : (root 4)⁻¹ = -root 4 := inv_eq_of_mul_eq_one_right (by linear_combination -h2)
  have h3 : root 4 ^ 3 = -root 4 := by linear_combination root 4 * h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold pair; norm_num
  · unfold pair; rw [pow_one, hinv]; ring
  · unfold pair; rw [h2]; norm_num
  · unfold pair; rw [h3, inv_neg, hinv]; ring

lemma mixed_even (t q : ℕ) (ht : Even t) :
    mixedTerm 2 7 t 0 q = (pair (root 15) (t * q) - 2) *
      (1 / (2 - pair (root 15) q) + 1 / pair (root 15) q + 1 / (-2 - pair (root 15) q) +
        1 / pair (root 15) q) := by
  obtain ⟨p0, p1, p2, p3⟩ := pair_zeta
  have e : ∀ l, (-1 : ℂ) ^ (t * l) = 1 := fun l => Even.neg_one_pow (ht.mul_right l)
  simp only [mixedTerm, Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, e, Nat.mul_zero, pow_zero,
    mul_one, one_mul]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    p0, p1, p2, p3]
  norm_num
  ring

lemma alg2 (c : ℂ) (h0 : c ≠ 0) (h2 : 2 - c ≠ 0) (hm : -2 - c ≠ 0) :
    ((c ^ 2 - 2) - 2) * (1 / (2 - c) + 1 / c + 1 / (-2 - c) + 1 / c) = -8 * c⁻¹ := by
  field_simp
  ring

lemma alg8 (c : ℂ) (h0 : c ≠ 0) (h2 : 2 - c ≠ 0) (hm : -2 - c ≠ 0) :
    ((((c ^ 2 - 2) ^ 2 - 2) ^ 2 - 2) - 2) * (1 / (2 - c) + 1 / c + 1 / (-2 - c) + 1 / c) =
      -8 * (c * (c ^ 2 - 2) ^ 2) := by
  field_simp
  ring

lemma inv14 (x : ℂ) (hx : x ^ 15 = 1) : x⁻¹ = x ^ 14 :=
  inv_eq_of_mul_eq_one_right (by linear_combination hx)

lemma cinv (x : ℂ) (hx : x ^ 15 = 1) :
    (x + x⁻¹) * ((1 / 2) * ∑ m ∈ range 15, (-1) ^ m * x ^ (2 * m + 1)) = 1 := by
  rw [inv14 x hx]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  linear_combination (1 / 2 : ℂ) * (2 - x ^ 2 + x ^ 4 - x ^ 6 + x ^ 8 - x ^ 10 + x ^ 12 - x ^ 14
    + x ^ 15 + x ^ 16 - x ^ 18 + x ^ 20 - x ^ 22 + x ^ 24 - x ^ 26 + x ^ 28) * hx

lemma cpoly (x : ℂ) (hx : x ^ 15 = 1) :
    (x + x⁻¹) * ((x + x⁻¹) ^ 2 - 2) ^ 2 =
      x ^ 5 + x ^ 10 + x ^ 3 + x ^ 12 + 2 * x ^ 1 + 2 * x ^ 14 := by
  rw [inv14 x hx]
  linear_combination (-2 * x + 5 * x ^ 3 + x ^ 10 + x ^ 12 - 2 * x ^ 14 + 10 * x ^ 16 + x ^ 25
    + x ^ 27 + 10 * x ^ 29 + x ^ 40 + 5 * x ^ 42 + x ^ 55) * hx

lemma geomG (ω : ℂ) (hω : IsPrimitiveRoot ω 15) (j : ℕ) :
    ∑ q ∈ Ico 1 15, (ω ^ q) ^ j = if 15 ∣ j then 14 else -1 := by
  have e : ∀ q, (ω ^ q) ^ j = (ω ^ j) ^ q := fun q => by rw [← pow_mul, mul_comm, pow_mul]
  simp only [e]
  split_ifs with h
  · rw [(hω.pow_eq_one_iff_dvd j).mpr h]
    simp
  · have h1 : ω ^ j ≠ 1 := fun h' => h ((hω.pow_eq_one_iff_dvd j).mp h')
    have h15 : (ω ^ j) ^ 15 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
    have hg := geom_sum_eq h1 15
    rw [h15, sub_self, zero_div, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by norm_num)] at hg
    rw [pow_zero] at hg
    linear_combination hg

lemma facts (q : ℕ) (hq : q ∈ Ico 1 15) :
    (root 15 ^ q) ^ 15 = 1 ∧ 2 - (root 15 ^ q + (root 15 ^ q)⁻¹) ≠ 0 ∧
      -2 - (root 15 ^ q + (root 15 ^ q)⁻¹) ≠ 0 := by
  have hω := root_prim 15 (by norm_num)
  have hq' := Finset.mem_Ico.mp hq
  have hx : (root 15 ^ q) ^ 15 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow]
  have h1 : root 15 ^ q ≠ 1 := fun h => by
    have := (hω.pow_eq_one_iff_dvd q).mp h
    omega
  have h2 : (root 15 ^ q) ^ 2 ≠ 1 := fun h => by
    rw [← pow_mul] at h
    have := (hω.pow_eq_one_iff_dvd _).mp h
    omega
  refine ⟨hx, fun h => ?_, fun h => ?_⟩
  · rw [inv14 _ hx] at h
    have h' : (root 15 ^ q - 1) ^ 2 = 0 := by linear_combination (-(root 15 ^ q)) * h - hx
    exact h1 (sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h'))
  · rw [inv14 _ hx] at h
    have h' : (root 15 ^ q + 1) ^ 2 = 0 := by linear_combination (-(root 15 ^ q)) * h - hx
    have h'' : root 15 ^ q = -1 := by linear_combination (pow_eq_zero_iff two_ne_zero).mp h'
    exact h2 (by rw [h'']; norm_num)

lemma T2 (q : ℕ) (hq : q ∈ Ico 1 15) : mixedTerm 2 7 2 0 q =
    -8 * ((1 / 2) * ∑ m ∈ range 15, (-1) ^ m * (root 15 ^ q) ^ (2 * m + 1)) := by
  obtain ⟨hx, hc2, hcm⟩ := facts q hq
  have hc := cinv _ hx
  have hx0 : root 15 ^ q ≠ 0 := fun h => by rw [h] at hx; norm_num at hx
  have e2 : pair (root 15) (2 * q) = (root 15 ^ q + (root 15 ^ q)⁻¹) ^ 2 - 2 := by
    unfold pair; rw [pow_mul']; field_simp; ring
  rw [mixed_even 2 q (by decide), e2, show pair (root 15) q = root 15 ^ q + (root 15 ^ q)⁻¹ from rfl,
    alg2 _ (left_ne_zero_of_mul_eq_one hc) hc2 hcm, inv_eq_of_mul_eq_one_right hc]

lemma T8 (q : ℕ) (hq : q ∈ Ico 1 15) : mixedTerm 2 7 8 0 q =
    -8 * ((root 15 ^ q) ^ 5 + (root 15 ^ q) ^ 10 + (root 15 ^ q) ^ 3 + (root 15 ^ q) ^ 12 +
      2 * (root 15 ^ q) ^ 1 + 2 * (root 15 ^ q) ^ 14) := by
  obtain ⟨hx, hc2, hcm⟩ := facts q hq
  have hc := cinv _ hx
  have hx0 : root 15 ^ q ≠ 0 := fun h => by rw [h] at hx; norm_num at hx
  have e8 : pair (root 15) (8 * q) =
      (((root 15 ^ q + (root 15 ^ q)⁻¹) ^ 2 - 2) ^ 2 - 2) ^ 2 - 2 := by
    unfold pair; rw [pow_mul']; field_simp; ring
  rw [mixed_even 8 q (by decide), e8, show pair (root 15) q = root 15 ^ q + (root 15 ^ q)⁻¹ from rfl,
    alg8 _ (left_ne_zero_of_mul_eq_one hc) hc2 hcm, cpoly _ hx]

lemma sum2 : ∑ q ∈ Ico 1 (2 * 7 + 1), mixedTerm 2 7 2 0 q = 64 := by
  show ∑ q ∈ Ico 1 15, mixedTerm 2 7 2 0 q = 64
  have hω := root_prim 15 (by norm_num)
  rw [Finset.sum_congr rfl T2, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.mul_sum, geomG _ hω]
  norm_num [Finset.sum_range_succ]

lemma sum8 : ∑ q ∈ Ico 1 (2 * 7 + 1), mixedTerm 2 7 8 0 q = 64 := by
  show ∑ q ∈ Ico 1 15, mixedTerm 2 7 8 0 q = 64
  have hω := root_prim 15 (by norm_num)
  rw [Finset.sum_congr rfl T8, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, geomG _ hω]
  norm_num

end OMAaux

open OMAaux

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2504_21204.main) := by
  intro H
  have key : apsInvariant 2 7 2 0 = apsInvariant 2 7 8 0 := by
    unfold apsInvariant
    have e1 : ∀ l : ℕ, (-1 : ℂ) ^ (2 * l) = (-1) ^ (8 * l) := fun l => by
      rw [pow_mul, pow_mul]; norm_num
    simp only [e1]
    rw [sum2, sum8]
  have := H 2 7 0 2 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) key
  norm_num at this
