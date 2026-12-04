import OMAStatements.S_arxiv_2312_08842

namespace OMA.X_arxiv_2312_08842
open Finset

lemma pair (x y : ℂ) (h : x ≠ y) : x/(x-y)+y/(y-x) = 1 := by
  field_simp [sub_ne_zero.mpr h, sub_ne_zero.mpr h.symm]
  <;> ring

lemma diagonal_sum {n : ℕ} (x : Fin n → ℂ) (hinj : Function.Injective x) :
    2*(∑ i, ∑ j ∈ univ.erase i, x i/(x i-x j)) = (n : ℂ)*((n : ℂ)-1) := by
  have extend (i) : ∑ j ∈ univ.erase i, x i/(x i-x j) = ∑ j, x i/(x i-x j) := by
    simpa using sum_erase_add (s := univ) (f := fun j => x i/(x i-x j)) (mem_univ i)
  simp_rw [extend]
  rw [two_mul]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  simp_rw [← sum_add_distrib]
  have row (i : Fin n) : ∑ j, (x i/(x i-x j)+x j/(x j-x i)) = (n:ℂ)-1 := by
    rw [← sum_erase_add _ _ (mem_univ i)]
    simp only [sub_self, div_zero, add_zero]
    calc
      _ = ∑ _j ∈ univ.erase i, (1:ℂ) := sum_congr rfl (fun j hj => pair _ _ (hinj.ne (ne_of_mem_erase hj).symm))
      _ = _ := by simp [card_erase_of_mem (mem_univ i), Nat.cast_sub (show 1 ≤ n by have := i.isLt; omega)]
  simp [row] <;> ring

lemma cross {m n : ℕ} (x : Fin m → ℂ) (y : Fin n → ℂ) (hn : ∀ i j, x i ≠ y j) :
    (∑ i, ∑ j, x i/(x i-y j)) + (∑ j, ∑ i, y j/(y j-x i)) = (m:ℂ)*n := by
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  simp_rw [← sum_add_distrib, pair _ _ (hn _ _)]
  simp

end OMA.X_arxiv_2312_08842

open OMA.X_arxiv_2312_08842 Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2312_08842.main := by
  intro d e m l s t hsi hti hst hs0 hs1 ht0 es et
  dsimp only
  have srow (i) : (s i/(s i-1))/2 + m + (∑ j, s i/(s i-t j)) -
      (∑ j ∈ univ.erase i, s i/(s i-s j)) = 0 := by
    have hh := congrArg (fun z => s i*z) (es i)
    simp only [mul_sub, mul_add, mul_zero, mul_div_assoc', Finset.mul_sum, mul_one] at hh
    convert hh using 1 <;> field_simp [hs0 i, sub_ne_zero.mpr (hs1 i)] <;> ring
  have trow (j) : l + (∑ i, t j/(t j-s i)) - (∑ i ∈ univ.erase j, t j/(t j-t i)) = 0 := by
    have hh := congrArg (fun z => t j*z) (et j)
    simp only [mul_sub, mul_add, mul_zero, mul_div_assoc', Finset.mul_sum, mul_one] at hh
    convert hh using 1 <;> field_simp [ht0 j] <;> ring
  have A := Finset.sum_congr (s₁ := univ) rfl (fun i _ => srow i)
  have B := Finset.sum_congr (s₁ := univ) rfl (fun j _ => trow j)
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, sum_div, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_zero] at A B
  rw [← Finset.sum_div] at A
  linear_combination 2*A + 2*B + diagonal_sum s hsi + diagonal_sum t hti - 2*cross s t hst
