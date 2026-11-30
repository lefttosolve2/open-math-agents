import OMAStatements.S_arxiv_2011_07582
import Mathlib

open Polynomial

namespace OMA.P_arxiv_2011_07582

lemma count (n M k : ℕ) (y : Fin M) :
    (Finset.univ.filter fun f : Fin n → Fin M =>
      (Finset.univ.filter fun i => f i = y).card = k).card = n.choose k * (M - 1) ^ (n - k) := by
  classical
  let w : Fin M → ℕ[X] := fun j => if j = y then X else 1
  have h1 : ∀ f : Fin n → Fin M, ∏ i, w (f i) = X ^ (Finset.univ.filter fun i => f i = y).card := by
    intro f
    simp only [w]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have h2 : ∑ j, w j = X + C ((M - 1 : ℕ) : ℕ) := by
    simp only [w]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, Finset.filter_eq' Finset.univ y]
    simp only [Finset.mem_univ, if_true, Finset.card_singleton, one_smul, nsmul_eq_mul, mul_one]
    rw [Finset.filter_ne' Finset.univ y, Finset.card_erase_of_mem (Finset.mem_univ y),
      Finset.card_univ, Fintype.card_fin]
    simp
  have h3 : (∑ j, w j) ^ n = ∑ f : Fin n → Fin M, X ^ (Finset.univ.filter fun i => f i = y).card := by
    rw [show (∑ j, w j) ^ n = ∏ _i : Fin n, ∑ j, w j by simp [Finset.prod_const],
      Finset.prod_univ_sum]
    simp only [Fintype.piFinset_univ]
    exact Finset.sum_congr rfl (fun f _ => h1 f)
  have h4 := congrArg (fun p : ℕ[X] => p.coeff k) h3
  simp only [h2, coeff_X_add_C_pow, finsetSum_coeff, coeff_X_pow] at h4
  rw [Nat.cast_id] at h4
  rw [Finset.card_filter, mul_comm, h4]
  exact Finset.sum_congr rfl (fun f _ => if_congr eq_comm rfl rfl)

end OMA.P_arxiv_2011_07582

open OMA.S_arxiv_2011_07582 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_07582.main := by
  intro n M k s hs
  classical
  have hsum : (∑ f : Fin n → Fin M, observed f s k : ℕ) = s.card * (n.choose k * (M - 1) ^ (n - k)) := by
    simp only [observed, fiber]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    rw [Finset.card_eq_sum_ones s, Finset.sum_mul, one_mul]
    apply Finset.sum_congr rfl
    intro y _
    rw [← OMA.P_arxiv_2011_07582.count n M k y, Finset.card_filter]
    simp only [Finset.card_filter]
  rw [hsum]
  have hc : (s.card : ℚ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  push_cast
  rw [mul_div_mul_left _ _ hc]
