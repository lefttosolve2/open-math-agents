import OMAStatements.S_mo_103196
import Mathlib

namespace OMA.MO103196P

open Polynomial OMA.S_mo_103196

lemma supp_sum (S : Finset ℕ) : (∑ i ∈ S, (X : (ZMod 2)[X]) ^ i).support = S := by
  ext k
  rw [Polynomial.mem_support_iff, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h <;> simp [h]

lemma two_eq : (2 : (ZMod 2)[X]) = 0 := by
  exact_mod_cast CharP.cast_eq_zero (ZMod 2)[X] 2

lemma f_eq (N : ℕ) (hN : 6 ≤ N) :
    f N = ∑ i ∈ ({N, 3, 2, 1, 0} : Finset ℕ), (X : (ZMod 2)[X]) ^ i := by
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [f, pow_one, pow_zero]
  ring

lemma g_eq (N : ℕ) (hN : 6 ≤ N) :
    g N = ∑ i ∈ ({N, 4, 3, 2, 1, 0} : Finset ℕ), (X : (ZMod 2)[X]) ^ i := by
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [g, pow_one, pow_zero]
  ring

lemma fX_eq (N : ℕ) (hN : 6 ≤ N) :
    f N * (X + 1) = ∑ i ∈ ({N + 1, N, 4, 0} : Finset ℕ), (X : (ZMod 2)[X]) ^ i := by
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [f, pow_zero]
  linear_combination (X ^ 3 + X ^ 2 + X) * two_eq

lemma gX_eq (N : ℕ) (hN : 6 ≤ N) :
    g N * (X + 1) = ∑ i ∈ ({N + 1, N, 5, 0} : Finset ℕ), (X : (ZMod 2)[X]) ^ i := by
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp), Finset.sum_singleton]
  simp only [g, pow_zero]
  linear_combination (X ^ 4 + X ^ 3 + X ^ 2 + X) * two_eq

theorem solved : ∀ N : ℕ, 6 ≤ N →
    (X + 1 : (ZMod 2)[X]) ≠ 0 ∧
    weight (f N * (X + 1)) + weight (g N * (X + 1)) < weight (f N) + weight (g N) := by
  intro N hN
  refine ⟨?_, ?_⟩
  · intro h
    have := congrArg (fun p : (ZMod 2)[X] => p.coeff 0) h
    simp at this
  · have w1 : weight (f N) = 5 := by
      rw [weight, f_eq N hN, supp_sum, Finset.card_insert_of_notMem (by simp; omega)]
      rfl
    have w2 : weight (g N) = 6 := by
      rw [weight, g_eq N hN, supp_sum, Finset.card_insert_of_notMem (by simp; omega)]
      rfl
    have w3 : weight (f N * (X + 1)) = 4 := by
      rw [weight, fX_eq N hN, supp_sum, Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega)]
      rfl
    have w4 : weight (g N * (X + 1)) = 4 := by
      rw [weight, gX_eq N hN, supp_sum, Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega)]
      rfl
    omega

end OMA.MO103196P

theorem OMA.solution : type_of% @OMA.S_mo_103196.main := OMA.MO103196P.solved
