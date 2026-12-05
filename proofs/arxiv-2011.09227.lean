import OMAStatements.S_arxiv_2011_09227
import Mathlib

open OMA.S_arxiv_2011_09227

namespace OMA.P_arxiv_2011_09227

lemma dot_alpha {n : ℕ} (a b : Fin n) (v : Fin n → ℝ) :
    ∑ i, v i * alpha a b i = v b - v a := by
  simp [alpha, mul_sub, Finset.sum_sub_distrib]

lemma sum_alpha {n : ℕ} (a b : Fin n) : ∑ i, alpha a b i = 0 := by
  simp [alpha, Finset.sum_sub_distrib]

lemma card_lt (k n : ℕ) (hk : k ≤ n) :
    ∑ i : Fin n, beta k i = (k : ℝ) := by
  have h := Fin.sum_univ_eq_sum_range (fun i => if i < k then (1 : ℝ) else 0) n
  simp only [beta]
  rw [h, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  congr 1
  have hf : (Finset.range n).filter (fun i => i < k) = Finset.range k := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hf, Finset.card_range]

lemma dot_beta {n : ℕ} (k : ℕ) (v : Fin n → ℝ) :
    ∑ i, v i * beta k i = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), v i := by
  simp [beta, Finset.sum_filter]

end OMA.P_arxiv_2011_09227

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_09227.main := by
  intro k n _hn hk hkn x
  refine ⟨?_, ?_⟩
  · intro a b hab
    have hne : a ≠ b := by
      intro h
      rw [h] at hab
      omega
    have h2 : ip k (alpha a b) (alpha a b) = 2 := by
      rw [ip, OMA.P_arxiv_2011_09227.dot_alpha, OMA.P_arxiv_2011_09227.sum_alpha]
      simp [alpha, hne, Ne.symm hne]
      norm_num
    funext j
    simp only [OMA.S_arxiv_2011_09227.refl, h2]
    rw [ip, OMA.P_arxiv_2011_09227.dot_alpha, OMA.P_arxiv_2011_09227.sum_alpha]
    by_cases hja : j = a
    · subst hja
      simp [alpha, hne, Equiv.swap_apply_left]
    · by_cases hjb : j = b
      · subst hjb
        simp [alpha, Ne.symm hne, Equiv.swap_apply_right]
      · simp [alpha, hja, hjb, Equiv.swap_apply_of_ne_of_ne hja hjb]
  · have hk0 : (k : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hS := OMA.P_arxiv_2011_09227.card_lt k n (by omega)
    have h2 : ip k (beta k : Fin n → ℝ) (beta k) = 2 := by
      rw [ip, hS]
      have : ∑ i : Fin n, beta k i * beta k i = (k : ℝ) := by
        rw [← hS]
        apply Finset.sum_congr rfl
        intro i _
        simp only [beta]
        split_ifs <;> norm_num
      rw [this]
      field_simp
      ring
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun i : Fin n => i.val < k) (fun i => (x i : ℝ))
    have hfilt : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < k), (x i : ℝ)
        = ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), (x i : ℝ) := by
      apply Finset.sum_congr
      · ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intros
        rfl
    rw [hfilt] at hsplit
    funext j
    simp only [OMA.S_arxiv_2011_09227.refl, h2]
    rw [ip, OMA.P_arxiv_2011_09227.dot_beta, hS]
    by_cases hj : j.val < k
    · simp only [beta, hj, if_true, mul_one]
      rw [← hsplit]
      field_simp
      ring
    · simp only [beta, hj, if_false, mul_zero, sub_zero]
