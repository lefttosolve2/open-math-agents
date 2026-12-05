import OMAStatements.S_arxiv_2011_09227
import Mathlib

open OMA.S_arxiv_2011_09227

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_09227.main := by
  intro k n hn hk hkn x
  refine ⟨?_, ?_⟩
  · intro a b hab
    have hne : a ≠ b := by
      intro h
      rw [h] at hab
      omega
    have hsum : ∀ w : Fin n → ℝ, ∑ i, w i * alpha a b i = w b - w a := by
      intro w
      simp [alpha, mul_sub, Finset.sum_sub_distrib]
    have hs0 : ∑ i, alpha a b i = 0 := by
      simp [alpha, Finset.sum_sub_distrib]
    have h1 : ip k (fun j => (x j : ℝ)) (alpha a b) = (x b : ℝ) - x a := by
      unfold ip
      rw [hsum, hs0]
      simp
    have h2 : ip k (alpha a b) (alpha a b) = 2 := by
      unfold ip
      rw [hsum, hs0]
      norm_num [alpha, hne, hne.symm]
    funext j
    show (x j : ℝ) - 2 * ip k (fun j => (x j : ℝ)) (alpha a b) / ip k (alpha a b) (alpha a b)
      * alpha a b j = (x (Equiv.swap a b j) : ℝ)
    rw [h1, h2]
    by_cases hjb : j = b
    · have hα : alpha a b j = 1 := by simp [alpha, hjb, hne.symm]
      rw [hα, hjb, Equiv.swap_apply_right]
      ring
    · by_cases hja : j = a
      · have hα : alpha a b j = -1 := by simp [alpha, hja, hne]
        rw [hα, hja, Equiv.swap_apply_left]
        ring
      · have hα : alpha a b j = 0 := by simp [alpha, hjb, hja]
        rw [hα, Equiv.swap_apply_of_ne_of_ne hja hjb]
        ring
  · have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hkn' : k < n := by omega
    have hfilt : (Finset.univ.filter (fun i : Fin n => i.val < k))
        = Finset.Iio (⟨k, hkn'⟩ : Fin n) := by
      ext i
      simp [Fin.lt_def]
    have hcard : ((Finset.univ.filter (fun i : Fin n => i.val < k)).card : ℝ) = k := by
      rw [hfilt, Fin.card_Iio]
    have hsum : ∀ w : Fin n → ℝ, ∑ i, w i * OMA.S_arxiv_2011_09227.beta k i
        = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), w i := by
      intro w
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h : (i : ℕ) < k <;> simp [OMA.S_arxiv_2011_09227.beta, h]
    have hs1 : ∑ i : Fin n, OMA.S_arxiv_2011_09227.beta k i = k := by
      have h := hsum (fun _ => (1:ℝ))
      simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one, hcard] at h
      exact h
    have hsplit : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (x i : ℝ)
        + ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), (x i : ℝ)
        = ∑ i, (x i : ℝ) := by
      have h := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < k)
        (fun i => (x i : ℝ))
      rw [← h]
      congr 1
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i
      simp
    have h1 : ip k (fun j => (x j : ℝ)) (OMA.S_arxiv_2011_09227.beta k)
        = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (x i : ℝ)
          + (2 - (k:ℝ)) / (k:ℝ) ^ 2 * (∑ i, (x i : ℝ)) * k := by
      unfold ip
      rw [hsum, hs1]
    have hc : (2 - (k:ℝ)) / (k:ℝ) ^ 2 * k * k = 2 - k := by
      rw [mul_assoc, ← sq, div_mul_cancel₀ _ (pow_ne_zero 2 hk0)]
    have h2 : ip k (OMA.S_arxiv_2011_09227.beta k (n := n)) (OMA.S_arxiv_2011_09227.beta k)
        = 2 := by
      unfold ip
      rw [hsum, hs1]
      have h3 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k),
          OMA.S_arxiv_2011_09227.beta k i = (k : ℝ) := by
        rw [Finset.sum_congr rfl (g := fun _ => (1:ℝ))
          (fun i hi => by simp [OMA.S_arxiv_2011_09227.beta, (Finset.mem_filter.mp hi).2]),
          Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
      rw [h3, hc]
      ring
    funext j
    show (x j : ℝ) - 2 * ip k (fun j => (x j : ℝ)) (OMA.S_arxiv_2011_09227.beta k)
        / ip k (OMA.S_arxiv_2011_09227.beta k) (OMA.S_arxiv_2011_09227.beta k)
        * OMA.S_arxiv_2011_09227.beta k j
      = if j.val < k then
          (x j : ℝ) + ((∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), (x i : ℝ))
            - 2 * (1 / (k : ℝ)) * ∑ i, (x i : ℝ))
        else (x j : ℝ)
    rw [h1, h2]
    by_cases hj : j.val < k
    · have hβ : OMA.S_arxiv_2011_09227.beta k j = 1 := by
        simp [OMA.S_arxiv_2011_09227.beta, hj]
      rw [hβ, if_pos hj, ← hsplit]
      first
        | (field_simp; ring)
        | field_simp
    · have hβ : OMA.S_arxiv_2011_09227.beta k j = 0 := by
        simp [OMA.S_arxiv_2011_09227.beta, hj]
      rw [hβ, if_neg hj]
      ring
