import OMAStatements.S_arxiv_2011_09227

open OMA.S_arxiv_2011_09227 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_09227.main := by
  intro k n hn hk hkn x
  have hk0 : (k : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  constructor
  · intro a b hab
    have hne : a ≠ b := fun h => by rw [h] at hab; omega
    have hsumα : ∑ i, alpha a b i = 0 := by
      simp [alpha, Finset.sum_sub_distrib]
    have hvα : ∑ i, (x i : ℝ) * alpha a b i = x b - x a := by
      simp [alpha, mul_sub, Finset.sum_sub_distrib]
    have hαα : ∑ i, alpha a b i * alpha a b i = 2 := by
      have h1 : ∀ i, alpha a b i * alpha a b i =
          (if i = b then 1 else 0) + (if i = a then 1 else 0) := by
        intro i
        simp only [alpha]
        by_cases h1 : i = b
        · have h2 : i ≠ a := fun h => hne (h ▸ h1)
          simp [h1, h2, hne.symm]
        · by_cases h2 : i = a <;> simp [h1, h2, hne]
      rw [Finset.sum_congr rfl (fun i _ => h1 i)]
      simp [Finset.sum_add_distrib]
      norm_num
    funext j
    simp only [OMA.S_arxiv_2011_09227.refl, ip, hsumα, hvα, hαα, mul_zero, add_zero]
    by_cases hja : j = a
    · subst hja
      simp [alpha, hne, Equiv.swap_apply_left]
    · by_cases hjb : j = b
      · subst hjb
        simp [alpha, hja, Equiv.swap_apply_right]
      · simp [alpha, hja, hjb, Equiv.swap_apply_of_ne_of_ne hja hjb]
  · have hβsum : ∑ i : Fin n, beta k i = k := by
      simp only [beta]
      rw [Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right (by omega)]
    have hββ : ∑ i : Fin n, beta k i * beta k i = k := by
      have h1 : ∀ i : Fin n, beta k i * beta k i = beta k i := by
        intro i
        simp only [beta]
        split_ifs <;> norm_num
      simp_rw [h1]
      exact hβsum
    have hvβ : ∑ i, (x i : ℝ) * beta k i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (x i : ℝ) := by
      simp only [beta, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hsplit : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), (x i : ℝ) +
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), (x i : ℝ) = ∑ i, (x i : ℝ) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < k)]
      simp only [not_lt]
    funext j
    simp only [OMA.S_arxiv_2011_09227.refl, ip, hβsum, hββ, hvβ]
    have hip : (k : ℝ) + (2 - k) / k ^ 2 * k * k = 2 := by
      field_simp
      ring
    rw [hip]
    by_cases hj : j.val < k
    · simp only [beta, hj, if_true]
      rw [← hsplit]
      field_simp
      ring
    · simp only [beta, hj, if_false]
      ring
