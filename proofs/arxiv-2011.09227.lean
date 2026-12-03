import OMAStatements.S_arxiv_2011_09227

open OMA.S_arxiv_2011_09227 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2011_09227.main := by
  intro k n hn hk hkn x
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  constructor
  · intro a b hab
    have hne : a ≠ b := by
      intro h; subst h; omega
    have hsum : ∑ i, alpha a b i = 0 := by
      simp [alpha, Finset.sum_sub_distrib]
    have hvα : ∀ v : Fin n → ℝ, ∑ i, v i * alpha a b i = v b - v a := by
      intro v
      simp [alpha, mul_sub, Finset.sum_sub_distrib]
    have hsq : ∀ i, alpha a b i * alpha a b i =
        (if i = b then 1 else 0) + (if i = a then 1 else 0) := by
      intro i
      by_cases h1 : i = b
      · subst h1; simp [alpha, Ne.symm hne]
      · by_cases h2 : i = a
        · subst h2; simp [alpha, h1]
        · simp [alpha, h1, h2]
    have hαα : ∑ i, alpha a b i * alpha a b i = 2 := by
      simp only [hsq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      norm_num
    funext j
    unfold OMA.S_arxiv_2011_09227.refl ip
    rw [hsum, hvα, hαα]
    simp only [mul_zero, add_zero]
    by_cases hja : j = a
    · subst hja
      rw [Equiv.swap_apply_left]
      simp [alpha, hne]
    · by_cases hjb : j = b
      · subst hjb
        rw [Equiv.swap_apply_right]
        simp [alpha, hja]
        try ring
      · rw [Equiv.swap_apply_of_ne_of_ne hja hjb]
        simp [alpha, hja, hjb]
  · have hcard : (Finset.univ.filter (fun i : Fin n => i.val < k)).card = k := by
      rw [Fin.card_filter_val_lt]; omega
    have hβsum : ∑ i, beta k (n := n) i = k := by
      simp only [beta]
      rw [Finset.sum_boole, hcard]
    have hvβ : ∀ v : Fin n → ℝ, ∑ i, v i * beta k i =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), v i := by
      intro v
      simp only [beta, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hββ : ∑ i, beta k (n := n) i * beta k i = k := by
      rw [hvβ]
      simp only [beta]
      rw [Finset.sum_ite_of_true (fun i hi => (Finset.mem_filter.1 hi).2)]
      simp [hcard]
    have hsplit : ∀ v : Fin n → ℝ,
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => k ≤ i.val), v i =
        ∑ i, v i - ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), v i := by
      intro v
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < k) v]
      simp only [not_lt]
      ring
    funext j
    unfold OMA.S_arxiv_2011_09227.refl ip
    rw [hβsum, hvβ, hββ, hsplit]
    have hden : (k : ℝ) + (2 - k) / k ^ 2 * k * k = 2 := by field_simp; ring
    rw [hden]
    by_cases hj : j.val < k
    · simp only [beta, hj, if_true, mul_one]
      field_simp
      ring
    · simp only [beta, hj, if_false, mul_zero, sub_zero]
