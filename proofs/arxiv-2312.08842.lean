import OMAStatements.S_arxiv_2312_08842

open Finset

lemma OMA.pairSum {n : ℕ} (f : Fin n → ℂ) (hf : Function.Injective f) :
    2 * (∑ i, ∑ j ∈ univ.erase i, f i / (f i - f j)) = (n : ℂ) * n - n := by
  have e : ∀ i, (∑ j ∈ univ.erase i, f i / (f i - f j))
      = ∑ j, if j ≠ i then f i / (f i - f j) else 0 := by
    intro i; rw [← Finset.filter_ne', Finset.sum_filter]
  simp_rw [e]
  have hc := Finset.sum_comm (s := (univ : Finset (Fin n))) (t := univ)
    (f := fun i j => if j ≠ i then f i / (f i - f j) else 0)
  rw [two_mul]
  nth_rewrite 2 [hc]
  rw [← sum_add_distrib]
  have : ∀ i j : Fin n, ((if j ≠ i then f i / (f i - f j) else 0) +
      (if i ≠ j then f j / (f j - f i) else 0)) = if j ≠ i then 1 else 0 := by
    intro i j
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := fun x => h x.symm
      have hne : f i - f j ≠ 0 := sub_ne_zero.mpr (fun x => h' (hf x))
      have hne' : f j - f i ≠ 0 := sub_ne_zero.mpr (fun x => h (hf x))
      simp only [if_pos h', ne_eq, h, not_false_eq_true, ite_true]
      field_simp
      ring
  simp_rw [← sum_add_distrib, this]
  simp [Finset.sum_ite, Finset.filter_ne']
  rcases n with _ | n
  · simp
  · push_cast; ring

lemma OMA.crossSum {a b : ℕ} (s : Fin a → ℂ) (t : Fin b → ℂ) (h : ∀ i j, s i ≠ t j) :
    (∑ i, ∑ j, s i / (s i - t j)) + (∑ j, ∑ i, t j / (t j - s i)) = (a : ℂ) * b := by
  rw [Finset.sum_comm (f := fun j i => t j / (t j - s i)), ← sum_add_distrib]
  have : ∀ i j, s i / (s i - t j) + t j / (t j - s i) = 1 := by
    intro i j
    have hne : s i - t j ≠ 0 := sub_ne_zero.mpr (h i j)
    have hne' : t j - s i ≠ 0 := sub_ne_zero.mpr (fun x => h i j x.symm)
    field_simp
    ring
  simp_rw [← sum_add_distrib, this]
  simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_08842.main := by
  intro d₀ d₁ m l s t hs ht hst hs0 hs1 ht0 h1 h2 k r
  have e1 : ∀ i, (1/2) * (s i / (s i - 1)) + m + (∑ j, s i / (s i - t j))
      - (∑ j ∈ univ.erase i, s i / (s i - s j)) = 0 := by
    intro i
    have hi := h1 i
    have hne : s i - 1 ≠ 0 := sub_ne_zero.mpr (hs1 i)
    have : (1/2) * (s i / (s i - 1)) + m + (∑ j, s i / (s i - t j))
      - (∑ j ∈ univ.erase i, s i / (s i - s j)) = s i * ((1 / 2) / (s i - 1) + m / s i +
      (∑ j, 1 / (s i - t j)) - (∑ j ∈ univ.erase i, 1 / (s i - s j))) := by
      rw [mul_sub, mul_add, mul_add, mul_sum, mul_sum]
      have := hs0 i
      congr 1
      · congr 1
        · congr 1
          · field_simp
          · field_simp
        · simp [div_eq_mul_inv]
      · simp [div_eq_mul_inv]
    rw [this, hi, mul_zero]
  have e2 : ∀ j, l + (∑ i, t j / (t j - s i))
      - (∑ i ∈ univ.erase j, t j / (t j - t i)) = 0 := by
    intro j
    have hj := h2 j
    have : l + (∑ i, t j / (t j - s i))
      - (∑ i ∈ univ.erase j, t j / (t j - t i)) = t j * (l / t j +
      (∑ i, 1 / (t j - s i)) - (∑ i ∈ univ.erase j, 1 / (t j - t i))) := by
      rw [mul_sub, mul_add, mul_sum, mul_sum]
      have := ht0 j
      congr 1
      · congr 1
        · field_simp
        · simp [div_eq_mul_inv]
      · simp [div_eq_mul_inv]
    rw [this, hj, mul_zero]
  have E1 := Finset.sum_eq_zero (s := univ) (fun i _ => e1 i)
  have E2 := Finset.sum_eq_zero (s := univ) (fun j _ => e2 j)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at E1 E2
  have P1 := OMA.pairSum s hs
  have P2 := OMA.pairSum t ht
  have C := OMA.crossSum s t hst
  simp only [k, r]
  linear_combination 2 * E1 + 2 * E2 + P1 + P2 - 2 * C
