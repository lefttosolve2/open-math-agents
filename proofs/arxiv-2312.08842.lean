import OMAStatements.S_arxiv_2312_08842
import Mathlib

/-- Pairing lemma: the double sum of `u i / (u i - u j)` over ordered pairs of distinct indices. -/
theorem OMA.pairing_aux (d : ℕ) (u : Fin d → ℂ) (hu : Function.Injective u) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, u i / (u i - u j) = (d : ℂ) * ((d : ℂ) - 1) / 2 := by
  have h1 : ∑ i, ∑ j ∈ Finset.univ.erase i, u i / (u i - u j)
      = ∑ i, ∑ j ∈ Finset.univ.erase i, u j / (u j - u i) := by
    refine Finset.sum_comm' (s := Finset.univ) (t := fun i => Finset.univ.erase i)
      (t' := Finset.univ) (s' := fun j => Finset.univ.erase j)
      (f := fun x y => u x / (u x - u y)) ?_
    intro x y
    simp only [Finset.mem_univ, Finset.mem_erase, true_and, and_true]
    exact ne_comm
  have h2 : ∑ i, ∑ j ∈ Finset.univ.erase i, u i / (u i - u j)
      + ∑ i, ∑ j ∈ Finset.univ.erase i, u j / (u j - u i) = (d : ℂ) * ((d : ℂ) - 1) := by
    rw [← Finset.sum_add_distrib]
    have h3 : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        (∑ j ∈ Finset.univ.erase i, u i / (u i - u j)
          + ∑ j ∈ Finset.univ.erase i, u j / (u j - u i)) = (d : ℂ) - 1 := by
      intro i _
      rw [← Finset.sum_add_distrib]
      have h4 : ∀ j ∈ (Finset.univ : Finset (Fin d)).erase i,
          u i / (u i - u j) + u j / (u j - u i) = 1 := by
        intro j hj
        have hne : j ≠ i := Finset.ne_of_mem_erase hj
        have h5 : u i - u j ≠ 0 := sub_ne_zero.mpr (fun h => hne (hu h).symm)
        have h6 : u j - u i ≠ 0 := sub_ne_zero.mpr (fun h => hne (hu h))
        rw [div_add_div _ _ h5 h6, div_eq_one_iff_eq (mul_ne_zero h5 h6)]
        ring
      rw [Finset.sum_congr rfl h4, Finset.sum_erase_eq_sub (Finset.mem_univ i)]
      simp
    rw [Finset.sum_congr rfl h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  linear_combination (1 / 2 : ℂ) * h2 + (1 / 2 : ℂ) * h1

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_08842.main := by
  intro d₀ d₁ m l s t hs ht hst hs0 hs1 ht0 hS hT k r
  show ∑ i, s i / (s i - 1) = -(d₀ : ℂ) * ((2 * m + 2 * l) + 2)
    + ((d₀ : ℂ) - d₁) * (((d₀ : ℂ) - d₁) + 1) + 2 * l * ((d₀ : ℂ) - d₁)
  -- Step A: multiply the s-equations by s i and sum
  have hA : (1 / 2 : ℂ) * ∑ i, s i / (s i - 1) + (d₀ : ℂ) * m + ∑ i, ∑ j, s i / (s i - t j)
      - ∑ i, ∑ j ∈ Finset.univ.erase i, s i / (s i - s j) = 0 := by
    have hi : ∀ i ∈ (Finset.univ : Finset (Fin d₀)),
        (1 / 2 : ℂ) * (s i / (s i - 1)) + m + ∑ j, s i / (s i - t j)
          - ∑ j ∈ Finset.univ.erase i, s i / (s i - s j) = 0 := by
      intro i _
      have e1 : s i * (m / s i) = m := by
        have := hs0 i
        field_simp
      have e3 : ∑ j, s i / (s i - t j) = s i * ∑ j, 1 / (s i - t j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      have e4 : ∑ j ∈ Finset.univ.erase i, s i / (s i - s j)
          = s i * ∑ j ∈ Finset.univ.erase i, 1 / (s i - s j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
      rw [e3, e4]
      linear_combination s i * hS i - e1
    have hsum := Finset.sum_eq_zero hi
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum
    exact hsum
  -- Step B: multiply the t-equations by t j and sum
  have hB : (d₁ : ℂ) * l + ∑ j, ∑ i, t j / (t j - s i)
      - ∑ j, ∑ i ∈ Finset.univ.erase j, t j / (t j - t i) = 0 := by
    have hj : ∀ j ∈ (Finset.univ : Finset (Fin d₁)),
        l + ∑ i, t j / (t j - s i)
          - ∑ i ∈ Finset.univ.erase j, t j / (t j - t i) = 0 := by
      intro j _
      have e1 : t j * (l / t j) = l := by
        have := ht0 j
        field_simp
      have e3 : ∑ i, t j / (t j - s i) = t j * ∑ i, 1 / (t j - s i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      have e4 : ∑ i ∈ Finset.univ.erase j, t j / (t j - t i)
          = t j * ∑ i ∈ Finset.univ.erase j, 1 / (t j - t i) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [e3, e4]
      linear_combination t j * hT j - e1
    have hsum := Finset.sum_eq_zero hj
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    exact hsum
  -- Step D: the cross terms
  have hD : ∑ i, ∑ j, s i / (s i - t j) + ∑ j, ∑ i, t j / (t j - s i) = (d₀ : ℂ) * d₁ := by
    have h1 : ∑ i, ∑ j, s i / (s i - t j) = ∑ j, ∑ i, s i / (s i - t j) := Finset.sum_comm
    rw [h1, ← Finset.sum_add_distrib]
    have h2 : ∀ j ∈ (Finset.univ : Finset (Fin d₁)),
        (∑ i, s i / (s i - t j) + ∑ i, t j / (t j - s i)) = (d₀ : ℂ) := by
      intro j _
      rw [← Finset.sum_add_distrib]
      have h3 : ∀ i ∈ (Finset.univ : Finset (Fin d₀)),
          s i / (s i - t j) + t j / (t j - s i) = 1 := by
        intro i _
        have h5 : s i - t j ≠ 0 := sub_ne_zero.mpr (hst i j)
        have h6 : t j - s i ≠ 0 := sub_ne_zero.mpr (fun h => hst i j h.symm)
        rw [div_add_div _ _ h5 h6, div_eq_one_iff_eq (mul_ne_zero h5 h6)]
        ring
      rw [Finset.sum_congr rfl h3]
      simp
    rw [Finset.sum_congr rfl h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    ring
  -- Step C: the pairing lemma for both families
  have hCs := OMA.pairing_aux d₀ s hs
  have hCt := OMA.pairing_aux d₁ t ht
  linear_combination 2 * hA + 2 * hB - 2 * hD + 2 * hCs + 2 * hCt
