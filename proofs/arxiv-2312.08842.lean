import OMAStatements.S_arxiv_2312_08842

-- Problem: arxiv-2312.08842
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_arxiv_2312_08842.main := by
  intro d₀ d₁ m l s t hs ht hst hs0 hs1 ht0 hE1 hE2
  have hpair : ∀ (d : ℕ) (z : Fin d → ℂ), Function.Injective z →
      2 * ∑ i, ∑ j ∈ Finset.univ.erase i, z i / (z i - z j) = (d : ℂ) * (d - 1) := by
    intro d z hz
    have h1 : ∀ i, ∑ j ∈ Finset.univ.erase i, z i / (z i - z j) = ∑ j, z i / (z i - z j) :=
      fun i => Finset.sum_erase _ (by simp)
    simp only [h1]
    have h2 : ∑ i, ∑ j, z i / (z i - z j) = ∑ i, ∑ j, z j / (z j - z i) := Finset.sum_comm
    have h3 : ∑ i, ∑ j, (z i / (z i - z j) + z j / (z j - z i)) =
        ∑ i : Fin d, ∑ j : Fin d, (1 - if i = j then (1 : ℂ) else 0) := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
      by_cases hij : i = j
      · subst hij
        simp
      · have hne : z i - z j ≠ 0 := sub_ne_zero.mpr (fun h => hij (hz h))
        rw [if_neg hij, show z j - z i = -(z i - z j) by ring, div_neg, ← sub_eq_add_neg,
          ← sub_div, div_self hne, sub_zero]
    have h4 : ∑ i : Fin d, ∑ j : Fin d, (1 - if i = j then (1 : ℂ) else 0) =
        (d : ℂ) * (d - 1) := by
      simp [Finset.sum_sub_distrib]
      ring
    calc 2 * ∑ i, ∑ j, z i / (z i - z j)
        = ∑ i, ∑ j, z i / (z i - z j) + ∑ i, ∑ j, z j / (z j - z i) := by
          rw [← h2]
          ring
      _ = ∑ i, ∑ j, (z i / (z i - z j) + z j / (z j - z i)) := by
          simp only [Finset.sum_add_distrib]
      _ = (d : ℂ) * (d - 1) := by rw [h3, h4]
  intro k r
  show (∑ i, s i / (s i - 1)) = -(d₀ : ℂ) * ((2 * m + 2 * l) + 2) +
    ((d₀ : ℂ) - d₁) * (((d₀ : ℂ) - d₁) + 1) + 2 * l * ((d₀ : ℂ) - d₁)
  have hTs := hpair d₀ s hs
  have hTt := hpair d₁ t ht
  have term : ∀ i, s i * ((1 / 2) / (s i - 1) + m / s i + (∑ j, 1 / (s i - t j)) -
      (∑ j ∈ Finset.univ.erase i, 1 / (s i - s j))) =
      (1 / 2) * (s i / (s i - 1)) + m + (∑ j, s i / (s i - t j)) -
        (∑ j ∈ Finset.univ.erase i, s i / (s i - s j)) := by
    intro i
    have e1 : s i * ((1 / 2) / (s i - 1)) = (1 / 2) * (s i / (s i - 1)) := by ring
    have e2 : s i * (m / s i) = m := by
      field_simp [hs0 i]
    have e3 : s i * ∑ j, 1 / (s i - t j) = ∑ j, s i / (s i - t j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    have e4 : s i * ∑ j ∈ Finset.univ.erase i, 1 / (s i - s j) =
        ∑ j ∈ Finset.univ.erase i, s i / (s i - s j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    rw [mul_sub, mul_add, mul_add, e1, e2, e3, e4]
  have term' : ∀ j, t j * (l / t j + (∑ i, 1 / (t j - s i)) -
      (∑ i ∈ Finset.univ.erase j, 1 / (t j - t i))) =
      l + (∑ i, t j / (t j - s i)) - (∑ i ∈ Finset.univ.erase j, t j / (t j - t i)) := by
    intro j
    have e2 : t j * (l / t j) = l := by
      field_simp [ht0 j]
    have e3 : t j * ∑ i, 1 / (t j - s i) = ∑ i, t j / (t j - s i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    have e4 : t j * ∑ i ∈ Finset.univ.erase j, 1 / (t j - t i) =
        ∑ i ∈ Finset.univ.erase j, t j / (t j - t i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [mul_sub, mul_add, e2, e3, e4]
  have hS1 : (1 / 2) * (∑ i, s i / (s i - 1)) + (d₀ : ℂ) * m + (∑ i, ∑ j, s i / (s i - t j)) -
      (∑ i, ∑ j ∈ Finset.univ.erase i, s i / (s i - s j)) = 0 := by
    calc (1 / 2) * (∑ i, s i / (s i - 1)) + (d₀ : ℂ) * m + (∑ i, ∑ j, s i / (s i - t j)) -
          (∑ i, ∑ j ∈ Finset.univ.erase i, s i / (s i - s j))
        = ∑ i, ((1 / 2) * (s i / (s i - 1)) + m + (∑ j, s i / (s i - t j)) -
            (∑ j ∈ Finset.univ.erase i, s i / (s i - s j))) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
            ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ = 0 := Finset.sum_eq_zero (fun i _ => by rw [← term i, hE1 i, mul_zero])
  have hS2 : (d₁ : ℂ) * l + (∑ j, ∑ i, t j / (t j - s i)) -
      (∑ j, ∑ i ∈ Finset.univ.erase j, t j / (t j - t i)) = 0 := by
    calc (d₁ : ℂ) * l + (∑ j, ∑ i, t j / (t j - s i)) -
          (∑ j, ∑ i ∈ Finset.univ.erase j, t j / (t j - t i))
        = ∑ j, (l + (∑ i, t j / (t j - s i)) -
            (∑ i ∈ Finset.univ.erase j, t j / (t j - t i))) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 0 := Finset.sum_eq_zero (fun j _ => by rw [← term' j, hE2 j, mul_zero])
  have hQ : (∑ i, ∑ j, s i / (s i - t j)) + (∑ j, ∑ i, t j / (t j - s i)) =
      (d₀ : ℂ) * d₁ := by
    have hc : ∑ j, ∑ i, t j / (t j - s i) = ∑ i, ∑ j, t j / (t j - s i) := Finset.sum_comm
    rw [hc, ← Finset.sum_add_distrib]
    have hrow : ∀ i, (∑ j, s i / (s i - t j)) + (∑ j, t j / (t j - s i)) = (d₁ : ℂ) := by
      intro i
      rw [← Finset.sum_add_distrib]
      have hone : ∀ j, s i / (s i - t j) + t j / (t j - s i) = 1 := by
        intro j
        have hne : s i - t j ≠ 0 := sub_ne_zero.mpr (hst i j)
        rw [show t j - s i = -(s i - t j) by ring, div_neg, ← sub_eq_add_neg,
          ← sub_div, div_self hne]
      simp [hone]
    simp [hrow]
  linear_combination 2 * hS1 + hTs - 2 * hQ + 2 * hS2 + hTt
