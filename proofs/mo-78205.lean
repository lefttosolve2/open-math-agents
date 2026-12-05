import OMAStatements.S_mo_78205

namespace OMA.P_mo_78205

open OMA.S_mo_78205

theorem solution :
    ∀ (n : ℕ) (x : Fin (n + 1) → ℝ) (u : Fin (n + 1) → Fin (n + 1) → ℝ),
      (∀ i, 0 < x i) → (∀ i, ∑ j, u i j ^ 2 = 1) →
      ((∃ a c t : Fin (n + 1) → ℝ, ∃ r : ℝ, 0 < r ∧
        (∀ j, 0 < a j) ∧
        ∀ i, 0 < t i ∧ (∑ j, a j * (axis x i j - c j) ^ 2) = r ∧
          ∀ j, a j * (axis x i j - c j) = t i * u i j) ↔
      ∃ a b t : Fin (n + 1) → ℝ, ∃ s : ℝ,
        (∀ j, 0 < a j) ∧
        ∀ i, 0 < t i ∧ a i * x i ^ 2 + 2 * b i * x i = s ∧
          ∀ j, a j * axis x i j + b j = t i * u i j) := by
  intro n x u _ hu
  constructor
  · rintro ⟨a, c, t, r, _, ha, hcond⟩
    let b : Fin (n + 1) → ℝ := fun j => -(a j * c j)
    let s : ℝ := r - ∑ j, a j * c j ^ 2
    refine ⟨a, b, t, s, ha, fun i => ?_⟩
    obtain ⟨hti, hsum, hnorm⟩ := hcond i
    refine ⟨hti, ?_, fun j => ?_⟩
    · have hdiff : (∑ j, a j * (axis x i j - c j) ^ 2) - (∑ j, a j * c j ^ 2) =
          a i * x i ^ 2 + 2 * b i * x i := by
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ j : Fin (n + 1),
            a j * (axis x i j - c j) ^ 2 - a j * c j ^ 2 =
              if j = i then a i * x i ^ 2 + 2 * b i * x i else 0 := by
          intro j
          by_cases hji : j = i
          · subst hji
            simp only [axis, ↓reduceIte, b]
            ring
          · simp only [axis, hji, ↓reduceIte]
            ring
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp only [s]
      linarith
    · have := hnorm j
      dsimp only [b]
      linarith
  · rintro ⟨a, b, t, s, ha, hcond⟩
    let c : Fin (n + 1) → ℝ := fun j => -(b j / a j)
    let r : ℝ := s + ∑ j, a j * c j ^ 2
    have hsum_eq : ∀ i : Fin (n + 1),
        (∑ j, a j * (axis x i j - c j) ^ 2) = r := by
      intro i
      obtain ⟨_, hquad, _⟩ := hcond i
      have hdiff : (∑ j, a j * (axis x i j - c j) ^ 2) - (∑ j, a j * c j ^ 2) =
          a i * x i ^ 2 + 2 * b i * x i := by
        rw [← Finset.sum_sub_distrib]
        have hterm : ∀ j : Fin (n + 1),
            a j * (axis x i j - c j) ^ 2 - a j * c j ^ 2 =
              if j = i then a i * x i ^ 2 + 2 * b i * x i else 0 := by
          intro j
          have haj : a j ≠ 0 := ne_of_gt (ha j)
          by_cases hji : j = i
          · subst hji
            simp only [axis, ↓reduceIte, c]
            rw [sub_neg_eq_add, neg_sq]
            have h1 : a j * (x j + b j / a j) ^ 2 - a j * (b j / a j) ^ 2 =
                a j * x j ^ 2 + 2 * (a j * (b j / a j)) * x j := by ring
            rw [h1, mul_div_cancel₀ _ haj]
          · simp only [axis, hji, ↓reduceIte]
            ring
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      dsimp only [r]
      linarith
    have hnorm_eq : ∀ i j : Fin (n + 1),
        a j * (axis x i j - c j) = t i * u i j := by
      intro i j
      have haj : a j ≠ 0 := ne_of_gt (ha j)
      have h := (hcond i).2.2 j
      have hc : a j * (axis x i j - c j) = a j * axis x i j + b j := by
        dsimp only [c]
        rw [sub_neg_eq_add, mul_add, mul_div_cancel₀ _ haj]
      rw [hc, h]
    have hr_pos : 0 < r := by
      have hi0 : Fin (n + 1) := 0
      obtain ⟨ht0, _, _⟩ := hcond hi0
      have hrew : r = ∑ j, (t hi0 * u hi0 j) ^ 2 / a j := by
        rw [← hsum_eq hi0]
        refine Finset.sum_congr rfl fun j _ => ?_
        have haj : a j ≠ 0 := ne_of_gt (ha j)
        rw [← hnorm_eq hi0 j, mul_pow, sq (a j), mul_assoc, mul_div_cancel_left₀ _ haj]
      have hex_pos : ∃ j : Fin (n + 1), 0 < u hi0 j ^ 2 := by
        by_contra hall
        push Not at hall
        have hzero : ∀ j, u hi0 j ^ 2 = 0 := fun j => le_antisymm (hall j) (sq_nonneg _)
        have h0 := hu hi0
        simp only [hzero, Finset.sum_const_zero] at h0
        norm_num at h0
      obtain ⟨j₀, hj₀⟩ := hex_pos
      have hterm_pos : 0 < (t hi0 * u hi0 j₀) ^ 2 / a j₀ := by
        rw [mul_pow]
        exact div_pos (mul_pos (sq_pos_of_pos ht0) hj₀) (ha j₀)
      have hterm_le : (t hi0 * u hi0 j₀) ^ 2 / a j₀ ≤ ∑ j, (t hi0 * u hi0 j) ^ 2 / a j :=
        Finset.single_le_sum (f := fun j => (t hi0 * u hi0 j) ^ 2 / a j)
          (fun j _ => div_nonneg (sq_nonneg _) (ha j).le) (Finset.mem_univ j₀)
      linarith
    exact ⟨a, c, t, r, hr_pos, ha, fun i => ⟨(hcond i).1, hsum_eq i, hnorm_eq i⟩⟩

end OMA.P_mo_78205

theorem OMA.solution : type_of% @OMA.S_mo_78205.main := OMA.P_mo_78205.solution
