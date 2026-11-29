import OMAStatements.S_arxiv_2608_18519

open scoped BigOperators
open OMA.S_arxiv_2608_18519

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_18519.main := by
  classical
  intro L _ _ _ rank beta hb hjoin hatom
  have outside (x a : L) : a ∈ outsideAtoms x ↔ IsAtom a ∧ ¬ a ≤ x := by
    simp [outsideAtoms]
  constructor
  · funext x
    change radialDerivative rank beta (radial rank beta 0) x = 0
    have hs : (∑ a ∈ outsideAtoms x, (rank (x ⊔ a) : ℝ) *
        (beta x / beta (x ⊔ a)) * radial rank beta 0 (x ⊔ a)) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      obtain ⟨ha, hax⟩ := (outside x a).mp ha
      simp [radial, hjoin x a ha hax]
    simp [radialDerivative, hs]
  · intro k hk
    funext x
    by_cases hx : rank x = k
    · obtain ⟨a, ha, hax⟩ := hatom x (by
        intro he
        rw [he] at hx
        omega)
      have hcard : ((outsideAtoms x).card : ℝ) ≠ 0 := by
        exact_mod_cast Finset.card_ne_zero.mpr ⟨a, (outside x a).mpr ⟨ha, hax⟩⟩
      have hs : (∑ a ∈ outsideAtoms x, (rank (x ⊔ a) : ℝ) *
          (beta x / beta (x ⊔ a)) * radial rank beta (k + 1) (x ⊔ a)) =
          (outsideAtoms x).card * (((k + 1 : ℕ) : ℝ) * beta x) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_congr rfl
        intro b hb'
        obtain ⟨hba, hbx⟩ := (outside x b).mp hb'
        have hr := hjoin x b hba hbx
        rw [hx] at hr
        simp only [radial, hr, ↓reduceIte]
        field_simp [hb (x ⊔ b)]
      rw [radialDerivative, hs, radial, if_pos hx]
      exact mul_div_cancel_left₀ _ hcard
    · have hs : (∑ a ∈ outsideAtoms x, (rank (x ⊔ a) : ℝ) *
          (beta x / beta (x ⊔ a)) * radial rank beta (k + 1) (x ⊔ a)) = 0 := by
        apply Finset.sum_eq_zero
        intro a ha
        obtain ⟨ha, hax⟩ := (outside x a).mp ha
        simp [radial, hjoin x a ha hax, hx]
      rw [radialDerivative, hs]
      simp [radial, hx]
