import OMAStatements.S_mo_177761

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_177761.main := by
  intro K _ _ _ f
  let g : K[X] := X ^ Fintype.card K - X
  have hg : g ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card
  constructor
  · rintro ⟨a, ha⟩
    have hd₁ : X - C a ∣ f := dvd_iff_isRoot.mpr ha
    have hd₂ : X - C a ∣ g := dvd_iff_isRoot.mpr (by
      simp [IsRoot, g, FiniteField.pow_card])
    have hdeg := natDegree_le_of_dvd (dvd_gcd hd₁ hd₂) (by
      intro hz
      have hg' := gcd_dvd_right f g
      rw [hz, zero_dvd_iff] at hg'
      exact hg hg')
    exact Nat.lt_of_succ_le (by simpa using hdeg)
  · intro hd
    have hs : g.Splits := by
      rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X, ← Finset.card_def,
        Finset.card_univ, FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card]
    obtain ⟨a, ha⟩ := (hs.of_dvd hg (gcd_dvd_right f g)).exists_eval_eq_zero
      (degree_ne_of_natDegree_ne (Nat.ne_of_gt hd))
    exact ⟨a, dvd_iff_isRoot.mp ((dvd_iff_isRoot.mpr ha).trans (gcd_dvd_left f g))⟩
