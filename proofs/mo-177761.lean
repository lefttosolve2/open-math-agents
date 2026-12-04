import OMAStatements.S_mo_177761
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_177761.main := by
  intro K _ _ _ f
  have hg : (Polynomial.X ^ Fintype.card K - Polynomial.X : Polynomial K) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card
  have hd0 : gcd f (Polynomial.X ^ Fintype.card K - Polynomial.X) ≠ 0 := by
    intro h
    exact hg ((gcd_eq_zero_iff _ _).mp h).2
  have hdf : gcd f (Polynomial.X ^ Fintype.card K - Polynomial.X) ∣ f := gcd_dvd_left _ _
  have hdg : gcd f (Polynomial.X ^ Fintype.card K - Polynomial.X) ∣
      (Polynomial.X ^ Fintype.card K - Polynomial.X) := gcd_dvd_right _ _
  constructor
  · rintro ⟨a, ha⟩
    have h1 : (Polynomial.X - Polynomial.C a) ∣ f := Polynomial.dvd_iff_isRoot.mpr ha
    have h2 : (Polynomial.X - Polynomial.C a) ∣
        (Polynomial.X ^ Fintype.card K - Polynomial.X : Polynomial K) := by
      apply Polynomial.dvd_iff_isRoot.mpr
      simp [FiniteField.pow_card]
    have h3 := dvd_gcd h1 h2
    have h4 : Polynomial.IsRoot (gcd f (Polynomial.X ^ Fintype.card K - Polynomial.X)) a :=
      Polynomial.dvd_iff_isRoot.mp h3
    exact Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_root hd0 h4)
  · intro hpos
    have hsplit : (Polynomial.X ^ Fintype.card K - Polynomial.X : Polynomial K).Splits := by
      rw [Polynomial.splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
        FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card]
      simp
    have hds := hsplit.of_dvd hg hdg
    obtain ⟨a, ha⟩ := hds.exists_eval_eq_zero (by
      intro h
      have := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h.le
      omega)
    exact ⟨a, Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero hdf ha⟩
