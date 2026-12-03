import OMAStatements.S_mo_177761
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_177761.main := by
  intro K _ _ _ f
  have hq : 1 < Fintype.card K := Fintype.one_lt_card
  have hne : (X ^ Fintype.card K - X : K[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K hq
  have hg0 : gcd f (X ^ Fintype.card K - X : K[X]) ≠ 0 := by
    intro h
    rw [gcd_eq_zero_iff] at h
    exact hne h.2
  constructor
  · rintro ⟨a, ha⟩
    have h1 : (X - C a) ∣ f := dvd_iff_isRoot.mpr ha
    have h2 : (X - C a) ∣ (X ^ Fintype.card K - X : K[X]) := by
      apply dvd_iff_isRoot.mpr
      simp [IsRoot, FiniteField.pow_card]
    have h3 := dvd_gcd h1 h2
    have := natDegree_le_of_dvd h3 hg0
    rw [natDegree_X_sub_C] at this
    omega
  · intro hpos
    have hs : Splits (X ^ Fintype.card K - X : K[X]) := by
      rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
        FiniteField.X_pow_card_sub_X_natDegree_eq K hq]
      simp
    have hs2 : Splits (gcd f (X ^ Fintype.card K - X : K[X])) := hs.of_dvd hne (gcd_dvd_right _ _)
    obtain ⟨a, ha⟩ := hs2.exists_eval_eq_zero (ne_of_gt (natDegree_pos_iff_degree_pos.mp hpos))
    refine ⟨a, ?_⟩
    obtain ⟨r, hr⟩ := gcd_dvd_left f (X ^ Fintype.card K - X : K[X])
    rw [hr, eval_mul, ha, zero_mul]
