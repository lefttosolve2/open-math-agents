import OMAStatements.S_mo_177761
import Mathlib

-- With g = X^q - X = product of (X - a) over a in K: a root a of f gives (X - a) | gcd f g.
-- Conversely write g = G * h; if G had no root in K then every a in K is a root of h, so
-- deg h >= q = deg g and deg G = 0.

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_177761.main := by
  intro K _ _ _ f
  have hg0 : (X ^ Fintype.card K - X : K[X]) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card
  have hG0 : gcd f (X ^ Fintype.card K - X) ≠ 0 := gcd_ne_zero_of_right hg0
  constructor
  · rintro ⟨a, ha⟩
    have h1 : (X - C a : K[X]) ∣ f := dvd_iff_isRoot.mpr ha
    have h2 : (X - C a : K[X]) ∣ X ^ Fintype.card K - X := by
      rw [dvd_iff_isRoot]
      simp [IsRoot, FiniteField.pow_card]
    have h3 := natDegree_le_of_dvd (dvd_gcd h1 h2) hG0
    rw [natDegree_X_sub_C] at h3
    omega
  · intro hdeg
    by_contra hno
    obtain ⟨h, hh⟩ := gcd_dvd_right f (X ^ Fintype.card K - X)
    have hh0 : h ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hh
      exact hg0 hh
    have hroot : ∀ a : K, h.IsRoot a := by
      intro a
      have hga : (X ^ Fintype.card K - X : K[X]).eval a = 0 := by
        simp [FiniteField.pow_card]
      rw [hh, eval_mul] at hga
      rcases mul_eq_zero.mp hga with h1 | h1
      · exfalso
        apply hno
        exact ⟨a, eval_eq_zero_of_dvd_of_eval_eq_zero (gcd_dvd_left _ _) h1⟩
      · exact h1
    have hcard : (Finset.univ : Finset K).card ≤ h.natDegree := by
      apply card_le_degree_of_subset_roots
      intro a _
      exact (mem_roots hh0).mpr (hroot a)
    have hdegg : (X ^ Fintype.card K - X : K[X]).natDegree = Fintype.card K :=
      FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card
    rw [hh, natDegree_mul hG0 hh0] at hdegg
    rw [Finset.card_univ] at hcard
    omega
