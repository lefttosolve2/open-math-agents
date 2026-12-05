import OMAStatements.S_mo_177761
import Mathlib

/-!
If f(a) = 0 then X - a divides f and X^q - X, hence the gcd, which is nonzero, so it has positive
degree. Conversely, write X^q - X = g * h with g the gcd. X^q - X has q roots and degree q, and h has at
most deg h roots, so g has at least deg g > 0 roots; a root of g is a root of f.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_177761.main := by
  intro K _ _ _ f
  have hP : (X ^ Fintype.card K - X : K[X]) ≠ 0 :=
    FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card
  constructor
  · rintro ⟨a, ha⟩
    have h1 : X - C a ∣ f := dvd_iff_isRoot.2 ha
    have h2 : X - C a ∣ (X ^ Fintype.card K - X : K[X]) := by
      apply dvd_iff_isRoot.2
      simp [FiniteField.pow_card]
    have hd : X - C a ∣ gcd f (X ^ Fintype.card K - X) := dvd_gcd h1 h2
    have hg : gcd f (X ^ Fintype.card K - X) ≠ 0 := by
      intro h0
      exact hP ((gcd_eq_zero_iff _ _).1 h0).2
    have := natDegree_le_of_dvd hd hg
    rw [natDegree_X_sub_C] at this
    omega
  · intro hpos
    obtain ⟨h, hh⟩ := gcd_dvd_right f (X ^ Fintype.card K - X : K[X])
    obtain ⟨k, hk⟩ := gcd_dvd_left f (X ^ Fintype.card K - X : K[X])
    generalize gcd f (X ^ Fintype.card K - X) = g at hpos hh hk
    have hgh : g * h ≠ 0 := hh ▸ hP
    have hg0 : g ≠ 0 := left_ne_zero_of_mul hgh
    have hh0 : h ≠ 0 := right_ne_zero_of_mul hgh
    have hc : Multiset.card (roots (X ^ Fintype.card K - X : K[X])) = Fintype.card K := by
      rw [FiniteField.roots_X_pow_card_sub_X K]
      rfl
    have hdeg : (X ^ Fintype.card K - X : K[X]).natDegree = Fintype.card K :=
      FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card
    rw [hh, roots_mul hgh, Multiset.card_add] at hc
    rw [hh, natDegree_mul hg0 hh0] at hdeg
    have hr : Multiset.card h.roots ≤ h.natDegree := card_roots' h
    have hpos' : 0 < Multiset.card g.roots := by omega
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 hpos'
    have hga : g.IsRoot a := isRoot_of_mem_roots ha
    refine ⟨a, ?_⟩
    rw [hk, eval_mul]
    rw [hga.eq_zero, zero_mul]
