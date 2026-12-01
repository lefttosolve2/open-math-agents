import OMAStatements.S_mo_123122

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_123122.main := by
  intro f
  have h1 : ∀ p : ℚ[X], (p.comp (X ^ 2)).comp (-X) = p.comp (X ^ 2) := by
    intro p
    rw [comp_assoc]
    simp
  have dec : ∀ g : ℚ[X], ∃ a b : ℚ[X], g = a.comp (X ^ 2) + X * b.comp (X ^ 2) := by
    intro g
    induction g using Polynomial.induction_on' with
    | add p q hp hq =>
      obtain ⟨a1, b1, e1⟩ := hp
      obtain ⟨a2, b2, e2⟩ := hq
      refine ⟨a1 + a2, b1 + b2, ?_⟩
      simp only [add_comp]
      linear_combination e1 + e2
    | monomial n c =>
      rcases Nat.even_or_odd' n with ⟨m, hm | hm⟩
      · subst hm
        refine ⟨monomial m c, 0, ?_⟩
        rw [monomial_comp, zero_comp, mul_zero, add_zero, ← pow_mul, C_mul_X_pow_eq_monomial]
      · subst hm
        refine ⟨0, monomial m c, ?_⟩
        rw [zero_comp, zero_add, monomial_comp, ← pow_mul, ← C_mul_X_pow_eq_monomial]
        ring
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨a, b, hab⟩ := dec g
    refine ⟨a, b, ?_⟩
    apply expand_injective (R := ℚ) (n := 2) (by norm_num)
    rw [expand_eq_comp_X_pow, expand_eq_comp_X_pow, hg, hab]
    simp only [add_comp, mul_comp, sub_comp, pow_comp, X_comp, h1]
    ring
  · rintro ⟨a, b, hab⟩
    refine ⟨a.comp (X ^ 2) + X * b.comp (X ^ 2), ?_⟩
    rw [hab]
    simp only [add_comp, mul_comp, sub_comp, pow_comp, X_comp, h1]
    ring
