import OMAStatements.S_mo_333323

open OMA.S_mo_333323

namespace OMA.P_mo_333323
open MvPolynomial

def good (m : Fin 2 →₀ ℕ) : Prop := m = 0 ∨ (4 ≤ m 0 + m 1 ∧ ¬ (m 0 = 2 ∧ m 1 = 2))

theorem good_add {a b : Fin 2 →₀ ℕ} (ha : good a) (hb : good b) : good (a + b) := by
  rcases ha with rfl | ha
  · rw [zero_add]; exact hb
  rcases hb with rfl | hb
  · rw [add_zero]; exact Or.inr ha
  right
  simp only [Finsupp.add_apply]
  omega

theorem coeff_mono {n : Fin 2 →₀ ℕ} (hn : good n) (m : Fin 2 →₀ ℕ) (hm : ¬ good m) :
    coeff m (monomial n (1:ℂ)) = 0 := by
  rw [coeff_monomial, if_neg]
  rintro rfl
  exact hm hn

theorem e1 : (X 0 ^ 4 : MvPolynomial (Fin 2) ℂ) = monomial (Finsupp.single 0 4) 1 :=
  X_pow_eq_monomial
theorem e2 : (X 0 ^ 3 * X 1 : MvPolynomial (Fin 2) ℂ) =
    monomial (Finsupp.single 0 3 + Finsupp.single 1 1) 1 := by
  rw [X_pow_eq_monomial, show (X 1 : MvPolynomial (Fin 2) ℂ) = monomial (Finsupp.single 1 1) 1
    from rfl, monomial_mul, one_mul]
theorem e3 : (X 0 * X 1 ^ 3 : MvPolynomial (Fin 2) ℂ) =
    monomial (Finsupp.single 0 1 + Finsupp.single 1 3) 1 := by
  rw [X_pow_eq_monomial, show (X 0 : MvPolynomial (Fin 2) ℂ) = monomial (Finsupp.single 0 1) 1
    from rfl, monomial_mul, one_mul]
theorem e4 : (X 1 ^ 4 : MvPolynomial (Fin 2) ℂ) = monomial (Finsupp.single 1 4) 1 :=
  X_pow_eq_monomial

theorem key : ∀ h ∈ R, ∀ m, ¬ good m → coeff m h = 0 := by
  intro h hh
  have hh' : h ∈ Algebra.adjoin ℂ ({X 0 ^ 4, X 0 ^ 3 * X 1, X 0 * X 1 ^ 3, X 1 ^ 4} :
    Set (MvPolynomial (Fin 2) ℂ)) := hh
  refine Algebra.adjoin_induction (p := fun x _ => ∀ m, ¬ good m → coeff m x = 0)
    ?_ ?_ ?_ ?_ hh'
  · intro x hx m hm
    rcases hx with rfl | rfl | rfl | rfl
    · rw [e1]; exact coeff_mono (Or.inr (by simp)) m hm
    · rw [e2]; exact coeff_mono (Or.inr (by simp)) m hm
    · rw [e3]; exact coeff_mono (Or.inr (by simp)) m hm
    · rw [e4]; exact coeff_mono (Or.inr (by simp)) m hm
  · intro r m hm
    rw [algebraMap_eq, coeff_C, if_neg]
    rintro rfl
    exact hm (Or.inl rfl)
  · intro x y _ _ hx hy m hm
    rw [coeff_add, hx m hm, hy m hm, add_zero]
  · intro x y _ _ hx hy m hm
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_antidiagonal] at hab
    simp only at hab
    by_cases ha : good a
    · by_cases hb : good b
      · exact absurd (hab ▸ good_add ha hb) hm
      · rw [hy b hb, mul_zero]
    · rw [hx a ha, zero_mul]

end OMA.P_mo_333323

open MvPolynomial OMA.P_mo_333323 in
theorem OMA.solution : type_of% @OMA.S_mo_333323.main := by
  have m2 : (X 0 ^ 3 * X 1 : MvPolynomial (Fin 2) ℂ) ∈ R :=
    Algebra.subset_adjoin (Or.inr (Or.inl rfl))
  have m3 : (X 0 * X 1 ^ 3 : MvPolynomial (Fin 2) ℂ) ∈ R :=
    Algebra.subset_adjoin (Or.inr (Or.inr (Or.inl rfl)))
  refine ⟨(X 0 ^ 3 * X 1) ^ 2, pow_mem m2 2, ?_, (X 0 * X 1 ^ 3) ^ 2, pow_mem m3 2, by ring⟩
  rintro ⟨h, hh, e⟩
  have hc := congrArg (coeff (Finsupp.single 0 4 + (Finsupp.single 0 2 + Finsupp.single 1 2))) e
  rw [e1, coeff_monomial_mul, e2, monomial_pow, coeff_monomial, one_mul,
    key h hh _ (by simp [good])] at hc
  rw [if_pos] at hc
  · simp at hc
  · ext i; fin_cases i <;> simp
