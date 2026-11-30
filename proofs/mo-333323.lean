import OMAStatements.S_mo_333323

-- Problem: x⁴, y⁴ is not a regular sequence in ℂ[x⁴, x³y, xy³, y⁴] (MathOverflow 333323)
-- Upstream: formal-conjectures statements/mo-333323.lean (declaration OMA.S_mo_333323.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- g = (x³y)² = x⁶y²: y⁴ g = x⁴ (xy³)², but g = x⁴ h forces h = x²y² ∉ R. Every element of R
-- is supported on exponents m with 4 ∣ m₀ + m₁ and m ≠ (2, 2): this set is closed under
-- addition, so these polynomials form a subalgebra containing the generators.

namespace OMA.P333323

open OMA.S_mo_333323 MvPolynomial

def N : AddSubmonoid (Fin 2 →₀ ℕ) where
  carrier := {m | 4 ∣ m 0 + m 1 ∧ ¬ (m 0 = 2 ∧ m 1 = 2)}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_setOf_eq, Finsupp.coe_add, Pi.add_apply] at *
    omega

noncomputable def S : Subalgebra ℂ (MvPolynomial (Fin 2) ℂ) where
  carrier := {p | ∀ m ∈ p.support, m ∈ N}
  mul_mem' := by
    classical
    intro p q hp hq m hm
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul p q hm)
    exact N.add_mem (hp a ha) (hq b hb)
  add_mem' := by
    classical
    intro p q hp hq m hm
    rcases Finset.mem_union.1 (support_add hm) with h | h
    · exact hp m h
    · exact hq m h
  algebraMap_mem' := by
    intro c m hm
    rw [MvPolynomial.algebraMap_eq, mem_support_iff, coeff_C] at hm
    split_ifs at hm with h
    · rw [← h]; exact N.zero_mem
    · exact absurd rfl hm

theorem mono_mem (s : Fin 2 →₀ ℕ) (hs : s ∈ N) : monomial s (1 : ℂ) ∈ S := by
  classical
  intro m hm
  rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm
  rw [hm]; exact hs

theorem R_le : R ≤ S := by
  rw [R, Algebra.adjoin_le_iff]
  intro p hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · rw [X_pow_eq_monomial]
    apply mono_mem
    simp [N]
  · rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    apply mono_mem
    simp [N, Finsupp.single_apply]
  · rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    apply mono_mem
    simp [N, Finsupp.single_apply]
  · rw [X_pow_eq_monomial]
    apply mono_mem
    simp [N]

theorem not_mem : (X 0 ^ 2 * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) ∉ R := by
  classical
  intro h
  have h2 := R_le h
  have e : (X 0 ^ 2 * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) =
      monomial (Finsupp.single 0 2 + Finsupp.single 1 2) 1 := by
    rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
  rw [e] at h2
  have := h2 (Finsupp.single 0 2 + Finsupp.single 1 2) (by
    rw [support_monomial, if_neg one_ne_zero]; exact Finset.mem_singleton_self _)
  simp [N, Finsupp.single_apply] at this

theorem gen_mem {p : MvPolynomial (Fin 2) ℂ}
    (hp : p ∈ ({X 0 ^ 4, X 0 ^ 3 * X 1, X 0 * X 1 ^ 3, X 1 ^ 4} : Set _)) : p ∈ R :=
  Algebra.subset_adjoin hp

end OMA.P333323

open OMA.S_mo_333323 OMA.P333323 MvPolynomial in
theorem OMA.solution : type_of% @OMA.S_mo_333323.main := by
  have h31 : (X 0 ^ 3 * X 1 : MvPolynomial (Fin 2) ℂ) ∈ R := gen_mem (by simp)
  have h13 : (X 0 * X 1 ^ 3 : MvPolynomial (Fin 2) ℂ) ∈ R := gen_mem (by simp)
  refine ⟨(X 0 ^ 3 * X 1) ^ 2, R.pow_mem h31 2, ?_, ⟨(X 0 * X 1 ^ 3) ^ 2, R.pow_mem h13 2, by ring⟩⟩
  rintro ⟨h, hh, he⟩
  have hx : (X 0 ^ 4 : MvPolynomial (Fin 2) ℂ) ≠ 0 := pow_ne_zero _ (X_ne_zero _)
  have e2 : h = X 0 ^ 2 * X 1 ^ 2 := by
    apply mul_left_cancel₀ hx
    rw [← he]; ring
  exact not_mem (e2 ▸ hh)
