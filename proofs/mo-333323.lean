import OMAStatements.S_mo_333323

namespace OMA.P_mo_333323

open OMA.S_mo_333323
open MvPolynomial

theorem solution : type_of% @OMA.S_mo_333323.main := by
  let g : MvPolynomial (Fin 2) ℂ := (X 0 ^ 3 * X 1) ^ 2
  let h : MvPolynomial (Fin 2) ℂ := (X 0 * X 1 ^ 3) ^ 2
  have hgR : g ∈ R := by
    refine Subalgebra.pow_mem R ?_ 2
    exact Algebra.subset_adjoin (by simp)
  have hhR : h ∈ R := by
    refine Subalgebra.pow_mem R ?_ 2
    exact Algebra.subset_adjoin (by simp)
  refine ⟨g, hgR, ?_, h, hhR, by dsimp [g, h]; ring⟩
  rintro ⟨h', hh'R, hgh'⟩
  have hval : h' = X 0 ^ 2 * X 1 ^ 2 := by
    have hmul : X 0 ^ 4 * h' = X 0 ^ 4 * (X 0 ^ 2 * X 1 ^ 2) := by
      rw [← hgh']; dsimp [g]; ring
    exact mul_left_cancel₀ (pow_ne_zero 4 (MvPolynomial.X_ne_zero (0 : Fin 2))) hmul
  rw [hval] at hh'R
  let m22 : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 2
  have hinv : ∀ p ∈ R, ∀ m ∈ p.support,
      (m 0 + m 1 = 0) ∨ (4 ≤ m 0 + m 1 ∧ m ≠ m22) := by
    intro p hp
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hp
    · intro q hq m hm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · have hmon : (X 0 ^ 4 : MvPolynomial (Fin 2) ℂ) = monomial (Finsupp.single 0 4) 1 := by
          rw [X_pow_eq_monomial]
        rw [hmon, support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm
        subst hm
        right
        refine ⟨by simp, fun h => ?_⟩
        have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h
        simp [m22] at this
      · have hmon : (X 0 ^ 3 * X 1 : MvPolynomial (Fin 2) ℂ) =
            monomial (Finsupp.single 0 3 + Finsupp.single 1 1) 1 := by
          rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
        rw [hmon, support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm
        subst hm
        right
        refine ⟨by simp, fun h => ?_⟩
        have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h
        simp [m22] at this
      · have hmon : (X 0 * X 1 ^ 3 : MvPolynomial (Fin 2) ℂ) =
            monomial (Finsupp.single 0 1 + Finsupp.single 1 3) 1 := by
          rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
        rw [hmon, support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm
        subst hm
        right
        refine ⟨by simp, fun h => ?_⟩
        have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h
        simp [m22] at this
      · have hmon : (X 1 ^ 4 : MvPolynomial (Fin 2) ℂ) = monomial (Finsupp.single 1 4) 1 := by
          rw [X_pow_eq_monomial]
        rw [hmon, support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hm
        subst hm
        right
        refine ⟨by simp, fun h => ?_⟩
        have := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h
        simp [m22] at this
    · intro c m hm
      change m ∈ (monomial (0 : Fin 2 →₀ ℕ) c).support at hm
      by_cases hc : c = 0
      · simp [hc] at hm
      · rw [support_monomial, if_neg hc, Finset.mem_singleton] at hm
        subst hm
        left; simp
    · intro p q _ _ ihp ihq m hm
      rcases Finset.mem_union.mp (support_add hm) with hp' | hq'
      · exact ihp m hp'
      · exact ihq m hq'
    · intro p q _ _ ihp ihq m hm
      obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul p q hm)
      have h1 := ihp m₁ hm₁
      have h2 := ihq m₂ hm₂
      have hm0 : (m₁ + m₂) 0 = m₁ 0 + m₂ 0 := rfl
      have hm1 : (m₁ + m₂) 1 = m₁ 1 + m₂ 1 := rfl
      rcases h1 with h10 | ⟨h1ge, h1ne⟩
      · have hm1_zero : m₁ = 0 := by
          ext i; fin_cases i <;> simp <;> omega
        subst hm1_zero
        simpa using h2
      · rcases h2 with h20 | ⟨h2ge, _⟩
        · have hm2_zero : m₂ = 0 := by
            ext i; fin_cases i <;> simp <;> omega
          subst hm2_zero
          simpa using Or.inr ⟨h1ge, h1ne⟩
        · right
          refine ⟨by omega, fun h => ?_⟩
          have h0 := congr_arg (fun f : Fin 2 →₀ ℕ => f 0) h
          have h1' := congr_arg (fun f : Fin 2 →₀ ℕ => f 1) h
          simp [m22] at h0 h1'
          omega
  have hm22_mem : m22 ∈ (X 0 ^ 2 * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ).support := by
    have hmon : (X 0 ^ 2 * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) = monomial m22 1 := by
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
    rw [hmon, support_monomial, if_neg one_ne_zero]
    exact Finset.mem_singleton_self m22
  rcases hinv _ hh'R m22 hm22_mem with h0 | ⟨_, hne⟩
  · simp [m22] at h0
  · exact hne rfl

end OMA.P_mo_333323

theorem OMA.solution : type_of% @OMA.S_mo_333323.main :=
  OMA.P_mo_333323.solution
