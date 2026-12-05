import OMAStatements.S_mo_333323
open OMA.S_mo_333323
open MvPolynomial
namespace OMAAux_S_mo_333323
-- qualify: R
open MvPolynomial
theorem main_aux :
    ∃ g ∈ OMA.S_mo_333323.R, (¬ ∃ h ∈ OMA.S_mo_333323.R, g = X 0 ^ 4 * h) ∧ ∃ h ∈ OMA.S_mo_333323.R, X 1 ^ 4 * g = X 0 ^ 4 * h  := by
  have g1 : (X 0 ^ 3 * X 1 : MvPolynomial (Fin 2) ℂ) ∈ OMA.S_mo_333323.R := Algebra.subset_adjoin (by simp)
  have g2 : (X 0 * X 1 ^ 3 : MvPolynomial (Fin 2) ℂ) ∈ OMA.S_mo_333323.R := Algebra.subset_adjoin (by simp)
  refine ⟨(X 0 ^ 3 * X 1) ^ 2, pow_mem g1 2, ?_, (X 0 * X 1 ^ 3) ^ 2, pow_mem g2 2, by ring⟩
  rintro ⟨h, hR, e⟩
  have e2 : h = X 0 ^ 2 * X 1 ^ 2 := by
    have : (X 0 ^ 4 : MvPolynomial (Fin 2) ℂ) ≠ 0 := pow_ne_zero _ (X_ne_zero 0)
    apply mul_left_cancel₀ this
    rw [← e]
    ring
  let Q : (Fin 2 →₀ ℕ) → Prop := fun d => ∃ a b c e : ℕ, d 0 = 4 * a + 3 * b + c ∧ d 1 = b + 3 * c + 4 * e
  have Q0 : Q 0 := ⟨0, 0, 0, 0, by simp, by simp⟩
  have Qadd : ∀ x y, Q x → Q y → Q (x + y) := by
    rintro x y ⟨a, b, c, d, h1, h2⟩ ⟨a', b', c', d', h3, h4⟩
    exact ⟨a + a', b + b', c + c', d + d', by rw [Finsupp.add_apply]; omega, by rw [Finsupp.add_apply]; omega⟩
  have all : ∀ p ∈ OMA.S_mo_333323.R, ∀ d ∈ p.support, Q d := by
    classical
    intro p hp
    induction hp using Algebra.adjoin_induction with
    | mem x hx =>
      intro d hd
      have mono : ∀ i j : ℕ, (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) ℂ) =
          monomial (Finsupp.single 0 i + Finsupp.single 1 j) 1 := by
        intro i j
        rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
      have key : ∀ i j : ℕ, d ∈ (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) ℂ).support → d 0 = i ∧ d 1 = j := by
        intro i j h
        rw [mono] at h
        have := Finset.mem_singleton.mp (support_monomial_subset h)
        subst this
        simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · have := key 4 0 (by simpa using hd)
        exact ⟨1, 0, 0, 0, by omega, by omega⟩
      · have := key 3 1 (by simpa using hd)
        exact ⟨0, 1, 0, 0, by omega, by omega⟩
      · have := key 1 3 (by simpa using hd)
        exact ⟨0, 0, 1, 0, by omega, by omega⟩
      · have := key 0 4 (by simpa using hd)
        exact ⟨0, 0, 0, 1, by omega, by omega⟩
    | algebraMap r =>
      intro d hd
      rw [algebraMap_eq, C_apply] at hd
      have := Finset.mem_singleton.mp (support_monomial_subset hd)
      subst this
      exact Q0
    | add x y _ _ hx hy =>
      intro d hd
      rcases Finset.mem_union.mp (support_add hd) with h | h
      · exact hx d h
      · exact hy d h
    | mul x y _ _ hx hy =>
      intro d hd
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp (support_mul x y hd)
      exact Qadd _ _ (hx u hu) (hy v hv)
  have mem : (Finsupp.single 0 2 + Finsupp.single 1 2 : Fin 2 →₀ ℕ) ∈ h.support := by
    rw [e2, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul, mem_support_iff, coeff_monomial, if_pos rfl]
    exact one_ne_zero
  obtain ⟨a, b, c, d, h1, h2⟩ := all h hR _ mem
  rw [show (Finsupp.single 0 2 + Finsupp.single 1 2 : Fin 2 →₀ ℕ) 0 = 2 by simp] at h1
  rw [show (Finsupp.single 0 2 + Finsupp.single 1 2 : Fin 2 →₀ ℕ) 1 = 2 by simp] at h2
  have c0 : c = 0 := by omega
  have b0 : b = 0 := by omega
  omega
end OMAAux_S_mo_333323

theorem OMA.solution : type_of% @OMA.S_mo_333323.main := by exact @OMAAux_S_mo_333323.main_aux
