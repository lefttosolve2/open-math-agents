import OMAStatements.S_mo_503992
import Mathlib

open MvPolynomial OMA.S_mo_503992

private noncomputable def f : Bivariate := X 1 ^ 2 - 1
private noncomputable def r : Fin 2 → Series := ![1, -1]

private theorem deg_f : weightedTotalDegree' (![2, 1] : Fin 2 → ℕ) f ≤ 2 := by
  classical
  unfold weightedTotalDegree'
  apply Finset.sup_le
  intro d hd
  have h : d ∈ (X (1 : Fin 2) ^ 2 : Bivariate).support ∪ (1 : Bivariate).support :=
    MvPolynomial.support_sub (Fin 2) (X 1 ^ 2 : Bivariate) 1 hd
  rcases Finset.mem_union.mp h with h | h
  · rw [X_pow_eq_monomial, support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at h
    subst d
    norm_num [Finsupp.weight, Finsupp.linearCombination]
  · have hd0 : d = 0 := by simpa using h
    subst d
    simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503992.main) := by
  classical
  intro h
  obtain ⟨p, q, he, hdeg⟩ := h 1 2 f 1 r (by decide) one_ne_zero
    (by simp [f, r, atInfinity, Fin.prod_univ_two]; ring)
    (by
      intro i j hj
      have hn : j ≠ 0 := by omega
      fin_cases i <;> simp [r, HahnSeries.coeff_one, hn])
    (by
      intro i
      have huniv : {k : Fin 2 | ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
          (r i).coeff (-(j : ℤ)) = (r k).coeff (-(j : ℤ))} = Set.univ := by
        ext k
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        intro j hj _
        have hn : -(j : ℤ) ≠ 0 := by omega
        fin_cases i <;> fin_cases k <;> simp [r, HahnSeries.coeff_one, hn]
      rw [huniv, Set.ncard_univ]
      simp [Nat.card_eq_fintype_card])
  have hq : q = 0 := by
    by_contra hne
    have hh := hdeg.trans deg_f
    rw [weightedTotalDegree_coe _ _ hne] at hh
    change (↑(weightedTotalDegree (![2, 1] : Fin 2 → ℕ) q) : WithBot ℕ) +
      ↑(4 : ℕ) ≤ ↑(2 : ℕ) at hh
    have hn : weightedTotalDegree (![2, 1] : Fin 2 → ℕ) q + 4 ≤ 2 :=
      WithBot.coe_le_coe.mp (show (↑(weightedTotalDegree (![2, 1] : Fin 2 → ℕ) q + 4) :
        WithBot ℕ) ≤ ↑(2 : ℕ) from hh)
    omega
  let E : Bivariate →ₐ[ℂ] Polynomial ℂ := MvPolynomial.aeval ![0, Polynomial.X]
  have hp : (Polynomial.X ^ 2 - 1 : Polynomial ℂ) = (E p) ^ 2 := by
    simpa [E, f, hq] using congrArg E he
  have hz : (E p).eval 1 = 0 := by
    have hh := congrArg (Polynomial.eval 1) hp
    simp at hh
    exact (pow_eq_zero_iff two_ne_zero).mp hh.symm
  have hh := congrArg (fun s : Polynomial ℂ => s.derivative.eval 1) hp
  norm_num [Polynomial.derivative_pow, hz] at hh
