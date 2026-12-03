import OMAStatements.S_mo_503992
import Mathlib

namespace D8Puiseux
open MvPolynomial
abbrev Bivariate := MvPolynomial (Fin 2) ℂ
abbrev Series := HahnSeries ℤ ℂ
noncomputable def f : Bivariate := X 0 * X 1 ^ 2

theorem f_degree : weightedTotalDegree' (![2, 1] : Fin 2 → ℕ) f = 4 := by
  have h0 := isWeightedHomogeneous_X (R := ℂ) (![2, 1] : Fin 2 → ℕ) (0 : Fin 2)
  have h1 := isWeightedHomogeneous_X (R := ℂ) (![2, 1] : Fin 2 → ℕ) (1 : Fin 2)
  have hh : IsWeightedHomogeneous (![2, 1] : Fin 2 → ℕ) f 4 := by
    simpa [f] using h0.mul (h1.pow 2)
  exact hh.weighted_total_degree (mul_ne_zero (X_ne_zero 0) (pow_ne_zero 2 (X_ne_zero 1)))

theorem constant_of_weight_le (q : Bivariate)
    (hq : weightedTotalDegree' (![2, 1] : Fin 2 → ℕ) q ≤ 0) :
    q = C (q.coeff 0) := by
  classical
  apply totalDegree_eq_zero_iff_eq_C.mp
  rw [totalDegree]
  apply Finset.sup_eq_zero.mpr
  intro d hd
  have hw : (Finsupp.weight (![2, 1] : Fin 2 → ℕ) d : WithBot ℕ) ≤ 0 :=
    (Finset.le_sup hd).trans hq
  have hnat : Finsupp.weight (![2, 1] : Fin 2 → ℕ) d ≤ 0 := WithBot.coe_le_coe.mp hw
  have hd0 : d = 0 := by
    ext i
    have hi : (![2, 1] : Fin 2 → ℕ) i ≠ 0 := by fin_cases i <;> decide
    exact Nat.eq_zero_of_le_zero ((Finsupp.le_weight ![2, 1] hi d).trans hnat)
  simp [hd0]

theorem remainder_constant (q : Bivariate)
    (hq : weightedTotalDegree' (![2, 1] : Fin 2 → ℕ) q + 4 ≤ 4) : q = C (q.coeff 0) := by
  by_cases hzero : q = 0
  · simp [hzero]
  · have hdeg := weightedTotalDegree_coe (![2, 1] : Fin 2 → ℕ) q hzero
    rw [hdeg] at hq
    have hn : weightedTotalDegree (![2, 1] : Fin 2 → ℕ) q + 4 ≤ 4 :=
      WithBot.coe_le_coe.mp hq
    have hn0 : weightedTotalDegree (![2, 1] : Fin 2 → ℕ) q = 0 := by omega
    apply constant_of_weight_le
    rw [hdeg, hn0]
    exact le_rfl

noncomputable def evalYOne : Bivariate →ₐ[ℂ] Polynomial ℂ :=
  MvPolynomial.aeval ![Polynomial.X, 1]

theorem not_square_plus_constant (p : Bivariate) (c : ℂ) : f ≠ p ^ 2 + C c := by
  intro h
  have he : (Polynomial.X : Polynomial ℂ) = (evalYOne p) ^ 2 + Polynomial.C c := by
    simpa [evalYOne, f] using congrArg evalYOne h
  have hs : (evalYOne p) ^ 2 = Polynomial.X - Polynomial.C c :=
    eq_sub_iff_add_eq.mpr he.symm
  have hd := congrArg Polynomial.natDegree hs
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C] at hd
  omega

noncomputable def atInf (m : ℕ) : Bivariate →ₐ[ℂ] Polynomial Series :=
  MvPolynomial.aeval ![Polynomial.C (HahnSeries.single (-(m : ℤ)) (1 : ℂ)), Polynomial.X]
noncomputable def a : Series := HahnSeries.single (-1) (1 : ℂ)
noncomputable def roots : Fin 2 → Series := fun _ => 0

theorem a_ne_zero : a ≠ 0 := by
  intro h
  have hh := congrArg (fun s : Series => s.coeff (-1)) h
  simpa [a] using hh

theorem factorization : atInf 1 f = Polynomial.C a *
    ∏ i : Fin 2, (Polynomial.X - Polynomial.C (roots i)) := by
  simp [atInf, f, a, roots, Fin.prod_univ_two] <;> ring

theorem roots_vanish : ∀ i (j : ℤ), j < -(2 : ℤ) → (roots i).coeff j = 0 := by
  intros
  simp [roots]

theorem roots_even : ∀ i, Even (Set.ncard {k : Fin 2 | ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
    (roots i).coeff (-(j : ℤ)) = (roots k).coeff (-(j : ℤ))}) := by
  intro i
  simp [roots, Set.ncard_univ]

theorem obstruction : ¬ ∃ p q : Bivariate, f = p ^ 2 + q ∧
    weightedTotalDegree' (![2, 1] : Fin 2 → ℕ) q +
      (max (2 * 1) (2 * 2) : ℕ) ≤ weightedTotalDegree' (![2, 1] : Fin 2 → ℕ) f := by
  rintro ⟨p, q, he, hq⟩
  rw [f_degree] at hq
  norm_num at hq
  have hc := remainder_constant q hq
  rw [hc] at he
  exact not_square_plus_constant p _ he

end D8Puiseux

/-- The variable leading coefficient in x*y^2 defeats the proposed square approximation. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503992.main) := by
  intro h
  apply D8Puiseux.obstruction
  exact h 1 2 D8Puiseux.f D8Puiseux.a D8Puiseux.roots (by decide)
    D8Puiseux.a_ne_zero D8Puiseux.factorization D8Puiseux.roots_vanish D8Puiseux.roots_even
