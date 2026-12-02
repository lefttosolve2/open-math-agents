import OMAStatements.S_wpc_hilbert_13_algebraic

-- Credit: @biondadave
-- Reduction wpc-hilbert-13-algebraic.R1 of Hilbert's Thirteenth Problem (Algebraic Version)

/-!
Generic Septic Non-Rationality over `ℂ(a, b, c)` and Composition-Depth Split

Proves unconditionally:
1. Non-Zero Root (`septic_root_ne_zero`): every root `x : L` of the generic septic
   `x ^ 7 + var 0 * x ^ 3 + var 1 * x ^ 2 + var 2 * x + 1 = 0` satisfies `x ≠ 0`.
2. Generic Septic Non-Rationality (`exists_K_of_mem_adjoin_vars`, `no_poly_septic_solution`,
   `no_mvPoly_septic_solution`, `septic_root_not_mem_adjoin_vars`): no root `x : L` of the generic
   septic lies in `IntermediateField.adjoin ℂ (Set.range var)` (resolving composition depth `n = 0`
   and excluding base-field membership unconditionally):
   - Any element of `IntermediateField.adjoin ℂ (Set.range var)` lies in the image of
     `algebraMap K L` (`K = FractionRing (MvPolynomial (Fin 3) ℂ)`).
   - By injectivity of `algebraMap K L`, the preimage `y : K` is integral over the UFD
     `MvPolynomial (Fin 3) ℂ`, hence (`IsIntegrallyClosed.isIntegral_iff`) comes from a polynomial
     `P : MvPolynomial (Fin 3) ℂ` satisfying `P ^ 7 + X 0 * P ^ 3 + X 1 * P ^ 2 + X 2 * P + 1 = 0`.
   - Specializing `(X 0, X 1, X 2) ↦ (0, 0, Polynomial.X)` yields `q : ℂ[X]` satisfying
     `q ^ 7 + Polynomial.X * q + 1 = 0`, which is impossible by degree comparison (`7 * deg q ≤ deg q + 1`
     forces `deg q = 0`, and evaluating at `0` and `1` gives `1 = 0`).

Splits the remaining nontrivial towers (`1 ≤ n`, with `x ≠ 0` and
`x ∉ IntermediateField.adjoin ℂ (Set.range var)` supplied) by composition depth `n`:
* `H1`: Single `2`-variable algebraic step (`n = 1`: `∃ F₁, TwoVariableStep F₀ F₁ ∧ x ∈ F₁` —
  impossible by classical Tschirnhaus / transcendence-degree and `S₇` Galois obstructions).
* `H2`: Iterated multi-level `2`-variable algebraic compositions (`2 ≤ n` — the open algebraic
  Hilbert Thirteenth Problem).
-/

namespace OMA.R_wpc_hilbert_13_algebraic_R1

open Polynomial OMA.S_wpc_hilbert_13_algebraic

/-- No root of `x ^ 7 + var 0 * x ^ 3 + var 1 * x ^ 2 + var 2 * x + 1 = 0` in `L` is zero. -/
private lemma septic_root_ne_zero {x : L}
    (hx : x ^ 7 + var 0 * x ^ 3 + var 1 * x ^ 2 + var 2 * x + 1 = 0) : x ≠ 0 := by
  intro hx0
  subst hx0
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, zero_add] at hx
  exact one_ne_zero hx

/-- Every element of `IntermediateField.adjoin ℂ (Set.range var)` lies in the range of
`algebraMap K L`. -/
private lemma exists_K_of_mem_adjoin_vars {x : L}
    (hx : x ∈ IntermediateField.adjoin ℂ (Set.range var)) :
    ∃ y : K, algebraMap K L y = x := by
  have hle : IntermediateField.adjoin ℂ (Set.range var) ≤
      (IsScalarTower.toAlgHom ℂ K L).fieldRange := by
    rw [IntermediateField.adjoin_le_iff]
    rintro z ⟨i, rfl⟩
    exact ⟨algebraMap (MvPolynomial (Fin 3) ℂ) K (MvPolynomial.X i), rfl⟩
  exact hle hx

/-- The univariate septic `q ^ 7 + Polynomial.X * q + 1 = 0` has no solution `q : ℂ[X]`. -/
private lemma no_poly_septic_solution (q : ℂ[X]) :
    q ^ 7 + Polynomial.X * q + 1 ≠ 0 := by
  intro hq
  by_cases hq0 : q = 0
  · subst hq0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, zero_add] at hq
    exact one_ne_zero hq
  · have hdeg7 : (q ^ 7).natDegree = 7 * q.natDegree :=
      Polynomial.natDegree_pow' (pow_ne_zero 7 (Polynomial.leadingCoeff_ne_zero.mpr hq0))
    have hq_neg : q ^ 7 = -(Polynomial.X * q + 1) :=
      eq_neg_of_add_eq_zero_left (by rw [add_assoc] at hq; exact hq)
    have hdeg_eq : (q ^ 7).natDegree = (Polynomial.X * q + 1).natDegree := by
      rw [hq_neg, Polynomial.natDegree_neg]
    have hdeg_mul : (Polynomial.X * q).natDegree ≤ 1 + q.natDegree := by
      calc (Polynomial.X * q).natDegree
          ≤ (Polynomial.X : ℂ[X]).natDegree + q.natDegree := Polynomial.natDegree_mul_le
        _ = 1 + q.natDegree := by rw [Polynomial.natDegree_X]
    have hdeg_rhs : (Polynomial.X * q + 1).natDegree ≤ 1 + q.natDegree := by
      calc (Polynomial.X * q + 1).natDegree
          ≤ max (Polynomial.X * q).natDegree (1 : ℂ[X]).natDegree :=
            Polynomial.natDegree_add_le _ _
        _ ≤ 1 + q.natDegree := by
            rw [Polynomial.natDegree_one]
            omega
    have hdeg0 : q.natDegree = 0 := by omega
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
    have hev0 : Polynomial.eval 0 (q ^ 7 + Polynomial.X * q + 1) = 0 := by
      rw [hq, Polynomial.eval_zero]
    have hev1 : Polynomial.eval 1 (q ^ 7 + Polynomial.X * q + 1) = 0 := by
      rw [hq, Polynomial.eval_zero]
    rw [hqC] at hev0 hev1
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, zero_mul, add_zero,
      one_mul] at hev0 hev1
    have hc0 : q.coeff 0 = 0 := by linear_combination hev1 - hev0
    rw [hc0] at hev0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hev0
    exact one_ne_zero hev0

/-- The generic septic has no polynomial root `P` in `MvPolynomial (Fin 3) ℂ`. -/
private lemma no_mvPoly_septic_solution (P : MvPolynomial (Fin 3) ℂ) :
    P ^ 7 + MvPolynomial.X 0 * P ^ 3 + MvPolynomial.X 1 * P ^ 2 +
      MvPolynomial.X 2 * P + 1 ≠ 0 := by
  intro hP
  let φ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] ℂ[X] :=
    MvPolynomial.aeval (fun i : Fin 3 => if i = 2 then (Polynomial.X : ℂ[X]) else 0)
  have hφ : φ (P ^ 7 + MvPolynomial.X 0 * P ^ 3 + MvPolynomial.X 1 * P ^ 2 +
      MvPolynomial.X 2 * P + 1) = 0 := by
    rw [hP, map_zero]
  simp only [φ, map_add, map_mul, map_pow, map_one, MvPolynomial.aeval_X] at hφ
  have h02 : ((0 : Fin 3) = 2) = False := by decide
  have h12 : ((1 : Fin 3) = 2) = False := by decide
  simp only [h02, h12, ↓reduceIte, zero_mul, add_zero] at hφ
  exact no_poly_septic_solution (φ P) hφ

/-- No root of `x ^ 7 + var 0 * x ^ 3 + var 1 * x ^ 2 + var 2 * x + 1 = 0` in `L` belongs to the
rational coefficient field `IntermediateField.adjoin ℂ (Set.range var)`. -/
private lemma septic_root_not_mem_adjoin_vars {x : L}
    (hx : x ^ 7 + var 0 * x ^ 3 + var 1 * x ^ 2 + var 2 * x + 1 = 0) :
    x ∉ IntermediateField.adjoin ℂ (Set.range var) := by
  intro hx_mem
  obtain ⟨y, hyx⟩ := exists_K_of_mem_adjoin_vars hx_mem
  let a : Fin 3 → K := fun i => algebraMap (MvPolynomial (Fin 3) ℂ) K (MvPolynomial.X i)
  have hy_K : y ^ 7 + a 0 * y ^ 3 + a 1 * y ^ 2 + a 2 * y + 1 = 0 := by
    apply RingHom.injective (algebraMap K L)
    simp only [map_add, map_mul, map_pow, map_one, map_zero, hyx]
    exact hx
  let r : (MvPolynomial (Fin 3) ℂ)[X] :=
    Polynomial.C (MvPolynomial.X 0) * Polynomial.X ^ 3 +
      Polynomial.C (MvPolynomial.X 1) * Polynomial.X ^ 2 +
      Polynomial.C (MvPolynomial.X 2) * Polynomial.X ^ 1 +
      Polynomial.C 1 * Polynomial.X ^ 0
  have hr_deg : r.degree < ((7 : ℕ) : WithBot ℕ) := by
    rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    dsimp only [r]
    rw [Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_add,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X_pow]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    simp only [add_zero]
  have hp_monic : (Polynomial.X ^ 7 + r).Monic := Polynomial.monic_X_pow_add hr_deg
  have hp_eval :
      Polynomial.eval₂ (algebraMap (MvPolynomial (Fin 3) ℂ) K) y (Polynomial.X ^ 7 + r) = 0 := by
    dsimp only [r]
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_one,
      pow_one, pow_zero, map_one, mul_one]
    change y ^ 7 + (a 0 * y ^ 3 + a 1 * y ^ 2 + a 2 * y + 1) = 0
    linear_combination hy_K
  have hy_int : IsIntegral (MvPolynomial (Fin 3) ℂ) y :=
    ⟨Polynomial.X ^ 7 + r, hp_monic, hp_eval⟩
  obtain ⟨P, hPy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hy_int
  have hP_eq :
      P ^ 7 + MvPolynomial.X 0 * P ^ 3 + MvPolynomial.X 1 * P ^ 2 +
        MvPolynomial.X 2 * P + 1 = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin 3) ℂ) K
    simp only [map_add, map_mul, map_pow, map_one, map_zero, hPy]
    exact hy_K
  exact no_mvPoly_septic_solution P hP_eq

/-- Single-step obstruction (`n = 1`): no root of the generic septic is obtained by a single
`2`-variable algebraic extension step over `ℂ(a, b, c)`. -/
def H1 : Prop :=
  ∀ x : L,
    x ^ 7 + var 0 * x ^ 3 + var 1 * x ^ 2 + var 2 * x + 1 = 0 →
    x ≠ 0 →
    x ∉ IntermediateField.adjoin ℂ (Set.range var) →
    ¬ (∃ F₁ : IntermediateField ℂ L,
      TwoVariableStep (IntermediateField.adjoin ℂ (Set.range var)) F₁ ∧ x ∈ F₁)

/-- Multi-step Hilbert Thirteenth Problem (`2 ≤ n`): no root of the generic septic lies in a
tower of `n ≥ 2` successive `2`-variable algebraic extension steps over `ℂ(a, b, c)`. -/
def H2 : Prop :=
  ∀ x : L,
    x ^ 7 + var 0 * x ^ 3 + var 1 * x ^ 2 + var 2 * x + 1 = 0 →
    x ≠ 0 →
    x ∉ IntermediateField.adjoin ℂ (Set.range var) →
    ∀ (n : ℕ), 2 ≤ n →
      ∀ (F : Fin (n + 1) → IntermediateField ℂ L),
        F 0 = IntermediateField.adjoin ℂ (Set.range var) →
        (∀ i : Fin n, TwoVariableStep (F i.castSucc) (F i.succ)) →
        x ∉ F (Fin.last n)

theorem main : H1 → H2 → type_of% @OMA.S_wpc_hilbert_13_algebraic.main := by
  intro h1 h2 x hx hcomp
  have hx0 : x ≠ 0 := septic_root_ne_zero hx
  have hx_not_mem : x ∉ IntermediateField.adjoin ℂ (Set.range var) :=
    septic_root_not_mem_adjoin_vars hx
  rcases hcomp with ⟨n, F, hF0, hstep, hxF⟩
  rcases n with _ | _ | m
  · have hxF0 : x ∈ IntermediateField.adjoin ℂ (Set.range var) := by
      rw [← hF0]
      exact hxF
    exact hx_not_mem hxF0
  · have hstep0 : TwoVariableStep (IntermediateField.adjoin ℂ (Set.range var)) (F 1) := by
      have h0 : TwoVariableStep (F 0) (F 1) := hstep 0
      rwa [hF0] at h0
    exact h1 x hx hx0 hx_not_mem ⟨F 1, hstep0, hxF⟩
  · exact h2 x hx hx0 hx_not_mem (m + 2) (Nat.le_add_left 2 m) F hF0 hstep hxF

end OMA.R_wpc_hilbert_13_algebraic_R1
