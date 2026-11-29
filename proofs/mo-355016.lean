import OMAStatements.S_mo_355016

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_mo_355016

open MvPolynomial Polynomial

private lemma isSumSq_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) {x : R}
    (hx : IsSumSq x) : IsSumSq (f x) := by
  induction hx with
  | zero => simpa using IsSumSq.zero
  | sq_add p hq ih =>
    rw [map_add, map_mul]
    exact IsSumSq.sq_add (f p) ih

private lemma isSumSq_eval_zero_deriv {s : Polynomial ℝ} (hs : IsSumSq s)
    (h0 : s.eval 1 = 0) : s.derivative.eval 1 = 0 := by
  induction hs with
  | zero => simp
  | sq_add p hq ih =>
    rename_i q
    have hsum : (p.eval 1) ^ 2 + q.eval 1 = 0 := by
      simpa [Polynomial.eval_add, Polynomial.eval_mul, sq] using h0
    have hq_nonneg : 0 ≤ q.eval 1 := (isSumSq_map (Polynomial.evalRingHom 1) hq).nonneg
    have hp_sq : (p.eval 1) ^ 2 = 0 := by nlinarith [sq_nonneg (p.eval 1)]
    have hp0 : p.eval 1 = 0 := by nlinarith [sq_nonneg (p.eval 1)]
    have hq0 : q.eval 1 = 0 := by linarith
    have hdq : q.derivative.eval 1 = 0 := ih hq0
    simp [Polynomial.derivative_add, Polynomial.derivative_mul, hp0, hdq]

theorem solution_proof :
    ¬ ∀ (n m : ℕ) (g : Fin m → MvPolynomial (Fin n) ℝ),
      IsCompact (basicSet g) →
      ∀ f : MvPolynomial (Fin n) ℝ, (∀ x ∈ basicSet g, 0 ≤ MvPolynomial.eval x f) →
        f ∈ preordering g := by
  intro hall
  let g : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ => (1 - MvPolynomial.X 0 ^ 2) ^ 3
  let f : MvPolynomial (Fin 1) ℝ := 1 - MvPolynomial.X 0 ^ 2
  have hbasic : basicSet g = Set.pi Set.univ (fun _ : Fin 1 => Set.Icc (-1 : ℝ) 1) := by
    ext x
    simp only [basicSet, g, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, forall_const,
      Set.mem_Icc, map_pow, map_sub, map_one, MvPolynomial.eval_X, Fin.forall_fin_one]
    constructor
    · intro h
      have h1 : 0 ≤ 1 - x 0 ^ 2 := by
        by_contra hneg
        push_neg at hneg
        have : (1 - x 0 ^ 2) ^ 3 < 0 := Odd.pow_neg (by decide) hneg
        linarith
      constructor <;> nlinarith
    · intro ⟨h1, h2⟩
      have : 0 ≤ 1 - x 0 ^ 2 := by nlinarith
      positivity
  have hcomp : IsCompact (basicSet g) := by
    rw [hbasic]
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  have hf_nonneg : ∀ x ∈ basicSet g, 0 ≤ MvPolynomial.eval x f := by
    intro x hx
    rw [hbasic] at hx
    have hx0 := hx 0 (Set.mem_univ 0)
    simp only [Set.mem_Icc] at hx0
    simp only [f, map_sub, map_one, map_pow, MvPolynomial.eval_X]
    nlinarith
  obtain ⟨σ, hσ_sq, hfeq⟩ := hall 1 1 g hcomp f hf_nonneg
  let φ : MvPolynomial (Fin 1) ℝ →+* Polynomial ℝ :=
    MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)
  have hfeq' := congrArg φ hfeq
  have hfin : (Finset.univ : Finset (Finset (Fin 1))) = {∅, {0}} := by decide
  rw [hfin, Finset.sum_pair (by decide : (∅ : Finset (Fin 1)) ≠ {0})] at hfeq'
  simp only [Finset.prod_empty, mul_one, Finset.prod_singleton, map_add, map_mul, map_pow,
    map_sub, map_one, φ, f, g, MvPolynomial.eval₂Hom_X'] at hfeq'
  set s0 : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X) (σ ∅)
  set s1 : Polynomial ℝ := MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X) (σ {0})
  have hs0_sq : IsSumSq s0 := isSumSq_map _ (hσ_sq ∅)
  have hev1 : s0.eval 1 = 0 := by
    have h1 := congrArg (Polynomial.eval (1 : ℝ)) hfeq'
    simp at h1
    linarith
  have hd0 : s0.derivative.eval 1 = 0 := isSumSq_eval_zero_deriv hs0_sq hev1
  have hderiv := congrArg (fun p => p.derivative.eval (1 : ℝ)) hfeq'
  simp [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_pow, hd0] at hderiv

end OMA.S_mo_355016

theorem OMA.solution : type_of% @OMA.S_mo_355016.main :=
  OMA.S_mo_355016.solution_proof
