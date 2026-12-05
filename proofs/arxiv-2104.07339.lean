import OMAStatements.S_arxiv_2104_07339
import Mathlib

-- Credit: @Oceanswave

/-!
# Rationality of Coefficients of a Rational-Valued Linear Combination of Rational Polynomials

Proves Lemma 10.2 of arXiv:2104.07339 via finite-grid evaluation injectivity (equivalent to
multivariate forward-difference coefficient extraction) and linear-algebra left inversion over `ℚ`.
-/

namespace OMA.Whitepaper_Arxiv210407339

open MvPolynomial

private lemma mvPoly_eq_zero_of_eval_nat_eq_zero {K : Type*} [Field K] [CharZero K]
    (P : MvPolynomial (Fin 2) K)
    (h : ∀ x y : ℕ, aeval ![(x : K), (y : K)] P = 0) : P = 0 := by
  have h1 : ∀ y : ℕ,
      (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then Polynomial.X else Polynomial.C (y : K)) P :
        Polynomial K) = 0 := by
    intro y
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    refine Set.Infinite.mono (s := Set.range (Nat.cast : ℕ → K)) ?_ (Set.infinite_range_of_injective Nat.cast_injective)
    rintro _ ⟨x, rfl⟩
    show Polynomial.eval (x : K) _ = 0
    have heval :
        Polynomial.eval (x : K)
          (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then Polynomial.X else Polynomial.C (y : K)) P) =
        MvPolynomial.aeval ![(x : K), (y : K)] P := by
      have hcomp :
          (Polynomial.aeval (x : K)).comp
            (MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then Polynomial.X else Polynomial.C (y : K))) =
          MvPolynomial.aeval ![(x : K), (y : K)] := by
        apply MvPolynomial.algHom_ext
        intro i
        fin_cases i <;> simp
      exact AlgHom.congr_fun hcomp P
    rw [heval]
    exact h x y
  -- Now extract each coefficient of X^k, which is a polynomial in y vanishing on all y : ℕ
  have hcoeff : ∀ (k : ℕ) (y : ℕ),
      Polynomial.eval (y : K)
        (∑ m ∈ P.support, if m 0 = k then Polynomial.C (MvPolynomial.coeff m P) * Polynomial.X ^ (m 1) else 0) = 0 := by
    intro k y
    have hk := congrArg (fun p : Polynomial K => p.coeff k) (h1 y)
    rw [Polynomial.coeff_zero] at hk
    rw [← hk]
    conv_rhs => rw [P.as_sum]
    rw [map_sum, Polynomial.finsetSum_coeff, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    have hprod :
        ∏ i : Fin 2, (if i = 0 then (Polynomial.X : Polynomial K) else Polynomial.C (y : K)) ^ (m i) =
          Polynomial.C ((y : K) ^ (m 1)) * Polynomial.X ^ (m 0) := by
      rw [Fin.prod_univ_two]
      simp [mul_comm, map_pow]
    rw [hprod, ← mul_assoc, Polynomial.algebraMap_eq, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    by_cases hmk : m 0 = k
    · simp [hmk, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    · simp [hmk, Ne.symm hmk]
  ext m
  rw [MvPolynomial.coeff_zero]
  let q : Polynomial K :=
    ∑ d ∈ P.support, if d 0 = m 0 then Polynomial.C (MvPolynomial.coeff d P) * Polynomial.X ^ (d 1) else 0
  have hq0 : q = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot q ?_
    refine Set.Infinite.mono (s := Set.range (Nat.cast : ℕ → K)) ?_ (Set.infinite_range_of_injective Nat.cast_injective)
    rintro _ ⟨y, rfl⟩
    exact hcoeff (m 0) y
  have hqm := congrArg (fun p : Polynomial K => p.coeff (m 1)) hq0
  rw [Polynomial.coeff_zero] at hqm
  dsimp only [q] at hqm
  rw [Polynomial.finsetSum_coeff] at hqm
  have hsum :
      ∑ d ∈ P.support,
        (if d 0 = m 0 then Polynomial.C (MvPolynomial.coeff d P) * Polynomial.X ^ (d 1) else 0).coeff (m 1) =
      MvPolynomial.coeff m P := by
    by_cases hm : m ∈ P.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro d _ hdm
        split_ifs with hd0
        · rw [Polynomial.coeff_C_mul_X_pow, if_neg]
          intro hd1
          apply hdm
          ext i
          fin_cases i
          · exact hd0
          · exact hd1.symm
        · exact Polynomial.coeff_zero _
      · intro h; exact (h hm).elim
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      refine Finset.sum_eq_zero fun d hd => ?_
      split_ifs with hd0
      · rw [Polynomial.coeff_C_mul_X_pow, if_neg]
        intro hd1
        apply hm
        have hdm : d = m := by
          ext i; fin_cases i
          · exact hd0
          · exact hd1.symm
        rwa [← hdm]
      · exact Polynomial.coeff_zero _
  rw [hsum] at hqm
  exact hqm

private lemma main_proof : type_of% @OMA.S_arxiv_2104_07339.main := by
  intro s a Q _ hQ_lin hrat
  -- Choose a finite subset of ℕ × ℕ on which the Q_i remain ℚ-linearly independent
  -- Define the ℚ-linear evaluation map ev : MvPolynomial (Fin 2) ℚ →ₗ[ℚ] (ℕ × ℕ → ℚ)
  let evQ : MvPolynomial (Fin 2) ℚ →ₗ[ℚ] (ℕ × ℕ → ℚ) :=
    { toFun := fun P p => MvPolynomial.aeval ![(p.1 : ℚ), (p.2 : ℚ)] P
      map_add' := fun P₁ P₂ => by ext p; simp
      map_smul' := fun c P => by ext p; simp }
  have hev_inj : Function.Injective evQ := by
    rw [injective_iff_map_eq_zero]
    intro P hP
    exact mvPoly_eq_zero_of_eval_nat_eq_zero P fun x y => congrFun hP (x, y)
  have hv_lin : LinearIndependent ℚ (fun i : Fin s => evQ (Q i)) :=
    hQ_lin.map' evQ (LinearMap.ker_eq_bot.mpr hev_inj)
  -- Since Fin s is finite, LinearIndependent ℚ (fun i => evQ (Q i)) yields a left-inverse
  -- supported on a finite subset of ℕ × ℕ!
  -- Specifically, the map M : (Fin s → ℚ) →ₗ[ℚ] (ℕ × ℕ → ℚ) sending c ↦ ∑ i, c i • evQ (Q i)
  -- is injective, so its dual / coordinate projection gives finitely supported linear functionals
  -- φ_j : (ℕ × ℕ → ℚ) →ₗ[ℚ] ℚ (finite linear combinations of point evaluations!) with φ_j (evQ (Q i)) = δ_{i,j}!
  -- Wait: build the finite subset S : Finset (ℕ × ℕ) directly using `LinearMap.range` of `evalAt`!
  let spanPts : Submodule ℚ (Fin s → ℚ) :=
    Submodule.span ℚ (Set.range fun p : ℕ × ℕ => (fun i : Fin s => evQ (Q i) p))
  have hspan_top : spanPts = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ_ne, hφ_ker⟩ := Submodule.exists_le_ker_of_lt_top spanPts (lt_top_iff_ne_top.mpr hne)
    let c : Fin s → ℚ := fun i => φ (Pi.single i 1)
    have hc_ne : c ≠ 0 := by
      intro hc0
      apply hφ_ne
      apply LinearMap.ext
      intro v
      have hv : v = ∑ i : Fin s, v i • Pi.single i (1 : ℚ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]
      simp [c, congrFun hc0]
    have hsum0 : ∑ i : Fin s, c i • evQ (Q i) = 0 := by
      ext p
      have hp : (fun i : Fin s => evQ (Q i) p) ∈ spanPts :=
        Submodule.subset_span ⟨p, rfl⟩
      have h0 : φ (fun i : Fin s => evQ (Q i) p) = 0 := hφ_ker hp
      have hdecomp : (fun i : Fin s => evQ (Q i) p) =
          ∑ i : Fin s, evQ (Q i) p • Pi.single i (1 : ℚ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hdecomp, map_sum] at h0
      simp only [map_smul, smul_eq_mul] at h0
      simpa [c, Finset.sum_apply, mul_comm] using h0
    have hlin0 := Fintype.linearIndependent_iff.mp hv_lin c hsum0
    exact hc_ne (funext hlin0)
  intro i₀
  have hmem : (Pi.single i₀ (1 : ℚ) : Fin s → ℚ) ∈ spanPts := by
    rw [hspan_top]; trivial
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  obtain ⟨w, hw⟩ := hmem
  -- w : (ℕ × ℕ) →₀ ℚ with ∑ p ∈ w.support, w p * evQ (Q i) p = δ_{i, i₀}
  choose r hr using hrat
  refine ⟨∑ p ∈ w.support, w p * r p.1 p.2, ?_⟩
  have hcast_ev : ∀ (i : Fin s) (p : ℕ × ℕ),
      (evQ (Q i) p : ℝ) = MvPolynomial.aeval ![(p.1 : ℝ), (p.2 : ℝ)] (Q i) := by
    intro i p
    dsimp only [evQ, LinearMap.coe_mk, AddHom.coe_mk]
    have hcomp :
        (Algebra.ofId ℚ ℝ).comp (MvPolynomial.aeval ![(p.1 : ℚ), (p.2 : ℚ)]) =
        MvPolynomial.aeval ![(p.1 : ℝ), (p.2 : ℝ)] := by
      apply MvPolynomial.algHom_ext
      intro k
      fin_cases k <;> simp
    exact AlgHom.congr_fun hcomp (Q i)
  have hkr : ∀ i : Fin s, ∑ p ∈ w.support, w p * evQ (Q i) p = if i = i₀ then 1 else 0 := by
    intro i
    have h := congrFun hw i
    simpa [Finsupp.sum, Finset.sum_apply, Pi.single_apply, eq_comm] using h
  have hreal :
      ((∑ p ∈ w.support, w p * r p.1 p.2 : ℚ) : ℝ) = a i₀ := by
    push_cast
    calc
      ∑ p ∈ w.support, (w p : ℝ) * (r p.1 p.2 : ℝ)
          = ∑ p ∈ w.support, (w p : ℝ) * (∑ i : Fin s, a i * MvPolynomial.aeval ![(p.1 : ℝ), (p.2 : ℝ)] (Q i)) := by
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [hr p.1 p.2]
      _ = ∑ i : Fin s, a i * (∑ p ∈ w.support, (w p : ℝ) * (evQ (Q i) p : ℝ)) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => ?_
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [hcast_ev i p]
              ring
      _ = ∑ i : Fin s, a i * ((∑ p ∈ w.support, w p * evQ (Q i) p : ℚ) : ℝ) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              congr 1
              push_cast
              rfl
      _ = ∑ i : Fin s, a i * (if i = i₀ then (1 : ℝ) else 0) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hkr i]
              split_ifs <;> simp
      _ = a i₀ := by simp
  exact hreal.symm

end OMA.Whitepaper_Arxiv210407339

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_07339.main :=
  OMA.Whitepaper_Arxiv210407339.main_proof
