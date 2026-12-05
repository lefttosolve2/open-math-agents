import OMAStatements.S_mo_412827
import Mathlib

lemma OMA.aux_tendsto (Q : Polynomial ℝ) (k : ℝ) (hk : 0 < k) :
    Filter.Tendsto (fun t : ℝ => Q.eval t * Real.exp (-(k * t))) Filter.atTop (nhds 0) := by
  have h1 : (fun t : ℝ => Q.eval t * Real.exp (-(k * t))) = fun t =>
      ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * (t ^ i * Real.exp (-(k * t))) := by
    funext t
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1]
  have h0 : (0 : ℝ) = ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i * 0 := by simp
  rw [h0]
  refine tendsto_finsetSum _ fun i _ => ?_
  refine Filter.Tendsto.const_mul _ ?_
  have h2 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (i : ℝ) k hk
  refine h2.congr fun t => ?_
  rw [Real.rpow_natCast, neg_mul]

lemma OMA.key (q : Polynomial (Polynomial ℝ))
    (h : ∀ t : ℝ, Polynomial.eval₂ (Polynomial.evalRingHom t) (Real.exp t) q = 0) : q = 0 := by
  by_contra hq
  have hL : q.coeff q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq
  have h2 : ∀ t : ℝ, (q.coeff q.natDegree).eval t =
      -∑ j ∈ Finset.range q.natDegree,
        (q.coeff j).eval t * Real.exp (-(((q.natDegree : ℝ) - j) * t)) := by
    intro t
    have ht := h t
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ] at ht
    simp only [Polynomial.coe_evalRingHom] at ht
    have e2 : ∀ j ∈ Finset.range q.natDegree,
        (q.coeff j).eval t * Real.exp (-(((q.natDegree : ℝ) - j) * t)) =
        (q.coeff j).eval t * Real.exp t ^ j * Real.exp (-((q.natDegree : ℝ) * t)) := by
      intro j _
      rw [mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 2
      ring
    rw [Finset.sum_congr rfl e2, ← Finset.sum_mul]
    have e3 : Real.exp t ^ q.natDegree * Real.exp (-((q.natDegree : ℝ) * t)) = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      simp
    linear_combination (Real.exp (-((q.natDegree : ℝ) * t))) * ht
      - (q.coeff q.natDegree).eval t * e3
  have h3 : Filter.Tendsto (fun t : ℝ => (q.coeff q.natDegree).eval t) Filter.atTop (nhds 0) := by
    rw [funext h2]
    have h0 : (0 : ℝ) = -∑ j ∈ Finset.range q.natDegree, (0 : ℝ) := by simp
    rw [h0]
    refine Filter.Tendsto.neg (tendsto_finsetSum _ fun j hj => ?_)
    refine OMA.aux_tendsto _ _ ?_
    have : (j : ℝ) < q.natDegree := by exact_mod_cast Finset.mem_range.mp hj
    linarith
  rw [Polynomial.tendsto_nhds_iff] at h3
  exact hL (Polynomial.leadingCoeff_eq_zero.mp h3.1)

theorem OMA.solution : type_of% @OMA.S_mo_412827.main := by
  intro x e hx he
  rw [algebraicIndependent_iff]
  intro p hp
  have h1 : ∀ t : ℝ, MvPolynomial.eval ![t, Real.exp t] p = 0 := by
    intro t
    have h := congrArg ((Pi.evalAlgHom ℝ (fun _ : ℝ => ℝ) t).comp ContMDiffMap.coeFnAlgHom) hp
    rw [MvPolynomial.comp_aeval_apply, map_zero, MvPolynomial.aeval_eq_eval] at h
    rw [← h]
    congr 2
    funext i
    fin_cases i <;> simp [hx, he]
  have h2 : ∀ a b : ℝ, Polynomial.eval₂ (Polynomial.evalRingHom a) b
      (MvPolynomial.aeval (![Polynomial.C Polynomial.X, Polynomial.X] :
        Fin 2 → Polynomial (Polynomial ℝ)) p) =
      MvPolynomial.eval ![a, b] p := by
    intro a b
    have h : (Polynomial.eval₂RingHom (Polynomial.evalRingHom a) b).comp
        (MvPolynomial.aeval (![Polynomial.C Polynomial.X, Polynomial.X] :
          Fin 2 → Polynomial (Polynomial ℝ)) :
          MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial (Polynomial ℝ)).toRingHom =
        MvPolynomial.eval ![a, b] := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; fin_cases i <;> simp
    exact RingHom.congr_fun h p
  have h3 : MvPolynomial.aeval (![Polynomial.C Polynomial.X, Polynomial.X] :
        Fin 2 → Polynomial (Polynomial ℝ)) p = 0 := OMA.key _ fun t => by rw [h2, h1]
  apply MvPolynomial.funext
  intro v
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  rw [hv, ← h2, h3]
  simp
