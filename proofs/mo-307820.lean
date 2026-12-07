import OMAStatements.S_mo_307820

namespace OMA_mo_307820

open Polynomial OMA.S_mo_307820

private lemma objective_eq_re_eval (P : ℂ[X]) (z : ℂ) :
    objective P z = ((weightedPolynomial P).eval z).re := by
  unfold objective weightedPolynomial
  congr 1
  have hsum :
      (((rootMultiset P).map fun w => C (w / (w - 1) ^ 2) * P.comp (C w * X)).sum).eval z =
        (((rootMultiset P).map fun w => C (w / (w - 1) ^ 2) * P.comp (C w * X)).map
          (Polynomial.evalRingHom z)).sum :=
    map_multiset_sum (Polynomial.evalRingHom z) _
  rw [hsum, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun w _ => ?_
  simp only [Function.comp_apply, Polynomial.coe_evalRingHom, eval_mul, eval_C, eval_comp, eval_X]
  rw [mul_comm w z]
  ring

private lemma star_eq_inv_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z = z⁻¹ := by
  have hmul : z * star z = 1 := by
    change z * starRingEnd ℂ z = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hne : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz
    norm_num at hz
  exact mul_left_cancel₀ hne (hmul.trans (mul_inv_cancel₀ hne).symm)

private lemma criticalPolynomial_eval_of_norm_eq_one (Q : ℂ[X]) {z : ℂ} (hz : ‖z‖ = 1) :
    (criticalPolynomial Q).eval z =
      z ^ (X * Q.derivative).natDegree *
        ((X * Q.derivative).eval z - star ((X * Q.derivative).eval z)) := by
  unfold criticalPolynomial
  set p := X * Q.derivative
  set d := p.natDegree
  have hne : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz
    norm_num at hz
  have hstar : star z = z⁻¹ := star_eq_inv_of_norm_eq_one hz
  rw [eval_sub, eval_mul, eval_pow, eval_X]
  have hsum_eq : (p.sum fun k c => monomial (d - k) (star c)).eval z =
      z ^ d * star (p.eval z) := by
    rw [Polynomial.sum_def, Polynomial.eval_finsetSum]
    have hp_eval : p.eval z = ∑ k ∈ p.support, p.coeff k * z ^ k := p.eval_eq_sum
    rw [hp_eval, star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [eval_monomial, star_mul', star_pow, hstar]
    have hkd : k ≤ d := Polynomial.le_natDegree_of_mem_supp k hk
    have hpow : z ^ (d - k) = z ^ d * (z⁻¹) ^ k := by
      have h1 : z ^ (d - k) * z ^ k = z ^ d := by
        rw [← pow_add, Nat.sub_add_cancel hkd]
      rw [← h1, mul_assoc, inv_pow, mul_inv_cancel₀ (pow_ne_zero k hne), mul_one]
    rw [hpow]
    ring
  rw [hsum_eq]
  ring

private lemma hasDerivAt_re_eval_exp (Q : ℂ[X]) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (Q.eval (Complex.exp ((s : ℂ) * Complex.I))).re)
      (-((X * Q.derivative).eval (Complex.exp ((t : ℂ) * Complex.I))).im) t := by
  have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t :=
    Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
    simpa using h1.mul_const Complex.I
  have h3 : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
      (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t :=
    (Complex.hasDerivAt_exp _).comp t h2
  have h4 : HasDerivAt (fun s : ℝ => Q.eval (Complex.exp ((s : ℂ) * Complex.I)))
      (Q.derivative.eval (Complex.exp ((t : ℂ) * Complex.I)) *
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.I)) t :=
    (Q.hasDerivAt _).comp t h3
  have h5 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h4
  have hval : Complex.reCLM (Q.derivative.eval (Complex.exp ((t : ℂ) * Complex.I)) *
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.I)) =
      -((X * Q.derivative).eval (Complex.exp ((t : ℂ) * Complex.I))).im := by
    change (Q.derivative.eval (Complex.exp ((t : ℂ) * Complex.I)) *
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.I)).re = _
    have hmul : Q.derivative.eval (Complex.exp ((t : ℂ) * Complex.I)) *
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) =
        ((X * Q.derivative).eval (Complex.exp ((t : ℂ) * Complex.I))) * Complex.I := by
      simp only [eval_mul, eval_X]
      ring
    rw [hmul, Complex.mul_I_re]
  simpa [Function.comp_def, hval] using h5

private lemma eq_exp_arg_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp ((Complex.arg z : ℂ) * Complex.I) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hz] at h
  simpa using h

private lemma candidates_norm_eq_one (Q : ℂ[X]) {w : ℂ} (hw : w ∈ candidates Q) : ‖w‖ = 1 := by
  unfold candidates at hw
  split_ifs at hw with h0
  · simp only [Finset.mem_singleton] at hw
    rw [hw, norm_one]
  · exact (Finset.mem_filter.mp hw).2

private theorem main_proof : type_of% @OMA.S_mo_307820.main := by
  intro P _hP _hroots
  set Q := weightedPolynomial P
  have hobj : ∀ w : ℂ, objective P w = (Q.eval w).re := objective_eq_re_eval P
  have hS_eq : {w : ℂ | ‖w‖ = 1} = Metric.sphere (0 : ℂ) 1 := by
    ext w
    simp
  have hcomp : IsCompact {w : ℂ | ‖w‖ = 1} := by
    rw [hS_eq]
    exact isCompact_sphere 0 1
  have hne : ({w : ℂ | ‖w‖ = 1}).Nonempty := ⟨1, by simp⟩
  have hcont : ContinuousOn (fun w : ℂ => (Q.eval w).re) {w : ℂ | ‖w‖ = 1} :=
    (Complex.continuous_re.comp Q.continuous).continuousOn
  rcases hcomp.exists_isMinOn hne hcont with ⟨z₀, hz₀_mem, hz₀_min⟩
  have hz₀_norm : ‖z₀‖ = 1 := hz₀_mem
  by_cases hcrit : criticalPolynomial Q = 0
  · refine ⟨1, ?_, ?_, ?_⟩
    · unfold candidates
      simp [hcrit]
    · have hconst : ∀ t : ℝ, (Q.eval (Complex.exp ((t : ℂ) * Complex.I))).re = (Q.eval 1).re := by
        have hderiv0 : ∀ t : ℝ,
            deriv (fun s : ℝ => (Q.eval (Complex.exp ((s : ℂ) * Complex.I))).re) t = 0 := by
          intro t
          rw [(hasDerivAt_re_eval_exp Q t).deriv]
          have hnorm_t : ‖Complex.exp ((t : ℂ) * Complex.I)‖ = 1 :=
            Complex.norm_exp_ofReal_mul_I t
          have heval0 : (criticalPolynomial Q).eval (Complex.exp ((t : ℂ) * Complex.I)) = 0 := by
            rw [hcrit, eval_zero]
          rw [criticalPolynomial_eval_of_norm_eq_one Q hnorm_t] at heval0
          have hpow_ne : (Complex.exp ((t : ℂ) * Complex.I)) ^ (X * Q.derivative).natDegree ≠ 0 :=
            pow_ne_zero _ (Complex.exp_ne_zero _)
          have hsub0 : (X * Q.derivative).eval (Complex.exp ((t : ℂ) * Complex.I)) -
              star ((X * Q.derivative).eval (Complex.exp ((t : ℂ) * Complex.I))) = 0 :=
            (mul_eq_zero.mp heval0).resolve_left hpow_ne
          have hstar_eq : star ((X * Q.derivative).eval (Complex.exp ((t : ℂ) * Complex.I))) =
              (X * Q.derivative).eval (Complex.exp ((t : ℂ) * Complex.I)) :=
            (sub_eq_zero.mp hsub0).symm
          have him0 : ((X * Q.derivative).eval (Complex.exp ((t : ℂ) * Complex.I))).im = 0 := by
            have him := congrArg Complex.im hstar_eq
            change -((X * Q.derivative).eval (Complex.exp ((t : ℂ) * Complex.I))).im =
              ((X * Q.derivative).eval (Complex.exp ((t : ℂ) * Complex.I))).im at him
            linarith
          rw [him0, neg_zero]
        intro t
        have hdiff : Differentiable ℝ (fun s : ℝ => (Q.eval (Complex.exp ((s : ℂ) * Complex.I))).re) :=
          fun s => (hasDerivAt_re_eval_exp Q s).differentiableAt
        have hc := is_const_of_deriv_eq_zero hdiff hderiv0 t 0
        simpa using hc
      refine ⟨⟨1, by simp, rfl⟩, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      rw [hobj, hobj, ← eq_exp_arg_of_norm_eq_one hw, hconst (Complex.arg w)]
    · intro w hw
      have h1 : w = 1 := by
        unfold candidates at hw
        simp [hcrit] at hw
        exact hw
      rw [h1]
  · have hroot : (criticalPolynomial Q).eval z₀ = 0 := by
      rw [criticalPolynomial_eval_of_norm_eq_one Q hz₀_norm]
      set t₀ := Complex.arg z₀
      have hmin_t : IsLocalMin (fun s : ℝ => (Q.eval (Complex.exp ((s : ℂ) * Complex.I))).re) t₀ := by
        refine Filter.Eventually.of_forall fun s => ?_
        dsimp only
        rw [eq_exp_arg_of_norm_eq_one hz₀_norm]
        exact hz₀_min (Complex.norm_exp_ofReal_mul_I s)
      have hder0 := hmin_t.hasDerivAt_eq_zero (hasDerivAt_re_eval_exp Q t₀)
      rw [eq_exp_arg_of_norm_eq_one hz₀_norm] at hder0
      have him0 : ((X * Q.derivative).eval z₀).im = 0 := by linarith
      have hstar_eq : star ((X * Q.derivative).eval z₀) = (X * Q.derivative).eval z₀ := by
        apply Complex.ext
        · rfl
        · change -((X * Q.derivative).eval z₀).im = ((X * Q.derivative).eval z₀).im
          linarith
      rw [hstar_eq, sub_self, mul_zero]
    have hz₀_cand : z₀ ∈ candidates Q := by
      unfold candidates
      simp only [hcrit, ↓reduceIte, Finset.mem_filter, Multiset.mem_toFinset,
        Polynomial.mem_roots hcrit, Polynomial.IsRoot.def]
      exact ⟨hroot, hz₀_norm⟩
    refine ⟨z₀, hz₀_cand, ⟨⟨z₀, hz₀_norm, rfl⟩, ?_⟩, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      rw [hobj, hobj]
      exact hz₀_min hw
    · intro w hw
      rw [hobj, hobj]
      exact hz₀_min (candidates_norm_eq_one Q hw)

end OMA_mo_307820

theorem OMA.solution : type_of% @OMA.S_mo_307820.main := OMA_mo_307820.main_proof
