import OMAStatements.S_mo_307820
import Mathlib

namespace Mo307820

open OMA.S_mo_307820 Polynomial

private lemma objective_eq_re_eval (P : ℂ[X]) (z : ℂ) :
    objective P z = ((weightedPolynomial P).eval z).re := by
  unfold objective weightedPolynomial
  congr 1
  have hsum : ∀ (m : Multiset ℂ[X]), (m.sum).eval z = (m.map (eval z)).sum := by
    intro m
    induction m using Multiset.induction with
    | empty => simp
    | cons a s ih => simp [ih]
  rw [hsum, Multiset.map_map]
  congr 1
  apply congrArg (fun f => Multiset.map f (rootMultiset P))
  funext w
  simp only [Function.comp_apply, eval_mul, eval_C, eval_comp, eval_X]
  rw [mul_comm w z]
  ring

private lemma eval_criticalPolynomial_eq (Q : ℂ[X]) {z : ℂ} (hz : ‖z‖ = 1) :
    (criticalPolynomial Q).eval z =
      z ^ (X * Q.derivative).natDegree *
        ((X * Q.derivative).eval z - star ((X * Q.derivative).eval z)) := by
  set p := X * Q.derivative
  set d := p.natDegree
  have hmul_conj : z * star z = 1 := by
    rw [RCLike.star_def, Complex.mul_conj]
    have hsq : Complex.normSq z = 1 := by
      rw [Complex.normSq_eq_norm_sq, hz]; norm_num
    simp [hsq]
  have hrev : (p.sum fun k c => monomial (d - k) (star c)).eval z = z ^ d * star (p.eval z) := by
    rw [Polynomial.sum_def, Polynomial.eval_finsetSum]
    have hpeval : p.eval z = ∑ k ∈ p.support, p.coeff k * z ^ k := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    rw [hpeval, star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hk_le : k ≤ d := Polynomial.le_natDegree_of_mem_supp k hk
    rw [Polynomial.eval_monomial, star_mul, star_pow]
    have hzpow : z ^ d * (star z) ^ k = z ^ (d - k) := by
      calc z ^ d * (star z) ^ k
          = z ^ (d - k + k) * (star z) ^ k := by rw [Nat.sub_add_cancel hk_le]
        _ = z ^ (d - k) * (z * star z) ^ k := by rw [pow_add, mul_pow]; ring
        _ = z ^ (d - k) := by rw [hmul_conj, one_pow, mul_one]
    calc star (p.coeff k) * z ^ (d - k)
        = star (p.coeff k) * (z ^ d * (star z) ^ k) := by rw [hzpow]
      _ = z ^ d * ((star z) ^ k * star (p.coeff k)) := by ring
  unfold criticalPolynomial
  change (X ^ d * p - p.sum fun k c => monomial (d - k) (star c)).eval z = _
  rw [eval_sub, eval_mul, eval_pow, eval_X, hrev]
  ring

private lemma hasDerivAt_re_eval_circle (Q : ℂ[X]) (z₀ : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => (Q.eval (z₀ * Complex.exp (Complex.I * (s : ℂ)))).re)
      (-((z₀ * Complex.exp (Complex.I * (t : ℂ))) *
        Q.derivative.eval (z₀ * Complex.exp (Complex.I * (t : ℂ)))).im) t := by
  let γ : ℝ → ℂ := fun s => z₀ * Complex.exp (Complex.I * (s : ℂ))
  have h1 : HasDerivAt (fun s : ℝ => Complex.I * (s : ℂ)) Complex.I t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
  have h2 : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * (s : ℂ)))
      (Complex.exp (Complex.I * (t : ℂ)) * Complex.I) t :=
    (Complex.hasDerivAt_exp _).comp t h1
  have hγ : HasDerivAt γ (Complex.I * γ t) t := by
    have hmul : z₀ * (Complex.exp (Complex.I * (t : ℂ)) * Complex.I) = Complex.I * γ t := by
      dsimp [γ]; ring
    rw [← hmul]
    exact h2.const_mul z₀
  have hQ : HasDerivAt (fun z : ℂ => Q.eval z) (Q.derivative.eval (γ t)) (γ t) :=
    Q.hasDerivAt (γ t)
  have hcomp : HasDerivAt (fun s : ℝ => Q.eval (γ s))
      (Q.derivative.eval (γ t) * (Complex.I * γ t)) t := by
    have hf := ((hQ.hasFDerivAt.restrictScalars ℝ).comp t hγ.hasFDerivAt).hasDerivAt
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using hf
  have hre : HasDerivAt (fun s : ℝ => (Q.eval (γ s)).re)
      (Q.derivative.eval (γ t) * (Complex.I * γ t)).re t :=
    by simpa [Function.comp_def] using (Complex.reCLM.hasFDerivAt.comp t hcomp.hasFDerivAt).hasDerivAt
  convert hre using 1
  have : Q.derivative.eval (γ t) * (Complex.I * γ t) =
      Complex.I * (γ t * Q.derivative.eval (γ t)) := by ring
  rw [this, Complex.I_mul_re]

private lemma norm_exp_I_mul_real (t : ℝ) : ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I t

private theorem proof_main :
    ∀ P : ℂ[X], P ≠ 0 → (∀ z, P.IsRoot z → ‖z‖ ≤ 1) →
      ∃ z ∈ candidates (weightedPolynomial P),
        IsLeast (objective P '' {w | ‖w‖ = 1}) (objective P z) ∧
        ∀ w ∈ candidates (weightedPolynomial P), objective P z ≤ objective P w := by
  classical
  intro P _ _
  set Q := weightedPolynomial P
  have hS_eq : ({w : ℂ | ‖w‖ = 1} : Set ℂ) = Metric.sphere (0 : ℂ) 1 := by
    ext w; simp [Metric.mem_sphere]
  have hcomp : IsCompact ({w : ℂ | ‖w‖ = 1} : Set ℂ) := by
    rw [hS_eq]; exact isCompact_sphere 0 1
  have hne : ({w : ℂ | ‖w‖ = 1} : Set ℂ).Nonempty := ⟨1, by simp⟩
  have hcont : Continuous (objective P) := by
    have : objective P = fun z => (Q.eval z).re := funext (objective_eq_re_eval P)
    rw [this]
    exact Complex.continuous_re.comp Q.continuous
  obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hz₀_norm : ‖z₀‖ = 1 := hz₀_mem
  have hleast : IsLeast (objective P '' {w | ‖w‖ = 1}) (objective P z₀) := by
    refine ⟨⟨z₀, hz₀_mem, rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hz₀_min hw
  -- Every w ∈ candidates Q has ‖w‖ = 1
  have hcand_norm : ∀ w ∈ candidates Q, ‖w‖ = 1 := by
    intro w hw
    unfold candidates at hw
    split_ifs at hw
    · simp only [Finset.mem_singleton] at hw
      rw [hw]; simp
    · exact (Finset.mem_filter.mp hw).2
  by_cases hcrit : criticalPolynomial Q = 0
  · -- Critical polynomial is identically 0 => objective is constant on the unit circle!
    have hconst : ∀ t : ℝ, objective P (Complex.exp (Complex.I * (t : ℂ))) = objective P 1 := by
      let g : ℝ → ℝ := fun t => objective P (Complex.exp (Complex.I * (t : ℂ)))
      have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := by
        intro t
        have h1 := hasDerivAt_re_eval_circle Q 1 t
        simp only [one_mul] at h1
        have heq : (fun s : ℝ => (Q.eval (Complex.exp (Complex.I * (s : ℂ)))).re) = g := by
          ext s; exact (objective_eq_re_eval P _).symm
        rw [heq] at h1
        have hzero := eval_criticalPolynomial_eq Q (norm_exp_I_mul_real t)
        rw [hcrit, eval_zero] at hzero
        have hne_pow : (Complex.exp (Complex.I * (t : ℂ))) ^ (X * Q.derivative).natDegree ≠ 0 :=
          pow_ne_zero _ (Complex.exp_ne_zero _)
        have hsub : (X * Q.derivative).eval (Complex.exp (Complex.I * (t : ℂ))) -
            star ((X * Q.derivative).eval (Complex.exp (Complex.I * (t : ℂ)))) = 0 := by
          rcases mul_eq_zero.mp hzero.symm with h | h
          · exact absurd h hne_pow
          · exact h
        have him : ((Complex.exp (Complex.I * (t : ℂ))) *
            Q.derivative.eval (Complex.exp (Complex.I * (t : ℂ)))).im = 0 := by
          have hev : (X * Q.derivative).eval (Complex.exp (Complex.I * (t : ℂ))) =
              Complex.exp (Complex.I * (t : ℂ)) *
                Q.derivative.eval (Complex.exp (Complex.I * (t : ℂ))) := by
            simp
          rw [hev] at hsub
          have hconj : star (Complex.exp (Complex.I * (t : ℂ)) *
              Q.derivative.eval (Complex.exp (Complex.I * (t : ℂ)))) =
              Complex.exp (Complex.I * (t : ℂ)) *
                Q.derivative.eval (Complex.exp (Complex.I * (t : ℂ))) := (sub_eq_zero.mp hsub).symm
          have him2 := congrArg Complex.im hconj
          rw [RCLike.star_def, Complex.conj_im] at him2
          linarith
        simpa [him] using h1
      intro t
      have h0 : g t = g 0 := is_const_of_deriv_eq_zero (fun s => (hg_deriv s).differentiableAt)
        (fun s => (hg_deriv s).deriv) t 0
      simpa [g] using h0
    have hz₀_eq : objective P z₀ = objective P 1 := by
      have hpolar : z₀ = Complex.exp (Complex.I * (Complex.arg z₀ : ℂ)) := by
        have h := Complex.norm_mul_exp_arg_mul_I z₀
        rw [hz₀_norm, Complex.ofReal_one, one_mul, mul_comm] at h
        exact h.symm
      rw [hpolar, hconst]
    refine ⟨1, by simp [candidates, hcrit], ?_, ?_⟩
    · rwa [← hz₀_eq]
    · intro w hw
      rw [← hz₀_eq]
      exact hz₀_min (hcand_norm w hw)
  · -- Critical polynomial is nonzero => z₀ is a root of criticalPolynomial Q
    have hloc : IsLocalMin (fun t : ℝ => objective P (z₀ * Complex.exp (Complex.I * (t : ℂ)))) 0 := by
      refine Filter.Eventually.of_forall (fun t => ?_)
      have hnorm : ‖z₀ * Complex.exp (Complex.I * (t : ℂ))‖ = 1 := by
        rw [norm_mul, hz₀_norm, norm_exp_I_mul_real, mul_one]
      dsimp only
      have h0 : z₀ * Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) = z₀ := by simp
      rw [h0]
      exact hz₀_min hnorm
    have hder0 : HasDerivAt (fun t : ℝ => objective P (z₀ * Complex.exp (Complex.I * (t : ℂ))))
        (-(z₀ * Q.derivative.eval z₀).im) 0 := by
      have h := hasDerivAt_re_eval_circle Q z₀ 0
      have heq : (fun s : ℝ => (Q.eval (z₀ * Complex.exp (Complex.I * (s : ℂ)))).re) =
          (fun s : ℝ => objective P (z₀ * Complex.exp (Complex.I * (s : ℂ)))) := by
        ext s; exact (objective_eq_re_eval P _).symm
      rw [heq] at h
      simpa using h
    have him0 : (z₀ * Q.derivative.eval z₀).im = 0 := by
      have h := hloc.hasDerivAt_eq_zero hder0
      linarith
    have hroot : (criticalPolynomial Q).IsRoot z₀ := by
      rw [IsRoot.def, eval_criticalPolynomial_eq Q hz₀_norm]
      have hev : (X * Q.derivative).eval z₀ = z₀ * Q.derivative.eval z₀ := by simp
      rw [hev]
      have hconj : star (z₀ * Q.derivative.eval z₀) = z₀ * Q.derivative.eval z₀ := by
        apply Complex.ext
        · simp [RCLike.star_def]
        · rw [RCLike.star_def, Complex.conj_im, him0, neg_zero]
      rw [hconj, sub_self, mul_zero]
    have hz₀_cand : z₀ ∈ candidates Q := by
      unfold candidates
      rw [if_neg hcrit, Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hcrit]
      exact ⟨hroot, hz₀_norm⟩
    exact ⟨z₀, hz₀_cand, hleast, fun w hw => hz₀_min (hcand_norm w hw)⟩

end Mo307820

theorem OMA.solution : type_of% @OMA.S_mo_307820.main := Mo307820.proof_main
