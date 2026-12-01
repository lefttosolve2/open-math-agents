import OMAStatements.S_mo_409717

-- Problem: Multivariate essential singularities
-- Upstream: statements/mo-409717.lean (declaration OMA.S_mo_409717.main)
-- Credit: @oddscope11


open Filter Topology

namespace OMA.K409717

open OMA.S_mo_409717 MvPolynomial

noncomputable def f (x : Fin 2 → ℂ) : ℂ := Complex.sin (Real.pi * x 1) * Complex.exp (x 0)⁻¹

theorem f_analytic : AnalyticOnNhd ℂ f (offZero (X 0 : MvPolynomial (Fin 2) ℂ)) := by
  intro x hx
  have hx0 : x 0 ≠ 0 := by
    have : eval x (X 0 : MvPolynomial (Fin 2) ℂ) ≠ 0 := hx
    rwa [eval_X] at this
  have h0 : AnalyticAt ℂ (fun y : Fin 2 → ℂ => y 0) x := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt x
  have h1 : AnalyticAt ℂ (fun y : Fin 2 → ℂ => y 1) x := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt x
  have hs : AnalyticAt ℂ (fun y : Fin 2 → ℂ => Complex.sin (Real.pi * y 1)) x :=
    (Complex.analyticAt_sin.fun_comp (analyticAt_const.mul h1))
  have he : AnalyticAt ℂ (fun y : Fin 2 → ℂ => Complex.exp (y 0)⁻¹) x :=
    (h0.inv hx0).cexp
  exact hs.mul he

noncomputable def restr (b : MvPolynomial (Fin 2) ℂ) : Polynomial ℂ :=
  aeval (fun i : Fin 2 => if i = 0 then (0 : Polynomial ℂ) else Polynomial.X) b

theorem restr_eval (b : MvPolynomial (Fin 2) ℂ) (y : ℂ) : (restr b).eval y = eval ![0, y] b := by
  induction b using MvPolynomial.induction_on with
  | C a => simp [restr]
  | add p q hp hq => simp only [restr, map_add, Polynomial.eval_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [restr, map_mul, Polynomial.eval_mul, aeval_X, eval_X] at hp ⊢
    rw [hp]
    fin_cases i <;> simp

theorem exists_point (b : MvPolynomial (Fin 2) ℂ)
    (hb : ∃ x : Fin 2 → ℂ, eval x (X 0 : MvPolynomial (Fin 2) ℂ) = 0 ∧ x ∈ offZero b) (c : ℂ) :
    ∃ m : ℕ, eval ![0, (m : ℂ) + c] b ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have hz : restr b = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _ ?_
    refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => (m : ℂ) + c) ?_ fun m => ?_
    · intro m n h
      have : (m : ℂ) = n := add_right_cancel h
      exact_mod_cast this
    · show (restr b).eval ((m : ℂ) + c) = 0
      rw [restr_eval, hcon]
  obtain ⟨x, hx0, hx⟩ := hb
  rw [eval_X] at hx0
  refine hx ?_
  have hxx : x = ![0, x 1] := by
    funext i; fin_cases i <;> simp [hx0]
  rw [hxx, ← restr_eval, hz, Polynomial.eval_zero]

theorem not_extends (k : ℕ) (m : ℕ) :
    ¬ extendsNear (X 0 : MvPolynomial (Fin 2) ℂ) (X 0) f k ![0, (m : ℂ) + 1/2] := by
  rintro ⟨F, hF, hEq⟩
  set x : Fin 2 → ℂ := ![0, (m : ℂ) + 1/2] with hx
  -- the approach sequence
  let y : ℕ → Fin 2 → ℂ := fun N => ![((N : ℂ) + 1)⁻¹, (m : ℂ) + 1/2]
  have hne : ∀ N : ℕ, ((N : ℂ) + 1) ≠ 0 := fun N => by exact_mod_cast Nat.succ_ne_zero N
  have hy : Tendsto y atTop (𝓝 x) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · have : Tendsto (fun N : ℕ => ((N : ℂ) + 1)⁻¹) atTop (𝓝 0) := by
        have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)
        simpa using h
      simpa [y, x] using this
    · simp [y, x]
  have hyin : ∀ N, y N ∈ offZero (X 0 : MvPolynomial (Fin 2) ℂ) := by
    intro N
    show eval (y N) (X 0 : MvPolynomial (Fin 2) ℂ) ≠ 0
    rw [eval_X]
    simpa [y] using hne N
  have hyw : Tendsto y atTop (𝓝[offZero (X 0 : MvPolynomial (Fin 2) ℂ)] x) :=
    tendsto_nhdsWithin_iff.2 ⟨hy, Eventually.of_forall hyin⟩
  have hFt : Tendsto (fun N => F (y N)) atTop (𝓝 (F x)) := hF.continuousAt.tendsto.comp hy
  have hEq' : ∀ᶠ N in atTop, (eval (y N) (X 0 : MvPolynomial (Fin 2) ℂ)) ^ k * f (y N) = F (y N) :=
    hyw.eventually hEq
  have hnorm : Tendsto (fun N : ℕ => ‖(eval (y N) (X 0 : MvPolynomial (Fin 2) ℂ)) ^ k * f (y N)‖) atTop (𝓝 ‖F x‖) :=
    (hFt.congr' (hEq'.mono fun N h => h.symm)).norm
  have hsin : ‖Complex.sin (Real.pi * ((m : ℂ) + 1/2))‖ = 1 := by
    have e : (Real.pi : ℂ) * ((m : ℂ) + 1/2) = (m : ℂ) * Real.pi + Real.pi / 2 := by ring
    have e2 : Complex.cos ((m : ℂ) * Real.pi) = (-1) ^ m := by
      have h := Real.cos_nat_mul_pi m
      have h' := congrArg (fun r : ℝ => (r : ℂ)) h
      push_cast at h'
      exact h'
    rw [e, Complex.sin_add_pi_div_two, e2, norm_pow, norm_neg, norm_one, one_pow]
  have hval : ∀ N : ℕ, ‖(eval (y N) (X 0 : MvPolynomial (Fin 2) ℂ)) ^ k * f (y N)‖ =
      Real.exp ((N : ℝ) + 1) / ((N : ℝ) + 1) ^ k := by
    intro N
    have h0 : y N 0 = ((N : ℂ) + 1)⁻¹ := rfl
    have h1 : y N 1 = (m : ℂ) + 1/2 := rfl
    rw [eval_X, h0]
    unfold f
    rw [h0, h1, inv_inv, norm_mul, norm_mul, hsin, one_mul, norm_pow, norm_inv, Complex.norm_exp]
    have h2 : ‖(N : ℂ) + 1‖ = (N : ℝ) + 1 := by
      have : ((N : ℂ) + 1) = ((N + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_natCast]; push_cast; ring
    have h3 : ((N : ℂ) + 1).re = (N : ℝ) + 1 := by simp
    rw [h2, h3, inv_pow, div_eq_inv_mul]
  have hinf : Tendsto (fun N : ℕ => Real.exp ((N : ℝ) + 1) / ((N : ℝ) + 1) ^ k) atTop atTop := by
    have h := Real.tendsto_exp_div_pow_atTop k
    exact h.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hnorm' := hnorm.congr hval
  exact not_tendsto_nhds_of_tendsto_atTop hinf _ hnorm'

theorem final : ¬ (type_of% @OMA.S_mo_409717.main) := by
  intro H
  have hX : Irreducible (X 0 : MvPolynomial (Fin 2) ℂ) := (MvPolynomial.X_prime).irreducible
  obtain ⟨b, hb, hP⟩ := H 2 (by norm_num) (X 0) (X 0) (X_ne_zero 0) hX dvd_rfl f f_analytic (by
    rintro ⟨k, b, hb, hk⟩
    obtain ⟨m, hm⟩ := exists_point b hb (1/2)
    exact not_extends k m (hk _ (by rw [eval_X]; rfl) hm))
  obtain ⟨m, hm⟩ := exists_point b hb 0
  rw [add_zero] at hm
  refine hP ![0, (m : ℂ)] (by rw [eval_X]; rfl) hm ![1, 0] ?_ ⟨1, ?_⟩ ?_
  · intro h
    have := congrFun h 0
    simp at this
  · show eval _ (X 0 : MvPolynomial (Fin 2) ℂ) ≠ 0
    rw [eval_X]
    simp
  · have : (fun t : ℂ => f (![0, (m : ℂ)] + t • ![1, 0])) = fun _ : ℂ => (0 : ℂ) := by
      funext t
      unfold f
      have h1 : (![0, (m : ℂ)] + t • ![1, 0] : Fin 2 → ℂ) 1 = (m : ℂ) := by simp
      rw [h1, mul_comm (Real.pi : ℂ), Complex.sin_nat_mul_pi, zero_mul]
    rw [this]
    exact MeromorphicAt.const 0 0

end OMA.K409717


theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_409717.main) := OMA.K409717.final
