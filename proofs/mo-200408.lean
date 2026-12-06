import OMAStatements.S_mo_200408

namespace OMA.S_mo_200408
open Complex

theorem ellipsePath_hasDerivAt (z₀ u : ℂ) (a b t : ℝ) :
    HasDerivAt (ellipsePath z₀ u a b)
      (u * (((-(a * Real.sin t)) : ℝ) + ((b * Real.cos t : ℝ) : ℂ) * I)) t := by
  have h1 : HasDerivAt (fun s : ℝ => ((a * Real.cos s : ℝ) : ℂ)) ((-(a * Real.sin t) : ℝ) : ℂ) t := by
    have := ((Real.hasDerivAt_cos t).const_mul a).ofReal_comp
    simpa [mul_neg] using this
  have h2 : HasDerivAt (fun s : ℝ => ((b * Real.sin s : ℝ) : ℂ)) ((b * Real.cos t : ℝ) : ℂ) t :=
    ((Real.hasDerivAt_sin t).const_mul b).ofReal_comp
  exact ((h1.add (h2.mul_const I)).const_mul u).const_add z₀

theorem norm_deriv_ellipsePath (z₀ u : ℂ) (a b t : ℝ) (hu : ‖u‖ = 1) :
    ‖deriv (ellipsePath z₀ u a b) t‖ = Real.sqrt ((a * Real.sin t) ^ 2 + (b * Real.cos t) ^ 2) := by
  rw [(ellipsePath_hasDerivAt z₀ u a b t).deriv, norm_mul, hu, one_mul, Complex.norm_add_mul_I,
    neg_sq]

theorem ellipsePath_circle (z₀ u : ℂ) (a t : ℝ) (hu : ‖u‖ = 1) :
    ellipsePath z₀ u a a t = circleMap z₀ a (t + arg u) := by
  have hu' : u = exp (arg u * I) := by
    have := norm_mul_exp_arg_mul_I u
    rw [hu] at this
    simpa using this.symm
  rw [ellipsePath, circleMap]
  conv_lhs => rw [hu']
  push_cast
  rw [show ((t : ℂ) + (arg u : ℂ)) * I = (arg u : ℂ) * I + (t : ℂ) * I by ring, Complex.exp_add,
    Complex.exp_mul_I (t : ℂ)]
  ring

theorem circle_case (z₀ u : ℂ) (a : ℝ) (hu : ‖u‖ = 1) (ha : 0 < a) :
    IsArcLengthQuadratureDomain z₀ u a a := by
  refine ⟨1, fun _ => z₀, fun _ => ((2 * Real.pi * a : ℝ) : ℂ), ?_, ?_, ?_⟩
  · intro _
    exact ⟨0, 0, by simp, by simp⟩
  · intro _
    have : (2 * Real.pi * a : ℝ) ≠ 0 := by positivity
    show ((2 * Real.pi * a : ℝ) : ℂ) ≠ 0
    exact_mod_cast this
  · intro p
    have hw : ∀ t : ℝ, ‖deriv (ellipsePath z₀ u a a) t‖ = a := by
      intro t
      rw [norm_deriv_ellipsePath z₀ u a a t hu, mul_pow, mul_pow, ← mul_add,
        Real.sin_sq_add_cos_sq, mul_one, Real.sqrt_sq ha.le]
    have hper : Function.Periodic (fun t => p.eval (circleMap z₀ a t)) (2 * Real.pi) := by
      intro t; simp [periodic_circleMap z₀ a t]
    have key : ∫ t in (0:ℝ)..2 * Real.pi, p.eval (circleMap z₀ a t) =
        2 * Real.pi * p.eval z₀ := by
      have h := DiffContOnCl.circleAverage (f := fun w => p.eval w) (c := z₀) (R := a)
        (p.differentiable.diffContOnCl)
      rw [Real.circleAverage_def] at h
      have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      rw [← h, Complex.real_smul]
      push_cast
      field_simp
    unfold arcLengthIntegral
    simp only [hw, ellipsePath_circle z₀ u a _ hu, Fin.sum_univ_one]
    rw [intervalIntegral.integral_mul_const]
    have := hper.intervalIntegral_add_eq (arg u) 0
    simp only [zero_add] at this
    rw [show (fun x => p.eval (circleMap z₀ a (x + arg u))) =
        fun x => (fun t => p.eval (circleMap z₀ a t)) (x + arg u) from rfl,
      intervalIntegral.integral_comp_add_right (fun t => p.eval (circleMap z₀ a t)),
      zero_add, add_comm (2 * Real.pi) (arg u), this, key]
    push_cast; ring

theorem limH (X Y : ℂ) (K ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (N₀ : ℕ)
    (h : ∀ N ≥ N₀, ‖(N:ℂ) * X + Y‖ ≤ K * N * ρ ^ N) : X = 0 ∧ Y = 0 := by
  have hX : X = 0 := by
    have hlim : Filter.Tendsto (fun N : ℕ => K * ρ ^ N + ‖Y‖ * (1 / (N:ℝ))) Filter.atTop
        (nhds (K * 0 + ‖Y‖ * 0)) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ).const_mul K).add
        (tendsto_one_div_atTop_nhds_zero_nat.const_mul _)
    simp only [mul_zero, add_zero] at hlim
    have hle : ‖X‖ ≤ 0 := by
      apply ge_of_tendsto hlim
      rw [Filter.eventually_atTop]
      refine ⟨max N₀ 1, fun N hN => ?_⟩
      have hN1 : (1:ℝ) ≤ N := by exact_mod_cast le_of_max_le_right hN
      have hNpos : (0:ℝ) < N := by linarith
      have h1 := h N (le_of_max_le_left hN)
      have h2 : ‖(N:ℂ) * X‖ ≤ ‖(N:ℂ) * X + Y‖ + ‖Y‖ := by
        have := norm_sub_le ((N:ℂ) * X + Y) Y
        simpa using this
      rw [norm_mul, Complex.norm_natCast] at h2
      rw [mul_one_div]
      have : ‖X‖ * N ≤ K * N * ρ ^ N + ‖Y‖ := by nlinarith
      calc ‖X‖ = (‖X‖ * N) / N := by field_simp
        _ ≤ (K * N * ρ ^ N + ‖Y‖) / N := by gcongr
        _ = K * ρ ^ N + ‖Y‖ / N := by field_simp
    exact norm_le_zero_iff.mp hle
  refine ⟨hX, ?_⟩
  subst hX
  have hlim : Filter.Tendsto (fun N : ℕ => K * ((N:ℝ) * ρ ^ N)) Filter.atTop (nhds (K * 0)) :=
    (tendsto_self_mul_const_pow_of_lt_one hρ0 hρ).const_mul K
  rw [mul_zero] at hlim
  have hle : ‖Y‖ ≤ 0 := by
    apply ge_of_tendsto hlim
    rw [Filter.eventually_atTop]
    refine ⟨N₀, fun N hN => ?_⟩
    have := h N hN
    simp only [mul_zero, zero_add] at this
    linarith [this, show K * N * ρ ^ N = K * (N * ρ ^ N) by ring]
  exact norm_le_zero_iff.mp hle

theorem sum_coeff_mul_nat (P : Polynomial ℂ) (D : ℕ) (hD : P.natDegree + 1 < D) (ν : ℂ) :
    ∑ s ∈ Finset.range D, P.coeff s * (s:ℂ) * ν ^ s = (Polynomial.X * P.derivative).eval ν := by
  have h1 : (Polynomial.X * P.derivative).natDegree < D := by
    have := Polynomial.natDegree_mul_le (p := (Polynomial.X : Polynomial ℂ)) (q := P.derivative)
    have h2 := Polynomial.natDegree_derivative_le P
    have h3 : (Polynomial.X : Polynomial ℂ).natDegree ≤ 1 := Polynomial.natDegree_X_le
    omega
  rw [Polynomial.eval_eq_sum_range' h1]
  apply Finset.sum_congr rfl
  intro s _
  cases s with
  | zero => simp
  | succ s =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
    push_cast; ring

theorem keyG (S : Finset ℂ) (α β : ℂ → ℂ) (μ : ℂ) (hμ : μ ∈ S) (θ K : ℝ) (hθ0 : 0 ≤ θ)
    (hθ : θ < ‖μ‖) (N₀ : ℕ)
    (h : ∀ N ≥ N₀, ‖∑ ν ∈ S, ((N:ℂ) * α ν + β ν) * ν ^ N‖ ≤ K * N * θ ^ N) :
    α μ = 0 ∧ β μ = 0 := by
  classical
  set P : Polynomial ℂ := ∏ ν ∈ S.erase μ, (Polynomial.X - Polynomial.C ν) ^ 2 with hP
  set D := P.natDegree + 2 with hD
  have hDlt : P.natDegree < D := by omega
  have hDlt' : P.natDegree + 1 < D := by omega
  -- vanishing at the other points
  have hvan : ∀ ν ∈ S.erase μ, P.eval ν = 0 ∧ (Polynomial.X * P.derivative).eval ν = 0 := by
    intro ν hν
    obtain ⟨R, hR⟩ : ∃ R, P = (Polynomial.X - Polynomial.C ν) ^ 2 * R :=
      ⟨_, (Finset.mul_prod_erase _ _ hν).symm⟩
    rw [hR]
    constructor
    · simp
    · simp [Polynomial.derivative_mul, Polynomial.derivative_pow]
  have hPμ : P.eval μ ≠ 0 := by
    rw [hP, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    intro ν hν
    have : μ ≠ ν := fun h => (Finset.ne_of_mem_erase hν) h.symm
    simpa [sub_eq_zero] using this
  set c := P.eval μ
  set d := (Polynomial.X * P.derivative).eval μ
  set F : ℕ → ℂ := fun N => ∑ ν ∈ S, ((N:ℂ) * α ν + β ν) * ν ^ N with hF
  -- the shifted combination
  have hG : ∀ N : ℕ, ∑ s ∈ Finset.range D, P.coeff s * F (N + s) =
      μ ^ N * ((N:ℂ) * (α μ * c) + (β μ * c + α μ * d)) := by
    intro N
    have step : ∀ ν : ℂ, ∑ s ∈ Finset.range D, P.coeff s * ((((N + s : ℕ) : ℂ) * α ν + β ν) * ν ^ (N + s))
        = ν ^ N * (((N:ℂ) * α ν + β ν) * P.eval ν + α ν * (Polynomial.X * P.derivative).eval ν) := by
      intro ν
      rw [Polynomial.eval_eq_sum_range' hDlt, ← sum_coeff_mul_nat P D hDlt' ν, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      push_cast; ring
    simp only [hF, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ ν ∈ S, ∑ s ∈ Finset.range D, P.coeff s * ((((N + s : ℕ) : ℂ) * α ν + β ν) * ν ^ (N + s))
        = if ν = μ then μ ^ N * ((N:ℂ) * (α μ * c) + (β μ * c + α μ * d)) else 0 := by
      intro ν hν
      rw [step ν]
      split_ifs with hνμ
      · subst hνμ; ring
      · obtain ⟨h1, h2⟩ := hvan ν (Finset.mem_erase.mpr ⟨hνμ, hν⟩)
        rw [h1, h2]; ring
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' S μ, if_pos hμ]
  -- bound on the shifted combination
  set K' : ℝ := ∑ s ∈ Finset.range D, ‖P.coeff s‖ * |K| * (1 + s) * θ ^ s
  have hbound : ∀ N ≥ max N₀ 1, ‖μ ^ N * ((N:ℂ) * (α μ * c) + (β μ * c + α μ * d))‖ ≤
      K' * N * θ ^ N := by
    intro N hN
    have hN0 : N₀ ≤ N := le_of_max_le_left hN
    have hN1 : (1:ℝ) ≤ N := by exact_mod_cast le_of_max_le_right hN
    rw [← hG N]
    refine (norm_sum_le _ _).trans ?_
    simp only [K', Finset.sum_mul]
    apply Finset.sum_le_sum
    intro s _
    rw [norm_mul]
    have hF' := h (N + s) (by omega)
    have hK : K * ((N + s : ℕ) : ℝ) * θ ^ (N + s) ≤ |K| * ((1 + s) * N) * (θ ^ s * θ ^ N) := by
      rw [pow_add]
      have h3 : ((N + s : ℕ) : ℝ) ≤ (1 + s) * N := by push_cast; nlinarith
      have h4 : 0 ≤ θ ^ s * θ ^ N := by positivity
      calc K * ((N + s : ℕ) : ℝ) * (θ ^ N * θ ^ s) ≤ |K| * ((N + s : ℕ) : ℝ) * (θ ^ N * θ ^ s) := by
            gcongr; exact le_abs_self K
        _ ≤ |K| * ((1 + s) * N) * (θ ^ N * θ ^ s) := by gcongr
        _ = _ := by ring
    calc ‖P.coeff s‖ * ‖F (N + s)‖ ≤ ‖P.coeff s‖ * (|K| * ((1 + s) * N) * (θ ^ s * θ ^ N)) := by
          gcongr; exact hF'.trans hK
      _ = _ := by ring
  have hμpos : 0 < ‖μ‖ := lt_of_le_of_lt hθ0 hθ
  have hres := limH (α μ * c) (β μ * c + α μ * d) K' (θ / ‖μ‖) (by positivity)
    ((div_lt_one hμpos).mpr hθ) (max N₀ 1) (by
      intro N hN
      have := hbound N hN
      rw [norm_mul, norm_pow] at this
      have hp : 0 < ‖μ‖ ^ N := by positivity
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ hp]
      linarith [mul_comm (‖μ‖ ^ N) ‖(N:ℂ) * (α μ * c) + (β μ * c + α μ * d)‖])
  obtain ⟨h1, h2⟩ := hres
  have hα : α μ = 0 := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact h
    · exact absurd h hPμ
  refine ⟨hα, ?_⟩
  rw [hα, zero_mul, add_zero] at h2
  rcases mul_eq_zero.mp h2 with h | h
  · exact h
  · exact absurd h hPμ

noncomputable def gg (a b t : ℝ) : ℝ := (a * Real.sin t) ^ 2 + (b * Real.cos t) ^ 2
noncomputable def ggd (a b t : ℝ) : ℝ :=
  2 * a ^ 2 * Real.sin t * Real.cos t - 2 * b ^ 2 * Real.cos t * Real.sin t
noncomputable def rho (a b t : ℝ) : ℝ := Real.sqrt (gg a b t)
noncomputable def rr (a b : ℝ) (N : ℕ) : ℂ :=
  ∫ t in (0:ℝ)..2 * Real.pi, (rho a b t : ℂ) * exp (-(N:ℂ) * (t * I))

theorem gg_pos (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < gg a b t := by
  unfold gg
  have h := Real.sin_sq_add_cos_sq t
  rcases le_total (Real.sin t ^ 2) (1/2) with h1 | h1
  · have : (b * Real.cos t)^2 ≥ b^2 * (1/2) := by rw [mul_pow]; gcongr; linarith
    nlinarith [sq_nonneg (a * Real.sin t), pow_pos hb 2]
  · have : (a * Real.sin t)^2 ≥ a^2 * (1/2) := by rw [mul_pow]; gcongr
    nlinarith [sq_nonneg (b * Real.cos t), pow_pos ha 2]

theorem continuous_rho (a b : ℝ) : Continuous (rho a b) := by
  unfold rho gg; fun_prop

theorem continuous_rr_integrand (a b : ℝ) (M : ℕ) :
    Continuous (fun t : ℝ => (rho a b t : ℂ) * exp (-(M:ℂ) * (t * I))) :=
  (Complex.continuous_ofReal.comp (continuous_rho a b)).mul (by fun_prop)

theorem exp_neg_nat (M : ℕ) (t : ℝ) : exp (-(M:ℂ) * (t * I)) = (exp (t * I))⁻¹ ^ M := by
  rw [← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; ring

theorem sin_exp (t : ℝ) : Complex.sin (t : ℂ) = ((exp (t * I))⁻¹ - exp (t * I)) * I / 2 := by
  have := Complex.two_sin (x := (t:ℂ))
  rw [neg_mul, Complex.exp_neg] at this
  linear_combination this / 2

theorem cos_exp (t : ℝ) : Complex.cos (t : ℂ) = (exp (t * I) + (exp (t * I))⁻¹) / 2 := by
  have := Complex.two_cos (x := (t:ℂ))
  rw [neg_mul, Complex.exp_neg] at this
  linear_combination this / 2

theorem rr_rec (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    (((a ^ 2 + b ^ 2) / 2 : ℝ) : ℂ) * ((n:ℂ) + 2) * rr a b (n + 2) =
      (((a ^ 2 - b ^ 2) / 4 : ℝ) : ℂ) * (((n:ℂ) - 1) * rr a b n + ((n:ℂ) + 5) * rr a b (n + 4)) := by
  set N : ℕ := n + 2 with hN
  set F : ℝ → ℂ := fun t => ((gg a b t * rho a b t : ℝ) : ℂ) * exp (-(N:ℂ) * (t * I)) with hF
  set F' : ℝ → ℂ := fun t => ((3 / 2 * ggd a b t * rho a b t : ℝ) : ℂ) * exp (-(N:ℂ) * (t * I)) +
    ((gg a b t * rho a b t : ℝ) : ℂ) * (exp (-(N:ℂ) * (t * I)) * (-(N:ℂ) * I)) with hF'
  have hderiv : ∀ t : ℝ, HasDerivAt F (F' t) t := by
    intro t
    have hg : HasDerivAt (gg a b) (ggd a b t) t := by
      have := (((Real.hasDerivAt_sin t).const_mul a).pow 2).add
        (((Real.hasDerivAt_cos t).const_mul b).pow 2)
      refine this.congr_deriv ?_
      simp only [ggd]; ring
    have hgpos := gg_pos a b t ha hb
    have hρ : HasDerivAt (rho a b) (ggd a b t / (2 * rho a b t)) t := hg.sqrt hgpos.ne'
    have hρpos : 0 < rho a b t := Real.sqrt_pos.mpr hgpos
    have hρsq : rho a b t ^ 2 = gg a b t := Real.sq_sqrt hgpos.le
    have hh : HasDerivAt (fun t => gg a b t * rho a b t) (3 / 2 * ggd a b t * rho a b t) t := by
      refine (hg.mul hρ).congr_deriv ?_
      rw [← hρsq]; field_simp; ring
    have hlin : HasDerivAt (fun t : ℝ => -(N:ℂ) * ((t:ℂ) * I)) (-(N:ℂ) * (1 * I)) t :=
      ((hasDerivAt_id t).ofReal_comp.mul_const I).const_mul (-(N:ℂ))
    have hexp := hlin.cexp
    refine (hh.ofReal_comp.mul hexp).congr_deriv ?_
    simp only [hF']; push_cast; ring
  have hcont : Continuous F' := by
    simp only [hF', ggd]
    have := continuous_rho a b
    have hgc : Continuous (gg a b) := by unfold gg; fun_prop
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable 0 (2 * Real.pi))
  have hper : F (2 * Real.pi) - F 0 = 0 := by
    simp only [hF, exp_neg_nat, gg, rho, Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero,
      Real.cos_zero]
    have : exp (((2 * Real.pi : ℝ) : ℂ) * I) = 1 := by
      push_cast; exact Complex.exp_two_pi_mul_I
    rw [this]; simp
  rw [hper] at hFTC
  -- pointwise expansion
  set A2 : ℂ := (((a ^ 2 + b ^ 2) / 2 : ℝ) : ℂ)
  set AB : ℂ := (((a ^ 2 - b ^ 2) / 4 : ℝ) : ℂ)
  have hpt : ∀ t : ℝ, F' t =
      (I * AB * ((N:ℂ) - 3)) * ((rho a b t : ℂ) * exp (-(n:ℂ) * (t * I))) +
      (I * AB * ((N:ℂ) + 3)) * ((rho a b t : ℂ) * exp (-((n + 4 : ℕ):ℂ) * (t * I))) +
      (-I * (N:ℂ) * A2) * ((rho a b t : ℂ) * exp (-((n + 2 : ℕ):ℂ) * (t * I))) := by
    intro t
    simp only [hF', exp_neg_nat, gg, ggd, A2, AB, hN]
    push_cast
    rw [sin_exp, cos_exp]
    obtain ⟨f, hf⟩ : ∃ f, exp (t * I) = f⁻¹ := ⟨(exp (t * I))⁻¹, (inv_inv _).symm⟩
    have hf0 : f ≠ 0 := by
      intro h0; rw [h0, inv_zero] at hf; exact Complex.exp_ne_zero _ hf
    rw [hf, inv_inv]
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [intervalIntegral.integral_congr (fun t _ => hpt t)] at hFTC
  have i1 := (continuous_rr_integrand a b n).intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  have i2 := (continuous_rr_integrand a b (n + 4)).intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  have i3 := (continuous_rr_integrand a b (n + 2)).intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  rw [intervalIntegral.integral_add ((i1.const_mul _).add (i2.const_mul _)) (i3.const_mul _),
    intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hFTC
  change I * AB * ((N:ℂ) - 3) * rr a b n + I * AB * ((N:ℂ) + 3) * rr a b (n + 4) +
    -I * (N:ℂ) * A2 * rr a b (n + 2) = 0 at hFTC
  have hI : I ≠ 0 := Complex.I_ne_zero
  have : I * (AB * (((n:ℂ) - 1) * rr a b n + ((n:ℂ) + 5) * rr a b (n + 4)) -
      A2 * ((n:ℂ) + 2) * rr a b (n + 2)) = 0 := by
    rw [← hFTC]; simp only [hN]; push_cast; ring
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hI
  · linear_combination -h

theorem rr_symm (a b : ℝ) (N : ℕ) :
    ∫ t in (0:ℝ)..2 * Real.pi, (rho a b t : ℂ) * exp ((N:ℂ) * (t * I)) = rr a b N := by
  unfold rr
  have h := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => (rho a b t : ℂ) * exp (-(N:ℂ) * (t * I))) (a := 0) (b := 2 * Real.pi) (2 * Real.pi)
  simp only [sub_self, sub_zero] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro x _
  simp only
  have h1 : rho a b (2 * Real.pi - x) = rho a b x := by
    simp [rho, gg, Real.sin_two_pi_sub, Real.cos_two_pi_sub]
  rw [h1]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨N, ?_⟩
  push_cast; ring

noncomputable def phi (A B : ℂ) : ℕ → Polynomial ℂ
  | 0 => Polynomial.C 2
  | 1 => Polynomial.X
  | (n + 2) => Polynomial.X * phi A B (n + 1) - Polynomial.C (A * B) * phi A B n

theorem phi_eval (A B w : ℂ) (hw : w ≠ 0) (N : ℕ) :
    (phi A B N).eval (A * w + B * w⁻¹) = A ^ N * w ^ N + B ^ N * w⁻¹ ^ N := by
  suffices h : ∀ N, (phi A B N).eval (A * w + B * w⁻¹) = A ^ N * w ^ N + B ^ N * w⁻¹ ^ N ∧
      (phi A B (N + 1)).eval (A * w + B * w⁻¹) = A ^ (N + 1) * w ^ (N + 1) + B ^ (N + 1) * w⁻¹ ^ (N + 1) from
    (h N).1
  intro N
  induction N with
  | zero => simp [phi]; norm_num
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [show n + 1 + 1 = n + 2 from rfl, phi, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, ih.1, ih.2]
    simp only [inv_pow]
    field_simp
    ring

theorem ellipsePath_eq (z₀ u : ℂ) (a b t : ℝ) :
    ellipsePath z₀ u a b t = z₀ + u * ((((a + b) / 2 : ℝ) : ℂ) * exp (t * I) +
      (((a - b) / 2 : ℝ) : ℂ) * (exp (t * I))⁻¹) := by
  rw [ellipsePath]
  push_cast
  rw [cos_exp, sin_exp]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem exists_omega (A B ζ : ℂ) (hA : A ≠ 0) (hB : B ≠ 0) :
    ∃ ω : ℂ, ω ≠ 0 ∧ A * ω + B * ω⁻¹ = ζ := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (ζ ^ 2 - 4 * A * B)
  set ω := (ζ + s) / (2 * A)
  have hq : A * ω ^ 2 - ζ * ω + B = 0 := by
    simp only [ω]; field_simp; linear_combination (-1:ℂ) * hs
  have hω : ω ≠ 0 := by
    intro h0; rw [h0] at hq; simp at hq; exact hB hq
  refine ⟨ω, hω, ?_⟩
  field_simp
  linear_combination hq

theorem arc_phi (z₀ u : ℂ) (a b : ℝ) (hu : ‖u‖ = 1) (N : ℕ) :
    arcLengthIntegral z₀ u a b (fun w => ((phi (((a + b) / 2 : ℝ) : ℂ) (((a - b) / 2 : ℝ) : ℂ) N).comp
      (Polynomial.C u⁻¹ * (Polynomial.X - Polynomial.C z₀))).eval w) =
      (((((a + b) / 2 : ℝ) : ℂ)) ^ N + (((a - b) / 2 : ℝ) : ℂ) ^ N) * rr a b N := by
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu
  unfold arcLengthIntegral
  have hpt : ∀ t : ℝ, ((phi (((a + b) / 2 : ℝ) : ℂ) (((a - b) / 2 : ℝ) : ℂ) N).comp
      (Polynomial.C u⁻¹ * (Polynomial.X - Polynomial.C z₀))).eval (ellipsePath z₀ u a b t) *
      ((‖deriv (ellipsePath z₀ u a b) t‖ : ℝ) : ℂ) =
      (((a + b) / 2 : ℝ) : ℂ) ^ N * ((rho a b t : ℂ) * exp ((N:ℂ) * (t * I))) +
      (((a - b) / 2 : ℝ) : ℂ) ^ N * ((rho a b t : ℂ) * exp (-(N:ℂ) * (t * I))) := by
    intro t
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_C, ellipsePath_eq,
      show u⁻¹ * (z₀ + u * ((((a + b) / 2 : ℝ) : ℂ) * exp (t * I) +
        (((a - b) / 2 : ℝ) : ℂ) * (exp (t * I))⁻¹) - z₀) =
        (((a + b) / 2 : ℝ) : ℂ) * exp (t * I) + (((a - b) / 2 : ℝ) : ℂ) * (exp (t * I))⁻¹ by
          field_simp; ring,
      phi_eval _ _ _ (Complex.exp_ne_zero _), norm_deriv_ellipsePath z₀ u a b t hu, exp_neg_nat,
      Complex.exp_nat_mul]
    simp only [rho, gg]
    ring
  simp only [hpt]
  have i1 : IntervalIntegrable (fun t : ℝ => (rho a b t : ℂ) * exp ((N:ℂ) * (t * I)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((Complex.continuous_ofReal.comp (continuous_rho a b)).mul (by fun_prop)).intervalIntegrable _ _
  have i2 := (continuous_rr_integrand a b N).intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  rw [intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, rr_symm]
  unfold rr
  ring

theorem rr_zero_ne (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : rr a b 0 ≠ 0 := by
  have h : rr a b 0 = ((∫ t in (0:ℝ)..2 * Real.pi, rho a b t : ℝ) : ℂ) := by
    unfold rr
    simp only [Nat.cast_zero, neg_zero, zero_mul, Complex.exp_zero, mul_one]
    exact intervalIntegral.integral_ofReal
  rw [h]
  have : 0 < ∫ t in (0:ℝ)..2 * Real.pi, rho a b t :=
    intervalIntegral.intervalIntegral_pos_of_pos ((continuous_rho a b).intervalIntegrable _ _)
      (fun t => Real.sqrt_pos.mpr (gg_pos a b t ha hb)) (by positivity)
  exact_mod_cast this.ne'

theorem rho_le (a b t : ℝ) (ha : 0 < a) (hb : 0 < b) : rho a b t ≤ a + b := by
  unfold rho gg
  rw [Real.sqrt_le_left (by linarith)]
  have h := Real.sin_sq_add_cos_sq t
  have s1 : Real.sin t ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.cos t)]
  have c1 : Real.cos t ^ 2 ≤ 1 := by nlinarith [sq_nonneg (Real.sin t)]
  have e1 := mul_le_mul_of_nonneg_left s1 (sq_nonneg a)
  have e2 := mul_le_mul_of_nonneg_left c1 (sq_nonneg b)
  rw [mul_pow, mul_pow]
  nlinarith [mul_pos ha hb]

theorem rr_bound (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (N : ℕ) :
    ‖rr a b N‖ ≤ (a + b) * (2 * Real.pi) := by
  unfold rr
  have := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := 2 * Real.pi) (C := a + b)
    (f := fun t : ℝ => (rho a b t : ℂ) * exp (-(N:ℂ) * (t * I))) (by
      intro t _
      rw [norm_mul, exp_neg_nat, norm_pow, norm_inv, Complex.norm_exp_ofReal_mul_I, inv_one, one_pow,
        mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (show 0 ≤ rho a b t from Real.sqrt_nonneg _)]
      exact rho_le a b t ha hb)
  rw [sub_zero, abs_of_pos (by positivity)] at this
  exact this

theorem outside_of_ge (A B : ℝ) (hBA : |B| < A) (ω : ℂ) (_hω : ω ≠ 0) (x y : ℝ)
    (he : (A:ℂ) * ω + (B:ℂ) * ω⁻¹ = (x:ℂ) + (y:ℂ) * I) (hxy : (x / (A + B)) ^ 2 + (y / (A - B)) ^ 2 < 1) :
    ‖ω‖ < 1 := by
  by_contra hge
  push Not at hge
  have hApB : 0 < A + B := by rw [abs_lt] at hBA; linarith
  have hAmB : 0 < A - B := by rw [abs_lt] at hBA; linarith
  set R := Complex.normSq ω with hR
  have hR1 : 1 ≤ R := by rw [hR, Complex.normSq_eq_norm_sq]; nlinarith
  have hRpos : 0 < R := by linarith
  have hre := congrArg Complex.re he
  have him := congrArg Complex.im he
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.inv_re,
    Complex.inv_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, sub_zero,
    mul_zero, mul_one, add_zero, zero_add, ← hR] at hre him
  set p := ω.re
  set q := ω.im
  have hpq : p ^ 2 + q ^ 2 = R := by rw [hR, Complex.normSq_apply]; ring
  have hx : x * R = p * (A * R + B) := by rw [← hre]; field_simp
  have hy : y * R = q * (A * R - B) := by rw [← him]; field_simp; ring
  have h1 : (A * R + B) ^ 2 ≥ R * (A + B) ^ 2 := by
    have : B ^ 2 < A ^ 2 := by nlinarith [abs_nonneg B, sq_abs B]
    have hm : 0 ≤ (R - 1) * (A ^ 2 * R - B ^ 2) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith [hm]
  have h2 : (A * R - B) ^ 2 ≥ R * (A - B) ^ 2 := by
    have : B ^ 2 < A ^ 2 := by nlinarith [abs_nonneg B, sq_abs B]
    have hm : 0 ≤ (R - 1) * (A ^ 2 * R - B ^ 2) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith [hm]
  have hx2 : (x / (A + B)) ^ 2 * R ≥ p ^ 2 := by
    have e : (x * R) ^ 2 = (p * (A * R + B)) ^ 2 := by rw [hx]
    have k1 : x ^ 2 * R * R ≥ p ^ 2 * R * (A + B) ^ 2 := by
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg p)
      nlinarith [e, this]
    have k2 : p ^ 2 * (A + B) ^ 2 ≤ x ^ 2 * R :=
      le_of_mul_le_mul_right (by linarith [k1]) hRpos
    rw [div_pow, div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ (by positivity)]
    linarith
  have hy2 : (y / (A - B)) ^ 2 * R ≥ q ^ 2 := by
    have e : (y * R) ^ 2 = (q * (A * R - B)) ^ 2 := by rw [hy]
    have k1 : y ^ 2 * R * R ≥ q ^ 2 * R * (A - B) ^ 2 := by
      have := mul_le_mul_of_nonneg_left h2 (sq_nonneg q)
      nlinarith [e, this]
    have k2 : q ^ 2 * (A - B) ^ 2 ≤ y ^ 2 * R :=
      le_of_mul_le_mul_right (by linarith [k1]) hRpos
    rw [div_pow, div_mul_eq_mul_div, ge_iff_le, le_div_iff₀ (by positivity)]
    linarith
  have := mul_lt_mul_of_pos_right hxy hRpos
  linarith

theorem omega_inside (A B : ℝ) (hBA : |B| < A) (hB : B ≠ 0) (x y : ℝ)
    (hxy : (x / (A + B)) ^ 2 + (y / (A - B)) ^ 2 < 1) :
    ∃ ω : ℂ, ω ≠ 0 ∧ (A:ℂ) * ω + (B:ℂ) * ω⁻¹ = (x:ℂ) + (y:ℂ) * I ∧ |B| / A < ‖ω‖ ∧ ‖ω‖ < 1 := by
  have hA : 0 < A := lt_of_le_of_lt (abs_nonneg B) hBA
  have hA' : (A:ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hB' : (B:ℂ) ≠ 0 := by exact_mod_cast hB
  obtain ⟨ω, hω, he⟩ := exists_omega (A:ℂ) (B:ℂ) ((x:ℂ) + (y:ℂ) * I) hA' hB'
  have h1 := outside_of_ge A B hBA ω hω x y he hxy
  set ω' : ℂ := (B:ℂ) / ((A:ℂ) * ω)
  have hω' : ω' ≠ 0 := div_ne_zero hB' (mul_ne_zero hA' hω)
  have he' : (A:ℂ) * ω' + (B:ℂ) * ω'⁻¹ = (x:ℂ) + (y:ℂ) * I := by
    rw [← he]; simp only [ω']; field_simp; ring
  have h2 := outside_of_ge A B hBA ω' hω' x y he' hxy
  refine ⟨ω, hω, he, ?_, h1⟩
  have hn : 0 < ‖ω‖ := norm_pos_iff.mpr hω
  simp only [ω', norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA] at h2
  rw [div_lt_one (by positivity)] at h2
  rw [div_lt_iff₀ hA]; linarith

theorem regroup {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ℂ) (l : ι → ℂ) (hS : ∀ i, l i ∈ S)
    (c : ι → ℂ) (N : ℕ) :
    ∑ i, c i * l i ^ N = ∑ ν ∈ S, (∑ i, if l i = ν then c i else 0) * ν ^ N := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq S (l i), if_pos (hS i)]

theorem hard (z₀ u : ℂ) (a b : ℝ) (hu : ‖u‖ = 1) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b)
    (hQ : IsArcLengthQuadratureDomain z₀ u a b) : False := by
  classical
  obtain ⟨n, z, c, hin, hc, hp⟩ := hQ
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu; exact zero_ne_one hu
  set A : ℝ := (a + b) / 2 with hA
  set B : ℝ := (a - b) / 2 with hB
  have hB0 : B ≠ 0 := by intro h; apply hab; linarith
  have hBA : |B| < A := by rw [abs_lt]; constructor <;> linarith
  have hApos : 0 < A := by linarith
  have hω : ∀ k, ∃ ω : ℂ, ω ≠ 0 ∧ u⁻¹ * (z k - z₀) = (A:ℂ) * ω + (B:ℂ) * ω⁻¹ ∧
      |B| / A < ‖ω‖ ∧ ‖ω‖ < 1 := by
    intro k
    obtain ⟨x, y, hz, hxy⟩ := hin k
    obtain ⟨ω, h0, he, h1, h2⟩ := omega_inside A B hBA hB0 x y (by
      rwa [show A + B = a by rw [hA, hB]; ring, show A - B = b by rw [hA, hB]; ring])
    refine ⟨ω, h0, ?_, h1, h2⟩
    rw [he, hz]; field_simp; ring
  choose ω hω0 hωe hω1 hω2 using hω
  have hs : ∀ N : ℕ, ((A:ℂ) ^ N + (B:ℂ) ^ N) * rr a b N =
      ∑ k, c k * (((A:ℂ) * ω k) ^ N + ((B:ℂ) * (ω k)⁻¹) ^ N) := by
    intro N
    rw [← arc_phi z₀ u a b hu N, hp]
    apply Finset.sum_congr rfl; intro k _
    rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_C, hωe k, phi_eval _ _ _ (hω0 k)]
    ring
  set S : Finset ℂ := (Finset.univ.image (fun k => (A:ℂ) * ω k)) ∪
    (Finset.univ.image (fun k => (B:ℂ) * (ω k)⁻¹)) with hS
  set d : ℂ → ℂ := fun ν => (∑ k, if (A:ℂ) * ω k = ν then c k else 0) +
    (∑ k, if (B:ℂ) * (ω k)⁻¹ = ν then c k else 0) with hd
  have hsS : ∀ N : ℕ, ((A:ℂ) ^ N + (B:ℂ) ^ N) * rr a b N = ∑ ν ∈ S, d ν * ν ^ N := by
    intro N
    rw [hs N]
    simp only [mul_add, Finset.sum_add_distrib, hd, add_mul]
    rw [regroup S (fun k => (A:ℂ) * ω k)
      (fun k => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))) c N,
      regroup S (fun k => (B:ℂ) * (ω k)⁻¹)
      (fun k => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))) c N]
  -- norms of the points
  have hSnorm : ∀ ν ∈ S, |B| < ‖ν‖ ∧ ‖ν‖ < A := by
    intro ν hν
    rw [hS, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hν
    rcases hν with ⟨k, _, rfl⟩ | ⟨k, _, rfl⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hApos]
      have := hω1 k; have := hω2 k
      rw [div_lt_iff₀ hApos] at *
      constructor <;> nlinarith
    · have hn : 0 < ‖ω k‖ := norm_pos_iff.mpr (hω0 k)
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, ← div_eq_mul_inv]
      have h1 := hω1 k; have h2 := hω2 k
      have hBp : 0 < |B| := abs_pos.mpr hB0
      constructor
      · rw [lt_div_iff₀ hn]; nlinarith
      · rw [div_lt_iff₀ hn]; rw [div_lt_iff₀ hApos] at h1; linarith
  set A2 : ℂ := (((a ^ 2 + b ^ 2) / 2 : ℝ) : ℂ) with hA2
  set AB : ℂ := (((a ^ 2 - b ^ 2) / 4 : ℝ) : ℂ) with hAB
  set α : ℂ → ℂ := fun ν => d ν * (A2 * (A:ℂ) ^ 2 * ν ^ 2 - AB * (A:ℂ) ^ 4 - AB * ν ^ 4) with hα
  set β : ℂ → ℂ := fun ν => d ν * (2 * A2 * (A:ℂ) ^ 2 * ν ^ 2 + AB * (A:ℂ) ^ 4 - 5 * AB * ν ^ 4)
    with hβ
  set e : ℕ → ℂ := fun N => (B:ℂ) ^ N * rr a b N with he
  have hid : ∀ N : ℕ, ∑ ν ∈ S, ((N:ℂ) * α ν + β ν) * ν ^ N =
      A2 * (A:ℂ) ^ 2 * ((N:ℂ) + 2) * e (N + 2) -
        AB * ((A:ℂ) ^ 4 * ((N:ℂ) - 1) * e N + ((N:ℂ) + 5) * e (N + 4)) := by
    intro N
    have hsum : ∑ ν ∈ S, ((N:ℂ) * α ν + β ν) * ν ^ N =
        A2 * (A:ℂ) ^ 2 * ((N:ℂ) + 2) * (∑ ν ∈ S, d ν * ν ^ (N + 2)) -
        AB * ((A:ℂ) ^ 4 * ((N:ℂ) - 1) * (∑ ν ∈ S, d ν * ν ^ N) +
          ((N:ℂ) + 5) * (∑ ν ∈ S, d ν * ν ^ (N + 4))) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro ν _
      simp only [hα, hβ]; ring
    rw [hsum, ← hsS, ← hsS, ← hsS]
    have hr := rr_rec a b ha hb N
    simp only [he]
    linear_combination (A:ℂ) ^ (N + 4) * hr
  set M : ℝ := (a + b) * (2 * Real.pi) with hM
  have hM0 : 0 ≤ M := by positivity
  have heb : ∀ N, ‖e N‖ ≤ |B| ^ N * M := by
    intro N
    simp only [he, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (rr_bound a b ha hb N) (by positivity)
  set K : ℝ := M * (3 * ‖A2‖ * A ^ 2 * B ^ 2 + ‖AB‖ * A ^ 4 + 6 * ‖AB‖ * B ^ 4) with hK
  have hbound : ∀ N : ℕ, N ≥ 1 → ‖∑ ν ∈ S, ((N:ℂ) * α ν + β ν) * ν ^ N‖ ≤ K * N * |B| ^ N := by
    intro N hN
    have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
    rw [hid N]
    have n1 : ‖(N:ℂ) + 2‖ ≤ 3 * N := by
      refine (norm_add_le _ _).trans ?_; simp; linarith
    have n2 : ‖(N:ℂ) - 1‖ ≤ N := by
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      push_cast; rw [add_sub_cancel_right, Complex.norm_natCast]; linarith
    have n3 : ‖(N:ℂ) + 5‖ ≤ 6 * N := by
      refine (norm_add_le _ _).trans ?_; simp; linarith
    have e2 := heb (N + 2)
    have e0 := heb N
    have e4 := heb (N + 4)
    have hBn : 0 ≤ |B| ^ N := by positivity
    have hB2 : |B| ^ 2 = B ^ 2 := sq_abs B
    have hB4 : |B| ^ 4 = B ^ 4 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]
    rw [pow_add] at e2 e4
    have hA2n : (0:ℝ) ≤ ‖A2‖ := norm_nonneg _
    have hABn : (0:ℝ) ≤ ‖AB‖ := norm_nonneg _
    have t1 : ‖A2 * (A:ℂ) ^ 2 * ((N:ℂ) + 2) * e (N + 2)‖ ≤ ‖A2‖ * A ^ 2 * (3 * N) * (|B| ^ N * B ^ 2 * M) := by
      have hAn : ‖(A:ℂ)‖ = A := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hApos]
      rw [norm_mul, norm_mul, norm_mul, norm_pow, hAn, ← hB2]
      gcongr
    have t2 : ‖(A:ℂ) ^ 4 * ((N:ℂ) - 1) * e N‖ ≤ A ^ 4 * N * (|B| ^ N * M) := by
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hApos]
      gcongr
    have t3 : ‖((N:ℂ) + 5) * e (N + 4)‖ ≤ 6 * N * (|B| ^ N * B ^ 4 * M) := by
      rw [norm_mul, ← hB4]
      gcongr
    calc ‖A2 * (A:ℂ) ^ 2 * ((N:ℂ) + 2) * e (N + 2) -
          AB * ((A:ℂ) ^ 4 * ((N:ℂ) - 1) * e N + ((N:ℂ) + 5) * e (N + 4))‖
        ≤ ‖A2 * (A:ℂ) ^ 2 * ((N:ℂ) + 2) * e (N + 2)‖ +
          ‖AB‖ * (‖(A:ℂ) ^ 4 * ((N:ℂ) - 1) * e N‖ + ‖((N:ℂ) + 5) * e (N + 4)‖) := by
          refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ ≤ ‖A2‖ * A ^ 2 * (3 * N) * (|B| ^ N * B ^ 2 * M) +
          ‖AB‖ * (A ^ 4 * N * (|B| ^ N * M) + 6 * N * (|B| ^ N * B ^ 4 * M)) := by
          gcongr
      _ = K * N * |B| ^ N := by rw [hK]; ring
  have hABne : AB ≠ 0 := by
    rw [hAB]
    have : (a ^ 2 - b ^ 2) / 4 ≠ 0 := by
      intro h
      have : (a - b) * (a + b) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact hab (by linarith)
      · linarith
    exact_mod_cast this
  have hd0 : ∀ μ ∈ S, d μ = 0 := by
    intro μ hμ
    obtain ⟨h1, h2⟩ := keyG S α β μ hμ |B| K (abs_nonneg B) (hSnorm μ hμ).1 1 hbound
    by_contra hdμ
    simp only [hα, hβ] at h1 h2
    have P0 := (mul_eq_zero.mp h1).resolve_left hdμ
    have Q0 := (mul_eq_zero.mp h2).resolve_left hdμ
    have h4 : AB * ((A:ℂ) ^ 4 - μ ^ 4) = 0 := by linear_combination (Q0 - 2 * P0) / 3
    have h5 : μ ^ 4 = (A:ℂ) ^ 4 := by
      have := (mul_eq_zero.mp h4).resolve_left hABne
      linear_combination -this
    have h6 : ‖μ‖ ^ 4 = A ^ 4 := by
      have := congrArg norm h5
      rwa [norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hApos] at this
    have h7 : ‖μ‖ ^ 4 < A ^ 4 := pow_lt_pow_left₀ (hSnorm μ hμ).2 (norm_nonneg _) (by norm_num)
    linarith
  have h0 := hsS 0
  rw [Finset.sum_eq_zero (fun ν hν => by rw [hd0 ν hν, zero_mul])] at h0
  simp only [pow_zero] at h0
  have : rr a b 0 = 0 := by linear_combination h0 / 2
  exact rr_zero_ne a b ha hb this

end OMA.S_mo_200408

theorem OMA.solution : type_of% @OMA.S_mo_200408.main := by
  intro z₀ u a b hu ha hb
  constructor
  · intro hQ
    by_contra hab
    exact OMA.S_mo_200408.hard z₀ u a b hu ha hb hab hQ
  · rintro rfl
    exact OMA.S_mo_200408.circle_case z₀ u a hu ha
