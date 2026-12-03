import OMAStatements.S_mo_402560

/- Independent second-order periodic energy proof. General calculus ingredients are from Mathlib.
   Supplied formal statement and related first-order example: @pankajarm, PR #130862. -/

open Set MeasureTheory
namespace D8PeriodicIdeal

theorem energy_zero (u v : ℝ → ℝ)
    (hu : ∀ x, HasDerivAt u (v x) x)
    (hv : ∀ x, HasDerivAt v (u x) x)
    (pu : Function.Periodic u 1) (pv : Function.Periodic v 1) : u = 0 := by
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have cv : Continuous v := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have cw : Continuous (fun x => v x * v x + u x * u x) := (cv.mul cv).add (cu.mul cu)
  funext t
  have he : (∫ x in t..t+1, v x * v x + u x * u x) = 0 := by
    have hi := intervalIntegral.integral_deriv_mul_eq_sub
      (a := t) (b := t+1) (u := u) (v := v)
      (fun x _ => hu x) (fun x _ => hv x)
      (cv.intervalIntegrable _ _) (cu.intervalIntegrable _ _)
    simpa only [pu t, pv t, sub_self] using hi
  by_contra hn
  have hp : 0 < u t * u t := mul_self_pos.mpr hn
  have hpos := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ : ℝ => (0 : ℝ)) (g := fun x => v x * v x + u x * u x)
    (a := t) (b := t+1) (by linarith)
    continuous_const.continuousOn cw.continuousOn
    (fun x _ => add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
    ⟨t, ⟨le_rfl, by linarith⟩, by nlinarith [mul_self_nonneg (v t)]⟩
  simp only [intervalIntegral.integral_zero, he] at hpos
  exact (lt_irrefl 0) hpos

theorem periodic_deriv {f : ℝ → ℂ} (hp : Function.Periodic f 1) :
    Function.Periodic (deriv f) 1 := by
  intro x
  have he : (fun y => f (y + 1)) = f := funext hp
  have hd := congrArg (fun h : ℝ → ℂ => deriv h x) he
  simpa only [deriv_comp_add_const] using hd

theorem periodic_ode_zero (f : ℝ → ℂ)
    (d0 : Differentiable ℝ f) (d1 : Differentiable ℝ (deriv f))
    (hp : Function.Periodic f 1) (he : ∀ t, deriv (deriv f) t = f t) : f = 0 := by
  have hz (L : ℂ →L[ℝ] ℝ) : (fun t => L (f t)) = 0 := by
    apply energy_zero (fun t => L (f t)) (fun t => L (deriv f t))
    · intro t
      exact L.hasFDerivAt.comp_hasDerivAt t (d0 t).hasDerivAt
    · intro t
      rw [← he t]
      exact L.hasFDerivAt.comp_hasDerivAt t (d1 t).hasDerivAt
    · intro t
      change L (f (t + 1)) = L (f t)
      rw [hp t]
    · intro t
      change L (deriv f (t + 1)) = L (deriv f t)
      rw [periodic_deriv hp t]
  funext t
  apply Complex.ext
  · exact congrFun (hz Complex.reCLM) t
  · exact congrFun (hz Complex.imCLM) t

open Polynomial
noncomputable def P : Polynomial ℂ := X ^ 2 - 1
noncomputable def J : Ideal (Polynomial ℂ) := Ideal.span {P}

theorem proper : J ≠ ⊤ := by
  have hle : J ≤ RingHom.ker (Polynomial.evalRingHom (1 : ℂ)) := by
    apply Ideal.span_le.mpr
    intro p hp
    have hp' : p = P := Set.mem_singleton_iff.mp hp
    subst p
    simp [P, RingHom.mem_ker]
  intro h
  have hbad := hle (show (1 : Polynomial ℂ) ∈ J by rw [h]; trivial)
  simpa using hbad

theorem full_target : ∃ J : Ideal (Polynomial ℂ), J ≠ ⊤ ∧
    ∀ f : ℝ → ℂ, (∀ n : ℕ, ContDiff ℝ n f) → Function.Periodic f 1 →
      (∀ P ∈ J, ∀ t : ℝ,
        ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * iteratedDeriv i f t = 0) →
      f = 0 := by
  refine ⟨J, proper, ?_⟩
  intro f hf hp ha
  have hd0 : Differentiable ℝ f := (hf 1).differentiable (by norm_num)
  have hd1 : Differentiable ℝ (deriv f) := by
    simpa only [iteratedDeriv_one] using (hf 2).differentiable_iteratedDeriv' 1
  apply periodic_ode_zero f hd0 hd1 hp
  intro t
  have hmem : P ∈ J := Ideal.subset_span (Set.mem_singleton P)
  have h0 := ha P hmem t
  have hdeg : P.natDegree = 2 := by
    rw [P, Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp)]
    simp
  rw [hdeg] at h0
  norm_num [P, Finset.sum_range_succ, Polynomial.coeff_sub, Polynomial.coeff_one,
    iteratedDeriv_succ] at h0
  linear_combination h0

end D8PeriodicIdeal

theorem OMA.solution : type_of% @OMA.S_mo_402560.main :=
  D8PeriodicIdeal.full_target
