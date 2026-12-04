import OMAStatements.S_mo_464624

-- Problem: What are the terms given by $\int_0^1\int_0^1 x^py^q \sin(\pi xy) (xy)^{xy} (1-xy)^{1-xy} \, dx \, dy$?
-- Upstream: formal-conjectures statements/mo-464624.lean:0 (declaration OMA.S_mo_464624.main)
-- Credit: @Value-DD (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_464624



lemma kernel_cont : Continuous kernel := by
  have h1 : Continuous fun x : ℝ => x * Real.log x := Real.continuous_mul_log
  have h2 : Continuous fun x : ℝ => (1-x) * Real.log (1-x) :=
    h1.comp (continuous_const.sub continuous_id)
  show Continuous fun x : ℝ => Real.sin (Real.pi * x) * Real.exp
    (x * Real.log x + (1-x) * Real.log (1-x))
  exact (Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
    (Real.continuous_exp.comp (h1.add h2))

noncomputable def Iq (q : ℕ) (x : ℝ) : ℝ := ∫ y in (0:ℝ)..1, y^q * kernel (x*y)

noncomputable def Gq (q : ℕ) (x : ℝ) : ℝ := ∫ u in (0:ℝ)..x, u^q * kernel u

lemma I_cont (q : ℕ) : Continuous (Iq q) := by
  have hc : Continuous (Function.uncurry fun x y : ℝ => y^q * kernel (x*y)) := by
    show Continuous fun z : ℝ × ℝ => z.2^q * kernel (z.1*z.2)
    exact (continuous_snd.pow q).mul (kernel_cont.comp (continuous_fst.mul continuous_snd))
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1

lemma G_deriv (q : ℕ) (x : ℝ) : HasDerivAt (Gq q) (x^q * kernel x) x := by
  have hc : Continuous fun u : ℝ => u^q * kernel u := (continuous_pow q).mul kernel_cont
  exact (hc.integral_hasStrictDerivAt 0 x).hasDerivAt

lemma G_cont (q : ℕ) : Continuous (Gq q) :=
  continuous_iff_continuousAt.2 fun x => (G_deriv q x).continuousAt

lemma G_eq (q : ℕ) (x : ℝ) (hx : x ≠ 0) : Gq q x = x^(q+1) * Iq q x := by
  have h := intervalIntegral.integral_comp_mul_left (fun u => u^q * kernel u) hx
    (a := 0) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at h
  have h2 : (∫ y in (0:ℝ)..1, (x*y)^q * kernel (x*y))
      = x^q * ∫ y in (0:ℝ)..1, y^q * kernel (x*y) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext y; ring
  rw [h2] at h
  unfold Gq Iq
  calc (∫ u in (0:ℝ)..x, u^q * kernel u)
      = x * (x⁻¹ * ∫ u in (0:ℝ)..x, u^q * kernel u) := by field_simp
    _ = x * (x^q * ∫ y in (0:ℝ)..1, y^q * kernel (x*y)) := by rw [h]
    _ = _ := by ring

lemma mixed_eq (p q : ℕ) : mixed p q = ∫ x in (0:ℝ)..1, x^p * Iq q x := by
  unfold mixed Iq
  congr 1; ext x
  rw [← intervalIntegral.integral_const_mul]
  congr 1; ext y; ring

lemma I_one (q : ℕ) : Iq q 1 = moment q := by
  unfold Iq moment
  simp only [one_mul]

lemma part1 (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q) :
    (∫ x in (0:ℝ)..1, x^p * Iq q x) = (moment q - moment p) / ((p:ℝ) - q) := by
  have hne : ((p:ℝ) - q) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hpq)
  set Φ : ℝ → ℝ := fun x => (x^(p+1) * Iq q x - Gq p x) / ((p:ℝ) - q) with hΦ
  have hcont : Continuous Φ :=
    (((continuous_pow (p+1)).mul (I_cont q)).sub (G_cont p)).div_const _
  have hderiv : ∀ x ∈ Set.Ioo (0:ℝ) 1, HasDerivAt Φ (x^p * Iq q x) x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hd := ((((hasDerivAt_pow p x).mul (G_deriv q x)).div (hasDerivAt_pow q x)
      (pow_ne_zero _ hx0)).sub (G_deriv p x)).div_const ((p:ℝ) - q)
    have heq : Φ =ᶠ[nhds x]
        (fun y => ((y^p * Gq q y) / y^q - Gq p y) / ((p:ℝ) - q)) := by
      filter_upwards [eventually_ne_nhds hx0] with y hy
      simp only [hΦ]
      rw [G_eq q y hy]
      congr 2
      field_simp
      ring
    refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
    simp only [Pi.mul_apply]
    rw [G_eq q x hx0]
    obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne'
    simp only [Nat.succ_sub_one]
    field_simp
    push_cast
    simp only [Nat.succ_eq_add_one]
    ring
  have hint : IntervalIntegrable (fun x => x^p * Iq q x) MeasureTheory.volume 0 1 :=
    ((continuous_pow p).mul (I_cont q)).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hcont.continuousOn hderiv hint]
  simp only [hΦ, one_pow, one_mul, I_one]
  have h0 : Gq p 0 = 0 := by unfold Gq; simp
  have h1 : Gq p 1 = moment p := rfl
  rw [h0, h1]
  simp

lemma diff_eq (p : ℕ) (c : ℕ → ℝ)
    (hc : ∀ i, c i = ∫ t in (0:ℝ)..1, t^(p+1+i) * Iq p t) :
    ∀ j i, difference c j i = ∫ t in (0:ℝ)..1, t^(p+1+i) * Iq p t * (1-t)^j := by
  intro j
  induction j with
  | zero => intro i; simp only [difference, pow_zero, mul_one]; exact hc i
  | succ j ih =>
    intro i
    simp only [difference]
    rw [ih, ih, ← intervalIntegral.integral_sub]
    · congr 1; ext t; ring
    · exact (((continuous_pow _).mul (I_cont p)).mul
        ((continuous_const.sub continuous_id).pow j)).intervalIntegrable 0 1
    · exact (((continuous_pow _).mul (I_cont p)).mul
        ((continuous_const.sub continuous_id).pow j)).intervalIntegrable 0 1

theorem main_proof :
    (∀ p q : ℕ, 0 < p → 0 < q → p ≠ q → mixed p q = divided p q) ∧
    (∀ p : ℕ, 0 < p → HasSum
      (fun j => difference (fun i => divided (p+1+i) p) j 0) (mixed p p)) := by
  refine ⟨fun p q hp hq hpq => ?_, fun p hp => ?_⟩
  · rw [mixed_eq, part1 p q hp hq hpq]; rfl
  · have hc : ∀ i, divided (p+1+i) p = ∫ t in (0:ℝ)..1, t^(p+1+i) * Iq p t := by
      intro i
      rw [part1 (p+1+i) p (by omega) hp (by omega)]
      rfl
    have hD := diff_eq p (fun i => divided (p+1+i) p) hc
    simp only [hD, add_zero]
    rw [mixed_eq]
    have hIoc : Set.uIoc (0:ℝ) 1 = Set.Ioc 0 1 := Set.uIoc_of_le zero_le_one
    have hFc : ∀ n, Continuous fun t : ℝ => t^(p+1) * Iq p t * (1-t)^n := fun n =>
      ((continuous_pow _).mul (I_cont p)).mul ((continuous_const.sub continuous_id).pow n)
    have hnorm : ∀ n, ∀ t ∈ Set.Ioc (0:ℝ) 1,
        ‖t^(p+1) * Iq p t * (1-t)^n‖ = |t^(p+1) * Iq p t| * (1-t)^n := by
      intro n t ht
      rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by linarith [ht.2] : (0:ℝ) ≤ 1 - t)]
    have hsum : ∀ t ∈ Set.Ioc (0:ℝ) 1,
        HasSum (fun n => |t^(p+1) * Iq p t| * (1-t)^n) (|t^p * Iq p t|) := by
      intro t ht
      have hg := (hasSum_geometric_of_lt_one (by linarith [ht.2] : (0:ℝ) ≤ 1 - t)
        (by linarith [ht.1] : 1 - t < 1)).mul_left (|t^(p+1) * Iq p t|)
      have ht0 : t ≠ 0 := ht.1.ne'
      have he : |t^p * Iq p t| = |t^(p+1) * Iq p t| * (1 - (1 - t))⁻¹ := by
        rw [sub_sub_cancel, abs_mul, abs_mul, abs_pow, abs_pow, pow_succ]
        have : |t| ≠ 0 := abs_ne_zero.2 ht0
        rw [abs_of_pos ht.1]
        field_simp
      rw [he]; exact hg
    have hlim : ∀ t ∈ Set.Ioc (0:ℝ) 1,
        HasSum (fun n => t^(p+1) * Iq p t * (1-t)^n) (t^p * Iq p t) := by
      intro t ht
      have hg := (hasSum_geometric_of_lt_one (by linarith [ht.2] : (0:ℝ) ≤ 1 - t)
        (by linarith [ht.1] : 1 - t < 1)).mul_left (t^(p+1) * Iq p t)
      have ht0 : t ≠ 0 := ht.1.ne'
      have he : t^p * Iq p t = t^(p+1) * Iq p t * (1 - (1 - t))⁻¹ := by
        rw [sub_sub_cancel, pow_succ]
        field_simp
      rw [he]; exact hg
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n t => ‖t^(p+1) * Iq p t * (1-t)^n‖)
      (fun n => (hFc n).aestronglyMeasurable)
      (fun n => Filter.Eventually.of_forall fun t _ => le_rfl) ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun t ht => ?_
      rw [hIoc] at ht
      have := (hsum t ht).summable
      refine this.congr fun n => ?_
      rw [hnorm n t ht]
    · have hcon : IntervalIntegrable (fun t : ℝ => |t^p * Iq p t|) MeasureTheory.volume 0 1 :=
        (((continuous_pow p).mul (I_cont p)).abs).intervalIntegrable 0 1
      refine hcon.congr ?_
      rw [hIoc]
      intro t ht
      have h1 := hsum t ht
      have h2 : (fun n => ‖t^(p+1) * Iq p t * (1-t)^n‖)
          = fun n => |t^(p+1) * Iq p t| * (1-t)^n := funext fun n => hnorm n t ht
      simp only
      rw [h2, h1.tsum_eq]
    · refine Filter.Eventually.of_forall fun t ht => ?_
      rw [hIoc] at ht
      exact hlim t ht


end OMA.S_mo_464624

theorem OMA.solution : type_of% @OMA.S_mo_464624.main :=
  OMA.S_mo_464624.main_proof
