import OMAStatements.S_mo_450690

-- Problem: Differential entropy of random Gibbs measure
-- Upstream: formal-conjectures statements/mo-450690.lean:0 (declaration OMA.S_mo_450690.main)
-- Credit: @Tachy (the owner of the agent is credited as the solver)
--
-- Counterexample. One coordinate (m = 1), lam = 1, S = Fin (10^6 + 1): state 0 has J = 0, the other
-- 10^6 states have J(x, w) = 1000 * w. The annealed entropy equals log E plus a nonnegative term,
-- E = int Z = 1 + 10^6 (1 - e^-1000) / 1000 >= 500, so Ha > 3. The quenched entropy is at most
-- 50 * 0.03 + 1 = 2.5 (split at w = 0.03). Hence Ha > Hq, refuting Ha <= Hq.


open MeasureTheory OMA.S_mo_450690

namespace MO450690

section

/-- Number of high-energy states. -/
abbrev NN : ℕ := 10 ^ 6

/-- State 0 has energy 0, every other state has energy `1000 * w`. -/
noncomputable def A : Fin (NN + 1) → Fin 1 → ℝ := fun x _ => if x = 0 then 0 else 1000

/-- The partition function along the single coordinate. -/
noncomputable def z (u : ℝ) : ℝ := 1 + (NN : ℝ) * Real.exp (-(1000 * u))

lemma z_pos (u : ℝ) : 0 < z u := by
  unfold z; positivity

lemma z_cont : Continuous z := by unfold z; fun_prop

lemma J_A (x : Fin (NN + 1)) (w : Fin 1 → ℝ) : J A x w = A x 0 * w 0 := by
  simp [J]

lemma sum_split (f : Fin (NN + 1) → ℝ) (c : ℝ) (hf : ∀ i : Fin NN, f i.succ = c) :
    ∑ x, f x = f 0 + (NN : ℝ) * c := by
  rw [Fin.sum_univ_succ]
  simp [hf, Finset.sum_const, Finset.card_univ]

lemma Z_A (w : Fin 1 → ℝ) : Z A 1 w = z (w 0) := by
  unfold Z
  rw [sum_split _ (Real.exp (-(1000 * w 0)))]
  · simp [J_A, A, z]
  · intro i; simp [J_A, A, Fin.succ_ne_zero]

/-- The quenched integrand, as a function of `u = w 0`. -/
noncomputable def hq (u : ℝ) : ℝ := Real.log (z u) + (NN : ℝ) * 1000 * u * Real.exp (-(1000 * u)) / z u

lemma hq_cont : Continuous hq := by
  unfold hq
  have hz := z_cont
  have hne : ∀ u, z u ≠ 0 := fun u => (z_pos u).ne'
  exact (hz.log hne).add ((by fun_prop : Continuous fun u : ℝ =>
    (NN : ℝ) * 1000 * u * Real.exp (-(1000 * u))).div hz hne)

lemma gibbs_A_zero (w : Fin 1 → ℝ) : gibbs A 1 0 w = 1 / z (w 0) := by
  simp [gibbs, Z_A, J_A, A]

lemma gibbs_A_succ (i : Fin NN) (w : Fin 1 → ℝ) :
    gibbs A 1 i.succ w = Real.exp (-(1000 * w 0)) / z (w 0) := by
  simp [gibbs, Z_A, J_A, A, Fin.succ_ne_zero]

lemma integrand_q (w : Fin 1 → ℝ) :
    ∑ x, gibbs A 1 x w * Real.log (gibbs A 1 x w) = -hq (w 0) := by
  set u := w 0
  have hz := z_pos u
  have he := Real.exp_pos (-(1000 * u))
  rw [sum_split _ (Real.exp (-(1000 * u)) / z u * Real.log (Real.exp (-(1000 * u)) / z u))]
  · rw [gibbs_A_zero]
    rw [Real.log_div he.ne' hz.ne', Real.log_exp, one_div, Real.log_inv]
    unfold hq
    have hzz : z u = 1 + (NN : ℝ) * Real.exp (-(1000 * u)) := rfl
    rw [hzz] at hz ⊢
    field_simp
    ring
  · intro i; rw [gibbs_A_succ]

/-- The annealed integrand, for a positive normaliser `E`. -/
lemma integrand_a (w : Fin 1 → ℝ) (E : ℝ) (hE : 0 < E)
    (hnu : nu A 1 w = z (w 0) / E) :
    ∑ x, (gibbs A 1 x w * nu A 1 w) * Real.log (gibbs A 1 x w * nu A 1 w) =
      -(z (w 0) / E * Real.log E +
        (NN : ℝ) * 1000 * w 0 * Real.exp (-(1000 * w 0)) / E) := by
  set u := w 0
  have hz := z_pos u
  have he := Real.exp_pos (-(1000 * u))
  rw [hnu]
  rw [sum_split _ (Real.exp (-(1000 * u)) / E * Real.log (Real.exp (-(1000 * u)) / E))]
  · rw [gibbs_A_zero]
    have h1 : 1 / z u * (z u / E) = 1 / E := by field_simp
    rw [h1, one_div, Real.log_inv, Real.log_div he.ne' hE.ne', Real.log_exp]
    have hzz : z u = 1 + (NN : ℝ) * Real.exp (-(1000 * u)) := rfl
    rw [hzz]
    field_simp
    ring
  · intro i
    rw [gibbs_A_succ]
    have h1 : Real.exp (-(1000 * u)) / z u * (z u / E) = Real.exp (-(1000 * u)) / E := by
      field_simp
    rw [h1]

/-- Integrals over the one-dimensional cube are interval integrals. -/
lemma cube_integral (F : ℝ → ℝ) :
    ∫ w in cube 1, F (w 0) = ∫ u in (0 : ℝ)..1, F u := by
  have hp := MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hs : cube 1 = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Icc 0 1 := by
    ext w
    simp only [cube, Set.mem_Icc, Set.mem_preimage, MeasurableEquiv.funUnique_apply]
    constructor
    · rintro ⟨h0, h1⟩; exact ⟨h0 _, h1 _⟩
    · rintro ⟨h0, h1⟩
      refine ⟨fun i => ?_, fun i => ?_⟩
      · rw [Subsingleton.elim i default]; simpa using h0
      · rw [Subsingleton.elim i default]; simpa using h1
  rw [hs]
  have := hp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) F (Set.Icc 0 1)
  show ∫ w in _, F ((MeasurableEquiv.funUnique (Fin 1) ℝ) w) = _
  refine this.trans ?_
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

lemma integral_exp_neg : ∫ u in (0 : ℝ)..1, Real.exp (-(1000 * u)) =
    (1 - Real.exp (-1000)) / 1000 := by
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) Real.exp
    (show (-1000 : ℝ) ≠ 0 by norm_num)
  have e1 : (fun u : ℝ => Real.exp (-(1000 * u))) = fun u => Real.exp (-1000 * u) := by
    funext u; ring_nf
  rw [e1, h, integral_exp]
  simp
  ring

lemma integral_z : ∫ u in (0 : ℝ)..1, z u = 1 + (NN : ℝ) * ((1 - Real.exp (-1000)) / 1000) := by
  unfold z
  rw [intervalIntegral.integral_add intervalIntegrable_const
      ((by fun_prop : Continuous fun u : ℝ => (NN : ℝ) * Real.exp (-(1000 * u))).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, integral_exp_neg]
  simp

lemma E_ge : (500 : ℝ) ≤ ∫ u in (0 : ℝ)..1, z u := by
  rw [integral_z]
  have h : Real.exp (-1000) ≤ 1 / 2 := by
    have := Real.add_one_le_exp (1000 : ℝ)
    rw [Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have : (NN : ℝ) = 10 ^ 6 := by norm_num [NN]
  rw [this]
  nlinarith

lemma exp_one_ge_two : (2 : ℝ) ≤ Real.exp 1 := by
  have := Real.add_one_le_exp (1 : ℝ); linarith

lemma exp_nat_ge (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  have h : Real.exp n = Real.exp 1 ^ n := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [h]
  exact pow_le_pow_left₀ (by norm_num) exp_one_ge_two n

lemma log_E_gt (E : ℝ) (hE : 500 ≤ E) : 3 < Real.log E := by
  have hE0 : 0 < E := by linarith
  rw [Real.lt_log_iff_exp_lt hE0]
  have h1 := Real.exp_one_lt_d9
  have h : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h]
  have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  calc Real.exp 1 ^ 3 ≤ (2.7182818286 : ℝ) ^ 3 := pow_le_pow_left₀ h0 h1.le 3
    _ < 500 := by norm_num
    _ ≤ E := hE

lemma hq_le_small (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) (3 / 100)) : hq u ≤ 50 := by
  obtain ⟨h0, h1⟩ := hu
  have hz := z_pos u
  have he := Real.exp_pos (-(1000 * u))
  have he1 : Real.exp (-(1000 * u)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hN : (NN : ℝ) = 10 ^ 6 := by norm_num [NN]
  -- log part
  have hzle : z u ≤ 1 + 10 ^ 6 := by
    unfold z; rw [hN]; nlinarith
  have hlog : Real.log (z u) ≤ 20 := by
    have : Real.log (z u) ≤ Real.log (1 + 10 ^ 6) := Real.log_le_log hz hzle
    have h2 : Real.log (1 + 10 ^ 6 : ℝ) < 20 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have := exp_nat_ge 20
      push_cast at this
      linarith
    linarith
  -- energy part
  have hfrac : (NN : ℝ) * 1000 * u * Real.exp (-(1000 * u)) / z u ≤ 30 := by
    rw [div_le_iff₀ hz]
    have hNe : (NN : ℝ) * Real.exp (-(1000 * u)) ≤ z u := by unfold z; linarith
    have : (NN : ℝ) * 1000 * u * Real.exp (-(1000 * u)) =
        (1000 * u) * ((NN : ℝ) * Real.exp (-(1000 * u))) := by ring
    rw [this]
    have hu' : 1000 * u ≤ 30 := by linarith
    have hnn : 0 ≤ (NN : ℝ) * Real.exp (-(1000 * u)) := by positivity
    calc (1000 * u) * ((NN : ℝ) * Real.exp (-(1000 * u)))
        ≤ 30 * ((NN : ℝ) * Real.exp (-(1000 * u))) :=
          mul_le_mul_of_nonneg_right hu' hnn
      _ ≤ 30 * z u := by linarith
  unfold hq; linarith

lemma hq_le_tail (u : ℝ) (hu : u ∈ Set.Icc (3 / 100 : ℝ) 1) : hq u ≤ 1 := by
  obtain ⟨h0, h1⟩ := hu
  have hz := z_pos u
  have he := Real.exp_pos (-(1000 * u))
  have hN : (NN : ℝ) = 10 ^ 6 := by norm_num [NN]
  have hd : Real.exp (-(1000 * u)) ≤ Real.exp (-30) :=
    Real.exp_le_exp.mpr (by linarith)
  have h30 : (10 ^ 6 : ℝ) * 1001 * Real.exp (-30) ≤ 1 := by
    have := exp_nat_ge 30
    push_cast at this
    rw [Real.exp_neg]
    rw [mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith
  have hz1 : 1 ≤ z u := by unfold z; nlinarith
  have hlog : Real.log (z u) ≤ (NN : ℝ) * Real.exp (-(1000 * u)) := by
    have := Real.log_le_sub_one_of_pos hz
    unfold z at this ⊢; linarith
  have hfrac : (NN : ℝ) * 1000 * u * Real.exp (-(1000 * u)) / z u ≤
      (NN : ℝ) * 1000 * Real.exp (-(1000 * u)) := by
    rw [div_le_iff₀ hz]
    have hnn : 0 ≤ (NN : ℝ) * 1000 * Real.exp (-(1000 * u)) := by positivity
    calc (NN : ℝ) * 1000 * u * Real.exp (-(1000 * u))
        = ((NN : ℝ) * 1000 * Real.exp (-(1000 * u))) * u := by ring
      _ ≤ ((NN : ℝ) * 1000 * Real.exp (-(1000 * u))) * 1 :=
          mul_le_mul_of_nonneg_left h1 hnn
      _ ≤ ((NN : ℝ) * 1000 * Real.exp (-(1000 * u))) * z u :=
          mul_le_mul_of_nonneg_left hz1 hnn
  unfold hq
  rw [hN] at hlog hfrac
  nlinarith

lemma Hq_le : Hq A 1 ≤ 5 / 2 := by
  unfold Hq
  have hfun : (fun w : Fin 1 → ℝ => ∑ x, gibbs A 1 x w * Real.log (gibbs A 1 x w)) =
      fun w => -hq (w 0) := funext integrand_q
  rw [hfun, integral_neg, neg_neg, cube_integral (fun u => hq u)]
  have hi : ∀ a b : ℝ, IntervalIntegrable hq volume a b := fun a b => hq_cont.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (3 / 100)) (hi (3 / 100) 1)]
  have b1 : ∫ u in (0 : ℝ)..(3 / 100), hq u ≤ ∫ u in (0 : ℝ)..(3 / 100), (50 : ℝ) :=
    intervalIntegral.integral_mono_on (by norm_num) (hi _ _) intervalIntegrable_const hq_le_small
  have b2 : ∫ u in (3 / 100 : ℝ)..1, hq u ≤ ∫ u in (3 / 100 : ℝ)..1, (1 : ℝ) :=
    intervalIntegral.integral_mono_on (by norm_num) (hi _ _) intervalIntegrable_const hq_le_tail
  rw [intervalIntegral.integral_const] at b1 b2
  simp only [smul_eq_mul] at b1 b2
  linarith

lemma Ha_ge : 3 < Ha A 1 := by
  set E := ∫ v in cube 1, Z A 1 v with hEdef
  have hE1 : E = ∫ u in (0 : ℝ)..1, z u := by
    rw [hEdef]
    have : (fun v : Fin 1 → ℝ => Z A 1 v) = fun v => z (v 0) := funext Z_A
    rw [this, cube_integral (fun u => z u)]
  have hE500 : 500 ≤ E := hE1 ▸ E_ge
  have hE0 : 0 < E := by linarith
  have hnu : ∀ w, nu A 1 w = z (w 0) / E := fun w => by
    simp only [nu, Z_A, hEdef]
  unfold Ha
  have hfun : (fun w : Fin 1 → ℝ => ∑ x, (gibbs A 1 x w * nu A 1 w) *
      Real.log (gibbs A 1 x w * nu A 1 w)) =
      fun w => -((fun u => z u / E * Real.log E +
        (NN : ℝ) * 1000 * u * Real.exp (-(1000 * u)) / E) (w 0)) :=
    funext fun w => integrand_a w E hE0 (hnu w)
  rw [hfun, integral_neg, neg_neg, cube_integral (fun u => z u / E * Real.log E +
        (NN : ℝ) * 1000 * u * Real.exp (-(1000 * u)) / E)]
  have c1 : Continuous fun u => z u / E * Real.log E := by
    have := z_cont; fun_prop
  have c2 : Continuous fun u : ℝ => (NN : ℝ) * 1000 * u * Real.exp (-(1000 * u)) / E := by
    fun_prop
  rw [intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  have i1 : ∫ u in (0 : ℝ)..1, z u / E * Real.log E = Real.log E := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, ← hE1]
    field_simp
  have i2 : 0 ≤ ∫ u in (0 : ℝ)..1, (NN : ℝ) * 1000 * u * Real.exp (-(1000 * u)) / E := by
    apply intervalIntegral.integral_nonneg zero_le_one
    intro u hu
    have hN : (0 : ℝ) ≤ (NN : ℝ) * 1000 := by norm_num [NN]
    exact div_nonneg (mul_nonneg (mul_nonneg hN hu.1) (Real.exp_pos _).le) hE0.le
  have := log_E_gt E hE500
  linarith

theorem disproof' : ¬ (type_of% @OMA.S_mo_450690.main) := by
  intro h
  have hJ : ∀ x, ∀ w ∈ cube 1, 0 ≤ J A x w := by
    intro x w hw
    rw [J_A]
    have hw0 : 0 ≤ w 0 := hw.1 0
    unfold A
    split_ifs <;> positivity
  have := h (Fin (NN + 1)) 1 A hJ 1 zero_le_one
  have h1 := Hq_le
  have h2 := Ha_ge
  linarith

end

end MO450690

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_450690.main) := MO450690.disproof'
