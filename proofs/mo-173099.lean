import OMAStatements.S_mo_173099

open OMA.S_mo_173099 Filter Topology

namespace OMA.X_mo_173099

noncomputable def p (κ : ℝ) (t : ℝ) : ℝ := (besselI0 κ)⁻¹ * Real.exp (κ * Real.cos t)

noncomputable def F (κ : ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, p κ t

theorem I0_pos (κ : ℝ) : 0 < besselI0 κ := by
  unfold besselI0
  apply mul_pos (inv_pos.mpr (by positivity))
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact (by fun_prop : Continuous fun t => Real.exp (κ * Real.cos t)).intervalIntegrable _ _
  · intro t _; positivity
  · positivity

theorem p_cont (κ : ℝ) : Continuous (p κ) := by unfold p; fun_prop

theorem p_pos (κ t : ℝ) : 0 < p κ t := by
  unfold p; have := I0_pos κ; positivity

theorem F_hasDeriv (κ x : ℝ) : HasDerivAt (F κ) (p κ x) x :=
  ((p_cont κ).integral_hasStrictDerivAt 0 x).hasDerivAt

theorem p_periodic (κ : ℝ) : Function.Periodic (p κ) (2 * Real.pi) := by
  intro t; simp [p, Real.cos_add_two_pi]

theorem int_period (κ : ℝ) : ∫ t in (0 : ℝ)..(2 * Real.pi), p κ t = 2 * Real.pi := by
  unfold p
  rw [intervalIntegral.integral_const_mul]
  have h := I0_pos κ
  unfold besselI0 at h ⊢
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hI : 0 < ∫ t in (0 : ℝ)..(2 * Real.pi), Real.exp (κ * Real.cos t) :=
    (pos_iff_pos_of_mul_pos h).mp (inv_pos.mpr hpi)
  field_simp

theorem F_period (κ x : ℝ) : F κ (x + 2 * Real.pi) = F κ x + 2 * Real.pi := by
  unfold F
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := x)
    ((p_cont κ).intervalIntegrable _ _) ((p_cont κ).intervalIntegrable _ _)]
  rw [(p_periodic κ).intervalIntegral_add_eq x 0, zero_add, int_period]

theorem F_mono (κ : ℝ) : StrictMono (F κ) :=
  strictMono_of_deriv_pos fun x => by rw [(F_hasDeriv κ x).deriv]; exact p_pos κ x

theorem F_cont (κ : ℝ) : Continuous (F κ) :=
  continuous_iff_continuousAt.mpr fun x => (F_hasDeriv κ x).continuousAt

theorem F_nat (κ : ℝ) (n : ℕ) : F κ (n * (2 * Real.pi)) = n * (2 * Real.pi) := by
  induction n with
  | zero => simp [F]
  | succ n ih => push_cast; rw [add_mul, one_mul, F_period, ih]

theorem F_negnat (κ : ℝ) (n : ℕ) : F κ (-(n * (2 * Real.pi))) = -(n * (2 * Real.pi)) := by
  induction n with
  | zero => simp [F]
  | succ n ih =>
    have := F_period κ (-((n + 1 : ℕ) * (2 * Real.pi)))
    push_cast at this ⊢
    rw [show -((n + 1) * (2 * Real.pi)) + 2 * Real.pi = -(n * (2 * Real.pi)) by ring, ih] at this
    linarith

theorem F_surj (κ : ℝ) : Function.Surjective (F κ) := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  apply (F_cont κ).surjective
  · apply tendsto_atTop_atTop_of_monotone (F_mono κ).monotone
    intro b
    obtain ⟨n, hn⟩ := exists_nat_ge (b / (2 * Real.pi))
    refine ⟨n * (2 * Real.pi), ?_⟩
    rw [F_nat]
    rwa [div_le_iff₀ hpi] at hn
  · apply tendsto_atBot_atBot_of_monotone (F_mono κ).monotone
    intro b
    obtain ⟨n, hn⟩ := exists_nat_ge (-b / (2 * Real.pi))
    refine ⟨-(n * (2 * Real.pi)), ?_⟩
    rw [F_negnat]
    rw [div_le_iff₀ hpi] at hn
    linarith

noncomputable def G : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (F 1) (F_mono 1) (F_surj 1)

theorem G_apply (x : ℝ) : G x = F 1 x := by
  simp [G]

noncomputable def T (κ : ℝ) (x : ℝ) : ℝ := G.symm (F κ x)

theorem Ginv_hasDeriv (y : ℝ) : HasDerivAt G.symm (p 1 (G.symm y))⁻¹ y := by
  apply HasDerivAt.of_local_left_inverse G.symm.continuous.continuousAt (F_hasDeriv 1 _)
    (p_pos 1 _).ne'
  exact Eventually.of_forall fun z => by rw [← G_apply, G.apply_symm_apply]

theorem T_hasDeriv (κ x : ℝ) : HasDerivAt (T κ) ((p 1 (T κ x))⁻¹ * p κ x) x :=
  (Ginv_hasDeriv (F κ x)).comp x (F_hasDeriv κ x)

theorem T_period (κ x : ℝ) : T κ (x + 2 * Real.pi) = T κ x + 2 * Real.pi := by
  unfold T
  rw [F_period]
  apply G.injective
  rw [G.apply_symm_apply, G_apply, F_period, ← G_apply, G.apply_symm_apply]

theorem coe_shift (y : ℝ) (k : ℤ) :
    ((y + k * (2 * Real.pi) : ℝ) : AddCircle (2 * Real.pi)) = (y : AddCircle (2 * Real.pi)) := by
  rw [QuotientAddGroup.eq_iff_sub_mem]
  rw [show y + k * (2 * Real.pi) - y = k • (2 * Real.pi) by rw [zsmul_eq_mul]; ring]
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples _) k

theorem T_int (κ x : ℝ) (k : ℤ) : T κ (x + k * (2 * Real.pi)) = T κ x + k * (2 * Real.pi) := by
  have hper : Function.Periodic (fun x => T κ x - x) (2 * Real.pi) := fun x => by
    simp only; rw [T_period]; ring
  have := hper.int_mul k x
  have h2 : T κ (x + ↑k * (2 * Real.pi)) - (x + ↑k * (2 * Real.pi)) = T κ x - x := by
    simpa [mul_comm] using this
  linarith

end OMA.X_mo_173099

open OMA.X_mo_173099 in
theorem OMA.solution : type_of% @OMA.S_mo_173099.main := by
  intro κ hκ
  have hTmono : StrictMono (T κ) := G.symm.strictMono.comp (F_mono κ)
  have hTsurj : Function.Surjective (T κ) := G.symm.surjective.comp (F_surj κ)
  refine ⟨T κ, fun x => (T_hasDeriv κ x).differentiableAt, ?_, ?_⟩
  · let S : AddCircle (2 * Real.pi) → AddCircle (2 * Real.pi) := fun q =>
      Quotient.liftOn' q (fun x => ((T κ x : ℝ) : AddCircle (2 * Real.pi))) (by
        intro a b hab
        rw [QuotientAddGroup.leftRel_apply, AddSubgroup.mem_zmultiples_iff] at hab
        obtain ⟨k, hk⟩ := hab
        have hb : b = a + k * (2 * Real.pi) := by rw [zsmul_eq_mul] at hk; linarith
        show ((T κ a : ℝ) : AddCircle (2 * Real.pi)) = ((T κ b : ℝ) : AddCircle (2 * Real.pi))
        rw [hb, T_int, coe_shift])
    refine ⟨S, ⟨?_, ?_⟩, fun x => rfl⟩
    · intro q1 q2 h
      induction q1 using QuotientAddGroup.induction_on with | H x => ?_
      induction q2 using QuotientAddGroup.induction_on with | H y => ?_
      change ((T κ x : ℝ) : AddCircle (2 * Real.pi)) = ((T κ y : ℝ) : AddCircle (2 * Real.pi)) at h
      rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff] at h
      obtain ⟨k, hk⟩ := h
      rw [zsmul_eq_mul] at hk
      have : T κ x = T κ (y + k * (2 * Real.pi)) := by rw [T_int]; linarith
      have hxy := hTmono.injective this
      rw [hxy, coe_shift]
    · intro q
      induction q using QuotientAddGroup.induction_on with | H y => ?_
      obtain ⟨x, rfl⟩ := hTsurj y
      exact ⟨(x : AddCircle (2 * Real.pi)), rfl⟩
  · intro x
    rw [(T_hasDeriv κ x).deriv]
    have h1 := p_pos 1 (T κ x)
    have h2 := p_pos κ x
    rw [abs_of_pos (mul_pos (inv_pos.mpr h1) h2)]
    have hI1 := I0_pos 1
    have hIk := I0_pos κ
    unfold p
    have he := Real.exp_pos (Real.cos (T κ x))
    simp only [one_mul]
    field_simp
