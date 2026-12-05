import OMAStatements.S_mo_469886
open OMA.S_mo_469886
open unitInterval
namespace OMAAux_S_mo_469886

theorem main_aux : ¬ (∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))),
    IsStrongDeformationRetract X → IsSimplyConnectedAtInfinity X) := by
  intro h
  have h2 := h 2 Set.univ ⟨⟨fun p => p.2, continuous_snd⟩, fun _ => rfl, fun _ => Set.mem_univ _,
    fun _ _ _ => rfl⟩
  obtain ⟨D, hD, h0D, -, H⟩ := h2 {0} isCompact_singleton (Set.subset_univ _)
  obtain ⟨R, hR, hRD⟩ := hD.isBounded.exists_pos_norm_lt
  let c : ℝ → EuclideanSpace ℝ (Fin 2) := fun s =>
    WithLp.toLp 2 ![R * Real.cos s, R * Real.sin s]
  have hc : Continuous c := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun i => ?_))
    fin_cases i
    · exact continuous_const.mul Real.continuous_cos
    · exact continuous_const.mul Real.continuous_sin
  have hnorm : ∀ s, ‖c s‖ = R := by
    intro s
    have : ‖c s‖ ^ 2 = R ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [c, Fin.sum_univ_two, mul_pow]
      rw [← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    exact (pow_left_inj₀ (norm_nonneg _) hR.le two_ne_zero).mp this
  let γ : Path (c 0) (c 0) :=
    { toFun := fun t => c (2 * Real.pi * (t : ℝ))
      continuous_toFun := hc.comp (continuous_const.mul continuous_subtype_val)
      source' := by simp
      target' := by simp [c] }
  obtain ⟨F, hF⟩ := H (c 0) γ (fun t => ⟨Set.mem_univ _, fun hm => by
    have := hRD _ hm
    have e : ‖γ t‖ = R := hnorm _
    rw [e] at this
    exact lt_irrefl _ this⟩)
  let w : EuclideanSpace ℝ (Fin 2) → ℂ := fun z => (z 0 : ℂ) + (z 1 : ℂ) * Complex.I
  have hw : Continuous w := by
    have a : ∀ i : Fin 2, Continuous fun z : EuclideanSpace ℝ (Fin 2) => (z i : ℂ) := fun i =>
      Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)
    exact (a 0).add ((a 1).mul continuous_const)
  have hw0 : ∀ z, w z = 0 → z = 0 := by
    intro z hz
    have h1 := congrArg Complex.re hz
    have h3 := congrArg Complex.im hz
    simp [w] at h1 h3
    ext i
    fin_cases i
    · simpa using h1
    · simpa using h3
  have hne : ∀ p, w (F p) ≠ 0 := fun p e => (hF p).2 (hw0 _ e)
  have hmem : ∀ p, w (F p) / (‖w (F p)‖ : ℂ) ∈ Submonoid.unitSphere ℂ := by
    intro p
    show _ ∈ Metric.sphere (0:ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
      div_self (norm_ne_zero_iff.mpr (hne p))]
  let G : C(unitInterval × unitInterval, Circle) :=
    ⟨fun p => ⟨w (F p) / (‖w (F p)‖ : ℂ), hmem p⟩, by
      refine Continuous.subtype_mk ?_ _
      have a : Continuous fun p => w (F p) := hw.comp (map_continuous F)
      exact a.div (Complex.continuous_ofReal.comp a.norm)
        (fun p => by exact_mod_cast norm_ne_zero_iff.mpr (hne p))⟩
  have hGval : ∀ (p) (s : ℝ), F p = c s → G p = Circle.exp s := by
    intro p s e
    apply Subtype.ext
    show w (F p) / (‖w (F p)‖ : ℂ) = (Circle.exp s : ℂ)
    have e1 : w (F p) = (R : ℂ) * Complex.exp (s * Complex.I) := by
      rw [e, Complex.exp_mul_I]
      simp [w, c]
      ring
    have e2 : ‖w (F p)‖ = R := by
      rw [e1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hR.le]
    rw [e2, e1, Circle.coe_exp, mul_div_cancel_left₀]
    exact_mod_cast hR.ne'
  let g0 : C(unitInterval, Circle) :=
    ⟨fun t => Circle.exp (2 * Real.pi * (t : ℝ)),
      (map_continuous Circle.exp).comp (continuous_const.mul continuous_subtype_val)⟩
  let g1 : C(unitInterval, Circle) := ContinuousMap.const _ (Circle.exp 0)
  have hF0 : ∀ t, F (0, t) = c (2 * Real.pi * (t : ℝ)) := fun t => F.apply_zero t
  have hF1 : ∀ t, F (1, t) = c 0 := fun t => F.apply_one t
  have hrel : g0.HomotopicRel g1 {0, 1} := by
    refine ⟨{ toContinuousMap := G, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
    · intro t
      exact hGval _ _ (hF0 t)
    · intro t
      exact hGval _ _ (hF1 t)
    · intro s t ht
      show G (s, t) = g0 t
      rcases ht with rfl | rfl
      · have e : F (s, 0) = c 0 := F.source s
        rw [hGval _ _ e]
        simp [g0]
      · have e : F (s, 1) = c 0 := F.target s
        rw [hGval _ _ e]
        simp [g0]
  have cov := Circle.isCoveringMap_exp
  have a0 : g0 0 = Circle.exp 0 := by simp [g0]
  have a1 : g1 0 = Circle.exp 0 := rfl
  have key := cov.liftPath_apply_one_eq_of_homotopicRel hrel 0 a0 a1
  have l0 : (⟨fun t : unitInterval => 2 * Real.pi * (t : ℝ),
      continuous_const.mul continuous_subtype_val⟩ : C(unitInterval, ℝ)) = cov.liftPath g0 0 a0 :=
    (cov.eq_liftPath_iff' a0).mpr ⟨by ext1 t; rfl, by simp⟩
  have l1 : ContinuousMap.const unitInterval (0:ℝ) = cov.liftPath g1 0 a1 :=
    (cov.eq_liftPath_iff' a1).mpr ⟨by ext1 t; rfl, rfl⟩
  rw [← l0, ← l1] at key
  simp at key
end OMAAux_S_mo_469886

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_469886.main) := by exact @OMAAux_S_mo_469886.main_aux
