import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H3.R1
-- Credit: @nanami233333

section
open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set

private lemma continuous_time : Continuous time :=
  PiLp.continuous_apply 2 (fun _ : Axis => ℝ) timeAxis

private lemma continuous_spatial : Continuous spatial :=
  (PiLp.continuous_toLp 2 (fun _ : SpaceAxis => ℝ)).comp
    (continuous_pi fun i : SpaceAxis =>
      PiLp.continuous_apply 2 (fun _ : Axis => ℝ) i.castSucc)

private lemma measurableSet_forwardCone : MeasurableSet forwardCone :=
  (isClosed_le continuous_spatial.norm continuous_time).measurableSet

private lemma measurableSet_pos_time : MeasurableSet {p : Spacetime | 0 < time p} :=
  measurableSet_Ioi.preimage continuous_time.measurable

private lemma compl_singleton_zero_subset :
    ({0} : Set Spacetime)ᶜ ⊆ forwardConeᶜ ∪ {p : Spacetime | 0 < time p} := by
  intro p hp
  by_cases hcone : p ∈ forwardConeᶜ
  · exact Or.inl hcone
  · right
    rw [mem_compl_iff, not_not] at hcone
    change ‖spatial p‖ ≤ time p at hcone
    by_contra hnpos
    have htime_le : time p ≤ 0 := le_of_not_gt hnpos
    have hnorm_nonneg : 0 ≤ ‖spatial p‖ := norm_nonneg _
    have htime_eq : time p = 0 := le_antisymm htime_le (hnorm_nonneg.trans hcone)
    have hnorm_eq : ‖spatial p‖ = 0 := le_antisymm (hcone.trans htime_le) hnorm_nonneg
    have hsp_zero : spatial p = 0 := norm_eq_zero.mp hnorm_eq
    apply hp
    rw [mem_singleton_iff]
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simpa [time, timeAxis] using htime_eq
    · intro j
      have hj := congrArg (fun v : Space => v j) hsp_zero
      simpa [spatial] using hj

private lemma projection_pos_time_eq_zero {H : HilbertSpace} (E : EnergyMomentumMeasure H)
    (hzero : ∀ m : ℕ, E.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} = 0) :
    E.projection {p | 0 < time p} = 0 := by
  let slice (m : ℕ) : Set Spacetime := {p | (m : ℝ) < time p ∧ time p ≤ (m : ℝ) + 1}
  let band (m : ℕ) : Set Spacetime := {p | 0 < time p ∧ time p < (m : ℝ) + 1}
  have hmeas_slice (m : ℕ) : MeasurableSet (slice m) :=
    (measurableSet_Ioi.preimage continuous_time.measurable).inter
      (measurableSet_Iic.preimage continuous_time.measurable)
  have hmeas_band (m : ℕ) : MeasurableSet (band m) :=
    (measurableSet_Ioi.preimage continuous_time.measurable).inter
      (measurableSet_Iio.preimage continuous_time.measurable)
  have hdisj : Pairwise (fun i j => Disjoint (slice i) (slice j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro p hpi hpj
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have hle : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hpi.2, hpj.1]
    · have hle : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      linarith [hpj.2, hpi.1]
  have hunion : (⋃ m : ℕ, slice m) = {p : Spacetime | 0 < time p} := by
    ext p
    simp only [mem_iUnion, mem_ofPred_eq, slice]
    constructor
    · rintro ⟨m, hm1, _⟩
      exact lt_of_le_of_lt (Nat.cast_nonneg m) hm1
    · intro hp
      have hceil_pos : 1 ≤ Nat.ceil (time p) := Nat.ceil_pos.mpr hp
      refine ⟨Nat.ceil (time p) - 1, ?_, ?_⟩
      · have hlt_ceil : Nat.ceil (time p) - 1 < Nat.ceil (time p) := by omega
        exact Nat.lt_ceil.mp hlt_ceil
      · have hle_ceil : time p ≤ (Nat.ceil (time p) : ℝ) := Nat.le_ceil (time p)
        have hcast : ((Nat.ceil (time p) - 1 : ℕ) : ℝ) + 1 = (Nat.ceil (time p) : ℝ) := by
          exact_mod_cast Nat.sub_add_cancel hceil_pos
        linarith
  have hsub (m : ℕ) : slice m ⊆ band (m + 1) := by
    intro p ⟨hp1, hp2⟩
    refine ⟨lt_of_le_of_lt (Nat.cast_nonneg m) hp1, ?_⟩
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
    linarith
  have hproj_slice (m : ℕ) : E.projection (slice m) = 0 := by
    rw [← Set.inter_eq_left.mpr (hsub m),
      ← E.intersection (hmeas_slice m) (hmeas_band (m + 1)), hzero (m + 1),
      ContinuousLinearMap.comp_zero]
  ext state
  have hsum := E.countablyAdditive slice hmeas_slice hdisj state
  have hsum0 : HasSum (fun m : ℕ => E.projection (slice m) state) 0 := by
    simp [hproj_slice, hasSum_zero]
  rw [← hunion]
  exact hsum.unique hsum0

private lemma diagonal_zero_of_projection_zero {H : HilbertSpace} (E : EnergyMomentumMeasure H)
    {s : Set Spacetime} (hs : MeasurableSet s) (hproj : E.projection s = 0) (state : H.carrier) :
    E.diagonal state s = 0 := by
  have hid := E.diagonalIdentity hs state
  rw [hproj, zero_apply, inner_zero_right] at hid
  have hreal : (E.diagonal state s).toReal = 0 := by
    simpa [Measure.real_def] using Complex.ofReal_eq_zero.mp hid
  have hne : E.diagonal state s ≠ ⊤ := measure_ne_top (E.diagonal state) s
  rw [← ENNReal.ofReal_toReal hne, hreal, ENNReal.ofReal_zero]

private lemma translation_invariant_of_vanishing_bands {H : HilbertSpace} {L : FieldLabels}
    {theory : WightmanTheory H L} (hw0 : theory.W0)
    (hzero : ∀ m : ℕ, theory.energyMomentum.projection {p | 0 < time p ∧ time p < (m : ℝ) + 1} = 0)
    (state : H.carrier) (x : Spacetime) :
    theory.translations.operator x state = state := by
  let E := theory.energyMomentum
  let μ := E.diagonal state
  have hcone : μ forwardConeᶜ = 0 :=
    diagonal_zero_of_projection_zero E measurableSet_forwardCone.compl hw0.positiveEnergy state
  have hpos : μ {p | 0 < time p} = 0 :=
    diagonal_zero_of_projection_zero E measurableSet_pos_time
      (projection_pos_time_eq_zero E hzero) state
  have hcompl : μ ({0} : Set Spacetime)ᶜ = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    calc
      μ ({0} : Set Spacetime)ᶜ ≤ μ (forwardConeᶜ ∪ {p | 0 < time p}) :=
        measure_mono compl_singleton_zero_subset
      _ ≤ μ forwardConeᶜ + μ {p | 0 < time p} := measure_union_le _ _
      _ = 0 := by rw [hcone, hpos, add_zero]
  have hae : ∀ᵐ p ∂μ, p = 0 := by
    rw [ae_iff]
    simpa [Set.compl_def] using hcompl
  have hchar : charFun μ x = charFun μ 0 := by
    unfold charFun
    refine integral_congr_ae (hae.mono fun p hp => ?_)
    simp [hp]
  have hx := hw0.spectralRepresentation state x
  have h0 := hw0.spectralRepresentation state 0
  rw [theory.translations.identity, ContinuousLinearMap.id_apply] at h0
  have hinner : inner ℂ state (theory.translations.operator x state) = inner ℂ state state :=
    hx.symm.trans (hchar.trans h0)
  have hinner_sym : inner ℂ (theory.translations.operator x state) state = inner ℂ state state := by
    rw [← inner_conj_symm, hinner]
    simp [inner_self_eq_norm_sq_to_K]
  have hself : inner ℂ (theory.translations.operator x state) (theory.translations.operator x state) =
      inner ℂ state state := by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, theory.translations.unitary x state]
  have hdiff : inner ℂ (theory.translations.operator x state - state)
      (theory.translations.operator x state - state) = 0 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hself, hinner_sym, hinner]
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hdiff)

end

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H3_R1.H1 := by
  intro g C order T k _ _ _ _ hprop _ _ hzero f₁ f₂
  have hw0 := hprop.reconstruction.wightman.w0
  have hw1 := hprop.reconstruction.wightman.w1
  have hnonfree := hprop.nonfree
  let L := T.toLabel 4 T.centeredTrace
  let ψ₂ := T.theory.fields.field L f₂ T.theory.fields.vacuum
  have hinv : ∀ x, T.theory.translations.operator x ψ₂.1 = ψ₂.1 :=
    fun x => translation_invariant_of_vanishing_bands hw0 hzero ψ₂.1 x
  obtain ⟨c, hc⟩ := hw0.uniqueVacuum ψ₂.1 hinv
  have hcent := hnonfree.centered f₂
  change inner ℂ T.theory.fields.vacuum.1 ψ₂.1 = 0 at hcent
  rw [← hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hw1.domain.normalizedVacuum] at hcent
  have hc0 : c = 0 := by
    simpa using hcent
  have hψ₂ : ψ₂ = 0 := Subtype.ext (by rw [← hc, hc0, zero_smul]; rfl)
  unfold OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.FieldSystem.vacuumExpectation
  have hlist :
      List.ofFn (fun i : Fin 2 => ((![L, L] i), (![f₁, f₂] i))) = [(L, f₁), (L, f₂)] := by
    simp [List.ofFn_succ]
  rw [hlist]
  dsimp [OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.FieldSystem.vector]
  change inner ℂ T.theory.fields.vacuum.1 (T.theory.fields.field L f₁ ψ₂).1 = 0
  rw [hψ₂, map_zero]
  exact inner_zero_right _
