import OMAStatements.S_mo_495234

/-!
# Proof comparing homeomorphism transport distance and infinity-Wasserstein distance

We prove both parts of `OMA.S_mo_495234.main`:
1. Any compactly supported homeomorphism `h` pushing `μ` to `ν` induces the deterministic
   coupling `μ.map (fun x => (x, h x))`, whose essential supremum distance is bounded by
   `⨆ x, edist (h x) x`.
2. On the unit circle `S¹ ⊂ ℂ`, taking `γ = μ = (1/6) δ₁ + (2/6) δᵢ + (3/6) δ₋₁` and
   `ν = (3/6) δ₁ + (2/6) δᵢ + (1/6) δ₋₁` (pushed forward by the reflection `z ↦ -star z`),
   we construct a splitting Kantorovich coupling with `W_∞(μ, ν) ≤ √2`, whereas any
   homeomorphism sending `μ` to `ν` must map `1` to `-1`, forcing `D_H(μ, ν) ≥ 2 > √2`.
-/

namespace OMA.S_mo_495234_proof

open MeasureTheory OMA.S_mo_495234
open scoped ENNReal

private lemma part1 :
    ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      (γ μ ν : Measure X), IsProbabilityMeasure γ → inOrbit γ μ → inOrbit γ ν →
      wassersteinInfinity μ ν ≤ homeomorphismDistance μ ν := by
  intro X _ _ _ _ μ ν _ _ _
  refine le_iInf fun h => le_iInf fun ⟨_, hmap⟩ => ?_
  let _ : MeasurableSpace (X × X) := borel (X × X)
  have _ : BorelSpace (X × X) := ⟨rfl⟩
  let f : X → X × X := fun x => (x, h x)
  have hf_cont : Continuous f := continuous_id.prodMk h.continuous
  have hf_meas : @Measurable X (X × X) _ (borel (X × X)) f := hf_cont.measurable
  have hfst_m : @Measurable (X × X) X (borel (X × X)) _ Prod.fst := continuous_fst.measurable
  have hsnd_m : @Measurable (X × X) X (borel (X × X)) _ Prod.snd := continuous_snd.measurable
  let π : @Measure (X × X) (borel (X × X)) := Measure.map f μ
  have hfst : π.map Prod.fst = μ := by
    dsimp [π]
    rw [Measure.map_map hfst_m hf_meas]
    exact Measure.map_id
  have hsnd : π.map Prod.snd = ν := by
    dsimp [π]
    rw [Measure.map_map hsnd_m hf_meas]
    exact hmap
  refine (iInf_le_of_le π (iInf_le_of_le ⟨hfst, hsnd⟩ ?_)).trans_eq rfl
  let c : ℝ≥0∞ := ⨆ x, edist (h x) x
  have hae : ∀ᵐ p ∂π, edist p.1 p.2 ≤ c := by
    let S : Set (X × X) := {p | edist p.1 p.2 ≤ c}
    have hS_closed : IsClosed S := isClosed_Iic.preimage continuous_edist
    have hS_meas : @MeasurableSet (X × X) (borel (X × X)) S := hS_closed.measurableSet
    rw [ae_iff]
    dsimp [π]
    change (Measure.map f μ) Sᶜ = 0
    rw [Measure.map_apply hf_meas hS_meas.compl]
    have hpre : f ⁻¹' Sᶜ = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_compl_iff, not_not,
        Set.mem_empty_iff_false, iff_false]
      show edist x (h x) ≤ c
      rw [edist_comm]
      exact le_iSup (fun y => edist (h y) y) x
    rw [hpre, measure_empty]
  unfold essSup
  exact Filter.limsup_le_of_le (by isBoundedDefault) hae

private noncomputable def reflHomeo : UnitCircle ≃ₜ UnitCircle where
  toFun z := ⟨-star z.1, by simp [UnitCircle]⟩
  invFun z := ⟨-star z.1, by simp [UnitCircle]⟩
  left_inv z := by
    ext
    simp
  right_inv z := by
    ext
    simp
  continuous_toFun :=
    (continuous_neg.comp (continuous_star.comp continuous_subtype_val)).subtype_mk
      (fun x => by simp [UnitCircle])
  continuous_invFun :=
    (continuous_neg.comp (continuous_star.comp continuous_subtype_val)).subtype_mk
      (fun x => by simp [UnitCircle])

private lemma unitCircle_compactlySupported (h : UnitCircle ≃ₜ UnitCircle) :
    compactlySupported h :=
  ⟨Set.univ, isCompact_univ, fun _ hx => (hx (Set.mem_univ _)).elim⟩

private lemma part2 :
    ∃ γ μ ν : Measure UnitCircle, IsProbabilityMeasure γ ∧ inOrbit γ μ ∧ inOrbit γ ν ∧
      μ ≪ ν ∧ ν ≪ μ ∧ wassersteinInfinity μ ν < homeomorphismDistance μ ν := by
  let p₀ : UnitCircle := ⟨1, by simp [UnitCircle]⟩
  let p₁ : UnitCircle := ⟨Complex.I, by simp [UnitCircle]⟩
  let p₂ : UnitCircle := ⟨-1, by simp [UnitCircle]⟩
  have h01 : p₀ ≠ p₁ := by
    intro h
    have hv := congrArg Subtype.val h
    have hre := congrArg Complex.re hv
    simp [p₀, p₁] at hre
  have h02 : p₀ ≠ p₂ := by
    intro h
    have hv := congrArg Subtype.val h
    have hre := congrArg Complex.re hv
    simp [p₀, p₂] at hre
    norm_num at hre
  have h12 : p₁ ≠ p₂ := by
    intro h
    have hv := congrArg Subtype.val h
    have hre := congrArg Complex.re hv
    simp [p₁, p₂] at hre
  let μ : Measure UnitCircle :=
    (1 / 6 : ℝ≥0∞) • Measure.dirac p₀ + (2 / 6 : ℝ≥0∞) • Measure.dirac p₁ +
      (3 / 6 : ℝ≥0∞) • Measure.dirac p₂
  let ν : Measure UnitCircle :=
    (3 / 6 : ℝ≥0∞) • Measure.dirac p₀ + (2 / 6 : ℝ≥0∞) • Measure.dirac p₁ +
      (1 / 6 : ℝ≥0∞) • Measure.dirac p₂
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, mul_one]
    rw [← ENNReal.add_div, ← ENNReal.add_div]
    norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num)
  have horb_μ : inOrbit μ μ :=
    ⟨Homeomorph.refl _, unitCircle_compactlySupported _, Measure.map_id⟩
  have horb_ν : inOrbit μ ν := by
    refine ⟨reflHomeo, unitCircle_compactlySupported _, ?_⟩
    have hm : Measurable reflHomeo := reflHomeo.continuous.measurable
    have hp0 : reflHomeo p₀ = p₂ := by ext; simp [reflHomeo, p₀, p₂]
    have hp1 : reflHomeo p₁ = p₁ := by ext; simp [reflHomeo, p₁]
    have hp2 : reflHomeo p₂ = p₀ := by ext; simp [reflHomeo, p₀, p₂]
    have hm0 : (Measure.dirac p₀).map reflHomeo = Measure.dirac p₂ := by simp [hm, hp0]
    have hm1 : (Measure.dirac p₁).map reflHomeo = Measure.dirac p₁ := by simp [hm, hp1]
    have hm2 : (Measure.dirac p₂).map reflHomeo = Measure.dirac p₀ := by simp [hm, hp2]
    simp only [μ, ν]
    rw [Measure.map_add _ _ hm, Measure.map_add _ _ hm,
      Measure.map_smul, Measure.map_smul, Measure.map_smul, hm0, hm1, hm2]
    abel
  have h16_ne : (1 / 6 : ℝ≥0∞) ≠ 0 := by simp
  have h26_ne : (2 / 6 : ℝ≥0∞) ≠ 0 := by
    intro h
    have h' := congrArg (· * (6 : ℝ≥0∞)) h
    rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num), zero_mul] at h'
    norm_num at h'
  have h36_ne : (3 / 6 : ℝ≥0∞) ≠ 0 := by
    intro h
    have h' := congrArg (· * (6 : ℝ≥0∞)) h
    rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num), zero_mul] at h'
    norm_num at h'
  have hμν : μ ≪ ν := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hν0 => ?_
    simp only [ν, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hν0
    have h0 : Measure.dirac p₀ s = 0 :=
      (mul_eq_zero.mp (add_eq_zero.mp (add_eq_zero.mp hν0).1).1).resolve_left h36_ne
    have h1 : Measure.dirac p₁ s = 0 :=
      (mul_eq_zero.mp (add_eq_zero.mp (add_eq_zero.mp hν0).1).2).resolve_left h26_ne
    have h2 : Measure.dirac p₂ s = 0 :=
      (mul_eq_zero.mp (add_eq_zero.mp hν0).2).resolve_left h16_ne
    simp [μ, h0, h1, h2]
  have hνμ : ν ≪ μ := by
    refine Measure.AbsolutelyContinuous.mk fun s hs hμ0 => ?_
    simp only [μ, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hμ0
    have h0 : Measure.dirac p₀ s = 0 :=
      (mul_eq_zero.mp (add_eq_zero.mp (add_eq_zero.mp hμ0).1).1).resolve_left h16_ne
    have h1 : Measure.dirac p₁ s = 0 :=
      (mul_eq_zero.mp (add_eq_zero.mp (add_eq_zero.mp hμ0).1).2).resolve_left h26_ne
    have h2 : Measure.dirac p₂ s = 0 :=
      (mul_eq_zero.mp (add_eq_zero.mp hμ0).2).resolve_left h36_ne
    simp [ν, h0, h1, h2]
  have hw_le : wassersteinInfinity μ ν ≤ ENNReal.ofReal (Real.sqrt 2) := by
    let _ : MeasurableSpace (UnitCircle × UnitCircle) := borel (UnitCircle × UnitCircle)
    have _ : BorelSpace (UnitCircle × UnitCircle) := ⟨rfl⟩
    have hfst_m : @Measurable (UnitCircle × UnitCircle) UnitCircle (borel (UnitCircle × UnitCircle)) _ Prod.fst :=
      continuous_fst.measurable
    have hsnd_m : @Measurable (UnitCircle × UnitCircle) UnitCircle (borel (UnitCircle × UnitCircle)) _ Prod.snd :=
      continuous_snd.measurable
    let π : @Measure (UnitCircle × UnitCircle) (borel (UnitCircle × UnitCircle)) :=
      (1 / 6 : ℝ≥0∞) • Measure.dirac (p₀, p₀) +
      (2 / 6 : ℝ≥0∞) • Measure.dirac (p₁, p₀) +
      (2 / 6 : ℝ≥0∞) • Measure.dirac (p₂, p₁) +
      (1 / 6 : ℝ≥0∞) • Measure.dirac (p₂, p₂)
    have hfst : π.map Prod.fst = μ := by
      have d00 : (Measure.dirac (p₀, p₀)).map Prod.fst = Measure.dirac p₀ := by simp [hfst_m]
      have d10 : (Measure.dirac (p₁, p₀)).map Prod.fst = Measure.dirac p₁ := by simp [hfst_m]
      have d21 : (Measure.dirac (p₂, p₁)).map Prod.fst = Measure.dirac p₂ := by simp [hfst_m]
      have d22 : (Measure.dirac (p₂, p₂)).map Prod.fst = Measure.dirac p₂ := by simp [hfst_m]
      have hsum : (2 / 6 : ℝ≥0∞) + (1 / 6 : ℝ≥0∞) = 3 / 6 := by
        rw [← ENNReal.add_div]
        norm_num
      simp only [π, μ]
      rw [Measure.map_add _ _ hfst_m, Measure.map_add _ _ hfst_m, Measure.map_add _ _ hfst_m,
        Measure.map_smul, Measure.map_smul, Measure.map_smul, Measure.map_smul,
        d00, d10, d21, d22]
      rw [add_assoc ((1 / 6 : ℝ≥0∞) • Measure.dirac p₀ + (2 / 6 : ℝ≥0∞) • Measure.dirac p₁),
        ← add_smul, hsum]
    have hsnd : π.map Prod.snd = ν := by
      have d00 : (Measure.dirac (p₀, p₀)).map Prod.snd = Measure.dirac p₀ := by simp [hsnd_m]
      have d10 : (Measure.dirac (p₁, p₀)).map Prod.snd = Measure.dirac p₀ := by simp [hsnd_m]
      have d21 : (Measure.dirac (p₂, p₁)).map Prod.snd = Measure.dirac p₁ := by simp [hsnd_m]
      have d22 : (Measure.dirac (p₂, p₂)).map Prod.snd = Measure.dirac p₂ := by simp [hsnd_m]
      have hsum : (1 / 6 : ℝ≥0∞) + (2 / 6 : ℝ≥0∞) = 3 / 6 := by
        rw [← ENNReal.add_div]
        norm_num
      simp only [π, ν]
      rw [Measure.map_add _ _ hsnd_m, Measure.map_add _ _ hsnd_m, Measure.map_add _ _ hsnd_m,
        Measure.map_smul, Measure.map_smul, Measure.map_smul, Measure.map_smul,
        d00, d10, d21, d22]
      rw [← add_smul, hsum]
    have hd10 : edist p₁ p₀ = ENNReal.ofReal (Real.sqrt 2) := by
      rw [Subtype.edist_eq, edist_dist, dist_eq_norm, Complex.norm_def]
      congr 2
      simp [p₁, p₀, Complex.normSq_apply]
      norm_num
    have hd21 : edist p₂ p₁ = ENNReal.ofReal (Real.sqrt 2) := by
      rw [Subtype.edist_eq, edist_dist, dist_eq_norm, Complex.norm_def]
      congr 2
      simp [p₂, p₁, Complex.normSq_apply]
      norm_num
    have hae : ∀ᵐ p ∂π, edist p.1 p.2 ≤ ENNReal.ofReal (Real.sqrt 2) := by
      let S : Set (UnitCircle × UnitCircle) := {p | edist p.1 p.2 ≤ ENNReal.ofReal (Real.sqrt 2)}
      have hS_meas : @MeasurableSet (UnitCircle × UnitCircle) (borel (UnitCircle × UnitCircle)) S :=
        (isClosed_Iic.preimage continuous_edist).measurableSet
      rw [ae_iff]
      change π Sᶜ = 0
      simp only [π, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Measure.dirac_apply' _ hS_meas.compl]
      have h00 : (p₀, p₀) ∉ Sᶜ := by simp [S]
      have h10 : (p₁, p₀) ∉ Sᶜ := fun h => h (hd10.le)
      have h21 : (p₂, p₁) ∉ Sᶜ := fun h => h (hd21.le)
      have h22 : (p₂, p₂) ∉ Sᶜ := by simp [S]
      simp [h00, h10, h21, h22]
    refine iInf_le_of_le π (iInf_le_of_le ⟨hfst, hsnd⟩ ?_)
    unfold essSup
    exact Filter.limsup_le_of_le (by isBoundedDefault) hae
  have hhd_ge : (2 : ℝ≥0∞) ≤ homeomorphismDistance μ ν := by
    refine le_iInf fun h => le_iInf fun ⟨_, hmap⟩ => ?_
    have hp0 : h p₀ = p₂ := by
      by_contra hne
      have hm_s : MeasurableSet ({p₂} : Set UnitCircle) := isClosed_singleton.measurableSet
      have heq : (μ.map h) {p₂} = ν {p₂} := by rw [hmap]
      rw [Measure.map_apply h.continuous.measurable hm_s] at heq
      simp only [μ, ν, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul] at heq
      have hd_ν0 : Measure.dirac p₀ {p₂} = 0 := by simp [h02]
      have hd_ν1 : Measure.dirac p₁ {p₂} = 0 := by simp [h12]
      have hd_ν2 : Measure.dirac p₂ {p₂} = 1 := by simp
      have hd_μ0 : Measure.dirac p₀ (h ⁻¹' {p₂}) = 0 := by
        rw [Measure.dirac_apply' _ (hm_s.preimage h.continuous.measurable)]
        simp [hne]
      rw [hd_ν0, hd_ν1, hd_ν2, hd_μ0] at heq
      simp only [mul_zero, zero_add, mul_one] at heq
      have h_pre : MeasurableSet (h ⁻¹' {p₂}) := hm_s.preimage h.continuous.measurable
      rw [Measure.dirac_apply' p₁ h_pre, Measure.dirac_apply' p₂ h_pre] at heq
      by_cases hp1 : h p₁ = p₂ <;> by_cases hp2 : h p₂ = p₂
      · simp [hp1, hp2] at heq
        have heq' := congrArg (· * (6 : ℝ≥0∞)) heq
        rw [add_mul, ENNReal.div_mul_cancel (by norm_num) (by norm_num),
          ENNReal.div_mul_cancel (by norm_num) (by norm_num),
          ENNReal.inv_mul_cancel (by norm_num) (by norm_num)] at heq'
        norm_num at heq'
      · simp [hp1, hp2] at heq
        have heq' := congrArg (· * (6 : ℝ≥0∞)) heq
        rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num),
          ENNReal.inv_mul_cancel (by norm_num) (by norm_num)] at heq'
        norm_num at heq'
      · simp [hp1, hp2] at heq
        have heq' := congrArg (· * (6 : ℝ≥0∞)) heq
        rw [ENNReal.div_mul_cancel (by norm_num) (by norm_num),
          ENNReal.inv_mul_cancel (by norm_num) (by norm_num)] at heq'
        norm_num at heq'
      · simp [hp1, hp2] at heq
        have heq' := congrArg (· * (6 : ℝ≥0∞)) heq
        rw [zero_mul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)] at heq'
        norm_num at heq'
    have hd20 : edist (h p₀) p₀ = 2 := by
      rw [hp0, Subtype.edist_eq, edist_dist, dist_eq_norm]
      simp only [p₂, p₀]
      have hnorm : ‖(-1 : ℂ) - 1‖ = 2 := by
        rw [show (-1 : ℂ) - 1 = ((-2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
        norm_num
      rw [hnorm]
      norm_num
    exact hd20.symm.trans_le (le_iSup (fun x => edist (h x) x) p₀)
  have hlt : ENNReal.ofReal (Real.sqrt 2) < 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr
      (Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num))
  exact ⟨μ, μ, ν, hprob, horb_μ, horb_ν, hμν, hνμ, hw_le.trans_lt (hlt.trans_le hhd_ge)⟩

end OMA.S_mo_495234_proof

open OMA.S_mo_495234_proof in
theorem OMA.solution : type_of% @OMA.S_mo_495234.main :=
  ⟨part1, part2⟩
