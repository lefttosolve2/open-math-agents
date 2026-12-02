import OMAStatements.S_mo_261580

-- Credit: @Oceanswave

/-!
Counterexample with `a = [1, 1]` and `b = [1]`. Let `E = expMeasure 1`,
`φ (u, v) = (u + v, v)`, and `ν₁ = (E.prod E).map φ` on `ℝ × ℝ`, so `ν₁` has
marginals `hypoexp [1, 1]` and `hypoexp [1]` and is supported on `{p | p.2 < p.1}`.
On the rectangle `Ioc 2 4 ×ˢ Ioc 0 1 ⊆ {p | p.2 < p.1}`, the joint density `e^{-x}`
of `ν₁` is bounded below by `c = e^{-4}`. Adding a balanced `±c` checkerboard
perturbation `μPlus - μMinus` on the four quadrants of `Ioc 2 4 ×ˢ Ioc 0 1` yields a
second probability measure `ν₂ = (ν₁ - μMinus) + μPlus` supported on `{p | p.2 < p.1}`
with identical marginals `hypoexp [1, 1]` and `hypoexp [1]`. On the product
space `(ℝ × ℝ) × (ℝ × ℝ)` with `ν₁.prod ν₂`, however, the law of `X' - Y'` gives
strictly less mass to `Set.Ici (7 / 2)` than the law of `X - Y`.
-/

namespace OMA.P261580

open MeasureTheory ProbabilityTheory OMA.S_mo_261580

noncomputable def E : Measure ℝ := expMeasure 1

def φ : ℝ × ℝ → ℝ × ℝ := fun z => (z.1 + z.2, z.2)

lemma measurable_φ : Measurable φ := by
  unfold φ
  fun_prop

noncomputable def vol2 : Measure (ℝ × ℝ) := volume.prod volume

noncomputable def ν₁ : Measure (ℝ × ℝ) := (E.prod E).map φ

noncomputable def c : ENNReal := ENNReal.ofReal (Real.exp (-4))

def R₁₁ : Set (ℝ × ℝ) := Set.Ioc (2 : ℝ) 3 ×ˢ Set.Ioc (0 : ℝ) (1 / 2)
def R₂₂ : Set (ℝ × ℝ) := Set.Ioc (3 : ℝ) 4 ×ˢ Set.Ioc (1 / 2 : ℝ) 1
def R₁₂ : Set (ℝ × ℝ) := Set.Ioc (2 : ℝ) 3 ×ˢ Set.Ioc (1 / 2 : ℝ) 1
def R₂₁ : Set (ℝ × ℝ) := Set.Ioc (3 : ℝ) 4 ×ˢ Set.Ioc (0 : ℝ) (1 / 2)
def R : Set (ℝ × ℝ) := Set.Ioc (2 : ℝ) 4 ×ˢ Set.Ioc (0 : ℝ) 1

noncomputable def μPlus : Measure (ℝ × ℝ) := c • (vol2.restrict R₁₁ + vol2.restrict R₂₂)
noncomputable def μMinus : Measure (ℝ × ℝ) := c • (vol2.restrict R₁₂ + vol2.restrict R₂₁)
noncomputable def ν₂ : Measure (ℝ × ℝ) := (ν₁ - μMinus) + μPlus

lemma isProb_E : IsProbabilityMeasure E :=
  isProbabilityMeasure_expMeasure zero_lt_one

lemma isProb_ν₁ : IsProbabilityMeasure ν₁ := by
  have _ : IsProbabilityMeasure E := isProb_E
  exact Measure.isProbabilityMeasure_map measurable_φ.aemeasurable

lemma c_pos : 0 < c :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)

lemma c_ne_top : c ≠ ⊤ :=
  ENNReal.ofReal_ne_top

lemma vol_half₁ : volume (Set.Ioc (0 : ℝ) (1 / 2)) = ENNReal.ofReal (1 / 2) := by
  rw [Real.volume_Ioc]
  norm_num

lemma vol_half₂ : volume (Set.Ioc (1 / 2 : ℝ) 1) = ENNReal.ofReal (1 / 2) := by
  rw [Real.volume_Ioc]
  norm_num

lemma vol_one₁ : volume (Set.Ioc (2 : ℝ) 3) = ENNReal.ofReal 1 := by
  rw [Real.volume_Ioc]
  norm_num

lemma vol_one₂ : volume (Set.Ioc (3 : ℝ) 4) = ENNReal.ofReal 1 := by
  rw [Real.volume_Ioc]
  norm_num

lemma μPlus_univ : μPlus Set.univ = c := by
  simp only [μPlus, Measure.smul_apply, Measure.add_apply, Measure.restrict_apply_univ,
    smul_eq_mul, vol2, R₁₁, R₂₂, Measure.prod_prod, vol_one₁, vol_one₂, vol_half₁, vol_half₂]
  rw [ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

lemma μMinus_univ : μMinus Set.univ = c := by
  simp only [μMinus, Measure.smul_apply, Measure.add_apply, Measure.restrict_apply_univ,
    smul_eq_mul, vol2, R₁₂, R₂₁, Measure.prod_prod, vol_one₁, vol_one₂, vol_half₁, vol_half₂]
  rw [ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

lemma isFinite_μMinus : IsFiniteMeasure μMinus :=
  ⟨by rw [μMinus_univ]; exact c_ne_top.lt_top⟩

lemma c_vol_R_le_ν₁ {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    c * vol2 (s ∩ R) ≤ ν₁ s := by
  have hR_meas : MeasurableSet R := measurableSet_Ioc.prod measurableSet_Ioc
  have hmp : MeasurePreserving φ vol2 vol2 := measurePreserving_add_prod volume volume
  have hE_eq : E = volume.withDensity (exponentialPDF 1) := rfl
  have hprod_eq : E.prod E =
      vol2.withDensity (fun z => exponentialPDF 1 z.1 * exponentialPDF 1 z.2) := by
    rw [hE_eq]
    exact prod_withDensity
      (measurable_exponentialPDFReal 1).ennreal_ofReal
      (measurable_exponentialPDFReal 1).ennreal_ofReal
  have hpre_meas : MeasurableSet (φ ⁻¹' (s ∩ R)) := (hs.inter hR_meas).preimage measurable_φ
  calc c * vol2 (s ∩ R)
      = c * vol2 (φ ⁻¹' (s ∩ R)) := by
          rw [← Measure.map_apply measurable_φ (hs.inter hR_meas), hmp.map_eq]
    _ = ∫⁻ _ in φ ⁻¹' (s ∩ R), c ∂vol2 := (setLIntegral_const _ c).symm
    _ ≤ ∫⁻ z in φ ⁻¹' (s ∩ R), exponentialPDF 1 z.1 * exponentialPDF 1 z.2 ∂vol2 := by
          refine setLIntegral_mono' hpre_meas fun z hz => ?_
          have hzR : φ z ∈ R := hz.2
          have hz1 : 2 < z.1 + z.2 ∧ z.1 + z.2 ≤ 4 := hzR.1
          have hz2 : 0 < z.2 ∧ z.2 ≤ 1 := hzR.2
          have hz1_nonneg : 0 ≤ z.1 := by linarith
          have hz2_nonneg : 0 ≤ z.2 := by linarith
          rw [exponentialPDF_of_nonneg hz1_nonneg, exponentialPDF_of_nonneg hz2_nonneg,
            ← ENNReal.ofReal_mul (by positivity)]
          dsimp [c]
          apply ENNReal.ofReal_le_ofReal
          simp only [one_mul, ← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
    _ = (E.prod E) (φ ⁻¹' (s ∩ R)) := by
          rw [hprod_eq, withDensity_apply _ hpre_meas]
    _ ≤ (E.prod E) (φ ⁻¹' s) := measure_mono (Set.preimage_mono Set.inter_subset_left)
    _ = ν₁ s := (Measure.map_apply measurable_φ hs).symm

lemma μMinus_le_ν₁ : μMinus ≤ ν₁ := by
  rw [Measure.le_iff]
  intro s hs
  have hR₂₁_meas : MeasurableSet R₂₁ := measurableSet_Ioc.prod measurableSet_Ioc
  have hdisj : Disjoint (s ∩ R₁₂) (s ∩ R₂₁) := by
    rw [Set.disjoint_left]
    rintro p ⟨_, hp₁⟩ ⟨_, hp₂⟩
    have h1 : p.1 ≤ 3 := hp₁.1.2
    have h2 : 3 < p.1 := hp₂.1.1
    linarith
  have hsub : (s ∩ R₁₂) ∪ (s ∩ R₂₁) ⊆ s ∩ R := by
    rintro p (⟨hps, hp⟩ | ⟨hps, hp⟩)
    · refine ⟨hps, ⟨hp.1.1, by linarith [hp.1.2]⟩, ⟨by linarith [hp.2.1], hp.2.2⟩⟩
    · refine ⟨hps, ⟨by linarith [hp.1.1], hp.1.2⟩, ⟨hp.2.1, by linarith [hp.2.2]⟩⟩
  calc μMinus s
      = c * (vol2 (s ∩ R₁₂) + vol2 (s ∩ R₂₁)) := by
          simp only [μMinus, Measure.smul_apply, Measure.add_apply, smul_eq_mul,
            Measure.restrict_apply hs]
    _ = c * vol2 ((s ∩ R₁₂) ∪ (s ∩ R₂₁)) := by
          rw [measure_union hdisj (hs.inter hR₂₁_meas)]
    _ ≤ c * vol2 (s ∩ R) := by gcongr
    _ ≤ ν₁ s := c_vol_R_le_ν₁ hs

lemma balance : ν₂ + μMinus = ν₁ + μPlus := by
  have _ : IsFiniteMeasure μMinus := isFinite_μMinus
  dsimp [ν₂]
  rw [add_right_comm, Measure.sub_add_cancel_of_le μMinus_le_ν₁]

lemma isProb_ν₂ : IsProbabilityMeasure ν₂ := by
  have _ : IsProbabilityMeasure ν₁ := isProb_ν₁
  refine ⟨?_⟩
  have h := congrArg (fun m : Measure (ℝ × ℝ) => m Set.univ) balance
  simp only [Measure.add_apply, μMinus_univ, μPlus_univ, measure_univ] at h
  exact (ENNReal.add_left_inj c_ne_top).mp h

lemma map_fst_restrict_prod (A B : Set ℝ) :
    (vol2.restrict (A ×ˢ B)).map Prod.fst = volume B • volume.restrict A := by
  rw [vol2, ← Measure.prod_restrict, Measure.map_fst_prod, Measure.restrict_apply_univ]

lemma map_snd_restrict_prod (A B : Set ℝ) :
    (vol2.restrict (A ×ˢ B)).map Prod.snd = volume A • volume.restrict B := by
  rw [vol2, ← Measure.prod_restrict, Measure.map_snd_prod, Measure.restrict_apply_univ]

lemma μPlus_map_fst : μPlus.map Prod.fst = μMinus.map Prod.fst := by
  dsimp [μPlus, μMinus, R₁₁, R₂₂, R₁₂, R₂₁]
  rw [Measure.map_smul, Measure.map_smul, Measure.map_add _ _ measurable_fst,
    Measure.map_add _ _ measurable_fst,
    map_fst_restrict_prod, map_fst_restrict_prod,
    map_fst_restrict_prod, map_fst_restrict_prod,
    vol_half₁, vol_half₂]

lemma μPlus_map_snd : μPlus.map Prod.snd = μMinus.map Prod.snd := by
  dsimp [μPlus, μMinus, R₁₁, R₂₂, R₁₂, R₂₁]
  rw [Measure.map_smul, Measure.map_smul, Measure.map_add _ _ measurable_snd,
    Measure.map_add _ _ measurable_snd,
    map_snd_restrict_prod, map_snd_restrict_prod,
    map_snd_restrict_prod, map_snd_restrict_prod,
    vol_one₁, vol_one₂, add_comm]

lemma ν₂_map_fst : ν₂.map Prod.fst = ν₁.map Prod.fst := by
  have h := congrArg (Measure.map Prod.fst) balance
  rw [Measure.map_add _ _ measurable_fst, Measure.map_add _ _ measurable_fst, μPlus_map_fst] at h
  ext s hs
  have hs' := congrArg (fun m : Measure ℝ => m s) h
  simp only [Measure.add_apply] at hs'
  have hfin : (μMinus.map Prod.fst) s ≠ ⊤ := by
    have hle : (μMinus.map Prod.fst) s ≤ (μMinus.map Prod.fst) Set.univ := measure_mono (Set.subset_univ _)
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ, μMinus_univ] at hle
    exact ne_top_of_le_ne_top c_ne_top hle
  exact (ENNReal.add_left_inj hfin).mp hs'

lemma ν₂_map_snd : ν₂.map Prod.snd = ν₁.map Prod.snd := by
  have h := congrArg (Measure.map Prod.snd) balance
  rw [Measure.map_add _ _ measurable_snd, Measure.map_add _ _ measurable_snd, μPlus_map_snd] at h
  ext s hs
  have hs' := congrArg (fun m : Measure ℝ => m s) h
  simp only [Measure.add_apply] at hs'
  have hfin : (μMinus.map Prod.snd) s ≠ ⊤ := by
    have hle : (μMinus.map Prod.snd) s ≤ (μMinus.map Prod.snd) Set.univ := measure_mono (Set.subset_univ _)
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, μMinus_univ] at hle
    exact ne_top_of_le_ne_top c_ne_top hle
  exact (ENNReal.add_left_inj hfin).mp hs'

lemma ν₁_map_fst : ν₁.map Prod.fst = hypoexp [1, 1] := by
  rw [ν₁, Measure.map_map measurable_fst measurable_φ]
  rfl

lemma ν₁_map_snd : ν₁.map Prod.snd = hypoexp [1] := by
  have _ : IsProbabilityMeasure E := isProb_E
  rw [ν₁, Measure.map_map measurable_snd measurable_φ]
  change (E.prod E).map Prod.snd = E
  rw [Measure.map_snd_prod, measure_univ, one_smul]

def W : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}

lemma E_Iic_zero : E (Set.Iic 0) = 0 := by
  change (volume.withDensity (exponentialPDF 1)) (Set.Iic 0) = 0
  rw [withDensity_apply _ measurableSet_Iic,
    lintegral_exponentialPDF_eq_antiDeriv zero_lt_one 0]
  simp

lemma ν₁_Wc : ν₁ Wᶜ = 0 := by
  have _ : IsProbabilityMeasure E := isProb_E
  have hWc_meas : MeasurableSet Wᶜ :=
    (measurableSet_lt measurable_snd measurable_fst).compl
  rw [ν₁, Measure.map_apply measurable_φ hWc_meas]
  have hpre : φ ⁻¹' Wᶜ = Set.Iic (0 : ℝ) ×ˢ Set.univ := by
    ext ⟨u, v⟩
    simp only [Set.mem_preimage, Set.mem_compl_iff, W, Set.mem_ofPred_eq, φ,
      Set.mem_prod, Set.mem_Iic, Set.mem_univ, and_true, not_lt]
    constructor <;> intro h <;> linarith
  rw [hpre, Measure.prod_prod, E_Iic_zero, zero_mul]

lemma ν₂_Wc : ν₂ Wᶜ = 0 := by
  have hWc_meas : MeasurableSet Wᶜ :=
    (measurableSet_lt measurable_snd measurable_fst).compl
  have h1 : (ν₁ - μMinus) Wᶜ ≤ ν₁ Wᶜ := Measure.sub_le Wᶜ
  have h10 : (ν₁ - μMinus) Wᶜ = 0 := le_antisymm (h1.trans (le_of_eq ν₁_Wc)) bot_le
  have h20 : μPlus Wᶜ = 0 := by
    have he₁ : Wᶜ ∩ R₁₁ = ∅ := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, W, Set.mem_ofPred_eq, not_lt,
        R₁₁, Set.mem_prod, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hle, ⟨h1, _⟩, ⟨_, h4⟩⟩
      linarith
    have he₂ : Wᶜ ∩ R₂₂ = ∅ := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, W, Set.mem_ofPred_eq, not_lt,
        R₂₂, Set.mem_prod, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hle, ⟨h1, _⟩, ⟨_, h4⟩⟩
      linarith
    simp [μPlus, Measure.restrict_apply hWc_meas, he₁, he₂]
  simp [ν₂, h10, h20]

lemma diff_maps_ne :
    ν₁.map (fun p : ℝ × ℝ => p.1 - p.2) ≠ ν₂.map (fun p : ℝ × ℝ => p.1 - p.2) := by
  have _ : IsProbabilityMeasure ν₁ := isProb_ν₁
  intro heq
  let S : Set ℝ := Set.Ici (7 / 2 : ℝ)
  let T : Set (ℝ × ℝ) := (fun p : ℝ × ℝ => p.1 - p.2) ⁻¹' S
  have hsub_meas : Measurable (fun p : ℝ × ℝ => p.1 - p.2) := measurable_fst.sub measurable_snd
  have hS_meas : MeasurableSet S := measurableSet_Ici
  have hT_meas : MeasurableSet T := hS_meas.preimage hsub_meas
  have hν_eq : ν₁ T = ν₂ T := by
    have h := congrArg (fun m : Measure ℝ => m S) heq
    rw [Measure.map_apply hsub_meas hS_meas, Measure.map_apply hsub_meas hS_meas] at h
    exact h
  have hμPlus_T : μPlus T = 0 := by
    have he₁ : T ∩ R₁₁ = ∅ := by
      ext p
      simp only [Set.mem_inter_iff, T, S, Set.mem_preimage, Set.mem_Ici,
        R₁₁, Set.mem_prod, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hle, ⟨_, h2⟩, ⟨h3, _⟩⟩
      linarith
    have he₂ : T ∩ R₂₂ = ∅ := by
      ext p
      simp only [Set.mem_inter_iff, T, S, Set.mem_preimage, Set.mem_Ici,
        R₂₂, Set.mem_prod, Set.mem_Ioc, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hle, ⟨_, h2⟩, ⟨h3, _⟩⟩
      linarith
    simp [μPlus, Measure.restrict_apply hT_meas, he₁, he₂]
  have hμMinus_pos : 0 < μMinus T := by
    let Q : Set (ℝ × ℝ) := Set.Ioc (15 / 4 : ℝ) 4 ×ˢ Set.Ioc (0 : ℝ) (1 / 4)
    have hQ_sub : Q ⊆ T ∩ R₂₁ := by
      intro p hp
      refine ⟨?_, ⟨by linarith [hp.1.1], hp.1.2⟩, ⟨hp.2.1, by linarith [hp.2.2]⟩⟩
      change 7 / 2 ≤ p.1 - p.2
      linarith [hp.1.1, hp.2.2]
    have hQ_pos : 0 < vol2 Q := by
      rw [vol2, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc]
      exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
        (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
    have hle : c * vol2 Q ≤ μMinus T := by
      simp only [μMinus, Measure.smul_apply, Measure.add_apply, smul_eq_mul,
        Measure.restrict_apply hT_meas]
      calc c * vol2 Q
          ≤ c * vol2 (T ∩ R₂₁) := by gcongr
        _ ≤ c * (vol2 (T ∩ R₁₂) + vol2 (T ∩ R₂₁)) := by gcongr; exact le_add_self
    exact lt_of_lt_of_le (ENNReal.mul_pos c_pos.ne' hQ_pos.ne') hle
  have hbal_T := congrArg (fun m : Measure (ℝ × ℝ) => m T) balance
  simp only [Measure.add_apply, hμPlus_T, add_zero, ← hν_eq] at hbal_T
  have hν₁_fin : ν₁ T ≠ ⊤ := by
    have hle : ν₁ T ≤ ν₁ Set.univ := measure_mono (Set.subset_univ _)
    rw [measure_univ] at hle
    exact ne_top_of_le_ne_top ENNReal.one_ne_top hle
  have hzero : μMinus T = 0 := by
    have h' : ν₁ T + μMinus T = ν₁ T + 0 := by simpa using hbal_T
    exact (ENNReal.add_right_inj hν₁_fin).mp h'
  exact hμMinus_pos.ne' hzero

end OMA.P261580

open MeasureTheory ProbabilityTheory OMA.P261580 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261580.main) := by
  intro h
  have _ : IsProbabilityMeasure ν₁ := isProb_ν₁
  have _ : IsProbabilityMeasure ν₂ := isProb_ν₂
  let Ω := (ℝ × ℝ) × (ℝ × ℝ)
  let μ : Measure Ω := ν₁.prod ν₂
  let X : Ω → ℝ := fun ω => if ω.1.2 < ω.1.1 then ω.1.1 else 1
  let Y : Ω → ℝ := fun ω => if ω.1.2 < ω.1.1 then ω.1.2 else 0
  let X' : Ω → ℝ := fun ω => if ω.2.2 < ω.2.1 then ω.2.1 else 1
  let Y' : Ω → ℝ := fun ω => if ω.2.2 < ω.2.1 then ω.2.2 else 0
  have hW₁_meas : MeasurableSet {ω : Ω | ω.1.2 < ω.1.1} :=
    measurableSet_lt (measurable_snd.comp measurable_fst) (measurable_fst.comp measurable_fst)
  have hW₂_meas : MeasurableSet {ω : Ω | ω.2.2 < ω.2.1} :=
    measurableSet_lt (measurable_snd.comp measurable_snd) (measurable_fst.comp measurable_snd)
  have hX_meas : Measurable X := Measurable.ite hW₁_meas (measurable_fst.comp measurable_fst) measurable_const
  have hY_meas : Measurable Y := Measurable.ite hW₁_meas (measurable_snd.comp measurable_fst) measurable_const
  have hX'_meas : Measurable X' := Measurable.ite hW₂_meas (measurable_fst.comp measurable_snd) measurable_const
  have hY'_meas : Measurable Y' := Measurable.ite hW₂_meas (measurable_snd.comp measurable_snd) measurable_const
  have hX_ae : X =ᵐ[μ] fun ω => ω.1.1 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := Wᶜ ×ˢ Set.univ) ?_ (by rw [Measure.prod_prod, ν₁_Wc, zero_mul])
    intro ω hω
    refine ⟨fun hlt => hω (by dsimp [X]; rw [if_pos (show ω.1.2 < ω.1.1 from hlt)]), Set.mem_univ _⟩
  have hY_ae : Y =ᵐ[μ] fun ω => ω.1.2 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := Wᶜ ×ˢ Set.univ) ?_ (by rw [Measure.prod_prod, ν₁_Wc, zero_mul])
    intro ω hω
    refine ⟨fun hlt => hω (by dsimp [Y]; rw [if_pos (show ω.1.2 < ω.1.1 from hlt)]), Set.mem_univ _⟩
  have hX'_ae : X' =ᵐ[μ] fun ω => ω.2.1 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := Set.univ ×ˢ Wᶜ) ?_ (by rw [Measure.prod_prod, ν₂_Wc, mul_zero])
    intro ω hω
    refine ⟨Set.mem_univ _, fun hlt => hω (by dsimp [X']; rw [if_pos (show ω.2.2 < ω.2.1 from hlt)])⟩
  have hY'_ae : Y' =ᵐ[μ] fun ω => ω.2.2 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := Set.univ ×ˢ Wᶜ) ?_ (by rw [Measure.prod_prod, ν₂_Wc, mul_zero])
    intro ω hω
    refine ⟨Set.mem_univ _, fun hlt => hω (by dsimp [Y']; rw [if_pos (show ω.2.2 < ω.2.1 from hlt)])⟩
  have hμ_fst : μ.map Prod.fst = ν₁ := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hμ_snd : μ.map Prod.snd = ν₂ := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hmapX : μ.map X = OMA.S_mo_261580.hypoexp [1, 1] := by
    rw [Measure.map_congr hX_ae, show (fun ω : Ω => ω.1.1) = Prod.fst ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_fst measurable_fst, hμ_fst, ν₁_map_fst]
  have hmapY : μ.map Y = OMA.S_mo_261580.hypoexp [1] := by
    rw [Measure.map_congr hY_ae, show (fun ω : Ω => ω.1.2) = Prod.snd ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_snd measurable_fst, hμ_fst, ν₁_map_snd]
  have hmapX' : μ.map X' = OMA.S_mo_261580.hypoexp [1, 1] := by
    rw [Measure.map_congr hX'_ae, show (fun ω : Ω => ω.2.1) = Prod.fst ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_fst measurable_snd, hμ_snd, ν₂_map_fst, ν₁_map_fst]
  have hmapY' : μ.map Y' = OMA.S_mo_261580.hypoexp [1] := by
    rw [Measure.map_congr hY'_ae, show (fun ω : Ω => ω.2.2) = Prod.snd ∘ Prod.snd from rfl,
      ← Measure.map_map measurable_snd measurable_snd, hμ_snd, ν₂_map_snd, ν₁_map_snd]
  have hdiff_eq := h [1, 1] [1] (by norm_num) (by norm_num) (by simp) (by simp)
    Ω μ X Y X' Y' hX_meas hY_meas hX'_meas hY'_meas hmapX hmapY hmapX' hmapY'
    (fun ω => by dsimp [X, Y]; split_ifs with hlt <;> linarith)
    (fun ω => by dsimp [X', Y']; split_ifs with hlt <;> linarith)
  have hXY_ae : (fun ω => X ω - Y ω) =ᵐ[μ] fun ω => ω.1.1 - ω.1.2 := by
    filter_upwards [hX_ae, hY_ae] with ω h1 h2
    rw [h1, h2]
  have hX'Y'_ae : (fun ω => X' ω - Y' ω) =ᵐ[μ] fun ω => ω.2.1 - ω.2.2 := by
    filter_upwards [hX'_ae, hY'_ae] with ω h1 h2
    rw [h1, h2]
  have hsub_meas : Measurable (fun p : ℝ × ℝ => p.1 - p.2) := measurable_fst.sub measurable_snd
  rw [Measure.map_congr hXY_ae, Measure.map_congr hX'Y'_ae,
    show (fun ω : Ω => ω.1.1 - ω.1.2) = (fun p : ℝ × ℝ => p.1 - p.2) ∘ Prod.fst from rfl,
    show (fun ω : Ω => ω.2.1 - ω.2.2) = (fun p : ℝ × ℝ => p.1 - p.2) ∘ Prod.snd from rfl,
    ← Measure.map_map hsub_meas measurable_fst,
    ← Measure.map_map hsub_meas measurable_snd,
    hμ_fst, hμ_snd] at hdiff_eq
  exact diff_maps_ne hdiff_eq
