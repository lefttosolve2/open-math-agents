import OMAStatements.S_mo_283791

-- Credit: @Oceanswave

/-!
# Proof of mo-283791: Broken Stick Triangle Probability Equals 1/4

The region `triangleCuts` decomposes as the disjoint union `T₁ ∪ T₂` of two open right triangles
symmetric across the diagonal `x = y`. Via the volume-preserving swap `(x, y) ↦ (y, x)` and the
volume-preserving reflection `(x, y) ↦ (1/2 - x, 3/2 - y)`, `T₁` and `T₂` reassemble (up to a
measure-zero diagonal segment) into the open square `(0, 1/2) × (1/2, 1)` of area `1/4`.
-/

open MeasureTheory Set OMA.S_mo_283791

theorem OMA.solution : type_of% @OMA.S_mo_283791.main := by
  let Q : Set (ℝ × ℝ) := Ioo (0 : ℝ) (1 / 2) ×ˢ Ioo (1 / 2 : ℝ) 1
  let T₁ : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < 1 / 2 ∧ 1 / 2 < p.2 ∧ p.2 < p.1 + 1 / 2}
  let T₂ : Set (ℝ × ℝ) := {p | 1 / 2 < p.1 ∧ p.1 < 1 ∧ p.1 - 1 / 2 < p.2 ∧ p.2 < 1 / 2}
  let T₁' : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < 1 / 2 ∧ p.1 + 1 / 2 < p.2 ∧ p.2 < 1}
  let D : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < 1 / 2 ∧ p.2 = p.1 + 1 / 2}
  have hTC : triangleCuts = T₁ ∪ T₂ := by
    ext ⟨x, y⟩
    simp only [triangleCuts, T₁, T₂, Set.mem_union, Set.mem_Icc, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, h1, h2, h3⟩
      rcases le_total x y with hxy | hyx
      · rw [min_eq_left hxy, max_eq_right hxy] at h1 h2 h3
        exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩
      · rw [min_eq_right hyx, max_eq_left hyx] at h1 h2 h3
        exact Or.inr ⟨by linarith, by linarith, by linarith, by linarith⟩
    · rintro (⟨hx0, hx1, hy0, hy1⟩ | ⟨hx0, hx1, hy0, hy1⟩)
      · have hxy : x ≤ y := by linarith
        rw [min_eq_left hxy, max_eq_right hxy]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          by linarith, by linarith, by linarith⟩
      · have hyx : y ≤ x := by linarith
        rw [min_eq_right hyx, max_eq_left hyx]
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
          by linarith, by linarith, by linarith⟩
  have hQ : Q = (T₁ ∪ T₁') ∪ D := by
    ext ⟨x, y⟩
    simp only [Q, T₁, T₁', D, Set.mem_prod, Set.mem_Ioo, Set.mem_union]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩
      rcases lt_trichotomy y (x + 1 / 2) with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨hx0, hx1, hy0, hlt⟩)
      · exact Or.inr ⟨hx0, hx1, heq⟩
      · exact Or.inl (Or.inr ⟨hx0, hx1, hgt, hy1⟩)
    · rintro ((⟨hx0, hx1, hy0, hy1⟩ | ⟨hx0, hx1, hy0, hy1⟩) | ⟨hx0, hx1, hxy⟩)
      · exact ⟨⟨hx0, hx1⟩, ⟨hy0, by linarith⟩⟩
      · exact ⟨⟨hx0, hx1⟩, ⟨by linarith, hy1⟩⟩
      · exact ⟨⟨hx0, hx1⟩, ⟨by linarith, by linarith⟩⟩
  have hT₁_meas : MeasurableSet T₁ := by
    have h : T₁ = {p : ℝ × ℝ | (0 : ℝ) < p.1} ∩ {p | p.1 < 1 / 2} ∩
        {p | (1 / 2 : ℝ) < p.2} ∩ {p | p.2 < p.1 + 1 / 2} := by
      ext p; simp only [T₁, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [h]
    exact ((((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).inter
      (isOpen_lt continuous_const continuous_snd)).inter
      (isOpen_lt continuous_snd (continuous_fst.add continuous_const))).measurableSet
  have hT₂_meas : MeasurableSet T₂ := by
    have h : T₂ = {p : ℝ × ℝ | (1 / 2 : ℝ) < p.1} ∩ {p | p.1 < 1} ∩
        {p | p.1 - 1 / 2 < p.2} ∩ {p | p.2 < 1 / 2} := by
      ext p; simp only [T₂, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [h]
    exact ((((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).inter
      (isOpen_lt (continuous_fst.sub continuous_const) continuous_snd)).inter
      (isOpen_lt continuous_snd continuous_const)).measurableSet
  have hT₁'_meas : MeasurableSet T₁' := by
    have h : T₁' = {p : ℝ × ℝ | (0 : ℝ) < p.1} ∩ {p | p.1 < 1 / 2} ∩
        {p | p.1 + 1 / 2 < p.2} ∩ {p | p.2 < 1} := by
      ext p; simp only [T₁', Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [h]
    exact ((((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).inter
      (isOpen_lt (continuous_fst.add continuous_const) continuous_snd)).inter
      (isOpen_lt continuous_snd continuous_const)).measurableSet
  have hD_meas : MeasurableSet D := by
    have h : D = ({p : ℝ × ℝ | (0 : ℝ) < p.1} ∩ {p | p.1 < 1 / 2}) ∩
        {p | p.2 = p.1 + 1 / 2} := by
      ext p; simp only [D, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
    rw [h]
    exact (((isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt continuous_fst continuous_const)).measurableSet).inter
      (isClosed_eq continuous_snd (continuous_fst.add continuous_const)).measurableSet
  have hdisj12 : Disjoint T₁ T₂ :=
    Set.disjoint_left.mpr fun p h1 h2 => by linarith [h1.2.1, h2.1]
  have hdisj11' : Disjoint T₁ T₁' :=
    Set.disjoint_left.mpr fun p h1 h2 => by linarith [h1.2.2.2, h2.2.2.1]
  have hdisjD : Disjoint (T₁ ∪ T₁') D :=
    Set.disjoint_left.mpr fun p h1 h2 => by
      rcases h1 with h1 | h1
      · linarith [h1.2.2.2, h2.2.2]
      · linarith [h1.2.2.1, h2.2.2]
  have hD_zero : volume D = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hD_meas]
    have hfiber : ∀ x : ℝ, volume (Prod.mk x ⁻¹' D) = 0 := fun x =>
      measure_mono_null (fun y hy => by exact hy.2.2) (measure_singleton (x + 1 / 2))
    simp [hfiber]
  have hT₂_eq : volume T₂ = volume T₁ := by
    have hpre : Prod.swap ⁻¹' T₁ = T₂ := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Prod.swap_prod_mk, T₁, T₂, Set.mem_ofPred_eq]
      constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    rw [Measure.volume_eq_prod, ← hpre]
    exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
      (ν := (volume : Measure ℝ))).measure_preimage hT₁_meas.nullMeasurableSet
  have hT₁'_eq : volume T₁' = volume T₁ := by
    let φ : ℝ × ℝ → ℝ × ℝ := Prod.map (fun x => (1 / 2 : ℝ) - x) (fun y => (3 / 2 : ℝ) - y)
    have hpre : φ ⁻¹' T₁ = T₁' := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, φ, Prod.map_apply, T₁, T₁', Set.mem_ofPred_eq]
      constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    have hφ : MeasurePreserving φ (volume.prod volume) (volume.prod volume) :=
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) (1 / 2 : ℝ)).prod
        (Measure.measurePreserving_sub_left (volume : Measure ℝ) (3 / 2 : ℝ))
    rw [Measure.volume_eq_prod, ← hpre]
    exact hφ.measure_preimage hT₁_meas.nullMeasurableSet
  have hQ_vol : volume Q = 1 / 4 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by norm_num)]
    have hprod : ((1 / 2 : ℝ) - 0) * (1 - 1 / 2) = 1 / 4 := by norm_num
    rw [hprod, ENNReal.ofReal_div_of_pos (by norm_num)]
    simp [ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  calc volume triangleCuts
      = volume (T₁ ∪ T₂) := by rw [hTC]
    _ = volume T₁ + volume T₂ := measure_union hdisj12 hT₂_meas
    _ = volume T₁ + volume T₁' + volume D := by rw [hT₂_eq, hT₁'_eq, hD_zero, add_zero]
    _ = volume (T₁ ∪ T₁') + volume D := by rw [measure_union hdisj11' hT₁'_meas]
    _ = volume ((T₁ ∪ T₁') ∪ D) := (measure_union hdisjD hD_meas).symm
    _ = volume Q := by rw [hQ]
    _ = 1 / 4 := hQ_vol
