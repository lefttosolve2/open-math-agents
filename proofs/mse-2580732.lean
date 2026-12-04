import OMAStatements.S_mse_2580732

open MeasureTheory Cardinal OMA.S_mse_2580732

namespace OMA.Mse2580732Proof

/-- The `n`-th pre-Cantor set has Lebesgue measure at most `(2/3)^n`. -/
theorem volume_preCantorSet_le (n : ℕ) :
    volume (preCantorSet n) ≤ ENNReal.ofReal ((2 / 3) ^ n) := by
  induction n with
  | zero => simp [Real.volume_Icc]
  | succ n ih =>
    have h1 : (fun x : ℝ => x / 3) '' preCantorSet n =
        AffineMap.homothety (0 : ℝ) (1 / 3 : ℝ) '' preCantorSet n := by
      congr 1
      funext x
      simp [AffineMap.homothety_apply]
      ring
    have h2 : (fun x : ℝ => (2 + x) / 3) '' preCantorSet n =
        AffineMap.homothety (1 : ℝ) (1 / 3 : ℝ) '' preCantorSet n := by
      congr 1
      funext x
      simp [AffineMap.homothety_apply]
      ring
    have e1 := MeasureTheory.Measure.addHaar_image_homothety (μ := (volume : Measure ℝ))
      (0 : ℝ) (1 / 3 : ℝ) (preCantorSet n)
    have e2 := MeasureTheory.Measure.addHaar_image_homothety (μ := (volume : Measure ℝ))
      (1 : ℝ) (1 / 3 : ℝ) (preCantorSet n)
    rw [preCantorSet_succ]
    calc volume ((fun x : ℝ => x / 3) '' preCantorSet n ∪
          (fun x : ℝ => (2 + x) / 3) '' preCantorSet n)
        ≤ volume ((fun x : ℝ => x / 3) '' preCantorSet n) +
          volume ((fun x : ℝ => (2 + x) / 3) '' preCantorSet n) := measure_union_le _ _
      _ = ENNReal.ofReal (1 / 3) * volume (preCantorSet n) +
          ENNReal.ofReal (1 / 3) * volume (preCantorSet n) := by
        rw [h1, h2, e1, e2]
        norm_num
      _ ≤ ENNReal.ofReal (1 / 3) * ENNReal.ofReal ((2 / 3) ^ n) +
          ENNReal.ofReal (1 / 3) * ENNReal.ofReal ((2 / 3) ^ n) := by gcongr
      _ = ENNReal.ofReal ((2 / 3) ^ (n + 1)) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1
        ring

theorem volume_cantorSet : volume cantorSet = 0 := by
  refine le_antisymm ?_ (by positivity)
  apply ge_of_tendsto' (f := fun n : ℕ => ENNReal.ofReal ((2 / 3) ^ n))
    (x := Filter.atTop)
  · rw [← ENNReal.ofReal_zero]
    apply ENNReal.tendsto_ofReal
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  · intro n
    exact (measure_mono (Set.iInter_subset _ n)).trans (volume_preCantorSet_le n)

theorem mk_cantorSet : #cantorSet = 𝔠 := by
  rw [Cardinal.mk_congr cantorSetEquivNatToBool]
  simp

end OMA.Mse2580732Proof

open OMA.Mse2580732Proof

theorem OMA.solution : type_of% @OMA.S_mse_2580732.main := by
  intro M _ _ _ _ n hn hM
  obtain ⟨_, hsc, hloc⟩ := hM
  obtain ⟨p⟩ := (inferInstance : Nonempty M)
  obtain ⟨U, -, -, φ, hφ, hmeas⟩ := hloc p
  -- the null set `S = Cᴺ` of cardinality `𝔠`
  have i0 : Fin n := ⟨0, hn⟩
  let S : Set (Fin n → ℝ) := Set.univ.pi fun _ => cantorSet
  have hS0 : volume S = 0 := by
    simp only [S, volume_pi_pi, volume_cantorSet]
    exact Finset.prod_eq_zero (Finset.mem_univ i0) rfl
  have hSc : 𝔠 ≤ #S := by
    rw [← mk_cantorSet]
    refine Cardinal.mk_le_of_injective (f := fun x : cantorSet =>
      (⟨fun _ => (x : ℝ), fun i _ => x.2⟩ : S)) ?_
    intro x y h
    have := congrArg (fun z : S => (z : Fin n → ℝ) i0) h
    exact Subtype.ext this
  -- measurable sets of `U` number at most `𝔠`
  have hU : #{t : Set U | MeasurableSet t} ≤ 𝔠 := by
    have hM : #{s : Set M | MeasurableSet s} ≤ 𝔠 := by
      have hb := (TopologicalSpace.isBasis_countableBasis M).borel_eq_generateFrom
      have he : (‹MeasurableSpace M›) = MeasurableSpace.generateFrom
          (TopologicalSpace.countableBasis M) := by
        rw [BorelSpace.measurable_eq (α := M), hb]
      have hcount := (TopologicalSpace.countable_countableBasis M).le_aleph0
      have := MeasurableSpace.cardinal_measurableSet_le_continuum
        (s := TopologicalSpace.countableBasis M) (hcount.trans aleph0_le_continuum)
      rw [← he] at this
      exact this
    refine le_trans ?_ hM
    refine Cardinal.mk_le_of_surjective
      (f := fun s : {s : Set M | MeasurableSet s} =>
        (⟨((↑) : U → M) ⁻¹' s.1, measurable_subtype_coe s.2⟩ : {t : Set U | MeasurableSet t})) ?_
    rintro ⟨t, ht⟩
    obtain ⟨s, hs, rfl⟩ := ht
    exact ⟨⟨s, hs⟩, rfl⟩
  -- every subset of `S` pulls back to a distinct measurable set of `U`
  have hinj : #(Set S) ≤ #{t : Set U | MeasurableSet t} := by
    refine Cardinal.mk_le_of_injective
      (f := fun s : Set S => (⟨φ ⁻¹' (((↑) : S → (Fin n → ℝ)) '' s),
        hmeas _ (NullMeasurableSet.of_null (measure_mono_null (by rintro _ ⟨x, -, rfl⟩; exact x.2) hS0))⟩ : {t : Set U | MeasurableSet t})) ?_
    intro s s' h
    have h1 := congrArg Subtype.val h
    simp only at h1
    have h2 := (Set.preimage_injective.2 hφ.2) h1
    exact Set.image_injective.2 Subtype.coe_injective h2
  have key : 2 ^ 𝔠 ≤ 𝔠 := by
    calc (2 : Cardinal) ^ 𝔠 ≤ 2 ^ #S := Cardinal.power_le_power_left two_ne_zero hSc
      _ = #(Set S) := Cardinal.mk_set.symm
      _ ≤ _ := hinj
      _ ≤ 𝔠 := hU
  exact absurd key (not_le.2 (Cardinal.cantor 𝔠))
