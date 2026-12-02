import OMAStatements.S_mse_2580732
import Mathlib

open OMA.S_mse_2580732 MeasureTheory Cardinal

namespace OMA.P_mse_2580732

lemma image_div_three (P : Set ℝ) :
    (· / 3) '' P = AffineMap.homothety (0 : ℝ) (1 / 3 : ℝ) '' P := by
  congr 1
  funext x
  simp [AffineMap.homothety_apply]
  ring

lemma image_two_add_div_three (P : Set ℝ) :
    (fun x ↦ (2 + x) / 3) '' P = AffineMap.homothety (1 : ℝ) (1 / 3 : ℝ) '' P := by
  congr 1
  funext x
  simp [AffineMap.homothety_apply]
  ring

lemma volume_homothety_third (c : ℝ) (P : Set ℝ) :
    volume (AffineMap.homothety c (1 / 3 : ℝ) '' P) = ENNReal.ofReal (1 / 3) * volume P := by
  rw [Measure.addHaar_image_homothety]
  simp

lemma volume_preCantorSet_le (k : ℕ) :
    volume (preCantorSet k) ≤ ENNReal.ofReal ((2 / 3 : ℝ) ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [preCantorSet_succ]
    calc volume ((· / 3) '' preCantorSet k ∪ (fun x ↦ (2 + x) / 3) '' preCantorSet k)
        ≤ volume ((· / 3) '' preCantorSet k) + volume ((fun x ↦ (2 + x) / 3) '' preCantorSet k) :=
          measure_union_le _ _
      _ = ENNReal.ofReal (1 / 3) * volume (preCantorSet k)
            + ENNReal.ofReal (1 / 3) * volume (preCantorSet k) := by
          rw [image_div_three, image_two_add_div_three, volume_homothety_third,
            volume_homothety_third]
      _ ≤ ENNReal.ofReal (1 / 3) * ENNReal.ofReal ((2 / 3 : ℝ) ^ k)
            + ENNReal.ofReal (1 / 3) * ENNReal.ofReal ((2 / 3 : ℝ) ^ k) := by
          gcongr
      _ = ENNReal.ofReal ((2 / 3 : ℝ) ^ (k + 1)) := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
          congr 1
          ring

lemma volume_cantorSet : volume cantorSet = 0 := by
  have hle : ∀ k, volume cantorSet ≤ ENNReal.ofReal ((2 / 3 : ℝ) ^ k) := fun k =>
    (measure_mono (Set.iInter_subset _ k)).trans (volume_preCantorSet_le k)
  have ht : Filter.Tendsto (fun k : ℕ => ENNReal.ofReal ((2 / 3 : ℝ) ^ k)) Filter.atTop
      (nhds 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num))
  exact le_antisymm (ge_of_tendsto' ht hle) (zero_le)

lemma mk_cantorSet : #cantorSet = 𝔠 := by
  rw [Cardinal.mk_congr cantorSetEquivNatToBool]
  simp

lemma card_measurableSet_le {U : Type} [TopologicalSpace U] [SecondCountableTopology U]
    [MeasurableSpace U] [BorelSpace U] : #{t : Set U | MeasurableSet t} ≤ 𝔠 := by
  have e : (inferInstance : MeasurableSpace U) =
      MeasurableSpace.generateFrom (TopologicalSpace.countableBasis U) :=
    (BorelSpace.measurable_eq).trans
      (TopologicalSpace.isBasis_countableBasis U).borel_eq_generateFrom
  have h := MeasurableSpace.cardinal_measurableSet_le_continuum
    (s := TopologicalSpace.countableBasis U)
    ((Cardinal.mk_le_aleph0_iff.mpr (TopologicalSpace.countable_countableBasis U).to_subtype).trans
      Cardinal.aleph0_le_continuum)
  rw [← e] at h
  exact h

end OMA.P_mse_2580732

open OMA.P_mse_2580732 in
theorem OMA.solution : type_of% @OMA.S_mse_2580732.main := by
  intro M _ _ _ _ n hn
  rintro ⟨_, hsc, h⟩
  obtain ⟨p⟩ := ‹Nonempty M›
  obtain ⟨U, -, -, φ, hφ, hmeas⟩ := h p
  let i0 : Fin n := ⟨0, hn⟩
  set Z : Set (Fin n → ℝ) := {x | x i0 ∈ cantorSet} with hZdef
  have hZ : volume Z = 0 := by
    have : Z = Set.univ.pi (fun i => if i = i0 then cantorSet else Set.univ) := by
      ext x
      simp only [hZdef, Set.mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · intro hx i
        split_ifs with hi
        · subst hi; exact hx
        · exact Set.mem_univ _
      · intro hx
        simpa using hx i0
    rw [this, volume_pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i0) (by simp [volume_cantorSet])
  let g : cantorSet → (Fin n → ℝ) := fun c _ => (c : ℝ)
  have hg : Function.Injective g := by
    intro a b hab
    exact Subtype.ext (congrFun hab i0)
  have hgZ : ∀ c, g c ∈ Z := fun c => c.2
  let F : Set cantorSet → {t : Set U | MeasurableSet t} := fun T =>
    ⟨φ ⁻¹' (g '' T), hmeas _ (NullMeasurableSet.of_null (measure_mono_null
      (by rintro _ ⟨c, -, rfl⟩; exact hgZ c) hZ))⟩
  have hF : Function.Injective F := by
    intro T T' hTT'
    have h1 : φ ⁻¹' (g '' T) = φ ⁻¹' (g '' T') := congrArg Subtype.val hTT'
    exact Set.image_injective.mpr hg (Set.preimage_injective.mpr hφ.2 h1)
  have := hsc
  have h1 := Cardinal.mk_le_of_injective hF
  rw [Cardinal.mk_set, mk_cantorSet] at h1
  exact absurd (h1.trans card_measurableSet_le) (not_le.mpr (Cardinal.cantor 𝔠))
