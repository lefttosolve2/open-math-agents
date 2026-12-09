import OMAStatements.S_mo_492656
import Mathlib

open MeasureTheory Set TopologicalSpace
open scoped Cardinal NNReal unitInterval

namespace OMA.S_mo_492656

private theorem exists_nonBorel : ∃ A : Set I, ¬ MeasurableSet A := by
  obtain ⟨basis, hCount, _, hBasis⟩ := exists_countable_basis I
  have hGen : (inferInstance : MeasurableSpace I) = MeasurableSpace.generateFrom basis :=
    (BorelSpace.measurable_eq (α := I)).trans hBasis.borel_eq_generateFrom
  have hCard : #{A : Set I | MeasurableSet A} ≤ 𝔠 := by
    calc
      _ = #{A : Set I | MeasurableSet[MeasurableSpace.generateFrom basis] A} :=
        congrArg (fun m : MeasurableSpace I => #{A : Set I | MeasurableSet[m] A}) hGen
      _ ≤ 𝔠 := MeasurableSpace.cardinal_measurableSet_le_continuum
        ((Cardinal.le_aleph0_iff_set_countable.mpr hCount).trans Cardinal.aleph0_le_continuum)
  by_contra! h
  have hAll : {A : Set I | MeasurableSet A} = Set.univ := Set.eq_univ_of_forall h
  have hInterval : #(I : Set ℝ) = 𝔠 := Cardinal.mk_Icc_real zero_lt_one
  rw [hAll, Cardinal.mk_univ, Cardinal.mk_set, hInterval] at hCard
  exact (not_le_of_gt (Cardinal.cantor 𝔠)) hCard

private noncomputable def bit (A : Set I) : I → ℝ :=
  A.indicator fun _ => 1

private theorem bit_not_measurable {A : Set I} (hA : ¬ MeasurableSet A) :
    ¬ Measurable (bit A) := by
  intro hb
  have hPreimage : bit A ⁻¹' ({1} : Set ℝ) = A := by
    ext q
    by_cases hq : q ∈ A <;> simp [bit, hq]
  exact hA (hPreimage ▸ hb (measurableSet_singleton 1))

private noncomputable def observation (A : Set I) (t : ℝ≥0) (q : I) : ℝ :=
  (q : ℝ) + min (max ((t : ℝ) - 1) 0) 1 * (bit A q - (q : ℝ))

private theorem observation_early (A : Set I) {t : ℝ≥0} (ht : t ≤ 1) (q : I) :
    observation A t q = (q : ℝ) := by
  have hReal : (t : ℝ) ≤ 1 := by exact_mod_cast ht
  simp [observation, max_eq_right (sub_nonpos.mpr hReal)]

private theorem observation_two (A : Set I) : observation A 2 = bit A := by
  funext q
  norm_num [observation]

private noncomputable def diagonalBit (A : Set I) (t : ℝ≥0) (q : I) : ℝ :=
  if (t : ℝ) = (q : ℝ) then bit A q else 0

private theorem diagonal_at (A : Set I) (q : I) :
    diagonalBit A (unitInterval.toNNReal q) q = bit A q := by
  simp [diagonalBit]

private theorem time_le_one (q : I) : unitInterval.toNNReal q ≤ 1 := by
  exact q.2.2

private theorem diagonal_adapted {m : MeasurableSpace I} (f : Filtration ℝ≥0 m)
    (hState : ∀ t, Measurable[f t] ((↑) : I → ℝ)) (A : Set I) :
    Adapted f (diagonalBit A) := by
  intro t
  have hFiber : MeasurableSet[f t] {q : I | (t : ℝ) = (q : ℝ)} :=
    measurableSet_eq_fun measurable_const (hState t)
  by_cases h : ∃ q : I, (t : ℝ) = (q : ℝ)
  · obtain ⟨q₀, hq₀⟩ := h
    have hEq : diagonalBit A t = fun q : I => if (t : ℝ) = (q : ℝ) then bit A q₀ else 0 := by
      funext q
      by_cases hq : (t : ℝ) = (q : ℝ)
      · have hStateEq : q = q₀ := Subtype.ext (hq.symm.trans hq₀)
        subst q
        rfl
      · simp [diagonalBit, hq]
    rw [hEq]
    exact Measurable.ite hFiber measurable_const measurable_const
  · have hEq : diagonalBit A t = fun _ => 0 := by
      funext q
      exact if_neg (fun hq => h ⟨q, hq⟩)
    rw [hEq]
    exact measurable_const

private theorem counterexample : type_of% @main := by
  classical
  obtain ⟨A, hA⟩ := exists_nonBorel
  have hb : ¬ Measurable (bit A) := bit_not_measurable hA
  let stateBorel : MeasurableSpace I := Subtype.instMeasurableSpace
  have hStateBorel : Measurable[stateBorel] ((↑) : I → ℝ) := measurable_subtype_coe
  have hTimeBorel : Measurable[stateBorel] unitInterval.toNNReal :=
    unitInterval.toNNReal_continuous.measurable
  have hBorelInputs : Measurable[stateBorel]
      (fun q : I => (unitInterval.toNNReal q, fun _ : ℕ => (q : ℝ))) :=
    hTimeBorel.prodMk (measurable_pi_lambda _ (fun _ => hStateBorel))
  let m : MeasurableSpace I := ⨆ t : ℝ≥0, MeasurableSpace.comap (observation A t) (borel ℝ)
  have hObservation (t : ℝ≥0) : Measurable[m] (observation A t) := by
    apply measurable_iff_comap_le.mpr
    rw [BorelSpace.measurable_eq (α := ℝ)]
    exact le_iSup (fun u => MeasurableSpace.comap (observation A u) (borel ℝ)) t
  have hStrong (t : ℝ≥0) : StronglyMeasurable[m] (observation A t) :=
    (hObservation t).stronglyMeasurable
  let f := Filtration.natural (observation A) hStrong
  have hZero : observation A 0 = ((↑) : I → ℝ) :=
    funext (observation_early A zero_le_one)
  have hState (t : ℝ≥0) : Measurable[f t] ((↑) : I → ℝ) := by
    rw [← hZero]
    apply measurable_iff_comap_le.mpr
    change MeasurableSpace.comap (observation A 0) _ ≤
      ⨆ u ≤ t, MeasurableSpace.comap (observation A u) _
    exact le_iSup_of_le 0 (le_iSup_of_le (show 0 ≤ t from zero_le) le_rfl)
  refine ⟨observation A, diagonalBit A, hStrong, ?_, ?_, diagonal_adapted f hState A, ?_, ?_⟩
  · intro q t
    apply Continuous.continuousWithinAt
    unfold observation
    fun_prop
  · rw [← BorelSpace.measurable_eq (α := ℝ≥0)]
    have hFullState : Measurable[m] ((↑) : I → ℝ) := hZero ▸ hObservation 0
    have hFullBit : Measurable[m] (bit A) := observation_two A ▸ hObservation 2
    have hDiagonal : MeasurableSet[(inferInstance : MeasurableSpace ℝ≥0).prod m]
        {p : ℝ≥0 × I | (p.1 : ℝ) = (p.2 : ℝ)} :=
      measurableSet_eq_fun (measurable_coe_nnreal_real.comp measurable_fst)
        (hFullState.comp measurable_snd)
    exact Measurable.ite hDiagonal (hFullBit.comp measurable_snd) measurable_const
  · rintro ⟨r, F, hF, hFactor⟩
    have hEq (q : I) :
        bit A q = F (unitInterval.toNNReal q, fun _ : ℕ => (q : ℝ)) := by
      have hStopped : (fun n => observation A (min (r n) 1) q) = fun _ : ℕ => (q : ℝ) :=
        funext fun n => observation_early A (min_le_right (r n) 1) q
      simpa only [min_eq_left (time_le_one q), diagonal_at, hStopped] using
        hFactor (unitInterval.toNNReal q) 1 q (time_le_one q)
    apply hb
    rw [funext hEq]
    exact hF.comp hBorelInputs
  · intro hProgressive
    have hOne : f 1 ≤ stateBorel := by
      change (⨆ u ≤ (1 : ℝ≥0), MeasurableSpace.comap (observation A u) _) ≤ _
      refine iSup₂_le fun u hu => measurable_iff_comap_le.mp ?_
      rw [show observation A u = ((↑) : I → ℝ) from funext (observation_early A hu)]
      exact hStateBorel
    have hStateAtOne : Measurable[stateBorel, f 1] (@id I) :=
      measurable_id.mono hOne le_rfl
    have hInput : Measurable[stateBorel,
        (inferInstance : MeasurableSpace (Set.Iic (1 : ℝ≥0))).prod (f 1)]
        (fun q : I => (⟨unitInterval.toNNReal q, time_le_one q⟩, q)) :=
      hTimeBorel.subtype_mk.prodMk hStateAtOne
    apply hb
    simpa only [Function.comp_def, id_eq, diagonal_at] using (hProgressive 1).comp hInput

end OMA.S_mo_492656

theorem OMA.solution : type_of% @OMA.S_mo_492656.main :=
  OMA.S_mo_492656.counterexample
