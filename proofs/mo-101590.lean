-- Streamlined counterexample proof for mo-101590, retaining the construction of @joaonevess.
import OMAStatements.S_mo_101590

open scoped MeasureTheory NNReal
open MeasureTheory

namespace FiltrationCounterexample

abbrev Interval := Set.Ioo (1 : ℝ) 2
abbrev Sample := Interval × Bool

def time (ω : Sample) : ℝ≥0 := ⟨ω.1, by linarith [ω.1.2.1]⟩

noncomputable def process (t : ℝ≥0) (ω : Sample) : ℝ :=
  if t = 0 then ω.1
  else if ω.2 ∧ ((t : ℝ) = ω.1 - 1 ∨ (ω.1 : ℝ) < t) then 1 else 0

abbrev countableDiff : MeasurableSpace Sample where
  MeasurableSet' A := {r : Interval | ¬ ((r, false) ∈ A ↔ (r, true) ∈ A)}.Countable
  measurableSet_empty := by simp
  measurableSet_compl A hA := by
    apply hA.mono
    intro r hr h
    exact hr (by simpa only [Set.mem_compl_iff] using not_congr h)
  measurableSet_iUnion A hA := (Set.countable_iUnion hA).mono fun r hr => by
    by_contra h
    apply hr
    simp only [Set.mem_iUnion] at h ⊢
    exact exists_congr fun n => by by_contra hn; exact h ⟨n, hn⟩

end FiltrationCounterexample

open MeasureTheory FiltrationCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_101590.main) := by
  classical
  intro H
  letI : MeasurableSpace Sample := ⊤
  have hX : ∀ t, Measurable (process t) := fun _ => measurable_from_top
  let F := Filtration.natural process fun t => (hX t).stronglyMeasurable
  have hzero (t : ℝ≥0) : Measurable[F t] (fun ω : Sample => (ω.1 : ℝ)) := by
    have h0 : MeasurableSpace.comap (process 0) inferInstance ≤ F t :=
      le_iSup₂ (f := fun j (_ : j ≤ t) => MeasurableSpace.comap (process j) inferInstance) 0 zero_le
    rw [show (fun ω : Sample => (ω.1 : ℝ)) = process 0 by funext ω; simp [process]]
    exact Measurable.of_comap_le h0
  have hT : IsStoppingTime F (fun ω => (time ω : WithTop ℝ≥0)) := fun t => by
    let := F t
    simp only [WithTop.coe_le_coe]
    change MeasurableSet {ω : Sample | (ω.1 : ℝ) ≤ (t : ℝ)}
    exact measurableSet_le (hzero t) measurable_const
  have hbound : ∀ ω : Sample, time ω ≤ 2 := fun ω => ω.1.2.2.le
  have heq := H Sample process hX time hT ⟨2, hbound⟩
  let A : Set Sample := {ω | ω.2 = true}
  have hA : MeasurableSet[hT.measurableSpace] A := by
    rw [hT.measurableSet]
    have hstep (t : ℝ≥0) : MeasurableSet[F t] (A ∩ {ω | time ω ≤ t}) := by
      let := F t
      by_cases ht : 1 < (t : ℝ)
      · let s : ℝ≥0 := ⟨(t : ℝ) - 1, by linarith⟩
        have htm : t ≠ 0 := fun h => by norm_num [h] at ht
        have hsm : s ≠ 0 := fun h => by have := congrArg (fun r : ℝ≥0 => (r : ℝ)) h; change (t : ℝ) - 1 = 0 at this; linarith
        have hsplit : A ∩ {ω | time ω ≤ t} =
            ({ω : Sample | (ω.1 : ℝ) < t} ∩ process t ⁻¹' {1}) ∪
              ({ω : Sample | (ω.1 : ℝ) = t} ∩ process s ⁻¹' {1}) := by
          ext ω
          simp only [A, Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_preimage,
            Set.mem_singleton_iff, process, htm, hsm, if_false]
          change (ω.2 = true ∧ (ω.1 : ℝ) ≤ t) ↔ _
          rcases lt_trichotomy (ω.1 : ℝ) t with hlt | heq | hgt
          · simp [hlt, hlt.le, hlt.ne]
          · simp [heq, show (s : ℝ) = (t : ℝ) - 1 from rfl]
          · simp [hgt.not_ge, hgt.ne', hgt.not_gt]
        rw [hsplit]
        have hmem (u : ℝ≥0) (hu : u ≤ t) : MeasurableSet[F t] (process u ⁻¹' {1}) :=
          le_iSup₂ (f := fun j (_ : j ≤ t) => MeasurableSpace.comap (process j) inferInstance) u hu _
            (comap_measurable _ (measurableSet_singleton _))
        exact ((measurableSet_lt (hzero t) measurable_const).inter (hmem t le_rfl)).union
          ((measurableSet_eq_fun (hzero t) measurable_const).inter (hmem s (by change (t : ℝ) - 1 ≤ t; linarith)))
      · have hnone : {ω : Sample | time ω ≤ t} = ∅ := Set.eq_empty_of_forall_notMem fun ω h =>
          not_le.mpr ((not_lt.mp ht).trans_lt ω.1.2.1) h
        rw [hnone, Set.inter_empty]; exact MeasurableSet.empty
    have h2 := hstep 2
    have huniv : {ω : Sample | time ω ≤ 2} = Set.univ := Set.eq_univ_of_forall hbound
    rw [huniv, Set.inter_univ] at h2
    refine ⟨le_iSup (F : ℝ≥0 → MeasurableSpace Sample) 2 A h2, fun t => ?_⟩
    simp only [WithTop.coe_le_coe]
    exact hstep t
  rw [heq] at hA
  have hle (t : ℝ≥0) : MeasurableSpace.comap (fun ω => process (min (time ω) t) ω) inferInstance ≤ countableDiff := by
    rintro S ⟨B, _, rfl⟩
    refine ((Set.countable_singleton ((t : ℝ) + 1)).preimage Subtype.val_injective).mono fun r hr => ?_
    by_contra h
    have hne : (t : ℝ) ≠ (r : ℝ) - 1 := fun e => h (by change (r : ℝ) = (t : ℝ) + 1; linarith)
    have hval : (↑(min (time (r, false)) t) : ℝ) = min (r : ℝ) t := rfl
    have hdiff : (↑(min (time (r, false)) t) : ℝ) ≠ (r : ℝ) - 1 := by
      rw [hval]; rcases min_choice (r : ℝ) t with hm | hm
      · rw [hm]; linarith
      · exact fun e => hne (hm.symm.trans e)
    have hle' : ¬ (r : ℝ) < ↑(min (time (r, false)) t) := not_lt.mpr (by rw [hval]; exact min_le_left _ _)
    have hsame : process (min (time (r, true)) t) (r, true) = process (min (time (r, false)) t) (r, false) := by
      simp only [process, show time (r, true) = time (r, false) from rfl, hdiff, hle',
        false_or, and_false, if_false, Bool.false_eq_true]
    change ¬ (_ ↔ _) at hr
    rw [Set.mem_preimage, Set.mem_preimage, hsame] at hr
    exact hr Iff.rfl
  have hm : MeasurableSet[countableDiff] A := iSup_le hle _ hA
  change {r : Interval | ¬ ((r, false) ∈ A ↔ (r, true) ∈ A)}.Countable at hm
  have hc : (Set.Ioo (1 : ℝ) 2).Countable := Set.countable_univ_iff.mp <| by
    simpa [A] using hm
  have hcard := Cardinal.le_aleph0_iff_set_countable.mpr hc
  rw [Cardinal.mk_Ioo_real (by norm_num : (1 : ℝ) < 2)] at hcard
  exact (not_le_of_gt Cardinal.aleph0_lt_continuum) hcard
