import OMAStatements.S_mo_256397
import Mathlib.Tactic.Linarith

namespace OMA.S_mo_256397

open Set MeasureTheory Filter
open scoped ENNReal

private theorem cellMinusOne {L s x : ℝ} (hL : 0 < L) :
    cellIndex L s x = -1 ↔ x < s ∧ s ≤ x + L := by
  rw [cellIndex, Int.floor_eq_iff]
  push_cast
  norm_num
  rw [le_div_iff₀ hL, div_lt_iff₀ hL]
  constructor <;> intro hh <;> constructor <;> linarith [hh.1, hh.2]

private theorem eqCells {L s : ℝ} (hL : 0 < L) (hs : s ∈ Ioc 0 L) :
    cellIndex L s (-1) = cellIndex L s 1 ↔ s ∈ Ioc 1 (L-1) := by
  constructor
  · intro he
    have hneg : cellIndex L s (-1) < 0 := by
      exact Int.floor_lt.mpr (by push_cast; exact div_neg_of_neg_of_pos (by linarith [hs.1]) hL)
    have hlo : -1 ≤ cellIndex L s 1 := by
      apply Int.le_floor.mpr
      push_cast
      rw [le_div_iff₀ hL]
      linarith [hs.2]
    have hm : cellIndex L s 1 = -1 := by omega
    have hleft := (cellMinusOne hL).mp (he.trans hm)
    have hright := (cellMinusOne hL).mp hm
    exact ⟨hright.1, by linarith [hleft.2]⟩
  · intro he
    have hm₁ := (cellMinusOne hL (s := s) (x := -1)).mpr
      ⟨by linarith [he.1], by linarith [he.2]⟩
    have hm₂ := (cellMinusOne hL (s := s) (x := 1)).mpr
      ⟨he.1, by linarith [he.2]⟩
    exact hm₁.trans hm₂.symm

private theorem measurableLargest {d : ℕ} (μ : Measure (Fin d → ℝ))
    [IsProbabilityMeasure μ] (L : ℝ) : Measurable (largest μ L) := by
  apply Measurable.iSup
  intro j
  let C := {z : (Fin d → ℝ) × (Fin d → ℝ) |
    ∀ i, cellIndex L (z.1 i) (z.2 i) = j i}
  change Measurable (fun b => μ (Prod.mk b ⁻¹' C))
  apply measurable_measure_prodMk_left (ν := μ)
  dsimp [C]
  rw [show {z : (Fin d → ℝ) × (Fin d → ℝ) | ∀ i, cellIndex L (z.1 i) (z.2 i) = j i} =
      ⋂ i, {z | cellIndex L (z.1 i) (z.2 i) = j i} by ext; simp]
  apply MeasurableSet.iInter
  intro i
  have h₁ : Measurable (fun z : (Fin d → ℝ) × (Fin d → ℝ) => z.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have h₂ : Measurable (fun z : (Fin d → ℝ) × (Fin d → ℝ) => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact (Int.measurable_floor.comp ((h₂.sub h₁).div_const L))
    (measurableSet_singleton (j i))

end OMA.S_mo_256397

open Set MeasureTheory Filter OMA.S_mo_256397
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_256397.main := by
  constructor
  · intro d L μ _ hL hsupp
    let D := shifts d L
    let A : Set (Fin d → ℝ) := pi univ fun _ => Ioc 1 (L-1)
    have hAD : A ⊆ D := by
      intro s hs i hi
      exact ⟨by linarith [(hs i hi).1], by linarith [(hs i hi).2]⟩
    have hAm : MeasurableSet A := MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ioc)
    have hD : volume D = (ENNReal.ofReal L)^d := by
      simp [D, shifts, Real.volume_pi_Ioc]
    have hA : volume A = (ENNReal.ofReal (L-2))^d := by
      rw [show L-2 = L-1-1 by ring]
      simp [A, Real.volume_pi_Ioc]
    have hon (s : Fin d → ℝ) (hs : s ∈ A) : 1 ≤ largest μ L s := by
      rw [← hsupp]
      refine (measure_mono ?_).trans (le_iSup (fun j => μ {x | ∀ i,
        cellIndex L (s i) (x i) = j i}) (fun _ => -1))
      intro x hx i
      have ha := hs i (mem_univ i)
      have hb := hx i (mem_univ i)
      exact (cellMinusOne hL).mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
    have hupper (s : Fin d → ℝ) : largest μ L s ≤ 1 :=
      iSup_le fun _ => (measure_mono (subset_univ _)).trans_eq measure_univ
    refine ⟨measurableLargest μ L, ?_, ?_⟩
    · unfold meanLargest
      apply ENNReal.div_le_div_right
      have hr : (volume.restrict D) A = volume A := by
        rw [Measure.restrict_apply hAm, inter_eq_left.mpr hAD]
      change (ENNReal.ofReal (L - 2))^d ≤ ∫⁻ s in D, largest μ L s
      rw [← hA, ← hr, ← lintegral_indicator_one hAm]
      exact lintegral_mono (fun s => by
        by_cases hs : s ∈ A
        · simpa [hs] using hon s hs
        · simp [hs])
    · unfold meanLargest
      have hb : (∫⁻ s in D, largest μ L s) ≤ volume D := by
        simpa using (lintegral_mono (μ := volume.restrict D) hupper)
      exact (ENNReal.div_le_div_right (by simpa only [hD] using hb) _).trans
        (ENNReal.div_self_le_one)
  · intro L hL
    let A := Ioc (1 : ℝ) (L-1)
    let D := Ioc 0 L
    have hAD : A ⊆ D := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have he :
        (∫⁻ s in D, largestOne L s) =
          ∫⁻ s in D, (1/2 : ℝ≥0∞) + A.indicator (fun _ => (1/2 : ℝ≥0∞)) s := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := 0) (b := L))] with s hs
      by_cases ha : s ∈ A
      · have hsame := (eqCells hL hs).mpr ha
        simp [largestOne, hsame, ha, ENNReal.inv_two_add_inv_two]
      · have hdiff : cellIndex L s (-1) ≠ cellIndex L s 1 :=
          fun he => ha ((eqCells hL hs).mp he)
        simp [largestOne, hdiff, ha]
    rw [he, lintegral_add_left measurable_const, lintegral_const,
      lintegral_indicator_const measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr hAD, Measure.restrict_apply_univ]
    simp [A, D, Real.volume_Ioc, div_eq_mul_inv, mul_comm, show L-1-1 = L-2 by ring]
