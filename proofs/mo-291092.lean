import OMAStatements.S_mo_291092
import Mathlib

/-!
Write `G = F_{T ∧ t}` and `A = {t ≤ T}`.  On `A` the stopping times `T ∧ t` and `t` agree, and
indeed for `C ∈ F_t` the set `A ∩ C` lies in `G`: it is in `F_t`, and `A ∩ C ∩ {T ≤ i}` is
empty for `i < t` and in `F_i` for `i ≥ t`.  Hence `1_A E[Y | F_t]` is `G`-measurable, and
`E[1_A Y | G] = E[E[1_A Y | F_t] | G] = E[1_A E[Y | F_t] | G] = 1_A E[Y | F_t]`.  The martingale,
uniform integrability and continuity hypotheses are not needed.
-/

namespace OMA.S_mo_291092.Proof

open MeasureTheory
open scoped ENNReal

theorem key {Ω : Type*} [m : MeasurableSpace Ω] (F : Filtration ℝ≥0∞ m) (T : Ω → ℝ≥0∞)
    (hT : IsStoppingTime F (fun ω => (T ω : WithTop ℝ≥0∞))) (t : ℝ≥0∞) (C : Set Ω)
    (hC : MeasurableSet[F t] C) :
    MeasurableSet[(hT.min_const t).measurableSpace] ({ω | t ≤ T ω} ∩ C) := by
  have hA : MeasurableSet[F t] {ω | t ≤ T ω} := by
    have h := (hT.measurableSet_lt t).compl
    have e : {ω | ((T ω : ℝ≥0∞) : WithTop ℝ≥0∞) < (t : WithTop ℝ≥0∞)}ᶜ = {ω | t ≤ T ω} := by
      ext ω; simp
    rwa [e] at h
  rw [hT.measurableSet_min_const_iff]
  refine ⟨⟨?_, fun i => ?_⟩, hA.inter hC⟩
  · exact (le_iSup (fun j => F j) t) _ (hA.inter hC)
  · by_cases hi : t ≤ i
    · exact (F.mono hi _ (hA.inter hC)).inter (hT.measurableSet_le i)
    · have e : {ω | t ≤ T ω} ∩ C ∩ {ω | ((T ω : ℝ≥0∞) : WithTop ℝ≥0∞) ≤ (i : WithTop ℝ≥0∞)} = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
          not_and, WithTop.coe_le_coe]
        rintro ⟨h1, _⟩ h3
        exact hi (h1.trans h3)
      rw [e]
      exact @MeasurableSet.empty Ω (F i)

end OMA.S_mo_291092.Proof

open MeasureTheory OMA.S_mo_291092.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_291092.main := by
  intro Ω m μ _ F X _ _ _ T hT hX t Y B A
  have hGt : (hT.min_const t).measurableSpace ≤ F t := by
    rw [hT.measurableSpace_min_const]
    exact inf_le_right
  have hGm : (hT.min_const t).measurableSpace ≤ m := hGt.trans (F.le t)
  have hAt : MeasurableSet[F t] A := by
    have := key F T hT t Set.univ MeasurableSet.univ
    rw [Set.inter_univ] at this
    exact hGt _ this
  have hAm : MeasurableSet[m] A := F.le t _ hAt
  -- `1_A E[Y | F_t]` is `G`-measurable
  set Z := condExp (F t) μ Y with hZ
  have hZm : Measurable[F t] Z := stronglyMeasurable_condExp.measurable
  have hmeasG : Measurable[(hT.min_const t).measurableSpace] (A.indicator Z) := by
    intro S hS
    rw [Set.indicator_preimage]
    have h1 : MeasurableSet[(hT.min_const t).measurableSpace] (Z ⁻¹' S ∩ A) := by
      rw [Set.inter_comm]
      exact key F T hT t _ (hZm hS)
    have hAG : MeasurableSet[(hT.min_const t).measurableSpace] A := by
      have := key F T hT t Set.univ MeasurableSet.univ
      rwa [Set.inter_univ] at this
    have h2 : MeasurableSet[(hT.min_const t).measurableSpace] ((0 : Ω → ℝ) ⁻¹' S \ A) := by
      apply MeasurableSet.diff _ hAG
      exact (@measurable_const ℝ Ω _ (hT.min_const t).measurableSpace 0) hS
    exact h1.union h2
  have hsmG : StronglyMeasurable[(hT.min_const t).measurableSpace] (A.indicator Z) := hmeasG.stronglyMeasurable
  -- the chain of conditional expectations
  have e1 : condExp (F t) μ (A.indicator Y) =ᵐ[μ] A.indicator Z :=
    condExp_indicator hX hAt
  have e2 : condExp (hT.min_const t).measurableSpace μ (condExp (F t) μ (A.indicator Y)) =ᵐ[μ] condExp (hT.min_const t).measurableSpace μ (A.indicator Y) :=
    condExp_condExp_of_le hGt (F.le t)
  have e3 : condExp (hT.min_const t).measurableSpace μ (condExp (F t) μ (A.indicator Y)) =ᵐ[μ] condExp (hT.min_const t).measurableSpace μ (A.indicator Z) :=
    condExp_congr_ae e1
  have e4 : condExp (hT.min_const t).measurableSpace μ (A.indicator Z) = A.indicator Z :=
    condExp_of_stronglyMeasurable hGm hsmG (integrable_condExp.indicator hAm)
  have hfin : condExp (hT.min_const t).measurableSpace μ (A.indicator Y) =ᵐ[μ] A.indicator Z := by
    rw [← e4]
    exact e2.symm.trans e3
  exact Filter.EventuallyEq.add (Filter.EventuallyEq.refl _ _) hfin
