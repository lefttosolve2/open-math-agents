import OMAStatements.S_mo_408158
import Mathlib

-- Problem: mo-408158
-- Upstream: https://mathoverflow.net/questions/408158
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal


namespace OMA.Aux_mo_408158

open OMA.S_mo_408158
open scoped OMA.S_mo_408158

private theorem shift_eval (a : ℝ) (x : PathR) (t : Time) :
    shift a x t = x t + a := rfl

private theorem shift_inverse (a : ℝ) (x : PathR) :
    shift (-a) (shift a x) = x := by
  ext t
  simp only [shift_eval]
  ring

private theorem shift_measurable (a : ℝ) : Measurable (shift a) :=
  (show Continuous (shift a) from continuous_id.add continuous_const).measurable

private def translation (a : ℝ) : PathR ≃ᵐ PathR where
  toFun := shift a
  invFun := shift (-a)
  left_inv := shift_inverse a
  right_inv x := by simpa only [neg_neg] using shift_inverse (-a) x
  measurable_toFun := shift_measurable a
  measurable_invFun := shift_measurable (-a)

private theorem measure_orbit (P : Law) (a : ℝ) :
    (orbit P a).toMeasure = Measure.map (translation a) P.toMeasure :=
  ProbabilityMeasure.toMeasure_map _ _

private theorem inc_shift (a : ℝ) (x : PathR) (s t : Time) :
    inc s t (shift a x) = inc s t x := by
  simp only [inc, shift_eval]
  ring

private theorem inverse_measurable (a : ℝ) (m : MeasurableSpace PathR) :
    @Measurable _ _ (m.map (shift a)) m (shift (-a)) := by
  intro A hA
  change MeasurableSet[m] (shift a ⁻¹' (shift (-a) ⁻¹' A))
  have h : shift (-a) ∘ shift a = id := funext (shift_inverse a)
  rwa [← preimage_comp, h, preimage_id]

private theorem elementary_transport (a : ℝ) {F : Info} {W : PathR → PathR} {t : Time}
    {H : Time → PathR → ℝ} {J : PathR → ℝ} (h : Elementary F W t H J) :
    Elementary (fun r => (F r).map (translation a)) (W ∘ (translation a).symm) t
      (fun r x => H r ((translation a).symm x)) (J ∘ (translation a).symm) := by
  induction h with
  | rect s u hsu hut A hA c =>
      simpa only [← indicator_comp_right, Function.comp_def] using
        (Elementary.rect (F := fun r => (F r).map (translation a))
          (W := W ∘ (translation a).symm) s u hsu hut ((translation a).symm ⁻¹' A)
          (inverse_measurable a (F s) hA) c)
  | add _ _ hH hK =>
      exact Elementary.add hH hK

private theorem orbit_mem (P : Law) (a : ℝ) (h : P ∈ diffusions) :
    orbit P a ∈ diffusions := by
  rcases h with ⟨F, W, σ, hmono, hle, hSquare, hWiener, hσ, hIto⟩
  let e := translation a
  let F' : Info := fun t => (F t).map e
  let W' := W ∘ e.symm
  let σ' : Time × ℝ → ℝ := fun q => σ (q.1, q.2 - a)
  have he : ∀ x : PathR, e.symm (e x) = x := e.symm_apply_apply
  have hmap (S : Set PathR) (hS : MeasurableSet S) :
      (orbit P a).toMeasure S = P.toMeasure (e ⁻¹' S) := by
    rw [measure_orbit, Measure.map_apply e.measurable hS]
  have hEvalShift (x : PathR) (t : Time) : e x t = x t + a := shift_eval a x t
  have hIncShift (x : PathR) (s t : Time) : inc s t (e x) = inc s t x :=
    inc_shift a x s t
  have hle' : ∀ t, F' t ≤ pathMeas := by
    intro t A hA
    have hm : MeasurableSet (e ⁻¹' A) := hle t _ hA
    have hcomp : e ∘ e.symm = id := funext e.apply_symm_apply
    simpa only [← preimage_comp, hcomp, preimage_id] using e.symm.measurable hm
  refine ⟨F', W', σ', fun s t hst => MeasurableSpace.map_mono (hmono hst), hle', ?_,
    ?_, hσ.comp (measurable_fst.prodMk (measurable_snd.sub_const a)), ?_⟩
  · rcases hSquare with ⟨hEval, hMart⟩
    constructor
    · intro t
      rcases hEval t with ⟨hm, hp⟩
      constructor
      · have hi : Measurable[F' t, F t] (shift (-a)) := inverse_measurable a (F t)
        have ht := (hm.comp hi).add_const a
        convert ht using 1
        ext x
        obtain ⟨y, rfl⟩ := e.surjective x
        change e y t = e.symm (e y) t + a
        rw [he, hEvalShift]
      · rw [measure_orbit, e.memLp_map_measure_iff]
        change MemLp (fun x : PathR => shift a x t) 2 P.toMeasure
        simp only [shift_eval]
        exact hp.add (memLp_const (p := 2) a)
    · intro s t hst A hA
      classical
      rw [measure_orbit, e.measurableEmbedding.integral_map]
      have hfun : (fun x => A.indicator (inc s t) (e x)) =
          (e ⁻¹' A).indicator (inc s t) := by
        funext x
        simp only [indicator_apply, mem_preimage, hIncShift]
      rw [hfun]
      exact hMart s t hst (e ⁻¹' A) hA
  · rcases hWiener with ⟨hm, hadapt, hzero, hind⟩
    have hm' : Measurable W' := hm.comp e.symm.measurable
    refine ⟨hm', fun t => (hadapt t).comp (inverse_measurable a (F t)), ?_, ?_⟩
    · have hset : MeasurableSet {x : PathR | W' x 0 = 0} :=
        measurableSet_eq_fun ((continuous_eval_const (0 : Time)).measurable.comp hm')
          measurable_const
      rw [hmap _ hset]
      simpa only [preimage_ofPred_eq, W', Function.comp_apply, he] using hzero
    · intro s t hst A hA B hB
      have hinc : Measurable (inc s t ∘ W') :=
        (((continuous_eval_const t).measurable).sub
          ((continuous_eval_const s).measurable)).comp hm'
      rw [hmap _ ((hle' s A hA).inter (hinc hB)), hmap A (hle' s A hA)]
      simpa only [preimage_inter, ← preimage_comp, Function.comp_def, W', he] using
        hind s t hst (e ⁻¹' A) hA B hB
  · intro t ε hε
    obtain ⟨H, J, hE, hH, hJ⟩ := hIto t ε hε
    refine ⟨fun r x => H r (e.symm x), J ∘ e.symm, elementary_transport a hE, ?_, ?_⟩
    · have hinner (r : Time) :
          (∫⁻ x, ENNReal.ofReal ((σ' (r, x r) - H r (e.symm x)) ^ 2)
            ∂(orbit P a).toMeasure) =
          ∫⁻ x, ENNReal.ofReal ((σ (r, x r) - H r x) ^ 2) ∂P.toMeasure := by
        rw [measure_orbit, e.measurableEmbedding.lintegral_map]
        simp only [he, σ', hEvalShift, add_sub_cancel_right]
      simpa only [hinner] using hH
    · rw [measure_orbit, e.measurableEmbedding.lintegral_map]
      simpa only [Function.comp_apply, he, hIncShift] using hJ

private theorem orbit_inverse (P : Law) (a : ℝ) : orbit (orbit P a) (-a) = P := by
  apply Subtype.ext
  change (orbit (orbit P a) (-a)).toMeasure = P.toMeasure
  rw [measure_orbit, measure_orbit]
  change Measure.map (shift (-a)) (Measure.map (shift a) P.toMeasure) = P.toMeasure
  rw [Measure.map_map (shift_measurable (-a)) (shift_measurable a)]
  have heq : shift (-a) ∘ shift a = id := funext (shift_inverse a)
  change Measure.map (shift (-a) ∘ shift a) P.toMeasure = P.toMeasure
  rw [heq, Measure.map_id]

theorem invariant (P : Law) (a : ℝ) : orbit P a ∈ diffusions ↔ P ∈ diffusions := by
  constructor
  · intro h
    simpa only [orbit_inverse] using orbit_mem (orbit P a) (-a) h
  · exact orbit_mem P a

theorem closed_diffusions : @IsClosed Law orbitTopology diffusions := by
  rw [orbitTopology, isClosed_iSup_iff]
  intro P
  apply isClosed_coinduced.mpr
  have h : orbit P ⁻¹' diffusions = {a : ℝ | P ∈ diffusions} :=
    Set.ext fun a => invariant P a
  rw [h]
  exact isClosed_const

theorem nonopen_singleton : ∃ P : Law, ¬ @IsOpen Law orbitTopology ({P} : Set Law) := by
  let z : PathR := ContinuousMap.const Time 0
  let P : Law := ⟨Measure.dirac z, Measure.dirac.isProbabilityMeasure⟩
  have hdirac (a : ℝ) : (orbit P a).toMeasure = Measure.dirac (shift a z) := by
    rw [measure_orbit]
    exact Measure.map_dirac z
  have hpre : orbit P ⁻¹' ({P} : Set Law) = ({0} : Set ℝ) := by
    ext a
    change orbit P a = P ↔ a = 0
    constructor
    · intro h
      have hμ : Measure.dirac (shift a z) = Measure.dirac z := by
        rw [← hdirac, h]
        rfl
      have hz : shift a z = z := MeasureTheory.injective_dirac hμ
      have he := congrArg (fun x : PathR => x (0 : Time)) hz
      simpa only [shift_eval, z, ContinuousMap.const_apply, zero_add] using he
    · rintro rfl
      apply Subtype.ext
      change (orbit P 0).toMeasure = Measure.dirac z
      rw [hdirac]
      congr 1
      ext t
      simp only [shift_eval, add_zero]
  refine ⟨P, fun h => ?_⟩
  have hp := isOpen_iSup_iff.mp h P
  change IsOpen (orbit P ⁻¹' ({P} : Set Law)) at hp
  rw [hpre] at hp
  exact not_isOpen_singleton (0 : ℝ) hp

end OMA.Aux_mo_408158

theorem OMA.solution : type_of% @OMA.S_mo_408158.main := by
  exact ⟨OMA.Aux_mo_408158.closed_diffusions, OMA.Aux_mo_408158.invariant,
    OMA.Aux_mo_408158.nonopen_singleton⟩
