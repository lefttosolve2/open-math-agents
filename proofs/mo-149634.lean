import OMAStatements.S_mo_149634
import Mathlib

open MeasureTheory OMA.S_mo_149634

private lemma cfib {I X Y : Type} [Finite I] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSingletonClass X] (p : I → Y → X) (hp : ∀ i, Measurable (p i))
    (x : X) (ν : Measure Y) [IsProbabilityMeasure ν] (hν : ∀ i, ν.map (p i) = Measure.dirac x) :
    ∃ y, ∀ i, p i y = x :=
  (ae_all_iff.mpr fun i => (ae_map_iff (hp i).aemeasurable (measurableSet_singleton x)).mp
    (hν i ▸ (ae_dirac_iff (measurableSet_singleton x)).2 rfl)).exists

theorem OMA.solution : type_of% @OMA.S_mo_149634.main := by
  refine ⟨fun I X Y _ _ _ _ p hp => ⟨?_, fun h x => ?_⟩, fun G _ _ _ _ => ?_⟩
  · rintro ⟨s, hs, hsec⟩ μ hμ
    have := hμ
    exact ⟨μ.map s, ⟨by simp [Measure.map_apply hs MeasurableSet.univ]⟩,
      fun i => by rw [Measure.map_map (hp i) hs, show p i ∘ s = id from funext (hsec i), Measure.map_id]⟩
  · obtain ⟨ν, hν, heq⟩ := h (Measure.dirac x) inferInstance
    exact @cfib _ _ _ _ _ _ _ p hp x ν hν heq
  · let : MeasurableSpace G := borel G
    let : MeasurableSpace (G × G) := borel (G × G)
    let : MeasurableSpace (G × G × G) := borel (G × G × G)
    have : BorelSpace G := ⟨rfl⟩
    have : BorelSpace (G × G) := ⟨rfl⟩
    have : BorelSpace (G × G × G) := ⟨rfl⟩
    have hm (i : Bool × Bool) : Measurable (fourMaps G i) := by
      rcases i with ⟨a, b⟩; cases a <;> cases b <;> refine Continuous.measurable ?_ <;>
        unfold fourMaps <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop
    refine ⟨fun h x y => ?_, fun hcomm μ hμ hreg => ?_⟩
    · have hdr : (Measure.dirac (x, y)).InnerRegular := ⟨fun U hU r hr => by
        by_cases hx : (x, y) ∈ U
        · exact ⟨{(x, y)}, Set.singleton_subset_iff.mpr hx, isCompact_singleton,
            by simpa [Measure.dirac_apply, hU, hx] using hr⟩
        · simp [hU, hx] at hr⟩
      obtain ⟨ν, hν, _, heq⟩ := h (Measure.dirac (x, y)) inferInstance hdr
      obtain ⟨⟨a, b, c⟩, hf⟩ := @cfib _ _ _ _ _ _ _ (fourMaps G) hm (x, y) ν hν heq
      have h1 := hf (false, false); have h2 := hf (true, false); have h3 := hf (false, true)
      simp only [fourMaps, Bool.false_eq_true, ite_false, ite_true, Prod.mk.injEq] at h1 h2 h3
      rcases h1 with ⟨rfl, rfl⟩; obtain rfl := h2.1
      calc c * b = c * b * c⁻¹ * c := by simp
        _ = b * c := by rw [h3.2]
    · have := hμ; have := hreg
      let s (p : G × G) : G × G × G := (p.1, p.2, p.1)
      have hs : Continuous s := by fun_prop
      exact ⟨μ.map s, ⟨by simp [Measure.map_apply hs.measurable MeasurableSet.univ]⟩,
        Measure.InnerRegular.map_of_continuous hs, fun ⟨a, b⟩ => by
          rw [Measure.map_map (hm (a, b)) hs.measurable, show fourMaps G (a, b) ∘ s = id from funext fun ⟨x, y⟩ => by
            have hc : x * y * x⁻¹ = y := by rw [hcomm x y]; simp [mul_assoc]
            cases a <;> cases b <;> simp [fourMaps, s, hc], Measure.map_id]⟩
