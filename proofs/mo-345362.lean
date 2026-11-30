import OMAStatements.S_mo_345362

open OMA.S_mo_345362

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_345362.main := by
  intro d hd
  let E := Fin d → ℝ
  letI : MeasurableSpace C(E, E) := borel C(E, E)
  letI : BorelSpace C(E, E) := ⟨rfl⟩
  let i : Fin d := ⟨0, hd⟩
  let F : ℝ → C(E, E) := fun t => ContinuousMap.const E (fun _ => t)
  have hF : Measurable F :=
    (ContinuousMap.continuous_const'.comp (continuous_pi (fun _ => continuous_id))).measurable
  have hi : Function.Injective F := fun a b h => congrArg (fun f : C(E, E) => f 0 i) h
  let ν := (volume : Measure ℝ).restrict (Set.Icc 0 1)
  let μ := ν.map F
  refine ⟨μ, ⟨?_⟩, ⟨?_⟩, ?_⟩
  · rw [Measure.map_apply hF MeasurableSet.univ, Set.preimage_univ, Measure.restrict_apply_univ]
    simp [Real.volume_Icc]
  · intro f
    rw [Measure.map_apply hF (measurableSet_singleton _)]
    have hs : (F ⁻¹' {f}).Subsingleton :=
      fun a ha b hb => hi ((Set.mem_singleton_iff.mp ha).trans (Set.mem_singleton_iff.mp hb).symm)
    exact le_antisymm ((Measure.restrict_le_self _) |>.trans_eq (hs.countable.measure_zero _)) bot_le
  · intro g
    have hg : Measurable (fun f : C(E, E) => f.comp g) := (ContinuousMap.continuous_precomp g).measurable
    rw [Measure.map_map hg hF]
    congr 1
