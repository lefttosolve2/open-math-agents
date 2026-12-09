import OMAStatements.S_mo_307649

open TopologicalSpace OMA.S_mo_307649

private lemma weakCoordinates (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SeparableSpace E] :
    ∃ F : WeakSpace ℝ E → (ℕ → ℝ), Continuous F ∧ Function.Injective F := by
  let z := denseSeq E
  choose f hfNorm hfEval using fun n => exists_dual_vector'' ℝ (z n)
  refine ⟨fun x n => f n ((toWeakSpace ℝ E).symm x), ?_, ?_⟩
  · exact continuous_pi fun n => WeakBilin.eval_continuous (topDualPairing ℝ E).flip (f n)
  · intro x y hxy
    by_contra hne
    let v := (toWeakSpace ℝ E).symm x - (toWeakSpace ℝ E).symm y
    have hv : 0 < ‖v‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr ((toWeakSpace ℝ E).symm.injective.ne hne))
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.mp (denseRange_denseSeq E) v (‖v‖ / 3) (by positivity)
    change dist v (z n) < ‖v‖ / 3 at hn
    have hfv : f n v = 0 := by
      rw [show v = _ - _ from rfl, map_sub]
      exact sub_eq_zero.mpr (congrFun hxy n)
    have hbound := (f n).le_of_opNorm_le (hfNorm n) (z n - v)
    rw [map_sub, hfEval n, hfv, sub_zero, one_mul] at hbound
    change ‖(‖z n‖ : ℝ)‖ ≤ ‖z n - v‖ at hbound
    rw [Real.norm_of_nonneg (norm_nonneg _), ← dist_eq_norm, dist_comm] at hbound
    have htriangle := dist_triangle v (z n) (0 : E)
    rw [dist_zero_right, dist_zero_right] at htriangle
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_307649.main := by
  intro n Ω _ S hS
  let : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  let : SecondCountableTopology (L1 Ω) := inferInstanceAs
    (SecondCountableTopology (MeasureTheory.Lp ℝ 1 (MeasureTheory.volume.restrict Ω)))
  obtain ⟨F, hF, hFinj⟩ := weakCoordinates (GraphData Ω)
  let G : closure S → (ℕ → ℝ) := fun x => F x.val.val
  have hG : Continuous G := hF.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hGinj : Function.Injective G :=
    hFinj.comp (Subtype.val_injective.comp Subtype.val_injective)
  let : CompactSpace (closure S) := isCompact_iff_compactSpace.mp hS
  let : MetrizableSpace (closure S) := (hG.isClosedEmbedding hGinj).isEmbedding.metrizableSpace
  exact (Topology.IsEmbedding.inclusion (subset_closure (s := S))).metrizableSpace
