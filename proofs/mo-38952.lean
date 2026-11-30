import OMAStatements.S_mo_38952

open Filter
open scoped BigOperators Topology

theorem OMA.solution : type_of% @OMA.S_mo_38952.main := by
  refine ⟨(1, 0), by norm_num, ?_, ?_⟩
  · intro p hp
    letI : Fact p.Prime := ⟨hp⟩
    let w : ZMod p × ZMod p := (1, 0)
    have hw : w ≠ 0 := by
      intro h
      exact one_ne_zero (congrArg Prod.fst h)
    refine ⟨Submodule.span (ZMod p) {w}, finrank_span_singleton hw, ?_⟩
    simpa [w] using (Submodule.subset_span (show w ∈ ({w} : Set _) by simp))
  · have hp := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
    have hcast : Tendsto (fun i => (Nat.nth Nat.Prime i : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hp
    have hdiv : Tendsto (fun i => ((Nat.nth Nat.Prime i : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop 1 hcast)
    exact hdiv.cesaro
