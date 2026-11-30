import OMAStatements.S_mo_182955

-- Credit: @Oceanswave
/-! Direct proof of `mo-182955`: induction on `k` via `measurePreserving_piFinSuccAbove` and `Measure.prod_apply` evaluates the hard-core packing probability as iterated insertion integrals. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_182955.main := by
  intro S _ _ _ k r _
  dsimp only
  set μ := ProbabilityTheory.cond volume S
  let E (m : ℕ) (D : Set OMA.S_mo_182955.Plane) : Set (Fin m → OMA.S_mo_182955.Plane) :=
    {x | (∀ i, x i ∈ D) ∧ ∀ i j, i < j → 2 * r ≤ dist (x i) (x j)}
  have hm : ∀ (m : ℕ) (D : Set OMA.S_mo_182955.Plane), MeasurableSet D → MeasurableSet (E m D) := fun m D hD => by
    refine MeasurableSet.inter ?_ ?_
    · change MeasurableSet {x : Fin m → OMA.S_mo_182955.Plane | ∀ i, x i ∈ D}
      rw [show {x : Fin m → OMA.S_mo_182955.Plane | ∀ i, x i ∈ D} = ⋂ i, (fun x => x i) ⁻¹' D by
        ext; simp]
      exact MeasurableSet.iInter fun i => measurable_pi_apply i hD
    · change MeasurableSet {x : Fin m → OMA.S_mo_182955.Plane | ∀ i j, i < j → 2 * r ≤ dist (x i) (x j)}
      rw [show {x : Fin m → OMA.S_mo_182955.Plane | ∀ i j, i < j → 2 * r ≤ dist (x i) (x j)} =
        ⋂ i, ⋂ j, ⋂ (_ : i < j), {x | 2 * r ≤ dist (x i) (x j)} by ext; simp]
      exact (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
        isClosed_le continuous_const ((continuous_apply i).dist (continuous_apply j))).measurableSet
  have hind : ∀ (m : ℕ) (D : Set OMA.S_mo_182955.Plane), MeasurableSet D →
      (Measure.pi fun _ : Fin m => μ) (E m D) = OMA.S_mo_182955.insertion μ r m D := by
    intro m
    induction m with
    | zero =>
      intro D _
      rw [show E 0 D = Set.univ by ext x; exact ⟨fun _ => trivial, fun _ => ⟨fun i => i.elim0, fun i => i.elim0⟩⟩]
      simp only [Measure.pi_univ, Finset.univ_eq_empty, Finset.prod_empty, OMA.S_mo_182955.insertion]
    | succ m ih =>
      intro D hD
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => OMA.S_mo_182955.Plane) 0
      have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) 0).symm
      rw [← hmp.measure_preimage (hm (m + 1) D hD).nullMeasurableSet,
        Measure.prod_apply (e.symm.measurable (hm (m + 1) D hD)), OMA.S_mo_182955.insertion,
        ← lintegral_indicator hD]
      refine lintegral_congr fun x₀ => ?_
      have hnot : ∀ i : Fin m, ¬ i.succ < 0 := fun i h => Nat.not_lt_zero _ h
      by_cases hx : x₀ ∈ D
      · rw [Set.indicator_of_mem hx, ← ih _ (hD.diff Metric.isOpen_ball.measurableSet)]
        refine congrArg (Measure.pi fun _ : Fin m => μ) (Set.ext fun y => ?_)
        simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero', Fin.forall_fin_succ, Fin.cons_zero,
          Fin.cons_succ, lt_irrefl, hnot, false_implies, Fin.succ_pos, true_implies, true_and,
          Fin.succ_lt_succ_iff, Set.mem_sdiff, Metric.mem_ball, not_lt]
        exact ⟨fun ⟨⟨_, hyD⟩, ⟨hdist, hpair⟩⟩ => ⟨fun j => ⟨hyD j, dist_comm x₀ (y j) ▸ hdist j⟩, hpair⟩,
          fun ⟨hyD, hpair⟩ => ⟨⟨hx, fun j => (hyD j).1⟩, ⟨fun j => dist_comm (y j) x₀ ▸ (hyD j).2, hpair⟩⟩⟩
      · rw [Set.indicator_of_notMem hx, show Prod.mk x₀ ⁻¹' (e.symm ⁻¹' E (m + 1) D) = ∅ from
          Set.eq_empty_iff_forall_notMem.mpr fun y hy => ?_, measure_empty]
        simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, e, MeasurableEquiv.piFinSuccAbove_symm_apply,
          Fin.insertNthEquiv, Equiv.coe_fn_mk, Fin.insertNth_zero', Fin.forall_fin_succ, Fin.cons_zero] at hy
        exact hx hy.1.1
  simpa only [E, Set.mem_univ, implies_true, true_and] using hind k Set.univ MeasurableSet.univ
