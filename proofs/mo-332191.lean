import OMAStatements.S_mo_332191

open scoped BoundedContinuousFunction

namespace OMA.P_mo_332191

variable {X : Type} [MetricSpace X] [CompactSpace X]

/-- The sequence `n ↦ v (c n)` built from finitely many values `v` and a labelling `c`. -/
noncomputable def Φ {k : ℕ} (c : ℤ → Fin k) (v : Fin k → X) : ℤ →ᵇ X :=
  BoundedContinuousFunction.mkOfDiscrete (fun n => v (c n)) (Metric.diam (Set.univ : Set X))
    (fun _ _ => Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _)
      (Set.mem_univ _))

lemma Φ_apply {k : ℕ} (c : ℤ → Fin k) (v : Fin k → X) (n : ℤ) : Φ c v n = v (c n) := rfl

lemma Φ_cont {k : ℕ} (c : ℤ → Fin k) : Continuous (Φ (X := X) c) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun v w => ?_)
  rw [NNReal.coe_one, one_mul, BoundedContinuousFunction.dist_le dist_nonneg]
  intro n
  rw [Φ_apply, Φ_apply]
  exact dist_le_pi_dist v w (c n)

lemma conn [ConnectedSpace X] : ConnectedSpace (ℤ →ᵇ X) := by
  obtain ⟨x0⟩ := (inferInstance : Nonempty X)
  let x0' : ℤ →ᵇ X := BoundedContinuousFunction.const ℤ x0
  let S : (Σ k : ℕ, ℤ → Fin k) → Set (ℤ →ᵇ X) := fun p => Set.range (Φ p.2)
  have hS : IsPreconnected (⋃ p, S p) := by
    refine isPreconnected_iUnion ⟨x0', Set.mem_iInter.mpr fun p => ⟨fun _ => x0, ?_⟩⟩
      fun p => (isConnected_range (Φ_cont p.2)).isPreconnected
    ext n
    rfl
  have hdense : closure (⋃ p, S p) = Set.univ := by
    refine Set.eq_univ_of_forall fun f => Metric.mem_closure_iff.mpr fun ε hε => ?_
    obtain ⟨t, -, ht, hcov⟩ := finite_cover_balls_of_compact (isCompact_univ (X := X))
      (half_pos hε)
    let T := ht.toFinset
    let v : Fin T.card → X := fun i => (T.equivFin.symm i : X)
    have hc : ∀ n : ℤ, ∃ i : Fin T.card, dist (f n) (v i) < ε / 2 := by
      intro n
      have hm := hcov (Set.mem_univ (f n))
      simp only [Set.mem_iUnion, Metric.mem_ball] at hm
      obtain ⟨x, hx, hd⟩ := hm
      refine ⟨T.equivFin ⟨x, ht.mem_toFinset.mpr hx⟩, ?_⟩
      simpa [v] using hd
    choose c hc using hc
    refine ⟨Φ c v, Set.mem_iUnion.mpr ⟨⟨T.card, c⟩, v, rfl⟩, ?_⟩
    have : dist f (Φ c v) ≤ ε / 2 := by
      rw [BoundedContinuousFunction.dist_le (by positivity)]
      intro n
      rw [Φ_apply]
      exact (hc n).le
    linarith
  have hpre : IsPreconnected (Set.univ : Set (ℤ →ᵇ X)) := hdense ▸ hS.closure
  haveI : Nonempty (ℤ →ᵇ X) := ⟨x0'⟩
  exact connectedSpace_iff_univ.mpr ⟨Set.univ_nonempty, hpre⟩

end OMA.P_mo_332191

open OMA.P_mo_332191 in
theorem OMA.solution : type_of% @OMA.S_mo_332191.main := by
  intro X _ _
  constructor
  · intro h
    refine Function.Surjective.connectedSpace (f := fun g : ℤ →ᵇ X => g 0)
      (fun x => ⟨BoundedContinuousFunction.const ℤ x, rfl⟩) ?_
    exact continuous_apply 0 |>.comp BoundedContinuousFunction.continuous_coe
  · intro h
    exact conn
