import OMAStatements.S_mo_391675

open Set OMA.S_mo_391675 in
theorem OMA.solution : type_of% @OMA.S_mo_391675.main := by
  classical
  intro E _ _ M
  letI : LocallyConvexSpace ℝ (WeakDual ℝ E) := inferInstanceAs (LocallyConvexSpace ℝ (WeakBilin (topDualPairing ℝ E)))
  let B := dualBall E
  have closedB : IsClosed B := WeakDual.isClosed_closedBall _ _
  have convexB : Convex ℝ B := (convex_closedBall (0 : StrongDual ℝ E) 1).linear_preimage WeakDual.toStrongDual.toLinearMap
  have evaluate (F : StrongDual ℝ (WeakDual ℝ E)) : ∃ x : E, ∀ g : WeakDual ℝ E, F g = g x := by
    obtain ⟨x,hx⟩ := (topDualPairing ℝ E).dualEmbedding_surjective F
    exact ⟨x,fun g => (DFunLike.congr_fun hx g).symm⟩
  have normer (x : E) : ∃ g ∈ B, g x = ‖x‖ := by
    obtain ⟨g,hn,hg⟩ := exists_dual_vector'' ℝ x
    refine ⟨StrongDual.toWeakDual g,?_,hg⟩
    change dist g 0 ≤ 1
    rwa [dist_zero_right]
  have bound (g : WeakDual ℝ E) (hg : g ∈ B) (x : E) : g x ≤ ‖x‖ := by
    change dist (WeakDual.toStrongDual g) 0 ≤ 1 at hg
    rw [dist_zero_right] at hg
    have h := (WeakDual.toStrongDual g).le_opNorm x
    exact (le_abs_self _).trans (h.trans (by simpa using mul_le_mul_of_nonneg_right hg (norm_nonneg x)))
  constructor
  · constructor
    · intro dense x hx
      have hc : closure (M : Set _) ⊆ {g : WeakDual ℝ E | g x = 0} :=
        closure_minimal hx (isClosed_eq (WeakDual.eval_continuous x) continuous_const)
      obtain ⟨g,_,hg⟩ := normer x
      have h : g x = 0 := hc (dense g)
      exact norm_eq_zero.mp (hg.symm.trans h)
    · intro total g
      by_contra outside
      obtain ⟨F,u,hm,hu⟩ := geometric_hahn_banach_closed_point M.convex.closure isClosed_closure outside
      obtain ⟨x,eval⟩ := evaluate F
      have h0 : 0 < u := by simpa using hm 0 (subset_closure M.zero_mem)
      have hx : x = 0 := total x (by
        intro v hv
        by_contra hn
        have hs := hm ((u/(v x)) • v) (subset_closure (M.smul_mem _ hv))
        rw [eval] at hs
        change u/(v x) * v x < u at hs
        rw [div_mul_cancel₀ _ hn] at hs
        exact lt_irrefl _ hs)
      rw [eval,hx,map_zero] at hu
      linarith
  · constructor
    · intro h x r hr
      obtain ⟨g,hg,he⟩ := normer x
      have hg' : g ∈ closure ((M : Set _) ∩ B) := h ▸ hg
      have hopen : IsOpen {z : WeakDual ℝ E | r < z x} := isOpen_lt continuous_const (WeakDual.eval_continuous x)
      obtain ⟨f,hf,hin⟩ := (mem_closure_iff.mp hg') _ hopen (show r < g x by rw [he]; exact hr)
      exact ⟨f,hin,hf⟩
    · intro norming
      apply Set.Subset.antisymm (closure_minimal Set.inter_subset_right closedB)
      intro g hg
      by_contra outside
      obtain ⟨F,u,hs,hu⟩ := geometric_hahn_banach_closed_point (M.convex.inter convexB).closure isClosed_closure outside
      obtain ⟨x,eval⟩ := evaluate F
      have hux : u < ‖x‖ := (hu.trans_eq (eval g)).trans_le (bound g hg x)
      obtain ⟨f,hf,hx⟩ := norming x u hux
      have hsmall := hs f (subset_closure hf)
      rw [eval] at hsmall
      exact (not_lt_of_gt hsmall) hx
