import OMAStatements.S_mo_391675
open OMA.S_mo_391675
open Set
namespace OMAAux_S_mo_391675
open Set Metric
theorem main_aux : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (M : Submodule ℝ (WeakDual ℝ E)),
    (Dense (M : Set (WeakDual ℝ E)) ↔
      ∀ x : E, (∀ f ∈ M, f x = 0) → x = 0) ∧
    (closure ((M : Set (WeakDual ℝ E)) ∩ dualBall E) = dualBall E ↔
      ∀ (x : E) (r : ℝ), r < ‖x‖ →
        ∃ f ∈ (M : Set (WeakDual ℝ E)) ∩ dualBall E, r < f x)  := by
  intro E _ _ M
  have : LocallyConvexSpace ℝ (WeakDual ℝ E) := WeakBilin.locallyConvexSpace (B := topDualPairing ℝ E)
  have heval : ∀ φ : WeakDual ℝ E →L[ℝ] ℝ, ∃ x : E, ∀ f : WeakDual ℝ E, φ f = f x := by
    intro φ
    obtain ⟨x, hx⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ E) φ
    exact ⟨x, fun f => by rw [← hx]; rfl⟩
  have hnorming : ∀ x : E, ∃ f : WeakDual ℝ E, f ∈ OMA.S_mo_391675.dualBall E ∧ f x = ‖x‖ := by
    intro x
    obtain ⟨g, hg, hgx⟩ := exists_dual_vector'' ℝ x
    refine ⟨StrongDual.toWeakDual g, ?_, by simpa using hgx⟩
    show g ∈ closedBall (0 : StrongDual ℝ E) 1
    rwa [mem_closedBall_zero_iff]
  refine ⟨⟨fun h x hx => ?_, fun h => ?_⟩, ⟨fun h x r hr => ?_, fun h => ?_⟩⟩
  · have hcl : IsClosed {f : WeakDual ℝ E | f x = 0} :=
      isClosed_eq (WeakDual.eval_continuous x) continuous_const
    have hall : ∀ f : WeakDual ℝ E, f x = 0 := fun f =>
      closure_minimal (s := (M : Set (WeakDual ℝ E))) (fun g hg => hx g hg) hcl (h f)
    obtain ⟨f, -, hf⟩ := hnorming x
    rw [hall f] at hf
    exact norm_eq_zero.1 hf.symm
  · intro f0
    by_contra hf0
    obtain ⟨φ, u, hlt, hu⟩ := geometric_hahn_banach_closed_point
      (s := closure (M : Set (WeakDual ℝ E))) (M.convex.closure) isClosed_closure hf0
    have h0 : (0 : ℝ) < u := by
      have := hlt 0 (subset_closure M.zero_mem)
      rwa [map_zero] at this
    obtain ⟨x, hx⟩ := heval φ
    have hzero : ∀ a ∈ M, φ a = 0 := by
      intro a ha
      by_contra hne
      have := hlt ((u / φ a) • a) (subset_closure (M.smul_mem _ ha))
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ u hne] at this
      exact lt_irrefl _ this
    have hx0 : x = 0 := h x (fun f hf => by rw [← hx]; exact hzero f hf)
    rw [hx f0, hx0, map_zero] at hu
    exact lt_asymm h0 hu
  · obtain ⟨g, hg, hgx⟩ := hnorming x
    have hgc : g ∈ closure ((M : Set (WeakDual ℝ E)) ∩ OMA.S_mo_391675.dualBall E) := by
      rw [h]
      exact hg
    have hopen : IsOpen {f : WeakDual ℝ E | r < f x} :=
      isOpen_lt continuous_const (WeakDual.eval_continuous x)
    obtain ⟨f, hf1, hf2⟩ := mem_closure_iff.1 hgc _ hopen (show r < g x by rw [hgx]; exact hr)
    exact ⟨f, hf2, hf1⟩
  · have hball : IsClosed (OMA.S_mo_391675.dualBall E) := WeakDual.isClosed_closedBall _ _
    refine Subset.antisymm (closure_minimal inter_subset_right hball) fun f0 hf0 => ?_
    by_contra hcon
    have hconvB : Convex ℝ (OMA.S_mo_391675.dualBall E) := by
      intro a ha b hb s t hs ht hst
      exact (convex_closedBall (0 : StrongDual ℝ E) 1) ha hb hs ht hst
    obtain ⟨φ, u, hlt, hu⟩ := geometric_hahn_banach_closed_point
      (s := closure ((M : Set (WeakDual ℝ E)) ∩ OMA.S_mo_391675.dualBall E))
      ((M.convex.inter hconvB).closure) isClosed_closure hcon
    obtain ⟨x, hx⟩ := heval φ
    have h0mem : (0 : WeakDual ℝ E) ∈ (M : Set (WeakDual ℝ E)) ∩ OMA.S_mo_391675.dualBall E := by
      refine ⟨M.zero_mem, ?_⟩
      show (0 : StrongDual ℝ E) ∈ closedBall (0 : StrongDual ℝ E) 1
      exact mem_closedBall_self zero_le_one
    have h0 : (0 : ℝ) < u := by
      have := hlt 0 (subset_closure h0mem)
      rwa [map_zero] at this
    have hux : u < ‖x‖ := by
      rw [hx f0] at hu
      refine lt_of_lt_of_le hu ?_
      have hn : ‖WeakDual.toStrongDual f0‖ ≤ 1 := by
        have : WeakDual.toStrongDual f0 ∈ closedBall (0 : StrongDual ℝ E) 1 := hf0
        rwa [mem_closedBall_zero_iff] at this
      calc f0 x ≤ ‖(WeakDual.toStrongDual f0) x‖ := le_abs_self _
        _ ≤ ‖WeakDual.toStrongDual f0‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hn (norm_nonneg _)
        _ = ‖x‖ := one_mul _
    obtain ⟨f, hf, hfx⟩ := h x u hux
    have := hlt f (subset_closure hf)
    rw [hx f] at this
    exact lt_asymm hfx this
end OMAAux_S_mo_391675

theorem OMA.solution : type_of% @OMA.S_mo_391675.main := by exact @OMAAux_S_mo_391675.main_aux
