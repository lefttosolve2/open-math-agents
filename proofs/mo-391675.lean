import OMAStatements.S_mo_391675
import Mathlib

namespace OMA.S_mo_391675.Aux

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma exists_eval (φ : WeakDual ℝ E →L[ℝ] ℝ) :
    ∃ x : E, ∀ f : WeakDual ℝ E, φ f = f x := by
  obtain ⟨x, hx⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ E) φ
  exact ⟨x, fun f => by rw [← hx]; rfl⟩

lemma sep_closed_point {K : Set (WeakDual ℝ E)} (hc : Convex ℝ K) (hK : IsClosed K)
    {g : WeakDual ℝ E} (hg : g ∉ K) :
    ∃ (x : E) (u : ℝ), (∀ f ∈ K, f x < u) ∧ u < g x := by
  have : LocallyConvexSpace ℝ (WeakDual ℝ E) :=
    WeakBilin.locallyConvexSpace (B := topDualPairing ℝ E)
  obtain ⟨φ, u, h1, h2⟩ := geometric_hahn_banach_closed_point hc hK hg
  obtain ⟨x, hx⟩ := exists_eval φ
  exact ⟨x, u, fun f hf => by rw [← hx]; exact h1 f hf, by rw [← hx]; exact h2⟩

lemma part1 (M : Submodule ℝ (WeakDual ℝ E)) :
    Dense (M : Set (WeakDual ℝ E)) ↔ ∀ x : E, (∀ f ∈ M, f x = 0) → x = 0 := by
  constructor
  · intro hd x hx
    have hcl : IsClosed {f : WeakDual ℝ E | f x = 0} :=
      isClosed_eq (WeakDual.eval_continuous x) continuous_const
    have hall : ∀ f : WeakDual ℝ E, f x = 0 := by
      intro f
      have : f ∈ closure (M : Set (WeakDual ℝ E)) := hd f
      exact (closure_minimal (fun f hf => hx f hf) hcl) this
    obtain ⟨g, -, hg⟩ := exists_dual_vector'' ℝ x
    have h0 := hall (StrongDual.toWeakDual g)
    rw [StrongDual.toWeakDual_apply, hg] at h0
    have h1 : ‖x‖ = 0 := by exact_mod_cast h0
    exact norm_eq_zero.mp h1
  · intro h
    by_contra hnd
    obtain ⟨g, hg⟩ : ∃ g, g ∉ closure (M : Set (WeakDual ℝ E)) := by
      by_contra hcon
      exact hnd (fun g => by
        by_contra hg
        exact hcon ⟨g, hg⟩)
    obtain ⟨x, u, h1, h2⟩ := sep_closed_point (M.convex.closure) isClosed_closure hg
    have hu : 0 < u := by
      have h00 : (0 : WeakDual ℝ E) x = 0 := rfl
      have := h1 0 (subset_closure M.zero_mem)
      rwa [h00] at this
    have hx : x = 0 := by
      apply h
      intro f hf
      by_contra hne
      have hmem : (u / f x) • f ∈ M := M.smul_mem _ hf
      have := h1 _ (subset_closure hmem)
      have h3 : ((u / f x) • f) x = u := by
        show (u / f x) • f x = u
        rw [smul_eq_mul]
        field_simp
      rw [h3] at this
      exact lt_irrefl _ this
    rw [hx] at h2
    have : g 0 = 0 := map_zero g
    linarith

lemma part2 (M : Submodule ℝ (WeakDual ℝ E)) :
    closure ((M : Set (WeakDual ℝ E)) ∩ dualBall E) = dualBall E ↔
      ∀ (x : E) (r : ℝ), r < ‖x‖ →
        ∃ f ∈ (M : Set (WeakDual ℝ E)) ∩ dualBall E, r < f x := by
  have hBcl : IsClosed (dualBall E) := WeakDual.isClosed_closedBall 0 1
  constructor
  · intro hcl x r hr
    obtain ⟨g, hg1, hg⟩ := exists_dual_vector'' ℝ x
    have hgB : StrongDual.toWeakDual g ∈ dualBall E := by
      show g ∈ Metric.closedBall (0 : StrongDual ℝ E) 1
      rw [mem_closedBall_zero_iff]
      exact hg1
    rw [← hcl] at hgB
    have hopen : IsOpen {f : WeakDual ℝ E | r < f x} :=
      isOpen_lt continuous_const (WeakDual.eval_continuous x)
    have hgU : StrongDual.toWeakDual g ∈ {f : WeakDual ℝ E | r < f x} := by
      show r < g x
      rw [hg]
      exact_mod_cast hr
    obtain ⟨f, hfU, hf⟩ := mem_closure_iff.mp hgB _ hopen hgU
    exact ⟨f, hf, hfU⟩
  · intro h
    apply Subset.antisymm
    · exact closure_minimal inter_subset_right hBcl
    · intro g hg
      by_contra hgn
      have hconv : Convex ℝ ((M : Set (WeakDual ℝ E)) ∩ dualBall E) := by
        apply M.convex.inter
        exact (convex_closedBall (0 : StrongDual ℝ E) 1).linear_preimage
          (WeakDual.toStrongDual : WeakDual ℝ E ≃ₗ[ℝ] StrongDual ℝ E).toLinearMap
      obtain ⟨x, u, h1, h2⟩ := sep_closed_point hconv.closure isClosed_closure hgn
      have hgx : g x ≤ ‖x‖ := by
        have hn : ‖WeakDual.toStrongDual g‖ ≤ 1 := by
          have : WeakDual.toStrongDual g ∈ Metric.closedBall (0 : StrongDual ℝ E) 1 := hg
          rwa [mem_closedBall_zero_iff] at this
        have h3 : ‖(WeakDual.toStrongDual g) x‖ ≤ ‖WeakDual.toStrongDual g‖ * ‖x‖ :=
          (WeakDual.toStrongDual g).le_opNorm x
        have h4 : (WeakDual.toStrongDual g) x = g x := rfl
        rw [h4] at h3
        have h5 : g x ≤ ‖g x‖ := le_abs_self _
        nlinarith [norm_nonneg x]
      obtain ⟨f, hf, hfx⟩ := h x u (lt_of_lt_of_le h2 hgx)
      exact lt_irrefl _ (lt_trans hfx (h1 f (subset_closure hf)))

end OMA.S_mo_391675.Aux

theorem OMA.solution : type_of% @OMA.S_mo_391675.main := by
  intro E _ _ M
  exact ⟨OMA.S_mo_391675.Aux.part1 M, OMA.S_mo_391675.Aux.part2 M⟩
