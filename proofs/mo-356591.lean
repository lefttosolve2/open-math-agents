import OMAStatements.S_mo_356591
import Mathlib

open MeasureTheory Metric Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_356591.main := by
  intro M _ _ _ _ _ μ _ C h
  obtain ⟨u, hut, hcount, hdisj, hμ⟩ := Vitali.exists_disjoint_covering_ae μ (univ : Set M)
    {p : M × ℝ | 0 < p.2 ∧ IsCompact (closedBall p.1 p.2) ∧
      μ (closedBall p.1 (3 * p.2)) ≤ (C : ENNReal) * μ (closedBall p.1 p.2)}
    C (fun p => p.2) (fun p => p.1) (fun p => closedBall p.1 p.2)
    (fun p _ => Subset.rfl) (fun p hp => hp.2.2)
    (fun p hp => ⟨p.1, ball_subset_interior_closedBall (mem_ball_self hp.1)⟩)
    (fun p _ => isClosed_closedBall)
    (by
      intro x _ ε hε
      have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), IsCompact (closedBall x r) :=
        eventually_nhdsWithin_of_eventually_nhds (eventually_isCompact_closedBall x)
      have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo (0 : ℝ) ε := Ioo_mem_nhdsGT hε
      obtain ⟨r, ⟨hr, hc⟩, hr2⟩ := (((h x).and_eventually h1).and_eventually h2).exists
      exact ⟨(x, r), ⟨hr2.1, hc, hr⟩, hr2.2.le, rfl⟩)
  exact ⟨u, hcount, fun p hp => ⟨(hut hp).1, (hut hp).2.1⟩, hdisj, hμ⟩
