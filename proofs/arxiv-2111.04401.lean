import OMAStatements.S_arxiv_2111_04401
import Mathlib

/-!
The weight wB is a finite sum of the smooth splines, so it is C^1 and polynomial on each cell, and
wQ = 1 - wB as well. On the interval, wQ is the sum of the remaining splines (the splines sum to one),
so a point of either support has a nonzero spline among the respective indices; the finite union of
the closed supports is closed, which gives the support inclusions. The sum of the weights is one.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_04401.main := by
  intro n m cells B smooth _ hpoly hsmooth hone wB wQ
  have c1 : ContDiffOn ℝ 1 wB (Set.Icc 0 1) := ContDiffOn.sum hsmooth
  have supp : ∀ (g : ℝ → ℝ) (S : Set (Fin n)),
      (∀ x ∈ Set.Icc (0 : ℝ) 1, g x ≠ 0 → ∃ i ∈ S, B i x ≠ 0) →
      tsupport ((Set.Icc 0 1).indicator g) ⊆
        ⋃ i ∈ S, tsupport ((Set.Icc 0 1).indicator (B i)) := by
    intro g S hg
    have hcl : IsClosed (⋃ i ∈ S, tsupport ((Set.Icc 0 1).indicator (B i))) :=
      S.toFinite.isClosed_biUnion fun i _ => isClosed_tsupport _
    have hsub : Function.support ((Set.Icc 0 1).indicator g) ⊆
        ⋃ i ∈ S, tsupport ((Set.Icc 0 1).indicator (B i)) := by
      intro x hx
      rw [Function.mem_support, Set.indicator_apply_ne_zero] at hx
      obtain ⟨i, hi, hBi⟩ := hg x hx.1 hx.2
      rw [Set.mem_iUnion₂]
      refine ⟨i, hi, subset_tsupport _ ?_⟩
      rw [Function.mem_support, Set.indicator_apply_ne_zero]
      exact ⟨hx.1, hBi⟩
    exact closure_minimal hsub hcl
  refine ⟨c1, contDiffOn_const.sub c1, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    choose p hp using fun i => hpoly i j
    refine ⟨∑ i ∈ smooth, p i, fun x hx => ?_⟩
    show wB x = Polynomial.eval x (∑ i ∈ smooth, p i)
    rw [Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl (fun i _ => hp i hx)
  · intro j
    choose p hp using fun i => hpoly i j
    refine ⟨1 - ∑ i ∈ smooth, p i, fun x hx => ?_⟩
    show 1 - ∑ i ∈ smooth, B i x = Polynomial.eval x (1 - ∑ i ∈ smooth, p i)
    rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_finsetSum]
    rw [Finset.sum_congr rfl (fun i _ => hp i hx)]
  · apply supp
    intro x _ hx
    exact Finset.exists_ne_zero_of_sum_ne_zero hx
  · apply supp
    intro x hx hne
    have e : wQ x = ∑ i ∈ smoothᶜ, B i x := by
      show 1 - ∑ i ∈ smooth, B i x = _
      rw [← hone x hx, ← Finset.sum_add_sum_compl smooth]
      ring
    rw [e] at hne
    obtain ⟨i, hi, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨i, hi, h⟩
  · intro x _
    show wB x + (1 - wB x) = 1
    ring
