import OMAStatements.S_arxiv_2012_08999
import Mathlib

/-!
Let `x` lie in a ball `B (c j) (r j)` with `i ≤ layer j`. If `layer j = i` the same ball, tripled,
contains `x`. Otherwise the layering gives a ball of layer `i` with `r j ≤ r k` meeting
`B (c j) (r j)` at some `y`, and `dist x (c k) ≤ dist x (c j) + dist (c j) y + dist y (c k)
< r j + r j + r k ≤ 3 r k`.
-/

open Set Metric in
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_08999.main := by
  intro X J _ n center radius layer _ h i x hx
  obtain ⟨_, h2⟩ := h
  simp only [mem_iUnion] at hx ⊢
  obtain ⟨j, hij, hxj⟩ := hx
  rcases hij.eq_or_lt with heq | hlt
  · refine ⟨j, heq.symm, ?_⟩
    rw [mem_ball] at hxj ⊢
    have h0 : 0 ≤ dist x (center j) := dist_nonneg
    linarith
  · obtain ⟨k, hk, hr, y, hyj, hyk⟩ := h2 i j hlt
    refine ⟨k, hk, ?_⟩
    rw [mem_ball] at hxj hyj hyk ⊢
    have h3 : dist x (center k) ≤ dist x (center j) + dist (center j) y + dist y (center k) :=
      dist_triangle4 _ _ _ _
    rw [dist_comm (center j) y] at h3
    linarith
