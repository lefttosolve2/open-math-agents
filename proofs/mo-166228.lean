import OMAStatements.S_mo_166228
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.Linarith

-- Problem: a counterexample to one-step elimination in a convex hull procedure (MathOverflow 166228)
-- Proof: each corner of a unit square is cut off from the other three by an affine function
-- that is 0 at the corner and at least 1 on the others; the four middle points are convex
-- combinations of the outer points, e.g. (1,0) = 2/3 (0,0) + 1/3 (3,0).

namespace OMA.P166228

open OMA.S_mo_166228

theorem convex_half (a b c : ℝ) : Convex ℝ {q : ℝ × ℝ | 1 ≤ a * q.1 + b * q.2 + c} := by
  intro x hx y hy s t hs ht hst
  simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at hx hy ⊢
  have e : a * (s * x.1 + t * y.1) + b * (s * x.2 + t * y.2) + c =
      s * (a * x.1 + b * x.2 + c) + t * (a * y.1 + b * y.2 + c) := by
    rw [← sub_eq_zero]
    have : c = (s + t) * c := by rw [hst, one_mul]
    linear_combination this
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left hx hs, mul_le_mul_of_nonneg_left hy ht]

theorem not_mem_hull (T : Set (ℝ × ℝ)) (p : ℝ × ℝ) (a b c : ℝ) (hp : a * p.1 + b * p.2 + c < 1)
    (h : ∀ q ∈ T, q ≠ p → 1 ≤ a * q.1 + b * q.2 + c) : p ∉ convexHull ℝ (T \ {p}) := by
  intro hmem
  have hsub : convexHull ℝ (T \ {p}) ⊆ {q : ℝ × ℝ | 1 ≤ a * q.1 + b * q.2 + c} :=
    convexHull_min (fun q hq => h q hq.1 hq.2) (convex_half a b c)
  have := hsub hmem
  simp only [Set.mem_ofPred_eq] at this
  linarith

theorem mid_mem (T : Set (ℝ × ℝ)) (p x y : ℝ × ℝ) (hx : x ∈ T) (hy : y ∈ T) (hxp : x ≠ p)
    (hyp : y ≠ p) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1)
    (e : s • x + t • y = p) : p ∈ convexHull ℝ (T \ {p}) :=
  segment_subset_convexHull (s := T \ {p}) ⟨hx, hxp⟩ ⟨hy, hyp⟩ ⟨s, t, hs, ht, hst, e⟩

end OMA.P166228

open OMA.S_mo_166228 OMA.P166228 in
theorem OMA.solution : type_of% @OMA.S_mo_166228.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    refine ⟨hp, ?_⟩
    simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine not_mem_hull _ _ 1 1 0 (by norm_num) ?_
      intro q hq hqp
      simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> (try norm_num at hqp) <;> norm_num
    · refine not_mem_hull _ _ (-1) 1 1 (by norm_num) ?_
      intro q hq hqp
      simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> (try norm_num at hqp) <;> norm_num
    · refine not_mem_hull _ _ (-1) (-1) 2 (by norm_num) ?_
      intro q hq hqp
      simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> (try norm_num at hqp) <;> norm_num
    · refine not_mem_hull _ _ 1 (-1) 1 (by norm_num) ?_
      intro q hq hqp
      simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> (try norm_num at hqp) <;> norm_num
  · intro p hp
    refine ⟨hp, ?_⟩
    simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine not_mem_hull _ _ 1 1 (-2) (by norm_num) ?_
      intro q hq hqp
      simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> (try norm_num at hqp) <;> norm_num
    · refine not_mem_hull _ _ (-1) 1 3 (by norm_num) ?_
      intro q hq hqp
      simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> (try norm_num at hqp) <;> norm_num
    · refine not_mem_hull _ _ (-1) (-1) 4 (by norm_num) ?_
      intro q hq hqp
      simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> (try norm_num at hqp) <;> norm_num
    · refine not_mem_hull _ _ 1 (-1) (-1) (by norm_num) ?_
      intro q hq hqp
      simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> (try norm_num at hqp) <;> norm_num
  · intro p hp hc
    apply hc.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine mid_mem _ _ (0, 0) (3, 0) (by simp [G₁]) (by simp [G₂]) (by norm_num) (by norm_num)
        (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) ?_
      ext <;> norm_num
    · refine mid_mem _ _ (0, 1) (3, 1) (by simp [G₁]) (by simp [G₂]) (by norm_num) (by norm_num)
        (2 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) ?_
      ext <;> norm_num
    · refine mid_mem _ _ (0, 0) (3, 0) (by simp [G₁]) (by simp [G₂]) (by norm_num) (by norm_num)
        (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num) ?_
      ext <;> norm_num
    · refine mid_mem _ _ (0, 1) (3, 1) (by simp [G₁]) (by simp [G₂]) (by norm_num) (by norm_num)
        (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num) ?_
      ext <;> norm_num
