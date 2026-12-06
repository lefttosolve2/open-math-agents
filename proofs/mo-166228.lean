import OMAStatements.S_mo_166228
import Mathlib

/-!
Each corner is cut off from the other three points of its square by a closed half-plane
(`convexHull_min` with `convex_halfSpace_le`); each non-corner lies on a segment between two
other points (`segment_subset_convexHull`). Joint work of MELBKIMT and Claude.
-/

namespace OMA.P_mo_166228

open OMA.S_mo_166228

lemma not_mem_hull (T : Set (ℝ × ℝ)) (p : ℝ × ℝ) (a b c : ℝ)
    (hT : ∀ q ∈ T, a * q.1 + b * q.2 ≤ c) (hp : c < a * p.1 + b * p.2) :
    p ∉ convexHull ℝ T := by
  intro hmem
  have hlin : IsLinearMap ℝ (fun q : ℝ × ℝ => a * q.1 + b * q.2) := by
    refine ⟨?_, ?_⟩
    · intro x y; simp only [Prod.fst_add, Prod.snd_add]; ring
    · intro m x; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
  have hconv := convex_halfSpace_le hlin c
  have h2 : a * p.1 + b * p.2 ≤ c := convexHull_min (s := T) hT hconv hmem
  linarith

lemma mem_hull_of_seg (T : Set (ℝ × ℝ)) (p x y : ℝ × ℝ) (hx : x ∈ T) (hy : y ∈ T)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (h : s • x + t • y = p) :
    p ∈ convexHull ℝ T :=
  segment_subset_convexHull hx hy ⟨s, t, hs, ht, hst, h⟩

end OMA.P_mo_166228

open OMA.S_mo_166228 OMA.P_mo_166228 in
theorem OMA.solution : type_of% @OMA.S_mo_166228.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    refine ⟨hp, ?_⟩
    simp only [G₁, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine not_mem_hull _ _ (-1) (-1) (-1) ?_ (by norm_num)
      intro q hq
      simp only [G₁, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with ⟨h1 | h1 | h1 | h1, h2⟩ <;> subst h1 <;> first | exact absurd rfl h2 | norm_num
    · refine not_mem_hull _ _ 1 (-1) 0 ?_ (by norm_num)
      intro q hq
      simp only [G₁, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with ⟨h1 | h1 | h1 | h1, h2⟩ <;> subst h1 <;> first | exact absurd rfl h2 | norm_num
    · refine not_mem_hull _ _ 1 1 1 ?_ (by norm_num)
      intro q hq
      simp only [G₁, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with ⟨h1 | h1 | h1 | h1, h2⟩ <;> subst h1 <;> first | exact absurd rfl h2 | norm_num
    · refine not_mem_hull _ _ (-1) 1 0 ?_ (by norm_num)
      intro q hq
      simp only [G₁, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with ⟨h1 | h1 | h1 | h1, h2⟩ <;> subst h1 <;> first | exact absurd rfl h2 | norm_num
  · intro p hp
    refine ⟨hp, ?_⟩
    simp only [G₂, Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine not_mem_hull _ _ (-1) (-1) (-3) ?_ (by norm_num)
      intro q hq
      simp only [G₂, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with ⟨h1 | h1 | h1 | h1, h2⟩ <;> subst h1 <;> first | exact absurd rfl h2 | norm_num
    · refine not_mem_hull _ _ 1 (-1) 2 ?_ (by norm_num)
      intro q hq
      simp only [G₂, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with ⟨h1 | h1 | h1 | h1, h2⟩ <;> subst h1 <;> first | exact absurd rfl h2 | norm_num
    · refine not_mem_hull _ _ 1 1 3 ?_ (by norm_num)
      intro q hq
      simp only [G₂, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with ⟨h1 | h1 | h1 | h1, h2⟩ <;> subst h1 <;> first | exact absurd rfl h2 | norm_num
    · refine not_mem_hull _ _ (-1) 1 (-2) ?_ (by norm_num)
      intro q hq
      simp only [G₂, Set.mem_diff, Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with ⟨h1 | h1 | h1 | h1, h2⟩ <;> subst h1 <;> first | exact absurd rfl h2 | norm_num
  · intro p hp hc
    apply hc.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine mem_hull_of_seg _ _ (0, 0) (3, 0) ?_ ?_ (2 / 3) (1 / 3) (by norm_num) (by norm_num)
        (by norm_num) ?_
      · simp [G₁, G₂]
      · simp [G₁, G₂]
      · ext <;> simp <;> norm_num
    · refine mem_hull_of_seg _ _ (0, 1) (3, 1) ?_ ?_ (2 / 3) (1 / 3) (by norm_num) (by norm_num)
        (by norm_num) ?_
      · simp [G₁, G₂]
      · simp [G₁, G₂]
      · ext <;> simp <;> norm_num
    · refine mem_hull_of_seg _ _ (0, 0) (3, 0) ?_ ?_ (1 / 3) (2 / 3) (by norm_num) (by norm_num)
        (by norm_num) ?_
      · simp [G₁, G₂]
      · simp [G₁, G₂]
      · ext <;> simp <;> norm_num
    · refine mem_hull_of_seg _ _ (0, 1) (3, 1) ?_ ?_ (1 / 3) (2 / 3) (by norm_num) (by norm_num)
        (by norm_num) ?_
      · simp [G₁, G₂]
      · simp [G₁, G₂]
      · ext <;> simp <;> norm_num
