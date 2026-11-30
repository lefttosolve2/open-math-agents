import OMAStatements.S_arxiv_2608_07828
import Mathlib

/-!
arxiv-2608.07828: unique self-exposure of an optimal shadow (arXiv 2608.07828, Theorem 3.2,
Soltanalian and Mousavi).

With `dot u v = ∑ i, u i * v i`, polarization gives
`dot (u - v) (u - v) = dot u u - 2 * dot u v + dot v v`. The identity is a rearrangement of this,
the inequality adds `dot v v ≤ dot u u`, and if `dot u v = dot u u` then
`dot (u - v) (u - v) = dot v v - dot u u ≤ 0`, a sum of squares, so every `u i - v i` vanishes.

AI-assisted (Claude). Credit @timlantin.
-/

open OMA.S_arxiv_2608_07828 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_07828.main := by
  intro n S u hu hmax v hv
  have key : dot (u - v) (u - v) = dot u u - 2 * dot u v + dot v v := by
    simp only [dot, Pi.sub_apply]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have h1 := hmax v hv
  refine ⟨by rw [key]; ring, by rw [key]; linarith, ?_, ?_⟩
  · intro h
    have hle : dot (u - v) (u - v) ≤ 0 := by rw [key]; linarith
    have h0 : dot (u - v) (u - v) = 0 :=
      le_antisymm hle (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
    unfold dot at h0
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg _)] at h0
    funext i
    have h2 := mul_self_eq_zero.mp (h0 i (Finset.mem_univ i))
    simp only [Pi.sub_apply] at h2
    linarith
  · intro h
    rw [h]
