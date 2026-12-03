import OMAStatements.S_arxiv_2205_00730
import Mathlib

open Set Filter Topology

private lemma endpointAux {f : ℝ → ℝ} (hc : ConvexOn ℝ (Icc 0 1) f) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (he : x = 0 ∨ x = 1) {b : ℝ} (hb : f x < b) : ∀ᶠ y in 𝓝[Icc (0:ℝ) 1] x, f y < b := by
  let g := fun y : ℝ => (1-y)*f 0 + y*f 1
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hxb : g x < b := by rcases he with rfl|rfl <;> simpa [g] using hb
  filter_upwards [((hg.continuousAt).tendsto.eventually (gt_mem_nhds hxb)).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hym
  apply lt_of_le_of_lt _ hy
  have H := hc.2 (by norm_num : (0:ℝ) ∈ Icc 0 1) (by norm_num : (1:ℝ) ∈ Icc 0 1) (sub_nonneg.mpr hym.2) hym.1 (by ring)
  simpa [g, smul_eq_mul] using H

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_00730.main := by
  intro P _ F hcont hconv hbd
  let f := fun t => ⨆ p, F p t
  have hc : ConvexOn ℝ (Icc 0 1) f := by
    refine ⟨convex_Icc .., ?_⟩
    intro x hx y hy a b ha hb hab
    apply ciSup_le
    intro p
    exact ((hconv p).2 hx hy ha hb hab).trans (add_le_add (mul_le_mul_of_nonneg_left (le_ciSup (hbd x hx) p) ha) (mul_le_mul_of_nonneg_left (le_ciSup (hbd y hy) p) hb))
  intro x hx
  by_cases he : x = 0 ∨ x = 1
  · apply tendsto_order.2
    constructor
    · intro a ha
      obtain ⟨p,hp⟩ : ∃ p, a < F p x := by
        by_contra! hn
        exact (not_le_of_gt ha) (ciSup_le hn)
      filter_upwards [((hcont p x hx).tendsto.eventually (lt_mem_nhds hp)), self_mem_nhdsWithin] with y hy hym
      exact hy.trans_le (le_ciSup (hbd y hym) p)
    · exact fun b hb => endpointAux hc hx he hb
  · have hi : x ∈ interior (Icc (0:ℝ) 1) := by rw [interior_Icc]; rcases hx with ⟨h,k⟩; constructor <;> by_contra! hh <;> apply he <;> first | left; linarith | right; linarith
    exact (hc.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hi)).continuousWithinAt
