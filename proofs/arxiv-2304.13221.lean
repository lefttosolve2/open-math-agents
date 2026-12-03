import OMAStatements.S_arxiv_2304_13221
import Mathlib

open Set

private lemma joint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : ℝ → E →L[ℝ] E) (C δ : ℝ) (hb : ∀ t ∈ Ici (0:ℝ), ‖M t‖ ≤ C)
    (hc : ∀ u : E, ContinuousOn (fun t => M t u) (Ici (0:ℝ))) (K : Set E) :
    ContinuousOn (fun p : ℝ × E => M p.1 p.2) (Icc 0 δ ×ˢ K) := by
  intro p hp
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0 (by simp))
  obtain ⟨r, hr, H⟩ := Metric.continuousWithinAt_iff.mp (hc p.2 p.1 hp.1.1) (ε/2) (by positivity)
  refine ⟨min r (ε / (2*(C+1))), lt_min hr (by positivity), ?_⟩
  intro q hq hd
  have h₁ := (max_lt_iff.mp (show max (dist q.1 p.1) (dist q.2 p.2) < min r (ε / (2*(C+1))) from hd)).1
  have h₂ := (max_lt_iff.mp (show max (dist q.1 p.1) (dist q.2 p.2) < min r (ε / (2*(C+1))) from hd)).2
  have hA := H (show q.1 ∈ Ici 0 from hq.1.1) (lt_of_lt_of_le h₁ (min_le_left _ _))
  have hB := (lt_div_iff₀ (show 0 < 2*(C+1) by positivity)).mp (lt_of_lt_of_le h₂ (min_le_right _ _))
  calc
    dist (M q.1 q.2) (M p.1 p.2) ≤ dist (M q.1 q.2) (M q.1 p.2) + dist (M q.1 p.2) (M p.1 p.2) := dist_triangle _ _ _
    _ ≤ C * dist q.2 p.2 + dist (M q.1 p.2) (M p.1 p.2) := by
      gcongr
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      exact ((M q.1).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb _ hq.1.1) (norm_nonneg _))
    _ < ε := by nlinarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2304_13221.main := by
  intro E _ _ M _ h hc K hK δ _
  obtain ⟨C, hb⟩ := h
  have H := (isCompact_Icc.prod hK).image_of_continuousOn (joint M C δ hb hc K)
  convert H using 1
  ext y
  simp only [mem_iUnion, mem_image, Prod.exists, mem_prod]
  constructor
  · rintro ⟨t, ht, u, hu, rfl⟩
    exact ⟨t, u, ⟨ht, hu⟩, rfl⟩
  · rintro ⟨t, u, ⟨ht, hu⟩, rfl⟩
    exact ⟨t, ht, u, hu, rfl⟩
