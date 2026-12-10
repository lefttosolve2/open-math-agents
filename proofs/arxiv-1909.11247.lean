import OMAStatements.S_arxiv_1909_11247
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_11247.main := by
  intro R _ σ x y c hc hq hadj hxy
  subst hadj
  have hxy' : x * (σ * x * σ) = σ * x * σ * x := hxy.eq
  constructor
  · show σ * (x + σ * x * σ) = (x + σ * x * σ) * σ
    calc σ * (x + σ * x * σ) = σ * x + (σ * σ) * x * σ := by noncomm_ring
      _ = σ * x + (1 + c * σ) * x * σ := by rw [hq]
      _ = σ * x + x * σ + (c * (σ * x)) * σ := by noncomm_ring
      _ = σ * x + x * σ + ((σ * x) * c) * σ := by rw [(hc (σ * x)).eq]
      _ = x * σ + σ * x * (1 + c * σ) := by noncomm_ring
      _ = x * σ + σ * x * (σ * σ) := by rw [hq]
      _ = (x + σ * x * σ) * σ := by noncomm_ring
  · show σ * (x * (σ * x * σ)) = (x * (σ * x * σ)) * σ
    calc σ * (x * (σ * x * σ)) = σ * (σ * x * σ * x) := by rw [hxy']
      _ = (σ * σ) * x * σ * x := by noncomm_ring
      _ = (1 + c * σ) * x * σ * x := by rw [hq]
      _ = x * σ * x + c * (σ * x * σ * x) := by noncomm_ring
      _ = x * σ * x + c * (x * (σ * x * σ)) := by rw [hxy']
      _ = x * σ * x + (c * (x * σ * x)) * σ := by noncomm_ring
      _ = x * σ * x + ((x * σ * x) * c) * σ := by rw [(hc (x * σ * x)).eq]
      _ = x * σ * x * (1 + c * σ) := by noncomm_ring
      _ = x * σ * x * (σ * σ) := by rw [hq]
      _ = (x * (σ * x * σ)) * σ := by noncomm_ring
