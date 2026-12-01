import OMAStatements.S_arxiv_1909_11247
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_11247.main := by
  intro R _ σ x y c hcentral hquad hadj hxy
  have hy1 : σ * y = x * σ + c * y := by
    rw [hadj, show σ * (σ * x * σ) = (σ * σ) * x * σ by noncomm_ring, hquad]
    noncomm_ring
  have hy2 : y * σ = σ * x + c * y := by
    rw [hadj, show σ * x * σ * σ = σ * x * (σ * σ) by noncomm_ring, hquad, mul_add, mul_one]
    have hc : σ * x * (c * σ) = c * (σ * x * σ) := by
      rw [← mul_assoc, ← (hcentral (σ * x)).eq]
      noncomm_ring
    rw [hc]
  constructor
  · show σ * (x + y) = (x + y) * σ
    rw [mul_add, add_mul, hy1, hy2]
    abel
  · show σ * (x * y) = (x * y) * σ
    have e1 : σ * (x * y) = x * σ * x + c * (y * x) := by
      rw [show x * y = y * x from hxy.eq, ← mul_assoc, hy1]
      noncomm_ring
    have e2 : (x * y) * σ = x * σ * x + c * (x * y) := by
      rw [mul_assoc, hy2, mul_add, ← mul_assoc, ← mul_assoc, ← (hcentral x).eq]
      noncomm_ring
    rw [e1, e2, hxy.eq]
