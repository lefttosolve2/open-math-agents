import OMAStatements.S_arxiv_1804_08475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_08475.main := by
  intro Γ G Y _ _ σ μ l hcompat c a hcomm
  have F3 : ∀ s t g, μ s * a t * (μ s)⁻¹ * l g = l g * (μ s * a t * (μ s)⁻¹) := by
    intro s t g
    set g' := (σ s).symm g
    have hg' : μ s * l g' = l g * μ s := by
      rw [hcompat]; simp [g']
    have h1 : (μ s)⁻¹ * l g = l g' * (μ s)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, mul_assoc, ← hg', ← mul_assoc, inv_mul_cancel, one_mul]
    calc μ s * a t * (μ s)⁻¹ * l g = μ s * (a t * l g') * (μ s)⁻¹ := by
          rw [mul_assoc (μ s * a t), h1]; simp only [mul_assoc]
      _ = (μ s * l g') * a t * (μ s)⁻¹ := by rw [(hcomm t g').eq]; simp only [mul_assoc]
      _ = l g * (μ s * a t * (μ s)⁻¹) := by rw [hg']; simp only [mul_assoc]
  have key : ∀ s t, (a s * l (c s) * μ s) * (a t * l (c t) * μ t) =
      a s * (μ s * a t * (μ s)⁻¹) * l (c s * σ s (c t)) * μ (s * t) := by
    intro s t
    calc (a s * l (c s) * μ s) * (a t * l (c t) * μ t)
        = a s * l (c s) * (μ s * a t * (μ s)⁻¹) * (μ s * l (c t)) * μ t := by group
      _ = a s * (l (c s) * (μ s * a t * (μ s)⁻¹)) * l (σ s (c t)) * (μ s * μ t) := by
          rw [hcompat]; group
      _ = a s * (μ s * a t * (μ s)⁻¹) * l (c s * σ s (c t)) * μ (s * t) := by
          rw [← F3, map_mul, map_mul]; group
  have cond : ∀ s t, (a s * (μ s * a t * (μ s)⁻¹) * l (c s * σ s (c t) * (c (s * t))⁻¹) *
      (a (s * t))⁻¹ = 1) ↔
      a s * (μ s * a t * (μ s)⁻¹) * l (c s * σ s (c t)) * μ (s * t) =
        a (s * t) * l (c (s * t)) * μ (s * t) := by
    intro s t
    rw [mul_left_inj, mul_inv_eq_one, map_mul, map_inv, ← mul_assoc, mul_inv_eq_iff_eq_mul]
  constructor
  · rintro ⟨μ₀, hμ₀⟩ s t
    rw [cond, ← key, ← hμ₀, ← hμ₀, ← hμ₀, map_mul]
  · intro h
    refine ⟨MonoidHom.mk' (fun s => a s * l (c s) * μ s) fun s t => ?_, fun s => rfl⟩
    rw [key]
    exact ((cond s t).mp (h s t)).symm
