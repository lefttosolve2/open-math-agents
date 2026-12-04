import OMAStatements.S_arxiv_1804_08475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_08475.main := by
  intro Γ G Y _ _ σ μ l hcompat c a hcomm
  set F : Γ → Equiv.Perm Y := fun s => a s * l (c s) * μ s with hF
  have hb : ∀ s t g, (μ s * a t * (μ s)⁻¹) * l g = l g * (μ s * a t * (μ s)⁻¹) := by
    intro s t g
    set g' := (σ s).symm g
    have e : μ s * l g' = l g * μ s := by
      rw [hcompat]; simp [g']
    have hl : l g = μ s * l g' * (μ s)⁻¹ := by rw [e]; group
    rw [hl]
    calc μ s * a t * (μ s)⁻¹ * (μ s * l g' * (μ s)⁻¹)
        = μ s * (a t * l g') * (μ s)⁻¹ := by group
      _ = μ s * (l g' * a t) * (μ s)⁻¹ := by rw [(hcomm t g').eq]
      _ = μ s * l g' * (μ s)⁻¹ * (μ s * a t * (μ s)⁻¹) := by group
  have key : ∀ s t, F s * F t
      = a s * (μ s * a t * (μ s)⁻¹) * l (c s * σ s (c t)) * μ (s * t) := by
    intro s t
    simp only [hF]
    calc a s * l (c s) * μ s * (a t * l (c t) * μ t)
        = a s * l (c s) * (μ s * a t * (μ s)⁻¹) * (μ s * l (c t)) * μ t := by group
      _ = a s * l (c s) * (μ s * a t * (μ s)⁻¹) * (l (σ s (c t)) * μ s) * μ t := by
          rw [hcompat]
      _ = a s * (l (c s) * (μ s * a t * (μ s)⁻¹)) * l (σ s (c t)) * (μ s * μ t) := by group
      _ = a s * ((μ s * a t * (μ s)⁻¹) * l (c s)) * l (σ s (c t)) * (μ s * μ t) := by
          rw [hb]
      _ = a s * (μ s * a t * (μ s)⁻¹) * l (c s * σ s (c t)) * μ (s * t) := by
          rw [map_mul l, map_mul μ]; group
  have hiff : ∀ s t, F (s * t) = F s * F t ↔
      a s * (μ s * a t * (μ s)⁻¹) * l (c s * σ s (c t) * (c (s * t))⁻¹) * (a (s * t))⁻¹ = 1 := by
    intro s t
    rw [key]
    simp only [hF]
    rw [mul_left_inj]
    have e : a s * (μ s * a t * (μ s)⁻¹) * l (c s * σ s (c t) * (c (s * t))⁻¹) * (a (s * t))⁻¹
        = (a s * (μ s * a t * (μ s)⁻¹) * l (c s * σ s (c t))) * (a (s * t) * l (c (s * t)))⁻¹ := by
      rw [map_mul l (c s * σ s (c t)), map_inv l]
      have hc := (hcomm (s * t) (c (s * t))).eq
      have : (a (s * t) * l (c (s * t)))⁻¹ = (l (c (s * t)))⁻¹ * (a (s * t))⁻¹ := mul_inv_rev _ _
      rw [this]
      group
    rw [e, mul_inv_eq_one, eq_comm]
  constructor
  · rintro ⟨μ₀, hμ₀⟩ s t
    rw [← hiff]
    show F (s * t) = F s * F t
    have h1 := hμ₀ (s * t)
    have h2 := hμ₀ s
    have h3 := hμ₀ t
    simp only [hF]
    rw [← h1, ← h2, ← h3, map_mul]
  · intro h
    refine ⟨MonoidHom.mk' F (fun s t => (hiff s t).mpr (h s t)), fun s => rfl⟩
