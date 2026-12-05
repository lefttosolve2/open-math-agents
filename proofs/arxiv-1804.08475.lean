import OMAStatements.S_arxiv_1804_08475
import Mathlib

/-!
Put f s = a s * l (c s) * μ s. Conjugating a t by μ s gives an element commuting with every l g,
so f s * f t = a s * (μ s * a t * (μ s)⁻¹) * l (c s * σ s (c t)) * μ (s * t). Hence f is
multiplicative exactly when the displayed defect is trivial, and a multiplicative f is a
monoid hom (MonoidHom.mk').
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_08475.main := by
  intro Γ G Y _ _ σ μ l hcompat c a hcomm
  have fact1 : ∀ s t g, μ s * a t * (μ s)⁻¹ * l g = l g * (μ s * a t * (μ s)⁻¹) := by
    intro s t g
    obtain ⟨g', rfl⟩ : ∃ g', σ s g' = g := ⟨(σ s).symm g, MulEquiv.apply_symm_apply _ _⟩
    have h1 := hcompat s g'
    have h2 : (μ s)⁻¹ * l (σ s g') = l g' * (μ s)⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h1, mul_inv_cancel_right]
    calc μ s * a t * (μ s)⁻¹ * l (σ s g') = μ s * a t * ((μ s)⁻¹ * l (σ s g')) := by group
      _ = μ s * (a t * l g') * (μ s)⁻¹ := by rw [h2]; group
      _ = μ s * (l g' * a t) * (μ s)⁻¹ := by rw [(hcomm t g').eq]
      _ = (μ s * l g') * a t * (μ s)⁻¹ := by group
      _ = l (σ s g') * (μ s * a t * (μ s)⁻¹) := by rw [h1]; group
  have fact2 : ∀ s t, (a s * l (c s) * μ s) * (a t * l (c t) * μ t) =
      a s * (μ s * a t * (μ s)⁻¹) * l (c s * σ s (c t)) * μ (s * t) := by
    intro s t
    calc (a s * l (c s) * μ s) * (a t * l (c t) * μ t)
        = a s * l (c s) * (μ s * a t * (μ s)⁻¹) * (μ s * l (c t)) * μ t := by group
      _ = a s * l (c s) * (μ s * a t * (μ s)⁻¹) * l (σ s (c t)) * μ s * μ t := by
          rw [hcompat s (c t)]; group
      _ = a s * (μ s * a t * (μ s)⁻¹) * l (c s) * l (σ s (c t)) * (μ s * μ t) := by
          rw [mul_assoc (a s) (l (c s)), ← fact1]; group
      _ = a s * (μ s * a t * (μ s)⁻¹) * l (c s * σ s (c t)) * μ (s * t) := by
          rw [map_mul l, map_mul μ]; group
  have key : ∀ s t, (a s * l (c s) * μ s) * (a t * l (c t) * μ t) =
      a (s * t) * l (c (s * t)) * μ (s * t) ↔
      a s * (μ s * a t * (μ s)⁻¹) * l (c s * σ s (c t) * (c (s * t))⁻¹) * (a (s * t))⁻¹ = 1 := by
    intro s t
    rw [fact2 s t, mul_left_inj, map_mul l (c s * σ s (c t)) (c (s * t))⁻¹, map_inv l]
    constructor
    · intro h
      calc a s * (μ s * a t * (μ s)⁻¹) * (l (c s * σ s (c t)) * (l (c (s * t)))⁻¹) *
            (a (s * t))⁻¹
          = (a s * (μ s * a t * (μ s)⁻¹) * l (c s * σ s (c t))) * (l (c (s * t)))⁻¹ *
            (a (s * t))⁻¹ := by group
        _ = 1 := by rw [h]; group
    · intro h
      calc a s * (μ s * a t * (μ s)⁻¹) * l (c s * σ s (c t))
          = (a s * (μ s * a t * (μ s)⁻¹) * (l (c s * σ s (c t)) * (l (c (s * t)))⁻¹) *
            (a (s * t))⁻¹) * (a (s * t) * l (c (s * t))) := by group
        _ = a (s * t) * l (c (s * t)) := by rw [h, one_mul]
  constructor
  · rintro ⟨μ₀, hμ₀⟩ s t
    have hm := map_mul μ₀ s t
    rw [hμ₀, hμ₀, hμ₀] at hm
    exact (key s t).mp hm.symm
  · intro h
    exact ⟨MonoidHom.mk' (fun s => a s * l (c s) * μ s)
      (fun s t => ((key s t).mpr (h s t)).symm), fun s => rfl⟩
