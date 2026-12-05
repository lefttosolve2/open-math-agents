import OMAStatements.S_arxiv_1804_08475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_08475.main := by
  intro Γ G Y _ _ σ μ l hcompat c a hcomm
  have hM : ∀ s t g, (μ s * a t * (μ s)⁻¹) * l g = l g * (μ s * a t * (μ s)⁻¹) := by
    intro s t g
    have h1 : l g = μ s * l ((σ s).symm g) * (μ s)⁻¹ := by
      have h0 := hcompat s ((σ s).symm g)
      rw [MulEquiv.apply_symm_apply] at h0
      rw [h0]; group
    have h2 := (hcomm t ((σ s).symm g)).eq
    rw [h1]
    calc μ s * a t * (μ s)⁻¹ * (μ s * l ((σ s).symm g) * (μ s)⁻¹)
        = μ s * (a t * l ((σ s).symm g)) * (μ s)⁻¹ := by group
      _ = μ s * (l ((σ s).symm g) * a t) * (μ s)⁻¹ := by rw [h2]
      _ = _ := by group
  have key : ∀ s t, (a s * l (c s) * μ s) * (a t * l (c t) * μ t) =
      (a s * (μ s * a t * (μ s)⁻¹) * l (c s * σ s (c t) * (c (s * t))⁻¹) * (a (s * t))⁻¹) *
        (a (s * t) * l (c (s * t)) * μ (s * t)) := by
    intro s t
    have h1 := hM s t (c s)
    have h2 := hcompat s (c t)
    simp only [map_mul, map_inv]
    calc a s * l (c s) * μ s * (a t * l (c t) * μ t)
        = a s * l (c s) * (μ s * a t * (μ s)⁻¹) * (μ s * l (c t)) * μ t := by group
      _ = a s * (l (c s) * (μ s * a t * (μ s)⁻¹)) * (l (σ s (c t)) * μ s) * μ t := by
          rw [h2]; group
      _ = a s * ((μ s * a t * (μ s)⁻¹) * l (c s)) * (l (σ s (c t)) * μ s) * μ t := by rw [h1]
      _ = _ := by group
  constructor
  · rintro ⟨μ₀, hμ₀⟩ s t
    have h := key s t
    rw [← hμ₀ s, ← hμ₀ t, ← hμ₀ (s * t), ← map_mul] at h
    exact mul_right_cancel (h.symm.trans (one_mul _).symm)
  · intro h
    refine ⟨MonoidHom.mk' (fun s => a s * l (c s) * μ s) ?_, fun s => rfl⟩
    intro s t
    rw [key s t, h s t, one_mul]
