import OMAStatements.S_mo_361727
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_361727.main := by
  intro G _ P
  constructor
  · intro g x y
    constructor
    · rintro ⟨p, hp⟩
      refine ⟨p, ((p : G) * x)⁻¹ * y, ?_, by group⟩
      have h1 : y * g = ((p : G) * (x * g * x⁻¹) * (p : G)⁻¹) * y := by rw [hp]; group
      calc ((p : G) * x)⁻¹ * y * g = ((p : G) * x)⁻¹ * (y * g) := by group
        _ = ((p : G) * x)⁻¹ * (((p : G) * (x * g * x⁻¹) * (p : G)⁻¹) * y) := by rw [h1]
        _ = g * (((p : G) * x)⁻¹ * y) := by group
    · rintro ⟨p, c, hc, rfl⟩
      refine ⟨p, ?_⟩
      have hc' : c * g * c⁻¹ = g := by rw [hc]; group
      calc (p : G) * (x * g * x⁻¹) * (p : G)⁻¹
          = (p : G) * x * (c * g * c⁻¹) * x⁻¹ * (p : G)⁻¹ := by rw [hc']; group
        _ = (p : G) * x * c * g * ((p : G) * x * c)⁻¹ := by group
  · intro Ω ρ
    classical
    refine ⟨fun g => if h : g ∈ P then ρ ⟨g, h⟩ else 1, ?_, ?_⟩
    · intro p
      simp only [dif_pos p.2]
    · intro p g
      by_cases hg : g ∈ P
      · have hm : (p : G) * g * (p : G)⁻¹ ∈ P :=
          P.mul_mem (P.mul_mem p.2 hg) (P.inv_mem p.2)
        simp only [dif_pos hm, dif_pos hg]
        have : (⟨(p : G) * g * (p : G)⁻¹, hm⟩ : P) = p * ⟨g, hg⟩ * p⁻¹ := rfl
        rw [this, map_mul, map_mul, map_inv]
      · have hm : (p : G) * g * (p : G)⁻¹ ∉ P := by
          intro h
          apply hg
          have := P.mul_mem (P.mul_mem (P.inv_mem p.2) h) p.2
          simpa [mul_assoc] using this
        simp only [dif_neg hm, dif_neg hg, mul_one, mul_inv_cancel]
