import OMAStatements.S_arxiv_2610_12280
import Mathlib

open OMA.S_arxiv_2610_12280

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_12280.main := by
  intro K L _ _ ι σ τ δ δL shiftComm extShiftComm shiftExtends derivExtends
  refine ⟨fun α ⟨h, hα⟩ => ⟨δ (h : K) * ((h⁻¹ : Kˣ) : K), ?_⟩, fun α x hx => ?_⟩
  · subst hα
    unfold logDerivative
    have hh : (h : K) ≠ 0 := h.ne_zero
    have hσ : σ (h : K) ≠ 0 := (map_ne_zero σ).2 hh
    have hv : ((Units.map σ.toMonoidHom h / h : Kˣ) : K) = σ (h : K) * (h : K)⁻¹ := by
      simp [div_eq_mul_inv]
    have hvi : (((Units.map σ.toMonoidHom h / h)⁻¹ : Kˣ) : K) = (h : K) * (σ (h : K))⁻¹ := by
      simp [div_eq_mul_inv, mul_comm]
    have hhi : ((h⁻¹ : Kˣ) : K) = (h : K)⁻¹ := by simp
    rw [hv, hvi, hhi, Derivation.leibniz, Derivation.leibniz_inv, shiftComm]
    simp only [smul_eq_mul, map_mul, map_inv₀]
    field_simp
    ring
  · unfold logDerivative
    have hx' : τ (x : L) = ι (α : K) * (x : L) := by
      have := congrArg Units.val hx
      simpa using this
    have hxinv : τ ((x⁻¹ : Lˣ) : L) = ι ((α⁻¹ : Kˣ) : K) * ((x⁻¹ : Lˣ) : L) := by
      have := congrArg (fun u : Lˣ => ((u⁻¹ : Lˣ) : L)) hx
      simp only [Units.coe_map, MonoidHom.coe_coe, mul_inv_rev, Units.val_mul] at this
      simpa [Units.coe_map_inv, mul_comm] using this
    rw [map_mul, ← extShiftComm, hx', hxinv, Derivation.leibniz, derivExtends]
    simp only [smul_eq_mul]
    have h1 : ι (α : K) * ι ((α⁻¹ : Kˣ) : K) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have h2 : (x : L) * ((x⁻¹ : Lˣ) : L) = 1 := Units.mul_inv x
    rw [map_mul]
    linear_combination (δL (x : L) * ((x⁻¹ : Lˣ) : L)) * h1 +
      (ι (δ (α : K)) * ι ((α⁻¹ : Kˣ) : K)) * h2
