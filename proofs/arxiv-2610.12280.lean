import OMAStatements.S_arxiv_2610_12280
import Mathlib

/-!
(1) If α = σ(h)/h then the logarithmic derivative of α is
δ(σ h)/σ h - δ h/h = σ(δ h/h) - δ h/h, using δ ∘ σ = σ ∘ δ.
(2) From τ x = ι α * x (and the same for inverses) and δL ∘ τ = τ ∘ δL, the Leibniz rule
gives τ(δL x * x⁻¹) = δL x * x⁻¹ + ι(δ α * α⁻¹).
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_12280.main := by
  intro K L _ _ ι σ τ δ δL shiftComm extShiftComm _ derivExtends
  refine ⟨?_, ?_⟩
  · rintro α ⟨h, rfl⟩
    refine ⟨δ (h : K) * (h : K)⁻¹, ?_⟩
    have hh : (h : K) ≠ 0 := h.ne_zero
    have hs : σ (h : K) ≠ 0 := (map_ne_zero σ).mpr hh
    have e1 : ((Units.map σ.toMonoidHom h / h : Kˣ) : K) = σ h / h := by simp
    have e2 : (((Units.map σ.toMonoidHom h / h)⁻¹ : Kˣ) : K) = h / σ h := by simp
    unfold OMA.S_arxiv_2610_12280.logDerivative
    rw [e1, e2, Derivation.leibniz_div, shiftComm, map_mul, map_inv₀]
    simp only [smul_eq_mul]
    field_simp
  · intro α x hx
    have h1 : τ (x : L) = ι (α : K) * x := by
      have := congrArg Units.val hx
      simpa using this
    have h2 : τ ((x⁻¹ : Lˣ) : L) = ι ((α⁻¹ : Kˣ) : K) * ((x⁻¹ : Lˣ) : L) := by
      have := congrArg (fun u => ((u⁻¹ : Lˣ) : L)) hx
      rw [mul_comm]
      simpa [mul_inv, map_inv] using this
    have hx1 : (x : L) * ((x⁻¹ : Lˣ) : L) = 1 := x.mul_inv
    have hα1 : ι (α : K) * ι ((α⁻¹ : Kˣ) : K) = 1 := by
      rw [← map_mul, α.mul_inv, map_one]
    unfold OMA.S_arxiv_2610_12280.logDerivative
    rw [map_mul τ, ← extShiftComm, h1, h2, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      derivExtends, map_mul ι]
    linear_combination (δL (x : L) * ((x⁻¹ : Lˣ) : L)) * hα1
      + (ι (δ (α : K)) * ι ((α⁻¹ : Kˣ) : K)) * hx1
