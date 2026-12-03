import OMAStatements.S_arxiv_2610_12280
import Mathlib

namespace OMA.PLogDeriv

open OMA.S_arxiv_2610_12280

theorem log_mul {R : Type*} [CommRing R] (δ : Derivation ℤ R R) (x y : Rˣ) :
    logDerivative δ (x * y) = logDerivative δ x + logDerivative δ y := by
  unfold logDerivative
  rw [Units.val_mul, Derivation.leibniz, mul_inv_rev, Units.val_mul]
  simp only [smul_eq_mul]
  have hx : (x : R) * ↑x⁻¹ = 1 := x.mul_inv
  have hy : (y : R) * ↑y⁻¹ = 1 := y.mul_inv
  linear_combination (δ ↑y * ↑y⁻¹) * hx + (δ ↑x * ↑x⁻¹) * hy

theorem log_inv {R : Type*} [CommRing R] (δ : Derivation ℤ R R) (x : Rˣ) :
    logDerivative δ x⁻¹ = -logDerivative δ x := by
  unfold logDerivative
  rw [inv_inv]
  have h0 : (x : R) • δ ↑x⁻¹ + (↑x⁻¹ : R) • δ ↑x = 0 := by
    rw [← Derivation.leibniz, x.mul_inv, Derivation.map_one_eq_zero]
  simp only [smul_eq_mul] at h0
  linear_combination h0

theorem log_map {R S : Type*} [CommRing R] [CommRing S] (δR : Derivation ℤ R R)
    (δS : Derivation ℤ S S) (f : R →* S) (hf : ∀ a, δS (f a) = f (δR a)) (x : Rˣ) :
    logDerivative δS (Units.map f x) = f (logDerivative δR x) := by
  unfold logDerivative
  rw [Units.coe_map, Units.coe_map_inv, hf, map_mul]

end OMA.PLogDeriv

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_12280.main := by
  intro K L _ _ ι σ τ δ δL shiftComm extShiftComm shiftExtends derivExtends
  constructor
  · rintro α ⟨h, rfl⟩
    refine ⟨OMA.S_arxiv_2610_12280.logDerivative δ h, ?_⟩
    rw [div_eq_mul_inv, OMA.PLogDeriv.log_mul, OMA.PLogDeriv.log_inv,
      OMA.PLogDeriv.log_map δ δ σ.toMonoidHom (fun a => shiftComm a)]
    rw [sub_eq_add_neg]
    rfl
  · intro α x hx
    have h := congrArg (OMA.S_arxiv_2610_12280.logDerivative δL) hx
    rw [OMA.PLogDeriv.log_mul,
      OMA.PLogDeriv.log_map δL δL τ.toMonoidHom (fun a => extShiftComm a),
      OMA.PLogDeriv.log_map δ δL ι.toMonoidHom (fun a => derivExtends a)] at h
    change τ (OMA.S_arxiv_2610_12280.logDerivative δL x) =
      ι (OMA.S_arxiv_2610_12280.logDerivative δ α) +
        OMA.S_arxiv_2610_12280.logDerivative δL x at h
    linear_combination h
