import OMAStatements.S_mo_75599
import Mathlib

open OMA.S_mo_75599

theorem OMA.solution : type_of% @OMA.S_mo_75599.main := by
  constructor
  · intro R _ _
    have half_mul_two : algebraMap ℚ R (1 / 2) * (2 : R) = 1 := by
      calc
        _ = algebraMap ℚ R ((1 / 2) * 2) := by
          simp only [map_mul, map_ofNat (algebraMap ℚ R) 2]
        _ = 1 := by
          have h : (1 / 2 : ℚ) * 2 = 1 := by norm_num
          rw [h, map_one]
    have real_eq_zero (f : sections R) : (f.1 1).re = 0 := by
      have hstar : star (f.1 1) = -(f.1 1) :=
        (f.2 1).trans (map_neg f.1 1)
      have hre : (f.1 1).re = -(f.1 1).re := by
        simpa only [QuadraticAlgebra.re_star, QuadraticAlgebra.re_neg, zero_mul, add_zero]
          using congrArg (fun z : Split R => z.re) hstar
      have htwo : (2 : R) * (f.1 1).re = 0 := by
        calc
          _ = (f.1 1).re + (f.1 1).re := two_mul _
          _ = (f.1 1).re + -(f.1 1).re :=
            congrArg (fun x : R => (f.1 1).re + x) hre
          _ = 0 := add_neg_cancel _
      calc
        _ = (algebraMap ℚ R (1 / 2) * (2 : R)) * (f.1 1).re := by
          rw [half_mul_two, one_mul]
        _ = 0 := by rw [mul_assoc, htwo, mul_zero]
    let inverse (r : R) : sections R := by
      let z : Split R := ⟨0, r⟩
      refine ⟨zmultiplesHom (Split R) z, ?_⟩
      intro n
      change star (n • z) = (-n) • z
      have hz : star z = -z := by
        apply QuadraticAlgebra.ext <;> simp [z]
      simp only [star_zsmul, hz, zsmul_neg, neg_zsmul]
    have inverse_one (r : R) : (inverse r).1 1 = (⟨0, r⟩ : Split R) := by
      change (1 : ℤ) • (⟨0, r⟩ : Split R) = _
      simp only [one_zsmul]
    let e : sections R ≃+ R :=
      { toFun := fun f => (f.1 1).im
        invFun := inverse
        left_inv := by
          intro f
          change inverse (f.1 1).im = f
          apply Subtype.ext
          apply AddMonoidHom.ext_int
          rw [inverse_one]
          exact QuadraticAlgebra.ext (real_eq_zero f).symm rfl
        right_inv := by
          intro r
          change ((inverse r).1 1).im = r
          rw [inverse_one]
        map_add' := by
          intro f g
          rfl }
    exact ⟨e, fun _ => rfl⟩
  · intro R S _ _ _ _ φ f
    rfl
