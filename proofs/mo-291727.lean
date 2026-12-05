import OMAStatements.S_mo_291727
import Mathlib

/-!
Since `Zp p 1 ≠ 0`, the factor `c p` equals `(Zp p 2)⁻¹`, so its product is the inverse of the
convergent product `Z 2` (`HasProd.inv₀`). The rest is algebra: the limit of
`(s - 1) * Z s / Z 2` is `R / Z 2`, and `(Zp p 1)⁻¹ * x p = x p` iff `(Zp p 1)⁻¹ = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_291727.main := by
  intro P Zp Z R h1 h2 hZ _ hP hT x c
  have hc : ∀ p, c p = (Zp p 2)⁻¹ := fun p => by
    show (Zp p 1)⁻¹ * (Zp p 1 / Zp p 2) = _
    rw [div_eq_mul_inv, inv_mul_cancel_left₀ (h1 p)]
  have hA : HasProd c (Z 2)⁻¹ := by
    rw [show c = fun p => (Zp p 2)⁻¹ from funext hc]
    exact hP.inv₀ hZ
  have hB : R * (∏' p, c p) = R / Z 2 := by
    rw [hA.tprod_eq, div_eq_mul_inv]
  refine ⟨hA, hB, ?_, ?_⟩
  · rw [hB]
    exact (hT.div_const (Z 2)).congr (fun s => mul_div_assoc _ _ _)
  · intro p
    have hx : x p ≠ 0 := div_ne_zero (h1 p) (h2 p)
    show (Zp p 1)⁻¹ * x p = x p ↔ _
    rw [mul_eq_right₀ hx, inv_eq_one]
