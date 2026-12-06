import OMAStatements.S_mse_1999629
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1999629.main := by
  intro G _ D hD hN a b
  have hmem : ((b, b) : G × G) ∈ D := by
    rw [← SetLike.mem_coe, hD]
    show ((b, b) : G × G).1 = ((b, b) : G × G).2
    rfl
  have h := hN.conj_mem _ hmem (a, 1)
  rw [← SetLike.mem_coe, hD] at h
  have e : ((a, 1) * (b, b) * (a, 1)⁻¹ : G × G).1 = ((a, 1) * (b, b) * (a, 1)⁻¹ : G × G).2 := h
  simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, one_mul, inv_one, mul_one] at e
  rw [mul_inv_eq_iff_eq_mul] at e
  exact e
