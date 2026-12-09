import OMAStatements.S_mse_1191919
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1191919.main := by
  intro G H _ _ f U
  ext g
  simp only [Set.mem_preimage, Set.mem_image, SetLike.mem_coe, Set.mem_setOf_eq, MonoidHom.mem_ker]
  constructor
  · rintro ⟨u, hu, hfu⟩
    refine ⟨u, hu, u⁻¹ * g, ?_, (mul_inv_cancel_left u g).symm⟩
    rw [map_mul, map_inv, hfu, inv_mul_cancel]
  · rintro ⟨u, hu, k, hk, rfl⟩
    exact ⟨u, hu, by rw [map_mul, hk, mul_one]⟩
