import OMAStatements.S_arxiv_2509_02365
import Mathlib

theorem OMA.aux_third {G : Type} [CommGroup G] (a b c d e : G) :
    a * b * c * (c * d * e)⁻¹ = 1 ↔ a * b = d * e := by
  rw [mul_inv_eq_one, show c * d * e = d * e * c by rw [mul_comm c d, mul_assoc d c e,
    mul_comm c e, ← mul_assoc], mul_left_inj]

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_02365.main := by
  intro U Q A cross act invAct φ
  constructor
  · rintro ⟨-, h3, hf⟩
    exact ⟨fun m => (OMA.aux_third _ _ _ _ _).mp (h3 m), fun m => mul_inv_eq_one.mp (hf m)⟩
  · rintro ⟨h3, hf⟩
    exact ⟨fun p => ⟨mul_inv_cancel _, inv_mul_cancel _⟩,
      fun m => (OMA.aux_third _ _ _ _ _).mpr (h3 m), fun m => mul_inv_eq_one.mpr (hf m)⟩
