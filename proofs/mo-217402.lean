import OMAStatements.S_mo_217402
open OMA.S_mo_217402
namespace OMAAux_S_mo_217402

theorem main_aux : ∀ (R : Type) [CommRing R] (q n m f : R),
    IsCoprime q f → IsCoprime n f → q * n = m * f → IsUnit f  := by
  intro R _ q n m f hq hn h
  have h1 : IsCoprime (q * n) f := hq.mul_left hn
  rw [h] at h1
  have h2 : IsCoprime f f := h1.of_mul_left_right
  exact isCoprime_self.mp h2
end OMAAux_S_mo_217402

theorem OMA.solution : type_of% @OMA.S_mo_217402.main := by exact @OMAAux_S_mo_217402.main_aux
