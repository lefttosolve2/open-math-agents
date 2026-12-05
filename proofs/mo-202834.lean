import OMAStatements.S_mo_202834
open OMA.S_mo_202834
namespace OMAAux_S_mo_202834

theorem main_aux : ∀ (K : Type) [Field K] (σ : K →+* K) (z w : K),
    4*((z-w)*σ (z-w))/((z-σ z)*(w-σ w)) =
      4*((w-z)*σ (w-z))/((w-σ w)*(z-σ z))  := by
  intro K _ σ z w
  have h : (w-z)*σ (w-z) = (z-w)*σ (z-w) := by
    rw [← neg_sub z w, map_neg, neg_mul_neg]
  rw [h, mul_comm (w - σ w)]
end OMAAux_S_mo_202834

theorem OMA.solution : type_of% @OMA.S_mo_202834.main := by exact @OMAAux_S_mo_202834.main_aux
