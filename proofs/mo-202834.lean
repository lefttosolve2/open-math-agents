import OMAStatements.S_mo_202834

namespace OMA.P_mo_202834
open OMA.S_mo_202834

theorem solution : ∀ (K : Type) [Field K] (σ : K →+* K) (z w : K),
    4*((z-w)*σ (z-w))/((z-σ z)*(w-σ w)) =
      4*((w-z)*σ (w-z))/((w-σ w)*(z-σ z)) := by
  intro K _ σ z w
  have h1 : w - z = -(z - w) := by ring
  rw [h1, map_neg, neg_mul_neg, mul_comm (w - σ w) (z - σ z)]

end OMA.P_mo_202834

theorem OMA.solution : type_of% @OMA.S_mo_202834.main := OMA.P_mo_202834.solution
