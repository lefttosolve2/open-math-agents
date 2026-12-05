import OMAStatements.S_mo_425996
open OMA.S_mo_425996
namespace OMAAux_S_mo_425996

theorem main_aux : ∀ {A : Type*} [AddCommGroup A] [Fintype A] (χ f : A → ℂ) (hχ : ∀ x y, χ (x+y) = χ x * χ y) (t : A),
    χ t * (∑ k, χ k * f (k+t)) = ∑ k, χ k * f k  := by
  intro A _ _ χ f hχ t
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ (fun k => ?_)
  show χ t * (χ k * f (k+t)) = χ (k+t) * f (k+t)
  rw [hχ]
  ring
end OMAAux_S_mo_425996

theorem OMA.solution : type_of% @OMA.S_mo_425996.main := by exact @OMAAux_S_mo_425996.main_aux
