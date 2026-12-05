import OMAStatements.S_mo_321864
open OMA.S_mo_321864
namespace OMAAux_S_mo_321864
-- qualify: trans
theorem main_aux :
  Function.Injective OMA.S_mo_321864.trans ∧
  (∀ x y : F, OMA.S_mo_321864.trans (2*x-y) = OMA.S_mo_321864.trans x * OMA.S_mo_321864.trans y * (OMA.S_mo_321864.trans x)⁻¹) ∧
  orderOf action = 3  := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    revert a b
    unfold OMA.S_mo_321864.trans
    decide
  · unfold OMA.S_mo_321864.trans
    decide
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    apply orderOf_eq_prime
    · apply Equiv.ext
      intro z
      revert z
      unfold action
      decide
    · intro h
      have h' := Equiv.congr_fun h (0, 1)
      revert h'
      unfold action
      decide +revert
end OMAAux_S_mo_321864

theorem OMA.solution : type_of% @OMA.S_mo_321864.main := by exact @OMAAux_S_mo_321864.main_aux
