import OMAStatements.S_mo_212623
open OMA.S_mo_212623
namespace OMAAux_S_mo_212623

theorem main_aux :
    ([100,400,450,150] : List ℕ).sum = 1100 ∧
    ([100,40,400] : List ℕ).sum = 540 ∧
    (([100,400,450,150,100,40,400,170] : List ℕ) : Multiset ℕ) =
      (([40,170,100,450,100,150,400,400] : List ℕ) : Multiset ℕ) ∧
    (∀ x ∈ ([40,170,100,450] : List ℕ), x ≤ 450) ∧
    (∀ x ∈ ([100,150,400,400] : List ℕ), x ≤ 400) ∧
    450 ∈ ([40,170,100,450] : List ℕ) ∧
    400 ∈ ([100,150,400,400] : List ℕ) ∧
    450 + 400 = (850 : ℕ)  := by
  decide
end OMAAux_S_mo_212623

theorem OMA.solution : type_of% @OMA.S_mo_212623.main := by exact @OMAAux_S_mo_212623.main_aux
