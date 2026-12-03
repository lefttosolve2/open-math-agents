import OMAStatements.S_mo_343127

namespace OMA.P_mo_343127
open OMA.S_mo_343127

theorem solution :
    let T : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 := fun v => (v.1 + v.2, v.2)
    (∀ x y, T (x+y) = T x + T y) ∧
    (∀ x, T (T x) = x) ∧
    (∀ x, (T x).2 = x.2) ∧
    (∀ x, x.2 = 0 → T x = x) ∧
    (∀ x, x.2 = 1 → T x ≠ x) := by
  decide

end OMA.P_mo_343127

theorem OMA.solution : type_of% @OMA.S_mo_343127.main := OMA.P_mo_343127.solution
