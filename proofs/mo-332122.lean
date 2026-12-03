import OMAStatements.S_mo_332122

namespace OMA.P_mo_332122

open OMA.S_mo_332122

theorem solution :
    let f := fun (x y : ℝ) => (max (x - y - 1) 0) ^ 2
    (∀ x y, f (x + 1) (y + 1) = f x y) ∧
    (∀ x y, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → f x y = 0) ∧ f 2 0 = 1 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    congr 2
    ring
  · intro x y hx0 hx1 hy0 hy1
    have hle : x - y - 1 ≤ 0 := by linarith
    rw [max_eq_right hle]
    norm_num
  · norm_num

end OMA.P_mo_332122

theorem OMA.solution : type_of% @OMA.S_mo_332122.main := OMA.P_mo_332122.solution
