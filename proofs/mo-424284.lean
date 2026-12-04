import OMAStatements.S_mo_424284

namespace OMA.P_mo_424284
open OMA.S_mo_424284

theorem solution : ∀ f : ZMod 3 → ℝ,
    (∑ m : ZMod 3, ∑ n : ZMod 3, f m * f (m+n)) =
      (∑ m : ZMod 3, f m)^2 := by
  intro f
  have hinner : ∀ m : ZMod 3, ∑ n : ZMod 3, f m * f (m + n) = f m * ∑ k : ZMod 3, f k := by
    intro m
    rw [← Finset.mul_sum]
    congr 1
    exact Fintype.sum_equiv (Equiv.addLeft m) _ _ (fun _ => rfl)
  simp_rw [hinner, ← Finset.sum_mul, sq]

end OMA.P_mo_424284

theorem OMA.solution : type_of% @OMA.S_mo_424284.main := OMA.P_mo_424284.solution
