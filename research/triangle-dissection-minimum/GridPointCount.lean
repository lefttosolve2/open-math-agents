import Mathlib

namespace TriLower

/-- The positive interior lattice points of an equilateral triangular grid.
On the line x+y=s+1 the coordinate x ranges from 1 through s. -/
theorem gridPoint_count (m : ℕ) :
    Fintype.card {q : Fin m × Fin m // 0 < q.1.val ∧ 0 < q.2.val ∧ q.1.val + q.2.val < m} =
      (m-1)*(m-2)/2 := by
  let e : {q : Fin m × Fin m // 0 < q.1.val ∧ 0 < q.2.val ∧ q.1.val + q.2.val < m} ≃
      (s : Fin (m-1)) × Fin s.val :=
    { toFun := fun ⟨⟨x,y⟩,h⟩ =>
        ⟨⟨x.val+y.val-1,by dsimp at h; omega⟩,⟨x.val-1,by dsimp at h ⊢; omega⟩⟩
      invFun := fun ⟨s,t⟩ =>
        ⟨(⟨t.val+1,by omega⟩,⟨s.val-t.val,by omega⟩),by dsimp; omega⟩
      left_inv := by
        rintro ⟨⟨x,y⟩,h⟩
        apply Subtype.ext
        have hx : 0 < x.val := h.1
        have hy : 0 < y.val := h.2.1
        apply Prod.ext <;> apply Fin.ext <;> dsimp <;> omega
      right_inv := by
        rintro ⟨s,t⟩
        apply Sigma.ext
        · apply Fin.ext
          dsimp
          omega
        · apply (Fin.heq_ext_iff (by dsimp; omega)).mpr
          dsimp }
  rw [Fintype.card_congr e,Fintype.card_sigma]
  simp only [Fintype.card_fin]
  simpa [Nat.sub_sub] using (Fin.sum_univ_eq_sum_range (fun x : ℕ => x) (m-1)).trans (Finset.sum_range_id (m-1))

end TriLower
#print axioms TriLower.gridPoint_count
