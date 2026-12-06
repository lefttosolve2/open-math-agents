import FormalConjectures.ErdosProblems.«292»

/-! Replace `1 / m` in the representation for `m` by `m⁻¹` times the representation for `n`. -/

open Finset in
theorem OMA.solution : type_of% @Erdos292.erdos_292.variants.mul := by
  rintro m ⟨S, s, a, h⟩ n ⟨T, t, b, k⟩
  have p := (mem_Icc.1 (s a)).1
  have l {c} (d : c ∈ T) := Nat.le_mul_of_pos_right m (mem_Icc.1 (t d)).1
  refine ⟨S.erase m ∪ T.image (m * ·), union_subset ((erase_subset m S).trans (s.trans (Icc_subset_Icc_right (l b))))
    (image_subset_iff.2 fun c d => mem_Icc.2 ⟨p.trans (l d), Nat.mul_le_mul_left m (mem_Icc.1 (t d)).2⟩),
    by simp; exact .inr ⟨n, b, .inl rfl⟩, ?_⟩
  rw [sum_union (disjoint_right.2 <| forall_mem_image.2 fun c d e =>
      (mem_erase.1 e).1 ((mem_Icc.1 (s (mem_erase.1 e).2)).2.antisymm (l d))),
    sum_erase_eq_sub a, sum_image fun _ _ _ _ => mul_left_cancel₀ (by omega)]
  simp_all [one_div, ← sum_mul]
