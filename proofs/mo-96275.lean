import OMAStatements.S_mo_96275

open OMA.S_mo_96275

namespace OMA.P_mo_96275
end OMA.P_mo_96275

theorem OMA.solution : type_of% @OMA.S_mo_96275.main := by
  intro E _ _ _ F _ _ A B i hA hi hAB r hr hmin
  have hAi : ∀ y, A (i y) = i (B y) := fun y => LinearMap.congr_fun hAB y
  constructor
  · rintro ⟨-, h⟩ s x - hx hAx
    exact h s ⟨x, hx, hAx⟩
  · intro h
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hy, hBy⟩ := hr
      refine ⟨i y, fun h0 => hy (hi (by rw [h0, map_zero])), ?_⟩
      rw [hAi, hBy, map_smul]
    · rintro s ⟨x, hx, hAx⟩
      obtain ⟨x1, hx1, x2, hx2, rfl⟩ :=
        Submodule.exists_add_mem_mem_orthogonal (K := LinearMap.range i) x
      have ha : A x1 - s • x1 ∈ LinearMap.range i := by
        obtain ⟨y, rfl⟩ := hx1
        exact ⟨B y - s • y, by rw [map_sub, map_smul, hAi]⟩
      have hb : A x2 - s • x2 ∈ (LinearMap.range i)ᗮ := by
        refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ hx2)
        rw [Submodule.mem_orthogonal]
        rintro u ⟨y, rfl⟩
        rw [← hA (i y) x2, hAi]
        exact Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self i _) hx2
      have hsum : (A x1 - s • x1) + (A x2 - s • x2) = 0 := by
        rw [map_add, smul_add] at hAx
        rw [← sub_eq_zero] at hAx
        rw [← hAx]; abel
      have ha0 : A x1 - s • x1 = 0 := by
        have h1 : A x1 - s • x1 = -(A x2 - s • x2) := eq_neg_of_add_eq_zero_left hsum
        have h2 : inner ℝ (A x1 - s • x1) (A x1 - s • x1) = 0 := by
          have h3 : inner ℝ (A x1 - s • x1) (-(A x2 - s • x2)) = 0 := by
            rw [inner_neg_right, Submodule.inner_right_of_mem_orthogonal ha hb, neg_zero]
          rwa [← h1] at h3
        exact inner_self_eq_zero.mp h2
      by_cases hx2z : x2 = 0
      · subst hx2z
        obtain ⟨y, rfl⟩ := hx1
        apply hmin
        refine ⟨y, ?_, ?_⟩
        · rintro rfl
          simp at hx
        · apply hi
          rw [map_smul, ← hAi]
          exact sub_eq_zero.mp ha0
      · have hb0 : A x2 - s • x2 = 0 := by
          rw [ha0, zero_add] at hsum; exact hsum
        exact h s x2 hx2 hx2z (sub_eq_zero.mp hb0)
