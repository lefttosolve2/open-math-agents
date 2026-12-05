import OMAStatements.S_mo_96275
open OMA.S_mo_96275
open scoped InnerProductSpace
universe u v
namespace OMAAux_S_mo_96275

theorem main_aux : ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Type v) [AddCommGroup F] [Module ℝ F]
    (A : E →ₗ[ℝ] E) (B : F →ₗ[ℝ] F) (i : F →ₗ[ℝ] E),
  A.IsSymmetric → Function.Injective i → A.comp i = i.comp B →
  ∀ r : ℝ, isEigenvalue B r → (∀ s, isEigenvalue B s → r ≤ s) →
    ((isEigenvalue A r ∧ ∀ s, isEigenvalue A s → r ≤ s) ↔
      ∀ (s : ℝ) (x : E), x ∈ i.rangeᗮ → x ≠ 0 → A x = s • x → r ≤ s)  := by
  intro E _ _ _ F _ _ A B i hA hi hc r hr hmin
  have ci : ∀ y, A (i y) = i (B y) := fun y => LinearMap.congr_fun hc y
  have rA : isEigenvalue A r := by
    obtain ⟨y, hy, e⟩ := hr
    exact ⟨i y, fun h => hy (hi (h.trans (map_zero i).symm)), by rw [ci, e, map_smul]⟩
  constructor
  · rintro ⟨_, h⟩ s x _ hx0 hx
    exact h s ⟨x, hx0, hx⟩
  · intro h
    refine ⟨rA, ?_⟩
    rintro s ⟨x, hx0, hx⟩
    obtain ⟨u, hu, w, hw, rfl⟩ := i.range.exists_add_mem_mem_orthogonal x
    have Au : A u ∈ i.range := by
      obtain ⟨y, rfl⟩ := hu
      exact ⟨B y, (ci y).symm⟩
    have Aw : A w ∈ i.rangeᗮ := by
      intro z hz
      obtain ⟨y, rfl⟩ := hz
      rw [← hA, ci]
      exact hw _ ⟨B y, rfl⟩
    have key : A u - s • u = s • w - A w := by
      rw [map_add, smul_add] at hx
      rw [sub_eq_sub_iff_add_eq_add, hx, add_comm]
    have z : A u - s • u = 0 := by
      have m1 : A u - s • u ∈ i.range := sub_mem Au (Submodule.smul_mem _ _ hu)
      have m2 : A u - s • u ∈ i.rangeᗮ := key ▸ sub_mem (Submodule.smul_mem _ _ hw) Aw
      exact inner_self_eq_zero.mp (m2 _ m1)
    by_cases hw0 : w = 0
    · obtain ⟨y, rfl⟩ := hu
      refine hmin s ⟨y, ?_, ?_⟩
      · intro h0
        apply hx0
        rw [h0, map_zero, zero_add, hw0]
      · apply hi
        rw [← ci, map_smul]
        exact sub_eq_zero.mp z
    · refine h s w hw hw0 ?_
      rw [z] at key
      exact (sub_eq_zero.mp key.symm).symm
end OMAAux_S_mo_96275

theorem OMA.solution : type_of% @OMA.S_mo_96275.main := by exact @OMAAux_S_mo_96275.main_aux
