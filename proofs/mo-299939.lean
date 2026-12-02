import OMAStatements.S_mo_299939
import Mathlib

theorem OMA.sq299939 (a : ℤ) (h : a ≠ 0) : 1 ≤ a * a := by
  have h1 := Int.one_le_abs h
  have h2 := abs_mul_abs_self a
  nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_299939.main := by
  intro n A
  constructor
  · intro h
    have hrow : ∀ i, ∑ j, A i j * A i j = 1 := by
      intro i
      have h1 := congrFun (congrFun h i) i
      rw [Matrix.mul_apply] at h1
      simpa [Matrix.transpose_apply] using h1
    have hex : ∀ i, ∃ j0, A i j0 ≠ 0 ∧ ∀ j, j ≠ j0 → A i j = 0 := by
      intro i
      have h1 : ∃ j0, A i j0 ≠ 0 := by
        by_contra hno
        push_neg at hno
        have h2 := hrow i
        simp [hno] at h2
      obtain ⟨j0, hj0⟩ := h1
      refine ⟨j0, hj0, fun j hj => ?_⟩
      have hpair : ∑ x ∈ ({j0, j} : Finset (Fin n)), A i x * A i x ≤ ∑ x, A i x * A i x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun x _ _ => mul_self_nonneg _)
      rw [Finset.sum_pair (Ne.symm hj), hrow i] at hpair
      have ha := OMA.sq299939 _ hj0
      have hb : A i j * A i j ≤ 0 := by linarith
      exact mul_self_eq_zero.1 (le_antisymm hb (mul_self_nonneg _))
    choose σ0 hσne hσz using hex
    have hεsq : ∀ i, A i (σ0 i) = 1 ∨ A i (σ0 i) = -1 := by
      intro i
      have h1 : A i (σ0 i) * A i (σ0 i) ≤ 1 := by
        rw [← hrow i]
        exact Finset.single_le_sum (f := fun x => A i x * A i x)
          (fun x _ => mul_self_nonneg _) (Finset.mem_univ _)
      have h2 := OMA.sq299939 _ (hσne i)
      have h3 : (A i (σ0 i) - 1) * (A i (σ0 i) + 1) = 0 := by nlinarith
      rcases mul_eq_zero.1 h3 with h4 | h4
      · left
        linarith
      · right
        linarith
    have hinj : Function.Injective σ0 := by
      intro i k hik
      by_contra hne
      have h1 := congrFun (congrFun h i) k
      rw [Matrix.mul_apply, Matrix.one_apply_ne hne] at h1
      rw [Finset.sum_eq_single (σ0 i)] at h1
      · rw [Matrix.transpose_apply] at h1
        rcases mul_eq_zero.1 h1 with h2 | h2
        · exact hσne i h2
        · rw [hik] at h2
          exact hσne k h2
      · intro j _ hj
        rw [hσz i j hj, zero_mul]
      · intro hnot
        exact absurd (Finset.mem_univ _) hnot
    refine ⟨Equiv.ofBijective σ0 ⟨hinj, Finite.surjective_of_injective hinj⟩,
      fun i => A i (σ0 i), hεsq, ?_⟩
    intro i j
    show A i j = if j = σ0 i then A i (σ0 i) else 0
    split_ifs with hj
    · rw [hj]
    · exact hσz i j hj
  · rintro ⟨σ, ε, hε, hA⟩
    ext i k
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, hA]
    rw [Finset.sum_eq_single (σ i)]
    · rw [if_pos rfl]
      by_cases hik : i = k
      · rw [hik, if_pos rfl, Matrix.one_apply_eq]
        rcases hε k with h1 | h1 <;> rw [h1] <;> norm_num
      · rw [if_neg (fun h => hik (σ.injective h)), mul_zero, Matrix.one_apply_ne hik]
    · intro j _ hj
      rw [if_neg hj, zero_mul]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
