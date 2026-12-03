import OMAStatements.S_mo_299939
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_299939.main := by
  intro n A
  constructor
  · intro hA
    have hrow : ∀ i, ∑ k, A i k * A i k = 1 := by
      intro i
      have := congrFun (congrFun hA i) i
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    have horth : ∀ i j, i ≠ j → ∑ k, A i k * A j k = 0 := by
      intro i j hij
      have := congrFun (congrFun hA i) j
      simpa [Matrix.mul_apply, Matrix.one_apply, hij] using this
    have hex : ∀ i, ∃ k, A i k ≠ 0 := by
      intro i
      by_contra h
      push_neg at h
      have := hrow i
      simp [h] at this
    choose σ hσ using hex
    have hzero : ∀ i k, k ≠ σ i → A i k = 0 := by
      intro i k hk
      have hsplit := Finset.add_sum_erase Finset.univ (fun k => A i k * A i k) (Finset.mem_univ (σ i))
      rw [hrow i] at hsplit
      have hpos : 1 ≤ A i (σ i) * A i (σ i) := by
        have h1 : 0 < A i (σ i) * A i (σ i) := mul_self_pos.mpr (hσ i)
        have := Int.lt_iff_add_one_le.mp h1
        simpa using this
      have hnonneg : ∀ k' ∈ Finset.univ.erase (σ i), 0 ≤ A i k' * A i k' :=
        fun _ _ => mul_self_nonneg _
      have hrest : ∑ k' ∈ Finset.univ.erase (σ i), A i k' * A i k' = 0 := by
        have := Finset.sum_nonneg hnonneg
        linarith
      have := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hrest k
        (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)
      exact mul_self_eq_zero.mp this
    have hdiag : ∀ i, A i (σ i) * A i (σ i) = 1 := by
      intro i
      have := hrow i
      rw [Finset.sum_eq_single (σ i) (fun k _ hk => by rw [hzero i k hk, mul_zero])
        (fun h => absurd (Finset.mem_univ _) h)] at this
      exact this
    have hinj : Function.Injective σ := by
      intro i j hij
      by_contra hne
      have := horth i j hne
      rw [Finset.sum_eq_single (σ i) (fun k _ hk => by rw [hzero i k hk, zero_mul])
        (fun h => absurd (Finset.mem_univ _) h)] at this
      rcases mul_eq_zero.mp this with h | h
      · exact hσ i h
      · exact hσ j (by rw [← hij]; exact h)
    refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj), fun i => A i (σ i),
      fun i => mul_self_eq_one_iff.mp (hdiag i), fun i j => ?_⟩
    simp only [Equiv.ofBijective_apply]
    split_ifs with h
    · rw [h]
    · exact hzero i j h
  · rintro ⟨σ, ε, hε, hA⟩
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hA, Matrix.one_apply]
    rw [Finset.sum_eq_single (σ i) (fun k _ hk => by simp [hk])
      (fun h => absurd (Finset.mem_univ _) h)]
    by_cases hij : i = j
    · subst hij
      rcases hε i with h | h <;> simp [h]
    · have : σ i ≠ σ j := σ.injective.ne hij
      simp [hij, this]
