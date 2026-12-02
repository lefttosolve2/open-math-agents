import OMAStatements.S_mo_299939

namespace OMA.Sol299939

theorem row {n : ℕ} (v : Fin n → ℤ) (h : ∑ j, v j * v j = 1) :
    ∃ j, (v j = 1 ∨ v j = -1) ∧ ∀ j', j' ≠ j → v j' = 0 := by
  classical
  have hex : ∃ j, v j ≠ 0 := by
    by_contra hc
    push_neg at hc
    simp [hc] at h
  obtain ⟨j, hj⟩ := hex
  have hothers : ∀ j', j' ≠ j → v j' = 0 := by
    intro j' hj'
    by_contra hne
    have hsub : ({j, j'} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun x _ _ => mul_self_nonneg (v x))
    rw [Finset.sum_pair (Ne.symm hj'), h] at hle
    have h1 : 0 < v j * v j := mul_self_pos.mpr hj
    have h2 : 0 < v j' * v j' := mul_self_pos.mpr hne
    omega
  refine ⟨j, ?_, hothers⟩
  have hs : ∑ x, v x * v x = v j * v j :=
    Finset.sum_eq_single j (fun b _ hb => by rw [hothers b hb, mul_zero])
      (fun hj' => absurd (Finset.mem_univ j) hj')
  rw [hs] at h
  exact mul_self_eq_one_iff.mp h

end OMA.Sol299939

open OMA.Sol299939 in
theorem OMA.solution : type_of% @OMA.S_mo_299939.main := by
  intro n A
  classical
  constructor
  · intro hA
    have hrow : ∀ i, ∑ j, A i j * A i j = 1 := by
      intro i
      have := congrFun (congrFun hA i) i
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
    have hoff : ∀ i k, i ≠ k → ∑ j, A i j * A k j = 0 := by
      intro i k hik
      have := congrFun (congrFun hA i) k
      simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hik] using this
    choose s hs using fun i => row (A i) (hrow i)
    have hinj : Function.Injective s := by
      intro i k hik
      by_contra hne
      have h := hoff i k hne
      rw [Finset.sum_eq_single (s i) (fun b _ hb => by rw [(hs i).2 b hb, zero_mul])
        (fun h' => absurd (Finset.mem_univ _) h')] at h
      rw [hik] at h
      rcases (hs i).1 with h1 | h1 <;> rcases (hs k).1 with h2 | h2 <;>
        rw [← hik] at h2 <;> simp_all
    refine ⟨Equiv.ofBijective s (Finite.injective_iff_bijective.mp hinj), fun i => A i (s i),
      fun i => (hs i).1, fun i j => ?_⟩
    simp only [Equiv.ofBijective_apply]
    split_ifs with h
    · rw [h]
    · exact (hs i).2 j h
  · rintro ⟨σ, ε, hε, hA⟩
    ext i k
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, hA, Matrix.one_apply]
    simp only [ite_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, if_true]
    by_cases hik : i = k
    · subst hik
      simp only [if_true]
      rcases hε i with h | h <;> rw [h] <;> norm_num
    · rw [if_neg (fun h => hik (σ.injective h).symm), if_neg hik]
