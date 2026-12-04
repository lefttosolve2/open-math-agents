import OMAStatements.S_mo_299939
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_299939.main := by
  intro n A
  constructor
  · intro h
    have hent : ∀ i k, ∑ j, A i j * A k j = if i = k then 1 else 0 := by
      intro i k
      have := congrFun (congrFun h i) k
      simpa [Matrix.mul_apply, Matrix.one_apply] using this
    have hrow : ∀ i, ∃ j, (A i j = 1 ∨ A i j = -1) ∧ ∀ j', j' ≠ j → A i j' = 0 := by
      intro i
      have hs : ∑ j, A i j * A i j = 1 := by simpa using hent i i
      have hne : ∃ j, A i j ≠ 0 := by
        by_contra hall
        push Not at hall
        simp [hall] at hs
      obtain ⟨j, hj⟩ := hne
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hs
      have hsq : 1 ≤ A i j * A i j := by nlinarith [mul_self_pos.mpr hj]
      have hrest : 0 ≤ ∑ x ∈ Finset.univ.erase j, A i x * A i x :=
        Finset.sum_nonneg (fun x _ => mul_self_nonneg _)
      have hjj : A i j * A i j = 1 := by linarith
      have hrest0 : ∑ x ∈ Finset.univ.erase j, A i x * A i x = 0 := by linarith
      refine ⟨j, Int.eq_one_or_neg_one_of_mul_eq_one hjj, ?_⟩
      intro j' hj'
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => mul_self_nonneg (A i x))).mp hrest0 j'
        (Finset.mem_erase.mpr ⟨hj', Finset.mem_univ _⟩)
      exact mul_self_eq_zero.mp this
    choose σ hσ using hrow
    have hinj : Function.Injective σ := by
      intro i k hik
      by_contra hne
      have h0 := hent i k
      rw [if_neg hne] at h0
      rw [Finset.sum_eq_single (σ i)] at h0
      · rw [hik] at h0
        rcases (hσ i).1 with h1 | h1 <;> rcases (hσ k).1 with h2 | h2 <;>
          · rw [← hik] at h2; simp_all
      · intro b _ hb
        rw [(hσ i).2 b hb, zero_mul]
      · simp
    refine ⟨Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj), fun i => A i (σ i),
      fun i => (hσ i).1, ?_⟩
    intro i j
    simp only [Equiv.ofBijective_apply]
    split_ifs with hj
    · rw [hj]
    · exact (hσ i).2 j hj
  · rintro ⟨σ, ε, hε, hA⟩
    ext i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, hA]
    rw [Finset.sum_eq_single (σ i)]
    · simp only [if_pos rfl]
      by_cases hik : i = k
      · subst hik
        rcases hε i with h | h <;> simp [h]
      · have : σ i ≠ σ k := fun e => hik (σ.injective e)
        simp [this, hik]
    · intro b _ hb
      simp [hb]
    · simp
