import OMAStatements.S_arxiv_2609_15157

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_15157.main := by
  intro P γ hs hw
  let m := ∑ p ∈ P, (p : ℝ) * γ p ^ 2
  change 0 ≤ (∑ p ∈ P, (p : ℝ) ^ 2 * γ p ^ 2) - m ^ 2 ∧
    ((∑ p ∈ P, (p : ℝ) ^ 2 * γ p ^ 2) - m ^ 2 = 0 ↔ ∃ p, P = {p})
  have hvar : (∑ p ∈ P, (p : ℝ) ^ 2 * γ p ^ 2) - m ^ 2 =
      ∑ p ∈ P, ((p : ℝ) - m) ^ 2 * γ p ^ 2 := by
    simp_rw [show ∀ p : ℕ, ((p : ℝ) - m) ^ 2 * γ p ^ 2 =
      (p : ℝ) ^ 2 * γ p ^ 2 - (2 * m) * ((p : ℝ) * γ p ^ 2) +
        m ^ 2 * γ p ^ 2 by intro p; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw]
    change _ - m ^ 2 = _ - 2 * m * m + m ^ 2 * 1
    ring
  have hnonneg : ∀ p ∈ P, 0 ≤ ((p : ℝ) - m) ^ 2 * γ p ^ 2 :=
    fun p _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  rw [hvar]
  refine ⟨Finset.sum_nonneg hnonneg, ?_⟩
  constructor
  · intro hzero
    have hp_eq (p : ℕ) (hp : p ∈ P) : (p : ℝ) = m := by
      have hz := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero p hp
      have hsq := (mul_eq_zero.mp hz).resolve_right (ne_of_gt (hs p hp).2.2)
      exact sub_eq_zero.mp (by nlinarith)
    have hne : P.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h] at hw
      simp at hw
    obtain ⟨p, hp⟩ := hne
    refine ⟨p, Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr hp)⟩
    intro q hq
    apply Finset.mem_singleton.mpr
    exact_mod_cast (hp_eq q hq).trans (hp_eq p hp).symm
  · rintro ⟨p, rfl⟩
    simp only [Finset.sum_singleton] at hw
    simp [m, hw]
