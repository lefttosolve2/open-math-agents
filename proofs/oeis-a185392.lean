import OMAStatements.S_oeis_a185392

open OMA.S_oeis_a185392

namespace OMA.P_oeis_a185392

lemma sin_ne (m : ℕ) (hm : 0 < m) : Real.sin m ≠ 0 := by
  intro h
  rw [Real.sin_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  have hk0 : k ≠ 0 := by
    rintro rfl
    have : (0 : ℝ) < m := by exact_mod_cast hm
    simp at hk
    linarith
  have hirr := irrational_pi.intCast_mul hk0
  rw [hk] at hirr
  exact Nat.not_irrational m hirr

lemma cos_ne (m : ℕ) : Real.cos m ≠ 0 := by
  intro h
  rw [Real.cos_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  have hk0 : (2 * k + 1 : ℤ) ≠ 0 := by omega
  have hirr := irrational_pi.intCast_mul hk0
  have : (((2 * k + 1 : ℤ)) : ℝ) * Real.pi = ((2 * m : ℕ) : ℝ) := by
    push_cast
    linarith
  rw [this] at hirr
  exact Nat.not_irrational _ hirr

end OMA.P_oeis_a185392

open OMA.P_oeis_a185392 in
theorem OMA.solution : type_of% @OMA.S_oeis_a185392.main := by
  intro n hn
  have hcos1 : ∀ j : ℕ, 0 < j → |Real.cos j| < 1 := by
    intro j hj
    have h1 := sin_ne j hj
    have h2 := Real.sin_sq_add_cos_sq (j : ℝ)
    have h3 : 0 < Real.sin j ^ 2 := by positivity
    have h4 : |Real.cos j| ^ 2 < 1 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg (Real.cos j)]
  have hcpos : ∀ j : ℕ, 0 < |Real.cos j| := fun j => abs_pos.mpr (cos_ne j)
  have hspos : 0 < |Real.sin n| := abs_pos.mpr (sin_ne n hn)
  have hsle : |Real.sin n| ≤ 1 := Real.abs_sin_le_one _
  have hne : |Real.cos n| ≠ |Real.sin n| := by
    intro h
    have h1 : Real.cos n ^ 2 = Real.sin n ^ 2 := by rw [← sq_abs, h, sq_abs]
    have h2 := Real.sin_sq_add_cos_sq (n : ℝ)
    have h3 := Real.cos_two_mul (n : ℝ)
    apply cos_ne (2 * n)
    push_cast
    rw [h3]
    linarith
  have P1 : ∀ j : ℕ, 0 < j → (f j < g n ↔ j < n ∨ (j = n ∧ |Real.cos n| < |Real.sin n|)) := by
    intro j hj
    unfold f g
    rcases lt_trichotomy j n with h | h | h
    · have hr : (j : ℝ) + 1 ≤ n := by exact_mod_cast h
      have := hcos1 j hj
      constructor
      · intro _; left; exact h
      · intro _; linarith
    · subst h
      simp
    · have hr : (n : ℝ) + 1 ≤ j := by exact_mod_cast h
      have := abs_nonneg (Real.cos j)
      constructor
      · intro h'; linarith
      · rintro (h' | ⟨h', _⟩) <;> omega
  have P2 : ∀ k : ℕ, 0 < k → (g k < g n ↔ k < n) := by
    intro k hk
    unfold g
    rcases lt_trichotomy k n with h | h | h
    · have hr : (k : ℝ) + 1 ≤ n := by exact_mod_cast h
      have := Real.abs_sin_le_one (k : ℝ)
      constructor
      · intro _; exact h
      · intro _; linarith
    · subst h
      simp
    · have hr : (n : ℝ) + 1 ≤ k := by exact_mod_cast h
      have := abs_nonneg (Real.sin k)
      constructor
      · intro h'; linarith
      · intro h'; omega
  have P3 : ∀ j : ℕ, 0 < j → f j ≠ g n := by
    intro j hj
    rcases lt_trichotomy j n with h | h | h
    · exact ne_of_lt ((P1 j hj).2 (Or.inl h))
    · subst h
      unfold f g
      intro h'
      apply hne
      linarith
    · have hr : (n : ℝ) + 1 ≤ j := by exact_mod_cast h
      have := hcpos j
      unfold f g
      intro h'
      linarith
  refine ⟨P1, P2, P3, ?_⟩
  have E2 : (Finset.Icc 1 n).filter (fun k => g k < g n) = Finset.Ico 1 n := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩
      exact ⟨h1, (P2 k (by omega)).1 h3⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, by omega⟩, (P2 k (by omega)).2 h2⟩
  rw [E2, Nat.card_Ico]
  by_cases hc : |Real.cos n| < |Real.sin n|
  · have E1 : (Finset.Icc 1 n).filter (fun j => f j < g n) = Finset.Icc 1 n := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨h, _⟩; exact h
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, h2⟩, (P1 j (by omega)).2 ?_⟩
        rcases Nat.lt_or_ge j n with h | h
        · left; exact h
        · right; exact ⟨by omega, hc⟩
    rw [E1, Nat.card_Icc, if_pos hc]
    omega
  · have E1 : (Finset.Icc 1 n).filter (fun j => f j < g n) = Finset.Ico 1 n := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩
        rcases (P1 j (by omega)).1 h3 with h | ⟨_, h⟩
        · exact ⟨h1, h⟩
        · exact absurd h hc
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, by omega⟩, (P1 j (by omega)).2 (Or.inl h2)⟩
    rw [E1, Nat.card_Ico, if_neg hc]
    omega
