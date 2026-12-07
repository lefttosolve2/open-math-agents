import OMAReductions.R_Erdos1110_erdos_1110_R2

/-!
# Proof of `Erdos1110.erdos_1110.R2.H1`

For every admissible coprime pair `(p, q)` with `2 ≤ q < p` and `(p, q) ≠ (3, 2)`,
we exhibit a small nonrepresentable integer: `n = 2` when `3 ≤ q`, and `n = 3` when `q = 2`
(in which case `4 ≤ p`, so the only elements of `Gamma p 2` at most `3` are `1` and `2`,
which cannot both belong to a divisibility antichain since `1 ∣ 2`).
-/

-- Step Erdos1110.erdos_1110.R2.H1: hypothesis H1 of reduction Erdos1110.erdos_1110.R2
-- Credit: @shirasemory

theorem OMA.solution : OMA.R_Erdos1110_erdos_1110_R2.H1 := by
  intro p q hqp hq _hcop hne
  by_cases hq3 : 3 ≤ q
  · refine ⟨2, ?_⟩
    rintro ⟨s, hsG, _hant, hsum⟩
    have hsub : s ⊆ {1} := by
      intro x hx
      have hx_le : x ≤ 2 := by
        have h1 : x ≤ s.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
        omega
      obtain ⟨k, l, rfl⟩ := hsG hx
      have hk0 : k = 0 := by
        by_contra hk
        have hpk : p ≤ p ^ k := Nat.le_self_pow hk p
        have hql : 1 ≤ q ^ l := Nat.one_le_pow l q (by omega)
        have hmul : p * 1 ≤ p ^ k * q ^ l := Nat.mul_le_mul hpk hql
        omega
      have hl0 : l = 0 := by
        by_contra hl
        have hql : q ≤ q ^ l := Nat.le_self_pow hl q
        subst hk0
        simp only [pow_zero, one_mul] at hx_le
        omega
      subst hk0 hl0
      simp
    have hle : s.sum id ≤ ({1} : Finset ℕ).sum id :=
      Finset.sum_le_sum_of_subset hsub
    rw [hsum] at hle
    simp only [Finset.sum_singleton, id_eq] at hle
    omega
  · have hq2 : q = 2 := by omega
    have hp4 : 4 ≤ p := by omega
    subst hq2
    refine ⟨3, ?_⟩
    rintro ⟨s, hsG, hant, hsum⟩
    have hmem : ∀ x ∈ s, x = 1 ∨ x = 2 := by
      intro x hx
      have hx_le : x ≤ 3 := by
        have h1 : x ≤ s.sum id := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
        omega
      obtain ⟨k, l, rfl⟩ := hsG hx
      have hk0 : k = 0 := by
        by_contra hk
        have hpk : p ≤ p ^ k := Nat.le_self_pow hk p
        have hql : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by omega)
        have hmul : p * 1 ≤ p ^ k * 2 ^ l := Nat.mul_le_mul hpk hql
        omega
      subst hk0
      simp only [pow_zero, one_mul] at hx_le ⊢
      have hl2 : l < 2 := by
        by_contra hl
        have h4 : 2 ^ 2 ≤ 2 ^ l := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      interval_cases l
      · left; rfl
      · right; rfl
    by_cases h1 : 1 ∈ s
    · have h2 : 2 ∉ s := by
        intro h2s
        exact hant h1 h2s (by decide) (one_dvd 2)
      have hsub : s ⊆ {1} := by
        intro x hx
        rcases hmem x hx with rfl | rfl
        · simp
        · exact absurd hx h2
      have hle : s.sum id ≤ ({1} : Finset ℕ).sum id :=
        Finset.sum_le_sum_of_subset hsub
      rw [hsum] at hle
      simp only [Finset.sum_singleton, id_eq] at hle
      omega
    · have hsub : s ⊆ {2} := by
        intro x hx
        rcases hmem x hx with rfl | rfl
        · exact absurd hx h1
        · simp
      have hle : s.sum id ≤ ({2} : Finset ℕ).sum id :=
        Finset.sum_le_sum_of_subset hsub
      rw [hsum] at hle
      simp only [Finset.sum_singleton, id_eq] at hle
      omega
