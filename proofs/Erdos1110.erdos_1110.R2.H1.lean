import OMAReductions.R_Erdos1110_erdos_1110_R2

-- Step Erdos1110.erdos_1110.R2.H1: one nonrepresentable integer for every admissible pair.
-- If q ≥ 3, every element p^k q^l other than 1 is ≥ q ≥ 3, so 2 is not a sum of such elements.
-- If q = 2, then p ≥ 5, the only elements ≤ 3 are 1 and 2, and 1 ∣ 2 forbids using both: 3 fails.

namespace OMA.E1110

lemma gamma_small {p q x : ℕ} (hx : x ∈ Erdos246.Gamma p q) (hq : 2 ≤ q) (hp : q < p) :
    x = 1 ∨ q ≤ x := by
  obtain ⟨k, l, rfl⟩ := hx
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    rcases Nat.eq_zero_or_pos l with hl | hl
    · left
      simp [hl]
    · right
      simp only [pow_zero, one_mul]
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ l := Nat.pow_le_pow_right (by omega) hl
  · right
    have h1 : p ≤ p ^ k := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
    have h2 : 1 ≤ q ^ l := Nat.one_le_pow _ _ (by omega)
    calc q ≤ p := hp.le
      _ ≤ p ^ k := h1
      _ ≤ p ^ k * q ^ l := Nat.le_mul_of_pos_right _ h2

lemma gamma_two {p x : ℕ} (hx : x ∈ Erdos246.Gamma p 2) (hp : 5 ≤ p) (hx3 : x ≤ 3) :
    x = 1 ∨ x = 2 := by
  obtain ⟨k, l, rfl⟩ := hx
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp only [pow_zero, one_mul] at hx3 ⊢
    rcases Nat.lt_or_ge l 2 with hl | hl
    · interval_cases l <;> simp
    · have : 4 ≤ 2 ^ l := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) hl
      omega
  · exfalso
    have h1 : p ≤ p ^ k := by
      calc p = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
    have h2 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    have : p ^ k ≤ p ^ k * 2 ^ l := Nat.le_mul_of_pos_right _ h2
    omega

end OMA.E1110

theorem OMA.solution : OMA.R_Erdos1110_erdos_1110_R2.H1 := by
  unfold OMA.R_Erdos1110_erdos_1110_R2.H1
  intro p q hqp hq hcop hne
  rcases Nat.lt_or_ge q 3 with hq3 | hq3
  · have hq2 : q = 2 := by omega
    subst hq2
    have hp4 : p ≠ 4 := by
      rintro rfl
      exact absurd hcop (by decide)
    have hp3 : p ≠ 3 := fun h => hne ⟨h, rfl⟩
    have hp5 : 5 ≤ p := by omega
    refine ⟨3, ?_⟩
    rintro ⟨s, hsub, hanti, hsum⟩
    have hle : ∀ x ∈ s, x ≤ 3 := fun x hx => by
      have h := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
      rw [hsum] at h
      exact h
    have hmem : ∀ x ∈ s, x = 1 ∨ x = 2 := fun x hx =>
      OMA.E1110.gamma_two (hsub hx) hp5 (hle x hx)
    by_cases h1 : (1 : ℕ) ∈ s
    · have h2 : (2 : ℕ) ∉ s := fun h2 => hanti h1 h2 (by decide) (one_dvd 2)
      have hs : s ⊆ {1} := fun x hx => by
        rcases hmem x hx with rfl | rfl
        · simp
        · exact absurd hx h2
      have h := Finset.sum_le_sum_of_subset (f := id) hs
      rw [Finset.sum_singleton, hsum] at h
      exact absurd h (by decide)
    · have hs : s ⊆ {2} := fun x hx => by
        rcases hmem x hx with rfl | rfl
        · exact absurd hx h1
        · simp
      have h := Finset.sum_le_sum_of_subset (f := id) hs
      rw [Finset.sum_singleton, hsum] at h
      exact absurd h (by decide)
  · refine ⟨2, ?_⟩
    rintro ⟨s, hsub, -, hsum⟩
    have hs : s ⊆ {1} := fun x hx => by
      have hx2 : x ≤ 2 := by
        have h := Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
        rw [hsum] at h
        exact h
      rcases OMA.E1110.gamma_small (hsub hx) (by omega) hqp with h | h
      · simp [h]
      · omega
    have h := Finset.sum_le_sum_of_subset (f := id) hs
    rw [Finset.sum_singleton, hsum] at h
    exact absurd h (by decide)
