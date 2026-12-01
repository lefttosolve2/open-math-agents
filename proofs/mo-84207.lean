import OMAStatements.S_mo_84207

theorem OMA.solution : type_of% @OMA.S_mo_84207.main := by
  classical
  intro n S hS hcard
  by_contra h
  have anti : ∀ a ∈ S, ∀ b ∈ S, a ∣ b → a = b := by
    intro a ha b hb hab
    by_contra hne
    exact h ⟨a, ha, b, hb, hne, hab⟩
  have decomp : ∀ a : ℕ, ∃ k m : ℕ, (a ≠ 0 → Odd m) ∧ a = 2 ^ k * m := by
    intro a
    by_cases ha : a = 0
    · subst a
      exact ⟨0, 0, by simp⟩
    · obtain ⟨k, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd ha
      exact ⟨k, m, fun _ => hm, he⟩
  choose k m hm he using decomp
  have pos : ∀ a ∈ S, 0 < a := by
    intro a ha
    have hh := Finset.mem_Icc.mp (hS ha)
    omega
  have bound : ∀ a ∈ S, m a ≤ n := by
    intro a ha
    have hd : m a ∣ a := by
      refine ⟨2 ^ k a, ?_⟩
      exact (he a).trans (Nat.mul_comm _ _)
    have hh := Nat.le_of_dvd (pos a ha) hd
    have hi := Finset.mem_Icc.mp (hS ha)
    omega
  have hc : S.card ≤ (Finset.range ((n + 1) / 2)).card := by
    apply Finset.card_le_card_of_injOn (fun a => m a / 2)
    · intro a ha
      apply Finset.mem_range.mpr
      obtain ⟨t, ht⟩ := hm a (by have hh := pos a ha; omega)
      have hb := bound a ha
      have hq : m a / 2 = t := by omega
      change m a / 2 < (n + 1) / 2
      rw [hq]
      omega
    · intro a ha b hb hab
      change m a / 2 = m b / 2 at hab
      have hma := hm a (by have hh := pos a ha; omega)
      have hmb := hm b (by have hh := pos b hb; omega)
      obtain ⟨u, hu⟩ := hma
      obtain ⟨v, hv⟩ := hmb
      have hqa : m a / 2 = u := by omega
      have hqb : m b / 2 = v := by omega
      have huv : u = v := by omega
      have heq : m a = m b := by omega
      rcases le_total (k a) (k b) with hk | hk
      · apply anti a ha b hb
        rw [he a, he b]
        simpa [heq] using (mul_dvd_mul_right (pow_dvd_pow (2 : ℕ) hk) (m b))
      · symm
        apply anti b hb a ha
        rw [he a, he b]
        simpa [heq] using (mul_dvd_mul_right (pow_dvd_pow (2 : ℕ) hk) (m b))
  rw [Finset.card_range] at hc
  omega
