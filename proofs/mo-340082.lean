import OMAStatements.S_mo_340082

theorem OMA.solution : type_of% @OMA.S_mo_340082.main := by
  intro m n p hm hn hne hp
  have hp_pos : 0 < p := lt_of_lt_of_le (lt_of_lt_of_le hm (le_max_left m n)) hp
  have hmin_lt : min m n < p := by
    have : min m n < max m n := by
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left h.le, max_eq_right h.le]; exact h
      · rw [min_eq_right h.le, max_eq_left h.le]; exact h
    exact lt_of_lt_of_le this hp
  by_cases hodd : p % 2 = 1
  · -- Odd p: fill i j = (i + j) % p
    let fill : Fin m → Fin n → Fin p := fun i j => ⟨(i.1 + j.1) % p, Nat.mod_lt _ hp_pos⟩
    refine ⟨fill, ?_, ?_, ?_⟩
    · intro i j₁ j₂ h
      have hv : (i.1 + j₁.1) % p = (i.1 + j₂.1) % p := congrArg Fin.val h
      have hj₁ : j₁.1 < p := lt_of_lt_of_le j₁.2 (le_trans (le_max_right m n) hp)
      have hj₂ : j₂.1 < p := lt_of_lt_of_le j₂.2 (le_trans (le_max_right m n) hp)
      ext
      have hmod : (j₁.1 : ℤ) ≡ (j₂.1 : ℤ) [ZMOD (p : ℤ)] := by
        have h1 : ((i.1 + j₁.1 : ℕ) : ℤ) ≡ ((i.1 + j₂.1 : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
          exact_mod_cast hv
        have h2 : (i.1 : ℤ) + (j₁.1 : ℤ) ≡ (i.1 : ℤ) + (j₂.1 : ℤ) [ZMOD (p : ℤ)] := by
          simpa [Nat.cast_add] using h1
        exact Int.ModEq.add_left_cancel' (i.1 : ℤ) h2
      have hnat : j₁.1 % p = j₂.1 % p := by exact_mod_cast hmod
      rwa [Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hnat
    · intro j i₁ i₂ h
      have hv : (i₁.1 + j.1) % p = (i₂.1 + j.1) % p := congrArg Fin.val h
      have hi₁ : i₁.1 < p := lt_of_lt_of_le i₁.2 (le_trans (le_max_left m n) hp)
      have hi₂ : i₂.1 < p := lt_of_lt_of_le i₂.2 (le_trans (le_max_left m n) hp)
      ext
      have hmod : (i₁.1 : ℤ) ≡ (i₂.1 : ℤ) [ZMOD (p : ℤ)] := by
        have h1 : ((i₁.1 + j.1 : ℕ) : ℤ) ≡ ((i₂.1 + j.1 : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
          exact_mod_cast hv
        have h2 : (i₁.1 : ℤ) + (j.1 : ℤ) ≡ (i₂.1 : ℤ) + (j.1 : ℤ) [ZMOD (p : ℤ)] := by
          simpa [Nat.cast_add] using h1
        exact Int.ModEq.add_right_cancel' (j.1 : ℤ) h2
      have hnat : i₁.1 % p = i₂.1 % p := by exact_mod_cast hmod
      rwa [Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂] at hnat
    · intro k₁ k₂ h
      have hv : (k₁.1 + k₁.1) % p = (k₂.1 + k₂.1) % p := congrArg Fin.val h
      have hk₁ : k₁.1 < p := lt_trans k₁.2 hmin_lt
      have hk₂ : k₂.1 < p := lt_trans k₂.2 hmin_lt
      ext
      have h1 : 2 * k₁.1 % p = 2 * k₂.1 % p := by simpa [two_mul] using hv
      -- Since p is odd, 2 is coprime to p
      have hcop : Nat.Coprime 2 p := by
        rw [Nat.coprime_two_left]
        exact Nat.odd_iff.mpr hodd
      have hmod : k₁.1 ≡ k₂.1 [MOD p] := Nat.ModEq.cancel_left_of_coprime hcop.symm h1
      rwa [Nat.ModEq, Nat.mod_eq_of_lt hk₁, Nat.mod_eq_of_lt hk₂] at hmod
  · -- Even p = 2 * q: use bijection σ on Fin p with σ(k) = k for k < q, k + 1 for q ≤ k < p - 1, q for k = p - 1
    let q := p / 2
    have hp2 : p = 2 * q := by omega
    let σ : ℕ → ℕ := fun k =>
      if k < q then k else if k + 1 < p then k + 1 else q
    have hσ_lt : ∀ k < p, σ k < p := by
      intro k hk
      dsimp only [σ]
      split_ifs <;> omega
    have hσ_inj : ∀ a < p, ∀ b < p, σ a = σ b → a = b := by
      intro a ha b hb h
      dsimp only [σ] at h
      split_ifs at h <;> omega
    let fill : Fin m → Fin n → Fin p := fun i j => ⟨(σ i.1 + j.1) % p, Nat.mod_lt _ hp_pos⟩
    refine ⟨fill, ?_, ?_, ?_⟩
    · intro i j₁ j₂ h
      have hv : (σ i.1 + j₁.1) % p = (σ i.1 + j₂.1) % p := congrArg Fin.val h
      have hj₁ : j₁.1 < p := lt_of_lt_of_le j₁.2 (le_trans (le_max_right m n) hp)
      have hj₂ : j₂.1 < p := lt_of_lt_of_le j₂.2 (le_trans (le_max_right m n) hp)
      ext
      have hmod : (j₁.1 : ℤ) ≡ (j₂.1 : ℤ) [ZMOD (p : ℤ)] := by
        have h1 : ((σ i.1 + j₁.1 : ℕ) : ℤ) ≡ ((σ i.1 + j₂.1 : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
          exact_mod_cast hv
        have h2 : (σ i.1 : ℤ) + (j₁.1 : ℤ) ≡ (σ i.1 : ℤ) + (j₂.1 : ℤ) [ZMOD (p : ℤ)] := by
          simpa [Nat.cast_add] using h1
        exact Int.ModEq.add_left_cancel' (σ i.1 : ℤ) h2
      have hnat : j₁.1 % p = j₂.1 % p := by exact_mod_cast hmod
      rwa [Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hnat
    · intro j i₁ i₂ h
      have hv : (σ i₁.1 + j.1) % p = (σ i₂.1 + j.1) % p := congrArg Fin.val h
      have hi₁ : i₁.1 < p := lt_of_lt_of_le i₁.2 (le_trans (le_max_left m n) hp)
      have hi₂ : i₂.1 < p := lt_of_lt_of_le i₂.2 (le_trans (le_max_left m n) hp)
      have hσ1 : σ i₁.1 < p := hσ_lt i₁.1 hi₁
      have hσ2 : σ i₂.1 < p := hσ_lt i₂.1 hi₂
      ext
      have hmod : (σ i₁.1 : ℤ) ≡ (σ i₂.1 : ℤ) [ZMOD (p : ℤ)] := by
        have h1 : ((σ i₁.1 + j.1 : ℕ) : ℤ) ≡ ((σ i₂.1 + j.1 : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
          exact_mod_cast hv
        have h2 : (σ i₁.1 : ℤ) + (j.1 : ℤ) ≡ (σ i₂.1 : ℤ) + (j.1 : ℤ) [ZMOD (p : ℤ)] := by
          simpa [Nat.cast_add] using h1
        exact Int.ModEq.add_right_cancel' (j.1 : ℤ) h2
      have hnat : σ i₁.1 % p = σ i₂.1 % p := by exact_mod_cast hmod
      rw [Nat.mod_eq_of_lt hσ1, Nat.mod_eq_of_lt hσ2] at hnat
      exact hσ_inj i₁.1 hi₁ i₂.1 hi₂ hnat
    · intro k₁ k₂ h
      have hv : (σ k₁.1 + k₁.1) % p = (σ k₂.1 + k₂.1) % p := congrArg Fin.val h
      have hk₁ : k₁.1 + 1 < p := by have := k₁.2; omega
      have hk₂ : k₂.1 + 1 < p := by have := k₂.2; omega
      have hval : ∀ k : ℕ, k + 1 < p →
          (σ k + k) % p = if k < q then 2 * k else 2 * k + 1 - p := by
        intro k hk
        dsimp only [σ]
        by_cases hkq : k < q
        · rw [if_pos hkq, if_pos hkq]
          rw [show k + k = 2 * k by omega, Nat.mod_eq_of_lt (by omega)]
        · rw [if_neg hkq, if_pos hk, if_neg hkq]
          have hsub : k + 1 + k = p + (2 * k + 1 - p) := by omega
          rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hval k₁.1 hk₁, hval k₂.1 hk₂] at hv
      ext
      split_ifs at hv <;> omega
