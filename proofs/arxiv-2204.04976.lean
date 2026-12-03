import OMAStatements.S_arxiv_2204_04976

private theorem odd_of_coprime_even {m a : ℕ} (h : Nat.Coprime m a) (hm : m % 2 = 0) :
    a % 2 = 1 := by
  by_contra hodd
  have hd : 2 ∣ Nat.gcd m a :=
    Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hm) (Nat.dvd_of_mod_eq_zero (by omega))
  change Nat.gcd m a = 1 at h
  rw [h] at hd
  omega

private theorem cast_mod_two (n : ℕ) : (n : ZMod 2) = (n % 2 : ℕ) :=
  (ZMod.natCast_mod n 2).symm

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_04976.main := by
  intro c m₁ m₂ a₁ a₂ hc h₁ h₂ cp₁ cp₂ hle heq
  have hs₁ (h : m₁ = 1) : a₁ = 1 := by
    rcases h₁ with h₁ | h₁
    · exact h₁.2
    · omega
  have hs₂ (h : m₂ = 1) : a₂ = 1 := by
    rcases h₂ with h₂ | h₂
    · exact h₂.2
    · omega
  have hb₁ (h : 1 < m₁) : 1 ≤ a₁ ∧ a₁ < m₁ := by
    rcases h₁ with h₁ | h₁
    · omega
    · exact h₁.2
  have hb₂ (h : 1 < m₂) : 1 ≤ a₂ ∧ a₂ < m₂ := by
    rcases h₂ with h₂ | h₂
    · omega
    · exact h₂.2
  have hpar : m₁ % 2 = m₂ % 2 := by
    have hz : (c : ZMod 2) * m₁ * m₂ - m₁ * a₂ - m₂ * a₁ = 0 := by
      have h := congrArg (fun x : ℤ => (x : ZMod 2)) heq
      simpa only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat,
        show (2 : ZMod 2) = 0 by decide] using h
    by_contra hne
    rcases (show (m₁ % 2 = 0 ∧ m₂ % 2 = 1) ∨ (m₁ % 2 = 1 ∧ m₂ % 2 = 0) by omega) with
      ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have ha₁ := odd_of_coprime_even cp₁ h₁
      simp [cast_mod_two m₁, cast_mod_two m₂, cast_mod_two a₁, h₁, h₂, ha₁] at hz
    · have ha₂ := odd_of_coprime_even cp₂ h₂
      simp [cast_mod_two m₁, cast_mod_two m₂, cast_mod_two a₂, h₁, h₂, ha₂] at hz
  refine ⟨⟨(m₁ + m₂) / 2, by omega⟩, ?_, ?_, ?_⟩
  · intro hm₁ hm₂
    simp [hm₁, hm₂, hs₁ hm₁, hs₂ hm₂] at heq
    omega
  · intro hm₁ hm₂
    have e : (c : ℤ) * m₂ - a₂ - m₂ = 2 := by
      simpa [hm₁, hs₁ hm₁] using heq
    obtain ⟨ha₂lo, ha₂hi⟩ := hb₂ hm₂
    have hc₂ : c = 2 := by
      by_contra hne
      rcases (show c = 1 ∨ 3 ≤ c by omega) with h | h
      · simp [h] at e
        omega
      · have hb : (3 : ℤ) * m₂ ≤ c * m₂ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Int.natCast_nonneg _)
        omega
    have ha₂ : a₂ + 2 = m₂ := by
      simp [hc₂] at e
      omega
    refine ⟨hc₂, (m₂ - 1) / 2, ?_, ?_, ?_⟩ <;> omega
  · intro hm₁
    have hm₂ : 1 < m₂ := lt_of_lt_of_le hm₁ hle
    obtain ⟨_, ha₁⟩ := hb₁ hm₁
    obtain ⟨_, ha₂⟩ := hb₂ hm₂
    by_contra hne
    have hh : (2 : ℤ) ≤ c := by omega
    have hprod : (2 : ℤ) * m₁ * m₂ ≤ c * m₁ * m₂ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (Int.natCast_nonneg _))
        (Int.natCast_nonneg _)
    have hd₁ : (1 : ℤ) ≤ m₁ - a₁ := by omega
    have hd₂ : (1 : ℤ) ≤ m₂ - a₂ := by omega
    have hp₁ : (m₂ : ℤ) * 1 ≤ m₂ * (m₁ - a₁) :=
      mul_le_mul_of_nonneg_left hd₁ (Int.natCast_nonneg _)
    have hp₂ : (m₁ : ℤ) * 1 ≤ m₁ * (m₂ - a₂) :=
      mul_le_mul_of_nonneg_left hd₂ (Int.natCast_nonneg _)
    have hl₁ : (2 : ℤ) ≤ m₁ := by omega
    have hl₂ : (2 : ℤ) ≤ m₂ := by omega
    nlinarith only [heq, hprod, hp₁, hp₂, hl₁, hl₂]
