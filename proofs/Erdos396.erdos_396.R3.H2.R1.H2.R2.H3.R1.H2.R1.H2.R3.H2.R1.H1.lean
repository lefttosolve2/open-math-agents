import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R3_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R1.H2.R3.H2.R1
-- Credit: @brunopjacob

/-! A counting argument. Call `t < T` bad when `D * (b + t)` is `i + 1` modulo `p` for some
`p ∈ S` and `i ≤ k`. For a fixed pair `(p, i)` at most one `t < T` is bad: two of them would give
`p ∣ D * (t₂ - t₁)`, hence `p ∣ t₂ - t₁` because `p` is a prime not dividing `D`, although
`0 < t₂ - t₁ < T ≤ p`. So if every `t < T` were bad, choosing a pair for each `t` would inject
the `T` values of `t` into the `S.card * (k + 1)` pairs, contradicting `S.card * (k + 1) < T`. -/

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R3_H2_R1.H1 := by
  intro k T D b S hS hcard
  by_contra hcon
  push_neg at hcon
  -- every t < T is bad: choose a witness pair
  have hbad : ∀ t : ℕ, t < T → ∃ pi : ℕ × ℕ, pi ∈ S ×ˢ Finset.range (k + 1) ∧
      D * (b + t) ≡ pi.2 + 1 [MOD pi.1] := by
    intro t ht
    obtain ⟨p, hp, i, hi, hmod⟩ := hcon t ht
    exact ⟨(p, i), Finset.mem_product.mpr ⟨hp, Finset.mem_range.mpr (by omega)⟩, hmod⟩
  choose! g hg using hbad
  have hinj : Set.InjOn g (Finset.range T : Set ℕ) := by
    -- it is enough to treat t₁ ≤ t₂
    have aux : ∀ t₁ t₂ : ℕ, t₁ ≤ t₂ → t₂ < T → g t₁ = g t₂ → t₁ = t₂ := by
      intro t₁ t₂ hle ht₂ heq
      have ht₁ : t₁ < T := lt_of_le_of_lt hle ht₂
      obtain ⟨hm₁, hc₁⟩ := hg t₁ ht₁
      obtain ⟨hm₂, hc₂⟩ := hg t₂ ht₂
      rw [heq] at hc₁
      have hp := hS (g t₂).1 (Finset.mem_product.mp hm₂).1
      have hmod : D * (b + t₁) ≡ D * (b + t₂) [MOD (g t₂).1] := hc₁.trans hc₂.symm
      have hdvd : (g t₂).1 ∣ D * (b + t₂) - D * (b + t₁) :=
        (Nat.modEq_iff_dvd' (Nat.mul_le_mul_left D (by omega))).mp hmod
      have hsub : D * (b + t₂) - D * (b + t₁) = D * (t₂ - t₁) := by
        rw [← Nat.mul_sub]
        congr 1
        omega
      rw [hsub] at hdvd
      rcases (Nat.Prime.dvd_mul hp.1).mp hdvd with h | h
      · exact absurd h hp.2.2
      · by_contra hne
        have hpos : 0 < t₂ - t₁ := by omega
        have := Nat.le_of_dvd hpos h
        have := hp.2.1
        omega
    intro t₁ h₁ t₂ h₂ heq
    have h₁' : t₁ < T := Finset.mem_range.mp (Finset.mem_coe.mp h₁)
    have h₂' : t₂ < T := Finset.mem_range.mp (Finset.mem_coe.mp h₂)
    rcases Nat.le_total t₁ t₂ with h | h
    · exact aux t₁ t₂ h h₂' heq
    · exact (aux t₂ t₁ h h₁' heq.symm).symm
  have hmaps : ∀ t ∈ Finset.range T, g t ∈ S ×ˢ Finset.range (k + 1) :=
    fun t ht => (hg t (Finset.mem_range.mp ht)).1
  have hle := Finset.card_le_card_of_injOn g hmaps hinj
  rw [Finset.card_range, Finset.card_product, Finset.card_range] at hle
  omega
