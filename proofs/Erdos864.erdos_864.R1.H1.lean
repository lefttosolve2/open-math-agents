import OMAReductions.R_Erdos864_erdos_864_R1

-- Credit: @Oceanswave
/-! Pure-`ℕ` squared bound and explicit 4-tuple unpacking of `HasAtMostOneRepeatedSum`
(`Erdos864.erdos_864.R1.H1`). -/

open Filter
open scoped Finset

theorem OMA.solution : OMA.R_Erdos864_erdos_864_R1.H1 := by
  intro h2 ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hm1 : 1 ≤ m := by
    have h1 : (0 : ℝ) < 1 / ε := by positivity
    have h2' : (0 : ℝ) < (m : ℝ) := h1.trans hm
    have : 0 < m := by exact_mod_cast h2'
    omega
  obtain ⟨N₀, hN₀⟩ := h2 m hm1
  rw [eventually_atTop]
  refine ⟨N₀, fun N hN A hAsub hrep => ?_⟩
  have h4tup : ∃ s : ℕ, ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A,
      a ≤ b → c ≤ d → a + b = c + d → (a, b) ≠ (c, d) → a + b = s := by
    by_cases hex : ∃ n : ℕ, 1 < #(Erdos864.sumRepresentations A n)
    · obtain ⟨s, hs⟩ := hex
      refine ⟨s, fun a ha b hb c hc d hd hab hcd hsum hne => ?_⟩
      have hgt1 : 1 < #(Erdos864.sumRepresentations A (a + b)) := by
        refine Finset.one_lt_card.mpr ⟨(a, b), ?_, (c, d), ?_, hne⟩
        · simp [Erdos864.sumRepresentations, ha, hb, hab]
        · simp [Erdos864.sumRepresentations, hc, hd, hcd, hsum.symm]
      exact hrep (a + b) s hgt1 hs
    · push Not at hex
      refine ⟨0, fun a ha b hb c hc d hd hab hcd hsum hne => ?_⟩
      exfalso
      have hgt1 : 1 < #(Erdos864.sumRepresentations A (a + b)) := by
        refine Finset.one_lt_card.mpr ⟨(a, b), ?_, (c, d), ?_, hne⟩
        · simp [Erdos864.sumRepresentations, ha, hb, hab]
        · simp [Erdos864.sumRepresentations, hc, hd, hcd, hsum.symm]
      have hle := hex (a + b)
      omega
  have hnat := hN₀ N hN A hAsub h4tup
  have hreal : (3 : ℝ) * (m : ℝ) ^ 2 * (#A : ℝ) ^ 2 ≤ 4 * ((m : ℝ) + 1) ^ 2 * (N : ℝ) := by
    have h1 : ((3 * m ^ 2 * A.card ^ 2 : ℕ) : ℝ) ≤ ((4 * (m + 1) ^ 2 * N : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at h1
    linarith
  have hm_r : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hinv : 1 / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hm_r]
    have := (div_lt_iff₀ hε).mp hm
    linarith
  have hsq_le : (#A : ℝ) ^ 2 ≤ ((1 + 1 / (m : ℝ)) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ)) ^ 2 := by
    have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hNsq : (Real.sqrt (N : ℝ)) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
    have hrhs : ((1 + 1 / (m : ℝ)) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ)) ^ 2 =
        (4 * ((m : ℝ) + 1) ^ 2 * (N : ℝ)) / (3 * (m : ℝ) ^ 2) := by
      rw [mul_pow, mul_pow, div_pow, h3, hNsq]
      field_simp
      ring
    rw [hrhs, le_div_iff₀ (by positivity : (0 : ℝ) < 3 * (m : ℝ) ^ 2)]
    linarith
  have hle_m : (#A : ℝ) ≤ (1 + 1 / (m : ℝ)) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ) := by
    have hrhs_nn : 0 ≤ (1 + 1 / (m : ℝ)) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ) := by positivity
    nlinarith [sq_nonneg ((#A : ℝ) - (1 + 1 / (m : ℝ)) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ))]
  have hmono : (1 + 1 / (m : ℝ)) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ) ≤
      (1 + ε) * (2 / Real.sqrt 3) * Real.sqrt (N : ℝ) := by
    have hpos : 0 ≤ (2 / Real.sqrt 3) * Real.sqrt (N : ℝ) := by positivity
    nlinarith
  exact hle_m.trans hmono
