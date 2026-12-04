import OMAReductions.R_Erdos1158_erdos_1158_R1_H3_R1

-- Step Erdos1158.erdos_1158.R1.H3.R1.H1: hypothesis H1 of reduction Erdos1158.erdos_1158.R1.H3.R1
-- Credit: @MBimrose
-- H1 := (∀ t r : ℕ, 2 ≤ t → 2 ≤ r → (3 ≤ t ∨ 4 ≤ r) →     ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →       n ^ (t * m * r ^ (t - 1) - m - r ^ (t - 1)) ≤         (Hypergraph.partiteExtremalNumber n t r) ^ (m * r ^ (t - 1))) →   (     ∀ t r : ℕ, 2 ≤ t → 2 ≤ r → (3 ≤ t ∨ 4 ≤ r) →       ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,         (n : ℝ) ^ ((t : ℝ) - (r : ℝ) ^ (1 - (t : ℝ)) - ε) ≤           (Hypergraph.partiteExtremalNumber n t r : ℝ)   )
--
-- The hypothesis is a pure-`ℕ` power bound in a freely chosen integer parameter `m`.
-- The conclusion is the corresponding real asymptotic bound in `ε`.  The passage is
-- elementary finite real analysis, with `m` chosen from `ε` alone:
--   * `n ^ A ≤ P ^ B` with `A = t·m·D - m - D`, `B = m·D`, `D = r ^ (t-1)`;
--   * take `B`-th roots: `n ^ (A/B) ≤ P` (`Real.rpow_mul`, `Real.rpow_one`);
--   * `A/B = t - 1/D - 1/m` and `1/D = r ^ (1-t)` (`Real.rpow_neg`, `Real.rpow_natCast`);
--   * `m = floor ε⁻¹ + 1` gives `1/m ≤ ε` (`Nat.lt_floor_add_one`), so the exponent
--     `t - r ^ (1-t) - ε` is at most `A/B`;
--   * `x ↦ x ^ c` is monotone for `c ≥ 0` at base `n ≥ 2 > 1` (`Real.rpow_le_rpow_left_iff`).
-- Every step is a rearrangement of exponents; no number theory and no search is used.

/-- Root extraction: if `n ^ A ≤ P ^ B` for naturals with `1 ≤ B`, then the `B`-th real
root of the left side is at most `P`, i.e. `n ^ (A / B) ≤ P`. -/
private lemma rpow_div_le_of_pow_le {A B n P : ℕ} (hB : 1 ≤ B)
    (h : n ^ A ≤ P ^ B) : (n : ℝ) ^ ((A : ℝ) / (B : ℝ)) ≤ (P : ℝ) := by
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hcast : (n : ℝ) ^ (A : ℝ) ≤ (P : ℝ) ^ (B : ℝ) := by
    have hnat : ((n ^ A : ℕ) : ℝ) ≤ ((P ^ B : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at hnat
    simpa [Real.rpow_natCast] using hnat
  have hroot : ((n : ℝ) ^ (A : ℝ)) ^ (1 / (B : ℝ)) ≤ ((P : ℝ) ^ (B : ℝ)) ^ (1 / (B : ℝ)) :=
    Real.rpow_le_rpow (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ)) _) hcast
      (by positivity)
  have hleft : ((n : ℝ) ^ (A : ℝ)) ^ (1 / (B : ℝ)) = (n : ℝ) ^ ((A : ℝ) / (B : ℝ)) := by
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (n : ℝ))]
    congr 1
    ring
  have hright : ((P : ℝ) ^ (B : ℝ)) ^ (1 / (B : ℝ)) = (P : ℝ) := by
    have h1' : (B : ℝ) * (1 / (B : ℝ)) = 1 := by
      field_simp
    rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ (P : ℝ)), h1', Real.rpow_one]
  rw [← hleft, ← hright]
  exact hroot

theorem OMA.solution : OMA.R_Erdos1158_erdos_1158_R1_H3_R1.H1 := by
  intro h t r ht hr htr ε hε
  rw [Filter.eventually_atTop]
  -- m := floor(eps⁻¹) + 1, a function of ε only
  obtain ⟨N0, hN0⟩ := h t r ht hr htr (Nat.floor ε⁻¹ + 1) (by omega)
  refine ⟨max N0 2, ?_⟩
  intro n hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hnN0 : N0 ≤ n := le_trans (le_max_left _ _) hn
  set m : ℕ := Nat.floor ε⁻¹ + 1 with hm
  set D : ℕ := r ^ (t - 1) with hD
  set A : ℕ := t * m * D - m - D with hA
  set B : ℕ := m * D with hB
  set P : ℕ := Hypergraph.partiteExtremalNumber n t r with hP
  have hhyp : n ^ A ≤ P ^ B := hN0 n hnN0
  have hm1 : 1 ≤ m := by rw [hm]; omega
  have hD2 : 2 ≤ D := by
    rw [hD]
    exact le_trans hr (le_self_pow (by omega : 1 ≤ r) (by omega : t - 1 ≠ 0))
  -- the two ℕ-subtractions in A are exact
  have htD : D + 1 ≤ t * D := by
    have h2D : 2 * D ≤ t * D := Nat.mul_le_mul_right D ht
    have hDD : D + 1 ≤ 2 * D := by omega
    exact le_trans hDD h2D
  have h1 : m ≤ t * m * D := by
    have h' : m ≤ m * (t * D) := Nat.le_mul_of_pos_right (m := t * D) (n := m) (by positivity)
    simpa [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using h'
  have h2 : D ≤ t * m * D - m := by
    have hB1 : D + m ≤ m * (D + 1) := by
      rw [Nat.mul_succ]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_left (n := m) (m := D) hm1) m
    have hB2 : m * (D + 1) ≤ m * (t * D) := Nat.mul_le_mul_left m htD
    have hB3 : m * (t * D) = t * m * D := by ring
    exact Nat.le_sub_of_add_le (le_trans hB1 (le_trans hB2 hB3.le))
  -- cast A and B to ℝ
  have hAcast : (A : ℝ) = (t : ℝ) * (m : ℝ) * (D : ℝ) - (m : ℝ) - (D : ℝ) := by
    have hs1 : ((t * m * D - m : ℕ) : ℝ) = (t : ℝ) * (m : ℝ) * (D : ℝ) - (m : ℝ) := by
      rw [Nat.cast_sub h1]
      push_cast
      ring
    have hs2 : (A : ℝ) = ((t * m * D - m : ℕ) : ℝ) - (D : ℝ) := by
      rw [hA]
      exact Nat.cast_sub h2
    rw [hs2, hs1]
  have hBcast : (B : ℝ) = (m : ℝ) * (D : ℝ) := by
    rw [hB]
    push_cast
    ring
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hD0 : (D : ℝ) ≠ 0 := by positivity
  have hAB : (A : ℝ) / (B : ℝ) = (t : ℝ) - 1 / (D : ℝ) - 1 / (m : ℝ) := by
    rw [hAcast, hBcast]
    field_simp
  -- r^(1-t) = 1/D in ℝ
  have hDreal : (D : ℝ) = (r : ℝ) ^ ((t : ℝ) - 1) := by
    rw [hD]
    have htm1 : (t : ℝ) - 1 = ((t - 1 : ℕ) : ℝ) := by
      rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, ← Nat.cast_sub (by omega : 1 ≤ t)]
    rw [htm1, Real.rpow_natCast]
    push_cast
    try ring
  have hDinv : (r : ℝ) ^ (1 - (t : ℝ)) = 1 / (D : ℝ) := by
    have hneg : (1 : ℝ) - (t : ℝ) = -((t : ℝ) - 1) := by ring
    rw [hneg, Real.rpow_neg (by positivity : (0 : ℝ) ≤ (r : ℝ)), hDreal, one_div]
  -- 1/m ≤ ε
  have hεinv : ε⁻¹ < (m : ℝ) := by
    have h' := Nat.lt_floor_add_one (ε⁻¹)
    simpa [hm] using h'
  have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hmul : 1 < (m : ℝ) * ε := by
    have h' := mul_lt_mul_of_pos_right hεinv hε
    rwa [inv_mul_cancel₀ (ne_of_gt hε)] at h'
  have hle : 1 / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hmpos]
    linarith
  -- exponent comparison
  have hexp : (t : ℝ) - (r : ℝ) ^ (1 - (t : ℝ)) - ε ≤ (A : ℝ) / (B : ℝ) := by
    rw [hAB, hDinv]
    linarith
  have hB2 : 2 ≤ B := by
    rw [hB]
    calc 2 = 1 * 2 := by norm_num
      _ ≤ m * D := Nat.mul_le_mul hm1 hD2
  have hmain : (n : ℝ) ^ ((A : ℝ) / (B : ℝ)) ≤ (P : ℝ) :=
    rpow_div_le_of_pow_le (by omega : 1 ≤ B) hhyp
  -- final comparison at base n ≥ 2 > 1
  have hn1 : (1 : ℝ) < (n : ℝ) := by
    have h' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    linarith
  have hfin : (n : ℝ) ^ ((t : ℝ) - (r : ℝ) ^ (1 - (t : ℝ)) - ε) ≤ (n : ℝ) ^ ((A : ℝ) / (B : ℝ)) :=
    (Real.rpow_le_rpow_left_iff hn1).2 hexp
  exact le_trans hfin hmain
