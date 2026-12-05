import OMAStatements.S_mo_258499

-- Problem: mo-258499
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_258499.main := by
  have hbm : ∀ (m j : ℕ) (p : ℝ),
      OMA.S_mo_258499.binomialMass m j p = Polynomial.eval p (bernsteinPolynomial ℝ m j) := by
    intro m j p
    unfold OMA.S_mo_258499.binomialMass
    simp [bernsteinPolynomial]
  have hA : ∀ (m : ℕ) (p : ℝ), ∑ j ∈ Finset.range (m + 1), OMA.S_mo_258499.binomialMass m j p = 1 := by
    intro m p
    simp only [hbm]
    rw [← Polynomial.eval_finsetSum, bernsteinPolynomial.sum]
    simp
  have hB : ∀ (m : ℕ) (p : ℝ),
      ∑ j ∈ Finset.range (m + 1), OMA.S_mo_258499.binomialMass m j p * (j : ℝ) = m * p := by
    intro m p
    have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum_smul ℝ m)
    rw [Polynomial.eval_finsetSum] at h
    simp only [nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_X] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro j _
    rw [hbm]
    ring
  have hC : ∀ (n k : ℕ) (p q a b c : ℝ),
      OMA.S_mo_258499.trainingExpectation n k p q (fun j l => a + b * (j : ℝ) + c * (l : ℝ)) =
        a + b * (k * p) + c * (((n - k : ℕ) : ℝ) * q) := by
    intro n k p q a b c
    unfold OMA.S_mo_258499.trainingExpectation
    have h1 : ∀ j ∈ Finset.range (k + 1), ∑ l ∈ Finset.range (n - k + 1),
        OMA.S_mo_258499.binomialMass k j p * OMA.S_mo_258499.binomialMass (n - k) l q * (a + b * (j : ℝ) + c * (l : ℝ)) =
        OMA.S_mo_258499.binomialMass k j p * (a + c * (((n - k : ℕ) : ℝ) * q)) +
          b * (OMA.S_mo_258499.binomialMass k j p * (j : ℝ)) := by
      intro j _
      have e : ∀ l ∈ Finset.range (n - k + 1),
          OMA.S_mo_258499.binomialMass k j p * OMA.S_mo_258499.binomialMass (n - k) l q * (a + b * (j : ℝ) + c * (l : ℝ)) =
          (OMA.S_mo_258499.binomialMass k j p * (a + b * (j : ℝ))) * OMA.S_mo_258499.binomialMass (n - k) l q +
            (OMA.S_mo_258499.binomialMass k j p * c) * (OMA.S_mo_258499.binomialMass (n - k) l q * (l : ℝ)) := by
        intro l _
        ring
      rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hA, hB]
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      hA, hB]
    ring
  have hD : ∀ (n k : ℕ) (p q : ℝ) (f f' : ℕ → ℕ → ℝ),
      (∀ j l, j ≤ k → l ≤ n - k → f j l = f' j l) →
      OMA.S_mo_258499.trainingExpectation n k p q f = OMA.S_mo_258499.trainingExpectation n k p q f' := by
    intro n k p q f f' h
    unfold OMA.S_mo_258499.trainingExpectation
    apply Finset.sum_congr rfl
    intro j hj
    apply Finset.sum_congr rfl
    intro l hl
    have hj' := Finset.mem_range.mp hj
    have hl' := Finset.mem_range.mp hl
    rw [h j l (by omega) (by omega)]
  have hL : ∀ (P x : ℝ), 0 ≤ x → x ≤ 1 → OMA.S_mo_258499.coinLoss P x = P + (1 - 2 * P) * x := by
    intro P x h0 h1
    unfold OMA.S_mo_258499.coinLoss
    rw [abs_of_nonpos (by linarith), abs_of_nonneg h0]
    ring
  have hmain : ∀ (n k : ℕ), 0 < k → k < n → ∀ (p q z : ℝ),
      OMA.S_mo_258499.pooledRisk n k p q z - OMA.S_mo_258499.selectorRisk n k p q z =
        2 * z * (1 - z) * (p - q) ^ 2 +
          ((k : ℝ) / n - z) * (p - q) * (1 - 2 * (z * p + (1 - z) * q)) := by
    intro n k hk hkn p q z
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnk : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
    have hcast : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := Nat.cast_sub hkn.le
    have hP : OMA.S_mo_258499.pooledRisk n k p q z = (z * p + (1 - z) * q) +
        (1 - 2 * (z * p + (1 - z) * q)) / n * (k * p) +
        (1 - 2 * (z * p + (1 - z) * q)) / n * (((n - k : ℕ) : ℝ) * q) := by
      unfold OMA.S_mo_258499.pooledRisk
      refine (hD n k p q _ (fun j l => (z * p + (1 - z) * q) +
        (1 - 2 * (z * p + (1 - z) * q)) / n * (j : ℝ) +
        (1 - 2 * (z * p + (1 - z) * q)) / n * (l : ℝ)) ?_).trans (hC n k p q _ _ _)
      intro j l hj hl
      have hjl : (((j + l : ℕ) : ℝ)) ≤ n := by exact_mod_cast (by omega : j + l ≤ n)
      show OMA.S_mo_258499.coinLoss (z * p + (1 - z) * q) (((j + l : ℕ) : ℝ) / n) = _
      rw [hL (z * p + (1 - z) * q) (((j + l : ℕ) : ℝ) / n) (by positivity)
        (by rw [div_le_one hn']; exact hjl)]
      push_cast
      ring
    have hS : OMA.S_mo_258499.selectorRisk n k p q z = (z * p + (1 - z) * q) +
        (z * (1 - 2 * p) / k) * (k * p) +
        ((1 - z) * (1 - 2 * q) / ((n - k : ℕ) : ℝ)) * (((n - k : ℕ) : ℝ) * q) := by
      unfold OMA.S_mo_258499.selectorRisk
      refine (hD n k p q _ (fun j l => (z * p + (1 - z) * q) +
        (z * (1 - 2 * p) / k) * (j : ℝ) +
        ((1 - z) * (1 - 2 * q) / ((n - k : ℕ) : ℝ)) * (l : ℝ)) ?_).trans (hC n k p q _ _ _)
      intro j l hj hl
      have hj' : (j : ℝ) ≤ k := by exact_mod_cast hj
      have hl' : (l : ℝ) ≤ ((n - k : ℕ) : ℝ) := by exact_mod_cast hl
      show z * OMA.S_mo_258499.coinLoss p ((j : ℝ) / k) + (1 - z) * OMA.S_mo_258499.coinLoss q ((l : ℝ) / ((n - k : ℕ) : ℝ)) = _
      rw [hL p ((j : ℝ) / k) (by positivity) (by rw [div_le_one hk']; exact hj'),
        hL q ((l : ℝ) / ((n - k : ℕ) : ℝ)) (by positivity) (by rw [div_le_one hnk]; exact hl')]
      ring
    have hnk2 : (n : ℝ) - k ≠ 0 := by
      rw [← hcast]
      exact hnk.ne'
    rw [hP, hS, hcast]
    field_simp
    ring
  refine ⟨fun n k hk hkn p q z _ _ _ => hmain n k hk hkn p q z, ?_⟩
  intro n k hk hkn
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hkn' : (k : ℝ) < n := by exact_mod_cast hkn
  have hD2 : ∀ p q : ℝ, OMA.S_mo_258499.pooledRisk n k p q (1 / 2) - OMA.S_mo_258499.selectorRisk n k p q (1 / 2) =
      (p - q) ^ 2 / 2 + ((k : ℝ) / n - 1 / 2) * (p - q) * (1 - p - q) := by
    intro p q
    rw [hmain n k hk hkn]
    ring
  have hc1 : -(1 / 2 : ℝ) < (k : ℝ) / n - 1 / 2 := by
    have h : 0 < (k : ℝ) / n := by positivity
    linarith
  have hc2 : (k : ℝ) / n - 1 / 2 < 1 / 2 := by
    have h : (k : ℝ) / n < 1 := by
      rw [div_lt_one hn']
      exact hkn'
    linarith
  generalize hc : (k : ℝ) / n - 1 / 2 = c at hD2 hc1 hc2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨p, _, q, _, hlt⟩ h2
    have hc0 : c = 0 := by
      rw [← hc]
      have h3 : (n : ℝ) = 2 * k := by exact_mod_cast h2.symm
      have h4 : (k : ℝ) / n = 1 / 2 := by
        rw [div_eq_iff hn'.ne']
        linarith
      linarith
    have h5 := hD2 p q
    rw [hc0] at h5
    nlinarith [sq_nonneg (p - q)]
  · intro h2
    have hc0 : c ≠ 0 := by
      intro h0
      apply h2
      rw [h0] at hc
      have h3 : (k : ℝ) / n = 1 / 2 := by linarith
      rw [div_eq_iff hn'.ne'] at h3
      have h4 : (2 : ℝ) * k = n := by linarith
      exact_mod_cast h4
    have hsq : 0 < c ^ 2 := by positivity
    rcases lt_or_gt_of_ne hc0 with hneg | hpos
    · refine ⟨-c, ⟨by linarith, by linarith⟩, 0, ⟨le_refl _, zero_le_one⟩, ?_⟩
      have h5 := hD2 (-c) 0
      have h6 : (-c - 0) ^ 2 / 2 + c * (-c - 0) * (1 - (-c) - 0) = -(c ^ 2 * (1 / 2 + c)) := by
        ring
      have h7 : 0 < c ^ 2 * (1 / 2 + c) := mul_pos hsq (by linarith)
      linarith
    · refine ⟨0, ⟨le_refl _, zero_le_one⟩, c, ⟨by linarith, by linarith⟩, ?_⟩
      have h5 := hD2 0 c
      have h6 : (0 - c) ^ 2 / 2 + c * (0 - c) * (1 - 0 - c) = -(c ^ 2 * (1 / 2 - c)) := by
        ring
      have h7 : 0 < c ^ 2 * (1 / 2 - c) := mul_pos hsq (by linarith)
      linarith
  · refine ⟨1, ⟨zero_le_one, le_refl _⟩, 0, ⟨le_refl _, zero_le_one⟩, ?_⟩
    have h5 := hD2 1 0
    have h6 : ((1 : ℝ) - 0) ^ 2 / 2 + c * (1 - 0) * (1 - 1 - 0) = 1 / 2 := by ring
    linarith
