import OMAStatements.S_arxiv_2509_16868

open OMA.S_arxiv_2509_16868

private lemma logconcave_step (a : ℤ → ℝ)
    (ha : ∀ i, 0 ≤ a i)
    (hlc : ∀ i, a (i - 1) * a (i + 1) ≤ a i ^ 2)
    (hzero : ∀ i j k : ℤ, i < j → j < k → a i ≠ 0 → a k ≠ 0 → a j ≠ 0) :
    ∀ (d : ℕ) (p : ℤ), a (p - 1) * a (p + (d : ℤ) + 1) ≤ a p * a (p + (d : ℤ)) := by
  intro d
  induction d with
  | zero =>
    intro p
    have h := hlc p
    simpa [sq] using h
  | succ d ih =>
    intro p
    by_cases h1 : a (p - 1) = 0
    · rw [h1, zero_mul]
      exact mul_nonneg (ha _) (ha _)
    by_cases h2 : a (p + ((d + 1 : ℕ) : ℤ) + 1) = 0
    · rw [h2, mul_zero]
      exact mul_nonneg (ha _) (ha _)
    have hne_d : a (p + (d : ℤ)) ≠ 0 :=
      hzero (p - 1) (p + (d : ℤ)) (p + ((d + 1 : ℕ) : ℤ) + 1) (by omega) (by omega) h1 h2
    have hne_d1 : a (p + (d : ℤ) + 1) ≠ 0 :=
      hzero (p - 1) (p + (d : ℤ) + 1) (p + ((d + 1 : ℕ) : ℤ) + 1) (by omega) (by omega) h1 h2
    have hpos_d : 0 < a (p + (d : ℤ)) := lt_of_le_of_ne (ha _) (Ne.symm hne_d)
    have hpos_d1 : 0 < a (p + (d : ℤ) + 1) := lt_of_le_of_ne (ha _) (Ne.symm hne_d1)
    have hih := ih p
    have hlc' := hlc (p + (d : ℤ) + 1)
    have hring1 : p + (d : ℤ) + 1 - 1 = p + (d : ℤ) := by omega
    have hring2 : p + (d : ℤ) + 1 + 1 = p + ((d + 1 : ℕ) : ℤ) + 1 := by push_cast; omega
    have hring3 : p + ((d + 1 : ℕ) : ℤ) = p + (d : ℤ) + 1 := by push_cast; omega
    rw [hring1, hring2] at hlc'
    rw [hring3]
    have hmul : (a (p - 1) * a (p + (d : ℤ) + 1)) * (a (p + (d : ℤ)) * a (p + ((d + 1 : ℕ) : ℤ) + 1)) ≤
        (a p * a (p + (d : ℤ))) * a (p + (d : ℤ) + 1) ^ 2 :=
      mul_le_mul hih hlc' (mul_nonneg (ha _) (ha _)) (mul_nonneg (ha _) (ha _))
    have hpos_prod : 0 < a (p + (d : ℤ)) * a (p + (d : ℤ) + 1) := mul_pos hpos_d hpos_d1
    have hfac : (a (p - 1) * a (p + (d : ℤ) + 1 + 1)) * (a (p + (d : ℤ)) * a (p + (d : ℤ) + 1)) ≤
        (a p * a (p + (d : ℤ) + 1)) * (a (p + (d : ℤ)) * a (p + (d : ℤ) + 1)) := by
      rw [hring3] at hmul
      have hlhs : (a (p - 1) * a (p + (d : ℤ) + 1 + 1)) * (a (p + (d : ℤ)) * a (p + (d : ℤ) + 1)) =
          (a (p - 1) * a (p + (d : ℤ) + 1)) * (a (p + (d : ℤ)) * a (p + (d : ℤ) + 1 + 1)) := by ring
      have hrhs : (a p * a (p + (d : ℤ) + 1)) * (a (p + (d : ℤ)) * a (p + (d : ℤ) + 1)) =
          (a p * a (p + (d : ℤ))) * a (p + (d : ℤ) + 1) ^ 2 := by ring
      rw [hlhs, hrhs]
      exact hmul
    exact le_of_mul_le_mul_right hfac hpos_prod

private lemma logconcave_nat (a : ℤ → ℝ)
    (ha : ∀ i, 0 ≤ a i)
    (hlc : ∀ i, a (i - 1) * a (i + 1) ≤ a i ^ 2)
    (hzero : ∀ i j k : ℤ, i < j → j < k → a i ≠ 0 → a k ≠ 0 → a j ≠ 0)
    (i : ℤ) : ∀ n : ℕ, a (i - (n : ℤ)) * a (i + (n : ℤ)) ≤ a i ^ 2 := by
  intro n
  induction n with
  | zero => simp [sq]
  | succ n ih =>
    have hstep := logconcave_step a ha hlc hzero (2 * n) (i - (n : ℤ))
    have h1 : i - (n : ℤ) - 1 = i - ((n + 1 : ℕ) : ℤ) := by push_cast; omega
    have h2 : i - (n : ℤ) + ((2 * n : ℕ) : ℤ) = i + (n : ℤ) := by push_cast; omega
    have h3 : i + (n : ℤ) + 1 = i + ((n + 1 : ℕ) : ℤ) := by push_cast; omega
    rw [h1, h2, h3] at hstep
    exact hstep.trans ih

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_16868.main := by
  intro a ha hlc hzero i k
  by_cases hk : 0 ≤ k
  · have hkn : ((k.toNat : ℕ) : ℤ) = k := Int.toNat_of_nonneg hk
    have h := logconcave_nat a ha hlc hzero i k.toNat
    rwa [hkn] at h
  · have hkn : (((-k).toNat : ℕ) : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    have h := logconcave_nat a ha hlc hzero i (-k).toNat
    rw [hkn] at h
    have h1 : i - -k = i + k := by omega
    have h2 : i + -k = i - k := by omega
    rw [h1, h2, mul_comm] at h
    exact h
