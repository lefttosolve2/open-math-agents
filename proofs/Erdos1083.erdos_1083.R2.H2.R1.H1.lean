import OMAReductions.R_Erdos1083_erdos_1083_R2_H2_R1

-- Step Erdos1083.erdos_1083.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1083.erdos_1083.R2.H2.R1
-- Credit: @EN1AK
-- H1 := (∀ d : ℕ, 3 ≤ d → ∃ K : ℕ, 1 ≤ K ∧ ∀ P : Finset (ℝ^(d + 1)), 2 ≤ P.card →     (¬ ∃ (Q : Finset (ℝ^d)) (f : (ℝ^d) → (ℝ^(d + 1))), Isometry f ∧       (∀ x ∈ Q, f x ∈ P) ∧ 2 ≤ Q.card ∧ P.card ^ d ≤ Q.card ^ (d + 1)) →     P.card ^ 2 ≤ (K * distinctDistances P) ^ (d + 1)) →   (     ∀ d : ℕ, 3 ≤ d → ∃ c : ℝ, 0 < c ∧ ∀ P : Finset (ℝ^(d + 1)), 2 ≤ P.card →       (¬ ∃ (Q : Finset (ℝ^d)) (f : (ℝ^d) → (ℝ^(d + 1))), Isometry f ∧         (∀ x ∈ Q, f x ∈ P) ∧ 2 ≤ Q.card ∧         (P.card : ℝ) ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) ≤ (Q.card : ℝ)) →       c * (P.card : ℝ) ^ ((2 : ℝ) / ((d + 1 : ℕ) : ℝ)) ≤ (distinctDistances P : ℝ)   )

open scoped EuclideanGeometry

private lemma rpow_div_natCast_le_iff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {n : ℕ} (hn : n ≠ 0) (k : ℕ) :
    x ^ ((k : ℝ) / (n : ℝ)) ≤ y ↔ x ^ k ≤ y ^ n := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  calc
    x ^ ((k : ℝ) / (n : ℝ)) ≤ y ↔
        (x ^ ((k : ℝ) / (n : ℝ))) ^ (n : ℝ) ≤ y ^ (n : ℝ) :=
      (Real.rpow_le_rpow_iff (Real.rpow_nonneg hx _) hy hnR).symm
    _ ↔ x ^ k ≤ y ^ n := by
      rw [← Real.rpow_mul hx, div_mul_cancel₀ _ (ne_of_gt hnR),
        Real.rpow_natCast, Real.rpow_natCast]

theorem OMA.solution : OMA.R_Erdos1083_erdos_1083_R2_H2_R1.H1 := by
  intro h d hd
  obtain ⟨K, hK, hbound⟩ := h d hd
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hK)
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr hKpos, ?_⟩
  intro P hP hsparse
  have hn : d + 1 ≠ 0 := by omega
  have hsparse' : ¬ ∃ (Q : Finset (ℝ^d)) (f : (ℝ^d) → (ℝ^(d + 1))), Isometry f ∧
      (∀ x ∈ Q, f x ∈ P) ∧ 2 ≤ Q.card ∧ P.card ^ d ≤ Q.card ^ (d + 1) := by
    rintro ⟨Q, f, hf, hQP, hQ, hpow⟩
    apply hsparse
    refine ⟨Q, f, hf, hQP, hQ, ?_⟩
    apply (rpow_div_natCast_le_iff (Nat.cast_nonneg _) (Nat.cast_nonneg _) hn d).2
    exact_mod_cast hpow
  have hb : (P.card : ℝ) ^ 2 ≤
      ((K : ℝ) * (distinctDistances P : ℝ)) ^ (d + 1) := by
    exact_mod_cast hbound P hP hsparse'
  have hroot : (P.card : ℝ) ^ ((2 : ℝ) / ((d + 1 : ℕ) : ℝ)) ≤
      (K : ℝ) * (distinctDistances P : ℝ) :=
    (rpow_div_natCast_le_iff (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hn 2).2 hb
  calc
    (K : ℝ)⁻¹ * (P.card : ℝ) ^ ((2 : ℝ) / ((d + 1 : ℕ) : ℝ)) ≤
        (K : ℝ)⁻¹ * ((K : ℝ) * (distinctDistances P : ℝ)) :=
      mul_le_mul_of_nonneg_left hroot (inv_nonneg.mpr hKpos.le)
    _ = (distinctDistances P : ℝ) := by
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hKpos), one_mul]

