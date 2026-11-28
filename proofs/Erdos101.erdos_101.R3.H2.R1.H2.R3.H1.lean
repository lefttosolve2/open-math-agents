import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R3.H1 := by
  classical
  intro η hη V V0 V1 hV0V hV1V hdisj A hA hcard huniq
  rcases Nat.eq_zero_or_pos V.card with hV0_zero | hVpos
  · have h0 : (V0.card : ℝ) = 0 := by
      exact_mod_cast Nat.eq_zero_of_le_zero ((Finset.card_le_card hV0V).trans_eq hV0_zero)
    have h1 : (V1.card : ℝ) = 0 := by
      exact_mod_cast Nat.eq_zero_of_le_zero ((Finset.card_le_card hV1V).trans_eq hV0_zero)
    refine ⟨by simp [hV0_zero, h0], by simp [hV0_zero, h1], ?_⟩
    simp only [hV0_zero, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hVr : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hVpos
  have hV0_le : (V0.card : ℝ) ≤ (V.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hV0V)
  have hV1_le : (V1.card : ℝ) ≤ (V.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hV1V)
  have hA_prod_nat : A.card ≤ V0.card * V1.card := by
    rw [← Finset.card_product]
    have hsum1 : A.card =
        ∑ L ∈ A, ((V0 ×ˢ V1).filter (fun pq => pq.1 ∈ L ∧ pq.2 ∈ L)).card := by
      have h1 : ∀ L ∈ A, ((V0 ×ˢ V1).filter (fun pq => pq.1 ∈ L ∧ pq.2 ∈ L)).card = 1 := by
        intro L hL
        have heq : (V0 ×ˢ V1).filter (fun pq => pq.1 ∈ L ∧ pq.2 ∈ L) =
            (V0.filter (fun p => p ∈ L)) ×ˢ (V1.filter (fun q => q ∈ L)) := by
          ext ⟨p, q⟩
          simp [and_assoc, and_left_comm]
        rw [heq, Finset.card_product, (hcard L hL).1, (hcard L hL).2, mul_one]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    rw [hsum1, ← Finset.card_biUnion]
    · exact Finset.card_le_card (Finset.biUnion_subset.mpr fun L _ => Finset.filter_subset _ _)
    · intro L1 hL1 L2 hL2 hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ⟨p, q⟩ hpq1 hpq2
      simp only [Finset.mem_filter, Finset.mem_product] at hpq1 hpq2
      have hpq_ne : p ≠ q := fun heq => Finset.disjoint_left.mp hdisj hpq1.1.1 (heq ▸ hpq2.1.2)
      exact hne (huniq L1 hL1 L2 hL2 p q hpq_ne hpq1.2.1 hpq1.2.2 hpq2.2.1 hpq2.2.2)
  have hA_prod : (A.card : ℝ) ≤ (V0.card : ℝ) * (V1.card : ℝ) := by exact_mod_cast hA_prod_nat
  have hV0_lb : η * (V.card : ℝ) ≤ (V0.card : ℝ) := by
    apply le_of_mul_le_mul_right _ hVr
    calc η * (V.card : ℝ) * (V.card : ℝ)
        = η * (V.card : ℝ) ^ 2 := by ring
      _ ≤ (A.card : ℝ) := hA
      _ ≤ (V0.card : ℝ) * (V1.card : ℝ) := hA_prod
      _ ≤ (V0.card : ℝ) * (V.card : ℝ) := mul_le_mul_of_nonneg_left hV1_le (Nat.cast_nonneg _)
  have hV1_lb : η * (V.card : ℝ) ≤ (V1.card : ℝ) := by
    apply le_of_mul_le_mul_right _ hVr
    calc η * (V.card : ℝ) * (V.card : ℝ)
        = η * (V.card : ℝ) ^ 2 := by ring
      _ ≤ (A.card : ℝ) := hA
      _ ≤ (V0.card : ℝ) * (V1.card : ℝ) := hA_prod
      _ ≤ (V.card : ℝ) * (V1.card : ℝ) := mul_le_mul_of_nonneg_right hV0_le (Nat.cast_nonneg _)
      _ = (V1.card : ℝ) * (V.card : ℝ) := mul_comm _ _
  have hinc_nat : ∑ p ∈ V1, (A.filter (fun L => p ∈ L)).card = A.card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hL1 : ∀ L ∈ A, (∑ p ∈ V1, if p ∈ L then 1 else 0) = 1 := by
      intro L hL
      have h := (hcard L hL).2
      rwa [Finset.card_filter] at h
    rw [Finset.sum_congr rfl hL1, Finset.sum_const, smul_eq_mul, mul_one]
  have hinc : (∑ p ∈ V1, ((A.filter (fun L => p ∈ L)).card : ℝ)) = (A.card : ℝ) := by
    exact_mod_cast hinc_nat
  let d : EuclideanSpace ℝ (Fin 2) → ℝ := fun p => ((A.filter (fun L => p ∈ L)).card : ℝ)
  have hcs : (∑ p ∈ V1, d p) ^ 2 ≤ (V1.card : ℝ) * ∑ p ∈ V1, d p ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have hch : η ^ 2 * (V.card : ℝ) ^ 3 ≤ ∑ p ∈ V1, d p ^ 2 := by
    apply le_of_mul_le_mul_right _ hVr
    calc η ^ 2 * (V.card : ℝ) ^ 3 * (V.card : ℝ)
        = (η * (V.card : ℝ) ^ 2) ^ 2 := by ring
      _ ≤ (A.card : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hA 2
      _ = (∑ p ∈ V1, d p) ^ 2 := by rw [← hinc]
      _ ≤ (V1.card : ℝ) * ∑ p ∈ V1, d p ^ 2 := hcs
      _ ≤ (V.card : ℝ) * ∑ p ∈ V1, d p ^ 2 :=
          mul_le_mul_of_nonneg_right hV1_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (∑ p ∈ V1, d p ^ 2) * (V.card : ℝ) := mul_comm _ _
  exact ⟨hV0_lb, hV1_lb, hch⟩
