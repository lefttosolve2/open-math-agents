import OMAReductions.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1_H2_R1

-- Step ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction ManickamMiklosSinghiConjecture.manickam_miklos_singhi_conjecture.R1.H2.R1
-- Credit: @eraZnus
-- H1 := (∀ (n k : ℕ), 2 ≤ k → 4 * k ≤ n → n < 8 * k ^ 2 → ¬ k ∣ n →     ∀ x : Fin n → ℝ, Monotone x → ∑ v, x v = 0 → ∑ v, |x v| = 1 →       (n - 1).choose (k - 1) ≤ nonnegSubsetCount n k x) →   (∀ (n k : ℕ), 2 ≤ k → 4 * k ≤ n → n < 8 * k ^ 2 → ¬ k ∣ n →     ∀ x : Fin n → ℝ, ∑ v, x v = 0 → (n - 1).choose (k - 1) ≤ nonnegSubsetCount n k x)

open Finset ManickamMiklosSinghiConjecture

namespace OMA.MMSH1

/-- Relabelling the weights by a permutation does not change the count. -/
lemma count_perm (n k : ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    nonnegSubsetCount n k (x ∘ σ) = nonnegSubsetCount n k x := by
  unfold nonnegSubsetCount
  refine Finset.card_nbij' (fun S => S.map σ.toEmbedding) (fun S => S.map σ.symm.toEmbedding)
    ?_ ?_ ?_ ?_
  · intro S hS
    simp only [coe_filter, Set.mem_setOf_eq, mem_powersetCard, subset_univ, true_and] at hS ⊢
    refine ⟨by rw [card_map, hS.1], ?_⟩
    rw [sum_map]
    simpa using hS.2
  · intro S hS
    simp only [coe_filter, Set.mem_setOf_eq, mem_powersetCard, subset_univ, true_and] at hS ⊢
    refine ⟨by rw [card_map, hS.1], ?_⟩
    rw [sum_map]
    simpa using hS.2
  · intro S _
    simp [Finset.map_map]
  · intro S _
    simp [Finset.map_map]

/-- Scaling the weights by a positive constant does not change the count. -/
lemma count_smul (n k : ℕ) (x : Fin n → ℝ) (c : ℝ) (hc : 0 < c) :
    nonnegSubsetCount n k (fun i => c * x i) = nonnegSubsetCount n k x := by
  unfold nonnegSubsetCount
  congr 1
  refine Finset.filter_congr fun S _ => ?_
  rw [← mul_sum]
  exact mul_nonneg_iff_of_pos_left hc

/-- The zero vector: every `k`-subset counts. -/
lemma count_zero (n k : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (x : Fin n → ℝ) (hx : ∀ i, x i = 0) :
    (n - 1).choose (k - 1) ≤ nonnegSubsetCount n k x := by
  unfold nonnegSubsetCount
  rw [Finset.filter_true_of_mem (fun S _ => by simp [hx]), card_powersetCard, card_univ,
    Fintype.card_fin]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.choose_succ_succ]
  simp

end OMA.MMSH1

open OMA.MMSH1 in
theorem OMA.solution : OMA.R_ManickamMiklosSinghiConjecture_manickam_miklos_singhi_conjecture_R1_H2_R1.H1 := by
  intro h n k hk hkn hn8 hdiv x hx
  set s := ∑ v, |x v| with hs
  rcases (show (0 : ℝ) ≤ s from sum_nonneg fun v _ => abs_nonneg _).eq_or_lt with h0 | hpos
  · refine count_zero n k (by omega) (by omega) x fun i => ?_
    have := (sum_eq_zero_iff_of_nonneg (fun v _ => abs_nonneg (x v))).1 h0.symm i (mem_univ _)
    exact abs_eq_zero.1 this
  · set σ := Tuple.sort x
    have key := h n k hk hkn hn8 hdiv (fun i => s⁻¹ * (x ∘ σ) i)
      (fun a b hab => mul_le_mul_of_nonneg_left (Tuple.monotone_sort x hab)
        (inv_nonneg.2 hpos.le))
      (by rw [← mul_sum]; simp only [Function.comp_apply]; rw [Equiv.sum_comp, hx, mul_zero])
      (by
        have hσ : ∑ i, |x (σ i)| = s := Equiv.sum_comp σ (fun v => |x v|)
        simp only [Function.comp_apply, abs_mul, abs_inv, abs_of_pos hpos]
        rw [← mul_sum, hσ, inv_mul_cancel₀ hpos.ne'])
    rwa [count_smul n k (x ∘ σ) s⁻¹ (inv_pos.2 hpos), count_perm] at key
