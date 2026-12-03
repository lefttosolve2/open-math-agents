import OMAReductions.R_Green88_green_88_R1

-- Step Green88.green_88.R1.H1: hypothesis H1 of reduction Green88.green_88.R1
-- Credit: @<handle>
-- H1 := (∃ k : ℕ, 0 < k ∧ ∀ (N : ℕ) (S : Finset (Fin 3 → Fin N)),       (S : Set (Fin 3 → Fin N)).Pairwise IsComparable₂ → S.card ^ k * N ≤ N ^ (2 * k)) →     ∃ δ > (0 : ℝ), ∀ (N : ℕ) (S : Finset (Fin 3 → Fin N)),       (S : Set (Fin 3 → Fin N)).Pairwise IsComparable₂ →         (S.card : ℝ) ≤ (N : ℝ) ^ (2 - δ)
-- Idea: take delta = 1/k. From |S|^k * N <= N^(2k) and N > 0, cancel N to get
-- |S|^k <= N^(2k-1), then take k-th roots in the non-negative reals, using
-- (N^(2-1/k))^k = N^((2-1/k)*k) = N^(2k-1). The case N = 0 has no triples at all
-- (Fin 3 -> Fin 0 is empty), so |S| = 0 and the right-hand side is 0 too.

namespace Green88Step

/-- Power comparison: an integer `k`-th-power bound implies the real `N^(2 - 1/k)` bound. -/
lemma pow_key (k N c : ℕ) (hk : 0 < k) (hN : 0 < N) (h : c ^ k * N ≤ N ^ (2 * k)) :
    (c : ℝ) ≤ (N : ℝ) ^ (2 - (k : ℝ)⁻¹) := by
  have h2k : 2 * k - 1 + 1 = 2 * k := by omega
  have hc : c ^ k ≤ N ^ (2 * k - 1) := by
    have h' : c ^ k * N ≤ N ^ (2 * k - 1) * N := by
      rw [← pow_succ, h2k]; exact h
    exact Nat.le_of_mul_le_mul_right h' hN
  have hcast : (c : ℝ) ^ k ≤ (N : ℝ) ^ (2 * k - 1) := by exact_mod_cast hc
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos c with hc0 | hcpos
  · rw [hc0]; simp only [Nat.cast_zero]
    positivity
  · have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hcpos
    have hNpow : (0 : ℝ) < (N : ℝ) ^ (2 - (k : ℝ)⁻¹) := Real.rpow_pos_of_pos hNpos _
    have hexp : (2 - (k : ℝ)⁻¹) * (k : ℝ) = 2 * (k : ℝ) - 1 := by
      field_simp
    have harg : 2 * (k : ℝ) - 1 = ((2 * k - 1 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * k)]
      ring
    have hpow_eq : ((N : ℝ) ^ (2 - (k : ℝ)⁻¹)) ^ k = (N : ℝ) ^ (2 * k - 1) := by
      rw [← Real.rpow_natCast (x := (N : ℝ) ^ (2 - (k : ℝ)⁻¹)),
          ← Real.rpow_mul hNpos.le, hexp, harg, Real.rpow_natCast]
    refine (Real.rpow_le_rpow_iff hcR.le hNpow.le hkR).mp ?_
    rw [Real.rpow_natCast, Real.rpow_natCast, hpow_eq]
    exact hcast

/-- There are no triples in `[0]^3`, so a finset of them is empty. -/
lemma card_empty (S : Finset (Fin 3 → Fin 0)) : S.card = 0 := by
  haveI : IsEmpty (Fin 3 → Fin 0) := ⟨fun f => Fin.elim0 (f ⟨0, by norm_num⟩)⟩
  exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty S)

end Green88Step

theorem OMA.solution : OMA.R_Green88_green_88_R1.H1 := by
  rintro ⟨k, hk, h⟩
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hdelta : (0 : ℝ) < 2 - (k : ℝ)⁻¹ := by
    have hle : (k : ℝ)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ hkR]
      exact_mod_cast hk
    linarith
  refine ⟨(k : ℝ)⁻¹, by positivity, ?_⟩
  intro N S _hS
  rcases Nat.eq_zero_or_pos N with hN0 | hNpos
  · subst hN0
    rw [Green88Step.card_empty S]
    simp only [Nat.cast_zero]
    rw [Real.zero_rpow hdelta.ne']
  · exact Green88Step.pow_key k N S.card hk hNpos (h N S _hS)
