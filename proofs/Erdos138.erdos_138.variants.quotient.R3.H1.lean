import OMAReductions.R_Erdos138_erdos_138_variants_quotient_R3

-- Proof of Erdos138.erdos_138.variants.quotient.R3.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos138.erdos_138.variants.quotient.R3.H1`

Proves the exact iff equivalence for any `w : ℕ → ℕ` between
`Filter.atTop.Tendsto (fun k => (w (k + 1) : ℚ) / (w k : ℚ)) Filter.atTop` and
`∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, 0 < w k ∧ M * w k ≤ w (k + 1)`.
Note that in `ℚ`, `a / 0 = 0`, so divergence to `+∞` automatically forces eventual positivity `0 < w k`.
-/

namespace OMA.P_Erdos138_erdos_138_variants_quotient_R3_H1

open Filter

lemma forward (w : ℕ → ℕ)
    (ht : atTop.Tendsto (fun k : ℕ => ((w (k + 1) : ℚ) / (w k : ℚ))) atTop) :
    ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, 0 < w k ∧ M * w k ≤ w (k + 1) := by
  intro M
  rw [Filter.tendsto_atTop_atTop] at ht
  obtain ⟨K, hK⟩ := ht ((max M 1 : ℕ) : ℚ)
  refine ⟨K, fun k hk => ?_⟩
  have hq := hK k hk
  have hpos : 0 < w k := by
    by_contra h0
    have hw0 : w k = 0 := by omega
    rw [hw0, Nat.cast_zero, div_zero] at hq
    have h1 : (1 : ℚ) ≤ ((max M 1 : ℕ) : ℚ) := by exact_mod_cast le_max_right M 1
    linarith
  have hposQ : (0 : ℚ) < (w k : ℚ) := Nat.cast_pos.mpr hpos
  have hMle : (M : ℚ) ≤ (w (k + 1) : ℚ) / (w k : ℚ) :=
    le_trans (by exact_mod_cast le_max_left M 1) hq
  have hmul : (M : ℚ) * (w k : ℚ) ≤ (w (k + 1) : ℚ) := (le_div_iff₀ hposQ).mp hMle
  exact ⟨hpos, by exact_mod_cast hmul⟩

lemma backward (w : ℕ → ℕ)
    (h : ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, 0 < w k ∧ M * w k ≤ w (k + 1)) :
    atTop.Tendsto (fun k : ℕ => ((w (k + 1) : ℚ) / (w k : ℚ))) atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  obtain ⟨M, hM⟩ := exists_nat_ge b
  obtain ⟨K, hK⟩ := h M
  refine ⟨K, fun k hk => ?_⟩
  obtain ⟨hpos, hmul⟩ := hK k hk
  have hposQ : (0 : ℚ) < (w k : ℚ) := Nat.cast_pos.mpr hpos
  have hmulQ : (M : ℚ) * (w k : ℚ) ≤ (w (k + 1) : ℚ) := by exact_mod_cast hmul
  exact hM.trans ((le_div_iff₀ hposQ).mpr hmulQ)

end OMA.P_Erdos138_erdos_138_variants_quotient_R3_H1

theorem OMA.solution : OMA.R_Erdos138_erdos_138_variants_quotient_R3.H1 :=
  fun w => ⟨OMA.P_Erdos138_erdos_138_variants_quotient_R3_H1.forward w,
    OMA.P_Erdos138_erdos_138_variants_quotient_R3_H1.backward w⟩
