import OMAReductions.R_Erdos32_erdos_32_R2_H2_R1
import Mathlib

/-!
The same shells B work: membership in Ico is the two bounds, a prime n is its own witness, and
the natural-number bound M * sum ≤ k ^ 2 for every M gives the little-o estimate (take M > 1 / c).
-/

open Filter Asymptotics in
theorem OMA.solution : OMA.R_Erdos32_erdos_32_R2_H2_R1.H1 := by
  rintro ⟨B, hB, ⟨K₀, hK⟩, hM⟩
  refine ⟨B, ?_, ?_, ?_⟩
  · intro k a ha
    exact Finset.mem_Ico.mpr (hB k a ha)
  · refine eventually_atTop.mpr ⟨K₀, fun k hk n hn => ?_⟩
    rw [Finset.mem_Ico] at hn
    by_cases hp : n.Prime
    · exact ⟨n, hp, Or.inl rfl⟩
    · obtain ⟨p, hpp, h⟩ := hK k hk n hn.1 hn.2 hp
      exact ⟨p, hpp, Or.inr h⟩
  · rw [isLittleO_iff]
    intro c hc
    obtain ⟨M, hMc⟩ := exists_nat_gt (1 / c)
    have hM1 : 1 ≤ M := by
      have h0 : (0 : ℝ) < M := lt_trans (by positivity) hMc
      exact_mod_cast h0
    obtain ⟨K, hKM⟩ := hM M hM1
    refine eventually_atTop.mpr ⟨K, fun k hk => ?_⟩
    have h := hKM k hk
    have hr : (M : ℝ) * ((∑ j ∈ Finset.range (k + 1), (B j).card : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
      exact_mod_cast h
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
    have hS : (0 : ℝ) ≤ ((∑ j ∈ Finset.range (k + 1), (B j).card : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Real.norm_of_nonneg hS, Real.norm_of_nonneg (by positivity)]
    have h1 : 1 ≤ c * (M : ℝ) := by
      have := (div_lt_iff₀ hc).mp hMc
      linarith
    nlinarith [mul_le_mul_of_nonneg_left hr hc.le, mul_nonneg (sub_nonneg.mpr h1) hS]
