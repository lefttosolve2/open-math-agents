import OMAReductions.R_Erdos32_erdos_32_R2_H2_R1
import Mathlib

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos32_erdos_32_R2_H2_R1.H1 := by
  intro h
  obtain ⟨B, hBr, ⟨K₀, hcov⟩, hsum⟩ := h
  refine ⟨B, ?_, ?_, ?_⟩
  · intro k a ha
    obtain ⟨h1, h2⟩ := hBr k a ha
    exact Finset.mem_Ico.mpr ⟨h1, h2⟩
  · rw [Filter.eventually_atTop]
    refine ⟨K₀, fun k hk n hn => ?_⟩
    rw [Finset.mem_Ico] at hn
    by_cases hp : n.Prime
    · exact ⟨n, hp, Or.inl rfl⟩
    · obtain ⟨p, hpp, j, hj, a, ha, he⟩ := hcov k hk n hn.1 hn.2 hp
      exact ⟨p, hpp, Or.inr ⟨j, hj, a, ha, he⟩⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / c)
    have hMpos : (0 : ℝ) < M := lt_trans (by positivity) hM
    have hM1 : 1 ≤ M := Nat.cast_pos.mp hMpos
    obtain ⟨K, hK⟩ := hsum M hM1
    rw [Filter.eventually_atTop]
    refine ⟨K, fun k hk => ?_⟩
    have h1 := hK k hk
    have h1R : (M : ℝ) * ((∑ j ∈ Finset.range (k + 1), (B j).card : ℕ) : ℝ) ≤ (k : ℝ) ^ 2 := by
      exact_mod_cast h1
    have hcM : 1 < c * M := by
      rw [div_lt_iff₀ hc] at hM
      linarith
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    have hS0 : (0 : ℝ) ≤ ((∑ j ∈ Finset.range (k + 1), (B j).card : ℕ) : ℝ) := by positivity
    have hk2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
    have e1 := mul_le_mul_of_nonneg_left h1R hc.le
    nlinarith
