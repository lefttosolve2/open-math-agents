import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R3

open Filter Real in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R3.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R3.H2
  intro k C c ε hC hc hε hev
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  -- small N are absorbed into the constant: add the finitely many ratios below the threshold
  let g : ℕ → ℝ := fun M => (Erdos142.r k M : ℝ) * exp (c * log (M : ℝ) ^ ε)
  have hgnn : ∀ M, 0 ≤ g M := fun M => by positivity
  have hS : 0 ≤ ∑ M ∈ Finset.range N0, g M := Finset.sum_nonneg (fun M _ => hgnn M)
  refine ⟨C + ∑ M ∈ Finset.range N0, g M, by linarith, ?_⟩
  intro N hN
  have hNpos : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hE : 0 < exp (-c * log (N : ℝ) ^ ε) := exp_pos _
  by_cases h : N0 ≤ N
  · have h1 := hN0 N h
    have e : (C + ∑ M ∈ Finset.range N0, g M) * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε)
        = C * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε)
          + (∑ M ∈ Finset.range N0, g M) * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε) := by ring
    have : 0 ≤ (∑ M ∈ Finset.range N0, g M) * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε) := by
      positivity
    linarith
  · have hmem : N ∈ Finset.range N0 := Finset.mem_range.mpr (by omega)
    have hle : g N ≤ ∑ M ∈ Finset.range N0, g M :=
      Finset.single_le_sum (fun M _ => hgnn M) hmem
    have hprod : exp (c * log (N : ℝ) ^ ε) * exp (-c * log (N : ℝ) ^ ε) = 1 := by
      rw [← exp_add]
      have : c * log (N : ℝ) ^ ε + -c * log (N : ℝ) ^ ε = 0 := by ring
      rw [this, exp_zero]
    have hr : (Erdos142.r k N : ℝ) = g N * exp (-c * log (N : ℝ) ^ ε) := by
      show (Erdos142.r k N : ℝ)
        = (Erdos142.r k N : ℝ) * exp (c * log (N : ℝ) ^ ε) * exp (-c * log (N : ℝ) ^ ε)
      rw [mul_assoc, hprod, mul_one]
    have h0 : 0 ≤ g N := hgnn N
    have hCS : g N ≤ (C + ∑ M ∈ Finset.range N0, g M) * (N : ℝ) := by
      have h2 : 0 ≤ C + ∑ M ∈ Finset.range N0, g M := by linarith
      have h3 := mul_le_mul_of_nonneg_left hNpos h2
      linarith
    calc (Erdos142.r k N : ℝ) = g N * exp (-c * log (N : ℝ) ^ ε) := hr
      _ ≤ (C + ∑ M ∈ Finset.range N0, g M) * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_right hCS hE.le
