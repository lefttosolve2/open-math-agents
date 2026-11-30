import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R3

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R3.H1.R1.H1.R3.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R3.H1.R1.H1.R3
-- Credit: @brunopjacob

/-! Take the threshold `N0` of the eventual bound. For `N ≥ N0` the bound holds with `C`.
For each `N < N0` the ratio of `r k N` to `N * exp (-c * log N ^ ε)` (a positive number) is a
fixed real, so adding the absolute values of these finitely many ratios to `C` gives a constant
that works for every `N ≥ 2`. -/

open Erdos142 Filter Real in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R3_H1_R1_H1_R3.H2 := by
  intro k C c ε hC hc hε h
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp h
  let D : ℕ → ℝ := fun N => (N : ℝ) * exp (-c * log (N : ℝ) ^ ε)
  let g : ℕ → ℝ := fun N => (r k N : ℝ) / D N
  have hsum : 0 ≤ ∑ M ∈ Finset.range N0, |g M| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨C + ∑ M ∈ Finset.range N0, |g M|, by linarith, ?_⟩
  intro N hN
  have hDpos : 0 < D N := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    exact mul_pos hNpos (exp_pos _)
  rw [mul_assoc]
  change (r k N : ℝ) ≤ (C + ∑ M ∈ Finset.range N0, |g M|) * D N
  by_cases hlt : N0 ≤ N
  · have h1 := hN0 N hlt
    rw [mul_assoc] at h1
    change (r k N : ℝ) ≤ C * D N at h1
    nlinarith
  · have hmem : N ∈ Finset.range N0 := Finset.mem_range.mpr (by omega)
    have h1 : |g N| ≤ ∑ M ∈ Finset.range N0, |g M| :=
      Finset.single_le_sum (f := fun M => |g M|) (fun _ _ => abs_nonneg _) hmem
    have h2 : (r k N : ℝ) = g N * D N := by
      change (r k N : ℝ) = (r k N : ℝ) / D N * D N
      rw [div_mul_cancel₀ _ hDpos.ne']
    have h3 : g N ≤ |g N| := le_abs_self _
    rw [h2]
    nlinarith
