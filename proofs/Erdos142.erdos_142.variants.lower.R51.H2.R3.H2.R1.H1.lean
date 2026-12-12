import OMAReductions.R_Erdos142_erdos_142_variants_lower_R51_H2_R3_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R51.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R51.H2.R3.H2.R1
-- Credit: @MatEE404
-- H1: (number of 3-APs x < y, 2y - x in A)^2 <= N * sum over d in [1, N] of (number with gap d)^2.
-- Proof: (x, y) -> (gap y - x, start x) injects the progressions into the disjoint union over gaps
-- d in [1, N] of {a in A : a + d, a + 2d in A}; then Cauchy-Schwarz (sq_sum_le_card_mul_sum_sq).

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R51_H2_R3_H2_R1.H1 := by
  intro N A hA
  have hcount : ((A ×ˢ A).filter (fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A)).card ≤
      ∑ d ∈ Finset.Icc 1 N, (A.filter (fun a => a + d ∈ A ∧ a + 2 * d ∈ A)).card := by
    rw [← Finset.card_sigma]
    apply Finset.card_le_card_of_injOn (fun p => (⟨p.2 - p.1, p.1⟩ : Σ _ : ℕ, ℕ))
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
      have b1 := Finset.mem_Icc.mp (hA h1)
      have b2 := Finset.mem_Icc.mp (hA h2)
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter]
      refine ⟨⟨by omega, by omega⟩, h1, ?_, ?_⟩
      · rwa [show p.1 + (p.2 - p.1) = p.2 by omega]
      · rwa [show p.1 + 2 * (p.2 - p.1) = 2 * p.2 - p.1 by omega]
    · intro p hp q hq hpq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp hq
      obtain ⟨-, hp3, -⟩ := hp
      obtain ⟨-, hq3, -⟩ := hq
      simp only [Sigma.mk.inj_iff] at hpq
      obtain ⟨e1, e2⟩ := hpq
      have e2' : p.1 = q.1 := eq_of_heq e2
      ext <;> omega
  have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Icc 1 N)
    (f := fun d => ((A.filter (fun a => a + d ∈ A ∧ a + 2 * d ∈ A)).card : ℝ))
  calc (((A ×ˢ A).filter (fun p => p.1 < p.2 ∧ 2 * p.2 - p.1 ∈ A)).card : ℝ) ^ 2
      ≤ (∑ d ∈ Finset.Icc 1 N, ((A.filter (fun a => a + d ∈ A ∧ a + 2 * d ∈ A)).card : ℝ)) ^ 2 := by
        gcongr
        exact_mod_cast hcount
    _ ≤ _ := by simpa [Nat.card_Icc] using hcs
