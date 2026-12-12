import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1_H2_R2

open Filter Real

/-- Finite quasipolynomial threshold with inverse density bounded by exp t.
The coefficient and degree may depend on the progression length. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ (C : ℝ) (A : ℕ), ∀ (N : ℕ) (S : Finset ℕ) (t : ℝ),
    S ⊆ Finset.Icc 1 N → 0 ≤ t → (N : ℝ) ≤ S.card * exp t →
    C * (2 + t) ^ A < log (N : ℝ) →
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S

/-- At inverse density polylogarithmic in N, a threshold parameter can
cover that inverse density while its polynomial cost fits below log N. -/
def H2 : Prop :=
  ∀ (b A : ℕ) (C : ℝ), ∀ᶠ N : ℕ in atTop, ∃ t : ℝ,
    0 ≤ t ∧ log (N : ℝ) ^ b ≤ exp t ∧ C * (2 + t) ^ A < log (N : ℝ)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1.H2 := by
  intro hfinite hscale m hm
  obtain ⟨C, A, hC⟩ := hfinite (2 * m) (by omega)
  filter_upwards [hscale 5 A C] with N hN
  obtain ⟨t, ht, hcover, hcost⟩ := hN
  intro R hR hdensity _
  exact Or.inl (hC N R t hR ht
    (hdensity.le.trans (mul_le_mul_of_nonneg_left hcover (by positivity))) hcost)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R21_H3_R1_H2_R2
