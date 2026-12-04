import OMAReductions.R_opg_saturation_in_the_hypercube_R1_H3_R1

open Filter
open scoped Topology
open OMA.S_opg_saturation_in_the_hypercube

theorem OMA.solution : OMA.R_opg_saturation_in_the_hypercube_R1_H3_R1.H1 := by
  intro h hsat m hm
  set u : ℕ → ℝ := fun d => (sat (hypercube d) (hypercube m) : ℝ) / 2 ^ d
  suffices hcauchy : CauchySeq u from cauchySeq_tendsto_of_complete hcauchy
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk_pos : 1 ≤ k := by
    by_contra hlt
    push_neg at hlt
    have hk0 : k = 0 := by omega
    subst hk0
    have : (0 : ℝ) < 1 / ε := by positivity
    linarith
  obtain ⟨D, hD⟩ := h hsat m k hm hk_pos
  refine ⟨D, fun d₁ hd₁ d₂ hd₂ => ?_⟩
  have hle : ∀ a b : ℕ, D ≤ a → a ≤ b → dist (u a) (u b) < ε := by
    intro a b ha hab
    rw [Real.dist_eq]
    dsimp [u]
    have hpow : (2 : ℝ) ^ b = (2 : ℝ) ^ (b - a) * (2 : ℝ) ^ a := by
      rw [← pow_add, Nat.sub_add_cancel hab]
    have hdiff :
        (sat (hypercube a) (hypercube m) : ℝ) / (2 : ℝ) ^ a -
        (sat (hypercube b) (hypercube m) : ℝ) / (2 : ℝ) ^ b =
        ((2 : ℝ) ^ (b - a) * (sat (hypercube a) (hypercube m) : ℝ) -
          (sat (hypercube b) (hypercube m) : ℝ)) / (2 : ℝ) ^ b := by
      rw [hpow]
      field_simp
    rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ b)]
    have habs :
        |(2 : ℝ) ^ (b - a) * (sat (hypercube a) (hypercube m) : ℝ) -
          (sat (hypercube b) (hypercube m) : ℝ)| =
        (Nat.dist (2 ^ (b - a) * sat (hypercube a) (hypercube m))
          (sat (hypercube b) (hypercube m)) : ℝ) := by
      have hcast :
          ((2 ^ (b - a) * sat (hypercube a) (hypercube m) : ℕ) : ℝ) =
          (2 : ℝ) ^ (b - a) * (sat (hypercube a) (hypercube m) : ℝ) := by
        push_cast
        rfl
      rw [← hcast]
      set x := 2 ^ (b - a) * sat (hypercube a) (hypercube m)
      set y := sat (hypercube b) (hypercube m)
      rcases le_total x y with hxy | hyx
      · rw [Nat.dist_eq_sub_of_le hxy, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hxy)),
          neg_sub, Nat.cast_sub hxy]
      · rw [Nat.dist_eq_sub_of_le_right hyx, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hyx)),
          Nat.cast_sub hyx]
    rw [habs]
    have hnat : ((k * Nat.dist (2 ^ (b - a) * sat (hypercube a) (hypercube m))
        (sat (hypercube b) (hypercube m)) : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by
      exact_mod_cast hD a b ha hab
    push_cast at hnat
    have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 :
        (Nat.dist (2 ^ (b - a) * sat (hypercube a) (hypercube m))
          (sat (hypercube b) (hypercube m)) : ℝ) / (2 : ℝ) ^ b ≤ 1 / (k : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hk_real]
      linarith
    have h2 : 1 / (k : ℝ) < ε := by
      rw [div_lt_iff₀ hk_real]
      have h3 := (div_lt_iff₀ hε).mp hk
      linarith
    linarith
  rcases le_total d₁ d₂ with h12 | h21
  · exact hle d₁ d₂ hd₁ h12
  · rw [dist_comm]
    exact hle d₂ d₁ hd₂ h21
