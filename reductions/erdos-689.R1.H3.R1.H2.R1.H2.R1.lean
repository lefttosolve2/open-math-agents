import OMAReductions.R_erdos_689_R1_H3_R1_H2_R1

/- Formalization: Linmiao Xu (linrock/math-proofs, Palomar PALOMAR-2026-09-20-000002, commit 54f2725,
Apache-2.0), following Przemek Chojecki's manuscript; ported by @FarzanAhmedHossain. -/

/-!
# Erdős 689, the zero-free region (R1.H3.R1.H2.R1's H2) from its three regimes

Non-quadratic characters: de la Vallée Poussin (H1). Quadratic characters off the real axis: the
conjugate-pair / damped 3-4-1 region (H2). Real zeros of quadratic characters: Siegel (H3). `main` is the
Palomar merge, GoldbachChainMaster.lean:12257 `zero_free_region_final`, with the three inputs as hypotheses.
-/

namespace OMA.R_erdos_689_R1_H3_R1_H2_R1_H2_R1

/-- De la Vallée Poussin, `χ² ≠ 1` (Palomar GoldbachChainMaster.lean:2785 `dvp_zero_free_uniform`). -/
def H1 : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    χ ≠ 1 → χ ^ 2 ≠ 1 → ∀ β γ : ℝ, DirichletCharacter.LFunction χ ((β : ℂ) + γ * Complex.I) = 0 →
      β ≤ 1 - 1 / (335 * (1360 + C) * (Real.log ((N : ℝ) * (4 * |γ| + 7)) + 20))

/-- Quadratic characters, `γ ≠ 0` (Palomar GoldbachChainMaster.lean:4608 `dvp_zero_free_uniform_quadratic`). -/
def H2 : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N),
    χ ≠ 1 → χ ^ 2 = 1 → ∀ β γ : ℝ, γ ≠ 0 → DirichletCharacter.LFunction χ ((β : ℂ) + γ * Complex.I) = 0 →
      β ≤ 1 - 1 / (C * (Real.log ((N : ℝ) * (4 * |γ| + 7)) + 20))

/-- Siegel's theorem on real zeros (Palomar GoldbachChainMaster.lean:12229 `siegel_zero_free`). -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ) [NeZero q], 3 ≤ q →
    ∀ χ : DirichletCharacter ℂ q, χ ^ 2 = 1 → χ ≠ 1 →
      ∀ β : ℝ, β < 1 → DirichletCharacter.LFunction χ (β : ℂ) = 0 → β ≤ 1 - c * (q : ℝ) ^ (-ε)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → OMA.R_erdos_689_R1_H3_R1_H2_R1.H2 := by
  intro hdvp hquad2 hsiegel ε hε0
  obtain ⟨C₁, hC₁1, hC₁⟩ := hdvp
  obtain ⟨C₂, hC₂1, hC₂⟩ := hquad2
  obtain ⟨c₃, hc₃0, hc₃⟩ := hsiegel ε hε0
  obtain ⟨c, hcdef⟩ : ∃ x : ℝ,
      x = min (min (1/(335*(1360+C₁))) (1/C₂)) (min (20*c₃) 1) := ⟨_, rfl⟩
  have hA0 : (0:ℝ) < 1/(335*(1360+C₁)) := by
    apply div_pos one_pos
    nlinarith [hC₁1]
  have hB0 : (0:ℝ) < 1/C₂ := by
    apply div_pos one_pos
    linarith
  have hc0 : 0 < c := by
    rw [hcdef]
    apply lt_min (lt_min hA0 hB0)
    apply lt_min (by linarith) one_pos
  refine ⟨c, hc0, ?_⟩
  intro N _ χ hχ1 β γ hzero
  have hN1r : (1:ℝ) ≤ (N:ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hg0 : (0:ℝ) ≤ |γ| := abs_nonneg γ
  have harg1 : (1:ℝ) ≤ (N:ℝ) * (4*|γ|+7) := by nlinarith
  have hL0 : (0:ℝ) ≤ Real.log ((N:ℝ)*(4*|γ|+7)) := Real.log_nonneg harg1
  obtain ⟨L₀, hL₀def⟩ : ∃ Lv : ℝ, Lv = Real.log ((N:ℝ)*(4*|γ|+7)) + 20 := ⟨_, rfl⟩
  rw [← hL₀def]
  have hL20 : 20 ≤ L₀ := by rw [hL₀def]; linarith
  have hNe1 : ((N:ℝ))^(-ε) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1r (by linarith)
  have hNe0 : (0:ℝ) < ((N:ℝ))^(-ε) := Real.rpow_pos_of_pos (by linarith) _
  have hclose : ∀ K : ℝ, c * ((N:ℝ))^(-ε) ≤ K*L₀ → β ≤ 1 - K →
      β ≤ 1 - c*((N:ℝ))^(-ε)/L₀ := by
    intro K hK hβ
    have h1 : c*((N:ℝ))^(-ε)/L₀ ≤ K := by
      rw [div_le_iff₀ (by linarith : (0:ℝ) < L₀)]
      linarith [hK]
    linarith [h1, hβ]
  by_cases hquad : χ^2 = 1
  · by_cases hγ : γ = 0
    · -- Siegel: the real zero of a quadratic character
      subst hγ
      simp only [Complex.ofReal_zero, zero_mul, add_zero] at hzero
      by_cases hN3 : 3 ≤ N
      · have hβ1 : β < 1 := by
          by_contra hβ'
          push_neg at hβ'
          have hre : (1:ℝ) ≤ (((β:ℝ):ℂ)).re := by
            rw [Complex.ofReal_re]
            linarith
          exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) hre hzero
        have h1 := hc₃ N hN3 χ hquad hχ1 β hβ1 hzero
        apply hclose (c₃ * ((N:ℝ))^(-ε)) _ h1
        have h2 : c ≤ 20*c₃ := by
          rw [hcdef]
          exact le_trans (min_le_right _ _) (min_le_left _ _)
        have h3 : 20*c₃ ≤ c₃*L₀ := by nlinarith [hc₃0, hL20]
        have h4 := mul_le_mul_of_nonneg_right (le_trans h2 h3) hNe0.le
        have h5 : (c₃*L₀)*((N:ℝ))^(-ε) = (c₃*((N:ℝ))^(-ε))*L₀ := by ring
        linarith [h4, h5.le, h5.ge]
      · -- no nontrivial character below modulus 3
        push_neg at hN3
        exfalso
        apply hχ1
        have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
        interval_cases N
        · -- N = 1
          apply MulChar.ext
          intro a
          have ha : ∀ b : (ZMod 1)ˣ, b = 1 := by decide
          rw [ha a]
          simp
        · -- N = 2
          apply MulChar.ext
          intro a
          have ha : ∀ b : (ZMod 2)ˣ, b = 1 := by decide
          rw [ha a]
          simp
    · -- quadratic, off the real axis
      have h1 := hC₂ N χ hχ1 hquad β γ hγ hzero
      rw [← hL₀def] at h1
      apply hclose (1/(C₂*L₀)) _ h1
      have h2 : c ≤ 1/C₂ := by
        rw [hcdef]
        exact le_trans (min_le_left _ _) (min_le_right _ _)
      have h3 : c*((N:ℝ))^(-ε) ≤ c := by nlinarith [hNe1, hNe0.le, hc0]
      have hC₂0 : C₂ ≠ 0 := by linarith
      have hL₀ne : L₀ ≠ 0 := by linarith
      have h4 : (1/(C₂*L₀))*L₀ = 1/C₂ := by
        field_simp
      linarith [h2, h3, h4.le, h4.ge]
  · -- non-quadratic: de la Vallée-Poussin
    have h1 := hC₁ N χ hχ1 hquad β γ hzero
    rw [← hL₀def] at h1
    apply hclose (1/(335*(1360+C₁)*L₀)) _ h1
    have h2 : c ≤ 1/(335*(1360+C₁)) := by
      rw [hcdef]
      exact le_trans (min_le_left _ _) (min_le_left _ _)
    have h3 : c*((N:ℝ))^(-ε) ≤ c := by nlinarith [hNe1, hNe0.le, hc0]
    have hden : (335:ℝ)*(1360+C₁) ≠ 0 := by nlinarith [hC₁1]
    have hL₀ne : L₀ ≠ 0 := by linarith
    have h4 : (1/(335*(1360+C₁)*L₀))*L₀ = 1/(335*(1360+C₁)) := by
      field_simp
    linarith [h2, h3, h4.le, h4.ge]

end OMA.R_erdos_689_R1_H3_R1_H2_R1_H2_R1
