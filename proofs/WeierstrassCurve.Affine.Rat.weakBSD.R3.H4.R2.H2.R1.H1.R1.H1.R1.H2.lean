import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H1_R1
import Mathlib

open Filter
open scoped Topology
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H1_R1.H2 := by
  intro Λ B ε hr hB
  have h₁ : ∀ᶠ z : ℂ in 𝓝 1, 0 < z.re :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have h₂ : ∀ᶠ z : ℂ in 𝓝 1, z.re < 2 :=
    (isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by norm_num)
  filter_upwards [h₁, h₂] with z hz hz'
  have ht : 0 < (2-z).re := by simp; linarith
  rw [← hB _ ht, ← hB _ hz, hr]
