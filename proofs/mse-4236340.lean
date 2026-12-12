import OMAStatements.S_mse_4236340
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4236340.main := by
  rintro ⟨L, hL⟩
  have t6 : Filter.Tendsto (fun k : ℕ => 6 * k) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  have t63 : Filter.Tendsto (fun k : ℕ => 6 * k + 3) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  have e1 : ∀ k : ℕ, Real.cos (Real.pi * ((6 * k : ℕ) : ℝ) / 3) = 1 := by
    intro k
    rw [show Real.pi * ((6 * k : ℕ) : ℝ) / 3 = (k : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact Real.cos_nat_mul_two_pi k
  have e2 : ∀ k : ℕ, Real.cos (Real.pi * ((6 * k + 3 : ℕ) : ℝ) / 3) = -1 := by
    intro k
    rw [show Real.pi * ((6 * k + 3 : ℕ) : ℝ) / 3 = (k : ℝ) * (2 * Real.pi) + Real.pi by push_cast; ring,
      Real.cos_add_pi, Real.cos_nat_mul_two_pi]
  have h1 := hL.comp t6
  have h2 := hL.comp t63
  have l1 : L = 1 := tendsto_nhds_unique (h1.congr (fun k => e1 k)) tendsto_const_nhds
  have l2 : L = -1 := tendsto_nhds_unique (h2.congr (fun k => e2 k)) tendsto_const_nhds
  rw [l1] at l2
  norm_num at l2
