import OMAReductions.R_oeis_a268343_R1
import Mathlib

open Filter

namespace A7BRoeis_a268343_R1_H1

theorem ratio (X Y : ℕ → ℕ) (c d : ℤ) (hc : 0 < c)
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ x ≥ N,
      ((k : ℤ) + 1) * |c * ((X x : ℕ) : ℤ) - d * ((Y x : ℕ) : ℤ)| < c * ((Y x : ℕ) : ℤ)) :
    Tendsto (fun x => (X x : ℝ) / (Y x : ℝ)) atTop (nhds ((d : ℝ) / (c : ℝ))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun x hx => ?_⟩
  have h1 := hN x hx
  have hk0 : (0 : ℤ) ≤ ((k : ℤ) + 1) * |c * (X x : ℤ) - d * (Y x : ℤ)| := by positivity
  have hY : (0 : ℤ) < (Y x : ℤ) := by
    have h2 : 0 < c * (Y x : ℤ) := by linarith
    exact pos_of_mul_pos_right h2 hc.le
  have hR : ((k : ℝ) + 1) * |(c : ℝ) * (X x : ℝ) - d * (Y x : ℝ)| < c * (Y x : ℝ) := by
    exact_mod_cast h1
  have hYr : (0 : ℝ) < (Y x : ℝ) := by exact_mod_cast hY
  have hcr : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hcY : (0 : ℝ) < c * Y x := mul_pos hcr hYr
  rw [Real.dist_eq]
  have e : (X x : ℝ) / Y x - d / c = (c * X x - d * Y x) / (c * Y x) := by
    field_simp
  rw [e, abs_div, abs_of_pos hcY, div_lt_iff₀ hcY]
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk' : 1 < ε * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ hk1] at hk
    linarith
  have e1 : ε * (((k : ℝ) + 1) * |(c : ℝ) * X x - d * Y x|) < ε * (c * Y x) :=
    mul_lt_mul_of_pos_left hR hε
  have e2 : |(c : ℝ) * X x - d * Y x| ≤ ε * ((k : ℝ) + 1) * |(c : ℝ) * X x - d * Y x| := by
    have := abs_nonneg ((c : ℝ) * X x - d * Y x)
    nlinarith
  nlinarith

end A7BRoeis_a268343_R1_H1

open A7BRoeis_a268343_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a268343_R1.H1 := by
  intro h
  have := ratio (fun x => OMA.S_oeis_a268343.hermitCount x) (fun x => Nat.primeCounting x) 4 1
    (by norm_num) h
  convert this using 2
  norm_num
