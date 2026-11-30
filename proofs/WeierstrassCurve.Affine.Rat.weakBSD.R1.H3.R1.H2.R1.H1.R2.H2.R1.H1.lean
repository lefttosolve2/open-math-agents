import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2_H2_R1
import Mathlib

/-!
The twist exp(2πi n r) only depends on the fractional part of r, which is a lowest-terms fraction
a / c in [0, 1). On (0, 1) one has y ^ N ≤ y ^ p for the natural number N = ⌈p⌉₊, so the
polynomial bound with exponent N gives the big-O bound with exponent p near 0.
-/

namespace WeakBSDCuspBridge

open Complex

theorem twist_periodic (n : ℕ) (r : ℚ) :
    cexp (2 * Real.pi * I * n * ((r : ℝ) : ℂ)) =
      cexp (2 * Real.pi * I * n * (((Int.fract r : ℚ) : ℝ) : ℂ)) := by
  have h : ((r : ℝ) : ℂ) = (((Int.fract r : ℚ) : ℝ) : ℂ) + ((⌊r⌋ : ℤ) : ℂ) := by
    have h1 := Int.fract_add_floor r
    have h2 : (r : ℝ) = ((Int.fract r : ℚ) : ℝ) + ((⌊r⌋ : ℤ) : ℝ) := by exact_mod_cast h1.symm
    rw [h2]
    push_cast
    ring
  rw [h, mul_add, Complex.exp_add]
  have h3 : cexp (2 * Real.pi * I * n * ((⌊r⌋ : ℤ) : ℂ)) = 1 := by
    have e : 2 * (Real.pi : ℂ) * I * n * ((⌊r⌋ : ℤ) : ℂ) =
        (((n : ℤ) * ⌊r⌋ : ℤ) : ℂ) * (2 * Real.pi * I) := by
      push_cast
      ring
    rw [e]
    exact Complex.exp_int_mul_two_pi_mul_I _
  rw [h3, mul_one]

theorem fract_data (r : ℚ) : ∃ a c : ℕ, 0 < c ∧ a < c ∧ Nat.Coprime a c ∧
    ((Int.fract r : ℚ) : ℝ) = (a : ℝ) / (c : ℝ) := by
  obtain ⟨q, hq⟩ : ∃ q : ℚ, q = Int.fract r := ⟨_, rfl⟩
  have h0 : 0 ≤ q := hq ▸ Int.fract_nonneg r
  have h1 : q < 1 := hq ▸ Int.fract_lt_one r
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr h0
  have hcast : ((q.num.toNat : ℕ) : ℤ) = q.num := Int.toNat_of_nonneg hn
  rw [← hq]
  refine ⟨q.num.toNat, q.den, q.den_pos, ?_, ?_, ?_⟩
  · have h2 : q.num < q.den := Rat.num_lt_denom_iff.mpr h1
    omega
  · have h3 := q.reduced
    have h4 : q.num.natAbs = q.num.toNat := by omega
    rwa [h4] at h3
  · have h5 : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := Rat.cast_def q
    rw [h5, ← hcast]
    push_cast
    rfl

end WeakBSDCuspBridge

open Complex in
theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R2_H2_R1.H1 := by
  intro h E _ r p
  obtain ⟨a, c, hc, hac, hcop, hfr⟩ := WeakBSDCuspBridge.fract_data r
  obtain ⟨C, hC0, hC⟩ := h E a c hc hac hcop ⌈p⌉₊
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with y hy
  rw [OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1.additiveKernel_ex.choose_spec]
  have key := hC y hy.1 hy.2
  have hle : y ^ ⌈p⌉₊ ≤ y ^ p := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hy.1 hy.2.le (Nat.le_ceil p)
  have heq : (∑' n : ℕ, (E.LFunction n : ℂ) *
        (cexp (2 * Real.pi * I * n * ((r : ℝ) : ℂ)) * (Real.exp (-(2 * Real.pi * n * y)) : ℂ))) =
      ∑' n : ℕ, (E.LFunction n : ℂ) *
        (cexp (2 * Real.pi * I * n * (((a : ℝ) / (c : ℝ) : ℝ) : ℂ)) *
          (Real.exp (-(2 * Real.pi * n * y)) : ℂ)) := by
    refine tsum_congr fun n => ?_
    rw [WeakBSDCuspBridge.twist_periodic n r, hfr]
  calc ‖∑' n : ℕ, (E.LFunction n : ℂ) *
        (cexp (2 * Real.pi * I * n * ((r : ℝ) : ℂ)) * (Real.exp (-(2 * Real.pi * n * y)) : ℂ))‖
      ≤ C * y ^ ⌈p⌉₊ := by rw [heq]; exact key
    _ ≤ C * y ^ p := by gcongr
    _ = C * ‖y ^ p‖ := by rw [Real.norm_of_nonneg (Real.rpow_nonneg hy.1.le p)]
