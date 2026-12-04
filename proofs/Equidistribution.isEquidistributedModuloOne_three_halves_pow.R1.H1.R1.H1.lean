import OMAReductions.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H1_R1
import Mathlib

/-!
# Bridge step `Equidistribution.isEquidistributedModuloOne_three_halves_pow.R1.H1.R1.H1`

Credit: @MBimrose (owner). Prover: lead sw-664.12.10.

The parent reduction is identity-main (`main := fun h1 h2 => h1 h2`), so its advertised `H1` is the
transfer from the pure real cosine/sine bounds

  `∀ h k, 0 < h → ¬ 2 ∣ h → ¬ 3 ∣ h → 1 ≤ k → ∃ N₀, ∀ N ≥ N₀,
     k · |∑_{m<N} cos (2π h (3/2)^m)| ≤ N ∧ k · |∑_{m<N} sin (2π h (3/2)^m)| ≤ N`

to the complex Weyl Cesàro averages

  `∀ h, 0 < h → ¬ 2 ∣ h → ¬ 3 ∣ h → Tendsto (fun N => (∑_{m<N} exp (2π i h (3/2)^m)) / N) atTop (𝓝 0)`.

The transfer is real analysis:
1. `exp (x * I) = cos x + sin x * I` turns the complex sum into `C + S * I`;
2. `‖C + S * I‖ ≤ |C| + |S|` (via `Complex.norm_add_mul_I` and `sqrt (x^2+y^2) ≤ |x| + |y|`);
3. given `ε > 0` take `k = ⌈2/ε⌉₊ + 1`, so `k · |C| ≤ N` and `k · |S| ≤ N` give
   `‖(C + S*I)/N‖ ≤ (|C| + |S|)/N ≤ 2/k < ε`.
-/

namespace EquidistThreeHalves

open Filter
open scoped Topology

/-- `‖c + s * I‖ ≤ |c| + |s|` for real `c`, `s`. -/
theorem norm_add_mul_I_le (c s : ℝ) : ‖(c : ℂ) + (s : ℂ) * Complex.I‖ ≤ |c| + |s| := by
  rw [Complex.norm_add_mul_I]
  have hsq : c ^ 2 + s ^ 2 ≤ (|c| + |s|) ^ 2 := by
    nlinarith [abs_nonneg c, abs_nonneg s, sq_abs c, sq_abs s]
  have h1 : (0 : ℝ) ≤ Real.sqrt (c ^ 2 + s ^ 2) := Real.sqrt_nonneg _
  have h2 : Real.sqrt (c ^ 2 + s ^ 2) ^ 2 = c ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
  have h3 : (0 : ℝ) ≤ |c| + |s| := by positivity
  nlinarith

/-- `2 / (⌈2/ε⌉₊ + 1) < ε` for `ε > 0`. -/
theorem two_div_ceil_add_one_lt {ε : ℝ} (hε : 0 < ε) :
    2 / ((⌈2 / ε⌉₊ + 1 : ℕ) : ℝ) < ε := by
  have hkpos : (0 : ℝ) < ((⌈2 / ε⌉₊ + 1 : ℕ) : ℝ) := by positivity
  rw [div_lt_iff₀ hkpos]
  have h1 : 2 / ε ≤ (⌈2 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have h2 : (2 / ε) * ε = 2 := by field_simp
  push_cast
  nlinarith [h1, hε]

end EquidistThreeHalves

theorem OMA.solution :
    OMA.R_Equidistribution_isEquidistributedModuloOne_three_halves_pow_R1_H1_R1.H1 := by
  intro hsum h hh h2 h3
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, 1 ≤ k ∧ 2 / (k : ℝ) < ε :=
    ⟨⌈2 / ε⌉₊ + 1, by omega, EquidistThreeHalves.two_div_ceil_add_one_lt hε⟩
  obtain ⟨N₀, hN₀⟩ := hsum h k hh h2 h3 hk1
  refine ⟨max N₀ 1, ?_⟩
  intro N hN
  obtain ⟨hcos, hsin⟩ := hN₀ N (le_trans (le_max_left N₀ 1) hN)
  have hN1 : 1 ≤ N := le_trans (le_max_right N₀ 1) hN
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  -- split the complex exponential sum into cosine and sine sums
  set C : ℝ := ∑ m ∈ Finset.range N, Real.cos (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)
    with hC
  set S : ℝ := ∑ m ∈ Finset.range N, Real.sin (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m)
    with hS
  have hsplit : (∑ m ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ))) =
      (C : ℂ) + (S : ℂ) * Complex.I := by
    have hterm : ∀ m ∈ Finset.range N,
        Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ)) =
        ((Real.cos (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m) : ℝ) : ℂ) +
          ((Real.sin (2 * Real.pi * (h : ℝ) * (3 / 2 : ℝ) ^ m) : ℝ) : ℂ) * Complex.I := by
      intro m _
      rw [← Complex.exp_ofReal_mul_I]
      congr 1
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Complex.ofReal_sum,
      ← Finset.sum_mul, ← Complex.ofReal_sum, hC, hS]
  -- bound the norm of the average
  have hnorm : ‖(∑ m ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ))) /
      (N : ℂ)‖ ≤ 2 / (k : ℝ) := by
    rw [hsplit, norm_div, Complex.norm_natCast, div_le_iff₀ hNR]
    have h1 : ‖(C : ℂ) + (S : ℂ) * Complex.I‖ ≤ |C| + |S| :=
      EquidistThreeHalves.norm_add_mul_I_le C S
    have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
    have hCb : |C| ≤ (N : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hkpos]
      calc |C| * (k : ℝ) = (k : ℝ) * |C| := by ring
        _ ≤ (N : ℝ) := hcos
    have hSb : |S| ≤ (N : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hkpos]
      calc |S| * (k : ℝ) = (k : ℝ) * |S| := by ring
        _ ≤ (N : ℝ) := hsin
    have hsum2 : |C| + |S| ≤ 2 * (N : ℝ) / (k : ℝ) := by
      have h4 : (N : ℝ) / (k : ℝ) + (N : ℝ) / (k : ℝ) = 2 * (N : ℝ) / (k : ℝ) := by
        field_simp
        ring
      linarith
    calc ‖(C : ℂ) + (S : ℂ) * Complex.I‖ ≤ |C| + |S| := h1
      _ ≤ 2 * (N : ℝ) / (k : ℝ) := hsum2
      _ = 2 / (k : ℝ) * (N : ℝ) := by ring
  calc dist ((∑ m ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ))) /
      (N : ℂ)) 0
      = ‖(∑ m ∈ Finset.range N,
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (((3 / 2 : ℝ) ^ m : ℝ) : ℂ))) /
      (N : ℂ)‖ := by rw [dist_zero_right]
    _ ≤ 2 / (k : ℝ) := hnorm
    _ < ε := hk2
