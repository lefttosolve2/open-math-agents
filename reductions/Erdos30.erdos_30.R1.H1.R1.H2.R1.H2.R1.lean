import OMAReductions.R_Erdos30_erdos_30_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.Chebyshev

/-!
# Sub-Legendre `Chebyshev.psi` Growth (`Erdos30.R1.H1.R1.H2.R1.H2`): Exact `θ → ψ` Transfer & `ε = 1/4` Split

Reduces `OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1.H2` (for every `0 < ε < 1/2`, eventually
`Chebyshev.psi (n - n^ε) < Chebyshev.psi n`) by proving unconditionally:

1. **Exact `θ → ψ` strict-growth transfer (`psi_lt_of_theta_lt`)**: For any `0 ≤ x ≤ y`,
   `Chebyshev.theta x < Chebyshev.theta y → Chebyshev.psi x < Chebyshev.psi y` (extracting a prime
   `p ∈ (x, y]` with `Λ(p) = log p > 0` in `Finset.Ioc 0 ⌊y⌋₊ \ Finset.Ioc 0 ⌊x⌋₊`).
2. **Exponent split at `ε = 1/4`**:
   - `H1`: Upper sub-Legendre band `1/4 < ε < 1/2`: eventually
     `Chebyshev.theta (n - n^ε) < Chebyshev.theta n`.
   - `H2`: Deep Cramér-type band `0 < ε ≤ 1/4`: eventually
     `Chebyshev.theta (n - n^ε) < Chebyshev.theta n`.
-/

namespace OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1_H2_R1

open Filter

/-- Upper sub-Legendre band (`1/4 < ε < 1/2`): eventually `Chebyshev.theta (n - n^ε) < Chebyshev.theta n`. -/
def H1 : Prop :=
  ∀ ε : ℝ, (1 : ℝ) / 4 < ε → ε < (1 : ℝ) / 2 → ∀ᶠ n : ℕ in Filter.atTop,
    Chebyshev.theta ((n : ℝ) - (n : ℝ) ^ ε) < Chebyshev.theta (n : ℝ)

/-- Deep Cramér-type band (`0 < ε ≤ 1/4`): eventually `Chebyshev.theta (n - n^ε) < Chebyshev.theta n`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ (1 : ℝ) / 4 → ∀ᶠ n : ℕ in Filter.atTop,
    Chebyshev.theta ((n : ℝ) - (n : ℝ) ^ ε) < Chebyshev.theta (n : ℝ)

section Proof

private lemma exists_prime_of_theta_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hlt : Chebyshev.theta x < Chebyshev.theta y) :
    ∃ p : ℕ, p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ y := by
  by_contra hno
  push Not at hno
  have hsub : (Finset.Iic ⌊y⌋₊).filter Nat.Prime ⊆ (Finset.Iic ⌊x⌋₊).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Iic] at hp ⊢
    refine ⟨?_, hp.2⟩
    have hpy : (p : ℝ) ≤ y := (Nat.cast_le.mpr hp.1).trans (Nat.floor_le (hx.trans hxy))
    have hpx : (p : ℝ) ≤ x := by
      by_contra hgt
      push Not at hgt
      exact absurd hpy (not_le.mpr (hno p hp.2 hgt))
    exact Nat.le_floor hpx
  have hle : Chebyshev.theta y ≤ Chebyshev.theta x := by
    unfold Chebyshev.theta
    refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ => ?_
    have hpr : p.Prime := (Finset.mem_filter.mp hp).2
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.one_le
    exact Real.log_nonneg hp1
  linarith

private lemma psi_lt_of_theta_lt {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hlt : Chebyshev.theta x < Chebyshev.theta y) :
    Chebyshev.psi x < Chebyshev.psi y := by
  obtain ⟨p, hp, hpx, hpy⟩ := exists_prime_of_theta_lt hx hxy hlt
  have hpx_nat : ⌊x⌋₊ < p := Nat.floor_lt hx |>.mpr hpx
  have hpy_nat : p ≤ ⌊y⌋₊ := Nat.le_floor hpy
  have hp_mem : p ∈ Finset.Ioc 0 ⌊y⌋₊ := Finset.mem_Ioc.mpr ⟨hp.pos, hpy_nat⟩
  have hp_not : p ∉ Finset.Ioc 0 ⌊x⌋₊ := by
    simp only [Finset.mem_Ioc, not_and, not_le]
    intro _; exact hpx_nat
  have hsub : insert p (Finset.Ioc 0 ⌊x⌋₊) ⊆ Finset.Ioc 0 ⌊y⌋₊ := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact hp_mem
    · have hk1 := Finset.mem_Ioc.mp hk'
      exact Finset.mem_Ioc.mpr ⟨hk1.1, hk1.2.trans (Nat.floor_mono hxy)⟩
  have hΛp : (0 : ℝ) < ArithmeticFunction.vonMangoldt p := by
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    exact Real.log_pos (by exact_mod_cast hp.one_lt)
  unfold Chebyshev.psi
  have hsum_le : ∑ k ∈ insert p (Finset.Ioc 0 ⌊x⌋₊), ArithmeticFunction.vonMangoldt k ≤
      ∑ k ∈ Finset.Ioc 0 ⌊y⌋₊, ArithmeticFunction.vonMangoldt k :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
  rw [Finset.sum_insert hp_not] at hsum_le
  linarith

private lemma eventually_psi_of_theta {ε : ℝ} (hε : ε < (1 : ℝ) / 2)
    (hθ : ∀ᶠ n : ℕ in Filter.atTop,
      Chebyshev.theta ((n : ℝ) - (n : ℝ) ^ ε) < Chebyshev.theta (n : ℝ)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      Chebyshev.psi ((n : ℝ) - (n : ℝ) ^ ε) < Chebyshev.psi (n : ℝ) := by
  filter_upwards [hθ, Filter.eventually_ge_atTop (1 : ℕ)] with n hlt hn1
  have hnR1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hpow_le : (n : ℝ) ^ ε ≤ (n : ℝ) := by
    calc (n : ℝ) ^ ε ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hnR1 (by linarith)
      _ = (n : ℝ) := Real.rpow_one _
  have hx : (0 : ℝ) ≤ (n : ℝ) - (n : ℝ) ^ ε := by linarith
  have hxy : (n : ℝ) - (n : ℝ) ^ ε ≤ (n : ℝ) := by
    have : (0 : ℝ) ≤ (n : ℝ) ^ ε := by positivity
    linarith
  exact psi_lt_of_theta_lt hx hxy hlt

end Proof

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1.H2 := by
  intro hhi hlo ε hε_pos hε_half
  by_cases h14 : (1 : ℝ) / 4 < ε
  · exact eventually_psi_of_theta hε_half (hhi ε h14 hε_half)
  · push Not at h14
    exact eventually_psi_of_theta hε_half (hlo ε hε_pos h14)

end OMA.R_Erdos30_erdos_30_R1_H1_R1_H2_R1_H2_R1
