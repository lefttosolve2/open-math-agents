import OMAReductions.R_Erdos604_erdos_604_variants_sqrt_log_R2
import Mathlib

/-!
# Pinned Isosceles-Energy Cauchy–Schwarz Reduction (`Erdos604.sqrt_log.R2.H2.R1`)

We deepen `OMA.R_Erdos604_erdos_604_variants_sqrt_log_R2.H2` (the algebraic-integer,
low-curve-concentration core of Erdős Problem 604 on pinned distinct distances `≫ n / √(log n)`)
via the **pinned isosceles-triple energy**:

For a finite planar set `B : Finset ℝ²`, let
`E_pin(B) = ∑ x ∈ B, ((B.erase x ×ˢ B.erase x).filter (fun p => dist p.1 x = dist p.2 x)).card`,
counting ordered triples `(x, y, z)` of points in `B` with `y ≠ x`, `z ≠ x`, and `dist y x = dist z x`.

1. **Pinned Energy Cauchy–Schwarz Bound (`H1`)**: for every `B : Finset ℝ²`,
   - at each pin `x ∈ B`, fiberwise Cauchy–Schwarz yields
     `(B.card - 1 : ℝ) ^ 2 ≤ (distinctDistancesFrom B x : ℝ) * (((B.erase x ×ˢ B.erase x).filter (fun p => dist p.1 x = dist p.2 x)).card : ℝ)`;
   - summing over all `x ∈ B` yields the global pinned-distance lower bound
     `(B.card : ℝ) * ((B.card - 1 : ℕ) : ℝ) ^ 2 ≤ ((B.sup (distinctDistancesFrom B) : ℕ) : ℝ) * (E_pin(B) : ℝ)`.
2. **Pinned Isosceles-Energy Upper Bound Core (`H2`)**: reduces the pinned distinct distances
   lower bound `C * n / √(log n) ≤ B.sup (distinctDistancesFrom B)` to showing that every
   algebraic-integer, curve-unconcentrated `n`-point planar set satisfies
   `E_pin(B) ≤ K * n ^ 2 * √(log n)`.
-/

namespace OMA.R_Erdos604_erdos_604_variants_sqrt_log_R2_H2_R1

open Finset Filter Polynomial
open scoped EuclideanGeometry Classical

/-- Pinned-distance Cauchy–Schwarz inequality relating `B.sup (distinctDistancesFrom B)` to
the pinned isosceles-triple energy `E_pin(B)`. -/
def H1 : Prop :=
  ∀ B : Finset ℝ²,
    (∀ x ∈ B,
      (((B.card - 1 : ℕ) : ℝ) ^ 2 ≤
        (distinctDistancesFrom B x : ℝ) *
          ((((B.erase x ×ˢ B.erase x).filter (fun p => dist p.1 x = dist p.2 x)).card : ℕ) : ℝ))) ∧
    ((B.card : ℝ) * ((B.card - 1 : ℕ) : ℝ) ^ 2 ≤
      ((B.sup (distinctDistancesFrom B) : ℕ) : ℝ) *
        ((∑ x ∈ B, ((B.erase x ×ˢ B.erase x).filter
          (fun p => dist p.1 x = dist p.2 x)).card : ℕ) : ℝ))

/-- Core: pinned isosceles-triple energy upper bound `E_pin(B) ≤ K * n ^ 2 * √(log n)` for
algebraic-integer planar configurations with bounded algebraic-curve concentration. -/
def H2 : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∀ B : Finset ℝ², B.card = n →
    (∀ b ∈ B, ∀ i : Fin 2, IsIntegral ℤ (b i)) →
    (∀ x ∈ B, ∀ (m : ℕ) (P Q : Fin m → ℝ[X]) (S : Finset ℝ²),
      (∀ i, 0 < (P i).degree ∨ 0 < (Q i).degree) → S ⊆ B.erase x →
      (∀ y ∈ S, ∃ (i : Fin m) (t : ℝ), y = (!₂[(P i).eval t, (Q i).eval t] : ℝ²)) →
      (S.card : ℝ) ≤ ((2 * ∑ i, max (P i).natDegree (Q i).natDegree : ℕ) : ℝ) *
        ((n : ℝ) / (n : ℝ).log.sqrt)) →
    ((∑ x ∈ B, ((B.erase x ×ˢ B.erase x).filter
      (fun p => dist p.1 x = dist p.2 x)).card : ℕ) : ℝ) ≤
      K * (n : ℝ) ^ 2 * (n : ℝ).log.sqrt

theorem main : H1 → H2 → OMA.R_Erdos604_erdos_604_variants_sqrt_log_R2.H2 := by
  intro h1 ⟨K, hK, h2⟩
  refine ⟨1 / (4 * K), by positivity, ?_⟩
  filter_upwards [h2, eventually_ge_atTop (2 : ℕ)] with n hn hn2 B hcard hint hcurve
  have hE : ((∑ x ∈ B, ((B.erase x ×ˢ B.erase x).filter
      (fun p => dist p.1 x = dist p.2 x)).card : ℕ) : ℝ) ≤
      K * (n : ℝ) ^ 2 * (n : ℝ).log.sqrt := hn B hcard hint hcurve
  have hcs := (h1 B).2
  rw [hcard] at hcs
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog_pos : 0 < (n : ℝ).log := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hsqrt_pos : 0 < (n : ℝ).log.sqrt := Real.sqrt_pos.mpr hlog_pos
  have hhalf : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
    have hnat : n ≤ 2 * (n - 1) := by omega
    have hreal : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hsq : (n : ℝ) ^ 2 / 4 ≤ ((n - 1 : ℕ) : ℝ) ^ 2 := by
    have h1' : ((n : ℝ) / 2) ^ 2 ≤ ((n - 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hhalf 2
    linarith
  have hsup_nonneg : (0 : ℝ) ≤ ((B.sup (distinctDistancesFrom B) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcomb : (n : ℝ) ^ 3 / 4 ≤
      ((B.sup (distinctDistancesFrom B) : ℕ) : ℝ) * (K * (n : ℝ) ^ 2 * (n : ℝ).log.sqrt) := by
    calc (n : ℝ) ^ 3 / 4
        = (n : ℝ) * ((n : ℝ) ^ 2 / 4) := by ring
      _ ≤ (n : ℝ) * ((n - 1 : ℕ) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq hn_pos.le
      _ ≤ ((B.sup (distinctDistancesFrom B) : ℕ) : ℝ) *
          ((∑ x ∈ B, ((B.erase x ×ˢ B.erase x).filter
            (fun p => dist p.1 x = dist p.2 x)).card : ℕ) : ℝ) := hcs
      _ ≤ ((B.sup (distinctDistancesFrom B) : ℕ) : ℝ) * (K * (n : ℝ) ^ 2 * (n : ℝ).log.sqrt) :=
          mul_le_mul_of_nonneg_left hE hsup_nonneg
  have hden_pos : 0 < 4 * K * (n : ℝ) ^ 2 * (n : ℝ).log.sqrt := by positivity
  rw [div_mul_div_comm, one_mul, div_le_iff₀ (by positivity : 0 < 4 * K * (n : ℝ).log.sqrt)]
  have hmul : (n : ℝ) ^ 3 ≤
      ((B.sup (distinctDistancesFrom B) : ℕ) : ℝ) * (4 * K * (n : ℝ).log.sqrt) * (n : ℝ) ^ 2 := by
    linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  nlinarith

end OMA.R_Erdos604_erdos_604_variants_sqrt_log_R2_H2_R1
