-- SPDX-License-Identifier: Apache-2.0
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# Reduction of the minimal model of 234446.a1

The elliptic curve has Weierstrass coefficients `[1, -1, 0, -79, 289]`.
These certificates prove minimality at every finite place and verify the
tangent cones at both singular primes. They provide the arithmetic inputs to the positive sign
of the functional equation for this semistable curve. In particular that
sign forces the odd derivatives of the completed L-function to vanish.
The local root-number formula and the complex second derivative are outside
this certificate.

Curve and local data: https://www.lmfdb.org/EllipticCurve/Q/234446/a/1
-/

namespace LeftToSolve.BSD

open WeierstrassCurve

def model234446Int : WeierstrassCurve ℤ := ⟨1, -1, 0, -79, 289⟩

def model234446Mod (p : ℕ) : WeierstrassCurve (ZMod p) :=
  model234446Int.map (Int.castRingHom (ZMod p))

theorem model234446_discriminant : model234446Int.Δ = 4 * 117223 := by decide

theorem model234446_c4 : model234446Int.c₄ = 3801 := by decide

theorem model234446_invariants_coprime : IsCoprime model234446Int.c₄ model234446Int.Δ := by
  exact ⟨29113, -236, by decide⟩

open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum in
/-- The model remains minimal over the fraction field of any discrete valuation ring.
Its coprime invariants ensure that either `Δ` or `c₄` is a unit at the place. -/
theorem model234446_minimal (R K : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Field K] [Algebra R K] [IsFractionRing R K] :
    IsMinimal R ((model234446Int.map (Int.castRingHom R)).baseChange K) := by
  let M := model234446Int.map (Int.castRingHom R)
  let W := M.baseChange K
  let P := maximalIdeal R
  let v := P.valuation K
  have hcop : IsCoprime M.c₄ M.Δ := by
    change IsCoprime (model234446Int.map _).c₄ (model234446Int.map _).Δ
    rw [map_c₄, map_Δ]
    exact model234446_invariants_coprime.map (Int.castRingHom R)
  have hunit : v W.Δ = 1 ∨ v W.c₄ = 1 := by
    have hΔ : W.Δ = algebraMap R K M.Δ := M.map_Δ _
    have hc₄ : W.c₄ = algebraMap R K M.c₄ := M.map_c₄ _
    change P.valuation K W.Δ = 1 ∨ P.valuation K W.c₄ = 1
    rw [hΔ, hc₄, valuation_eq_one_iff_notMem, valuation_eq_one_iff_notMem]
    by_contra! both
    obtain ⟨a, b, combination⟩ := hcop
    have hOne : (1 : R) ∈ P.asIdeal := by
      rw [← combination]
      exact P.asIdeal.add_mem (P.asIdeal.mul_mem_left a both.2) (P.asIdeal.mul_mem_left b both.1)
    exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hOne isUnit_one)
  have hW : IsIntegral R W := ⟨M, rfl⟩
  change IsMinimal R W
  refine ⟨⟨by simpa only [one_smul] using hW, ?_⟩⟩
  intro C hC _
  simp only [one_smul]
  change (valuation_Δ_aux R (C • W)).val ≤ (valuation_Δ_aux R W).val
  rw [valuation_Δ_aux_eq_of_isIntegral R (C • W) (hW := hC),
    valuation_Δ_aux_eq_of_isIntegral R W (hW := hW)]
  change v (C • W).Δ ≤ v W.Δ
  rcases hunit with hΔ | hc₄
  · rw [hΔ]
    have hBound := (valuation_Δ_aux R (C • W)).2
    rw [valuation_Δ_aux_eq_of_isIntegral R (C • W) (hW := hC)] at hBound
    exact hBound
  · have hC₄ : v (C • W).c₄ ≤ 1 := by
      obtain ⟨U, hU⟩ := hC.integral
      change P.valuation K (C • W).c₄ ≤ 1
      rw [hU, baseChange, map_c₄]
      exact P.valuation_le_one U.c₄
    rw [variableChange_c₄, map_mul, map_pow, hc₄, mul_one] at hC₄
    have hu : v (↑(C.u⁻¹) : K) ≤ 1 := by
      by_contra! h
      exact (not_lt_of_ge hC₄) (one_lt_pow₀ h (by decide))
    rw [variableChange_Δ, map_mul, map_pow]
    exact mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hu)

theorem prime117223 : Nat.Prime 117223 := by norm_num

theorem model234446_mod_isElliptic_iff (p : ℕ) [Fact p.Prime] :
    (model234446Mod p).IsElliptic ↔ p ≠ 2 ∧ p ≠ 117223 := by
  have hp : p.Prime := Fact.out
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  change (model234446Int.map (Int.castRingHom (ZMod p))).Δ ≠ 0 ↔ _
  rw [map_Δ, model234446_discriminant]
  change ¬ (((4 * 117223 : ℤ) : ZMod p) = 0) ↔ _
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcast : ((p : ℤ) ∣ (4 : ℤ) * 117223) ↔ p ∣ 2 * 2 * 117223 := by
    norm_cast
  rw [hcast, hp.dvd_mul, hp.dvd_mul, or_self,
    (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two),
    (Nat.prime_dvd_prime_iff_eq hp prime117223), not_or]

private theorem translateNode {R : Type*} [CommRing R] (x₀ y₀ x y : R)
    (hF : y₀ ^ 2 + x₀ * y₀ - (x₀ ^ 3 - x₀ ^ 2 - 79 * x₀ + 289) = 0)
    (hX : y₀ - (3 * x₀ ^ 2 - 2 * x₀ - 79) = 0)
    (hY : 2 * y₀ + x₀ = 0) :
    (y + y₀) ^ 2 + (x + x₀) * (y + y₀) -
      ((x + x₀) ^ 3 - (x + x₀) ^ 2 - 79 * (x + x₀) + 289) =
    y ^ 2 + x * y - ((3 * x₀ - 1) * x ^ 2 + x ^ 3) := by
  linear_combination hF + x * hX + y * hY

/-- Translating the node at `(0, 1)` gives the nonsplit tangent cone over `𝔽₂`. -/
theorem model234446_mod_two_node (x y : ZMod 2) :
    (model234446Mod 2).toAffine.Equation x (y + 1) ↔
      y ^ 2 + x * y + x ^ 2 = x ^ 3 := by
  rw [Affine.equation_iff']
  change (y + (1 : ZMod 2)) ^ 2 + 1 * x * (y + 1) + 0 * (y + 1) -
    (x ^ 3 + (-1) * x ^ 2 + (-79) * x + 289) = 0 ↔ _
  simp only [one_mul, zero_mul, add_zero, neg_mul, ← sub_eq_add_neg]
  have h := translateNode (0 : ZMod 2) 1 x y (by decide) (by decide) (by decide)
  rw [show (y + 1) ^ 2 + x * (y + 1) - (x ^ 3 - x ^ 2 - 79 * x + 289) =
    y ^ 2 + x * y + x ^ 2 - x ^ 3 by
    calc
      _ = y ^ 2 + x * y - ((3 * (0 : ZMod 2) - 1) * x ^ 2 + x ^ 3) := by
        simpa only [add_zero] using h
      _ = _ := by ring, sub_eq_zero]

theorem model234446_mod_two_tangent_no_root (m : ZMod 2) : m ^ 2 + m + 1 ≠ 0 := by
  revert m
  decide

/-- Translating the other node exhibits both finite-field tangent lines explicitly. -/
theorem model234446_mod_117223_node (x y : ZMod 117223) :
    (model234446Mod 117223).toAffine.Equation (x + 7592) (y + 113427) ↔
      (y - 16587 * x) * (y - 100635 * x) = x ^ 3 := by
  rw [Affine.equation_iff']
  change (y + (113427 : ZMod 117223)) ^ 2 + 1 * (x + 7592) * (y + 113427) +
    0 * (y + 113427) - ((x + 7592) ^ 3 + (-1) * (x + 7592) ^ 2 +
      (-79) * (x + 7592) + 289) = 0 ↔ _
  simp only [one_mul, zero_mul, add_zero, neg_mul, ← sub_eq_add_neg]
  rw [translateNode (7592 : ZMod 117223) 113427 x y (by decide) (by decide) (by decide)]
  have hsum : (16587 : ZMod 117223) + 100635 = -1 := by decide
  have hprod : (16587 : ZMod 117223) * 100635 = -(3 * 7592 - 1) := by decide
  have h : (y - 16587 * x) * (y - 100635 * x) = y ^ 2 + x * y - (3 * 7592 - 1) * x ^ 2 := by
    linear_combination -(x * y) * hsum + x ^ 2 * hprod
  rw [h, sub_add_eq_sub_sub, sub_eq_zero]

theorem model234446_mod_117223_tangents_distinct :
    (16587 : ZMod 117223) ≠ 100635 := by decide

end LeftToSolve.BSD
