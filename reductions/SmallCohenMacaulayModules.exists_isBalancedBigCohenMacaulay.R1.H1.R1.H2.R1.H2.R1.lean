import OMAReductions.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1_H2_R1
import Mathlib

-- Equal-characteristic 0 power-series descent: 2-stage reduction (Artin approximation + spread-out)
-- Reference: google-deepmind/formal-papers (PaperLib.RingTheory.BigCohenMacaulay.{ArtinApprox,EquicharZeroDescent})
-- Credit: @Oceanswave

/-!
# Equal-Characteristic 0 Power-Series Descent: 2-Stage Reduction

We decompose `OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1_H2_R1.H2`
into two classical stages:

1. `H1`: Artin approximation for algebraic power series over a characteristic-`0` field `k`:
   any formal power series solution `y : Fin n -> MvPowerSeries (Fin d) k` to a finite system
   of polynomial equations over `k[X_0, ..., X_{d-1}]` can be approximated modulo
   `maximalIdeal ^ c` by a solution `a` whose entries are algebraic over `k[X_0, ..., X_{d-1}]`.
2. `H2`: Spread-out descent for algebraic power series solutions over a characteristic-`0`
   field `k`: all coefficients of finitely many algebraic power series lie in a finitely
   generated `ℤ`-subring `A_0 ⊆ k` in which a nonzero coefficient of `a ν_0` is invertible,
   and reducing modulo a maximal ideal yields a finite-field solution in prime characteristic.
-/

namespace OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1_H2_R1_H2_R1

open IsLocalRing

/-- Artin approximation for algebraic power series over a field of characteristic `0`. -/
def H1 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (d m n : ℕ)
    (F : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin d) k))
    (y : Fin n → MvPowerSeries (Fin d) k),
    (∀ i : Fin m,
      MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y (F i) = 0) →
    ∀ c : ℕ, ∃ a : Fin n → MvPowerSeries (Fin d) k,
      (∀ j : Fin n, IsAlgebraic (MvPolynomial (Fin d) k) (a j)) ∧
      (∀ i : Fin m,
        MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom a (F i) = 0) ∧
      (∀ j : Fin n,
        a j - y j ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ c)

/-- Spread-out descent from algebraic power series in characteristic `0` to prime characteristic. -/
def H2 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (d m n : ℕ) (ν₀ : Fin n)
    (F : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin d) ℤ))
    (a : Fin n → MvPowerSeries (Fin d) k),
    (∀ j : Fin n, IsAlgebraic (MvPolynomial (Fin d) k) (a j)) →
    (∀ i : Fin m,
      MvPolynomial.eval₂
        (MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.map (Int.castRingHom k)))
        a (F i) = 0) →
    a ν₀ ≠ 0 →
    ∃ (p : ℕ) (_ : p.Prime) (kp : Type) (_ : Field kp) (_ : CharP kp p)
      (yp : Fin n → MvPowerSeries (Fin d) kp),
      (∀ i : Fin m,
        MvPolynomial.eval₂
          (MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.map (Int.castRingHom kp)))
          yp (F i) = 0) ∧
      yp ν₀ ≠ 0

theorem main : H1 → H2 →
    OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k _ _ d m n ν₀ F y hy hynz
  have hcoeff_zero : ∀ (c : ℕ) (f : MvPowerSeries (Fin d) k),
      f ∈ maximalIdeal (MvPowerSeries (Fin d) k) ^ c →
      ∀ β : Fin d →₀ ℕ, β.degree < c → MvPowerSeries.coeff β f = 0 := by
    intro c
    induction c with
    | zero =>
      intro f _ β hβ
      omega
    | succ s ih =>
      intro f hf
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf ?_ ?_
      · intro p hp q hq β hβ
        have hq0 : MvPowerSeries.constantCoeff q = 0 := by
          have hnu : ¬ IsUnit q := (IsLocalRing.mem_maximalIdeal q).mp hq
          by_contra hne
          exact hnu (MvPowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hne))
        rw [MvPowerSeries.coeff_mul]
        apply Finset.sum_eq_zero
        intro pair hpair
        have hsum : pair.1 + pair.2 = β := Finset.HasAntidiagonal.mem_antidiagonal.mp hpair
        by_cases h2 : pair.2 = 0
        · rw [h2, MvPowerSeries.coeff_zero_eq_constantCoeff, hq0, mul_zero]
        · have hdeg2 : 1 ≤ pair.2.degree := by
            obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr h2
            have hpos : 0 < pair.2 i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
            have hle_sum : pair.2 i ≤ pair.2.sum (fun _ m ↦ m) :=
              Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
            exact Nat.succ_le_of_lt (lt_of_lt_of_le hpos hle_sum)
          have hdeg_add : pair.1.degree + pair.2.degree = β.degree := by
            rw [← hsum, map_add]
          have hdeg1 : pair.1.degree < s := by omega
          rw [ih p hp pair.1 hdeg1, zero_mul]
      · intro g₁ g₂ h₁ h₂ β hβ
        rw [map_add, h₁ β hβ, h₂ β hβ, add_zero]
  have hex : ∃ α₀ : Fin d →₀ ℕ, MvPowerSeries.coeff α₀ (y ν₀) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    exact hynz (MvPowerSeries.ext hnone)
  obtain ⟨α₀, hα₀⟩ := hex
  let ι : MvPolynomial (Fin d) ℤ →+* MvPolynomial (Fin d) k :=
    MvPolynomial.map (Int.castRingHom k)
  let Fk : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin d) k) :=
    fun i ↦ MvPolynomial.map ι (F i)
  have hyk : ∀ i : Fin m,
      MvPolynomial.eval₂ MvPolynomial.coeToMvPowerSeries.ringHom y (Fk i) = 0 := by
    intro i
    dsimp only [Fk]
    rw [MvPolynomial.eval₂_map]
    exact hy i
  obtain ⟨a, ha_alg, ha_sol, ha_sub⟩ := h1 k d m n Fk y hyk (α₀.degree + 1)
  have ha_sol_int : ∀ i : Fin m,
      MvPolynomial.eval₂
        (MvPolynomial.coeToMvPowerSeries.ringHom.comp (MvPolynomial.map (Int.castRingHom k)))
        a (F i) = 0 := by
    intro i
    have h := ha_sol i
    dsimp only [Fk] at h
    rwa [MvPolynomial.eval₂_map] at h
  have ha_nz : a ν₀ ≠ 0 := by
    intro h0
    have hdiff := hcoeff_zero (α₀.degree + 1) (a ν₀ - y ν₀) (ha_sub ν₀) α₀ (Nat.lt_succ_self _)
    rw [h0, zero_sub, map_neg, neg_eq_zero] at hdiff
    exact hα₀ hdiff
  exact h2 k d m n ν₀ F a ha_alg ha_sol_int ha_nz

end OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H1_R1_H2_R1_H2_R1
