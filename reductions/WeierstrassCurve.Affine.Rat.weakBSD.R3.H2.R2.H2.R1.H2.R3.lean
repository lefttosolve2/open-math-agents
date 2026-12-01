import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R1.H2.R3 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Split the congruent-number Gaussian symbol vanishing statement by residue class modulo 8.
In main, squarefree n cannot satisfy n % 8 = 0 or n % 8 = 4 (since 4 divides n contradicts
Squarefree n), and the negative root-number classes n % 8 = 5, 6, 7 vanish directly from the
definition of the symbol. This leaves the three positive root-number Tunnell regimes:
- H1: even congruent numbers n % 8 = 2 (evaluated at cusp 1/8 on the diagonal axis).
- H2: odd congruent numbers n % 8 = 1 (evaluated at cusp 0 on the real axis).
- H3: odd congruent numbers n % 8 = 3 outside the excluded prime-factor family (evaluated at
  cusp 0 on the imaginary axis).
-/

open scoped BigOperators

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R3

/-- Vanishing of the Gaussian symbol for even squarefree congruent numbers (n % 8 = 2). -/
def H1 : Prop :=
  let i : GaussianInt := ⟨0, 1⟩
  let cuspStep := fun (previous : ℤ → ℕ → GaussianInt) (x : ℤ) (d : ℕ) ↦
    let k := (2*x + d) / (2*d)
    let b := x - k*d
    i ^ (k % 4).toNat * (if b = 0 then 1 else if 2*b = -(d : ℤ) then 1-i
      else 1 - previous (if b < 0 then d else -(d : ℤ)) (2*b.«natAbs»))
  let cusp := fun (r : ℚ) ↦
    (Nat.«rec» (motive := fun _ ↦ ℤ → ℕ → GaussianInt) (fun _ _ ↦ 0)
      (fun _ previous ↦ cuspStep previous) r.den) (4*r.num) r.den
  let twist := fun (p : ℕ) (f : ℚ → GaussianInt) (r : ℚ) ↦
    ∑ a : Fin p, ((if (a.val : ZMod p) = 0 then 0
      else if (a.val : ZMod p) ^ (p/2) = 1 then 1 else -1 : ℤ) : GaussianInt) *
      f (r + (a.val : ℚ)/p)
  let symbol := fun (n : ℕ) ↦
    if n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 then (0 : GaussianInt)
    else if n % 2 = 0 then (n/2).primeFactorsList.foldr twist cusp (1/8)
    else n.«primeFactorsList».foldr twist cusp 0
  ∀ n : ℕ, Squarefree n → n % 8 = 2 →
    ∀ r s w : ℤ, 0 < s → s < r → IsCoprime r s → Odd (r-s) →
      r*s*(r-s)*(r+s) = (n : ℤ)*w^2 → symbol n = 0

/-- Vanishing of the Gaussian symbol for odd squarefree congruent numbers with n % 8 = 1. -/
def H2 : Prop :=
  let i : GaussianInt := ⟨0, 1⟩
  let cuspStep := fun (previous : ℤ → ℕ → GaussianInt) (x : ℤ) (d : ℕ) ↦
    let k := (2*x + d) / (2*d)
    let b := x - k*d
    i ^ (k % 4).toNat * (if b = 0 then 1 else if 2*b = -(d : ℤ) then 1-i
      else 1 - previous (if b < 0 then d else -(d : ℤ)) (2*b.«natAbs»))
  let cusp := fun (r : ℚ) ↦
    (Nat.«rec» (motive := fun _ ↦ ℤ → ℕ → GaussianInt) (fun _ _ ↦ 0)
      (fun _ previous ↦ cuspStep previous) r.den) (4*r.num) r.den
  let twist := fun (p : ℕ) (f : ℚ → GaussianInt) (r : ℚ) ↦
    ∑ a : Fin p, ((if (a.val : ZMod p) = 0 then 0
      else if (a.val : ZMod p) ^ (p/2) = 1 then 1 else -1 : ℤ) : GaussianInt) *
      f (r + (a.val : ℚ)/p)
  let symbol := fun (n : ℕ) ↦
    if n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 then (0 : GaussianInt)
    else if n % 2 = 0 then (n/2).primeFactorsList.foldr twist cusp (1/8)
    else n.«primeFactorsList».foldr twist cusp 0
  ∀ n : ℕ, Squarefree n →
    (¬ ((∀ p ∈ n.«primeFactors», p % 8 = 3) ∧
      ∀ p ∈ n.«primeFactors», ∀ q ∈ n.«primeFactors», p < q → IsSquare (p : ZMod q))) →
    n % 8 = 1 →
    ∀ r s w : ℤ, 0 < s → s < r → IsCoprime r s → Odd (r-s) →
      r*s*(r-s)*(r+s) = (n : ℤ)*w^2 → symbol n = 0

/-- Vanishing of the Gaussian symbol for odd squarefree congruent numbers with n % 8 = 3. -/
def H3 : Prop :=
  let i : GaussianInt := ⟨0, 1⟩
  let cuspStep := fun (previous : ℤ → ℕ → GaussianInt) (x : ℤ) (d : ℕ) ↦
    let k := (2*x + d) / (2*d)
    let b := x - k*d
    i ^ (k % 4).toNat * (if b = 0 then 1 else if 2*b = -(d : ℤ) then 1-i
      else 1 - previous (if b < 0 then d else -(d : ℤ)) (2*b.«natAbs»))
  let cusp := fun (r : ℚ) ↦
    (Nat.«rec» (motive := fun _ ↦ ℤ → ℕ → GaussianInt) (fun _ _ ↦ 0)
      (fun _ previous ↦ cuspStep previous) r.den) (4*r.num) r.den
  let twist := fun (p : ℕ) (f : ℚ → GaussianInt) (r : ℚ) ↦
    ∑ a : Fin p, ((if (a.val : ZMod p) = 0 then 0
      else if (a.val : ZMod p) ^ (p/2) = 1 then 1 else -1 : ℤ) : GaussianInt) *
      f (r + (a.val : ℚ)/p)
  let symbol := fun (n : ℕ) ↦
    if n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 then (0 : GaussianInt)
    else if n % 2 = 0 then (n/2).primeFactorsList.foldr twist cusp (1/8)
    else n.«primeFactorsList».foldr twist cusp 0
  ∀ n : ℕ, Squarefree n →
    (¬ ((∀ p ∈ n.«primeFactors», p % 8 = 3) ∧
      ∀ p ∈ n.«primeFactors», ∀ q ∈ n.«primeFactors», p < q → IsSquare (p : ZMod q))) →
    n % 8 = 3 →
    ∀ r s w : ℤ, 0 < s → s < r → IsCoprime r s → Odd (r-s) →
      r*s*(r-s)*(r+s) = (n : ℤ)*w^2 → symbol n = 0

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1.H2 := by
  intro h2 h1 h3 n hn outside r s w hs hsr hc ho he
  by_cases hmod2 : n % 8 = 2
  · exact h2 n hn hmod2 r s w hs hsr hc ho he
  · by_cases hmod1 : n % 8 = 1
    · exact h1 n hn outside hmod1 r s w hs hsr hc ho he
    · by_cases hmod3 : n % 8 = 3
      · exact h3 n hn outside hmod3 r s w hs hsr hc ho he
      · by_cases hneg : n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7
        · exact if_pos hneg
        · exfalso
          have h4 : 2 * 2 ∣ n := ⟨n / 4, by omega⟩
          have hu : IsUnit (2 : ℕ) := hn 2 h4
          rw [Nat.«isUnit_iff»] at hu
          omega

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R3
