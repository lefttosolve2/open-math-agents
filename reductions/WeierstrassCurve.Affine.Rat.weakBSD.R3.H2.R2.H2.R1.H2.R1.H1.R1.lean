import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R1.H2.R1.H1.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R1.H2.R1.H1
-- Credit: @LiJiaHua1024

/-! Separate the entire analytic continuation of the congruent-number Euler product
(modularity of the curves y^2 = x^3 - n^2 x) from the non-vanishing criterion at s = 1
driven by the Gaussian modular symbol, while discharging the residue class restriction
n % 8 in {1, 2, 3} directly from squarefreeness and non-vanishing of the symbol. -/

open scoped BigOperators
namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1_H1_R1

/-- Entire analytic continuation of the Euler product for every squarefree congruent-number curve. -/
def H1 : Prop :=
  ∀ n : ℕ, Squarefree n →
    ∃ L : ℂ → ℂ, AnalyticOnNhd ℂ L Set.univ ∧ ∀ s : ℝ, 2 < s →
      HasProd (fun p : Nat.Primes =>
        if p.val ∣ 2 * n then (1 : ℂ) else
          letI : NeZero p.val := ⟨p.«property».«ne_zero»⟩
          let a : ℤ := (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
            xy.2 ^ 2 = xy.1 ^ 3 - (n : ZMod p.val) ^ 2 * xy.1)).card
          let T : ℂ := (p.val : ℂ) ^ (-(s : ℂ))
          (1 - (a : ℂ) * T + (p.val : ℂ) * T ^ 2)⁻¹) (L s)

/-- Non-vanishing of the central L-value at s = 1 whenever the Gaussian modular symbol is nonzero. -/
def H2 : Prop :=
  let i : GaussianInt := ⟨0, 1⟩
  let cuspStep := fun (previous : ℤ → ℕ → GaussianInt) (x : ℤ) (d : ℕ) ↦
    let k := (2*x + d) / (2*d)
    let b := x - k*d
    i ^ (k % 4).«toNat» * (if b = 0 then 1 else if 2*b = -(d : ℤ) then 1-i
      else 1 - previous (if b < 0 then d else -(d : ℤ)) (2*b.natAbs))
  let cusp := fun (r : ℚ) ↦
    (Nat.rec (motive := fun _ ↦ ℤ → ℕ → GaussianInt) (fun _ _ ↦ 0)
      (fun _ previous ↦ cuspStep previous) r.den) (4*r.num) r.den
  let twist := fun (p : ℕ) (f : ℚ → GaussianInt) (r : ℚ) ↦
    ∑ a : Fin p, ((if (a.val : ZMod p) = 0 then 0
      else if (a.val : ZMod p) ^ (p/2) = 1 then 1 else -1 : ℤ) : GaussianInt) *
      f (r + (a.val : ℚ)/p)
  let symbol := fun (n : ℕ) ↦
    if n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7 then (0 : GaussianInt)
    else if n % 2 = 0 then (n/2).«primeFactorsList».foldr twist cusp (1/8)
    else n.«primeFactorsList».foldr twist cusp 0
  ∀ n : ℕ, Squarefree n → symbol n ≠ 0 →
    ∀ L : ℂ → ℂ, (AnalyticOnNhd ℂ L Set.univ ∧ ∀ s : ℝ, 2 < s →
      HasProd (fun p : Nat.Primes =>
        if p.val ∣ 2 * n then (1 : ℂ) else
          letI : NeZero p.val := ⟨p.«property».«ne_zero»⟩
          let a : ℤ := (p.val : ℤ) - (Finset.univ.filter (fun xy : ZMod p.val × ZMod p.val =>
            xy.2 ^ 2 = xy.1 ^ 3 - (n : ZMod p.val) ^ 2 * xy.1)).card
          let T : ℂ := (p.val : ℂ) ^ (-(s : ℂ))
          (1 - (a : ℂ) * T + (p.val : ℂ) * T ^ 2)⁻¹) (L s)) → L 1 ≠ 0

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 i cuspStep cusp twist symbol n hsf hsym
  have hmod : n % 8 = 1 ∨ n % 8 = 2 ∨ n % 8 = 3 := by
    have hnot4 : n % 4 ≠ 0 := by
      intro h4
      have h22 : 2 * 2 ∣ n := ⟨n / 4, by omega⟩
      have hu : (2 : ℕ) = 1 := Nat.«isUnit_iff».«mp» (hsf 2 h22)
      omega
    have hnot567 : ¬ (n % 8 = 5 ∨ n % 8 = 6 ∨ n % 8 = 7) := by
      intro h567
      have h0 : symbol n = 0 := by
        dsimp only [symbol]
        exact if_pos h567
      exact hsym h0
    omega
  obtain ⟨L, hL⟩ := h1 n hsf
  exact ⟨hmod, L, hL, h2 n hsf hsym L hL⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1_H1_R1
