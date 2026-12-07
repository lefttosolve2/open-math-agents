import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R2.H2.R1.H2.R1 split into odd vs even squarefree n
-- Credit: @meat-daemon-404
-- Splits vanishing of Tunnell modular symbol into odd squarefree n (H1) and even squarefree n (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1

open Complex Filter MeasureTheory WeierstrassCurve
open scoped Topology BigOperators

-- H1: Odd squarefree n.
def H1 : Prop :=
  let i : GaussianInt := ⟨0, 1⟩
  let cuspStep := fun (previous : ℤ → ℕ → GaussianInt) (x : ℤ) (d : ℕ) ↦
    let k := (2*x + d) / (2*d)
    let b := x - k*d
    i ^ (k % 4).toNat * (if b = 0 then 1 else if 2*b = -(d : ℤ) then 1-i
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
    else if n % 2 = 0 then (n/2).primeFactorsList.foldr twist cusp (1/8)
    else n.primeFactorsList.foldr twist cusp 0
  ∀ n : ℕ, Squarefree n → Odd n →
    (¬ ((∀ p ∈ n.primeFactors, p % 8 = 3) ∧
      ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p < q → IsSquare (p : ZMod q))) →
    ∀ r s w : ℤ, 0 < s → s < r → IsCoprime r s → Odd (r-s) →
      r*s*(r-s)*(r+s) = (n : ℤ)*w^2 → symbol n = 0

-- H2: Even squarefree n.
def H2 : Prop :=
  let i : GaussianInt := ⟨0, 1⟩
  let cuspStep := fun (previous : ℤ → ℕ → GaussianInt) (x : ℤ) (d : ℕ) ↦
    let k := (2*x + d) / (2*d)
    let b := x - k*d
    i ^ (k % 4).toNat * (if b = 0 then 1 else if 2*b = -(d : ℤ) then 1-i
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
    else if n % 2 = 0 then (n/2).primeFactorsList.foldr twist cusp (1/8)
    else n.primeFactorsList.foldr twist cusp 0
  ∀ n : ℕ, Squarefree n → Even n →
    (¬ ((∀ p ∈ n.primeFactors, p % 8 = 3) ∧
      ∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, p < q → IsSquare (p : ZMod q))) →
    ∀ r s w : ℤ, 0 < s → s < r → IsCoprime r s → Odd (r-s) →
      r*s*(r-s)*(r+s) = (n : ℤ)*w^2 → symbol n = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1.H2 := by
  intro h1 h2 n hsq
  rcases Nat.even_or_odd n with he | ho
  · exact h2 n hsq he
  · exact h1 n hsq ho

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1
