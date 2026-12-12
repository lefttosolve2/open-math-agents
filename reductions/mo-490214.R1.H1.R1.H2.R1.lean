import OMAReductions.R_mo_490214_R1_H1_R1

namespace OMA.R_mo_490214_R1_H1_R1_H2_R1

noncomputable section
open Polynomial

/-- Any localized common root at equal higher dyadic scale has unit
odd-part slope. This rules out both multiple residue multiplicity branches. -/
def H1 : Prop :=
  ∀ M N : ℕ, 4 ≤ M → M < N → Even M → Even N →
      padicValNat 2 M = padicValNat 2 N → 2 ≤ padicValNat 2 M →
    ∀ x : AlgebraicClosure ℚ_[2],
      let d := M / 2^(padicValNat 2 M)
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) x = 1 →
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (1-x) = 1 →
      aeval x (Polynomial.bernoulli M - C (_root_.bernoulli M)) = 0 →
      aeval x (Polynomial.bernoulli N - C (_root_.bernoulli N)) = 0 →
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (x^(d-1)+(1+x)^(d-1)) = 1

/-- The residue-curve obstruction rules out unit odd-part slope
for a common root below the degree ratio bound. -/
def H2 : Prop :=
  ∀ M N : ℕ, 4 ≤ M → M < N → Even M → Even N → N < 12*M →
      padicValNat 2 M = padicValNat 2 N → 2 ≤ padicValNat 2 M →
    ∀ x : AlgebraicClosure ℚ_[2],
      let d := M / 2^(padicValNat 2 M)
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) x = 1 →
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (1-x) = 1 →
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (x^(d-1)+(1+x)^(d-1)) = 1 →
      aeval x (Polynomial.bernoulli M - C (_root_.bernoulli M)) = 0 →
      aeval x (Polynomial.bernoulli N - C (_root_.bernoulli N)) ≠ 0

theorem main : H1 → H2 → OMA.R_mo_490214_R1_H1_R1.H2 := by
  intro hMulti hSimple M N hM hMN heM heN hR hV hT x hx hy hMx hNx
  have hS := hMulti M N hM hMN heM heN hV hT x hx hy hMx hNx
  exact (hSimple M N hM hMN heM heN hR hV hT x hx hy hS hMx) hNx

end

end OMA.R_mo_490214_R1_H1_R1_H2_R1
