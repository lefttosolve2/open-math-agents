import OMAReductions.R_mo_490214_R1_H1_R1

namespace OMA.R_mo_490214_R1_H1_R1_H3_R1

noncomputable section
open Polynomial

/-- Outside cubic residue classes, both odd-half-index slopes of a
localized common root are units. -/
def H1 : Prop :=
  ∀ M N : ℕ, 4 ≤ M → M < N →
      padicValNat 2 M = 1 → padicValNat 2 N = 1 →
    ∀ x : AlgebraicClosure ℚ_[2],
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) x = 1 →
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (1-x) = 1 →
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (x^3-1) = 1 →
      aeval x (Polynomial.bernoulli M - C (_root_.bernoulli M)) = 0 →
      aeval x (Polynomial.bernoulli N - C (_root_.bernoulli N)) = 0 →
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (x^(M/2-1)+(1+x)^(M/2-1)) = 1 ∧
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (x^(N/2-1)+(1+x)^(N/2-1)) = 1

/-- Low simple: at least one of the two explicit residual scalars is a unit. -/
def H2 : Prop :=
  ∀ M N : ℕ, 4 ≤ M → M < N → N < 12*M →
      padicValNat 2 M = 1 → padicValNat 2 N = 1 →
    ∀ x : AlgebraicClosure ℚ_[2],
      let q := x*(1+x)
      let s := fun k : ℕ => (x^k+x)/q
      let E := fun k : ℕ => q+1+q*s k+(q^2+q+1)*(s k)^2
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) x = 1 →
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (1-x) = 1 →
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (x^3-1) = 1 →
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (x^(M/2-1)+(1+x)^(M/2-1)) = 1 →
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (x^(N/2-1)+(1+x)^(N/2-1)) = 1 →
      (spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (E (M/2)) = 1 ∨
       spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (E (N/2)) = 1) →
      aeval x (Polynomial.bernoulli M - C (_root_.bernoulli M)) = 0 →
      aeval x (Polynomial.bernoulli N - C (_root_.bernoulli N)) ≠ 0

/-- High simple: neither of the two explicit residual scalars is a unit. -/
def H3 : Prop :=
  ∀ M N : ℕ, 4 ≤ M → M < N → N < 12*M →
      padicValNat 2 M = 1 → padicValNat 2 N = 1 →
    ∀ x : AlgebraicClosure ℚ_[2],
      let q := x*(1+x)
      let s := fun k : ℕ => (x^k+x)/q
      let E := fun k : ℕ => q+1+q*s k+(q^2+q+1)*(s k)^2
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) x = 1 →
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (1-x) = 1 →
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (x^3-1) = 1 →
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (x^(M/2-1)+(1+x)^(M/2-1)) = 1 →
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (x^(N/2-1)+(1+x)^(N/2-1)) = 1 →
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (E (M/2)) ≠ 1 →
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (E (N/2)) ≠ 1 →
      aeval x (Polynomial.bernoulli M - C (_root_.bernoulli M)) = 0 →
      aeval x (Polynomial.bernoulli N - C (_root_.bernoulli N)) ≠ 0

/-- Cubic branch: after every localized common root has been forced
into primitive cubic residues, the common polynomial cannot remain. -/
def H4 : Prop :=
  ∀ M N : ℕ, 4 ≤ M → M < N → N < 12*M →
      padicValNat 2 M = 1 → padicValNat 2 N = 1 →
    (∀ y : AlgebraicClosure ℚ_[2],
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) y = 1 →
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (1-y) = 1 →
      aeval y (Polynomial.bernoulli M - C (_root_.bernoulli M)) = 0 →
      aeval y (Polynomial.bernoulli N - C (_root_.bernoulli N)) = 0 →
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (y^3-1) ≠ 1) →
    ∀ x : AlgebraicClosure ℚ_[2],
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) x = 1 →
      spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (1-x) = 1 →
      aeval x (Polynomial.bernoulli M - C (_root_.bernoulli M)) = 0 →
      aeval x (Polynomial.bernoulli N - C (_root_.bernoulli N)) ≠ 0

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_490214_R1_H1_R1.H3 := by
  intro hMult hLow hHigh hCub M N hM hMN _ _ hR hVM hVN
  apply hCub M N hM hMN hR hVM hVN
  intro x hx hy hxM hxN hnc
  obtain ⟨hS,hT⟩ := hMult M N hM hMN hVM hVN x hx hy hnc hxM hxN
  let q := x*(1+x)
  let s := fun k : ℕ => (x^k+x)/q
  let E := fun k : ℕ => q+1+q*s k+(q^2+q+1)*(s k)^2
  by_cases hD : spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (E (M/2)) = 1
  · exact (hLow M N hM hMN hR hVM hVN x hx hy hnc hS hT (Or.inl hD) hxM) hxN
  · by_cases hE : spectralNorm ℚ_[2] (AlgebraicClosure ℚ_[2]) (E (N/2)) = 1
    · exact (hLow M N hM hMN hR hVM hVN x hx hy hnc hS hT (Or.inr hE) hxM) hxN
    · exact (hHigh M N hM hMN hR hVM hVN x hx hy hnc hS hT hD hE hxM) hxN

end

end OMA.R_mo_490214_R1_H1_R1_H3_R1
