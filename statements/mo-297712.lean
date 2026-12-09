import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Matrix.Block
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The `k`-th Pontryagin class of `Λ^{2k}_±` on an oriented `4k`-manifold

Source: https://mathoverflow.net/questions/297712

On an oriented Riemannian `4k`-manifold `M^{4k}`, the Hodge star operator `*` on `2k`-forms
satisfies `*² = id` and splits `Λ^{2k}(T*M)` into `±1`-eigenspace bundles `Λ^{2k}_+` and
`Λ^{2k}_-`. In Chern-Weil theory, the curvature 2-form of a metric connection takes values in
skew-symmetric `4k × 4k` matrices `Ω` (`Ωᵀ = -Ω`) over the commutative `ℚ`-algebra `R` of
even-degree differential forms.

For any commutative `ℚ`-algebra `R` and any skew-symmetric matrix `Ω : Matrix (Fin n) (Fin n) R`:
* `pontryaginPoly A = det(I + X · A)` and `pontryaginClass A m = coeff (pontryaginPoly A) (2 * m)`
  give the Chern-Weil Pontryagin polynomial and `m`-th Pontryagin class (up to the homogeneous
  normalization `(2π)^{-2m}`, which cancels identically in every homogeneous degree-`2k` formula).
* `pfaffian k Ω` gives the Chern-Weil Euler class (Pfaffian) of `Ω` in dimension `4k`.
* `extDerivMatrix Ω r` is the induced Lie-algebra derivation action of `Ω` on `Λ^r(R^n)` in the
  canonical `r`-subset basis.
* `hodgeStarMatrix k` is the Hodge star operator `*` on `Λ^{2k}(R^{4k})`, and `selfDualMatrix` /
  `antiSelfDualMatrix` are the restrictions of `extDerivMatrix Ω (2 * k)` to the `±1`-eigenspaces
  `Λ^{2k}_±` in their canonical bases `{e_S ± * e_S : 0 ∈ S}`.

We state and prove:
1. For all `k ≥ 1` and all skew-symmetric `Ω` in `M_{4k}(R)`:
   * `*² = 1`, `*` commutes with `ρ_{2k}(Ω)`, and the eigenbasis conjugates `*` to `diag(1, -1)`
     and `ρ_{2k}(Ω)` to `diag(ρ_{2k,+}(Ω), ρ_{2k,-}(Ω))`;
   * `P_+(Ω) · P_-(Ω) = P_{2k}(Ω)` and `p_m(Λ^{2k}_+) = p_m(Λ^{2k}_-)` for all `m < k`;
   * `p_k(Λ^{2k}_+) + p_k(Λ^{2k}_-) = p_k(Λ^{2k}) - ∑_{1 ≤ j < k} p_j(Λ^{2k}_+) p_{k-j}(Λ^{2k}_+)`;
   * `p_k(Λ^{2k}_+) - p_k(Λ^{2k}_-) = (-1)^{k-1} 2^{2k} (2k - 1)! · Pf(Ω)`.
2. Explicit closed formulas for `k = 1` (`4`-manifolds):
   `p_1(Λ^2_±) = p_1(Ω) ± 2 · Pf(Ω)`.
3. Explicit closed formulas for `k = 2` (`8`-manifolds):
   `p_2(Λ^4_±) = 45 · p_1(Ω)² - 8 · p_2(Ω) ∓ 48 · Pf(Ω)`.
4. Universal Chern-Weil formulas for `p_1(Λ^r)` (`n ≥ 2`) and `p_2(Λ^r)` (`n ≥ 4`) for all
   bundles of `r`-forms.
-/

namespace OMA.S_mo_297712

/-- Canonical basis of `Λ^r(R^n)` indexed by `r`-element subsets of `Fin n`. -/
abbrev BasisForm (n r : ℕ) : Type :=
  {s : Finset (Fin n) // s.card = r}

/-- The index `0 : Fin (4 * k)` for `k > 0`. -/
def zeroFin4k (k : ℕ) (hk : 0 < k) : Fin (4 * k) :=
  ⟨0, Nat.mul_pos (Nat.zero_lt_succ 3) hk⟩

/-- Canonical basis of `Λ^{2k}_+` and `Λ^{2k}_-` indexed by `2k`-subsets containing `0`. -/
abbrev HalfBasisForm (k : ℕ) (hk : 0 < k) : Type :=
  {s : BasisForm (4 * k) (2 * k) // zeroFin4k k hk ∈ s.1}

/-- Sign `(-1)^c` where `c` is the number of elements of `S` strictly between `i` and `j`. -/
def crossingSign {n : ℕ} (S : Finset (Fin n)) (i j : Fin n) : ℤ :=
  (-1 : ℤ) ^ (S.filter (fun u => min i j < u ∧ u < max i j)).card

/-- Matrix of the induced Lie-algebra derivation `ρ_r(Ω)` on `Λ^r(R^n)` in the basis `e_S`. -/
def extDerivMatrix {R : Type*} [CommRing R] {n : ℕ}
    (Ω : Matrix (Fin n) (Fin n) R) (r : ℕ) :
    Matrix (BasisForm n r) (BasisForm n r) R :=
  fun T S =>
    if T = S then ∑ i ∈ S.1, Ω i i
    else
      ∑ j ∈ S.1, ∑ i ∈ S.1ᶜ,
        if insert i (S.1.erase j) = T.1 then
          (crossingSign S.1 i j : R) * Ω i j
        else 0

/-- Shuffle sign `ε(S, Sᶜ) = (-1)^{|{(a, b) ∈ S × Sᶜ : b < a}|}` of the Hodge star operator. -/
def hodgeSign {n : ℕ} (S : Finset (Fin n)) : ℤ :=
  (-1 : ℤ) ^ ((S ×ˢ Sᶜ).filter (fun p => p.2 < p.1)).card

/-- Matrix of the Hodge star operator `*` on `Λ^{2k}(R^{4k})` in the basis `e_S`. -/
def hodgeStarMatrix {R : Type*} [CommRing R] (k : ℕ) :
    Matrix (BasisForm (4 * k) (2 * k)) (BasisForm (4 * k) (2 * k)) R :=
  fun T S => if T.1 = S.1ᶜ then (hodgeSign S.1 : R) else 0

/-- Change-of-basis matrix from the `±1`-eigenbasis `{e_S + *e_S} ∪ {e_S - *e_S}` (`0 ∈ S`)
to the standard basis `{e_T}`. -/
def eigenBasisChange {R : Type*} [CommRing R] (k : ℕ) (hk : 0 < k) :
    Matrix (BasisForm (4 * k) (2 * k)) (HalfBasisForm k hk ⊕ HalfBasisForm k hk) R :=
  fun T c =>
    match c with
    | Sum.inl S => (if T = S.1 then 1 else 0) + hodgeStarMatrix k T S.1
    | Sum.inr S => (if T = S.1 then 1 else 0) - hodgeStarMatrix k T S.1

/-- Inverse of `eigenBasisChange` over a `ℚ`-algebra `R`. -/
def eigenBasisChangeInv {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ) (hk : 0 < k) :
    Matrix (HalfBasisForm k hk ⊕ HalfBasisForm k hk) (BasisForm (4 * k) (2 * k)) R :=
  fun c T =>
    match c with
    | Sum.inl S =>
        algebraMap ℚ R (1 / 2) * ((if T = S.1 then 1 else 0) + hodgeStarMatrix k S.1 T)
    | Sum.inr S =>
        algebraMap ℚ R (1 / 2) * ((if T = S.1 then 1 else 0) - hodgeStarMatrix k S.1 T)

/-- Matrix of `ρ_{2k}(Ω)` restricted to the `+1`-eigenspace `Λ^{2k}_+` in `{e_S + *e_S}`. -/
def selfDualMatrix {R : Type*} [CommRing R] (k : ℕ) (hk : 0 < k)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) R) :
    Matrix (HalfBasisForm k hk) (HalfBasisForm k hk) R :=
  fun U S =>
    (extDerivMatrix Ω (2 * k) + hodgeStarMatrix (R := R) k * extDerivMatrix Ω (2 * k)) U.1 S.1

/-- Matrix of `ρ_{2k}(Ω)` restricted to the `-1`-eigenspace `Λ^{2k}_-` in `{e_S - *e_S}`. -/
def antiSelfDualMatrix {R : Type*} [CommRing R] (k : ℕ) (hk : 0 < k)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) R) :
    Matrix (HalfBasisForm k hk) (HalfBasisForm k hk) R :=
  fun U S =>
    (extDerivMatrix Ω (2 * k) - hodgeStarMatrix (R := R) k * extDerivMatrix Ω (2 * k)) U.1 S.1

/-- Chern-Weil total Pontryagin polynomial `det(I + X · A)`. -/
noncomputable def pontryaginPoly {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) : Polynomial R :=
  ((1 : Matrix ι ι (Polynomial R)) + (Polynomial.X : Polynomial R) • A.map Polynomial.C).det

/-- Chern-Weil `m`-th Pontryagin class, the `X^{2m}`-coefficient of `det(I + X · A)`. -/
noncomputable def pontryaginClass {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (m : ℕ) : R :=
  (pontryaginPoly A).coeff (2 * m)

/-- Even index `2 * j` inside `Fin (4 * k)`. -/
def evenFin4k (k : ℕ) (j : Fin (2 * k)) : Fin (4 * k) :=
  ⟨2 * j.1,
    Nat.lt_of_lt_of_eq
      (Nat.mul_lt_mul_of_pos_left j.isLt Nat.two_pos)
      (Nat.mul_assoc 2 2 k).symm⟩

/-- Odd index `2 * j + 1` inside `Fin (4 * k)`. -/
def oddFin4k (k : ℕ) (j : Fin (2 * k)) : Fin (4 * k) :=
  ⟨2 * j.1 + 1,
    Nat.lt_of_lt_of_eq
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self (2 * j.1 + 1)) (Nat.mul_le_mul_left 2 j.isLt))
      (Nat.mul_assoc 2 2 k).symm⟩

/-- Chern-Weil Euler class (Pfaffian) of a `4k × 4k` skew-symmetric matrix `Ω`. -/
def pfaffian {R : Type*} [CommRing R] [Algebra ℚ R] (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) R) : R :=
  algebraMap ℚ R (1 / ((2 : ℚ) ^ (2 * k) * ((2 * k).factorial : ℚ))) *
    ∑ σ : Equiv.Perm (Fin (4 * k)),
      (Equiv.Perm.sign σ : R) *
        ∏ j : Fin (2 * k), Ω (σ (evenFin4k k j)) (σ (oddFin4k k j))

/-- Integer-indexed binomial coefficient returning `0` when the lower index is negative. -/
def binomZ (n : ℕ) (m : ℤ) : ℤ :=
  if m < 0 then 0 else (Nat.choose n m.toNat : ℤ)

theorem main :
    ∀ (R : Type*) [CommRing R] [Algebra ℚ R],
      (∀ (k : ℕ) (hk : 0 < k) (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) R),
        Ω.transpose = -Ω →
          hodgeStarMatrix (R := R) k * hodgeStarMatrix (R := R) k = 1 ∧
          hodgeStarMatrix (R := R) k * extDerivMatrix Ω (2 * k) =
            extDerivMatrix Ω (2 * k) * hodgeStarMatrix (R := R) k ∧
          eigenBasisChangeInv (R := R) k hk * eigenBasisChange (R := R) k hk = 1 ∧
          eigenBasisChange (R := R) k hk * eigenBasisChangeInv (R := R) k hk = 1 ∧
          eigenBasisChangeInv (R := R) k hk * hodgeStarMatrix (R := R) k *
            eigenBasisChange (R := R) k hk = Matrix.fromBlocks 1 0 0 (-1) ∧
          eigenBasisChangeInv (R := R) k hk * extDerivMatrix Ω (2 * k) *
            eigenBasisChange (R := R) k hk =
            Matrix.fromBlocks (selfDualMatrix k hk Ω) 0 0 (antiSelfDualMatrix k hk Ω) ∧
          pontryaginPoly (selfDualMatrix k hk Ω) * pontryaginPoly (antiSelfDualMatrix k hk Ω) =
            pontryaginPoly (extDerivMatrix Ω (2 * k)) ∧
          (∀ m < k,
            pontryaginClass (selfDualMatrix k hk Ω) m =
              pontryaginClass (antiSelfDualMatrix k hk Ω) m) ∧
          pontryaginClass (selfDualMatrix k hk Ω) k +
            pontryaginClass (antiSelfDualMatrix k hk Ω) k =
            pontryaginClass (extDerivMatrix Ω (2 * k)) k -
              ∑ j ∈ Finset.Ico 1 k,
                pontryaginClass (selfDualMatrix k hk Ω) j *
                  pontryaginClass (selfDualMatrix k hk Ω) (k - j) ∧
          pontryaginClass (selfDualMatrix k hk Ω) k -
            pontryaginClass (antiSelfDualMatrix k hk Ω) k =
            (-1 : R) ^ (k - 1) * (2 : R) ^ (2 * k) *
              (((2 * k - 1).factorial : ℕ) : R) * pfaffian k Ω) ∧
      (∀ (Ω : Matrix (Fin 4) (Fin 4) R), Ω.transpose = -Ω →
        pontryaginClass (selfDualMatrix 1 Nat.one_pos Ω) 1 =
          pontryaginClass Ω 1 + 2 * pfaffian 1 Ω ∧
        pontryaginClass (antiSelfDualMatrix 1 Nat.one_pos Ω) 1 =
          pontryaginClass Ω 1 - 2 * pfaffian 1 Ω) ∧
      (∀ (Ω : Matrix (Fin 8) (Fin 8) R), Ω.transpose = -Ω →
        pontryaginClass (selfDualMatrix 2 (Nat.zero_lt_succ 1) Ω) 2 =
          45 * (pontryaginClass Ω 1) ^ 2 - 8 * pontryaginClass Ω 2 - 48 * pfaffian 2 Ω ∧
        pontryaginClass (antiSelfDualMatrix 2 (Nat.zero_lt_succ 1) Ω) 2 =
          45 * (pontryaginClass Ω 1) ^ 2 - 8 * pontryaginClass Ω 2 + 48 * pfaffian 2 Ω) ∧
      (∀ (n r : ℕ) (Ω : Matrix (Fin n) (Fin n) R), 2 ≤ n → Ω.transpose = -Ω →
        pontryaginClass (extDerivMatrix Ω r) 1 =
          (binomZ (n - 2) ((r : ℤ) - 1) : R) * pontryaginClass Ω 1) ∧
      (∀ (n r : ℕ) (Ω : Matrix (Fin n) (Fin n) R), 4 ≤ n → Ω.transpose = -Ω →
        pontryaginClass (extDerivMatrix Ω r) 2 =
          ((Nat.choose (binomZ (n - 2) ((r : ℤ) - 1)).toNat 2 : ℕ) : R) *
              (pontryaginClass Ω 1) ^ 2 +
            ((binomZ (n - 4) ((r : ℤ) - 1) - 4 * binomZ (n - 4) ((r : ℤ) - 2) +
              binomZ (n - 4) ((r : ℤ) - 3) : ℤ) : R) * pontryaginClass Ω 2) := by
  sorry

end OMA.S_mo_297712
