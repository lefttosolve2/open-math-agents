import Mathlib

/-!
# Is the Nichols-Richmond theorem true for integral fusion rings?

Source: https://mathoverflow.net/questions/244236
Credit: @Faisven22

Formalizes the question of Sebastien Palcoux asking whether the Dong-Natale-Vendramin
restatement (arXiv:1209.1726, Theorem 3.4) of the Nichols-Richmond theorem for integral
fusion categories also holds for all integral fusion rings.

Conventions (following the source post and its linked definition post
https://mathoverflow.net/questions/243917):
- A fusion ring of rank `r` has basis indexed by `Fin r`, distinguished neutral element
  `one : Fin r`, involution `dual : Fin r → Fin r`, and nonnegative integer fusion rules
  `N i j k` (representing `b_i * b_j = ∑ k, N i j k • b_k`) satisfying neutrality,
  uniqueness of duals (`0 < N i j one ↔ j = dual i`), associativity, and Frobenius-Perron
  reciprocity (`N i j k = N (dual i) k j = N k (dual j) i`).
- By the Frobenius-Perron theorem, a fusion ring admits a unique positive-valued
  star-homomorphism `fpdim` on its basis. It is integral when `fpdim` takes positive
  integer values (`fpdim : Fin r → ℕ` with `0 < fpdim i`, `fpdim (dual i) = fpdim i`,
  and `fpdim i * fpdim j = ∑ k, N i j k * fpdim k`).
- A fusion subring is a subset `D : Finset (Fin r)` containing `one` and closed under
  `dual` and fusion multiplication (`0 < N i j k → k ∈ D`).
- The type `[[d₁, m₁], ...]` of a fusion subring `D` is the multiset `D.val.map F.fpdim`
  of Frobenius-Perron dimensions of its basis elements.
- An invertible basis element `g` has `fpdim g = 1`; it has order `2` when `g ≠ one`
  and `N g g one = 1`. Since `g` is invertible, `g * x` is a single basis element, so
  `g * x = x` holds iff `0 < N g x x` (equivalently `0 < N x (dual x) g`), and
  `g * x ≠ x` holds iff `N g x x = 0`. Thus `G[x] ≠ 1` iff there exists an invertible
  basis element `g ≠ one` with `0 < N g x x`.
-/

namespace OMA.S_mo_244236

/-- An integral fusion ring of rank `r`, with basis indexed by `Fin r`, fusion coefficients
`N i j k`, and its unique positive-integer Frobenius-Perron dimension `fpdim`. -/
structure IntegralFusionRing (r : ℕ) where
  one : Fin r
  dual : Fin r → Fin r
  N : Fin r → Fin r → Fin r → ℕ
  one_mul : ∀ i j : Fin r, N one i j = if i = j then 1 else 0
  mul_one : ∀ i j : Fin r, N i one j = if i = j then 1 else 0
  dual_unique : ∀ i j : Fin r, 0 < N i j one ↔ j = dual i
  assoc : ∀ i j k t : Fin r,
    ∑ s : Fin r, N i j s * N s k t = ∑ s : Fin r, N j k s * N i s t
  reciprocity_left : ∀ i j k : Fin r, N i j k = N (dual i) k j
  reciprocity_right : ∀ i j k : Fin r, N i j k = N k (dual j) i
  fpdim : Fin r → ℕ
  fpdim_pos : ∀ i : Fin r, 0 < fpdim i
  fpdim_dual : ∀ i : Fin r, fpdim (dual i) = fpdim i
  fpdim_mul : ∀ i j : Fin r, fpdim i * fpdim j = ∑ k : Fin r, N i j k * fpdim k

/-- A subset `D` of basis elements spans a fusion subring of `F`. -/
def IsFusionSubring {r : ℕ} (F : IntegralFusionRing r) (D : Finset (Fin r)) : Prop :=
  F.one ∈ D ∧
  (∀ i ∈ D, F.dual i ∈ D) ∧
  (∀ i ∈ D, ∀ j ∈ D, ∀ k : Fin r, 0 < F.N i j k → k ∈ D)

/-- The fusion subring `D` has Frobenius-Perron dimension multiset `t`. -/
def HasType {r : ℕ} (F : IntegralFusionRing r) (D : Finset (Fin r)) (t : Multiset ℕ) : Prop :=
  D.val.map F.fpdim = t

/-- A basis element `g` is invertible iff its Frobenius-Perron dimension is `1`. -/
def IsInvertible {r : ℕ} (F : IntegralFusionRing r) (g : Fin r) : Prop :=
  F.fpdim g = 1

/-- An invertible basis element `g` has order `2` iff `g ≠ one` and `g * g = one`. -/
def HasOrderTwo {r : ℕ} (F : IntegralFusionRing r) (g : Fin r) : Prop :=
  IsInvertible F g ∧ g ≠ F.one ∧ F.N g g F.one = 1

/-- The stabilizer `G[x] = {g invertible | g * x = x}` is nontrivial. -/
def StabilizerNontrivial {r : ℕ} (F : IntegralFusionRing r) (x : Fin r) : Prop :=
  ∃ g : Fin r, IsInvertible F g ∧ g ≠ F.one ∧ 0 < F.N g x x

/-- The Nichols-Richmond theorem for integral fusion rings (Dong-Natale-Vendramin,
Theorem 3.4, asked for integral fusion rings in MathOverflow 244236). -/
theorem main :
    ∀ (r : ℕ) (F : IntegralFusionRing r) (x : Fin r),
      F.fpdim x = 2 →
        StabilizerNontrivial F x ∨
        (∃ D : Finset (Fin r),
          IsFusionSubring F D ∧
          HasType F D ({1, 1, 2, 3, 3} : Multiset ℕ) ∧
          x ∉ D ∧
          ∃ g ∈ D, HasOrderTwo F g ∧ F.N g x x = 0) ∨
        (∃ D : Finset (Fin r),
          IsFusionSubring F D ∧
          (HasType F D ({1, 1, 1, 3} : Multiset ℕ) ∨
           HasType F D ({1, 3, 3, 4, 5} : Multiset ℕ))) := by
  sorry

end OMA.S_mo_244236
