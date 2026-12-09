-- Credit: @longvvy
import OMAStatements.S_mo_181518

/-!
# Reduction `mo-181518.R1` of MathOverflow 181518 (Raicu–Sam–Weyman–Yang 2026)

Splits the proof of `OMA.S_mo_181518.main` into three self-contained mathematical components:
- `H1`: Elementary symmetric polynomial reduction (`N = 1` base case and reduction of `N ≥ 2`
  to bijectivity of the Foulkes–Howe algebra homomorphism `φ_{a,b}`).
- `H2`: Local algebra core for `a ≥ 1, b ≥ 2`:
  (1) Binary Jacobian local splitting theorem over any local `ℂ`-algebra where some `u_j` is a unit;
  (2) Existence of the homogeneous universal Jacobian determinant cocycle `v_S` satisfying the
      Cramer identity and the local unit theorem for its pairing with any splitting `(e1, e0)`.
- `H3`: Derived Hermite reciprocity (`a ≥ 1, b ≥ 2`): given the local splitting and universal
  determinant cocycle/local unit theorem from `H2`, the 5-arrow weight-graded Čech double complex
  chain on `ℙ^b` proves bijectivity of `φ_{a,b}` on degree-`b` homogeneous forms.
-/

namespace OMA.R_mo_181518_R1

open OMA.S_mo_181518 MvPolynomial Finset Matrix

/-- Elementary symmetric polynomial reduction (`N = 1` base case and reduction of `N ≥ 2`
to bijectivity of the Foulkes–Howe algebra homomorphism `φ_{a,b}`). -/
def H1 : Prop :=
  ∀ a b : ℕ, 1 ≤ a → 1 ≤ b →
    (2 ≤ b →
      Set.BijOn
        (aeval (R := ℂ) (fun k : Fin (a * b + 1) =>
          ((∑ j : Fin (b + 1), Polynomial.C (X j : MvPolynomial (Fin (b + 1)) ℂ) *
            Polynomial.X ^ j.val) ^ a).coeff k.val))
        (homogeneousSubmodule (Fin (a * b + 1)) ℂ b : Set _)
        (homogeneousSubmodule (Fin (b + 1)) ℂ (a * b) : Set _)) →
    Set.BijOn (rename (blk b a) : MvPolynomial (Fin (b * a)) ℂ → MvPolynomial (Fin b) ℂ)
      (Lam b (b * a)) (Lam (a * b) b)

/-- Binary Jacobian local splitting theorem and universal Jacobian determinant cocycle
with local unit pairing for all `a ≥ 1, b ≥ 2`. -/
def H2 : Prop :=
  ∀ (a b : ℕ), 1 ≤ a → ∀ (hb : 2 ≤ b),
  let P := MvPolynomial (Fin (b + 1)) ℂ
  let fh := fun {B : Type} [CommRing B] (u : Fin (b + 1) → B) (k : Fin (a * b + 1)) =>
    ((∑ j : Fin (b + 1), Polynomial.C (u j) * Polynomial.X ^ j.val) ^ a).coeff k.val
  let jac := fun {B : Type} [CommRing B] [Algebra ℂ B] (u : Fin (b + 1) → B)
      (m : Fin (a * b + b - 1)) (k : Fin (a * b + 1)) =>
    if h : k.val ≤ m.val + 1 ∧ m.val + 1 ≤ k.val + b then
      (((a * (m.val + 1 - k.val) : ℕ) : ℂ) - (k.val : ℂ)) • u ⟨m.val + 1 - k.val, by omega⟩
    else 0
  let Split := fun {B : Type} [CommRing B] [Algebra ℂ B] (u : Fin (b + 1) → B)
      (e1 : ((Fin (b - 1) → B) × (Fin (a * b) → B)) ≃ₗ[B] (Fin (a * b + b - 1) → B))
      (e0 : ((Fin (a * b) → B) × B) ≃ₗ[B] (Fin (a * b + 1) → B)) =>
    (∀ x y k, (∑ m, jac u m k * e1 (x, y) m) = e0 (y, 0) k) ∧
    (∀ y z, (∑ k, e0 (y, z) k * fh u k) = z)
  (∀ (B : Type) [CommRing B] [IsLocalRing B] [Algebra ℂ B] (u : Fin (b + 1) → B),
    (∃ j, IsUnit (u j)) → ∃ e1 e0, Split u e1 e0) ∧
  (∃ v : {S : Finset (Fin (a * b + b - 1)) // S.card = b - 1} → P,
    (∀ S, (v S).IsHomogeneous ((b - 1) * a)) ∧
    (∀ S (k : Fin (a * b + 1)),
      fh (X : Fin (b + 1) → P) k * v S =
      (-1 : P) ^ k.val * (of fun i j : Fin (a * b) =>
        jac (X : Fin (b + 1) → P)
          (S.1ᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, S.2]; omega) i)
          (k.succAbove j)).det) ∧
    (∀ (B : Type) [CommRing B] [Algebra ℂ B] (φ : P →ₐ[ℂ] B) e1 e0,
      Split (fun j => φ (X j)) e1 e0 →
      IsUnit (∑ S : {S : Finset (Fin (a * b + b - 1)) // S.card = b - 1},
        (-1 : B) ^ (∑ i ∈ S.1, i.val) *
          (of fun i j : Fin (b - 1) => (e1.symm (Pi.single (S.1.orderEmbOfFin S.2 i) 1)).1 j).det *
          φ (v S))))

/-- Derived Hermite reciprocity for `a ≥ 1, b ≥ 2`: bijectivity of `φ_{a,b}` on degree-`b`
homogeneous forms from the local splitting and universal determinant cocycle/local unit theorem. -/
def H3 : Prop :=
  ∀ (a b : ℕ), 1 ≤ a → ∀ (hb : 2 ≤ b),
  let P := MvPolynomial (Fin (b + 1)) ℂ
  let fh := fun {B : Type} [CommRing B] (u : Fin (b + 1) → B) (k : Fin (a * b + 1)) =>
    ((∑ j : Fin (b + 1), Polynomial.C (u j) * Polynomial.X ^ j.val) ^ a).coeff k.val
  let jac := fun {B : Type} [CommRing B] [Algebra ℂ B] (u : Fin (b + 1) → B)
      (m : Fin (a * b + b - 1)) (k : Fin (a * b + 1)) =>
    if h : k.val ≤ m.val + 1 ∧ m.val + 1 ≤ k.val + b then
      (((a * (m.val + 1 - k.val) : ℕ) : ℂ) - (k.val : ℂ)) • u ⟨m.val + 1 - k.val, by omega⟩
    else 0
  let Split := fun {B : Type} [CommRing B] [Algebra ℂ B] (u : Fin (b + 1) → B)
      (e1 : ((Fin (b - 1) → B) × (Fin (a * b) → B)) ≃ₗ[B] (Fin (a * b + b - 1) → B))
      (e0 : ((Fin (a * b) → B) × B) ≃ₗ[B] (Fin (a * b + 1) → B)) =>
    (∀ x y k, (∑ m, jac u m k * e1 (x, y) m) = e0 (y, 0) k) ∧
    (∀ y z, (∑ k, e0 (y, z) k * fh u k) = z)
  (∀ (B : Type) [CommRing B] [IsLocalRing B] [Algebra ℂ B] (u : Fin (b + 1) → B),
    (∃ j, IsUnit (u j)) → ∃ e1 e0, Split u e1 e0) →
  (∃ v : {S : Finset (Fin (a * b + b - 1)) // S.card = b - 1} → P,
    (∀ S, (v S).IsHomogeneous ((b - 1) * a)) ∧
    (∀ S (k : Fin (a * b + 1)),
      fh (X : Fin (b + 1) → P) k * v S =
      (-1 : P) ^ k.val * (of fun i j : Fin (a * b) =>
        jac (X : Fin (b + 1) → P)
          (S.1ᶜ.orderEmbOfFin (by rw [card_compl, Fintype.card_fin, S.2]; omega) i)
          (k.succAbove j)).det) ∧
    (∀ (B : Type) [CommRing B] [Algebra ℂ B] (φ : P →ₐ[ℂ] B) e1 e0,
      Split (fun j => φ (X j)) e1 e0 →
      IsUnit (∑ S : {S : Finset (Fin (a * b + b - 1)) // S.card = b - 1},
        (-1 : B) ^ (∑ i ∈ S.1, i.val) *
          (of fun i j : Fin (b - 1) => (e1.symm (Pi.single (S.1.orderEmbOfFin S.2 i) 1)).1 j).det *
          φ (v S)))) →
  Set.BijOn (aeval (R := ℂ) (fh (X : Fin (b + 1) → P)))
    (homogeneousSubmodule (Fin (a * b + 1)) ℂ b : Set _)
    (homogeneousSubmodule (Fin (b + 1)) ℂ (a * b) : Set _)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_181518.main := by
  intro h1 h2 h3 m N hm hN
  exact h1 m N (by omega) hN fun hN2 =>
    h3 m N (by omega) hN2 (h2 m N (by omega) hN2).1 (h2 m N (by omega) hN2).2

end OMA.R_mo_181518_R1
