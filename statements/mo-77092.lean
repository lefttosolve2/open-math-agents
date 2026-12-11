import Mathlib

/-!
# Embedding of quantum affine algebras

Source: https://mathoverflow.net/questions/77092

For a positive integer `l`, the affine Lie algebra `sl2_hat` carries a level-`l` embedding
`phi_l : sl2_hat -> sl2_hat` taking `x ⊗ t^k` to `x ⊗ t^(k * l)` and multiplying the central
extension `c` by `l`. The question asks whether `phi_l` can be deformed to a map of quantum
affine algebras.

Formalization conventions:
* We formalize the problem for `g = sl_2`, the simplest nontrivial affine Lie algebra; any
  deformation of `phi_l` for every affine Lie algebra in particular provides one for `sl2_hat`.
* The classical universal enveloping algebra `U(sl2_hat)` over `ℚ` is presented directly as the
  quotient `UAffSl2` of the free `ℚ`-algebra on the loop basis `e ⊗ t^k`, `f ⊗ t^k`, `h ⊗ t^k`
  (`k : ℤ`) and central element `c` by the standard affine Lie bracket relations. The level-`l`
  embedding `phi_l` acts on generators by `x ⊗ t^k ↦ x ⊗ t^(k * l)` and `c ↦ l • c`.
* The quantum affine algebra `UqAffSl2 q` is formalized as the Drinfeld–Jimbo deformation over
  the formal power series ring `DeformRing = PowerSeries ℚ`, parametrized by a unit
  `q : DeformRingˣ` with `constantCoeff q = 1` and first-order derivative `coeff 1 q ≠ 0`
  (covering both `q = 1 + h` and `q = exp(h)`). We use the standard De Concini–Kac / Lusztig
  `DeformRing`-form with generators `E0, E1, F0, F1, K0, K0inv, K1, K1inv, L0, L1` related by
  `K_i - 1 = (q - 1) • L_i`, which specializes at `q = 1` to `U(sl2_hat)` and carries the
  standard Drinfeld–Jimbo comultiplication `Δ` (`E_i ↦ E_i ⊗ 1 + K_i ⊗ E_i`,
  `F_i ↦ F_i ⊗ K_i⁻¹ + 1 ⊗ F_i`, `K_i ↦ K_i ⊗ K_i`, `L_i ↦ L_i ⊗ K_i + 1 ⊗ L_i`).
* To allow the widest possible notion of deformation, `main` asks whether for every positive
  integer `l` there exist formal parameters `q, q' : DeformRingˣ` (with `constantCoeff q = 1`,
  `coeff 1 q ≠ 0`, `constantCoeff q' = 1`) and a `DeformRing`-algebra homomorphism
  `Φ : UqAffSl2 q' →ₐ[DeformRing] UqAffSl2 q` commuting with comultiplication `Δ` whose `q = 1`
  specialization is `U(phi_l)` (without assuming `q' = q`, counit/antipode preservation,
  grading preservation, or injectivity). For `l = 1` this holds with `q' = q = 1 + X` and
  `Φ = id`.
-/

namespace OMA.S_mo_77092

open scoped TensorProduct

/-- The formal deformation base ring `ℚ[[h]]`. -/
abbrev DeformRing : Type := PowerSeries ℚ

/-- Generators of the classical affine Lie algebra `sl2_hat`:
`loop k 0 = e ⊗ t^k`, `loop k 1 = f ⊗ t^k`, `loop k 2 = h ⊗ t^k`, and central `central = c`. -/
inductive AffGen : Type
  | loop (k : ℤ) (b : Fin 3)
  | central
  deriving DecidableEq

/-- Lie commutator in an associative algebra. -/
def algComm {R A : Type*} [CommRing R] [Ring A] (x y : A) : A :=
  x * y - y * x

/-- Defining Lie-bracket relations of `U(sl2_hat)` over `ℚ`. -/
inductive ClRel : FreeAlgebra ℚ AffGen → FreeAlgebra ℚ AffGen → Prop
  | ef (k m : ℤ) :
      ClRel (algComm (R := ℚ) (FreeAlgebra.ι ℚ (.loop k 0)) (FreeAlgebra.ι ℚ (.loop m 1)))
        (FreeAlgebra.ι ℚ (.loop (k + m) 2) +
          if k + m = 0 then (k : ℚ) • FreeAlgebra.ι ℚ .central else 0)
  | he (k m : ℤ) :
      ClRel (algComm (R := ℚ) (FreeAlgebra.ι ℚ (.loop k 2)) (FreeAlgebra.ι ℚ (.loop m 0)))
        ((2 : ℚ) • FreeAlgebra.ι ℚ (.loop (k + m) 0))
  | hf (k m : ℤ) :
      ClRel (algComm (R := ℚ) (FreeAlgebra.ι ℚ (.loop k 2)) (FreeAlgebra.ι ℚ (.loop m 1)))
        ((-2 : ℚ) • FreeAlgebra.ι ℚ (.loop (k + m) 1))
  | hh (k m : ℤ) :
      ClRel (algComm (R := ℚ) (FreeAlgebra.ι ℚ (.loop k 2)) (FreeAlgebra.ι ℚ (.loop m 2)))
        (if k + m = 0 then (2 * k : ℚ) • FreeAlgebra.ι ℚ .central else 0)
  | ee (k m : ℤ) :
      ClRel (algComm (R := ℚ) (FreeAlgebra.ι ℚ (.loop k 0)) (FreeAlgebra.ι ℚ (.loop m 0))) 0
  | ff (k m : ℤ) :
      ClRel (algComm (R := ℚ) (FreeAlgebra.ι ℚ (.loop k 1)) (FreeAlgebra.ι ℚ (.loop m 1))) 0
  | central_comm (g : AffGen) :
      ClRel (algComm (R := ℚ) (FreeAlgebra.ι ℚ .central) (FreeAlgebra.ι ℚ g)) 0

/-- The classical universal enveloping algebra `U(sl2_hat)` over `ℚ`. -/
abbrev UAffSl2 : Type := RingQuot ClRel

/-- Canonical generator in `U(sl2_hat)`. -/
def clGen (g : AffGen) : UAffSl2 :=
  RingQuot.mkAlgHom ℚ ClRel (FreeAlgebra.ι ℚ g)

/-- Action of the level-`l` embedding `phi_l` on generators of `sl2_hat`:
`x ⊗ t^k ↦ x ⊗ t^(k * l)` and `c ↦ l • c`. -/
def phiGen (l : ℕ) : AffGen → UAffSl2
  | .loop k b => clGen (.loop (k * (l : ℤ)) b)
  | .central => (l : ℚ) • clGen .central

/-- Predicate characterizing the algebra homomorphism `U(phi_l) : U(sl2_hat) →ₐ[ℚ] U(sl2_hat)`. -/
def IsPhiMap (l : ℕ) (ψ : UAffSl2 →ₐ[ℚ] UAffSl2) : Prop :=
  ∀ g : AffGen, ψ (clGen g) = phiGen l g

/-- Generators of the Drinfeld–Jimbo `DeformRing`-form of `U_q(sl2_hat)`. -/
inductive QGen : Type
  | E0 | E1 | F0 | F1 | K0 | K0inv | K1 | K1inv | L0 | L1
  deriving DecidableEq

/-- The quantum Serre expression `a³b - c·a²ba + c·aba² - ba³`. -/
def serreExpr {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (c : R) (a b : A) : A :=
  a * a * a * b - c • (a * a * b * a) + c • (a * b * a * a) - b * a * a * a

/-- Defining relations of the Drinfeld–Jimbo `DeformRing`-form of `U_q(sl2_hat)`. -/
inductive UqRel (q : DeformRingˣ) :
    FreeAlgebra DeformRing QGen → FreeAlgebra DeformRing QGen → Prop
  | k0_mul_inv :
      UqRel q (FreeAlgebra.ι DeformRing .K0 * FreeAlgebra.ι DeformRing .K0inv) 1
  | k0inv_mul :
      UqRel q (FreeAlgebra.ι DeformRing .K0inv * FreeAlgebra.ι DeformRing .K0) 1
  | k1_mul_inv :
      UqRel q (FreeAlgebra.ι DeformRing .K1 * FreeAlgebra.ι DeformRing .K1inv) 1
  | k1inv_mul :
      UqRel q (FreeAlgebra.ι DeformRing .K1inv * FreeAlgebra.ι DeformRing .K1) 1
  | k0_k1 :
      UqRel q (FreeAlgebra.ι DeformRing .K0 * FreeAlgebra.ι DeformRing .K1)
        (FreeAlgebra.ι DeformRing .K1 * FreeAlgebra.ι DeformRing .K0)
  | l0_l1 :
      UqRel q (FreeAlgebra.ι DeformRing .L0 * FreeAlgebra.ι DeformRing .L1)
        (FreeAlgebra.ι DeformRing .L1 * FreeAlgebra.ι DeformRing .L0)
  | k0_l0 :
      UqRel q (FreeAlgebra.ι DeformRing .K0 * FreeAlgebra.ι DeformRing .L0)
        (FreeAlgebra.ι DeformRing .L0 * FreeAlgebra.ι DeformRing .K0)
  | k0_l1 :
      UqRel q (FreeAlgebra.ι DeformRing .K0 * FreeAlgebra.ι DeformRing .L1)
        (FreeAlgebra.ι DeformRing .L1 * FreeAlgebra.ι DeformRing .K0)
  | k1_l0 :
      UqRel q (FreeAlgebra.ι DeformRing .K1 * FreeAlgebra.ι DeformRing .L0)
        (FreeAlgebra.ι DeformRing .L0 * FreeAlgebra.ι DeformRing .K1)
  | k1_l1 :
      UqRel q (FreeAlgebra.ι DeformRing .K1 * FreeAlgebra.ι DeformRing .L1)
        (FreeAlgebra.ι DeformRing .L1 * FreeAlgebra.ι DeformRing .K1)
  | k0_def :
      UqRel q (FreeAlgebra.ι DeformRing .K0 - 1)
        (((q : DeformRing) - 1) • FreeAlgebra.ι DeformRing .L0)
  | k1_def :
      UqRel q (FreeAlgebra.ι DeformRing .K1 - 1)
        (((q : DeformRing) - 1) • FreeAlgebra.ι DeformRing .L1)
  | k0_e0 :
      UqRel q (FreeAlgebra.ι DeformRing .K0 * FreeAlgebra.ι DeformRing .E0)
        (((q : DeformRing) ^ 2) • (FreeAlgebra.ι DeformRing .E0 * FreeAlgebra.ι DeformRing .K0))
  | k0_e1 :
      UqRel q (FreeAlgebra.ι DeformRing .K0 * FreeAlgebra.ι DeformRing .E1)
        ((((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) •
          (FreeAlgebra.ι DeformRing .E1 * FreeAlgebra.ι DeformRing .K0))
  | k1_e0 :
      UqRel q (FreeAlgebra.ι DeformRing .K1 * FreeAlgebra.ι DeformRing .E0)
        ((((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) •
          (FreeAlgebra.ι DeformRing .E0 * FreeAlgebra.ι DeformRing .K1))
  | k1_e1 :
      UqRel q (FreeAlgebra.ι DeformRing .K1 * FreeAlgebra.ι DeformRing .E1)
        (((q : DeformRing) ^ 2) • (FreeAlgebra.ι DeformRing .E1 * FreeAlgebra.ι DeformRing .K1))
  | k0_f0 :
      UqRel q (FreeAlgebra.ι DeformRing .K0 * FreeAlgebra.ι DeformRing .F0)
        ((((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) •
          (FreeAlgebra.ι DeformRing .F0 * FreeAlgebra.ι DeformRing .K0))
  | k0_f1 :
      UqRel q (FreeAlgebra.ι DeformRing .K0 * FreeAlgebra.ι DeformRing .F1)
        (((q : DeformRing) ^ 2) • (FreeAlgebra.ι DeformRing .F1 * FreeAlgebra.ι DeformRing .K0))
  | k1_f0 :
      UqRel q (FreeAlgebra.ι DeformRing .K1 * FreeAlgebra.ι DeformRing .F0)
        (((q : DeformRing) ^ 2) • (FreeAlgebra.ι DeformRing .F0 * FreeAlgebra.ι DeformRing .K1))
  | k1_f1 :
      UqRel q (FreeAlgebra.ι DeformRing .K1 * FreeAlgebra.ι DeformRing .F1)
        ((((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) •
          (FreeAlgebra.ι DeformRing .F1 * FreeAlgebra.ι DeformRing .K1))
  | l0_e0 :
      UqRel q
        (FreeAlgebra.ι DeformRing .L0 * FreeAlgebra.ι DeformRing .E0 -
          ((q : DeformRing) ^ 2) • (FreeAlgebra.ι DeformRing .E0 * FreeAlgebra.ι DeformRing .L0))
        (((q : DeformRing) + 1) • FreeAlgebra.ι DeformRing .E0)
  | l0_e1 :
      UqRel q
        (FreeAlgebra.ι DeformRing .L0 * FreeAlgebra.ι DeformRing .E1 -
          (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) •
            (FreeAlgebra.ι DeformRing .E1 * FreeAlgebra.ι DeformRing .L0))
        ((-(((q⁻¹ : DeformRingˣ) : DeformRing) + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)) •
          FreeAlgebra.ι DeformRing .E1)
  | l1_e0 :
      UqRel q
        (FreeAlgebra.ι DeformRing .L1 * FreeAlgebra.ι DeformRing .E0 -
          (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) •
            (FreeAlgebra.ι DeformRing .E0 * FreeAlgebra.ι DeformRing .L1))
        ((-(((q⁻¹ : DeformRingˣ) : DeformRing) + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)) •
          FreeAlgebra.ι DeformRing .E0)
  | l1_e1 :
      UqRel q
        (FreeAlgebra.ι DeformRing .L1 * FreeAlgebra.ι DeformRing .E1 -
          ((q : DeformRing) ^ 2) • (FreeAlgebra.ι DeformRing .E1 * FreeAlgebra.ι DeformRing .L1))
        (((q : DeformRing) + 1) • FreeAlgebra.ι DeformRing .E1)
  | l0_f0 :
      UqRel q
        (FreeAlgebra.ι DeformRing .L0 * FreeAlgebra.ι DeformRing .F0 -
          (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) •
            (FreeAlgebra.ι DeformRing .F0 * FreeAlgebra.ι DeformRing .L0))
        ((-(((q⁻¹ : DeformRingˣ) : DeformRing) + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)) •
          FreeAlgebra.ι DeformRing .F0)
  | l0_f1 :
      UqRel q
        (FreeAlgebra.ι DeformRing .L0 * FreeAlgebra.ι DeformRing .F1 -
          ((q : DeformRing) ^ 2) • (FreeAlgebra.ι DeformRing .F1 * FreeAlgebra.ι DeformRing .L0))
        (((q : DeformRing) + 1) • FreeAlgebra.ι DeformRing .F1)
  | l1_f0 :
      UqRel q
        (FreeAlgebra.ι DeformRing .L1 * FreeAlgebra.ι DeformRing .F0 -
          ((q : DeformRing) ^ 2) • (FreeAlgebra.ι DeformRing .F0 * FreeAlgebra.ι DeformRing .L1))
        (((q : DeformRing) + 1) • FreeAlgebra.ι DeformRing .F0)
  | l1_f1 :
      UqRel q
        (FreeAlgebra.ι DeformRing .L1 * FreeAlgebra.ι DeformRing .F1 -
          (((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2) •
            (FreeAlgebra.ι DeformRing .F1 * FreeAlgebra.ι DeformRing .L1))
        ((-(((q⁻¹ : DeformRingˣ) : DeformRing) + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)) •
          FreeAlgebra.ι DeformRing .F1)
  | e0_f0 :
      UqRel q
        ((1 + ((q⁻¹ : DeformRingˣ) : DeformRing)) •
          (FreeAlgebra.ι DeformRing .E0 * FreeAlgebra.ι DeformRing .F0 -
            FreeAlgebra.ι DeformRing .F0 * FreeAlgebra.ι DeformRing .E0))
        (FreeAlgebra.ι DeformRing .K0inv * (FreeAlgebra.ι DeformRing .K0 + 1) *
          FreeAlgebra.ι DeformRing .L0)
  | e1_f1 :
      UqRel q
        ((1 + ((q⁻¹ : DeformRingˣ) : DeformRing)) •
          (FreeAlgebra.ι DeformRing .E1 * FreeAlgebra.ι DeformRing .F1 -
            FreeAlgebra.ι DeformRing .F1 * FreeAlgebra.ι DeformRing .E1))
        (FreeAlgebra.ι DeformRing .K1inv * (FreeAlgebra.ι DeformRing .K1 + 1) *
          FreeAlgebra.ι DeformRing .L1)
  | e0_f1 :
      UqRel q (FreeAlgebra.ι DeformRing .E0 * FreeAlgebra.ι DeformRing .F1)
        (FreeAlgebra.ι DeformRing .F1 * FreeAlgebra.ι DeformRing .E0)
  | e1_f0 :
      UqRel q (FreeAlgebra.ι DeformRing .E1 * FreeAlgebra.ι DeformRing .F0)
        (FreeAlgebra.ι DeformRing .F0 * FreeAlgebra.ι DeformRing .E1)
  | serre_e1_e0 :
      UqRel q
        (serreExpr ((q : DeformRing) ^ 2 + 1 + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)
          (FreeAlgebra.ι DeformRing .E1) (FreeAlgebra.ι DeformRing .E0)) 0
  | serre_e0_e1 :
      UqRel q
        (serreExpr ((q : DeformRing) ^ 2 + 1 + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)
          (FreeAlgebra.ι DeformRing .E0) (FreeAlgebra.ι DeformRing .E1)) 0
  | serre_f1_f0 :
      UqRel q
        (serreExpr ((q : DeformRing) ^ 2 + 1 + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)
          (FreeAlgebra.ι DeformRing .F1) (FreeAlgebra.ι DeformRing .F0)) 0
  | serre_f0_f1 :
      UqRel q
        (serreExpr ((q : DeformRing) ^ 2 + 1 + ((q⁻¹ : DeformRingˣ) : DeformRing) ^ 2)
          (FreeAlgebra.ι DeformRing .F0) (FreeAlgebra.ι DeformRing .F1)) 0

/-- The Drinfeld–Jimbo quantum affine algebra `U_q(sl2_hat)` over `DeformRing`. -/
abbrev UqAffSl2 (q : DeformRingˣ) : Type := RingQuot (UqRel q)

/-- Canonical generator in `UqAffSl2 q`. -/
noncomputable def qGen (q : DeformRingˣ) (g : QGen) : UqAffSl2 q :=
  RingQuot.mkAlgHom DeformRing (UqRel q) (FreeAlgebra.ι DeformRing g)

/-- Standard Drinfeld–Jimbo comultiplication on generators of `UqAffSl2 q`. -/
noncomputable def comulGen (q : DeformRingˣ) : QGen → UqAffSl2 q ⊗[DeformRing] UqAffSl2 q
  | .E0 => qGen q .E0 ⊗ₜ[DeformRing] 1 + qGen q .K0 ⊗ₜ[DeformRing] qGen q .E0
  | .E1 => qGen q .E1 ⊗ₜ[DeformRing] 1 + qGen q .K1 ⊗ₜ[DeformRing] qGen q .E1
  | .F0 => qGen q .F0 ⊗ₜ[DeformRing] qGen q .K0inv + 1 ⊗ₜ[DeformRing] qGen q .F0
  | .F1 => qGen q .F1 ⊗ₜ[DeformRing] qGen q .K1inv + 1 ⊗ₜ[DeformRing] qGen q .F1
  | .K0 => qGen q .K0 ⊗ₜ[DeformRing] qGen q .K0
  | .K0inv => qGen q .K0inv ⊗ₜ[DeformRing] qGen q .K0inv
  | .K1 => qGen q .K1 ⊗ₜ[DeformRing] qGen q .K1
  | .K1inv => qGen q .K1inv ⊗ₜ[DeformRing] qGen q .K1inv
  | .L0 => qGen q .L0 ⊗ₜ[DeformRing] qGen q .K0 + 1 ⊗ₜ[DeformRing] qGen q .L0
  | .L1 => qGen q .L1 ⊗ₜ[DeformRing] qGen q .K1 + 1 ⊗ₜ[DeformRing] qGen q .L1

/-- Predicate characterizing the Drinfeld–Jimbo comultiplication on `UqAffSl2 q`. -/
def IsComul (q : DeformRingˣ)
    (Δ : UqAffSl2 q →ₐ[DeformRing] UqAffSl2 q ⊗[DeformRing] UqAffSl2 q) : Prop :=
  ∀ g : QGen, Δ (qGen q g) = comulGen q g

/-- Action of the `q = 1` specialization `UqAffSl2 q →ₐ[ℚ] UAffSl2` on generators. -/
def specGen : QGen → UAffSl2
  | .E1 => clGen (.loop 0 0)
  | .F1 => clGen (.loop 0 1)
  | .L1 => clGen (.loop 0 2)
  | .E0 => clGen (.loop 1 1)
  | .F0 => clGen (.loop (-1) 0)
  | .L0 => clGen .central - clGen (.loop 0 2)
  | .K0 => 1
  | .K0inv => 1
  | .K1 => 1
  | .K1inv => 1

/-- Predicate characterizing the `q = 1` specialization `UqAffSl2 q →ₐ[ℚ] UAffSl2`. -/
def IsSpec (q : DeformRingˣ) (s : UqAffSl2 q →ₐ[ℚ] UAffSl2) : Prop :=
  (∀ r : DeformRing, s (algebraMap DeformRing (UqAffSl2 q) r) =
    (PowerSeries.constantCoeff r) • (1 : UAffSl2)) ∧
  (∀ g : QGen, s (qGen q g) = specGen g)

/-- Question of MO 77092: for every positive integer `l`, the level-`l` embedding `phi_l` of
`sl2_hat` can be deformed to a comultiplication-preserving homomorphism of quantum affine
algebras `UqAffSl2 q' →ₐ[DeformRing] UqAffSl2 q`. -/
theorem main :
    ∀ l : ℕ, 1 ≤ l →
      ∃ (q q' : DeformRingˣ),
        PowerSeries.constantCoeff (q : DeformRing) = 1 ∧
        PowerSeries.coeff 1 (q : DeformRing) ≠ 0 ∧
        PowerSeries.constantCoeff (q' : DeformRing) = 1 ∧
        ∃ Φ : UqAffSl2 q' →ₐ[DeformRing] UqAffSl2 q,
          (∀ (Δ' : UqAffSl2 q' →ₐ[DeformRing] UqAffSl2 q' ⊗[DeformRing] UqAffSl2 q')
             (Δ : UqAffSl2 q →ₐ[DeformRing] UqAffSl2 q ⊗[DeformRing] UqAffSl2 q),
            IsComul q' Δ' → IsComul q Δ →
              Δ.comp Φ = (Algebra.TensorProduct.map Φ Φ).comp Δ') ∧
          (∀ (s' : UqAffSl2 q' →ₐ[ℚ] UAffSl2) (s : UqAffSl2 q →ₐ[ℚ] UAffSl2)
             (ψ : UAffSl2 →ₐ[ℚ] UAffSl2),
            IsSpec q' s' → IsSpec q s → IsPhiMap l ψ →
              s.comp (Φ.restrictScalars ℚ) = ψ.comp s') := by
  sorry

end OMA.S_mo_77092
