import Mathlib

/-!
# Action of Lusztig braid group operators on locally finite part

Let `U_q(g)` be a Drinfel'd–Jimbo quantum group acting on itself by the left adjoint action
`ad(u)(x) = ∑ u_{(1)} x S(u_{(2)})`, and let `F_l(U_q(g)) = {x ∈ U_q(g) | dim ad(U_q(g))(x) < ∞}`
be its locally finite part with Peter–Weyl decomposition
`F_l(U_q(g)) = ⊕_{μ ∈ R} ad(U_q(g))(K_{-μ})`. Are the cyclic `ad`-modules `ad(U_q(g))(K_{-μ})`
invariant under the action of the Lusztig braid group operators?

*Reference:* [MathOverflow 476796](https://mathoverflow.net/questions/476796)
-/

namespace OMA.S_mo_476796

open scoped BigOperators TensorProduct

/-- A finite-type symmetrizable Cartan datum of rank `n`: an `n × n` generalized Cartan matrix `A`
symmetrized by positive integers `d` such that `diag(d) * A` is symmetric positive definite. -/
structure CartanDatum (n : ℕ) where
  A : Matrix (Fin n) (Fin n) ℤ
  d : Fin n → ℕ
  d_pos : ∀ i, 0 < d i
  diag : ∀ i, A i i = 2
  off_diag_nonpos : ∀ i j, i ≠ j → A i j ≤ 0
  symm : ∀ i j, (d i : ℤ) * A i j = (d j : ℤ) * A j i
  posDef : (Matrix.of fun i j : Fin n => ((d i : ℤ) * A i j : ℝ)).PosDef

/-- The parameter `q_i = q^{d_i}` attached to the `i`-th simple root. -/
def qStep {n : ℕ} (C : CartanDatum n) {k : Type} [Field k] (q : kˣ) (i : Fin n) : kˣ :=
  q ^ C.d i

/-- The denominator `x - x⁻¹` of quantum integers at `x ∈ kˣ`. -/
def qDenom {k : Type} [Field k] (x : kˣ) : k :=
  (x : k) - ((x⁻¹ : kˣ) : k)

/-- The quantum integer `[m]_x = (x^m - x^{-m}) / (x - x⁻¹)`. -/
noncomputable def qInt {k : Type} [Field k] (x : kˣ) (m : ℕ) : k :=
  (((x ^ m : kˣ) : k) - (((x⁻¹ : kˣ) ^ m : kˣ) : k)) / qDenom x

/-- The quantum factorial `[m]_x! = ∏_{j=1}^m [j]_x`. -/
noncomputable def qFactorial {k : Type} [Field k] (x : kˣ) (m : ℕ) : k :=
  ∏ j ∈ Finset.Icc 1 m, qInt x j

/-- The `r`-th divided power `u^{(r)} = u^r / [r]_x!`. -/
noncomputable def dividedPower {k : Type} [Field k] {B : Type} [Ring B] [Algebra k B]
    (x : kˣ) (u : B) (r : ℕ) : B :=
  (qFactorial x r)⁻¹ • u ^ r

/-- The `i`-th simple root basis vector `α_i` in the root lattice `Fin n → ℤ`. -/
noncomputable def simpleRoot {n : ℕ} (i : Fin n) : Fin n → ℤ :=
  Pi.single i 1

/-- The pairing `⟨α_i^∨, μ⟩ = ∑_j μ_j A_{i,j}` for `μ = ∑_j μ_j α_j` in the root lattice. -/
def corootPair {n : ℕ} (C : CartanDatum n) (i : Fin n) (μ : Fin n → ℤ) : ℤ :=
  ∑ j : Fin n, μ j * C.A i j

/-- The simple reflection `s_i(μ) = μ - ⟨α_i^∨, μ⟩ α_i` on the root lattice. -/
noncomputable def simpleReflection {n : ℕ} (C : CartanDatum n)
    (i : Fin n) (μ : Fin n → ℤ) : Fin n → ℤ :=
  μ - corootPair C i μ • simpleRoot i

/-- The defining Drinfel'd–Jimbo Chevalley–Serre relations in a `k`-algebra `B` for generators
`e_i`, `f_i` (`i : Fin n`) and `κ_μ` (`μ : Fin n → ℤ`). -/
def SatisfiesDJRelations {n : ℕ} (C : CartanDatum n) {k : Type} [Field k] (q : kˣ)
    {B : Type} [Ring B] [Algebra k B]
    (e f : Fin n → B) (κ : (Fin n → ℤ) → B) : Prop :=
  κ 0 = 1 ∧
  (∀ μ ν : Fin n → ℤ, κ (μ + ν) = κ μ * κ ν) ∧
  (∀ i j : Fin n,
    κ (simpleRoot i) * e j * κ (-simpleRoot i) =
      (((qStep C q i ^ C.A i j : kˣ) : k)) • e j) ∧
  (∀ i j : Fin n,
    κ (simpleRoot i) * f j * κ (-simpleRoot i) =
      (((qStep C q i ^ (-C.A i j) : kˣ) : k)) • f j) ∧
  (∀ i j : Fin n,
    e i * f j - f j * e i =
      if i = j then
        (qDenom (qStep C q i))⁻¹ • (κ (simpleRoot i) - κ (-simpleRoot i))
      else 0) ∧
  (∀ i j : Fin n, i ≠ j →
    let m := 1 + (-C.A i j).toNat
    ∑ r ∈ Finset.range (m + 1),
      (-1 : k) ^ r •
        (dividedPower (qStep C q i) (e i) r * e j *
          dividedPower (qStep C q i) (e i) (m - r)) = 0) ∧
  (∀ i j : Fin n, i ≠ j →
    let m := 1 + (-C.A i j).toNat
    ∑ r ∈ Finset.range (m + 1),
      (-1 : k) ^ r •
        (dividedPower (qStep C q i) (f i) r * f j *
          dividedPower (qStep C q i) (f i) (m - r)) = 0)

/-- Distinguished generators `E_i`, `F_i`, and `K_μ` (`μ` in the root lattice) of a
Drinfel'd–Jimbo quantum group `U_q(g)`. -/
structure DrinfeldJimboGenerators {n : ℕ} (C : CartanDatum n) (k : Type) [Field k]
    (q : kˣ) (U : Type) [Ring U] [Algebra k U] where
  E : Fin n → U
  F : Fin n → U
  K : (Fin n → ℤ) → U

/-- Predicate asserting that `(U, G)` is the Drinfel'd–Jimbo quantum group `U_q(g)`: `U` is the
universal `k`-algebra presented by the Chevalley–Serre relations for `(C, q)` equipped with its
standard Hopf algebra structure. -/
def IsDrinfeldJimboQuantumGroup {n : ℕ} {C : CartanDatum n} {k : Type} [Field k] {q : kˣ}
    {U : Type} [Ring U] [HopfAlgebra k U]
    (G : DrinfeldJimboGenerators C k q U) : Prop :=
  SatisfiesDJRelations C q G.E G.F G.K ∧
  (∀ (B : Type) [Ring B] [Algebra k B] (e f : Fin n → B) (κ : (Fin n → ℤ) → B),
    SatisfiesDJRelations C q e f κ →
    ∃! φ : U →ₐ[k] B,
      (∀ i, φ (G.E i) = e i) ∧ (∀ i, φ (G.F i) = f i) ∧ (∀ μ, φ (G.K μ) = κ μ)) ∧
  (∀ μ : Fin n → ℤ, Coalgebra.comul (R := k) (G.K μ) = G.K μ ⊗ₜ[k] G.K μ) ∧
  (∀ i : Fin n,
    Coalgebra.comul (R := k) (G.E i) =
      G.E i ⊗ₜ[k] 1 + G.K (simpleRoot i) ⊗ₜ[k] G.E i) ∧
  (∀ i : Fin n,
    Coalgebra.comul (R := k) (G.F i) =
      G.F i ⊗ₜ[k] G.K (-simpleRoot i) + 1 ⊗ₜ[k] G.F i) ∧
  (∀ μ : Fin n → ℤ, Coalgebra.counit (R := k) (G.K μ) = 1) ∧
  (∀ i : Fin n, Coalgebra.counit (R := k) (G.E i) = 0) ∧
  (∀ i : Fin n, Coalgebra.counit (R := k) (G.F i) = 0) ∧
  (∀ μ : Fin n → ℤ, HopfAlgebra.antipode k (G.K μ) = G.K (-μ)) ∧
  (∀ i : Fin n, HopfAlgebra.antipode k (G.E i) = -(G.K (-simpleRoot i) * G.E i)) ∧
  (∀ i : Fin n, HopfAlgebra.antipode k (G.F i) = -(G.F i * G.K (simpleRoot i)))

/-- The linear map `U ⊗_k U →ₗ[k] U` sending `a ⊗ b ↦ a * x * S(b)`. -/
noncomputable def mulAntipodeMap (k U : Type) [Field k] [Ring U]
    [HopfAlgebra k U] (x : U) : U ⊗[k] U →ₗ[k] U :=
  TensorProduct.lift
    ((LinearMap.mul k U).compl₂
      ((LinearMap.mulLeft k x).comp (HopfAlgebra.antipode k)))

/-- The left adjoint action `ad(u)(x) = ∑ u_{(1)} x S(u_{(2)})` on a Hopf algebra `U`, expressed
as the `k`-linear map `u ↦ ad(u)(x)`. -/
noncomputable def leftAdjointMap (k U : Type) [Field k] [Ring U]
    [HopfAlgebra k U] (x : U) : U →ₗ[k] U :=
  (mulAntipodeMap k U x).comp (Coalgebra.comul (R := k) (A := U))

/-- The cyclic `ad`-module `ad(U)(x) = {ad(u)(x) | u ∈ U}` as a `k`-subspace of `U`. -/
noncomputable def cyclicAdModule (k U : Type) [Field k] [Ring U]
    [HopfAlgebra k U] (x : U) : Submodule k U :=
  LinearMap.range (leftAdjointMap k U x)

/-- The locally finite part `F_l(U) = {x ∈ U | dim_k(ad(U)(x)) < ∞}`. -/
def locallyFinitePart (k U : Type) [Field k] [Ring U]
    [HopfAlgebra k U] : Set U :=
  {x : U | Module.Finite k (cyclicAdModule k U x)}

/-- The Joseph–Letzter Peter–Weyl index set `R = Q ∩ 2 P⁺` of root-lattice elements whose pairing
with every simple coroot is a nonnegative even integer. -/
def peterWeylWeights {n : ℕ} (C : CartanDatum n) : Set (Fin n → ℤ) :=
  {μ | ∀ i : Fin n, 0 ≤ corootPair C i μ ∧ 2 ∣ corootPair C i μ}

/-- The Peter–Weyl direct-sum decomposition `F_l(U_q(g)) = ⊕_{μ ∈ R} ad(U_q(g))(K_{-μ})`. -/
def HasPeterWeylDecomposition {n : ℕ} {C : CartanDatum n} {k : Type} [Field k] {q : kˣ}
    {U : Type} [Ring U] [HopfAlgebra k U]
    (G : DrinfeldJimboGenerators C k q U) (R : Set (Fin n → ℤ)) : Prop :=
  (∀ x : U, x ∈ locallyFinitePart k U ↔
    x ∈ ⨆ μ ∈ R, cyclicAdModule k U (G.K (-μ))) ∧
  iSupIndep (fun μ : R => cyclicAdModule k U (G.K (-μ.1)))

/-- Lusztig's braid group automorphism `T_i = T''_{i,1} : U_q(g) ≃ₐ[k] U_q(g)` attached to the
`i`-th simple root. -/
def IsLusztigBraidOperator {n : ℕ} {C : CartanDatum n} {k : Type} [Field k] {q : kˣ}
    {U : Type} [Ring U] [Algebra k U] (G : DrinfeldJimboGenerators C k q U)
    (i : Fin n) (T : U ≃ₐ[k] U) : Prop :=
  let qi := qStep C q i
  (∀ μ : Fin n → ℤ, T (G.K μ) = G.K (simpleReflection C i μ)) ∧
  T (G.E i) = -(G.F i * G.K (simpleRoot i)) ∧
  T (G.F i) = -(G.K (-simpleRoot i) * G.E i) ∧
  (∀ j : Fin n, j ≠ i →
    let m := (-C.A i j).toNat
    T (G.E j) = ∑ r ∈ Finset.range (m + 1),
      ((-1 : k) ^ r * (((qi⁻¹ ^ r : kˣ) : k))) •
        (dividedPower qi (G.E i) (m - r) * G.E j * dividedPower qi (G.E i) r)) ∧
  (∀ j : Fin n, j ≠ i →
    let m := (-C.A i j).toNat
    T (G.F j) = ∑ r ∈ Finset.range (m + 1),
      ((-1 : k) ^ r * (((qi ^ r : kˣ) : k))) •
        (dividedPower qi (G.F i) r * G.F j * dividedPower qi (G.F i) (m - r)))

theorem main :
    ∀ (n : ℕ), 0 < n →
      ∀ (C : CartanDatum n) (k : Type) [Field k] [CharZero k] (q : kˣ),
        ¬ IsOfFinOrder q →
        ∀ (U : Type) [Ring U] [HopfAlgebra k U]
          (G : DrinfeldJimboGenerators C k q U),
          IsDrinfeldJimboQuantumGroup G →
          HasPeterWeylDecomposition G (peterWeylWeights C) →
          ∀ (i : Fin n) (T : U ≃ₐ[k] U),
            IsLusztigBraidOperator G i T →
            ∀ μ ∈ peterWeylWeights C,
              ∀ x ∈ cyclicAdModule k U (G.K (-μ)),
                T x ∈ cyclicAdModule k U (G.K (-μ)) := by
  sorry

end OMA.S_mo_476796
