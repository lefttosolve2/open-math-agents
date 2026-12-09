import Mathlib

/-!
# Are 2d gauge anomalies determined by genus-one data?

Source: https://mathoverflow.net/questions/284465 (Theo Johnson-Freyd, 2017-10-26)

For a finite group `G` and a 3-cohomology class `α ∈ H³(BG; U(1))`, each closed oriented
3-manifold `X` equipped with a principal `G`-bundle `P : X → BG` yields a pairing
`∫_X P*α ∈ U(1)`. Restricting `X` to genus-one mapping tori
`T(γ) = (T² × [0, 1]) / ((x, y), 0) ~ (γ(x, y), 1)` for `γ ∈ SL(2, ℤ)`, the question asks
whether `α` is necessarily determined by the values `∫_{T(γ)} P*α` over all `γ ∈ SL(2, ℤ)`
and all `P : T(γ) → BG`.

Formalization notes:
* `U(1) ≃ ℝ / ℤ` is represented additively as `AddCircle (1 : ℝ)`.
* Since `BG` and `T(γ)` are aspherical (`K(G, 1)` and `K(π₁(T(γ)), 1)` respectively),
  `H³(BG; U(1))` is the inhomogeneous bar group cohomology `Z³(G; U(1)) / B³(G; U(1))` with
  trivial `G`-action, and principal `G`-bundles `P : T(γ) → BG` up to homotopy correspond
  to group homomorphisms `P : π₁(T(γ)) →* G`, where `π₁(T(γ)) = ℤ² ⋊_γ ℤ`.
* In the bar complex of `π₁(T(γ)) = ℤ² ⋊_γ ℤ`, the fundamental 3-class `[T(γ)]` is
  represented by `prismChain γ ++ liftZ2Chain γ W` for any 3-chain `W` in `ℤ²` whose bar
  boundary satisfies `∂₃ W = γ_*([T²]) - [T²]` (such a `W` exists for every `γ ∈ SL(2, ℤ)`
  since `det γ = 1`, and any two choices differ by a 3-boundary in `ℤ²` because `H₃(ℤ²; ℤ) = 0`,
  giving the same pairing against every 3-cocycle).
-/

namespace OMA.S_mo_284465

/-- The inhomogeneous 3-cocycle condition for a 3-cochain `α : G³ → ℝ/ℤ` (trivial `G`-action). -/
def IsThreeCocycle {G : Type*} [Group G] (α : G → G → G → AddCircle (1 : ℝ)) : Prop :=
  ∀ w x y z : G,
    α x y z - α (w * x) y z + α w (x * y) z - α w x (y * z) + α w x y = 0

/-- The inhomogeneous 2-coboundary `d² β : G³ → ℝ/ℤ` (trivial `G`-action). -/
def coboundary2 {G : Type*} [Group G] (β : G → G → AddCircle (1 : ℝ))
    (x y z : G) : AddCircle (1 : ℝ) :=
  β y z - β (x * y) z + β x (y * z) - β x y

/-- `α` is a 3-coboundary, i.e., represents `0 ∈ H³(BG; U(1))`. -/
def IsThreeCoboundary {G : Type*} [Group G] (α : G → G → G → AddCircle (1 : ℝ)) : Prop :=
  ∃ β : G → G → AddCircle (1 : ℝ), ∀ x y z : G, α x y z = coboundary2 β x y z

/-- The `ℤ`-action of `γ ∈ SL(2, ℤ)` on `Multiplicative (Fin 2 → ℤ)`. -/
def mappingTorusAction (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    Multiplicative ℤ →* MulAut (Multiplicative (Fin 2 → ℤ)) :=
  zpowersHom (MulAut (Multiplicative (Fin 2 → ℤ)))
    (AddEquiv.toMultiplicative (Matrix.SpecialLinearGroup.toLin' γ).toAddEquiv)

/-- The fundamental group `π₁(T(γ)) = ℤ² ⋊_γ ℤ` of the genus-one mapping torus `T(γ)`. -/
abbrev MappingTorusGroup (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Type :=
  Multiplicative (Fin 2 → ℤ) ⋊[mappingTorusAction γ] Multiplicative ℤ

/-- First standard basis vector of `ℤ²`. -/
def e1 : Fin 2 → ℤ := ![1, 0]

/-- Second standard basis vector of `ℤ²`. -/
def e2 : Fin 2 → ℤ := ![0, 1]

/-- The bar-complex 3-boundary of a 3-chain in `ℤ²`, evaluated at a pair `p ∈ ℤ² × ℤ²`. -/
def z2Boundary3 (W : List (ℤ × ((Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ))))
    (p : (Fin 2 → ℤ) × (Fin 2 → ℤ)) : ℤ :=
  (W.map fun ⟨c, x, y, z⟩ =>
    (if (y, z) = p then c else 0) -
    (if (x + y, z) = p then c else 0) +
    (if (x, y + z) = p then c else 0) -
    (if (x, y) = p then c else 0)).sum

/-- The 2-chain `γ_*([T²]) - [T²]` in the bar complex of `ℤ²`, evaluated at `p`. -/
def torusDiff (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (p : (Fin 2 → ℤ) × (Fin 2 → ℤ)) : ℤ :=
  let a' := γ.1.mulVec e1
  let b' := γ.1.mulVec e2
  (if (a', b') = p then 1 else 0) -
  (if (b', a') = p then 1 else 0) -
  (if (e1, e2) = p then 1 else 0) +
  (if (e2, e1) = p then 1 else 0)

/-- `W` is a 3-chain in `ℤ²` with `∂₃ W = γ_*([T²]) - [T²]`. -/
def IsHomotopyChain (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (W : List (ℤ × ((Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ)))) : Prop :=
  ∀ p, z2Boundary3 W p = torusDiff γ p

/-- The 6-simplex prism 3-chain in `π₁(T(γ))` with boundary `[T²] - γ_*([T²])`. -/
def prismChain (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    List (ℤ × (MappingTorusGroup γ × MappingTorusGroup γ × MappingTorusGroup γ)) :=
  let a : MappingTorusGroup γ := SemidirectProduct.inl (Multiplicative.ofAdd e1)
  let b : MappingTorusGroup γ := SemidirectProduct.inl (Multiplicative.ofAdd e2)
  let c : MappingTorusGroup γ := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  let a' : MappingTorusGroup γ := SemidirectProduct.inl (Multiplicative.ofAdd (γ.1.mulVec e1))
  let b' : MappingTorusGroup γ := SemidirectProduct.inl (Multiplicative.ofAdd (γ.1.mulVec e2))
  [(1, (c, a, b)), (-1, (a', c, b)), (1, (a', b', c)),
   (-1, (c, b, a)), (1, (b', c, a)), (-1, (b', a', c))]

/-- Lift a 3-chain in `ℤ²` into `π₁(T(γ)) = ℤ² ⋊_γ ℤ`. -/
def liftZ2Chain (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (W : List (ℤ × ((Fin 2 → ℤ) × (Fin 2 → ℤ) × (Fin 2 → ℤ)))) :
    List (ℤ × (MappingTorusGroup γ × MappingTorusGroup γ × MappingTorusGroup γ)) :=
  W.map fun ⟨k, u, v, w⟩ =>
    (k, (SemidirectProduct.inl (Multiplicative.ofAdd u),
         SemidirectProduct.inl (Multiplicative.ofAdd v),
         SemidirectProduct.inl (Multiplicative.ofAdd w)))

/-- Pair the pushforward of a 3-chain along `P : H →* G` with a 3-cochain `α` on `G`. -/
def evalPullback {H G : Type*} [Group H] [Group G] (P : H →* G)
    (ch : List (ℤ × (H × H × H))) (α : G → G → G → AddCircle (1 : ℝ)) :
    AddCircle (1 : ℝ) :=
  (ch.map fun ⟨k, x, y, z⟩ => k • α (P x) (P y) (P z)).sum

/-- MO 284465: Is every cohomology class `α ∈ H³(BG; U(1))` for a finite group `G`
determined by its integrals `∫_{T(γ)} P*α` over all genus-one mapping tori `T(γ)`
(`γ ∈ SL(2, ℤ)`) and all principal `G`-bundles `P : T(γ) → BG`? -/
theorem main :
    ∀ (G : Type) [Group G] [Fintype G]
      (α₁ α₂ : G → G → G → AddCircle (1 : ℝ)),
      IsThreeCocycle α₁ → IsThreeCocycle α₂ →
      (∀ (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) (P : MappingTorusGroup γ →* G),
        (∃ W, IsHomotopyChain γ W) ∧
        ∀ W, IsHomotopyChain γ W →
          evalPullback P (prismChain γ ++ liftZ2Chain γ W) α₁ =
            evalPullback P (prismChain γ ++ liftZ2Chain γ W) α₂) →
      IsThreeCoboundary (fun x y z => α₁ x y z - α₂ x y z) := by
  sorry

end OMA.S_mo_284465
