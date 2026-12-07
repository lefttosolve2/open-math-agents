import Mathlib

/-!
# Equivariant L-infinity structure associated to a DGBV algebra

Source: https://mathoverflow.net/questions/319258

Let `V` be a differential graded Batalin-Vilkovisky (DGBV) algebra over `ℂ`: a commutative
differential graded algebra with differential `∂` of degree `+1`, equipped with a BV operator
`Δ : V → V` of degree `-1` satisfying `Δ² = 0`, `∂ Δ + Δ ∂ = 0`, and
`[x, y · z] = [x, y] · z + (-1)^{(|x| - 1)|y|} y · [x, z]` where
`[x, y] := (-1)^{|x|} (Δ(x y) - (Δ x) · y - (-1)^{|x|} x · (Δ y))`.
Form the `S¹`-equivariant complex `V_{S¹} := V ⊗ ℂ[u⁻¹]` (where `ℂ[u⁻¹]` denotes
`ℂ[[u]][u⁻¹] / u ℂ[[u]]` with `|u| = 2`) with differential `∂_{S¹} := ∂ + u Δ` and homology-level
bracket `[x, y]_{S¹} := (Δ x₀) · (Δ y₀)` of degree `-2`.

Does the homology-level bracket `[-, -]_{S¹}` naturally come from an `L_∞` structure
`(V_{S¹}, ℓ¹_{S¹} = ∂_{S¹}, ℓ²_{S¹}, ℓ³_{S¹}, …)` with `ℓʲ_{S¹}` of degree `4 - 3j`?
-/

namespace OMA.S_mo_319258

universe u

noncomputable section

/-- The Batalin-Vilkovisky bracket `[x, y] := (-1)^{|x|}(Δ(xy) - (Δ x)y - (-1)^{|x|} x(Δ y))`
associated to a linear operator `Δ` on a `ℂ`-algebra `V`, for `x` of homogeneous degree `p`. -/
def bvBracket {V : Type u} [Ring V] [Algebra ℂ V] (bv : V →ₗ[ℂ] V) (p : ℤ) (x y : V) : V :=
  ((-1 : ℤˣ) ^ p).val • (bv (x * y) - bv x * y - ((-1 : ℤˣ) ^ p).val • (x * bv y))

/-- A differential graded Batalin-Vilkovisky (DGBV) algebra over `ℂ`: a `ℤ`-graded unital
associative graded-commutative `ℂ`-algebra with a degree-`(+1)` differential `d` and a
degree-`(-1)` BV operator `bv` satisfying `bv² = 0`, `d ∘ bv + bv ∘ d = 0`, and the graded
Poisson derivation identity for `bvBracket`. -/
structure DGBVAlgebra where
  carrier : Type u
  [instRing : Ring carrier]
  [instAlgebra : Algebra ℂ carrier]
  deg : ℤ → Submodule ℂ carrier
  isInternal : DirectSum.IsInternal deg
  one_mem : (1 : carrier) ∈ deg 0
  mul_mem : ∀ {p q : ℤ} {x y : carrier}, x ∈ deg p → y ∈ deg q → x * y ∈ deg (p + q)
  mul_comm_graded : ∀ {p q : ℤ} {x y : carrier},
    x ∈ deg p → y ∈ deg q → x * y = ((-1 : ℤˣ) ^ (p * q)).val • (y * x)
  d : carrier →ₗ[ℂ] carrier
  d_mem : ∀ {p : ℤ} {x : carrier}, x ∈ deg p → d x ∈ deg (p + 1)
  d_sq : ∀ x : carrier, d (d x) = 0
  d_mul : ∀ {p q : ℤ} {x y : carrier},
    x ∈ deg p → y ∈ deg q → d (x * y) = d x * y + ((-1 : ℤˣ) ^ p).val • (x * d y)
  bv : carrier →ₗ[ℂ] carrier
  bv_mem : ∀ {p : ℤ} {x : carrier}, x ∈ deg p → bv x ∈ deg (p - 1)
  bv_sq : ∀ x : carrier, bv (bv x) = 0
  d_bv_add_bv_d : ∀ x : carrier, d (bv x) + bv (d x) = 0
  bvBracket_mul : ∀ {p q r : ℤ} {x y z : carrier},
    x ∈ deg p → y ∈ deg q → z ∈ deg r →
      bvBracket bv p x (y * z) =
        bvBracket bv p x y * z + ((-1 : ℤˣ) ^ ((p - 1) * q)).val • (y * bvBracket bv p x z)

instance (V : DGBVAlgebra.{u}) : Ring V.carrier := V.instRing

instance (V : DGBVAlgebra.{u}) : Algebra ℂ V.carrier := V.instAlgebra

/-- A morphism of DGBV algebras over `ℂ`: a degree-`0` `ℂ`-algebra homomorphism commuting with
both `d` and `bv`. -/
structure DGBVHom (V W : DGBVAlgebra.{u}) where
  toAlgHom : V.carrier →ₐ[ℂ] W.carrier
  map_deg : ∀ {p : ℤ} {x : V.carrier}, x ∈ V.deg p → toAlgHom x ∈ W.deg p
  map_d : ∀ x : V.carrier, toAlgHom (V.d x) = W.d (toAlgHom x)
  map_bv : ∀ x : V.carrier, toAlgHom (V.bv x) = W.bv (toAlgHom x)

/-- The underlying `ℂ`-module of the `S¹`-equivariant complex `V_{S¹} = V ⊗ ℂ[u⁻¹]`, where
`ℂ[u⁻¹] = ℂ[[u]][u⁻¹] / u ℂ[[u]]`: elements `x = x₀ + u⁻¹ x₁ + ⋯ + u⁻ᵏ xₖ` are finitely
supported sequences `ℕ →₀ V` indexed by the exponent of `u⁻¹`. -/
abbrev EquivSpace (V : DGBVAlgebra.{u}) : Type u := ℕ →₀ V.carrier

/-- Homogeneous subspace of degree `n` in `V_{S¹}` (with `|u| = 2`, so `|u⁻ᵏ| = -2k`):
`x = ∑ₖ u⁻ᵏ xₖ` has degree `n` iff `xₖ ∈ V^{n + 2k}` for every `k ≥ 0`. -/
def equivDeg (V : DGBVAlgebra.{u}) (n : ℤ) : Submodule ℂ (EquivSpace V) where
  carrier := {x | ∀ k : ℕ, x k ∈ V.deg (n + 2 * (k : ℤ))}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' := fun hx hy k => Submodule.add_mem _ (hx k) (hy k)
  smul_mem' := fun c _ hx k => Submodule.smul_mem _ c (hx k)

/-- The `S¹`-equivariant differential `∂_{S¹} = ∂ + u Δ` of degree `+1` on `V_{S¹}`
(modulo `u V[[u]]`, so `u · (u⁰ x₀) = 0` and `u · (u⁻⁽ᵏ⁺¹⁾ xₖ₊₁) = u⁻ᵏ xₖ₊₁`). -/
def equivDiff (V : DGBVAlgebra.{u}) : EquivSpace V →ₗ[ℂ] EquivSpace V :=
  Finsupp.lsum ℂ fun k : ℕ =>
    match k with
    | 0 => (Finsupp.lsingle (R := ℂ) 0).comp V.d
    | m + 1 =>
        (Finsupp.lsingle (R := ℂ) (m + 1)).comp V.d +
          (Finsupp.lsingle (R := ℂ) m).comp V.bv

/-- Functorial action `f_{S¹} : V_{S¹} →ₗ[ℂ] W_{S¹}` of a DGBV morphism `f : V → W`. -/
def equivMap {V W : DGBVAlgebra.{u}} (f : DGBVHom V W) : EquivSpace V →ₗ[ℂ] EquivSpace W :=
  Finsupp.mapRange.linearMap f.toAlgHom.toLinearMap

/-- The chain-level expression `[x, y]_{S¹} := (Δ x₀) · (Δ y₀)` of degree `-2` inducing the
equivariant string bracket on the cohomology of `(V_{S¹}, ∂_{S¹})`. -/
def stringBracketExpr (V : DGBVAlgebra.{u}) (x y : EquivSpace V) : EquivSpace V :=
  Finsupp.single 0 (V.bv (x 0) * V.bv (y 0))

/-- Graded-symmetric Koszul sign `ε(σ; d) ∈ {±1}` of a permutation `σ ∈ Sₙ` acting on inputs of
shifted degrees `d : Fin n → ℤ` via `(x ∘ σ)ᵢ = x_{σ(i)}`: each inversion `a < b` with
`σ b < σ a` contributes `(-1)^{d_{σ(a)} · d_{σ(b)}}`. -/
def koszulSign {n : ℕ} (d : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) : ℤ :=
  ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1),
    ((-1 : ℤˣ) ^ (d (σ p.1) * d (σ p.2))).val

/-- A permutation `σ ∈ Sₙ` is a `(j, n - j)`-unshuffle (`Sh(j, n - j)`) if it is strictly
increasing on `{0, …, j - 1}` and on `{j, …, n - 1}`. -/
def IsUnshuffle {n : ℕ} (j : ℕ) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b : Fin n, a < b → (b.1 < j ∨ j ≤ a.1) → σ a < σ b

/-- Argument tuple `(y, x_{σ(j)}, …, x_{σ(n-1)})` of length `n - j + 1` fed into the outer
operation `ℓ^{n - j + 1}` in the `L_∞` coderivation relation for `1 ≤ j ≤ n`. -/
def outerTuple {α : Type u} {n : ℕ} (j : ℕ) (y : α) (x : Fin n → α)
    (σ : Equiv.Perm (Fin n)) : Fin (n - j + 1) → α :=
  Fin.cons y (fun i : Fin (n - j) => x (σ ⟨j + i.1, Nat.add_lt_of_lt_sub' i.2⟩))

open scoped Classical in
/-- An `L_∞` structure `(V_{S¹}, ℓ¹, ℓ², ℓ³, …)` on `V_{S¹}` with `j`-ary `ℂ`-multilinear
operations `ℓʲ` (`j ≥ 1`) of cohomological degree `4 - 3j` (in the standard shifted symmetric
coalgebra convention on `S̄(V_{S¹}[3])`, so shifted degree is `|x| - 3`, matching the sign of
`[x, y]_{S¹} = (Δ x₀) · (Δ y₀)` and equivalent via décalage to the graded-antisymmetric
convention on `V_{S¹}[2]`): each `ℓʲ` has degree `4 - 3j`, is graded-symmetric with respect to
`dᵢ = pᵢ - 3`, and satisfies the quadratic `L_∞` coderivation identity `ℓ̂² = 0` in all arities
`n ≥ 1`. -/
structure EquivLInftyStructure (V : DGBVAlgebra.{u}) where
  op : ∀ j : ℕ, 1 ≤ j → MultilinearMap ℂ (fun _ : Fin j => EquivSpace V) (EquivSpace V)
  op_deg : ∀ {j : ℕ} (hj : 1 ≤ j) (p : Fin j → ℤ) (x : Fin j → EquivSpace V),
    (∀ i : Fin j, x i ∈ equivDeg V (p i)) →
      op j hj x ∈ equivDeg V ((∑ i : Fin j, p i) + 4 - 3 * (j : ℤ))
  op_symm : ∀ {j : ℕ} (hj : 1 ≤ j) (p : Fin j → ℤ) (x : Fin j → EquivSpace V),
    (∀ i : Fin j, x i ∈ equivDeg V (p i)) →
      ∀ σ : Equiv.Perm (Fin j),
        op j hj (x ∘ σ) = koszulSign (fun i => p i - 3) σ • op j hj x
  linfty_rel : ∀ {n : ℕ}, 1 ≤ n → ∀ (p : Fin n → ℤ) (x : Fin n → EquivSpace V),
    (∀ i : Fin n, x i ∈ equivDeg V (p i)) →
      (∑ j : Fin n,
        ∑ σ ∈ Finset.univ.filter (IsUnshuffle (j.1 + 1)),
          koszulSign (fun i => p i - 3) σ •
            op (n - (j.1 + 1) + 1) (Nat.le_add_left 1 _)
              (outerTuple (j.1 + 1)
                (op (j.1 + 1) (Nat.le_add_left 1 _)
                  (fun i : Fin (j.1 + 1) =>
                    x (σ ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.succ_le_of_lt j.2)⟩)))
                x σ)) = 0

/-- MathOverflow 319258: There exists a natural assignment equipping the `S¹`-equivariant complex
`V_{S¹}` of every DGBV algebra `V` over `ℂ` with an `L_∞` structure `(V_{S¹}, ℓ¹_{S¹}, ℓ²_{S¹}, …)`
whose `j`-ary operation has degree `4 - 3j`, with `ℓ¹_{S¹} = ∂_{S¹}`, whose binary operation
`ℓ²_{S¹}` induces the homology-level bracket `[x, y]_{S¹} = (Δ x₀) · (Δ y₀)` on `∂_{S¹}`-cohomology
(up to `∂_{S¹}`-coboundary on cocycles), and which is strictly functorial with respect to all
morphisms of DGBV algebras. -/
theorem main :
    ∃ L : ∀ V : DGBVAlgebra.{u}, EquivLInftyStructure V,
      (∀ (V : DGBVAlgebra.{u}) (x : EquivSpace V),
        (L V).op 1 le_rfl (fun _ => x) = equivDiff V x) ∧
      (∀ (V : DGBVAlgebra.{u}) (p q : ℤ) (x y : EquivSpace V),
        x ∈ equivDeg V p → y ∈ equivDeg V q →
        equivDiff V x = 0 → equivDiff V y = 0 →
        ∃ z ∈ equivDeg V (p + q - 3),
          (L V).op 2 (Nat.le_add_left 1 1) ![x, y] - stringBracketExpr V x y = equivDiff V z) ∧
      (∀ {V W : DGBVAlgebra.{u}} (f : DGBVHom V W) (j : ℕ) (hj : 1 ≤ j)
        (x : Fin j → EquivSpace V),
        equivMap f ((L V).op j hj x) = (L W).op j hj (equivMap f ∘ x)) := by
  sorry

end

end OMA.S_mo_319258
