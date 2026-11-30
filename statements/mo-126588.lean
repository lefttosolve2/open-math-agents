import Mathlib

/-!
# The second homology of a group G and presentation complex of G

Source: MathOverflow question 126588, "The second homology of a group G and presentation
complex of G" (https://mathoverflow.net/questions/126588); listed on Left to Solve as mo-126588.
Source sentence: "Let `G` be a finitely presentable group. If we assume `H_2(G, Z/pZ) = 0`, `p` is a
prime, then can we always find a finite presentation `𝒫` of `G` so that its presentation complex
`K_𝒫` satisfies `H_2(K_𝒫, Z/pZ) = 0`?"

Which part is stated. The whole question, as a universal statement over all finitely presentable
groups `G` and all primes `p`: if `H_2(G; Z/p) = 0`, then there is a finite presentation of `G`
whose presentation complex has vanishing second homology with `Z/p` coefficients. The answer is
not given in the source, so `main` is the yes/no question written as a Lean proposition.

Remark (not part of the statement). The expected answer is no. For a finite group `G` and a prime
`p` not dividing `|G|`, `H_2(G; Z/p) = 0`; but a finite presentation of a finite group with `n`
generators and `m` relators has `m - n ≥ d(H_2(G; Z))` (Schur, Hopf), so when the Schur multiplier
is nonzero (for example `G = Z/2 × Z/2`, `p = 3`) every presentation has `m > n` and
`∂_2 ⊗ Z/p : (Z/p)^m → (Z/p)^n` has a nonzero kernel. So a solution is expected to refute `main`.

Conventions.
- `H_2(G; Z/p)` is Mathlib's group homology `groupHomology` of `G` with coefficients in the
  trivial representation `ZMod p` in degree `2`.
- A finite presentation of `G` is given by `n` generators (the type `Fin n`), `m` relators
  `rels : Fin m → FreeGroup (Fin n)`, and an isomorphism `G ≃* PresentedGroup (Set.range rels)`.
  Indexing the finitely many relators by `Fin m` is the same as taking a finite set of relators.
- The presentation complex `K_𝒫` has one `0`-cell, one `1`-cell for each generator and one
  `2`-cell for each relator, and no cells of dimension `3`. Its cellular chain complex with
  `Z/p` coefficients ends `C_2 = (Fin m → ZMod p) →ₗ C_1 = (Fin n → ZMod p)`, and
  `H_2(K_𝒫; Z/p)` is the kernel of this boundary map, because there are no `3`-cells.
- The boundary map `∂_2` has the matrix of exponent sums: the entry for generator `x` and
  relator `r` is the exponent sum of `x` in `r`, reduced mod `p`. This is the standard formula
  for the cellular boundary of the presentation complex (the single `0`-cell makes `∂_1 = 0`
  and the degree of each attaching map is the exponent sum). So `presBoundary` below is
  `∂_2 ⊗ Z/p`, and `H_2(K_𝒫; Z/p) = 0` is `LinearMap.ker (presBoundary p rels) = ⊥`.
- Hypotheses are the Mathlib class `Group.IsFinitelyPresented G`; `p` ranges over the natural
  numbers with `p.Prime`.
-/

namespace OMA.S_mo_126588

/-- The exponent sum of the generator `x` in the word `r`: the image of `r` under the
abelianisation `FreeGroup (Fin n) → ℤ` that sends `x` to `1` and every other generator to `0`. -/
def exponentSum {n : ℕ} (x : Fin n) (r : FreeGroup (Fin n)) : ℤ :=
  Multiplicative.toAdd
    (FreeGroup.lift (fun y : Fin n => Multiplicative.ofAdd (if y = x then (1 : ℤ) else 0)) r)

/-- The boundary map `∂_2 ⊗ Z/p` of the presentation complex of the presentation with
generators `Fin n` and relators `rels`: it sends a `2`-chain `c` (a function on the relators)
to the `1`-chain whose coefficient at a generator `x` is `∑ i, c i * (exponent sum of x in rels i)`
computed in `ZMod p`. -/
def presBoundary (p : ℕ) {n m : ℕ} (rels : Fin m → FreeGroup (Fin n)) :
    (Fin m → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) :=
  Matrix.mulVecLin (Matrix.of fun (x : Fin n) (i : Fin m) => ((exponentSum x (rels i) : ℤ) : ZMod p))

/-- For every finitely presentable group `G` and every prime `p`: if the group homology
`H_2(G; Z/p)` vanishes, then `G` has a finite presentation `(Fin n, rels)` whose presentation
complex satisfies `H_2(K; Z/p) = ker ∂_2 = 0`. -/
theorem main :
    ∀ (G : Type) [Group G], Group.IsFinitelyPresented G →
      ∀ p : ℕ, p.Prime →
        CategoryTheory.Limits.IsZero (groupHomology (Rep.trivial (ZMod p) G (ZMod p)) 2) →
        ∃ (n m : ℕ) (rels : Fin m → FreeGroup (Fin n)),
          Nonempty (G ≃* PresentedGroup (Set.range rels)) ∧
            LinearMap.ker (presBoundary p rels) = ⊥ := by
  sorry

end OMA.S_mo_126588
