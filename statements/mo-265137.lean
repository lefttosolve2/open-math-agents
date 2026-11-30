import Mathlib

/-!
# Do the "Nielsen" IA-automorphisms of a profinite free group $\widehat{F}$ of rank 2 form a normal subgroup of $\mathrm{Aut}(\widehat{F})$?

Source: https://mathoverflow.net/questions/265137

The question (quoted from the source): "Let $F$ be the discrete free group of rank 2, and let
$\widehat{F}$ be its profinite completion, equipped with an embedding $i : F\hookrightarrow\widehat{F}$.
By a result of Asada, this embedding induces a continuous injection
$\widehat{\text{Aut}(F)}\hookrightarrow\text{Aut}(\widehat{F})$, whose image is definitely not a
normal subgroup. ... Define $\text{IAut}(\widehat{F}) := \ker(\text{Aut}(\widehat{F})\to
\text{Aut}(\widehat{\mathbb{Z}}^2))$. Is $\text{IAut}(\widehat{F})\cap\widehat{\text{Aut}(F)}$ normal
inside $\text{Aut}(\widehat{F})$?"

What is stated. `main` states the positive answer to the question: the set
`IAut F̂ ∩ AutHatImage` is normal in `Aut F̂`, i.e. it is closed under conjugation by every
continuous automorphism of `F̂`. The source does not settle this. A proof answers yes; a
conjugating pair `g`, `φ` with `φ` in the intersection and `g φ g⁻¹` outside it answers no.

Conventions.
- `F` is the free group `FreeGroup (Fin 2)`, with the discrete topology (no topology is put on `F`).
- `F̂` is the profinite completion of `F`: Mathlib's `ProfiniteGrp.ProfiniteCompletion.completion`,
  the limit of the finite quotients of `F`; `i` is its canonical map `eta`.
- `Aut(F̂)` is the group of continuous group automorphisms of `F̂` (isomorphisms in `ProfiniteGrp`).
  Since `F̂` is finitely generated, every abstract automorphism is continuous (Nikolov–Segal), so
  this is all of `Aut(F̂)`.
- `IAut(F̂)` is the kernel of the action on the profinite abelianization `F̂ / closure [F̂, F̂]`,
  which is `Ẑ²`. An automorphism acts trivially there iff `φ x * x⁻¹` lies in
  `closure [F̂, F̂]` for every `x`, so this is the set defined below.
- `Aut(F)` is `MulAut (FreeGroup (Fin 2))`. Each `α` extends uniquely to a continuous endomorphism
  `α̂` of `F̂` (`extend α`, via the universal property of the profinite completion).
- `\widehat{Aut(F)}` is the image in `Aut(F̂)` of the profinite completion of `Aut(F)` under
  `α ↦ α̂`. That image is the closure of `{α̂ : α ∈ Aut(F)}` in `Aut(F̂)` for the congruence
  topology (basic neighbourhoods `{ψ : ψ x ∈ φ x N}`, `N` open normal in `F̂`), since the image
  of a profinite completion is compact and contains the dense image of `Aut(F)`. So `φ` lies in
  it iff for every open normal `N ⊴ F̂` there is `α ∈ Aut(F)` with `φ x ≡ α̂ x (mod N)` for all `x`.
  Asada's injectivity is not needed to identify this set.
- Normality is the set-theoretic statement `∀ g, ∀ s ∈ S, g s g⁻¹ ∈ S`. This is exactly
  `Subgroup.Normal` for the subgroup `S = IAut(F̂) ∩ \widehat{Aut(F)}`.
-/

namespace OMA.S_mo_265137

open CategoryTheory ProfiniteGrp

/-- The discrete free group `F` of rank 2. -/
abbrev F2 : GrpCat := GrpCat.of (FreeGroup (Fin 2))

/-- The profinite completion `F̂` of the free group of rank 2. -/
noncomputable abbrev Fhat : ProfiniteGrp := ProfiniteGrp.ProfiniteCompletion.completion F2

/-- The canonical map `i : F → F̂`. -/
noncomputable abbrev iota : F2 ⟶ GrpCat.of Fhat := ProfiniteGrp.ProfiniteCompletion.eta F2

/-- The closure of the commutator subgroup of `F̂`; `F̂ / closure [F̂, F̂] ≅ Ẑ²`. -/
noncomputable def closedCommutator : Subgroup Fhat :=
  (commutator Fhat).topologicalClosure

/-- `IAut(F̂)`: the continuous automorphisms of `F̂` acting trivially on `F̂ / closure [F̂, F̂] ≅ Ẑ²`. -/
noncomputable def IAut : Set (Aut Fhat) :=
  { φ | ∀ x : Fhat, (φ.hom x) * x⁻¹ ∈ closedCommutator }

/-- The continuous extension `α̂ : F̂ → F̂` of an automorphism `α` of `F`. -/
noncomputable def extend (α : MulAut (FreeGroup (Fin 2))) : Fhat ⟶ Fhat :=
  ProfiniteGrp.ProfiniteCompletion.lift (GrpCat.ofHom α.toMonoidHom ≫ iota)

/-- `\widehat{Aut(F)}`: the image in `Aut(F̂)` of the profinite completion of `Aut(F)`, described
as the closure of `{α̂ : α ∈ Aut(F)}` for the congruence topology. -/
noncomputable def AutHatImage : Set (Aut Fhat) :=
  { φ | ∀ N : OpenNormalSubgroup Fhat, ∃ α : MulAut (FreeGroup (Fin 2)),
      ∀ x : Fhat, (φ.hom x) * ((extend α) x)⁻¹ ∈ N.toSubgroup }

/-- Is `IAut(F̂) ∩ \widehat{Aut(F)}` normal in `Aut(F̂)`? Stated as the positive answer. -/
theorem main :
    ∀ g : Aut Fhat, ∀ φ ∈ IAut ∩ AutHatImage, g * φ * g⁻¹ ∈ IAut ∩ AutHatImage := by
  sorry

end OMA.S_mo_265137
