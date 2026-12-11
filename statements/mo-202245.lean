import Mathlib.GroupTheory.SemidirectProduct

/-!
# MathOverflow 202245: Profinite Topology

* **Source:** https://mathoverflow.net/questions/202245
* **Author:** user182085 (April 7, 2015)

Let `V` and `W` be pseudovarieties of finite groups. For a finite inverse monoid `M`, the
`V`-kernel `K_V(M)` is the intersection of all preimages `{m in M | (m, 1) in R}` as `R` ranges
over all relational morphisms from `M` into finite groups `G` in `V`. Writing `V * W` for the
semidirect product of the group pseudovarieties `V` and `W`, one always has
`K_V(K_W(M)) <= K_{V * W}(M)`. The question asks when the reverse inclusion holds (so that
`K_V(K_W(M)) = K_{V * W}(M)` for every finite inverse monoid `M`).

This file states the exact necessary and sufficient condition: for pseudovarieties `V` and `W` of
finite groups, `K_V(K_W(M)) = K_{V * W}(M)` holds for every finite inverse monoid `M` if and only
if `V` is the trivial pseudovariety, `W` is the trivial pseudovariety, `V` is the pseudovariety of
all finite groups, or `W` is the pseudovariety of all finite groups.
-/

namespace OMA.S_mo_202245

/-- A class of finite groups, indexed by types `G : Type` equipped with `Group G` and
`Fintype G`. -/
abbrev GroupPV : Type 1 :=
  ∀ (G : Type), [Group G] → [Fintype G] → Prop

/-- A pseudovariety of finite groups: a class of finite groups containing the trivial group and
closed under group isomorphism, subgroups, finite quotients (surjective group homomorphisms), and
finite binary direct products. -/
structure IsGroupPseudovariety (V : GroupPV) : Prop where
  /-- Containment of every trivial (one-element) finite group. -/
  unit : ∀ (G : Type) [Group G] [Fintype G], Subsingleton G → V G
  /-- Closure under group isomorphism. -/
  iso : ∀ {G H : Type} [Group G] [Fintype G] [Group H] [Fintype H],
    (G ≃* H) → V G → V H
  /-- Closure under subgroups. -/
  subgroup : ∀ {G : Type} [Group G] [Fintype G] (K : Subgroup G) [Fintype K],
    V G → V K
  /-- Closure under finite quotients via surjective group homomorphisms. -/
  quotient : ∀ {G H : Type} [Group G] [Fintype G] [Group H] [Fintype H]
    (f : G →* H), Function.Surjective f → V G → V H
  /-- Closure under finite binary direct products. -/
  prod : ∀ {G H : Type} [Group G] [Fintype G] [Group H] [Fintype H],
    V G → V H → V (G × H)

/-- The semidirect product `V * W` of two pseudovarieties of finite groups: the smallest
pseudovariety of finite groups containing every semidirect product `N ⋊[phi] Q` with `N` in `V`
and `Q` in `W`. -/
def SemidirectGroupPV (V W : GroupPV) : GroupPV :=
  fun G _ _ => ∀ (U : GroupPV), IsGroupPseudovariety U →
    (∀ (N Q : Type) [Group N] [Fintype N] [Group Q] [Fintype Q]
      (φ : Q →* MulAut N) [Fintype (N ⋊[φ] Q)], V N → W Q → U (N ⋊[φ] Q)) → U G

/-- An inverse monoid: a monoid equipped with a unary generalized inverse satisfying the
regularity identities `x * x⁻¹ * x = x` and `x⁻¹ * x * x⁻¹ = x⁻¹` together with uniqueness of
generalized inverses. -/
class InverseMonoid (M : Type) extends Monoid M, Inv M where
  /-- First regularity identity `x * x⁻¹ * x = x`. -/
  mul_inv_self_mul : ∀ x : M, x * x⁻¹ * x = x
  /-- Second regularity identity `x⁻¹ * x * x⁻¹ = x⁻¹`. -/
  inv_mul_self_inv : ∀ x : M, x⁻¹ * x * x⁻¹ = x⁻¹
  /-- Uniqueness of generalized inverses: if `x * y * x = x` and `y * x * y = y`, then
  `y = x⁻¹`. -/
  inv_unique : ∀ x y : M, x * y * x = x → y * x * y = y → y = x⁻¹

/-- A relational morphism from a monoid `M` to a monoid `G`: a submonoid `R` of `M x G` whose
projection onto `M` is surjective. -/
def IsRelMorphism (M G : Type) [Monoid M] [Monoid G] (R : Submonoid (M × G)) : Prop :=
  ∀ m : M, ∃ g : G, (m, g) ∈ R

/-- The `V`-kernel `K_V(M)` of a monoid `M` with respect to `V`: the intersection of all
preimages `{m in M | (m, 1) in R}` over all relational morphisms `R` from `M` into finite groups
`G` in `V`. -/
def vKernel (V : GroupPV) (M : Type) [Monoid M] : Set M :=
  {m : M | ∀ (G : Type) [Group G] [Fintype G], V G →
    ∀ R : Submonoid (M × G), IsRelMorphism M G R → (m, (1 : G)) ∈ R}

/-- The `V`-kernel `K_V(M)` viewed as a submonoid of `M`. -/
def vKernelSubmonoid (V : GroupPV) (M : Type) [Monoid M] : Submonoid M where
  carrier := vKernel V M
  one_mem' _ _ _ _ R _ := R.one_mem
  mul_mem' {a b} ha hb G _ _ hG R hR :=
    Eq.subst (motive := fun z : G => (a * b, z) ∈ R) (one_mul (1 : G))
      (R.mul_mem (ha G hG R hR) (hb G hG R hR))

/-- The iterated kernel `K_V(K_W(M))` embedded as a subset of `M` via the subtype inclusion of
`vKernelSubmonoid W M` into `M`. -/
def iteratedVKernel (V W : GroupPV) (M : Type) [Monoid M] : Set M :=
  Subtype.val '' vKernel V (vKernelSubmonoid W M)

/-- Exact classification of all pairs `(V, W)` of pseudovarieties of finite groups for which the
iterated kernel `K_V(K_W(M))` coincides with `K_{V * W}(M)` across all finite inverse monoids
`M`: equality holds for every finite inverse monoid `M` if and only if `V` is trivial, `W` is
trivial, `V` consists of all finite groups, or `W` consists of all finite groups. -/
theorem main :
    ∀ (V W : GroupPV), IsGroupPseudovariety V → IsGroupPseudovariety W →
      ((∀ (M : Type) [InverseMonoid M] [Fintype M],
        iteratedVKernel V W M = vKernel (SemidirectGroupPV V W) M) ↔
      ((∀ (G : Type) [Group G] [Fintype G], V G ↔ Subsingleton G) ∨
        (∀ (G : Type) [Group G] [Fintype G], W G ↔ Subsingleton G) ∨
        (∀ (G : Type) [Group G] [Fintype G], V G) ∨
        (∀ (G : Type) [Group G] [Fintype G], W G))) := by
  sorry

end OMA.S_mo_202245
