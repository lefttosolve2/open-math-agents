import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Topology.Homotopy.Contractible

open CategoryTheory

namespace OMA.S_mo_349659

/-- A family of subgroups of a discrete group `G`: a collection of subgroups closed under
taking subgroups and under conjugation. -/
def IsSubgroupFamily (G : Type) [Group G] (F : Set (Subgroup G)) : Prop :=
  (∀ H ∈ F, ∀ K : Subgroup G, K ≤ H → K ∈ F) ∧
  (∀ H ∈ F, ∀ g : G, Subgroup.map (MulAut.conj g).toMonoidHom H ∈ F)

/-- The closed Euclidean unit `k`-disk. -/
abbrev EuclideanDisk (k : ℕ) : Type :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1

/-- The boundary `(k - 1)`-sphere of the Euclidean unit `k`-disk. -/
abbrev EuclideanSphere (k : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin k)) 1

/-- Inclusion of the boundary sphere into the closed unit disk. -/
def sphereToDisk {k : ℕ} (u : EuclideanSphere k) : EuclideanDisk k :=
  ⟨u.1, Metric.sphere_subset_closedBall u.2⟩

/-- The open unit `k`-disk inside the closed Euclidean unit `k`-disk. -/
def openEuclideanDisk (k : ℕ) : Set (EuclideanDisk k) :=
  {d | ‖d.1‖ < 1}

/-- A `G`-CW complex structure on a `G`-space `X` for a discrete group `G`, given by its skeletal
filtration `∅ = skel 0 ⊆ skel 1 ⊆ skel 2 ⊆ ...` where `skel (k + 1)` (the `k`-skeleton) is formed
from `skel k` by equivariantly attaching cells `(G ⧸ stab k i) × D^k` along their boundaries
`(G ⧸ stab k i) × S^{k-1}` with the pushout topology, and `X` carries the weak topology over all
skeleta. -/
structure GCWComplex (G : Type) [Group G] (X : Type) [TopologicalSpace X] [MulAction G X] where
  continuous_smul : ∀ g : G, Continuous (fun x : X => g • x)
  skel : ℕ → Set X
  skel_zero : skel 0 = ∅
  skel_mono : ∀ k : ℕ, skel k ⊆ skel (k + 1)
  skel_cover : ∀ x : X, ∃ k : ℕ, x ∈ skel k
  skel_smul : ∀ (k : ℕ) (g : G) {x : X}, x ∈ skel k → g • x ∈ skel k
  cell : ℕ → Type
  stab : (k : ℕ) → cell k → Subgroup G
  attach : (k : ℕ) → (i : cell k) → G ⧸ stab k i → EuclideanSphere k → skel k
  attach_smul : ∀ (k : ℕ) (i : cell k) (g : G) (c : G ⧸ stab k i) (u : EuclideanSphere k),
    (attach k i (g • c) u).1 = g • (attach k i c u).1
  attach_continuous : ∀ (k : ℕ) (i : cell k) (c : G ⧸ stab k i),
    Continuous (attach k i c)
  charMap : (k : ℕ) → (i : cell k) → G ⧸ stab k i → EuclideanDisk k → skel (k + 1)
  charMap_smul : ∀ (k : ℕ) (i : cell k) (g : G) (c : G ⧸ stab k i) (d : EuclideanDisk k),
    (charMap k i (g • c) d).1 = g • (charMap k i c d).1
  charMap_continuous : ∀ (k : ℕ) (i : cell k) (c : G ⧸ stab k i),
    Continuous (charMap k i c)
  charMap_boundary : ∀ (k : ℕ) (i : cell k) (c : G ⧸ stab k i) (u : EuclideanSphere k),
    (charMap k i c (sphereToDisk u)).1 = (attach k i c u).1
  openCell_disjoint_skel : ∀ (k : ℕ) (i : cell k) (c : G ⧸ stab k i) {d : EuclideanDisk k},
    d ∈ openEuclideanDisk k → (charMap k i c d).1 ∉ skel k
  openCell_injective : ∀ (k : ℕ) {i j : cell k} {c₁ : G ⧸ stab k i} {c₂ : G ⧸ stab k j}
    {d₁ d₂ : EuclideanDisk k},
    d₁ ∈ openEuclideanDisk k → d₂ ∈ openEuclideanDisk k →
    (charMap k i c₁ d₁).1 = (charMap k j c₂ d₂).1 →
    ∃ h : i = j, h ▸ c₁ = c₂ ∧ d₁ = d₂
  skel_succ_cover : ∀ (k : ℕ) (x : skel (k + 1)),
    x.1 ∈ skel k ∨ ∃ (i : cell k) (c : G ⧸ stab k i) (d : EuclideanDisk k),
      d ∈ openEuclideanDisk k ∧ charMap k i c d = x
  skel_succ_isOpen : ∀ (k : ℕ) (U : Set (skel (k + 1))),
    IsOpen U ↔
      IsOpen ((fun y : skel k => (⟨y.1, skel_mono k y.2⟩ : skel (k + 1))) ⁻¹' U) ∧
      ∀ (i : cell k) (c : G ⧸ stab k i), IsOpen (charMap k i c ⁻¹' U)
  weak_isOpen : ∀ U : Set X,
    IsOpen U ↔ ∀ k : ℕ, IsOpen ((Subtype.val : skel k → X) ⁻¹' U)

/-- A `G`-CW complex has dimension at most `n` if it has no `k`-cells for `k > n`. -/
def GCWComplex.HasDimLE {G : Type} [Group G] {X : Type} [TopologicalSpace X] [MulAction G X]
    (cw : GCWComplex G X) (n : ℕ) : Prop :=
  ∀ k : ℕ, n < k → IsEmpty (cw.cell k)

/-- The `H`-fixed-point subspace `{x ∈ X | ∀ h ∈ H, h • x = x}`. -/
def fixedPointSet {G : Type} [Group G] (X : Type) [MulAction G X] (H : Subgroup G) : Set X :=
  {x : X | ∀ h ∈ H, h • x = x}

/-- A `G`-CW complex `X` is a classifying space `E_F(G)` with respect to `F` if `X^H` is
contractible for every `H ∈ F` and empty for every `H ∉ F`. -/
def IsClassifyingGCWSpace (G : Type) [Group G] (F : Set (Subgroup G))
    (X : Type) [TopologicalSpace X] [MulAction G X] : Prop :=
  (∀ H ∈ F, ContractibleSpace (fixedPointSet X H)) ∧
  (∀ H : Subgroup G, H ∉ F → IsEmpty (fixedPointSet X H))

/-- The geometric dimension `gd_F(G) ∈ ℕ∞`: the smallest dimension of a `G`-CW complex model for
`E_F(G)`, or `⊤` if no finite-dimensional model exists. -/
noncomputable def geomDim (G : Type) [Group G] (F : Set (Subgroup G)) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ (n : ℕ) (X : Type) (tX : TopologicalSpace X) (aX : MulAction G X)
    (cw : @GCWComplex G _ X tX aX),
    (n : ℕ∞) = d ∧ @GCWComplex.HasDimLE G _ X tX aX cw n ∧
    @IsClassifyingGCWSpace G _ F X tX aX}

/-- The orbit category `O_F(G)`, with objects indexed by `H ∈ F` (representing the transitive
`G`-sets `G ⧸ H`) and morphisms the `G`-equivariant maps `G ⧸ H → G ⧸ K`. -/
def OrbitCat (G : Type) [Group G] (F : Set (Subgroup G)) : Type :=
  {H : Subgroup G // H ∈ F}

/-- Category structure on `OrbitCat G F` whose morphisms are `G`-maps `G ⧸ H → G ⧸ K`. -/
instance instSmallCategoryOrbitCat (G : Type) [Group G] (F : Set (Subgroup G)) :
    SmallCategory (OrbitCat G F) where
  Hom H K := {f : G ⧸ H.1 → G ⧸ K.1 // ∀ (g : G) (x : G ⧸ H.1), f (g • x) = g • f x}
  id _ := ⟨id, fun _ _ => rfl⟩
  comp f g := ⟨g.1 ∘ f.1, fun x y => (congrArg g.1 (f.2 x y)).trans (g.2 x (f.1 y))⟩

/-- The abelian category `O_F(G)`-mod of contravariant functors from `O_F(G)` to `Ab`. -/
abbrev OrbitMod (G : Type) [Group G] (F : Set (Subgroup G)) : Type 1 :=
  (OrbitCat G F)ᵒᵖ ⥤ AddCommGrpCat.{0}

/-- The constant module `ℤ` in `O_F(G)`-mod. -/
def trivialOrbitMod (G : Type) [Group G] (F : Set (Subgroup G)) : OrbitMod G F where
  obj _ := AddCommGrpCat.of ℤ
  map _ := 𝟙 (AddCommGrpCat.of ℤ)

/-- The Bredon cohomological dimension `cd_F(G) ∈ ℕ∞`: the projective dimension of the constant
module `ℤ` in `O_F(G)`-mod, or `⊤` if no finite projective dimension exists. -/
noncomputable def cohomDim (G : Type) [Group G] (F : Set (Subgroup G)) : ℕ∞ :=
  sInf {d : ℕ∞ | ∃ n : ℕ, (n : ℕ∞) = d ∧ HasProjectiveDimensionLE (trivialOrbitMod G F) n}

/-- A proper, nonempty, isomorphism-invariant and subgroup-closed class of discrete groups. -/
structure ProperSubgroupClosedGroupClass where
  mem : (G : Type) → [Group G] → Prop
  iso_closed : ∀ {G₁ G₂ : Type} [Group G₁] [Group G₂], (G₁ ≃* G₂) → mem G₁ → mem G₂
  subgroup_closed : ∀ {G : Type} [Group G] (H : Subgroup G), mem G → mem H
  nonempty_class : ∃ (G : Type) (hG : Group G), @mem G hG
  proper_class : ∃ (G : Type) (hG : Group G), ¬ @mem G hG

/-- The family `F(C)` of subgroups of `G` belonging to the class `C`. -/
def inducedFamily (C : ProperSubgroupClosedGroupClass) (G : Type) [Group G] :
    Set (Subgroup G) :=
  {H : Subgroup G | C.mem H}

/-- Positive instance of the Eilenberg-Ganea conjecture with families: there exists a proper
subgroup-closed class `C` of discrete groups (non-vacuously admitting a discrete group `G` with
`cd_{F(C)}(G) = 2`) such that for every discrete group `G`, `cd_{F(C)}(G) = 2` implies
`gd_{F(C)}(G) = 2`. -/
theorem main :
    ∃ C : ProperSubgroupClosedGroupClass,
      (∀ (G : Type) [Group G], IsSubgroupFamily G (inducedFamily C G)) ∧
      (∃ (G : Type) (hG : Group G), @cohomDim G hG (@inducedFamily C G hG) = 2) ∧
      (∀ (G : Type) [Group G],
        cohomDim G (inducedFamily C G) = 2 → geomDim G (inducedFamily C G) = 2) := by
  sorry

end OMA.S_mo_349659
