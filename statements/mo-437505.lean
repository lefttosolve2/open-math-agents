import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace OMA.S_mo_437505

/-- A group `G` equipped with a topology is a pro-`p` group (for a prime `p`) if it is a compact
Hausdorff topological group in which the open normal subgroups form a neighborhood basis of the
identity and every open normal subgroup has `p`-power index. -/
def IsProPGroup (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  Nat.Prime p ∧
    IsTopologicalGroup G ∧
    CompactSpace G ∧
    T2Space G ∧
    (∀ U : Set G, IsOpen U → (1 : G) ∈ U →
      ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ (N : Set G) ⊆ U) ∧
    ∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → ∃ k : ℕ, N.index = p ^ k

/-- The type of open normal subgroups of a topological group `G`. -/
def OpenNormalSubgroup (G : Type) [Group G] [TopologicalSpace G] : Type :=
  { N : Subgroup G // N.Normal ∧ IsOpen (N : Set G) }

/-- Every member of `OpenNormalSubgroup G` is a normal subgroup of `G`. -/
instance instNormalOpenNormalSubgroup {G : Type} [Group G] [TopologicalSpace G]
    (N : OpenNormalSubgroup G) : N.1.Normal :=
  N.2.1

/-- The canonical quotient homomorphism `(G ⧸ N) →* (G ⧸ M)` for open normal subgroups `N ≤ M`. -/
noncomputable def openNormalTransition {G : Type} [Group G] [TopologicalSpace G]
    (N M : OpenNormalSubgroup G) (h : N.1 ≤ M.1) : (G ⧸ N.1) →* (G ⧸ M.1) :=
  QuotientGroup.map N.1 M.1 (MonoidHom.id G) (fun _ hx => h hx)

/-- The top open normal subgroup `⊤` of `G`. -/
def topOpenNormal (G : Type) [Group G] [TopologicalSpace G] : OpenNormalSubgroup G :=
  ⟨⊤, Subgroup.normal_top, isOpen_univ⟩

/-- The completed mod-`p` group algebra `Ω = F_p[[G]] = lim_{← N} F_p[G / N]` as the subring of
coherent families across all open normal subgroups `N` of `G`. -/
noncomputable def CompletedGroupAlgebra (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] :
    Subring (∀ N : OpenNormalSubgroup G, MonoidAlgebra (ZMod p) (G ⧸ N.1)) where
  carrier := { x | ∀ (N M : OpenNormalSubgroup G) (h : N.1 ≤ M.1),
    MonoidAlgebra.mapDomain (openNormalTransition N M h) (x N) = x M }
  mul_mem' {x y} hx hy N M h :=
    (MonoidAlgebra.mapDomain_mul (openNormalTransition N M h) (x N) (y N)).trans
      (congrArg₂ (· * ·) (hx N M h) (hy N M h))
  one_mem' N M h := MonoidAlgebra.mapDomain_one (openNormalTransition N M h)
  add_mem' {x y} hx hy N M h :=
    (MonoidAlgebra.mapDomain_add (openNormalTransition N M h) (x N) (y N)).trans
      (congrArg₂ (· + ·) (hx N M h) (hy N M h))
  zero_mem' N _ h := MonoidAlgebra.mapDomain_zero (openNormalTransition N _ h)
  neg_mem' {x} hx N M h :=
    (map_neg (MonoidAlgebra.mapDomainRingHom (ZMod p) (openNormalTransition N M h)) (x N)).trans
      (congrArg Neg.neg (hx N M h))

/-- The canonical scalar ring homomorphism `ZMod p →+* CompletedGroupAlgebra p G`. -/
noncomputable def completedScalarHom (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] :
    ZMod p →+* CompletedGroupAlgebra p G where
  toFun r :=
    ⟨fun N : OpenNormalSubgroup G => MonoidAlgebra.single (1 : G ⧸ N.1) r, fun N M h =>
      (MonoidAlgebra.mapDomain_single (f := openNormalTransition N M h)
        (a := (1 : G ⧸ N.1)) (r := r)).trans
        (congrArg (fun g => MonoidAlgebra.single g r) (map_one (openNormalTransition N M h)))⟩
  map_one' := Subtype.ext (funext fun _ => rfl)
  map_mul' r s := Subtype.ext (funext fun N : OpenNormalSubgroup G =>
    (congrArg (fun g => MonoidAlgebra.single g (r * s)) (one_mul (1 : G ⧸ N.1)).symm).trans
      (MonoidAlgebra.single_mul_single (1 : G ⧸ N.1) (1 : G ⧸ N.1) r s).symm)
  map_zero' := Subtype.ext (funext fun _ => MonoidAlgebra.single_zero 1)
  map_add' r s := Subtype.ext (funext fun _ => MonoidAlgebra.single_add 1 r s)

/-- Scalar compatibility between `ZMod p` and multiplication on `CompletedGroupAlgebra p G`. -/
noncomputable instance instModuleCompletedGroupAlgebra (p : ℕ) (G : Type)
    [Group G] [TopologicalSpace G] : Module (ZMod p) (CompletedGroupAlgebra p G) where
  smul r x := completedScalarHom p G r * x
  one_smul x := (congrArg (· * x) (map_one (completedScalarHom p G))).trans (one_mul x)
  mul_smul r s x := (congrArg (· * x) (map_mul (completedScalarHom p G) r s)).trans
    (mul_assoc (completedScalarHom p G r) (completedScalarHom p G s) x)
  smul_zero r := mul_zero (completedScalarHom p G r)
  smul_add r x y := mul_add (completedScalarHom p G r) x y
  add_smul r s x := (congrArg (· * x) (map_add (completedScalarHom p G) r s)).trans
    (add_mul (completedScalarHom p G r) (completedScalarHom p G s) x)
  zero_smul x := (congrArg (· * x) (map_zero (completedScalarHom p G))).trans (zero_mul x)

/-- The augmentation homomorphism `F_p[Q] →+* ZMod p` sending every group element of `Q` to `1`. -/
noncomputable def finiteAugmentation (p : ℕ) (Q : Type) [Group Q] :
    MonoidAlgebra (ZMod p) Q →+* ZMod p :=
  MonoidAlgebra.liftNCRingHom (RingHom.id (ZMod p))
    { toFun := fun _ => (1 : ZMod p)
      map_one' := rfl
      map_mul' := fun _ _ => (one_mul (1 : ZMod p)).symm }
    (fun _ _ => Commute.one_right _)

/-- The augmentation homomorphism `Ω = F_p[[G]] →+* ZMod p` sending each group-like element to
`1`, realized via projection to the trivial open normal quotient `G ⧸ ⊤`. -/
noncomputable def augmentation (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] :
    CompletedGroupAlgebra p G →+* ZMod p :=
  (finiteAugmentation p (G ⧸ (topOpenNormal G).1)).comp
    ((Pi.evalRingHom (fun N : OpenNormalSubgroup G => MonoidAlgebra (ZMod p) (G ⧸ N.1))
      (topOpenNormal G)).comp (CompletedGroupAlgebra p G).subtype)

/-- The augmentation ideal `I = ker(Ω → F_p)` of the completed group algebra `Ω = F_p[[G]]`. -/
noncomputable def augIdeal (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] :
    Ideal (CompletedGroupAlgebra p G) :=
  RingHom.ker (augmentation p G)

/-- The `n`-th power `I^n` of the augmentation ideal viewed as a `ZMod p`-submodule of `Ω`. -/
noncomputable def augIdealSubmodule (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] (n : ℕ) :
    Submodule (ZMod p) (CompletedGroupAlgebra p G) where
  carrier := ((augIdeal p G ^ n : Ideal (CompletedGroupAlgebra p G)) :
    Set (CompletedGroupAlgebra p G))
  add_mem' ha hb := (augIdeal p G ^ n).add_mem ha hb
  zero_mem' := (augIdeal p G ^ n).zero_mem
  smul_mem' r _ hx := (augIdeal p G ^ n).mul_mem_left (completedScalarHom p G r) hx

/-- The `F_p`-dimension `c_n(G) = dim_{F_p}(Ω / I^n)` in `ENNReal`, equal to the finite vector
space dimension when `Ω / I^n` is finite-dimensional over `ZMod p` and `⊤` otherwise. -/
noncomputable def augCodim (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] (n : ℕ) : ENNReal :=
  @ite ENNReal
    (Module.rank (ZMod p) (CompletedGroupAlgebra p G ⧸ augIdealSubmodule p G n) < Cardinal.aleph0)
    (Classical.propDecidable _)
    (Module.finrank (ZMod p) (CompletedGroupAlgebra p G ⧸ augIdealSubmodule p G n) : ENNReal)
    ⊤

/-- The asymptotic augmentation growth rate `r_G = limsup_{n → ∞} c_n(G)^{1/n}` in `ENNReal`,
whose reciprocal is the radius of convergence of the Hilbert series `H_G(t) = ∑_{n ≥ 0} c_n t^n`. -/
noncomputable def augGrowthRate (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] : ENNReal :=
  Filter.limsup (fun n : ℕ => augCodim p G n ^ (1 / (n : ℝ))) Filter.atTop

/-- Finite-index normal invariance question for the augmentation growth rate `r_G` of a pro-`p`
group (Anwesh Ray, MathOverflow 437505): for every prime `p`, every pro-`p` group `G`, and every
closed normal subgroup `H` of `G` of finite index, does `r_H = r_G` hold? -/
theorem main :
    ∀ (p : ℕ) (G : Type) [Group G] [TopologicalSpace G],
      IsProPGroup p G →
      ∀ (H : Subgroup G), H.Normal → IsClosed (H : Set G) → H.FiniteIndex →
        augGrowthRate p H = augGrowthRate p G := by
  sorry

end OMA.S_mo_437505
