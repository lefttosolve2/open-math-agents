import OMAStatements.S_mo_437505
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.GroupTheory.Nilpotent
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.PowerSeries.Basic

namespace Mathoverflow437505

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

/-- The canonical group-like embedding `G →* CompletedGroupAlgebra p G`. -/
noncomputable def groupLike (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] :
    G →* CompletedGroupAlgebra p G where
  toFun g :=
    ⟨fun N : OpenNormalSubgroup G =>
      MonoidAlgebra.single (QuotientGroup.mk (s := N.1) g) (1 : ZMod p),
      fun N M h => MonoidAlgebra.mapDomain_single (f := openNormalTransition N M h)
        (a := QuotientGroup.mk (s := N.1) g) (r := (1 : ZMod p))⟩
  map_one' := Subtype.ext (funext fun _ => rfl)
  map_mul' g₁ g₂ := Subtype.ext (funext fun N : OpenNormalSubgroup G =>
    (congrArg (fun a => MonoidAlgebra.single (QuotientGroup.mk (s := N.1) (g₁ * g₂)) a)
      (one_mul (1 : ZMod p)).symm).trans
      (MonoidAlgebra.single_mul_single
        (QuotientGroup.mk (s := N.1) g₁) (QuotientGroup.mk (s := N.1) g₂)
        (1 : ZMod p) (1 : ZMod p)).symm)

/-- The augmentation homomorphism `F_p[Q] →+* ZMod p` sending every group element of `Q` to `1`. -/
noncomputable def finiteAugmentation (p : ℕ) (Q : Type) [Group Q] :
    MonoidAlgebra (ZMod p) Q →+* ZMod p :=
  MonoidAlgebra.liftNCRingHom (RingHom.id (ZMod p))
    { toFun := fun _ => (1 : ZMod p)
      map_one' := rfl
      map_mul' := fun _ _ => (one_mul (1 : ZMod p)).symm }
    (fun _ _ => Commute.one_right _)

/-- The augmentation ideal `I_Q = ker(F_p[Q] → F_p)` of the discrete group algebra `F_p[Q]`. -/
noncomputable def finiteAugIdeal (p : ℕ) (Q : Type) [Group Q] :
    Ideal (MonoidAlgebra (ZMod p) Q) :=
  RingHom.ker (finiteAugmentation p Q)

/-- The `n`-th power `I_Q^n` viewed as a `ZMod p`-submodule of `F_p[Q]`. -/
noncomputable def finiteAugSubmodule (p : ℕ) (Q : Type) [Group Q] (n : ℕ) :
    Submodule (ZMod p) (MonoidAlgebra (ZMod p) Q) where
  carrier := ((finiteAugIdeal p Q ^ n : Ideal (MonoidAlgebra (ZMod p) Q)) :
    Set (MonoidAlgebra (ZMod p) Q))
  add_mem' ha hb := (finiteAugIdeal p Q ^ n).add_mem ha hb
  zero_mem' := (finiteAugIdeal p Q ^ n).zero_mem
  smul_mem' r x hx :=
    let hrx : r • x = MonoidAlgebra.single (1 : Q) r * x :=
      ((congrArg (r • ·) (one_mul x)).symm.trans
        (smul_mul_assoc r (1 : MonoidAlgebra (ZMod p) Q) x).symm).trans
        (congrArg (· * x) ((MonoidAlgebra.smul_single' r (1 : Q) (1 : ZMod p)).trans
          (congrArg (MonoidAlgebra.single (1 : Q)) (mul_one r))))
    hrx.symm ▸ (finiteAugIdeal p Q ^ n).mul_mem_left (MonoidAlgebra.single (1 : Q) r) hx

/-- The finite augmentation codimension `dim_{F_p}(F_p[Q] / I_Q^n)` for a discrete group `Q`. -/
noncomputable def finiteAugCodim (p : ℕ) (Q : Type) [Group Q] (n : ℕ) : ℕ :=
  Module.finrank (ZMod p) (MonoidAlgebra (ZMod p) Q ⧸ finiteAugSubmodule p Q n)

/-- The Jennings-Loewy length `ℓ(F_p[Q]) = min { s ≥ 1 : I_Q^s = 0 }` of a finite `p`-group `Q`. -/
noncomputable def loewyLength (p : ℕ) (Q : Type) [Group Q] : ℕ :=
  sInf { s : ℕ | 1 ≤ s ∧ finiteAugIdeal p Q ^ s = ⊥ }

/-- The `k`-th modular Zassenhaus (Jennings) dimension subgroup of a discrete group `Q`,
`D_k(Q) = { q ∈ Q : q - 1 ∈ I_Q^k }`. -/
def finiteZassenhaus (p : ℕ) (Q : Type) [Group Q] (k : ℕ) : Subgroup Q where
  carrier := { q : Q | MonoidAlgebra.single q (1 : ZMod p) - 1 ∈ finiteAugIdeal p Q ^ k }
  one_mem' :=
    show (1 : MonoidAlgebra (ZMod p) Q) - 1 ∈ finiteAugIdeal p Q ^ k from
      (sub_self (1 : MonoidAlgebra (ZMod p) Q)).symm ▸ (finiteAugIdeal p Q ^ k).zero_mem
  mul_mem' {a b} ha hb :=
    let ga : MonoidAlgebra (ZMod p) Q := MonoidAlgebra.single a 1
    let gb : MonoidAlgebra (ZMod p) Q := MonoidAlgebra.single b 1
    let hmul : MonoidAlgebra.single (a * b) (1 : ZMod p) = ga * gb :=
      (congrArg (MonoidAlgebra.single (a * b)) (one_mul (1 : ZMod p)).symm).trans
        (MonoidAlgebra.single_mul_single a b (1 : ZMod p) (1 : ZMod p)).symm
    let hab : MonoidAlgebra.single (a * b) (1 : ZMod p) - 1 = ga * (gb - 1) + (ga - 1) :=
      (congrArg (· - 1) hmul).trans
        ((sub_add_sub_cancel (ga * gb) ga 1).symm.trans
          (congrArg (· + (ga - 1))
            ((congrArg (ga * gb - ·) (mul_one ga).symm).trans (mul_sub ga gb 1).symm)))
    show MonoidAlgebra.single (a * b) (1 : ZMod p) - 1 ∈ finiteAugIdeal p Q ^ k from
      hab.symm ▸ (finiteAugIdeal p Q ^ k).add_mem
        ((finiteAugIdeal p Q ^ k).mul_mem_left ga hb) ha
  inv_mem' {a} ha :=
    let gi : MonoidAlgebra (ZMod p) Q := MonoidAlgebra.single a⁻¹ 1
    let ga : MonoidAlgebra (ZMod p) Q := MonoidAlgebra.single a 1
    let h1 : gi * ga = 1 :=
      (MonoidAlgebra.single_mul_single a⁻¹ a (1 : ZMod p) (1 : ZMod p)).trans
        ((congrArg₂ MonoidAlgebra.single (inv_mul_cancel a) (one_mul (1 : ZMod p))))
    let hsum : gi * (ga - 1) + (gi - 1) = 0 :=
      (congrArg (· + (gi - 1))
        ((mul_sub gi ga 1).trans (congrArg₂ (· - ·) h1 (mul_one gi)))).trans
        ((sub_add_sub_cancel 1 gi 1).trans (sub_self 1))
    let hinv : gi - 1 = -(gi * (ga - 1)) := eq_neg_of_add_eq_zero_right hsum
    show gi - 1 ∈ finiteAugIdeal p Q ^ k from
      hinv.symm ▸ (finiteAugIdeal p Q ^ k).neg_mem
        ((finiteAugIdeal p Q ^ k).mul_mem_left gi ha)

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

/-- The `s`-th graded augmentation dimension `b_s(G) = dim_{F_p}(I^s / I^{s+1})`. -/
noncomputable def augGradedDim (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] (s : ℕ) : ℕ :=
  Module.finrank (ZMod p)
    (augIdealSubmodule p G s ⧸
      (augIdealSubmodule p G (s + 1)).comap (augIdealSubmodule p G s).subtype)

/-- The Hilbert series `H_G(t) = ∑'_{n ≥ 0} c_n(G) t^n` evaluated at `t : ENNReal`. -/
noncomputable def hilbertSeries (p : ℕ) (G : Type) [Group G] [TopologicalSpace G]
    (t : ENNReal) : ENNReal :=
  ∑' n : ℕ, augCodim p G n * t ^ n

/-- The asymptotic augmentation growth rate `r_G = limsup_{n → ∞} c_n(G)^{1/n}` in `ENNReal`,
whose reciprocal is the radius of convergence of the Hilbert series `H_G(t) = ∑_{n ≥ 0} c_n t^n`. -/
noncomputable def augGrowthRate (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] : ENNReal :=
  Filter.limsup (fun n : ℕ => augCodim p G n ^ (1 / (n : ℝ))) Filter.atTop

/-- Topological finite generation of a topological group `G`: existence of a finite subset `S`
generating a dense subgroup of `G`. -/
def IsTopFG (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  ∃ S : Finset G, closure ((Subgroup.closure (S : Set G) : Subgroup G) : Set G) = Set.univ

/-- The `k`-th modular Zassenhaus (Jennings) dimension subgroup `D_k(G) = { g ∈ G : g - 1 ∈ I^k }`
for `k ≥ 1` (and `⊤` for `k = 0`). -/
def zassenhausSubgroup (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] (k : ℕ) : Subgroup G where
  carrier := { g : G | groupLike p G g - 1 ∈ augIdeal p G ^ k }
  one_mem' :=
    let h0 : groupLike p G 1 - 1 = 0 :=
      (congrArg (· - 1) (map_one (groupLike p G))).trans (sub_self 1)
    show groupLike p G 1 - 1 ∈ augIdeal p G ^ k from h0.symm ▸ (augIdeal p G ^ k).zero_mem
  mul_mem' {a b} ha hb :=
    let ga := groupLike p G a
    let gb := groupLike p G b
    let hab : groupLike p G (a * b) - 1 = ga * (gb - 1) + (ga - 1) :=
      (congrArg (· - 1) (map_mul (groupLike p G) a b)).trans
        ((sub_add_sub_cancel (ga * gb) ga 1).symm.trans
          (congrArg (· + (ga - 1))
            ((congrArg (ga * gb - ·) (mul_one ga).symm).trans (mul_sub ga gb 1).symm)))
    show groupLike p G (a * b) - 1 ∈ augIdeal p G ^ k from
      hab.symm ▸ (augIdeal p G ^ k).add_mem ((augIdeal p G ^ k).mul_mem_left ga hb) ha
  inv_mem' {a} ha :=
    let gi := groupLike p G a⁻¹
    let ga := groupLike p G a
    let hsum : gi * (ga - 1) + (gi - 1) = 0 :=
      (congrArg (· + (gi - 1))
        ((mul_sub gi ga 1).trans
          (congrArg₂ (· - ·)
            ((map_mul (groupLike p G) a⁻¹ a).symm.trans
              ((congrArg (groupLike p G) (inv_mul_cancel a)).trans (map_one (groupLike p G))))
            (mul_one gi)))).trans
        ((sub_add_sub_cancel 1 gi 1).trans (sub_self 1))
    let hinv : gi - 1 = -(gi * (ga - 1)) := eq_neg_of_add_eq_zero_right hsum
    show gi - 1 ∈ augIdeal p G ^ k from
      hinv.symm ▸ (augIdeal p G ^ k).neg_mem ((augIdeal p G ^ k).mul_mem_left gi ha)

/-- The `k`-th Zassenhaus subquotient `F_p`-dimension `a_k(G) = log_p [D_k(G) : D_{k+1}(G)]`. -/
noncomputable def zassenhausDim (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] (k : ℕ) : ℕ :=
  Nat.log p ((zassenhausSubgroup p G (k + 1)).relIndex (zassenhausSubgroup p G k))

/-- Normal subgroups of `p`-power index in a discrete group `Γ`. -/
def PIndexNormal (p : ℕ) (Γ : Type) [Group Γ] : Type :=
  { N : Subgroup Γ // N.Normal ∧ ∃ k : ℕ, N.index = p ^ k }

/-- Every member of `PIndexNormal p Γ` is a normal subgroup of `Γ`. -/
instance instNormalPIndexNormal {p : ℕ} {Γ : Type} [Group Γ] (N : PIndexNormal p Γ) :
    N.1.Normal :=
  N.2.1

/-- Discrete topology on each finite `p`-quotient `Γ ⧸ N` of the pro-`p` completion diagram. -/
def ProPQuot (p : ℕ) (Γ : Type) [Group Γ] (N : PIndexNormal p Γ) : Type :=
  Γ ⧸ N.1

/-- Group structure on `ProPQuot p Γ N`. -/
noncomputable instance instGroupProPQuot {p : ℕ} {Γ : Type} [Group Γ] (N : PIndexNormal p Γ) :
    Group (ProPQuot p Γ N) :=
  inferInstanceAs (Group (Γ ⧸ N.1))

/-- Discrete topology on `ProPQuot p Γ N`. -/
instance instTopologicalSpaceProPQuot {p : ℕ} {Γ : Type} [Group Γ] (N : PIndexNormal p Γ) :
    TopologicalSpace (ProPQuot p Γ N) :=
  ⊥

/-- The pro-`p` completion `Γ^{\hat p} = lim_{← N} Γ / N` over all normal subgroups of `p`-power
index, as a subgroup of the product of discrete finite `p`-quotients. -/
noncomputable def proPCompletionSubgroup (p : ℕ) (Γ : Type) [Group Γ] :
    Subgroup (∀ N : PIndexNormal p Γ, ProPQuot p Γ N) where
  carrier := { x | ∀ (N M : PIndexNormal p Γ) (h : N.1 ≤ M.1),
    QuotientGroup.map N.1 M.1 (MonoidHom.id Γ) (fun _ hx => h hx) (x N) = x M }
  mul_mem' {x y} hx hy N M h :=
    (map_mul (QuotientGroup.map N.1 M.1 (MonoidHom.id Γ) (fun _ hx => h hx)) (x N) (y N)).trans
      (congrArg₂ (· * ·) (hx N M h) (hy N M h))
  one_mem' N M h := map_one (QuotientGroup.map N.1 M.1 (MonoidHom.id Γ) (fun _ hx => h hx))
  inv_mem' {x} hx N M h :=
    (map_inv (QuotientGroup.map N.1 M.1 (MonoidHom.id Γ) (fun _ hx => h hx)) (x N)).trans
      (congrArg Inv.inv (hx N M h))

/-- The free pro-`p` group `F_d^{\hat p}` of finite rank `d`, realized as the pro-`p` completion
of the discrete free group `FreeGroup (Fin d)`. -/
def FreeProP (p d : ℕ) : Type :=
  proPCompletionSubgroup p (FreeGroup (Fin d))

/-- Group structure on `FreeProP p d`. -/
noncomputable instance instGroupFreeProP (p d : ℕ) : Group (FreeProP p d) :=
  inferInstanceAs (Group (proPCompletionSubgroup p (FreeGroup (Fin d))))

/-- Profinite topology on `FreeProP p d` induced from the product of discrete finite quotients. -/
instance instTopologicalSpaceFreeProP (p d : ℕ) : TopologicalSpace (FreeProP p d) :=
  inferInstanceAs (TopologicalSpace (proPCompletionSubgroup p (FreeGroup (Fin d))))

/-- The regular permutational pro-`p` wreath product `H ≀ Q = H^Q ⋊ Q` of a pro-`p` base group `H`
by a finite `p`-group `Q` acting by left translation on coordinates. -/
structure ProPWreath (H Q : Type) where
  /-- The base tuple in `H^Q`. -/
  base : Q → H
  /-- The acting top-group element in `Q`. -/
  top : Q

/-- Extensionality for elements of `ProPWreath H Q`. -/
theorem ProPWreath.ext {H Q : Type} {u v : ProPWreath H Q}
    (hb : u.base = v.base) (ht : u.top = v.top) : u = v :=
  match u, v, hb, ht with
  | ⟨_, _⟩, ⟨_, _⟩, rfl, rfl => rfl

/-- Group structure on the regular wreath product `ProPWreath H Q = H^Q ⋊ Q`. -/
instance instGroupProPWreath (H Q : Type) [Group H] [Group Q] : Group (ProPWreath H Q) where
  one := ⟨fun _ => 1, 1⟩
  mul u v := ⟨fun x => u.base x * v.base (u.top⁻¹ * x), u.top * v.top⟩
  inv u := ⟨fun x => (u.base (u.top * x))⁻¹, u.top⁻¹⟩
  one_mul u := ProPWreath.ext
    (funext fun x => (one_mul _).trans (congrArg u.base ((congrArg (· * x) inv_one).trans
      (one_mul x))))
    (one_mul u.top)
  mul_one u := ProPWreath.ext (funext fun x => mul_one (u.base x)) (mul_one u.top)
  mul_assoc u v w := ProPWreath.ext
    (funext fun x => (mul_assoc (u.base x) (v.base (u.top⁻¹ * x))
      (w.base ((u.top * v.top)⁻¹ * x))).trans
      (congrArg (fun z => u.base x * (v.base (u.top⁻¹ * x) * w.base z))
        ((congrArg (· * x) (mul_inv_rev u.top v.top)).trans (mul_assoc v.top⁻¹ u.top⁻¹ x))))
    (mul_assoc u.top v.top w.top)
  inv_mul_cancel u := ProPWreath.ext
    (funext fun x =>
      (congrArg ((u.base (u.top * x))⁻¹ * u.base ·)
        ((congrArg (· * x) (inv_inv u.top)))).trans (inv_mul_cancel (u.base (u.top * x))))
    (inv_mul_cancel u.top)

/-- Product topology on `ProPWreath H Q` with product topology on `H^Q` and discrete topology on
the finite acting group `Q`. -/
instance instTopologicalSpaceProPWreath (H Q : Type) [TopologicalSpace H] :
    TopologicalSpace (ProPWreath H Q) :=
  TopologicalSpace.induced (fun u : ProPWreath H Q => (u.base, u.top))
    (@instTopologicalSpaceProd (Q → H) Q Pi.topologicalSpace ⊥)

/-- The open normal base subgroup `H^Q ◁ H ≀ Q` consisting of elements with trivial `top`. -/
def wreathBase (H Q : Type) [Group H] [Group Q] : Subgroup (ProPWreath H Q) where
  carrier := { u : ProPWreath H Q | u.top = 1 }
  one_mem' := rfl
  mul_mem' {_ _} hu hv := (congrArg₂ (· * ·) hu hv).trans (one_mul 1)
  inv_mem' {_} hu := (congrArg Inv.inv hu).trans inv_one

/-- Normal-subgroup instance on `wreathBase H Q`. -/
instance instNormalWreathBase (H Q : Type) [Group H] [Group Q] : (wreathBase H Q).Normal where
  conj_mem u hu g :=
    show (g.top * u.top) * g.top⁻¹ = 1 from
      (congrArg (fun z => (g.top * z) * g.top⁻¹) hu).trans
        ((congrArg (· * g.top⁻¹) (mul_one g.top)).trans (mul_inv_cancel g.top))

/-- An `F_p[[T]]`-standard filtration of positive dimension `m` on a pro-`p` group `U` (in the
sense of Lubotzky-Shalev): a descending neighborhood basis `F_1 = ⊤ ≥ F_2 ≥ ⋯` of open normal
subgroups with uniform layer indices `[F_k : F_{k+1}] = p^m`, `[F_i, F_j] ≤ F_{i+j}`, and
`F_i^p ≤ F_{p i}`, satisfying the standard adjoint dichotomy (bounded commutator shift
`F_{k+s} ≤ [F_1, F_k]` in the generically perfect case, or a coordinatewise continuous
surjection onto `∏_{r : ℕ} C_p` in the generically non-perfect case). -/
def IsFpTStandard (p m : ℕ) (U : Type) [Group U] [TopologicalSpace U] : Prop :=
  IsProPGroup p U ∧
    ∃ F : ℕ → Subgroup U,
      F 1 = ⊤ ∧
      (∀ k : ℕ, 1 ≤ k → (F k).Normal ∧ IsOpen ((F k) : Set U)) ∧
      (∀ k : ℕ, 1 ≤ k → F (k + 1) ≤ F k) ∧
      (∀ k : ℕ, 1 ≤ k → (F (k + 1)).relIndex (F k) = p ^ m) ∧
      (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → ⁅F i, F j⁆ ≤ F (i + j)) ∧
      (∀ i : ℕ, 1 ≤ i → ∀ g ∈ F i, g ^ p ∈ F (p * i)) ∧
      (∀ V : Set U, IsOpen V → (1 : U) ∈ V → ∃ k : ℕ, 1 ≤ k ∧ ((F k) : Set U) ⊆ V) ∧
      ((∃ s : ℕ, 1 ≤ s ∧ ∀ k : ℕ, 1 ≤ k → F (k + s) ≤ ⁅F 1, F k⁆) ∨
        (∃ π : U →* (ℕ → Multiplicative (ZMod p)),
          (∀ r : ℕ, IsOpen ((MonoidHom.ker
            ((Pi.evalMonoidHom (fun _ : ℕ => Multiplicative (ZMod p)) r).comp π)) : Set U)) ∧
          Function.Surjective π))

/-- A pro-`p` group `G` is `F_p[[T]]`-analytic of dimension `m` if it contains an open normal
subgroup `U` carrying an `F_p[[T]]`-standard structure of dimension `m`. -/
def IsFpTAnalytic (p m : ℕ) (G : Type) [Group G] [TopologicalSpace G] : Prop :=
  IsProPGroup p G ∧
    ∃ (U : Subgroup G), U.Normal ∧ IsOpen (U : Set G) ∧ IsFpTStandard p m U

/-- The first congruence subgroup `SL_d^1(F_p[[T]]) = ker(SL_d(F_p[[T]]) → SL_d(F_p))` inside the
special linear group over the formal power series ring `PowerSeries (ZMod p)`. -/
noncomputable def SL1FpTSubgroup (p d : ℕ) :
    Subgroup (Matrix.SpecialLinearGroup (Fin d) (PowerSeries (ZMod p))) :=
  MonoidHom.ker (Matrix.SpecialLinearGroup.map (PowerSeries.constantCoeff (R := ZMod p)))

/-- The first congruence pro-`p` group `SL_d^1(F_p[[T]])` as a type. -/
def SL1FpT (p d : ℕ) : Type :=
  SL1FpTSubgroup p d

/-- Group structure on `SL1FpT p d`. -/
noncomputable instance instGroupSL1FpT (p d : ℕ) : Group (SL1FpT p d) :=
  inferInstanceAs (Group (SL1FpTSubgroup p d))

/-- The `k`-th principal congruence normal subgroup `SL_d^k(F_p[[T]]) = ker(mod T^k)` of
`SL_d^1(F_p[[T]])`, defined as the preimage of `1` under reduction to `F_p[[T]] / (X^k)`. -/
noncomputable def SLkFpT (p d k : ℕ) : Subgroup (SL1FpT p d) :=
  MonoidHom.ker
    ((Matrix.SpecialLinearGroup.map
      (Ideal.Quotient.mk (Ideal.span ({(PowerSeries.X : PowerSeries (ZMod p)) ^ k} :
        Set (PowerSeries (ZMod p)))))).comp (SL1FpTSubgroup p d).subtype)

/-- The `T`-adic congruence topology on `SL_d^1(F_p[[T]])`, generated by all left cosets of the
principal congruence subgroups `SL_d^k(F_p[[T]])` (`k ≥ 1`). -/
instance instTopologicalSpaceSL1FpT (p d : ℕ) : TopologicalSpace (SL1FpT p d) :=
  TopologicalSpace.generateFrom
    { S : Set (SL1FpT p d) | ∃ (k : ℕ) (g : SL1FpT p d),
      1 ≤ k ∧ S = (fun h => g * h) '' (SLkFpT p d k : Set (SL1FpT p d)) }

/-- Graded augmentation dimension. -/
noncomputable def finiteAugGradedDim (p : ℕ) (Q : Type) [Group Q] (s : ℕ) : ℕ :=
 Module.finrank (ZMod p) (finiteAugSubmodule p Q s⧸(finiteAugSubmodule p Q (s+1)).comap
  (finiteAugSubmodule p Q s).subtype)
/-- Inverse-limit subgroup for `Z_p^d`. -/
def zPadicPowSubgroup (p d : ℕ) :
    Subgroup (∀ k : ℕ, Fin d → Multiplicative (ZMod (p ^ k))) :=
 let c k:=ZMod.castHom (Nat.pow_dvd_pow p k.le_succ) (ZMod (p^k))
 {carrier:={x | ∀k i,Multiplicative.ofAdd (c k (Multiplicative.toAdd (x (k+1) i)))=x k i}
  mul_mem':=fun a b k i=>(congrArg Multiplicative.ofAdd (map_add (c k) _ _)).trans (congrArg₂ (· *
   ·) (a k i) (b k i))
  one_mem':=fun k _=>congrArg Multiplicative.ofAdd (map_zero (c k))
  inv_mem':=fun a k i=>(congrArg Multiplicative.ofAdd (map_neg (c k) _)).trans (congrArg Inv.inv (a
   k i))}
/-- Free abelian pro-p group `Z_p^d`. -/
def ZPadicPow (p d : ℕ) : Type := zPadicPowSubgroup p d
/-- Commutative group on `ZPadicPow p d`. -/
instance instCommGroupZPadicPow (p d : ℕ) : CommGroup (ZPadicPow p d) :=
  inferInstanceAs (CommGroup (zPadicPowSubgroup p d))
/-- Profinite topology on `ZPadicPow p d`. -/
instance instTopologicalSpaceZPadicPow (p d : ℕ) : TopologicalSpace (ZPadicPow p d) :=
  .induced Subtype.val (@Pi.topologicalSpace ℕ _ fun _ => ⊥)
/-- Inverse-limit subgroup for `ProPLamplighter`. -/
noncomputable def proPLamplighterSubgroup (p : ℕ) :
    Subgroup (∀ k : ℕ, ProPWreath (Multiplicative (ZMod p)) (Multiplicative (ZMod (p ^ k)))) :=
 match p with
 | 0=>⊤
 | m+1=>
  let i r:Fintype (ZMod ((m+1)^r)):=@ZMod.fintype _ ⟨(Nat.pow_pos m.succ_pos).ne'⟩
  let g k:=ZMod.castHom (Nat.pow_dvd_pow (m+1) k.le_succ) (ZMod ((m+1)^k))
  let d {r}:Multiplicative (ZMod r)→ZMod r:=Multiplicative.toAdd
  let c {r}:ZMod r→Multiplicative (ZMod r):=Multiplicative.ofAdd
  let j {k} (f:Multiplicative (ZMod ((m+1)^(k+1)))→Multiplicative (ZMod (m+1))) y:=@Finset.sum _ _
   _ (@Finset.univ _ (i (k+1))) fun x=>if g k x=y then d (f (c x))else 0
  let h (k:ℕ):ProPWreath (Multiplicative (ZMod (m+1)))
   (Multiplicative (ZMod ((m+1)^(k+1))))→*
   ProPWreath (Multiplicative (ZMod (m+1))) (Multiplicative (ZMod ((m+1)^k))):=
   ⟨⟨fun w=>⟨fun y=>c (j w.1 (d y)),c (g k (d w.2))⟩,ProPWreath.ext (funext fun _=>congrArg c
    (Finset.sum_eq_zero fun _ _=>ite_self 0)) (congrArg c (map_zero (g k)))⟩,fun u v=>
    let t:=d u.2
    ProPWreath.ext (funext fun y=>congrArg c ((Finset.sum_congr rfl fun _ _=>(if_congr Iff.rfl rfl
     (zero_add 0).symm).trans (apply_ite₂ (· + ·) _ _ 0 _ 0).symm).trans
     (Finset.sum_add_distrib.trans (congrArg (j u.1 (d y)+ ·) (@Fintype.sum_equiv _ _ _ (i _) (i _)
     _ (Equiv.addLeft t) (fun z=>if g k z= -g k t+d y then d (v.1 (c z))else 0) (fun x=>if g k x=d
     y then d (v.1 (u.2⁻¹*c x))else 0) fun z=>if_congr ⟨fun e=>(map_add (g k) t z).trans ((congrArg
     (g k t+ ·) e).trans (add_neg_cancel_left _ _)),fun e=>eq_neg_add_of_add_eq ((map_add (g k) t
     z).symm.trans e)⟩ (congrArg (d∘v.1) (inv_mul_cancel_left u.2 (c z)).symm) rfl).symm))))
     (congrArg c (map_add (g k) t _))⟩
  {carrier:={u | ∀k,h k (u (k+1))=u k},one_mem':=fun k=>map_one (h k)
   mul_mem':=fun a b k=>(map_mul (h k) _ _).trans (congrArg₂ (· * ·) (a k) (b k))
   inv_mem':=fun a k=>(map_inv (h k) _).trans (congrArg Inv.inv (a k))}
/-- The pro-p lamplighter group. -/
def ProPLamplighter (p : ℕ) : Type := proPLamplighterSubgroup p
/-- Group structure on `ProPLamplighter p`. -/
noncomputable instance instGroupProPLamplighter (p : ℕ) : Group (ProPLamplighter p) :=
  inferInstanceAs (Group (proPLamplighterSubgroup p))
/-- Profinite topology on `ProPLamplighter p`. -/
instance instTopologicalSpaceProPLamplighter (p : ℕ) : TopologicalSpace (ProPLamplighter p) :=
  .induced Subtype.val (@Pi.topologicalSpace ℕ _ fun _ => ⊥)
/-- Closed abelian base of `ProPLamplighter p`. -/
noncomputable def proPLamplighterBase (p : ℕ) : Subgroup (ProPLamplighter p) where
 carrier:={u | ∀k,(u.1 k).top=1}
 one_mem' _:=rfl
 mul_mem' a b k:=(congrArg₂ (· * ·) (a k) (b k)).trans (one_mul 1)
 inv_mem' a k:=(congrArg Inv.inv (a k)).trans inv_one
/-- Normality of `proPLamplighterBase p`. -/
instance instNormalProPLamplighterBase (p : ℕ) : (proPLamplighterBase p).Normal where
 conj_mem _ h g k:=(congrArg (fun z=>(g.1 k).top*z*(g.1 k).top⁻¹) (h k)).trans ((congrArg (· *_)
  (mul_one _)).trans (mul_inv_cancel _))
section Slice1
open MonoidAlgebra Submodule QuotientGroup Multiplicative Finset Function Filter Module ENNReal
variable {p : ℕ} [hp : Fact p.Prime] {G H K : Type} [Group G] [TopologicalSpace G]
variable [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K]
variable {Q A B : Type} [Group Q] [Group A] [Group B]
variable {V W : Type} [AddCommGroup V] [Module (ZMod p) V] [AddCommGroup W] [Module (ZMod p) W]
private noncomputable def s1_f:=@finiteAugmentation
private noncomputable def s1_c:=@finiteAugCodim
private noncomputable def s1_h:=@finiteAugGradedDim
private noncomputable def s1_b:=@augCodim
private noncomputable def s1_B:=@augGradedDim
private noncomputable def s1_a:=@augGrowthRate
private noncomputable def s1_n:=@loewyLength
private def s1_e:=@IsProPGroup
private def s1_d:=@IsTopFG
private theorem s1_v {X : Type} {s : Setoid X} {m : Quotient s → Prop} (h : ∀ a, m (Quotient.mk s
 a)) (q) :m q:=_root_.Quotient.ind h q
private noncomputable def s1_P {k : ℕ} {M : Type} [AddCommGroup M] [Module (ZMod k) M]
 {S : Submodule (ZMod k) M}:=Submodule.Quotient.mk (p:=S)
private theorem s1_y {k : ℕ} {M : Type} [AddCommGroup M] [Module (ZMod k) M] (S : Submodule (ZMod
 k) M) {x} :Submodule.Quotient.mk (p:=S) x=0↔x∈S:=Submodule.Quotient.mk_eq_zero S
private theorem s1_F {k : ℕ} {M : Type} [AddCommGroup M] [Module (ZMod k) M] (S : Submodule (ZMod
 k) M) :Surjective S.mkQ:=Submodule.Quotient.mk_surjective S
private theorem s1_I (k : ℕ) (X : Type) [Group X] :(finiteAugIdeal k X).IsTwoSided:=inferInstanceAs
 (RingHom.ker _).IsTwoSided
private theorem s1_2 (a : ZMod p) :IsUnit a∨a=0:=
 or_iff_not_imp_right.mpr fun h=> .of_mul_eq_one a⁻¹<|by
  simpa using ZMod.coe_mul_inv_eq_one a.val (hp.1.coprime_iff_not_dvd.mpr fun d=>h
   ((ZMod.val_eq_zero a).mp (Nat.eq_zero_of_dvd_of_lt d a.val_lt))).symm
private theorem s1_aj (V : Type) [AddCommGroup V] [Module (ZMod p) V] :∃(s:Set V) (_:Basis s (ZMod
 p) V),Cardinal.mk s≤Module.rank (ZMod p) V:=by
 have:Fact (1<p):=⟨hp.1.one_lt⟩;let _:Field (ZMod p):= .ofIsUnitOrEqZero s1_2;obtain⟨s,_,b,a⟩:=
  exists_linearIndependent (ZMod p) (.univ:Set V);exact⟨s, .mk a (by simp[b]),a.cardinal_le_rank⟩
private theorem s1_aR (S : Submodule (ZMod p) V) :∃C,IsCompl S C:=by
 obtain⟨_,b,_⟩:=s1_aj (p:=p) (V⧸S);choose g a using s1_F S;let f:=b.constr (ZMod p) (g∘b);have k
  q:S.mkQ (f q)=q:=DFunLike.congr_fun (b.ext fun _=>by simp[f,a]:S.mkQ.comp f= .id) q
 exact⟨LinearMap.range f,disjoint_def.mpr fun _ m ⟨q,e⟩=>by
  rw[←e,←k q,e,mkQ_apply,(s1_y S).mpr m,map_zero],
  codisjoint_iff.mpr<|top_unique fun x _=>mem_sup.mpr ⟨x-f (S.mkQ x),(s1_y S).mp (by
   simp[←mkQ_apply,k]),_,⟨_,rfl⟩,sub_add_cancel _ _⟩⟩
private theorem s1_j (V : Type) [AddCommGroup V] [Module (ZMod p) V] [Finite V] :Module.rank (ZMod
 p) V<Cardinal.aleph0∧Nat.card V=p^finrank (ZMod p) V∧Nonempty (Basis (Fin (finrank (ZMod p) V))
 (ZMod p) V):=by
 obtain⟨s,b,le⟩:=s1_aj (p:=p) V;cases nonempty_fintype V;cases nonempty_fintype s
 have r:Module.rank (ZMod p) V=Fintype.card s:=le_antisymm (rank_def (ZMod p) V▸ciSup_le fun⟨t,ht⟩=>
  by
  cases nonempty_fintype t
  have h:=Nat.card_le_card_of_injective (fun c:t→ZMod p=>∑x,c x•x.1) fun c d e=>sub_eq_zero.mp<|
   funext<|Fintype.linearIndependent_iff.mp ht (c-d) (by simp[sub_smul,sum_sub_distrib,e])
  rw[Nat.card_pi,Nat.card_eq_fintype_card (α:=V),card_fintype b]at h;simpa[Nat.pow_le_pow_iff_right
   hp.1.one_lt]using h)
  ((Cardinal.mk_fintype s).symm.trans_le le)
 have f:=finrank_eq_of_rank_eq r;exact⟨r▸Cardinal.natCast_lt_aleph0,by
  simp[card_fintype b,f],⟨b.reindex (Fintype.equivFinOfCardEq f.symm)⟩⟩
private theorem s1_as (h : Module.rank (ZMod p) V < Cardinal.aleph0) :Finite V:=
 let⟨_,b,l⟩:=s1_aj (p:=p) V;have:=Cardinal.lt_aleph0_iff_finite.mp (l.trans_lt h)
 .of_equiv _ b.equivFun.symm.toEquiv
private theorem s1_l {k : ℕ} {M : Type} [AddCommGroup M] [Module (ZMod k) M] [Finite M] (S :
 Submodule (ZMod k) M) :Finite (M⧸S):= .of_surjective _ (s1_F S)
private theorem s1_L {d : ℕ} [Finite V] (h : Nat.card V = p ^ d) :finrank (ZMod p) V=d:=
 Nat.pow_right_injective hp.1.two_le ((s1_j V).2.1.symm.trans h)
private theorem s1_M [Finite V] (f : V →ₗ[ZMod p] W) (a : Surjective f) :finrank (ZMod p) W≤finrank
 (ZMod p) V:=by
 have:=Finite.of_surjective f a;have h:=Nat.card_le_card_of_surjective f a;rwa[(s1_j (p:=p) W).2.1,(
  s1_j (p:=p) V).2.1,Nat.pow_le_pow_iff_right hp.1.one_lt]at h
private theorem s1_aZ (S : Submodule (ZMod p) V) [Finite (V ⧸ S)] [Finite S] :Finite V∧finrank
 (ZMod p) (V⧸S)+finrank (ZMod p) S=finrank (ZMod p) V:=by
 obtain⟨C,h⟩:=s1_aR S;let e:=((LinearEquiv.refl (ZMod p) S).prodCongr (S.quotientEquivOfIsCompl C
  h)).trans (S.prodEquivOfIsCompl C h);have:=Finite.of_equiv _ e.toEquiv;exact⟨this,(s1_L (p:=p)
  (by
  rw[←Nat.card_congr e.toEquiv,Nat.card_prod,(s1_j (p:=p) S).2.1,(s1_j (p:=p) _).2.1,←pow_add,
   add_comm])).symm⟩
private theorem s1_af {T S : Submodule (ZMod p) V} (h : T ≤ S) [Finite (V ⧸ T)] :Finite (S⧸T.comap
 S.subtype)∧finrank (ZMod p) (V⧸T)=finrank (ZMod p) (V⧸S)+finrank (ZMod p) (S⧸T.comap S.subtype):=by
 let K:=S.map T.mkQ;have:=s1_l K;let f:=T.mkQ.comp S.subtype;let e:=((quotEquivOfEq _ (T.comap
  S.subtype) (by ext;simp[f])).symm.trans f.quotKerEquivRange).trans (.ofEq _ K (by ext;simp[f,K]));
  exact⟨.of_equiv _ e.symm.toEquiv,by
  rw[←(s1_aZ K).2,(quotientQuotientEquivQuotient T S h).finrank_eq,e.finrank_eq]⟩
private theorem s1_a2 {a : Type} [Fintype a] (v : a → V) :Finite (span (ZMod p) (Set.range v))∧
 finrank (ZMod p) (span (ZMod p) (Set.range v))≤Fintype.card a:=by
 have f:Surjective fun c:a→ZMod p=>(⟨∑i,c i•v i,sum_mem fun i _=>smul_mem _ _ (subset_span ⟨i,rfl⟩)⟩
  :span (ZMod p) (Set.range v)):=
  fun⟨_,y⟩=>let⟨c,e⟩:=(mem_span_range_iff_exists_fun _).mp y;⟨c,Subtype.ext e⟩
 have:=Finite.of_surjective _ f;have h:=Nat.card_le_card_of_surjective _ f;rw[(s1_j (p:=p) _).2.1,
  Nat.card_pi]at h;exact⟨this,by simpa[Nat.pow_le_pow_iff_right hp.1.one_lt]using h⟩
private theorem s1_aD {T U : Submodule (ZMod p) V} (h : T ≤ U) [Finite (V ⧸ U)] {b : Type} [Fintype
 b] (v : b → V) (g : ∀ x ∈ U, T.mkQ x ∈ span (ZMod p) (Set.range (T.mkQ ∘ v))) :Finite (V⧸T)∧
 finrank (ZMod p) (V⧸T)≤finrank (ZMod p) (V⧸U)+Fintype.card b:=by
 obtain⟨_,d⟩:=s1_a2 (p:=p) (T.mkQ∘v);have j:=inclusion_injective (R:=ZMod p) (show U.map T.mkQ≤_ by
  rintro _ ⟨x,m,rfl⟩;exact g x m);have:=Finite.of_injective _ j;have
   c:=Nat.card_le_card_of_injective _ j;rw[(s1_j (p:=p) _).2.1,(s1_j (p:=p) _).2.1,
   Nat.pow_le_pow_iff_right hp.1.one_lt]at c;let e:=quotientQuotientEquivQuotient T U h;have:=
   Finite.of_equiv _ e.symm.toEquiv;obtain⟨f,a⟩:=s1_aZ (U.map T.mkQ);exact⟨f,by
   rw[←a,e.finrank_eq];exact add_le_add_right (c.trans d) _⟩
private theorem s1_m (Q : Type) [Group Q] [Finite Q] :Finite (MonoidAlgebra (ZMod p) Q)∧finrank
 (ZMod p) (MonoidAlgebra (ZMod p) Q)=Nat.card Q:=by
 cases nonempty_fintype Q;let e:=(MonoidAlgebra.basis Q (ZMod p)).equivFun.toEquiv;have:=
  Finite.of_equiv _ e.symm;exact⟨this,s1_L (p:=p) (by
  simp[Nat.card_congr e,Nat.card_pi,Nat.card_eq_fintype_card])⟩
private theorem s1_D (m : ℕ) [NeZero m] :Nat.card (Multiplicative (ZMod m))=m:=(Nat.card_congr
 toAdd).trans (Nat.card_zmod m)
private theorem s1_o {R : Type} [Ring R] (I : Ideal R) :I^0=⊤:=(Submodule.pow_zero I).trans
 Ideal.one_eq_top
private theorem s1_E {R : Type} [Ring R] (I : Ideal R) [I.IsTwoSided] (m : ℕ) :∀n,I^(m+n)=I^m*I^n
 | 0=>le_antisymm (fun x h=>mul_one x▸s1_o I▸mul_mem_mul h trivial) (mul_le.mpr fun _ a b
    _=>Ideal.mul_mem_right b _ a)
 | n+1=>by rw[←add_assoc,Submodule.pow_succ,s1_E I m n,Submodule.pow_succ,mul_assoc]
private theorem s1_ad {R : Type} [Ring R] (I : Ideal R) [I.IsTwoSided] (n : ℕ) :I^(n+1)=I*I^n:=by
 rw[add_comm,s1_E,Submodule.pow_one]
private theorem s1_k {R : Type} [Ring R] {I : Ideal R} {m n : ℕ} :m≤n→I^n≤I^m:=
 Ideal.pow_le_pow_right
private theorem s1_Z {R : Type} [Ring R] {I : Ideal R} [I.IsTwoSided] {n : ℕ} {x : R} (h : x ∈ I ^
 n) (r : R) :x*r∈I^n:=Ideal.mul_mem_right r _ h
private theorem s1_6 {R S : Type} [Ring R] [Ring S] (f : R →+* S) {I : Ideal R} {J : Ideal S} (h :
 ∀ x ∈ I, f x ∈ J) :∀{n x},x∈I^n→f x∈J^n
 | 0,_,_=>(s1_o J).symm▸trivial
 | n+1,_,x=>by
  rw[Submodule.pow_succ]at x;refine Submodule.mul_induction_on x
   (fun _ a _ b=>by rw[map_mul,Submodule.pow_succ];exact mul_mem_mul (s1_6 f h a) (h _ b))
   fun _ _ u v=>by rw[map_add];exact add_mem u v
private noncomputable def s1_7 {k : ℕ} {X M : Type} [AddCommGroup M] [Module (ZMod k) M] (f : X →
 M) :MonoidAlgebra (ZMod k) X→ₗ[ZMod k] M:=
 (Finsupp.lsum (ZMod k) fun q=>LinearMap.id.smulRight (f q)).comp
  (⟨⟨(·.coeff),fun _ _=>rfl⟩,fun _ _=>by ext;rfl⟩:_→ₗ[ZMod k] _)
private theorem s1_A {k : ℕ} {X M : Type} [AddCommGroup M] [Module (ZMod k) M] (f : X → M) (q : X)
 (r : ZMod k) :s1_7 f (single q r)=r•f q:=Finsupp.sum_single_index (zero_smul _ _)
private theorem s1_q {k : ℕ} {X M : Type} [AddCommGroup M] [Module (ZMod k) M]
 {f g : MonoidAlgebra (ZMod k) X →ₗ[ZMod k] M} (h : ∀ q, f (single q 1) = g (single q 1)) (x) :
 f x=g x:=DFunLike.congr_fun (lhom_ext' fun q=>LinearMap.ext_ring (h q)) x
private noncomputable def s1_g (k : ℕ) (f : A →* B):=mapDomainAlgHom (ZMod k) (ZMod k) f
private theorem s1_r {k : ℕ} (q : Q) (r : ZMod k) :finiteAugmentation k Q (single q r)=r:=by
 simp[finiteAugmentation]
private theorem s1_z {k : ℕ} (q : Q) :single q (1:ZMod k)-1∈finiteAugIdeal k Q:=
 show finiteAugmentation k Q _=0 by simp[s1_r]
private theorem s1_1 {k : ℕ} (r : ZMod k) (x : MonoidAlgebra (ZMod k) Q) :
 r•x=single 1 r*x:=by rw[←smul_one_mul,one_def,smul_single',mul_one]
private noncomputable def s1_s (k : ℕ) (Q : Type) [Group Q] :MonoidAlgebra (ZMod k) Q→ₗ[ZMod k]
 ZMod k:=
 ⟨⟨s1_f k Q,map_add _⟩,fun r x=>by change finiteAugmentation k Q _=_;rw[s1_1,map_mul,s1_r];rfl⟩
private theorem s1_3 {k : ℕ} (f : A →* B) (x : MonoidAlgebra (ZMod k) A) :s1_f k B (mapDomain f x)=
 s1_f k A x:=s1_q (f:=(s1_s k B).comp (s1_g k f).toLinearMap) (g:=s1_s k A) (by
 simp[s1_s,s1_g,s1_f,s1_r]) x
private theorem s1_x {k : ℕ} (f : A →* B) {n : ℕ} {x : MonoidAlgebra (ZMod k) A} :x∈finiteAugIdeal
 k A^n→mapDomain f x∈finiteAugIdeal k B^n:=s1_6 (mapDomainRingHom (ZMod k) f) fun _ z=>(s1_3 f
 _).trans z
private theorem s1_U {k : ℕ} {x : MonoidAlgebra (ZMod k) Q} (a : x ∈ finiteAugIdeal k Q) :x∈span
 (ZMod k) (Set.range fun q:Q=>single q 1-1):=by
 have h:=MonoidAlgebra.induction_on (motive:=fun z=>z-single 1 (s1_f k Q z)∈span (ZMod k)
  (Set.range fun q:Q=>single q 1-1)) x
  (fun q=>by
   change single q 1-single 1 (s1_f k Q (single q 1))∈_;rw[s1_f,s1_r];exact subset_span ⟨q,rfl⟩)
  (fun _ _ u v=>by simpa[s1_f,single_add,add_sub_add_comm]using add_mem u v)
  fun r z u=>by
   simpa[smul_sub,smul_single',show s1_f k Q (r•z)=r*s1_f k Q z from(s1_s k Q).map_smul r z]using
    smul_mem _ r u
 simpa[show s1_f k Q x=0 from a,←one_def]using h
private theorem s1_aJ {k : ℕ} {S : Set Q} (b : Subgroup.closure S = ⊤) :finiteAugIdeal k
 Q=Ideal.span ((single · 1-1) '' S):=
 let J:=Ideal.span ((single · (1:ZMod k)-1) '' S)
 le_antisymm (fun _ hx=>span_induction (hx:=s1_U hx)
  (fun _ ⟨q,e⟩=>e▸Subgroup.closure_induction (p:=fun q _=>single q 1-1∈J) (fun s
   h=>Ideal.subset_span ⟨s,h,rfl⟩) (by simp[one_def])
   (fun a _ _ _ u v=>by
    simpa[mul_sub,single_mul_single]using J.add_mem (J.mul_mem_left (single a 1) v) u)
   (fun a _ u=>by
    simpa[mul_sub,single_mul_single,←one_def]using J.neg_mem (J.mul_mem_left (single a⁻¹ 1) u))
   (show q∈Subgroup.closure S from b.symm▸trivial)) J.zero_mem (fun _ _ _ _=>J.add_mem) fun r z _
    y=>s1_1 r z▸J.mul_mem_left _ y)
  (Ideal.span_le.mpr fun _ ⟨s,_,h⟩=>h▸s1_z s)
private theorem s1_ay {k : ℕ} {f : A →* B} (c : Surjective f) :Surjective (s1_g k f):=fun
 y=>MonoidAlgebra.induction_on (motive:=(∃x,s1_g k f x= ·)) y
  (fun q=>let⟨a,e⟩:=c q;⟨single a 1,e▸mapDomain_single⟩)
  (fun _ _ ⟨a,u⟩ ⟨b,v⟩=>⟨a+b,by simp[u,v]⟩) fun r _ ⟨a,u⟩=>⟨r•a,by simp[u]⟩
private theorem s1_ax {k : ℕ} {f : A →* B} (h : Surjective f) :∀{n} {y:MonoidAlgebra (ZMod k) B},y∈
 finiteAugIdeal k B^n→∃x∈finiteAugIdeal k A^n,mapDomain f x=y
 | 0,y,_=>let⟨x,e⟩:=s1_ay h y;⟨x,(s1_o (finiteAugIdeal k A)).symm▸trivial,e⟩
 | n+1,_,hy=>by
  rw[Submodule.pow_succ]at hy;refine Submodule.mul_induction_on hy (fun _ j v l=> ?_) fun _ _ ⟨a,c,
   u⟩ ⟨b,d,v⟩=>⟨a+b,add_mem c d,by rw[mapDomain_add,u,v]⟩
  obtain⟨x,hx,rfl⟩:=s1_ax h j;choose g i using h
  obtain⟨w,m,rfl⟩:∃w∈finiteAugIdeal k A,s1_g k f w=v:=span_induction (hx:=s1_U l)
   (fun _ ⟨q,e⟩=>⟨single (g q) 1-1,s1_z _,e▸by rw[map_sub,map_one];simp[s1_g,i]⟩) ⟨0,zero_mem
    _,map_zero _⟩
   (fun _ _ _ _ ⟨a,c,u⟩ ⟨b,d,v⟩=>⟨a+b,add_mem c d,by simp[u,v]⟩)
   fun r _ _ ⟨a,c,u⟩=>⟨r•a,by change s1_s k A _=0;simp[show s1_s k A a=0 from c],by simp[u]⟩
  have:=s1_I k A;exact⟨x*w,(Submodule.pow_succ (finiteAugIdeal k A)).symm▸mul_mem_mul hx
   m,mapDomain_mul f x w⟩
private theorem s1_aN [Finite A] {f : A →* B} (a : Surjective f) (n : ℕ) :s1_c p B n≤s1_c p A n:=by
 have:=(s1_m (p:=p) A).1;have:=s1_l (finiteAugSubmodule p A n);exact s1_M (p:=p) (mapQ
  (finiteAugSubmodule p A n) (finiteAugSubmodule p B n) (s1_g p f).toLinearMap fun _=>s1_x f)<|s1_v
  fun u=>
  let⟨x,e⟩:=s1_ay a u;⟨s1_P x,congrArg _ e⟩
private theorem s1_t {k : ℕ} (e : A ≃* B) :(∀n,s1_c k A n=s1_c k B n)∧(∀s,s1_h k A s=s1_h k B s)∧(
 ∀s,finiteAugIdeal k A^s=⊥↔finiteAugIdeal k B^s=⊥)∧s1_n k A=s1_n k B:=by
 let E:=domCongr (ZMod k) (ZMod k) e;have a n:(finiteAugSubmodule k A n).map E.toLinearMap=
  finiteAugSubmodule k B n:=ext fun y=>⟨fun⟨_,h,r⟩=>r▸s1_x _ h,fun h=>⟨E.symm y,s1_x _
  h,E.apply_symm_apply y⟩⟩;have b s:finiteAugIdeal k A^s=⊥↔finiteAugIdeal k B^s=⊥:=⟨fun
  h=>eq_bot_iff.mpr fun y m=>E.symm.injective (((mem_bot _).mp (h▸s1_x e.symm.toMonoidHom m)).trans
  (map_zero _).symm),fun h=>eq_bot_iff.mpr fun x m=>E.injective (((mem_bot _).mp (h▸s1_x
  e.toMonoidHom m)).trans (map_zero _).symm)⟩
 exact⟨fun n=>(Quotient.equiv _ _ E.toLinearEquiv (a n)).finrank_eq,fun s=>
  let F:=E.toLinearEquiv.ofSubmodules _ _ (a s)
  (Quotient.equiv ((finiteAugSubmodule k A (s+1)).comap (finiteAugSubmodule k A s).subtype)
   ((finiteAugSubmodule k B (s+1)).comap (finiteAugSubmodule k B s).subtype) F<|ext fun y=>⟨by
   rintro⟨x,h,rfl⟩;exact show mapDomain _ x.1∈finiteAugSubmodule k B (s+1)from s1_x e.toMonoidHom h,
   fun h=>⟨F.symm y,show mapDomain _ y.1∈finiteAugSubmodule k A (s+1)from s1_x e.symm.toMonoidHom
    h,F.apply_symm_apply y⟩⟩).finrank_eq,
  b,congrArg sInf (Set.ext fun s=>and_congr_right fun _=>b s)⟩
private theorem s1_a1 (L : V →ₗ[ZMod p] ZMod p) (c : Surjective L) (S₀ S₁ : Submodule (ZMod p) V)
 (a : S₀ = ⊤) (b : S₁ = LinearMap.ker L) :finrank (ZMod p) (V⧸S₀)=0∧Finite (V⧸S₁)∧finrank (ZMod p)
 (V⧸S₁)=1:=
 have:=Submodule.Quotient.subsingleton_iff.mpr a
 let q:=(quotEquivOfEq S₁ _ b).trans (L.quotKerEquivOfSurjective c)
 ⟨s1_L (p:=p) (by simp), .of_equiv _ q.symm.toEquiv,q.finrank_eq.trans (s1_L (p:=p) (by simp))⟩
private theorem s1_W (Q : Type) [Group Q] :s1_c p Q 0=0∧s1_c p Q 1=1:=
 let⟨a,_,b⟩:=s1_a1 (s1_s p Q) (fun r=>⟨single 1 r,s1_r 1 r⟩) (finiteAugSubmodule p Q 0)
  (finiteAugSubmodule p Q 1) (top_unique fun _ _=>show _∈finiteAugIdeal p Q^0 from(s1_o
  (finiteAugIdeal p Q)).symm▸trivial) (ext fun _=>by
  change _∈finiteAugIdeal p Q^1↔_;rw[Submodule.pow_one];rfl)
 ⟨a,b⟩
private theorem s1_S (Q : Type) [Group Q] [Finite Q] (s : ℕ) :s1_c p Q (s+1)=s1_c p Q s+s1_h p Q s:=
 have:=(s1_m (p:=p) Q).1;have:=s1_l (finiteAugSubmodule p Q (s+1))
 (s1_af (show finiteAugSubmodule p Q (s+1)≤finiteAugSubmodule p Q s from s1_k s.le_succ)).2
private theorem s1_ac {R : Type} [Ring R] {I : Ideal R} [I.IsTwoSided] {d : ℕ} {u : Fin d → R} (a :
 ∀ i, u i ∈ I) :∀m (w:Fin m→Fin d),(List.ofFn (u∘w)).prod∈I^m
 | 0,_=>(s1_o I).symm▸trivial
 | m+1,_=>by rw[List.ofFn_succ,List.prod_cons,s1_ad];exact mul_mem_mul (a _) (s1_ac a m _)
private theorem s1_aw {k d : ℕ} (g : Fin d → Q) (f : Subgroup.closure (Set.range g) = ⊤) :∀n x,x∈
 finiteAugIdeal k Q^n↔∃b:(Fin n→Fin d)→MonoidAlgebra (ZMod k) Q,x=∑w,b w*(List.ofFn fun i=>single
 (g (w i)) 1-1).prod
 | 0,x=>iff_of_true ((s1_o (finiteAugIdeal k Q)).symm▸trivial) ⟨fun _=>x,by
  classical rw[Fintype.sum_eq_single Fin.elim0 fun w h=>(h (Subsingleton.elim w _)).elim];simp⟩
 | n+1,x=>by
  classical
  let u i:MonoidAlgebra (ZMod k) Q:=single (g i) 1-1;let P m (w:Fin m→Fin d):=(List.ofFn
   (u∘w)).prod;have:=s1_I k Q;refine⟨fun hx=> ?_,fun⟨b,h⟩=>h▸sum_mem fun w _=>Ideal.mul_mem_left _
   _ (s1_ac (u:=u) (fun _=>s1_z _) _ w)⟩
  rw[Submodule.pow_succ]at hx;suffices x∈span (MonoidAlgebra (ZMod k) Q) (Set.range (P (n+1))) by
   obtain⟨b,o⟩:=(mem_span_range_iff_exists_fun _).mp this;exact⟨b,o.symm⟩
  refine Submodule.mul_induction_on hx (fun a e y l=> ?_) fun _ _ u v=>add_mem u v
  exact(span_induction
   (hx:=show y∈Ideal.span (Set.range u) by
    rw[s1_aJ f,←Set.image_univ,Set.image_image]at l;simpa[u]using l)
   (p:=fun y _=>∀a∈finiteAugIdeal k Q^n,a*y∈span _ (Set.range (P (n+1))))
   (fun _ h a e=>by
    obtain⟨j,rfl⟩:=h;obtain⟨b,rfl⟩:=(s1_aw g f n a).mp e;rw[sum_mul];refine sum_mem fun w _=> ?_
    rw[mul_assoc,show(List.ofFn fun i=>single (g (w i)) (1:ZMod k)-1).prod*u j=P (n+1) (Fin.snoc w
     j) by
     dsimp only[P,u,Function.comp_def];rw[List.ofFn_succ',List.prod_concat];simp]
    exact smul_mem _ (b w) (subset_span ⟨_,rfl⟩))
   (fun _ _=>by simp) (fun _ _ _ _ r s a m=>mul_add a _ _▸add_mem (r a m) (s a m))
   (fun c _ _ r a m=>(mul_assoc a c _).symm▸r _ (s1_Z m c))) a e
private def s1_T (e : G ≃* H) (a : Continuous e.symm) (N : OpenNormalSubgroup G)
 :OpenNormalSubgroup H:=
 ⟨N.1.map e.toMonoidHom,N.2.1.map _ e.surjective,by
  convert N.2.2.preimage a using 1;ext;exact⟨fun⟨_,h,r⟩=>by simpa[←r],fun h=>⟨_,h,by simp⟩⟩⟩
private theorem s1_aL {k : ℕ} (e : G ≃* H) (c : Continuous e) (d : Continuous e.symm) :(∀n,s1_b k G
 n=s1_b k H n)∧s1_a k G=s1_a k H:=by
 let a {A B:Type}[Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
  (f:A≃*B) (u:Continuous f):CompletedGroupAlgebra k A→+*CompletedGroupAlgebra k B:=
  let b (M:OpenNormalSubgroup B):=lift (s1_T f.symm u M).1 ((mk' M.1).comp f.toMonoidHom)
   fun _ ⟨_,y,h⟩=>(eq_one_iff _).mpr (by simpa[←h]using y)
  {toFun:=fun x=>⟨fun M=>mapDomain (b M) (x.1 _),fun M₁ M₂ h=>by
   have l {C D E:Type}[Group C] [Group D] [Group E] (u:D→*E) (v:C→*D) z:
    mapDomain (u.comp v) z=mapDomain u (mapDomain v z):=DFunLike.congr_fun (mapDomainRingHom_comp
     (R:=ZMod k) u v) z
   dsimp;rw[←x.2 (s1_T f.symm u M₁) (s1_T f.symm u M₂) (Subgroup.map_mono h),←l (b M₂),←l]
   exact congrArg (fun m:_→*_=>mapDomain m _) (DFunLike.ext _ _ (s1_v fun _=>rfl))⟩
   map_one':=Subtype.ext<|funext fun _=>mapDomain_one _
   map_mul':=fun _ _=>Subtype.ext<|funext fun _=>mapDomain_mul _ _ _
   map_zero':=Subtype.ext<|funext fun _=>mapDomain_zero _
   map_add':=fun _ _=>Subtype.ext<|funext fun _=>mapDomain_add _ _ _}
 have i {A B:Type}[Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
  (f:A≃*B) (u:Continuous f) (v:Continuous f.symm) x:a f.symm v (a f u x)=x:=
  Subtype.ext<|funext fun N=>(DFunLike.congr_fun (mapDomainRingHom_comp _ _) _).symm.trans<|by
   rw[←x.2 (s1_T f.symm u (s1_T f v N)) N (by rintro _ ⟨_,⟨_,h,rfl⟩,rfl⟩;simpa)];exact congrArg
    (fun m:_→*_=>mapDomain m _) (DFunLike.ext _ _ (s1_v fun g=>congrArg (mk' N.1)
    (f.symm_apply_apply g)))
 have j {A B:Type}[Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
  (f:A≃*B) (u:Continuous f) {n x}:x∈augIdeal k A^n→a f u x∈augIdeal k B^n:=
  s1_6 (a f u) fun z m=>(s1_3 _ _).trans ((s1_3 _ _).symm.trans ((congrArg _ (z.2 _ (topOpenNormal
   A) le_top)).trans m))
 have h n:augCodim k G n=augCodim k H n:=by
  let F:=Quotient.equiv (augIdealSubmodule k G n) (augIdealSubmodule k H n)
   (⟨⟨⟨a e c,map_add _⟩,fun r x=>(map_mul (a e c) _ x).trans<|congrArg (· *_)<|Subtype.ext<|funext
    fun _=>mapDomain_single.trans (congrArg (single · r) (map_one _))⟩,a e.symm d,i e c d,i e.symm
    d c⟩:CompletedGroupAlgebra k G≃ₗ[ZMod k] CompletedGroupAlgebra k H)
   (ext fun y=>⟨fun⟨_,h,r⟩=>r▸j e c h,fun h=>⟨_,j e.symm d h,i _ d c y⟩⟩)
  unfold augCodim;rw[F.rank_eq,F.finrank_eq]
 exact⟨h,by simp only[s1_a,augGrowthRate,h]⟩
private noncomputable def s1_an (k : ℕ) (N : OpenNormalSubgroup G) :CompletedGroupAlgebra k G→ₗ[
 ZMod k] MonoidAlgebra (ZMod k) (G⧸N.1):=⟨⟨(·.1 N),fun _ _=>rfl⟩,fun r x=>(s1_1 r (x.1 N)).symm⟩
private theorem s1_aq {k : ℕ} (N : OpenNormalSubgroup G) :Surjective (s1_an k N):=fun
 y=>MonoidAlgebra.induction_on (motive:=(∃x,s1_an k N x= ·)) y
  (fun q=>let⟨g,e⟩:=mk_surjective q;⟨groupLike k G g,e▸rfl⟩)
  (fun _ _ ⟨a,u⟩ ⟨b,v⟩=>⟨a+b,by rw[map_add,u,v]⟩)
  fun r _ ⟨a,u⟩=>⟨completedScalarHom k G r*a,(s1_1 r _).symm.trans (congrArg _ u)⟩
private theorem s1_ap {k : ℕ} (N : OpenNormalSubgroup G) {n : ℕ} {x : CompletedGroupAlgebra k G} :x∈
 augIdeal k G^n→x.1 N∈finiteAugIdeal k (G⧸N.1)^n:=s1_6 ((Pi.evalRingHom _ N).comp
 (CompletedGroupAlgebra k G).subtype) fun z h=>(s1_3 _ _).symm.trans ((congrArg _ (z.2 N
 (topOpenNormal G) le_top)).trans h)
private noncomputable def s1_ao (k : ℕ) (N : OpenNormalSubgroup G) (n : ℕ):=mapQ (augIdealSubmodule
 k G n) (finiteAugSubmodule k (G⧸N.1) n) (s1_an k N) fun _=>s1_ap N
private theorem s1_X (N : OpenNormalSubgroup G) (n : ℕ) :(s1_c p (G⧸N.1) n:ENNReal)≤s1_b p G n:=by
 unfold s1_b augCodim;split_ifs with h
 · have:=s1_as h;exact Nat.cast_le.mpr (s1_M (s1_ao p N n)<|s1_v fun u=>let⟨x,e⟩:=s1_aq N u;⟨s1_P
    x,congrArg _ e⟩)
 · exact le_top
private def s1_C (N M : OpenNormalSubgroup G) :OpenNormalSubgroup G:=⟨N.1⊓M.1,
 Subgroup.normal_inf_normal _ _,N.2.2.inter M.2.2⟩
private theorem s1_p {r : ℕ} (a : s1_e r G) (N : OpenNormalSubgroup G) :Finite (G⧸N.1)∧IsPGroup r
 (G⧸N.1):=
 let⟨k,h⟩:=a.2.2.2.2.2 N.1 N.2.1 N.2.2
 ⟨Nat.finite_of_card_ne_zero (h▸pow_ne_zero k a.1.ne_zero:N.1.index≠0), .of_card h⟩
private theorem s1_w (G : Type) [Group G] [TopologicalSpace G] :s1_b p G 0=0∧s1_b p G 1=1:=by
 have e r:augmentation p G (completedScalarHom p G r)=r:=s1_r 1 r;have c:augIdealSubmodule p G 0=⊤:=
  top_unique fun _ _=>show _∈augIdeal p G^0 from(s1_o (augIdeal p G)).symm▸trivial
 obtain⟨a,_,b⟩:=s1_a1 ⟨⟨augmentation p G,map_add _⟩,fun r x=>(map_mul (augmentation p G) _ x).trans
  (congrArg (· *_) (e r))⟩
  (fun r=>⟨_,e r⟩) (augIdealSubmodule p G 0) (augIdealSubmodule p G 1) c (ext fun _=>by
   change _∈augIdeal p G^1↔_;rw[Submodule.pow_one];rfl)
 have:=Submodule.Quotient.subsingleton_iff.mpr c
 exact⟨by simp[s1_b,augCodim,(s1_j (p:=p) (CompletedGroupAlgebra p G⧸augIdealSubmodule p G 0)).1,a],
          by
           simp[s1_b,augCodim,(s1_j (p:=p) (CompletedGroupAlgebra p G⧸augIdealSubmodule p G 1)).1,
            b]⟩
private theorem s1_ah (G : Type) [Group G] [TopologicalSpace G] {m n : ℕ} (h : m ≤ n) :s1_b p G
 m≤s1_b p G n:=by
 have l:augIdealSubmodule p G n≤augIdealSubmodule p G m:=s1_k h;unfold s1_b augCodim;split_ifs with
  u v v
 · have:=s1_as v;exact Nat.cast_le.mpr (s1_M _ (factor_surjective l))
 · exact le_top
 · have:=s1_as v;have:=Finite.of_surjective _ (factor_surjective l);exact(u (s1_j (p:=p) _).1).elim
 · exact le_top
private theorem s1_aV {X : Type} [TopologicalSpace X] [CompactSpace X] (K : OpenNormalSubgroup G →
 Set X) (a : ∀ N, IsClosed (K N)) (b : ∀ {N M}, N.1 ≤ M.1 → K N ⊆ K M) (c : ∀ N, (K N).Nonempty)
 :∃x,∀N,x∈K N:=
 have:Nonempty (OpenNormalSubgroup G):=⟨topOpenNormal G⟩
 Set.nonempty_iInter.mp<|IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K (fun N
  M=>⟨s1_C N M,b inf_le_left,b inf_le_right⟩) c (fun N=>(a N).isCompact) a
private theorem s1_aF {d : ℕ} (A : s1_e p G) (g : Fin d → G) (E : closure ((Subgroup.closure
 (Set.range g) : Subgroup G) : Set G) = Set.univ) (n : ℕ) :(∀x,x∈augIdeal p G^n↔∃a:(Fin n→Fin d)→
 CompletedGroupAlgebra p G,x=∑w,a w*(List.ofFn fun i=>groupLike p G (g (w i))-1).prod)∧(
 ∀x:CompletedGroupAlgebra p G,x∈augIdeal p G^n↔∀N:OpenNormalSubgroup G,x.1 N∈finiteAugIdeal p (G⧸
 N.1)^n)∧@IsClosed (∀N:OpenNormalSubgroup G,MonoidAlgebra (ZMod p) (G⧸N.1)) (@Pi.topologicalSpace _
 _ fun _=>⊥) ((CompletedGroupAlgebra p G).subtype '' ((augIdeal p G^n:Ideal _):Set _)):=by
 let l:=OpenNormalSubgroup G;let c:=CompletedGroupAlgebra p G;classical
 let R (N:l):=MonoidAlgebra (ZMod p) (G⧸N.1);let _ N:TopologicalSpace (R N):=⊥;have:∀N,
  DiscreteTopology (R N):=fun _=>⟨rfl⟩;have:∀N,CompactSpace (R N):=fun N=>have:=(s1_p A N).1;have:=(
  s1_m (p:=p) (G⧸N.1)).1;Finite.compactSpace
 let _:TopologicalSpace c:= .induced Subtype.val inferInstance
 have o:IsClosed (c:Set (∀N,R N)):=by
  convert isClosed_iInter fun N=>isClosed_iInter fun M=>isClosed_iInter fun h:N.1≤M.1=>isClosed_eq
   (f:=fun x:∀N,R N=>mapDomain (openNormalTransition N M h) (x N)) ((continuous_of_discreteTopology
   (f:=mapDomain (openNormalTransition N M h))).comp (continuous_apply N)) (continuous_apply
   M)using 1
  ext;simp[Set.mem_iInter];rfl
 have:=isCompact_iff_compactSpace.mp o.isCompact;have:=A.2.1;have:(augIdeal p G).IsTwoSided:=
  inferInstanceAs (RingHom.ker _).IsTwoSided;let P (w:Fin n→Fin d):=(List.ofFn fun i=>groupLike p G
  (g (w i))-1).prod;have C x:groupLike p G x-1∈augIdeal p G:=show augmentation p G _=0 by
  rw[map_sub,map_one];exact sub_eq_zero.mpr (s1_r _ 1)
 have H w:P w∈augIdeal p G^n:=s1_ac (fun _=>C _) n w
 have B (x:c) (F:∀N,x.1 N∈finiteAugIdeal p (G⧸N.1)^n):∃a:(Fin n→Fin d)→c,x=∑w,a w*P w:=by
  obtain⟨a,k⟩:=s1_aV (fun N:l=>{a:(Fin n→Fin d)→c | ∑w,(a w).1 N*(P w).1 N=x.1 N}) (fun
   N=>isClosed_eq (continuous_finsetSum _ fun w _=>Continuous.mul (((continuous_apply N).comp
   continuous_subtype_val).comp (continuous_apply w)) continuous_const) continuous_const)
   (fun{N M} h a (e:∑w,_=_)=>by
    simpa only[Set.mem_ofPred_eq,map_sum,map_mul,mapDomainRingHom_apply,(a _).2 N M h,(P _).2 N M
     h,x.2 N M h]
     using congrArg (mapDomainRingHom (ZMod p) (openNormalTransition N M h)) e) fun N=>by
    obtain⟨b,D⟩:=(s1_aw (mk' N.1∘g) (top_unique<|s1_v fun z _=>by
     obtain⟨y,u,v⟩:=mem_closure_iff.mp (E▸Set.mem_univ z) _ (N.2.2.preimage (continuous_const.mul
      continuous_id)) (show z⁻¹*z∈N.1 by simp[N.1.one_mem])
     have m:mk' N.1 y∈(Subgroup.closure (Set.range g)).map (mk' N.1):=⟨y,v,rfl⟩
     rwa[MonoidHom.map_closure,←Set.range_comp,show mk' N.1 y=_ from(QuotientGroup.eq.mpr u).symm]
      at m) n _).mp (F N)
    choose a k using fun w=>s1_aq N (b w);exact⟨a,(sum_congr rfl fun w _=>by
     rw[show(a w).1 N=b w from k w];congr 1
     have q:=map_list_prod ((Pi.evalRingHom R N).comp c.subtype) (List.ofFn fun i=>groupLike p G (g
      (w i))-1)
     rwa[List.map_ofFn]at q).trans D.symm⟩
  exact⟨a,Subtype.ext<|funext fun N=>(k N).symm.trans (by
   let s:=(Pi.evalRingHom R N).comp c.subtype;change _=s _;simp[s])⟩
 have t x:x∈augIdeal p G^n↔∃a:(Fin n→Fin d)→c,x=∑w,a w*P w:=⟨fun h=>B x fun N=>s1_ap N h,fun⟨a,e⟩=>
  e▸sum_mem fun w _=>Ideal.mul_mem_left _ _ (H w)⟩;have j (x:c):x∈augIdeal p G^n↔∀N,x.1 N∈_^n:=⟨fun
  h N=>s1_ap N h,(t x).mpr∘B x⟩
 exact⟨t,j,by
  convert o.inter (isClosed_iInter fun N=>(isClosed_discrete {z:R N | z∈finiteAugIdeal p
   _^n}).preimage (continuous_apply N))using 1
  ext y;exact⟨fun⟨x,h,r⟩=>r▸⟨x.2,Set.mem_iInter.mpr ((j x).mp h)⟩,fun⟨u,v⟩=>⟨⟨y,u⟩,(j _).mpr
   (Set.mem_iInter.mp v),rfl⟩⟩⟩
private theorem s1_J {d : ℕ} (e : s1_e p G) (g : Fin d → G) (h : closure ((Subgroup.closure
 (Set.range g) : Subgroup G) : Set G) = Set.univ) :∀n,Finite (CompletedGroupAlgebra p
 G⧸augIdealSubmodule p G n)∧finrank (ZMod p) (CompletedGroupAlgebra p G⧸augIdealSubmodule p G n)≤∑j∈
 range n,d^j
 | 0=>have:Subsingleton (CompletedGroupAlgebra p G⧸augIdealSubmodule p G 0):=
    Submodule.Quotient.subsingleton_iff.mpr (top_unique fun _ _=>show _∈augIdeal p G^0 by
    simp[s1_o])
  ⟨inferInstance,by rw[s1_L (p:=p) (d:=0) (by simp)];simp⟩
 | n+1=>by
  let c:=augIdealSubmodule p G;obtain⟨_,le⟩:=s1_J e g h n;have:(augIdeal p G).IsTwoSided:=
   inferInstanceAs (RingHom.ker _).IsTwoSided;let P (w:Fin n→Fin d):=(List.ofFn fun i=>groupLike p
   G (g (w i))-1).prod
  obtain⟨f,b⟩:=s1_aD (show c (n+1)≤c n from s1_k n.le_succ) P fun x k=>by
   obtain⟨a,rfl⟩:=((s1_aF e g h n).1 x).mp k;rw[map_sum];refine sum_mem fun w _=> ?_
   let r:=augmentation p G (a w)
   rw[show(c (n+1)).mkQ (a w*P w)=r•(c (n+1)).mkQ (P w)from(Submodule.Quotient.eq _).mpr<|
    show a w*P w-completedScalarHom p G r*P w∈augIdeal p G^(n+1) by
     rw[←sub_mul,s1_ad];exact mul_mem_mul (show augmentation p G _=0 by
      rw[map_sub];exact sub_eq_zero.mpr (s1_r 1 r).symm)
      (s1_ac (u:=fun i=>groupLike p G (g i)-1) (fun _=>show augmentation p G _=0 by
       rw[map_sub,map_one];exact sub_eq_zero.mpr (s1_r _ 1)) n w)]
   exact smul_mem _ r (subset_span ⟨w,rfl⟩)
  exact⟨f,by rw[sum_range_succ];exact b.trans (add_le_add le (by simp))⟩
private theorem s1_R (h : s1_d G) :∃(d:ℕ) (g:Fin d→G),closure ((Subgroup.closure (Set.range
 g):Subgroup G):Set G)=Set.univ:=
 let⟨S,hS⟩:=h;⟨S.card,Subtype.val∘S.equivFin.symm,by simpa[Set.range_comp]using hS⟩
private theorem s1_aE (c : s1_e p G) (i : s1_d G) (n : ℕ) :∃N₀:OpenNormalSubgroup
 G,∀N:OpenNormalSubgroup G,N.1≤N₀.1→Bijective (s1_ao p N n):=by
 let l:=finiteAugSubmodule p;let f:=augIdealSubmodule p G;let k:=CompletedGroupAlgebra p G;obtain⟨_,
  g,d⟩:=s1_R i;have:Finite (_⧸f n):=(s1_J c g d n).1;let L (N:OpenNormalSubgroup G):=LinearMap.ker
  (s1_ao p N n);have a {N M:OpenNormalSubgroup G} (h:N.1≤M.1):L N≤L M:=s1_v fun x b=>(s1_y _).mpr<|
  show x.1 M∈_ from x.2 N M h▸s1_x _ ((s1_y _).mp b);obtain⟨_,⟨N₀,rfl⟩,j⟩:=(Set.toFinite (Set.range
  L)).exists_minimal ⟨_,topOpenNormal G,rfl⟩
 exact⟨N₀,fun N h=>⟨LinearMap.ker_eq_bot.mp<|eq_bot_iff.mpr<|(a h).trans<|s1_v fun x b=>(s1_y
  _).mpr<|((s1_aF c g d n).2.1 x).mpr fun M=>(s1_y _).mp (a (N:=s1_C N₀ M) inf_le_right (j ⟨s1_C N₀
  M,rfl⟩ (a inf_le_left) b)),
  s1_v fun u=>let⟨x,e⟩:=s1_aq N u;⟨s1_P x,congrArg _ e⟩⟩⟩
private theorem s1_aH {k : ℕ} (q : Q) :(single q (1:ZMod p)-1)^(p^k-1)=∑i∈range (p^k),single (q^i)
 1:=by
 have:Fact (1<p):=⟨hp.1.one_lt⟩;let _:Field (ZMod p):= .ofIsUnitOrEqZero s1_2
 simpa[map_pow,map_sub,single_pow]using congrArg (Polynomial.aeval (single q (1:ZMod p)))
  (mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero (1:ZMod p))<|
   show(.X-1:Polynomial (ZMod p))*(.X-1)^(p^k-1)=(.X-1)*∑i∈range (p^k), .X^i by
    simp[←pow_succ',Nat.sub_add_cancel (Nat.one_le_pow k p hp.1.pos),sub_pow_char_pow,mul_geom_sum])
private theorem s1_aI {k : ℕ} {q : Q} (h : q ^ p ^ k = 1) :(single q (1:ZMod p)-1)^p^k=0:=by
 simpa[map_pow,map_sub,single_pow,h,←one_def]using congrArg (Polynomial.aeval (single q (1:ZMod p)))
  (sub_pow_char_pow (.X:Polynomial (ZMod p)) 1 k)
private theorem s1_aX {k : ℕ} (b : k ≠ 0) (a : Nat.card Q = p ^ k) :∃z:Q,orderOf z=p:=by
 have:=Nat.finite_of_card_ne_zero (a▸pow_ne_zero k hp.1.ne_zero);cases nonempty_fintype Q;exact
  exists_prime_orderOf_dvd_card p (by rw[Fintype.card_eq_nat_card,a];exact dvd_pow_self p b)
private theorem s1_aM {k : ℕ} (Q : Type) [Group Q] (a : Nat.card Q = p ^ (k + 1)) :∃z∈
 Subgroup.center Q,orderOf z=p∧(Subgroup.zpowers z).Normal∧Nat.card (Q⧸Subgroup.zpowers z)=p^k:=by
 have:=Nat.finite_of_card_ne_zero (a▸pow_ne_zero _ hp.1.ne_zero);have:=
  Finite.one_lt_card_iff_nontrivial.mp (a▸one_lt_pow₀ hp.1.one_lt k.succ_ne_zero);have:=(
  IsPGroup.of_card a).center_nontrivial;obtain⟨j,_,b⟩:=(Nat.dvd_prime_pow hp.1).mp (a▸
  Subgroup.card_subgroup_dvd_card _);obtain⟨⟨z,c⟩,f⟩:=s1_aX (fun e=>not_subsingleton
  (Subgroup.center Q) (Finite.card_le_one_iff_subsingleton.mp (by rw[b,e,pow_zero]))) b;have
  d:orderOf z=p:=by simpa using f
 have m:=Subgroup.card_mul_index (.zpowers z);rw[Nat.card_zpowers,d,a,pow_succ']at m
 exact⟨z,c,d,⟨fun _ ⟨t,h⟩ g=>⟨t,by
  rw[←h,(Commute.zpow_right (Subgroup.mem_center_iff.mp c g) t).eq,mul_inv_cancel_right]⟩⟩,
  Nat.eq_of_mul_eq_mul_left hp.1.pos m⟩
private theorem s1_a4 (l : s1_e p G) (V : ¬s1_d G) (m : ℕ) :∃N:OpenNormalSubgroup G,m<s1_c p (G⧸N.1)
 2:=by
 classical
 let A:=finiteAugSubmodule p;by_contra a;have:=l.2.1;have:=l.2.2.1
 have O (Q:Type) [Group Q] [Finite Q] (D:IsPGroup p Q) (T:s1_c p Q 2≤m):
  ∃s:Fin m→Q,Subgroup.closure (Set.range s)=⊤:=by
  have:Fact (1<p):=⟨hp.1.one_lt⟩;let _:Field (ZMod p):= .ofIsUnitOrEqZero s1_2;have:=(s1_m (p:=p)
   Q).1;have:=s1_l (A Q 2);let f (q:Q):=(A Q 2).mkQ (single q 1-1);obtain⟨b,J,sp,Z⟩:=
   exists_linearIndependent (ZMod p) (Set.range f);cases nonempty_fintype b;have K:Fintype.card
   b≤m:=((Cardinal.toNat_natCast _).symm.trans_le (Cardinal.toNat_le_toNat ((Cardinal.mk_fintype
   b).symm.trans_le Z.cardinal_le_rank) (s1_j (p:=p) _).1)).trans T;choose g S using fun x:b=>J x.2;
   let w:=(Fintype.equivFin b).symm;let s (i:Fin m):=if h:i.1<Fintype.card b then g (w ⟨i.1,h⟩)else
   1;refine⟨s,by_contra fun ne=> ?_⟩
  obtain⟨M,P,o⟩:=Finite.exists_le_maximal (p:=(· ≠⊤)) ne;have:=D.isNilpotent;have:M.Normal:=
   Subgroup.normalizer_eq_top_iff.mp<|by_contra fun h=>(Group.normalizerCondition_of_isNilpotent M
   (lt_top_iff_ne_top.mpr o.1)).ne (o.eq_of_le h Subgroup.le_normalizer);obtain⟨k,F⟩:=
   IsPGroup.iff_card.mp (D.to_quotient M);obtain⟨c,E⟩:=s1_aX (fun e=>o.1 (Subgroup.index_eq_one.mp
   (by simp[Subgroup.index,F,e]))) F
  have I:Nat.card (Q⧸M)=p:=by
   have:(Subgroup.zpowers c).comap (mk' M)=⊤:=by_contra fun h=>by
    obtain⟨r,rfl⟩:=mk_surjective c;have:r∈M:=o.eq_of_le h (fun y d=>⟨0,by
     simp[(eq_one_iff y).mpr d]⟩)▸show r∈(Subgroup.zpowers _).comap _ from⟨1,zpow_one _⟩;exact
      hp.1.ne_one (E.symm.trans (((eq_one_iff r).mpr this).symm▸orderOf_one))
   rw[←Subgroup.card_top (G:=Q⧸M),←show Subgroup.zpowers c=⊤ from top_unique (s1_v fun x _=>
    show x∈(Subgroup.zpowers c).comap (mk' M) by simp[this]),Nat.card_zpowers,E]
  have:=isCyclic_of_prime_card I;have:=isCyclic_of_prime_card (s1_D p);let
   e:=mulEquivOfCyclicCardEq (I.trans (s1_D p).symm);let L:=s1_7 (k:=p) (toAdd∘e.toMonoidHom.comp
   (mk' M))
  have Y x {v} (C:s1_f p Q v=0):L ((single x 1-1)*v)=0:=by
   rw[sub_one_mul,map_sub,show L (single x 1*v)=L v+s1_f p Q v•L (single x 1)from s1_q (f:=L.comp
    (.mulLeft _ (single x 1))) (g:=L+(LinearMap.id.smulRight (L (single x 1))).comp (s1_s p Q)) (by
    simp[L,s1_A,s1_s,s1_f,s1_r,single_mul_single,add_comm]) v,C];simp
  let n:=liftQ (A Q 2) L fun z H=>show L z=0 from Submodule.mul_induction_on
   (by
    change z∈finiteAugIdeal p Q^2 at H;rwa[Submodule.pow_succ,Submodule.pow_one]at H:z∈
     finiteAugIdeal p Q*finiteAugIdeal p Q)
   (fun u X v C=>span_induction (hx:=s1_U X) (fun _ ⟨x,r⟩=>r▸Y x C)
    (by simp) (fun _ _ _ _ x y=>by simp[add_mul,x,y]) fun _ _ _ x=>by simp[x])
   fun _ _ x y=>by rw[map_add,x,y,add_zero]
  obtain⟨q,W⟩:=mk_surjective (e.symm (ofAdd 1))
  exact one_ne_zero ((show n (f q)=1 by simp[n,f,L,one_def,s1_A,W]).symm.trans<|
   span_induction (hx:=show f q∈span (ZMod p) b from sp.symm▸subset_span ⟨q,rfl⟩) (fun y j=>by
    let i:=w.symm ⟨y,j⟩
    have:g ⟨y,j⟩∈M:=(show s ⟨i.1,i.2.trans_le K⟩=_ by
     simp only[s,dif_pos i.2,Fin.eta];exact congrArg g (w.apply_symm_apply _))▸P
      (Subgroup.subset_closure ⟨_,rfl⟩)
    rw[show y=f (g ⟨y,j⟩)from(S ⟨y,j⟩).symm];simp[n,f,L,one_def,s1_A,(eq_one_iff _).mpr this])
    (map_zero n) (fun _ _ _ _ x y=>by simp[x,y]) fun _ _ _ x=>by simp[x])
 obtain⟨s,B⟩:=s1_aV (fun N:OpenNormalSubgroup G=>{s:Fin m→G | Subgroup.closure (Set.range (mk'
  N.1∘s))=⊤})
  (fun N=>by
   have:DiscreteTopology (G⧸N.1):=discreteTopology_iff_isOpen_singleton_one.mpr
    (by
     convert isOpenMap_coe _ N.2.2;exact Set.ext (s1_v fun x=>⟨fun h=>⟨1,N.1.one_mem,h.symm⟩,fun⟨y,
      m,r⟩=>r▸(eq_one_iff y).mpr m⟩))
   exact(isClosed_discrete {t:Fin m→G⧸N.1 | Subgroup.closure (Set.range t)=⊤}).preimage
    (continuous_pi fun i=>continuous_quot_mk.comp (continuous_apply i)))
  (fun{N M} h s (B:Subgroup.closure _=⊤)=>top_unique<|s1_v fun x _=>by
   have q:openNormalTransition N M h x∈(Subgroup.closure (Set.range (mk' N.1∘s))).map _:=⟨x,B▸
    trivial,rfl⟩
   rwa[MonoidHom.map_closure,←Set.range_comp]at q)
  fun N=>by
   have:=(s1_p l N).1;obtain⟨t,ht⟩:=O _ (s1_p l N).2 (not_lt.mp fun h=>a ⟨N,h⟩);choose s e using
    fun i=>mk_surjective (t i);exact⟨s,show Subgroup.closure _=⊤ by
    rwa[show mk' N.1∘s=t from funext e]⟩
 refine V ⟨univ.image s,Set.eq_univ_of_forall fun x=>mem_closure_iff.mpr fun U R hx=> ?_⟩
 obtain⟨N,nn,no,ns⟩:=l.2.2.2.2.1 _ (R.preimage (continuous_const.mul continuous_id)) (by
  simpa using hx)
 obtain⟨y,j,e⟩:mk' N x∈(Subgroup.closure (Set.range s)).map (mk' N):=by
  rw[MonoidHom.map_closure,←Set.range_comp];exact(B ⟨N,nn,no⟩:Subgroup.closure _=⊤)▸trivial
 exact⟨y,by simpa using ns (QuotientGroup.eq.mp e.symm),by simpa using j⟩
private theorem s1_Q [Finite Q] (S : Subgroup Q) [hS : S.Normal] :(∀n,s1_c p Q n≤S.index*s1_c p S
 n)∧(∀k n,finiteAugIdeal p (Q⧸S)^k=⊥→S.index*s1_c p S n≤s1_c p Q (k*n))∧(∀a b,finiteAugIdeal p S^a=
 ⊥→finiteAugIdeal p (Q⧸S)^b=⊥→finiteAugIdeal p Q^(b*a)=⊥)∧(∀z∈Subgroup.center Q,orderOf z=p→S=
 .zpowers z→∀m,finiteAugIdeal p (Q⧸S)^m≠⊥→finiteAugIdeal p Q^(m+(p-1))≠⊥)∧(∀n,s1_c p Q n≤∑s∈range
 n,s1_h p S s*s1_c p (Q⧸S) (n-s)):=by
 let B:=finiteAugSubmodule p;let D:=finiteAugIdeal p;classical
 cases nonempty_fintype Q;cases nonempty_fintype S;cases nonempty_fintype (Q⧸S);have:=(s1_m (p:=p)
  Q).1;have:=(s1_m (p:=p) S).1;have:=(s1_m (p:=p) (Q⧸S)).1;have:=s1_I p Q;have:=s1_I p S;let
  o:=s1_g p S.subtype;let G:=s1_g p (mk' S);choose g W using mk_surjective (s:=S);have Z (q:Q):q*(g
  q)⁻¹∈S:=(eq_one_iff _).mp (by simp[W]);let A (c:Q⧸S):=s1_7 (k:=p) fun q:Q=>if mk' S q=c then
  single (⟨q*(g q)⁻¹,Z q⟩:S) (1:ZMod p)else 0
 have X u (c d:Q⧸S):A d (o u*single (g c) 1)=if c=d then u else 0:=
  (s1_q (f:=(A d).comp ((LinearMap.mulRight _ (single (g c) 1)).comp o.toLinearMap))
   (g:=if c=d then .id else 0) (fun a=>by
    simp only[LinearMap.comp_apply,LinearMap.mulRight_apply,AlgHom.toLinearMap_apply,o,s1_g,
     mapDomainAlgHom_apply,mapDomain_single,single_mul_single,one_mul,A,s1_A,one_smul];change(if
     mk' S (a.1*g c)=d then single (⟨a.1*g c*(g ↑(a.1*g c))⁻¹,Z _⟩:S) 1 else 0)=_
    have e:mk' S (a.1*g c)=c:=by simp[W,(eq_one_iff _).mpr a.2]
    have e':(↑(a.1*g c):Q⧸S)=c:=e
    rcases eq_or_ne c d with rfl | h
    · rw[if_pos e,if_pos rfl];simp[e']
    · rw[if_neg (e.symm▸h),if_neg h];rfl) u).trans (by split_ifs<;>rfl)
 let H (f:Q⧸S→MonoidAlgebra (ZMod p) S):=∑c,o (f c)*single (g c) 1;have P f d:A d (H f)=f d:=by
  simp[H,map_sum,X]
 have Φψ x:H (A · x)=x:=s1_q (f:=⟨⟨fun x=>H (A · x),
  fun _ _=>by simp[H,add_mul,sum_add_distrib]⟩,fun _ _=>by simp[H,smul_sum]⟩)
  (g:= .id) (fun q=>by
   change∑c,o (A c (single q 1))*single (g c) 1=single q 1
   rw[sum_eq_single (mk' S q) (fun c _ h=>by
    dsimp only[A];rw[s1_A,one_smul];split_ifs with e;exacts [(h e.symm).elim,by
     rw[map_zero,zero_mul]]) (by simp)]
   simp[A,s1_A,o,s1_g,single_mul_single]) x
 let J s:Submodule (ZMod p) (MonoidAlgebra (ZMod p) Q):=⨅c,(B S s).comap (A c);have C {s x}:x∈J
  s↔∀c,A c x∈D S^s:=mem_iInf _
 have tm s u q (h:u∈D S^s):o u*single q 1∈J s:=C.mpr fun d=>by
  rw[show o u*single q 1=o (u*single ⟨q*(g q)⁻¹,Z q⟩ 1)*single (g q) 1 by
   simp[o,s1_g,map_mul,mul_assoc,single_mul_single],X]
  split_ifs<;>[exact s1_Z h _;exact zero_mem _]
 let U (q:Q):S→*S:=⟨⟨fun a=>⟨q*a.1*q⁻¹,hS.conj_mem _ a.2 q⟩,by ext;simp⟩,
  fun _ _=>by ext;simp[mul_assoc]⟩
 have jm s t {x y} (I:x∈J s) (N:y∈J t):x*y∈J (s+t):=by
  rw[←Φψ x,←Φψ y];simp_rw[H,sum_mul,mul_sum];refine sum_mem fun c _=>sum_mem fun d _=> ?_
  have hc v:single (g c) (1:ZMod p)*o v=o (s1_g p (U (g c)) v)*single (g c) 1:=s1_q (f:=(
   LinearMap.mulLeft _ _).comp o.toLinearMap)
    (g:=(LinearMap.mulRight _ _).comp (o.comp (s1_g p (U (g c)))).toLinearMap)
    (fun _=>by simp[o,U,s1_g,single_mul_single,mul_assoc]) v
  rw[mul_assoc (o _),←mul_assoc (single _ 1),hc,mul_assoc,single_mul_single,one_mul,←mul_assoc,
   ←map_mul];exact tm _ _ _ (s1_E (D S) s t▸mul_mem_mul (C.mp I c) (s1_x _ (C.mp N d)))
 have jI s:J s≤B Q s:=fun x h=>Φψ x▸sum_mem fun c _=>s1_Z (s1_x S.subtype (C.mp h c)) _
 have Y x:G x=0↔x∈J 1:=by
  have:G x=∑c,single c (s1_f p S (A c x)):=by
   conv_lhs=>rw[←Φψ x]
   refine(map_sum G _ _).trans (sum_congr rfl fun c _=> ?_)
   rw[map_mul,show G (o (A c x))=single 1 (s1_f p S (A c x))from s1_q (f:=(G.comp o).toLinearMap)
    (g:=(lsingle 1).comp (s1_s p S)) (fun a=>by
    simp[G,o,s1_g,s1_s,s1_f,s1_r,(eq_one_iff a.1).mpr a.2]) (A c x)];simp[G,s1_g,single_mul_single,
     W]
  rw[this,C];simp_rw[Submodule.pow_one];exact⟨fun h c=>show s1_f p S (A c x)=0 by
   simpa[coeff_sum,coeff_single,Finsupp.single_apply]using congrArg (·.coeff c) h,
   fun h=>sum_eq_zero fun c _=>by simp[show s1_f p S (A c x)=0 from h c]⟩
 have ik k (hk:D (Q⧸S)^k=⊥) n:B Q (k*n)≤J n:=Nat.rec
  (fun _ _=>C.mpr fun _=>(s1_o (D S)).symm▸trivial)
  (fun n K z O=>by
   have m:z∈D Q^(k*n)*D Q^k:=s1_E (D Q) (k*n) k▸O
   exact Submodule.mul_induction_on m (fun _ a _ b=>jm n 1 (K a) ((Y _).mp ((mem_bot _).mp (hk▸s1_x
    (mk' S) b)))) fun _ _ u v=>add_mem u v) n
 have jc s:finrank (ZMod p) (MonoidAlgebra (ZMod p) Q⧸J s)=S.index*s1_c p S s:=by
  have:=s1_l (J s);have:=s1_l (B S s);let F:=LinearMap.pi fun c=>(B S s).mkQ.comp (A c)
  let e:=(quotEquivOfEq (J s) (LinearMap.ker F) (by ext;simp[F,C,funext_iff];rfl)
   ).trans (F.quotKerEquivOfSurjective fun f=>⟨H fun c=>(s1_F (B S s) (f c)).choose,funext fun
    c=>by simpa[F,P]using(s1_F (B S s) (f c)).choose_spec⟩)
  exact s1_L (p:=p) (by
   rw[Nat.card_congr e.toEquiv,Nat.card_pi,prod_const,(s1_j (p:=p) _).2.1,
   ←pow_mul,mul_comm,card_univ,Fintype.card_eq_nat_card];rfl)
 refine⟨fun n=>by
  have:=s1_l (J n);exact jc n▸s1_M _ (factor_surjective (jI n)),
  fun k n h=>by have:=s1_l (B Q (k*n));exact jc n▸s1_M _ (factor_surjective (ik k h n)),
  fun a b u v=>eq_bot_iff.mpr fun x h=>Φψ x▸sum_eq_zero fun c _=>by
   simp[(mem_bot _).mp (u▸C.mp (ik b v a h) c)],
  fun z O ho M m hm hb=>hm<|eq_bot_iff.mpr fun y N=>by
   obtain⟨x,I,rfl⟩:=s1_ax (f:=mk' S) mk_surjective N;refine(Y x).mpr (C.mpr fun c=> ?_)
   rw[Submodule.pow_one];change s1_f p S _=0
   let a:S:=⟨z,M▸Subgroup.mem_zpowers z⟩
   have ap:a^p=1:=Subtype.ext (by simp[a,←ho,pow_orderOf_eq_one])
   let w:MonoidAlgebra (ZMod p) S:=∑i∈range p,single (a^i) 1
   have iw:o w=(single z 1-1)^(p-1):=(by simpa[w,o,s1_g,map_sum]using(s1_aH (p:=p) (k:=1) z).symm)
   have aw:single a 1*w=w:=sub_eq_zero.mp<|by
    have h:=s1_aI (p:=p) (k:=1) (q:=a) (by simpa using ap)
    have e:(single a (1:ZMod p)-1)^(p-1)=w:=by simpa[w]using s1_aH (p:=p) (k:=1) a
    rw[←sub_one_mul,←e,←pow_succ',Nat.sub_add_cancel hp.1.pos];simpa using h
   have pw (j:ℤ):single (a^j) 1*w=w:=Int.induction_on j (by simp[←one_def])
    (fun i K=>by rw[zpow_add_one,←one_mul (1:ZMod p),←single_mul_single,mul_assoc,aw,K])
    fun i K=>by
     conv_lhs=>rw[←aw,←mul_assoc,single_mul_single,one_mul,←zpow_add_one,sub_add_cancel,K]
   have wm u:u*w=s1_f p S u•w:=s1_q (f:= .mulRight _ w)
    (g:=(LinearMap.id.smulRight w).comp (s1_s p S)) (fun⟨_,t⟩=>by
     obtain⟨j,rfl⟩:=M▸t;change single (⟨z^j,t⟩:S) 1*w=_
     rw[show(⟨z^j,t⟩:S)=a^j from Subtype.ext rfl,pw];simp[s1_s,s1_f,s1_r]) u
   have cw q:single q 1*o w=o w*single q 1:=by
    rw[iw];exact((Commute.sub_right (show single q (1:ZMod p)*single z 1=single z 1*single q 1 by
     simp[single_mul_single,(Subgroup.mem_center_iff.mp O q).symm]) (.one_right _)).pow_right _).eq
   have t:∑d,o (A d x*w)*single (g d) 1=0:=by
    have xv:H (A · x)*o w=0:=(Φψ x).symm▸iw.symm▸(mem_bot _).mp
     (hb▸(s1_E (D Q) m (p-1)).symm▸mul_mem_mul I (Ideal.pow_mem_pow (s1_z z) _))
    simpa only[H,sum_mul,map_mul,mul_assoc,cw]using xv
   have h0:A c x*w=0:=by simpa[←map_mul,map_sum,X]using congrArg (A c) t
   have w1:w.coeff 1=1:=by
    dsimp only[w];simp only[coeff_sum,coeff_single,Finsupp.finsetSum_apply]
    rw[sum_eq_single 0 (fun i l ne=>Finsupp.single_eq_of_ne fun e:(1:S)=a^i=>ne<|
     Nat.eq_zero_of_dvd_of_lt (ho▸orderOf_dvd_of_pow_eq_one (congrArg Subtype.val e.symm))
      (mem_range.mp l)) (by simp[hp.1.pos])];simp
   simpa[wm,w1]using congrArg (·.coeff 1) h0,
  fun n=> ?_⟩
 let E s:=J s⊔B Q n;suffices∀k,k≤n→finrank (ZMod p) (MonoidAlgebra (ZMod p) Q⧸E k)≤
  ∑s∈range k,s1_h p S s*s1_c p (Q⧸S) (n-s) by
  exact(quotEquivOfEq _ _ (sup_eq_right.mpr (jI n))).finrank_eq.symm.trans_le (this n le_rfl)
 intro k;induction k with
 | zero=>intro _;have:Subsingleton (_⧸E 0):=Submodule.Quotient.subsingleton_iff.mpr (top_unique fun
    _ _=>
  mem_sup_left (C.mpr fun _=>show _∈D S^0 from(s1_o (D S)).symm▸trivial));rw[s1_L (p:=p) (V:=_⧸E 0)
   (d:=0) (by simp),sum_range_zero]
 | succ s K=>
  intro hs;have:=s1_l (E s);have:=s1_l (B S (s+1));have:=s1_l (B (Q⧸S) (n-s));have:=(s1_af (show B
   S (s+1)≤B S s from s1_k s.le_succ)).1;obtain⟨R⟩:=(s1_j (p:=p) (B S s⧸(B S (s+1)).comap (B S
   s).subtype)).2.2;obtain⟨T⟩:=(s1_j (p:=p) (_⧸B (Q⧸S) (n-s))).2.2;choose u hu using fun i=>s1_F _
   (R i)
  choose v hv using fun j=>show∃x,s1_P (G x)=T j from
   let⟨y,a⟩:=s1_F _ (T j);let⟨x,b⟩:=s1_ay (k:=p) (f:=mk' S) mk_surjective y;⟨x,b.symm▸a⟩
  rw[sum_range_succ];refine((s1_aD (sup_le_sup_right (fun _ a=>C.mpr fun c=>s1_k s.le_succ (C.mp a
   c)) _:E (s+1)≤E s) (fun r:Fin (s1_h p S s)×Fin (s1_c p (Q⧸S) (n-s))=>o (u r.1).1*v r.2) fun _
   N=> ?_ ).2.trans (add_le_add (K (Nat.le_of_succ_le hs)) (by simp)))
  rcases mem_sup.mp N with⟨x,I,z,O,rfl⟩
  let y i:=∑c,R.repr (s1_P ⟨A c x,C.mp I c⟩) i•single (g c) (1:ZMod p);let L i j:=T.repr (s1_P (G
   (y i))) j
  have d1:x- ∑i,o (u i).1*y i∈J (s+1):=by
   rw[show x- ∑i,o (u i).1*y i=H (A · x)- ∑i,o (u i).1*y i by rw[Φψ]];simp_rw[H,y,mul_sum,
    mul_smul_comm,←smul_mul_assoc];rw[sum_comm,←sum_sub_distrib];refine sum_mem fun c _=>
    ?_;simp_rw[←sum_mul,←map_smul,←map_sum,←sub_mul,←map_sub]
   exact tm _ _ _ (by
    have q:=(s1_y (x:=⟨A c x,C.mp I c⟩- ∑i,R.repr (s1_P ⟨A c x,C.mp I c⟩) i•u i) ((B S (s+1)).comap
     (B S s).subtype)).mp<|by
     rw[←mkQ_apply,map_sub,map_sum];exact sub_eq_zero.mpr ((sum_congr rfl fun i _=>(map_smul _ _
      _).trans (congrArg _ (hu i))).trans (R.sum_repr _)).symm
    change(⟨A c x,_⟩- ∑i,_:B S s).1∈D S^(s+1)at q;simpa only[Submodule.coe_sub,
     AddSubmonoidClass.coe_finsetSum,SetLike.val_smul]using q)
  have d2 i:o (u i).1*(y i- ∑j,L i j•v j)∈E (s+1):=by
   set r:=y i- ∑j,L i j•v j
   obtain⟨t,ht,et⟩:=s1_ax (f:=mk' S) mk_surjective ((s1_y (x:=G r) (B (Q⧸S) (n-s))).mp<|by
    dsimp only[r];rw[←mkQ_apply,map_sub G,map_sub];refine sub_eq_zero.mpr ?_
    rw[map_sum G (fun j=>L i j•v j) univ,map_sum (mkQ _) _ univ]
    exact(T.sum_repr _).symm.trans (sum_congr rfl fun j _=>by
     rw[map_smul G,map_smul];exact congrArg (L i j• ·) (hv j).symm))
   rw[show o (u i).1*r=o (u i).1*t+o (u i).1*(r-t) by simp[mul_sub]]
   exact add_mem (mem_sup_right<|show _∈D Q^n by
    rw[←Nat.add_sub_of_le (Nat.le_of_succ_le hs),s1_E];exact mul_mem_mul (s1_x S.subtype (u i).2)
     ht)
    (mem_sup_left<|jm s 1 (by simpa[←one_def]using tm s _ 1 (u i).2)
     ((Y _).mp (by rw[map_sub];exact sub_eq_zero.mpr et.symm)))
  suffices mkQ _ (x+z)=∑r:Fin _×Fin _,L r.1 r.2•mkQ _ (o (u r.1).1*v r.2)from this▸sum_mem fun r
   _=>smul_mem _ _ (subset_span ⟨r,rfl⟩)
  simp_rw[←map_smul,←map_sum,Fintype.sum_prod_type]
  refine sub_eq_zero.mp<|by
   rw[←map_sub,mkQ_apply,s1_y,show x+z- ∑i,∑j,L i j•(o (u i).1*v j)=z+(x- ∑i,o (u i).1*y i)+
     ∑i,o (u i).1*(y i- ∑j,L i j•v j) by
     simp_rw[mul_sub,sum_sub_distrib,mul_sum,mul_smul_comm];rw[add_assoc,sub_add_sub_cancel,
      ←add_sub_assoc,add_comm z]]
   exact add_mem (add_mem (mem_sup_right O) (mem_sup_left d1)) (sum_mem fun i _=>d2 i)
private theorem s1_ab :∀k (Q:Type) [Group Q],Nat.card Q=p^k→finiteAugIdeal p Q^p^k=⊥
 | 0,Q,_,c=>by
  have:=Nat.finite_of_card_ne_zero (by simp[c]:Nat.card Q≠0);have:=
   Finite.card_le_one_iff_subsingleton.mp (by simp[c]:Nat.card Q≤1)
  exact(Submodule.pow_one _).trans<|eq_bot_iff.mpr fun _ h=>span_induction (hx:=s1_U h)
   (p:=fun y _=>y=0) (fun _ h=>by rcases h with⟨q,rfl⟩;simp[Subsingleton.elim q 1,one_def]) rfl
   (fun _ _ _ _ u v=>by rw[u,v,add_zero]) fun _ _ _ u=>by rw[u,smul_zero]
 | k+1,Q,_,c=>by
  have:=Nat.finite_of_card_ne_zero (c▸pow_ne_zero _ hp.1.ne_zero);obtain⟨z,_,o,_,d⟩:=s1_aM Q c;let
   a:Subgroup.zpowers z:=⟨z,1,zpow_one z⟩;rw[pow_succ];refine(s1_Q (.zpowers z)).2.2.1 p (p^k)
   (eq_bot_iff.mpr fun x hx=> ?_) (s1_ab k _ d)
  obtain⟨b,rfl⟩:=(s1_aw (fun _:Fin 1=>a) (top_unique fun⟨_,m,h⟩ _=>(show(⟨_,m,h⟩:Subgroup.zpowers
   z)=a^m from Subtype.ext h.symm)▸zpow_mem (Subgroup.subset_closure (Set.mem_range_self 0)) m) p
   x).mp hx;simp[pow_one p▸s1_aI (p:=p) (k:=1) (q:=a) (Subtype.ext (by
   simp[a,←o,pow_orderOf_eq_one]))]
private theorem s1_H {k : ℕ} (Q : Type) [Group Q] [Finite Q] (b : Nat.card Q = p ^ k) :1≤s1_n p
 Q∧s1_n p Q≤Nat.card Q∧finiteAugIdeal p Q^s1_n p Q=⊥∧(∀s,1≤s→finiteAugIdeal p Q^s=⊥→s1_n p Q≤s)∧(∀n,
 s1_n p Q≤n→s1_c p Q n=Nat.card Q):=by
 have m:p^k∈{s | 1≤s∧finiteAugIdeal p Q^s=⊥}:=⟨Nat.one_le_pow k p hp.1.pos,s1_ab k Q b⟩;obtain⟨c,a⟩
  :=Nat.sInf_mem ⟨_,m⟩;exact⟨c,b▸Nat.sInf_le m,a,fun _ u v=>Nat.sInf_le ⟨u,v⟩,fun _ h=>(
  quotEquivOfEqBot (finiteAugSubmodule p Q _) (eq_bot_iff.mpr ((s1_k h).trans
  a.le))).finrank_eq.trans (s1_m Q).2⟩
private theorem s1_aT (k : ℕ) (Q : Type) [Group Q] (a : Nat.card Q = p ^ k) :1+k*(p-1)≤s1_n p Q:=by
 have ne:∀k (Q:Type) [Group Q],Nat.card Q=p^k→finiteAugIdeal p Q^(k*(p-1))≠⊥:=Nat.rec
  (fun Q _ _ e=>one_ne_zero ((mem_bot (ZMod p)).mp (e▸show(1:MonoidAlgebra (ZMod p) Q)∈
   finiteAugIdeal p Q^(0*(p-1)) by simp[s1_o])))
  fun k g Q _ c=>by
   have:=Nat.finite_of_card_ne_zero (c▸pow_ne_zero _ hp.1.ne_zero);obtain⟨z,f,d,_,b⟩:=s1_aM (p:=p)
    Q c;simpa[Nat.succ_mul]using(s1_Q (p:=p) (.zpowers z)).2.2.2.1 z f d rfl _ (g _ b)
 have:=Nat.finite_of_card_ne_zero (a▸pow_ne_zero _ hp.1.ne_zero);exact not_lt.mp fun h=>ne k Q a
  (eq_bot_iff.mpr ((s1_k (by omega)).trans (s1_H Q a).2.2.1.le))
private noncomputable def s1_i {r : ℕ} {A B : Type} [Group A] [Group B] (a : MonoidAlgebra (ZMod r)
 A →ₗ[ZMod r] ZMod r) :MonoidAlgebra (ZMod r) (A×B)→ₗ[ZMod r] MonoidAlgebra (ZMod r) B:=s1_7 fun
 q=>a (single q.1 1)•single q.2 1
private theorem s1_aa0 {r : ℕ} {A B : Type} [Group A] [Group B]
    (d : MonoidAlgebra (ZMod r) A →ₗ[ZMod r] ZMod r) (a : A) (b : B)
    (y : MonoidAlgebra (ZMod r) (A × B)) :
    s1_i d (y * (single (a, b) 1 - 1)) =
      s1_i (d.comp (LinearMap.mulRight (ZMod r) (single a 1 - 1))) y * single b 1 +
        s1_i d y * (single b 1 - 1) := by
  let i := d.comp (LinearMap.mulRight (ZMod r) (single a 1 - 1))
  change s1_i d (y * (single (a, b) 1 - 1)) = s1_i i y * single b 1 + s1_i d y * (single b 1 - 1)
  refine MonoidAlgebra.induction_linear y
    (by rw [zero_mul, map_zero, map_zero, zero_mul, zero_mul, zero_add])
    (fun _ _ hu hv => by
      rw [add_mul, map_add, hu, hv, map_add, add_mul, map_add, add_mul, add_add_add_comm])
    (fun q c => ?_)
  rw [mul_sub, mul_one, map_sub, single_mul_single, mul_one]
  dsimp only [s1_i]
  rw [s1_A, s1_A, s1_A, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, mul_sub, mul_one,
    smul_mul_assoc, single_mul_single, one_mul, ← smul_sub, ← smul_add]
  refine congrArg (c • ·) ?_
  rw [← add_sub_assoc, ← add_smul]
  refine congrArg (· - d (single q.1 1) • single q.2 1) (congrArg (· • single (q.2 * b) 1) ?_)
  change d (single (q.1 * a) 1) = d (single q.1 1 * (single a 1 - 1)) + d (single q.1 1)
  rw [mul_sub, mul_one, map_sub, sub_add_cancel, single_mul_single, one_mul]
private theorem s1_aa {r : ℕ} {A B : Type} [Group A] [Group B] :∀k s (d:MonoidAlgebra (ZMod r) A→ₗ[
 ZMod r] ZMod r),(∀u∈finiteAugIdeal r A^(s+1),d u=0)→∀x∈finiteAugIdeal r (A×B)^k,s1_i d
 x∈finiteAugIdeal r B^(k-s)
 | 0,_,_,_,_,_=>by simp[s1_o]
 | k+1,s,d,hφ,_,hx=>by
  have:=s1_I r B;rw[Submodule.pow_succ]at hx
  refine Submodule.mul_induction_on hx (fun y j w l=>span_induction (hx:=s1_U l)
   (fun _ h=> ?_) (by simp) (fun _ _ _ _ u v=>by rw[mul_add,map_add];exact add_mem u v)
   fun c _ _ u=>by rw[mul_smul_comm,map_smul];exact(finiteAugSubmodule r B _).smul_mem c u)
   fun _ _ u v=>by rw[map_add];exact add_mem u v
  rcases h with⟨⟨a,b⟩,rfl⟩;let i:=d.comp (LinearMap.mulRight (ZMod r) (single a 1-1))
  rw[s1_aa0 d a b y];refine add_mem ?_ (s1_k (by omega) ((Submodule.pow_succ
   (finiteAugIdeal r B)).symm▸mul_mem_mul (s1_aa k s d hφ y j) (s1_z b)))
  cases s with
  | zero=>rw[s1_q (f:=s1_i (B:=B) i) (g:=0) (fun q=>by simp[s1_i,s1_A,i,
                                                       hφ _ ((Submodule.pow_one (finiteAugIdeal r
                                                        A)).symm▸Ideal.mul_mem_left _ _ (s1_z a))])
                                                        y];simp
  | succ s=>exact k.succ_sub_succ_eq_sub s▸s1_Z (s1_aa k s i (fun _ m=>hφ _
   ((Submodule.pow_succ (finiteAugIdeal r A)).symm▸mul_mem_mul m (s1_z a))) y j) _
private theorem s1_ar (A B : Type) [Group A] [Finite A] [Group B] [Finite B] :(∀n,s1_c p (A×B) n=∑s∈
 range n,s1_h p A s*s1_c p B (n-s))∧(∀n,s1_h p (A×B) n=∑s∈range (n+1),s1_h p A s*s1_h p B (n-s)):=by
 let d:=finiteAugSubmodule p;let I:=finiteAugIdeal p
 have z n:s1_c p (A×B) n=∑s∈range n,s1_h p A s*s1_c p B (n-s):=by
  let S:=(MonoidHom.snd A B).ker
  refine le_antisymm (((s1_Q S).2.2.2.2 n).trans_eq (sum_congr rfl fun _ _=>by
   rw[(s1_t (⟨⟨fun a=>⟨(a,1),rfl⟩,(·.1.1),fun _=>rfl,fun⟨⟨_,_⟩,h⟩=>Subtype.ext (Prod.ext rfl (show
    _=(1:B)from h).symm)⟩,fun _ _=>Subtype.ext (Prod.ext rfl (mul_one 1).symm)⟩:A≃*S)).2.1,(s1_t
    (quotientKerEquivOfSurjective (MonoidHom.snd A B) fun b=>⟨(1,b),rfl⟩)).1])) ?_
  have:Fact (1<p):=⟨hp.1.one_lt⟩;let _:Field (ZMod p):= .ofIsUnitOrEqZero s1_2;have:=(s1_m (p:=p)
   A).1;have:=(s1_m (p:=p) B).1;have:=(s1_m (p:=p) (A×B)).1;have:=s1_l (d (A×B) n);have:∀s,Finite
   (_⧸d B s):=fun _=>s1_l _;let D s:=((d A (s+1)).comap (d A s).subtype).mkQ
  have:∀s,Finite (_⧸(d A (s+1)).comap (d A s).subtype):=fun s=>
   have:=s1_l (d A (s+1));(s1_af (show d A (s+1)≤d A s from s1_k s.le_succ)).1
  let k s:=(s1_j (p:=p) (_⧸(d A (s+1)).comap (d A s).subtype)).2.2.some;let H s:=(s1_j (p:=p) (_⧸d
   B (n-s))).2.2.some;choose u K using fun s i=>s1_F _ (k s i);choose v O using fun s j=>s1_F _ (H
   s j);let r:=s1_g p (.inl A B);let y:=s1_g p (.inr A B)
  have N e a b:s1_i e (r a*y b)=e a•b:=
   s1_q (f:=(s1_i e).comp ((LinearMap.mulRight _ (y b)).comp r.toLinearMap))
    (g:=(LinearMap.id.smulRight b).comp e) (fun x=>by
     change s1_i e (r (single x 1)*y b)=e (single x 1)•b;exact
     s1_q (f:=(s1_i e).comp ((LinearMap.mulLeft _ (r (single x 1))).comp y.toLinearMap)) (g:=e
      (single x 1)•LinearMap.id) (fun _=>by simp[s1_i,s1_A,r,y,s1_g,single_mul_single]) b) a
  let G:=Σ s:Fin n,Fin (s1_h p A s.1)×Fin (s1_c p B (n-s.1))
  suffices LinearIndependent (ZMod p) fun w:G=>
   (d (A×B) n).mkQ (r (u w.1.1 w.2.1).1*y (v w.1.1 w.2.2)) by
   have h:=Cardinal.toNat_le_toNat this.cardinal_le_rank (s1_j (p:=p) _).1;simp only[G,
    Cardinal.mk_fintype,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin,
    Cardinal.toNat_natCast]at h;rwa[Fin.sum_univ_eq_sum_range fun x=>s1_h p A x*s1_c p B (n-x)]at h
  refine Fintype.linearIndependent_iff.mpr fun c z=> ?_
  have P:∑w:G,c w•(r (u w.1.1 w.2.1).1*y (v w.1.1 w.2.2))∈I (A×B)^n:=
   (s1_y _).mp (by simp_rw[←map_smul,←map_sum]at z;exact z)
  suffices∀m (s:Fin n),s.1=m→∀i j,c ⟨s,i,j⟩=0 from fun⟨s,i,j⟩=>this _ s rfl i j
  intro m;induction m using Nat.strong_induction_on with
  | h m Q=>
   rintro s rfl i j;obtain⟨C,J⟩:=s1_aR (d A s.1);let e:=(((k s.1).coord i).comp (D s.1)).comp ((d A
    s.1).projectionOnto C J);have o x (h:x∈d A s.1):e x=(k s.1).coord i (D s.1 ⟨x,h⟩):=(by
    exact congrArg (((k s.1).coord i).comp (D s.1)) (projectionOnto_apply_left J ⟨x,h⟩));have F x
     (h:x∈I A^(s.1+1)):e x=0:=(by
     rw[o x (s1_k s.1.le_succ h),show D s.1 _=0 from(s1_y _).mpr h,map_zero]);have E:=(s1_y (d B
      (n-s.1))).mpr (s1_aa n s.1 e F _ P);change mkQ _ _=0 at E;rw[map_sum,Fintype.sum_sigma]at E;
      simp_rw[Fintype.sum_prod_type,map_sum,map_smul,N]at E
   rw[sum_eq_single s (fun t _ ne=>sum_eq_zero fun q _=>sum_eq_zero fun R _=>
    (lt_or_gt_of_ne (Fin.val_ne_of_ne ne)).elim (fun l=>by simp[Q _ l t rfl q R])
     fun l=>by simp[F _ (s1_k l (u t.1 q).2)]) (by simp),
    sum_eq_single i (fun q _ ne=>sum_eq_zero fun _ _=>by
     have T:(k s.1).coord i (k s.1 q)=0:=by classical exact(k s.1).repr_self_apply q i▸if_neg ne
     simp[o _ (u s.1 q).2,show D s.1 _=_ from K s.1 q,T]) (by simp)]at E
   have U:(k s.1).coord i (k s.1 i)=1:=by classical exact(k s.1).repr_self_apply i i▸if_pos rfl
   simp only[o _ (u s.1 i).2,show D s.1 _=_ from K s.1 i,U,one_smul]at E;exact
    Fintype.linearIndependent_iff.mp (H s.1).linearIndependent (c ⟨s,i, ·⟩) ((sum_congr rfl fun j
    _=>congrArg (c ⟨s,i,j⟩• ·) (O s.1 j).symm).trans E) j
 refine⟨z,fun n=> ?_⟩
 have M:=s1_S (p:=p) (A×B) n;have L:=s1_S (p:=p) B 0;rw[(s1_W B).1,(s1_W B).2]at L
 rw[z (n+1),sum_range_succ,Nat.add_sub_cancel_left,(s1_W B).2,z n,
  show∑s∈range n,s1_h p A s*s1_c p B (n+1-s)=_+∑s∈range n,s1_h p A s*s1_h p B (n-s) by
   rw[←sum_add_distrib];exact sum_congr rfl fun s l=>by
    rw[Nat.succ_sub (mem_range.mp l).le,s1_S B,mul_add]]at M
 rw[sum_range_succ,Nat.sub_self,show s1_h p B 0=1 by omega];omega
private def s1_az (A : Type) [Group A] (k : ℕ) :(Fin (k+1)→A)≃*A×(Fin k→A):=⟨⟨fun f=>(f
 0,f∘Fin.succ),fun q=>Fin.cons q.1 q.2,fun _=>funext (Fin.cases rfl fun _=>rfl),fun _=>rfl⟩,fun _
 _=>rfl⟩
private theorem s1_aK (k : ℕ) :s1_n p (Multiplicative (ZMod (p^k)))=p^k∧s1_n p (Fin
 k→Multiplicative (ZMod p))=1+k*(p-1):=by
 let n:=finiteAugIdeal p;have:NeZero (p^k):=⟨pow_ne_zero k hp.1.ne_zero⟩;let M r:=Multiplicative
  (ZMod r);obtain⟨A,le,w,_,_⟩:=s1_H (M (p^k)) (s1_D _);refine⟨le_antisymm (le.trans_eq (s1_D _))
  (by_contra fun lt=> ?_), ?_⟩
 · have f:=congrArg (·.coeff 1) ((s1_aH (ofAdd 1:M (p^k))).symm.trans<|
    (mem_bot _).mp (w▸s1_k (by change¬p^k≤s1_n p (M (p^k))at lt;omega) (Ideal.pow_mem_pow (s1_z _)
     (p^k-1))))
   simp only[coeff_sum,coeff_single,coeff_zero,Finsupp.finsetSum_apply]at f
   rw[sum_eq_single 0 (fun i l h=>Finsupp.single_eq_of_ne fun e:(1:M (p^k))=_=>h<|
    Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff i _).mp (by
     simpa[←ofAdd_nsmul]using congrArg toAdd e.symm)) (mem_range.mp l)) (by simp[pow_pos hp.1.pos])]
      at f
   simp at f
 · have m d:Nat.card (Fin d→M p)=p^d:=by
    rw[show Nat.card (_→_)=_ from Nat.card_pi,prod_const,card_fin,s1_D]
   have o d:n (Fin d→M p)^(1+d*(p-1))=⊥:=Nat.rec
    (by simpa using s1_ab 0 _ (m 0)) (fun d z=>((s1_t (s1_az _ d)).2.2.1 _).mpr<|
     eq_bot_iff.mpr fun x y=>MonoidAlgebra.ext_iff.mpr<|Finsupp.ext fun q=>by
      let j {X:Type} (a:X):MonoidAlgebra (ZMod p) X→ₗ[ZMod p] ZMod p:=⟨⟨(·.coeff a),fun _ _=>rfl⟩,
       fun _ _=>rfl⟩
      have t:n (M p)^(p-1+1)=⊥:=(by
       simpa[Nat.sub_add_cancel hp.1.pos]using s1_ab 1 _ ((s1_D p).trans p.pow_one.symm))
      refine(s1_q (f:=j q) (g:=(j q.2).comp (s1_i (j q.1))) (fun c=>by
       change(single c (1:ZMod p)).coeff q=(s1_i (j q.1) (single c 1)).coeff q.2
       rw[s1_i,s1_A,one_smul];change _=((single c.1 (1:ZMod p)).coeff q.1•single c.2 (1:ZMod
        p)).coeff q.2
       simp only[smul_single',mul_one,coeff_single,Finsupp.single_apply];rcases c with⟨a,b⟩;rcases
        q with⟨r,s⟩;by_cases u:a=r<;>by_cases v:b=s<;>simp[u,v]) x
       ).trans (congrArg (·.coeff q.2)<|(mem_bot _).mp<|z▸s1_k (by rw[Nat.succ_mul];omega)
        (s1_aa _ (p-1) (j q.1) (fun _ u=>by simp[j,(mem_bot _).mp (t▸u)]) x y))) d
   exact le_antisymm ((s1_H _ (m k)).2.2.2.1 _ (Nat.le_add_right 1 _) (o k)) (s1_aT k _ (m k))
private theorem s1_G (a : s1_e p G) (b : s1_d G) (n : ℕ) :s1_b p G n=⨆N:OpenNormalSubgroup G,(s1_c
 p (G⧸N.1) n:ENNReal):=by
 obtain⟨N,c⟩:=s1_aE a b n;obtain⟨_,g,d⟩:=s1_R b;have:=(s1_J a g d n).1;exact le_antisymm (by
  have:Finite (_⧸augIdealSubmodule p G n):= ‹_›
  rw[s1_b,augCodim,if_pos (s1_j (p:=p) _).1,(LinearEquiv.ofBijective _ (c N le_rfl)).finrank_eq]
  exact le_iSup (fun M:OpenNormalSubgroup G=>(s1_c p (G⧸M.1) n:ENNReal)) N) (iSup_le fun M=>s1_X M
   n)
private theorem s1_K (a : s1_e p G) (d : ¬s1_d G) {n : ℕ} (h : 2 ≤ n) :
 s1_b p G n=⊤:=by_contra fun ne=>by
 obtain⟨m,c⟩:=ENNReal.exists_nat_gt ne;obtain⟨N,b⟩:=s1_a4 a d m
 have:=(s1_p a N).1;have:=(s1_m (p:=p) (G⧸N.1)).1;have:=s1_l (finiteAugSubmodule p (G⧸N.1) n)
 exact c.not_ge ((Nat.cast_le.mpr (b.le.trans (s1_M _ (factor_surjective (show finiteAugSubmodule p
  _ n≤_ from s1_k h))))).trans (s1_X N n))
private theorem s1_O (a : s1_e p G) (b : ¬s1_d G) :s1_a p G=⊤:=
 top_unique<|le_limsup_of_frequently_le<|frequently_atTop.mpr fun m=>
  ⟨max m 2,le_max_left m 2,by
   rw[show augCodim p G _=⊤ from s1_K a b (le_max_right m 2),
   top_rpow_of_pos (by positivity)]⟩
private theorem s1_ai (a : s1_e p G) (d : s1_d G) (s : ℕ) :s1_b p G (s+1)=s1_b p G s+s1_B p G
 s∧∃N₀:OpenNormalSubgroup G,∀N:OpenNormalSubgroup G,N.1≤N₀.1→(s1_c p (G⧸N.1) s:ENNReal)=s1_b p G
 s∧s1_h p (G⧸N.1) s=s1_B p G s:=by
 obtain⟨_,g,i⟩:=s1_R d;have:Finite (_⧸augIdealSubmodule p G (s+1)):=(s1_J a g i (s+1)).1;
  have:Finite (_⧸augIdealSubmodule p G s):=(s1_J a g i s).1;have b:=(s1_af (show augIdealSubmodule
  p G (s+1)≤augIdealSubmodule p G s from s1_k s.le_succ)).2;have c k [f:Finite
  (CompletedGroupAlgebra p G⧸augIdealSubmodule p G k)]:s1_b p G k=finrank (ZMod p)
  (CompletedGroupAlgebra p G⧸augIdealSubmodule p G k):=if_pos (s1_j (p:=p) _).1;obtain⟨A,u⟩:=s1_aE
  a d s;obtain⟨B,v⟩:=s1_aE a d (s+1);refine⟨by
  rw[c (s+1),c s,←Nat.cast_add];exact congrArg _ b,s1_C A B,fun N h=> ?_⟩
 have:=(s1_p a N).1;have f:=s1_S (p:=p) (G⧸N.1) s;have e:=(LinearEquiv.ofBijective _ (u N (h.trans
  inf_le_left))).finrank_eq;rw[(LinearEquiv.ofBijective _ (v N (h.trans inf_le_right))).finrank_eq,
  e]at b;exact⟨c s▸e▸rfl,Nat.add_left_cancel (f.symm.trans b)⟩
private theorem s1_ae (a : s1_e p G) (b : s1_d G) :∀n,∃N₀:OpenNormalSubgroup
 G,∀N:OpenNormalSubgroup G,N.1≤N₀.1→∀s<n,(s1_c p (G⧸N.1) s:ENNReal)=s1_b p G s∧s1_h p (G⧸N.1)
 s=s1_B p G s
 | 0=>⟨topOpenNormal G,by simp⟩
 | n+1=>let⟨A,u⟩:=s1_ae a b n;let⟨B,v⟩:=(s1_ai a b n).2
  ⟨s1_C A B,fun N h s l=>(Nat.lt_succ_iff_lt_or_eq.mp l).elim (u N (h.trans inf_le_left) s) (· ▸v N
   (h.trans inf_le_right))⟩
private theorem s1_8 {N M : OpenNormalSubgroup G} [Finite (G ⧸ N.1)] (h : N.1 ≤ M.1) (n : ℕ) :s1_c
 p (G⧸M.1) n≤s1_c p (G⧸N.1) n:=s1_aN (f:=openNormalTransition N M h) (s1_v (⟨·,rfl⟩)) n
private theorem s1_u (G : Type) [Group G] [TopologicalSpace G] :1≤s1_a p G:=by
 rw[s1_a,augGrowthRate,←limsup_const (f:=atTop (α:=ℕ)) 1];refine limsup_le_limsup ?_
 filter_upwards[eventually_ge_atTop 1]with n h
 exact(one_rpow _).symm.trans_le (rpow_le_rpow ((s1_w (p:=p) G).2▸s1_ah G h) (by positivity))
private theorem s1_N {a : ℕ → ENNReal} {C R : ENNReal} (d : C ≠ 0) (b : C ≠ ⊤) (f : ∀ᶠ n in atTop,
 a n ≤ C * R ^ n) :limsup (fun n:ℕ=>a n^(1/(n:ℝ))) atTop≤R:=by
 have c:=toReal_pos d b
 have h:Tendsto (fun n:ℕ=>C^(1/(n:ℝ))) atTop (nhds 1):=by
  simpa using(continuous_ofReal.continuousAt.tendsto.comp<|
   Real.continuous_exp.continuousAt.tendsto.comp<|
   tendsto_one_div_atTop_nhds_zero_nat.const_mul (Real.log C.toReal)).congr fun _=>by
    simp[←Real.rpow_def_of_pos c,←ofReal_rpow_of_pos c,ofReal_toReal b]
 have i:Tendsto (fun n:ℕ=>C^(1/(n:ℝ))*R) atTop (nhds R):=
  if e:R=⊤ then by simp[e,mul_top,d,b]else by simpa using ENNReal.Tendsto.mul_const h (.inr e)
 refine i.limsup_eq▸limsup_le_limsup ?_
 filter_upwards[f,eventually_ge_atTop 1]with n l j
 have g:(0:ℝ)<n:=by positivity
 exact(rpow_le_rpow l (by positivity)).trans_eq (by rw[mul_rpow_of_nonneg _ _ (by positivity),
  ←rpow_natCast,←rpow_mul,mul_one_div_cancel g.ne',rpow_one])
private theorem s1_V {S : ENNReal} (b : s1_a p G < S) (d : S ≠ ⊤) :∃C:ENNReal,1≤C∧C≠⊤∧∀n,s1_b p G
 n≤C*S^n:=by
 obtain⟨N,a⟩:=eventually_atTop.mp ((eventually_lt_of_limsup_lt b).and (eventually_ge_atTop 1))
 have le n (h:N≤n):s1_b p G n≤S^n:=by
  have c:(0:ℝ)<n:=Nat.cast_pos.mpr (a n h).2;have r:=rpow_le_rpow (a n h).1.le c.le;rwa[←rpow_mul,
   one_div_mul_cancel c.ne',rpow_one,rpow_natCast]at r
 exact⟨max 1 (s1_b p G N),le_max_left _ _,by
  simp[ne_top_of_le_ne_top (pow_ne_top d) (le N le_rfl)],
  fun n=>(le_or_gt N n).elim (fun h=>(le n h).trans (le_mul_of_one_le_left' (le_max_left _ _))) fun
   h=>(s1_ah G h.le).trans ((le_max_right _ _).trans (le_mul_of_one_le_right' (one_le_pow₀ ((s1_u
   G).trans b.le))))⟩
private theorem s1_Y {x y : ENNReal} (h : ∀ S, y < S → S ≠ ⊤ → x ≤ S) :x≤y:=
 le_of_forall_gt_imp_ge_of_dense fun S l=>if e:S=⊤ then e▸le_top else h S l e
private theorem s1_aU {q : ENNReal} (c : 1 < q) (a : q ≠ ⊤) :∃B:ENNReal,B≠0∧B≠⊤∧∀n:ℕ,(n:ENNReal)≤B*
 q^n:=by
 have d:0<q.toReal-1:=sub_pos.mpr (by rwa[←toReal_one,toReal_lt_toReal one_ne_top a]);
  refine⟨.ofReal (q.toReal-1)⁻¹,by positivity,ofReal_ne_top,fun n=> ?_⟩
 have b:=one_add_mul_le_pow (by linarith:(-2:ℝ)≤q.toReal-1) n
 simpa[ofReal_mul (inv_nonneg.mpr d.le),←toReal_pow,ofReal_toReal (pow_ne_top a)]using
  ofReal_le_ofReal (show(n:ℝ)≤(q.toReal-1)⁻¹*q.toReal^n by
   rw[inv_mul_eq_div,le_div_iff₀ d];ring_nf at b ⊢;linarith)
private theorem s1_aQ (q : s1_e p H) (u : s1_d H) (t : ∀ n, s1_b p G n ≤ ∑ s ∈ range n, (s1_B p H s
 : ENNReal) * s1_b p K (n - s)) :
 s1_a p G≤max (s1_a p H) (s1_a p K):=s1_Y fun S r v=>by
 obtain⟨R,d,RS⟩:=exists_between r;have a:=RS.ne_top
 have b:R≠0:=(zero_lt_one.trans ((s1_u H).trans_lt ((le_max_left _ _).trans_lt d))).ne'
 obtain⟨A,e,c,f⟩:=s1_V ((le_max_left _ _).trans_lt d) a
 obtain⟨B,h,j,i⟩:=s1_V ((le_max_right _ _).trans_lt d) a
 obtain⟨E,k,o,m⟩:=s1_aU ((ENNReal.lt_div_iff_mul_lt (.inl b) (.inl a)).mpr (by simpa)) (div_ne_top
  v b)
 let D:=A*R*B
 refine s1_N (C:=D*E) (by simp[D,(zero_lt_one.trans_le e).ne',b,(zero_lt_one.trans_le h).ne',k])
  (mul_ne_top (mul_ne_top (mul_ne_top c a) j) o)<| .of_forall fun n=>(t n).trans<|
   (sum_le_sum (g:=fun _=>D*R^n) fun s l=>
    (mul_le_mul' ((le_add_self.trans_eq (s1_ai q u s).1.symm).trans (f (s+1))) (i _)).trans_eq<|by
     rw[pow_succ',show A*(R*R^s)*(B*R^(n-s))=D*(R^s*R^(n-s)) by
      ring,
      ←pow_add,Nat.add_sub_of_le (mem_range.mp l).le]).trans<|by
    rw[sum_const,card_range,nsmul_eq_mul,mul_left_comm _ D,mul_assoc D E];exact mul_le_mul_right
     ((mul_le_mul_left (m n) _).trans_eq (by rw[mul_assoc,←mul_pow,ENNReal.div_mul_cancel b a])) D
private theorem s1_5 (h : ∃ C D : ℕ, ∀ n, 1 ≤ n → s1_b p G n ≤ C * (n : ENNReal) ^ D) :s1_a p G=1:=
 le_antisymm (s1_Y fun S a g=>by
  obtain⟨C,D,e⟩:=h;let u:ℝ:=1/(D+1:ℝ)
  have b:0<u:=by positivity
  obtain⟨B,_,d,c⟩:=s1_aU (one_rpow u▸rpow_lt_rpow a b) (rpow_ne_top_of_nonneg b.le g)
  refine s1_N (C:=max 1 (C*B^D)) (by positivity)
   (max_ne_top one_ne_top (mul_ne_top (natCast_ne_top C) (pow_ne_top d))) ?_
  filter_upwards[eventually_ge_atTop 1]with n f
  refine(e n f).trans (((mul_le_mul_right (pow_le_pow_left' (c n) D) _).trans_eq (by
   rw[mul_pow,←mul_assoc,←pow_mul,mul_comm n D,pow_mul])).trans
   (mul_le_mul' (le_max_right _ _) (pow_le_pow_left' ?_ n)))
  rw[←rpow_natCast,←rpow_mul]
  exact(rpow_le_rpow_of_exponent_le a.le ((one_div_mul_eq_div (D+1:ℝ) D).trans_le ((div_le_one (by
   positivity)).mpr (by linarith)))).trans_eq (rpow_one S)) (s1_u G)
private theorem s1_ag {r : ℕ} (b : s1_e r G) (S : Subgroup G) {U : Set S} (c : IsOpen U) (a : 1 ∈
 U) :∃N:OpenNormalSubgroup G,((N.1.comap S.subtype:Subgroup S):Set S)⊆U:=
 let⟨V,o,e⟩:=isOpen_induced_iff.mp c;let⟨N,n,w,v⟩:=b.2.2.2.2.1 V o (e▸a:(1:S)∈Subtype.val ⁻¹' V)
 ⟨⟨N,n,w⟩,fun _ h=>e▸v h⟩
private theorem s1_9 {n k : ℕ} (h : n ∣ p ^ k) :∃j,n=p^j:=by
 obtain⟨j,_,e⟩:=(Nat.dvd_prime_pow hp.1).mp h;exact⟨j,e⟩
private theorem s1_aC (a : s1_e p G) (S : Subgroup G) (c : IsClosed (S : Set G)) :s1_e p S:=
 have:=a.2.1;have:=a.2.2.1;have:=a.2.2.2.1
 ⟨hp.1,inferInstance,isCompact_iff_compactSpace.mp c.isCompact,inferInstance,
  fun _ u h=>let⟨N,s⟩:=s1_ag a S u h;⟨N.1.comap S.subtype,N.2.1.comap _,N.2.2.preimage
   continuous_subtype_val,s⟩,
  fun M _ o=>by
   obtain⟨N,s⟩:=s1_ag a S o M.one_mem;obtain⟨k,d⟩:=a.2.2.2.2.2 N.1 N.2.1 N.2.2
   have:=(s1_p a N).1;let L:=N.1.comap S.subtype
   let b:S⧸L→*G⧸N.1:=lift L ((mk' N.1).comp S.subtype) fun x=>(eq_one_iff x.1).mpr
   refine s1_9 (k:=k) (dvd_trans ⟨L.relIndex M,by rw[mul_comm,L.relIndex_mul_index s]⟩ ?_)
   rw[←d,show N.1.index=Nat.card (G⧸N.1)from rfl,show L.index=Nat.card (S⧸L)from rfl,Nat.card_congr
    (.ofInjective b (_root_.Quotient.ind₂ fun _ _ h=>QuotientGroup.eq.mpr (show _∈N.1 from
    QuotientGroup.eq.mp h)))]
   exact Subgroup.card_subgroup_dvd_card b.range⟩
private theorem s1_aB (f : s1_e p G) (S : Subgroup G) [S.Normal] (g : IsClosed (S : Set G)) :s1_e p
 (G⧸S):=by
 obtain⟨_,_,_,_,c,i⟩:=f
 refine⟨hp.1,inferInstance,_root_.Quotient.compactSpace,⟨_root_.Quotient.ind₂ fun a b ne=>by
  obtain⟨N,l,m,q⟩:=c ((a⁻¹*b* ·)⁻¹' (S:Set G)ᶜ) (g.isOpen_compl.preimage (continuous_const.mul
   continuous_id)) (by simpa using mt QuotientGroup.eq.mpr ne)
  let M:=N.map (mk' S);have d (x:G):IsOpen (((mk' S x)⁻¹* ·)⁻¹' (M:Set (G⧸S))):=(show IsOpen (M:Set
   (G⧸S))from isOpenMap_coe _ m).preimage (continuous_const.mul continuous_id)
  refine⟨_,_,d a,d b,by simp[M.one_mem],by simp[M.one_mem],Set.disjoint_left.mpr fun _ u v=> ?_⟩
  obtain⟨n,j,e⟩:mk' S (a⁻¹*b)∈M:=by simpa[mul_assoc]using M.mul_mem u (M.inv_mem v)
  exact q (by simpa[mul_assoc]using l.conj_mem _ (N.inv_mem j) (b⁻¹*a)) (by
   simpa[mul_assoc]using QuotientGroup.eq.mp e)⟩,
  fun _ u h=>let⟨N,n,o,v⟩:=c _ (u.preimage continuous_quot_mk) h
   ⟨N.map (mk' S),n.map _ mk_surjective,isOpenMap_coe _ o,fun _ ⟨_,x,r⟩=>r▸v x⟩,
  fun M n o=>let⟨k,h⟩:=i (M.comap (mk' S)) (n.comap _) (o.preimage continuous_quot_mk)
   ⟨k,(M.index_comap_of_surjective mk_surjective).symm.trans h⟩⟩
private theorem s1_aO {f : G →* K} (a : Continuous f) (b : Surjective f) :s1_d G→s1_d K:=
 fun⟨S,hS⟩=>by
  classical exact⟨S.image f,Set.eq_univ_of_forall fun k=>let⟨g,e⟩:=b k
  e▸coe_image (f:=f) (s:=S)▸(MonoidHom.map_closure f S).symm▸image_closure_subset_closure_image a
   ⟨g,hS▸trivial,rfl⟩⟩
private theorem s1_0 (a : s1_e p G) (d : s1_e p K) {f : G →* K} (b : Continuous f) (c : Surjective
 f) :(∀n,s1_b p K n≤s1_b p G n)∧s1_a p K≤s1_a p G:=by
 classical
 have h n:s1_b p K n≤s1_b p G n:=if hf:s1_d G then by
  rw[s1_G d (s1_aO b c hf),s1_G a hf];refine iSup_le fun M=> ?_
  rw[←(s1_t ((quotientMulEquivOfEq (Subgroup.ext fun x=>show x∈M.1.comap f↔_ from(eq_one_iff (f
   x)).symm)).trans (quotientKerEquivOfSurjective ((mk' M.1).comp f) (mk_surjective.comp c)))).1 n];
   exact le_iSup (fun N:OpenNormalSubgroup G=>(s1_c p (G⧸N.1) n:ENNReal)) ⟨_,M.2.1.comap
   f,M.2.2.preimage b⟩
  else by rcases n with _ | _ | n<;>simp[(s1_w _).1,(s1_w _).2,s1_K a hf (Nat.le_add_left 2 _)]
 exact⟨h,limsup_le_limsup (.of_forall fun _=>rpow_le_rpow (h _) (by positivity))⟩
private theorem s1_al {f : A →* B} {U : Finset A} {S : Finset B} (h : ∀ u ∈ U, f u ∈ S) {x} (a : x
 ∈ Subgroup.closure (U : Set A)) :f x∈Subgroup.closure (S:Set B):=
 Subgroup.closure_mono (by rintro _ ⟨u,m,rfl⟩;exact mem_coe.mpr (h u m)) (MonoidHom.map_closure f
  U▸show f x∈(Subgroup.closure _).map f from⟨x,a,rfl⟩)
private theorem s1_at {r : ℕ} (c : s1_e r G) (M : Subgroup G) [M.Normal] :
 s1_d M→s1_d (G⧸M)→s1_d G:=fun⟨A,hA⟩ ⟨B,hB⟩=>by
 classical
 have:=c.2.1;choose l k using mk_surjective (s:=M);let S:=A.image M.subtype∪B.image l
 refine⟨S,Set.eq_univ_of_forall fun x=>mem_closure_iff.mpr fun U i n=> ?_⟩
 obtain⟨N,o,f,p⟩:=c.2.2.2.2.1 _ (i.preimage (continuous_const.mul continuous_id)) (by simpa using n)
 obtain⟨q,⟨y,D,E⟩,t⟩:=mem_closure_iff.mp (hB▸Set.mem_univ (mk' M x)) (mk' M '' ((x⁻¹* ·)⁻¹' N))
  (isOpenMap_coe _ (f.preimage (continuous_const.mul continuous_id))) ⟨x,by simp[N.one_mem],rfl⟩
 obtain⟨w,C,rfl⟩:∃w∈Subgroup.closure (S:Set G),mk' M w=q:=Subgroup.closure_induction (fun z h=>⟨l
  z,Subgroup.subset_closure (mem_coe.mpr (mem_union_right _ (mem_image_of_mem l h))),k z⟩) ⟨1,
  one_mem _,rfl⟩ (fun _ _ _ _ ⟨a,u,d⟩ ⟨b,v,e⟩=>⟨a*b,mul_mem u v,by rw[map_mul,d,e]⟩)
  (fun _ _ ⟨a,u,d⟩=>⟨a⁻¹,inv_mem u,by rw[map_inv,d]⟩) t
 obtain⟨h,j,g⟩:=mem_closure_iff.mp (hA▸Set.mem_univ (⟨y*w⁻¹,(eq_one_iff _).mp (by
  simp[show(y:G⧸M)=_ from E])⟩:M))
  (Subtype.val ⁻¹' ((· *(w*y⁻¹))⁻¹' N)) ((f.preimage (continuous_id.mul continuous_const)).preimage
   continuous_subtype_val)
  (by simp[N.one_mem,mul_assoc])
 exact⟨h.1*w,by
  simpa using p (show x⁻¹*(h.1*w)∈N by convert N.mul_mem (o.conj_mem _ j x⁻¹) D using 1;group),
  mul_mem (s1_al (fun _ m=>mem_union_left _ (mem_image_of_mem _ m)) g) C⟩
private theorem s1_a0 (S N : Subgroup A) [hS : S.Normal] [hN : N.Normal] :Nonempty (S.map (mk' N)≃*(
 S⧸N.comap S.subtype))∧Nonempty (((A⧸N)⧸S.map (mk' N))≃*((A⧸S)⧸N.map (mk' S))):=by
 have q (C B:Subgroup A) [C.Normal] [B.Normal]:((A⧸B)⧸C.map (mk' B))≃*(A⧸(C⊔B)):=
  (quotientMulEquivOfEq (by rw[Subgroup.map_sup,show B.map (mk' B)=⊥ from eq_bot_iff.mpr (by
   rintro _ ⟨g,m,rfl⟩;exact(eq_one_iff g).mpr m),sup_bot_eq])).trans
   (quotientQuotientEquivQuotient B _ le_sup_right)
 have:=hS.map (mk' N) mk_surjective;have:=hN.map (mk' S) mk_surjective
 exact⟨⟨(((quotientMulEquivOfEq (Subgroup.ext fun x=>(eq_one_iff x.1).symm)).trans
  (quotientKerEquivRange ((mk' N).comp S.subtype))).trans (.subgroupCongr (by ext;simp))).symm⟩,
  ⟨(q S N).trans ((q N S).trans (quotientMulEquivOfEq (sup_comm N S))).symm⟩⟩
private noncomputable def s1_aW (A : Subgroup H) [A.Normal] (B : Subgroup K) [B.Normal] :((H×K)⧸
 A.prod B)≃*(H⧸A)×(K⧸B):=
 (quotientMulEquivOfEq (Subgroup.ext fun⟨_,_⟩=>by simp[Subgroup.mem_prod,eq_one_iff])).trans
  (quotientKerEquivOfSurjective ((mk' A).prodMap (mk' B)) (mk_surjective.prodMap mk_surjective))
private theorem s1_aY (c : s1_e p H) (d : s1_e p K) :s1_e p (H×K):=by
 have:=c.2.1;have:=c.2.2.1;have:=c.2.2.2.1;have:=d.2.1;have:=d.2.2.1;have:=d.2.2.2.1
 have e {U:Set (H×K)} (o:IsOpen U) (h:1∈U):∃(A:OpenNormalSubgroup H) (B:OpenNormalSubgroup K),((
  A.1.prod B.1:Subgroup _):Set _)⊆U:=by
  obtain⟨u,v,r,w,q,t,s⟩:=isOpen_prod_iff.mp o 1 1 h;obtain⟨A,_,f,g⟩:=c.2.2.2.2.1 u r q;obtain⟨B,_,i,
   j⟩:=d.2.2.2.2.1 v w t;exact⟨⟨A,‹_›,f⟩,⟨B,‹_›,i⟩,fun _ m=>s ⟨g m.1,j m.2⟩⟩
 refine⟨hp.1,inferInstance,inferInstance,inferInstance,
  fun _ u h=>let⟨A,B,s⟩:=e u h;⟨_,inferInstance,A.2.2.prod B.2.2,s⟩,fun M _ o=> ?_⟩
 obtain⟨A,B,s⟩:=e o M.one_mem;obtain⟨a,l⟩:=c.2.2.2.2.2 A.1 A.2.1 A.2.2;obtain⟨b,n⟩:=d.2.2.2.2.2 B.1
  B.2.1 B.2.2
 exact s1_9 (k:=a+b) ⟨_,by
  rw[mul_comm,Subgroup.relIndex_mul_index s,Subgroup.index,
  Nat.card_congr (s1_aW A.1 B.1).toEquiv,Nat.card_prod,pow_add];exact congrArg₂ _ l.symm n.symm⟩
private theorem s1_aP :s1_d H→s1_d K→s1_d (H×K):=fun⟨A,hA⟩ ⟨B,hB⟩=>by
 classical
 refine⟨A.image (MonoidHom.inl H K)∪B.image (MonoidHom.inr H K),Set.eq_univ_of_forall fun
  q=>mem_closure_iff.mpr fun U o h=> ?_⟩
 obtain⟨u,v,b,d,a,c,s⟩:=isOpen_prod_iff.mp o q.1 q.2 h
 obtain⟨x,g,e⟩:=mem_closure_iff.mp (hA▸Set.mem_univ q.1) u b a
 obtain⟨y,j,i⟩:=mem_closure_iff.mp (hB▸Set.mem_univ q.2) v d c
 exact⟨(x,1)*(1,y),by
  simpa using s ⟨g,j⟩,
  mul_mem (s1_al (f:=MonoidHom.inl H K) (fun _ m=>mem_union_left _ (mem_image_of_mem _ m)) e)
   (s1_al (f:=MonoidHom.inr H K) (fun _ m=>mem_union_right _ (mem_image_of_mem _ m)) i)⟩
private theorem s1_aA (c : s1_e p H) (d : s1_e p K) (u : s1_d H) (v : s1_d K) (n : ℕ) :s1_b p (H×K)
 n=∑s∈range n,(s1_B p H s:ENNReal)*s1_b p K (n-s)∧s1_B p (H×K) n=∑s∈range (n+1),s1_B p H s*s1_B p K
 (n-s):=by
 obtain⟨M,w⟩:=(s1_ai (s1_aY c d) (s1_aP u v) n).2;obtain⟨a,b,x,y,g,m,s⟩:=isOpen_prod_iff.mp M.2.2 1
  1 M.1.one_mem;obtain⟨A₁,_,i,j⟩:=c.2.2.2.2.1 a x g;obtain⟨B₁,_,o,q⟩:=d.2.2.2.2.1 b y m;obtain⟨A₀,e⟩
  :=s1_ae c u (n+1);obtain⟨B₀,f⟩:=s1_ae d v (n+1);let A:=s1_C ⟨A₁,‹_›,i⟩ A₀;let B:=s1_C ⟨B₁,‹_›,o⟩
  B₀;have:=(s1_p c A).1;have:=(s1_p d B).1;obtain⟨r,t⟩:=w ⟨A.1.prod B.1,inferInstance,A.2.2.prod
  B.2.2⟩ fun _ h=>s ⟨j h.1.1,q h.2.1⟩;obtain⟨D,E,_⟩:=s1_t (k:=p) (s1_aW A.1 B.1);obtain⟨z,C⟩:=s1_ar
  (p:=p) (H⧸A.1) (K⧸B.1);refine⟨?_, ?_⟩
 · rw[←r,D,z,Nat.cast_sum];exact sum_congr rfl fun s l=>by
    have:=mem_range.mp l;rw[Nat.cast_mul,(e A inf_le_right s (by omega)).2,(f B inf_le_right _ (by
     omega)).1]
 · rw[←t,E,C];exact sum_congr rfl fun s l=>by
    have:=mem_range.mp l;rw[(e A inf_le_right s ‹_›).2,(f B inf_le_right _ (by omega)).2]
private theorem s1_am (a : s1_e p H) (b : s1_e p K) :s1_e p (H×K)∧(s1_d H→s1_d K→s1_d (H×K))∧s1_a p
 (H×K)=max (s1_a p H) (s1_a p K):=by
 classical have P:=s1_aY a b;exact⟨P,s1_aP,le_antisymm (if u:s1_d H then if v:s1_d K then
  s1_aQ a u fun n=>(s1_aA a b u v n).1.le else by simp[s1_O b v]else by simp[s1_O a u])
  (max_le (s1_0 P a (f:= .fst H K) continuous_fst fun x=>⟨(x,1),rfl⟩).2 (s1_0 P b (f:= .snd H K)
   continuous_snd fun x=>⟨(1,x),rfl⟩).2)⟩
private theorem s1_aG (Q : Type) [Group Q] [Finite Q] [TopologicalSpace Q] :s1_d Q:=by
 classical cases nonempty_fintype Q;exact⟨univ,Set.eq_univ_of_forall fun _=>subset_closure
  (Subgroup.subset_closure (by simp))⟩
private theorem s1_4 (Q : Type) [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q] (a :
 IsPGroup p Q) :s1_e p Q∧s1_d Q∧s1_a p Q=1:=by
 obtain⟨_,b⟩:=IsPGroup.iff_card.mp a
 have P:s1_e p Q:=⟨hp.1,
  {continuous_mul:=continuous_of_discreteTopology,continuous_inv:=continuous_of_discreteTopology},
  Finite.compactSpace,inferInstance,fun _ _ h=>⟨⊥,inferInstance,isOpen_discrete _,by
   rintro _ rfl;exact h⟩,
  fun N _ _=>s1_9 (b▸N.index_dvd_card)⟩
 exact⟨P,s1_aG Q,s1_5 ⟨Nat.card Q,0,fun n _=>by
  simpa[s1_G P (s1_aG Q) n]using fun N:OpenNormalSubgroup Q=>by
   have:=(s1_m (p:=p) (Q⧸N.1)).1
   exact(s1_M _ (s1_F (finiteAugSubmodule p (Q⧸N.1) n))).trans ((s1_m _).2.trans_le
    (Nat.card_le_card_of_surjective _ mk_surjective))⟩⟩
private theorem s1_a3 (a : s1_e p G) (S : Subgroup G) [S.Normal] (J : IsClosed (S : Set G)) (K :
 S.FiniteIndex) :IsOpen (S:Set G)∧s1_e p S∧(∀n,s1_b p G n≤S.index*s1_b p S n∧(S.index:ENNReal)*s1_b
 p S n≤s1_b p G (s1_n p (G⧸S)*n)∧s1_b p G (s1_n p (G⧸S)*n)≤s1_b p G (S.index*n))∧s1_a p G≤s1_a p
 S∧s1_a p S≤s1_a p G^(s1_n p (G⧸S):ℝ)∧s1_a p G^(s1_n p (G⧸S):ℝ)≤s1_a p G^(S.index:ℝ)∧(s1_a p S=1↔
 s1_a p G=1):=by
 let b:=OpenNormalSubgroup;classical
 have:=a.2.1;have:=Nat.finite_of_card_ne_zero K.index_ne_zero
 have O:IsOpen (S:Set G):=by
  choose g j using mk_surjective (s:=S);rw[←isClosed_compl_iff];convert(Set.toFinite {c:G⧸S |
   c≠1}).isClosed_biUnion fun c _=>J.preimage ((continuous_const (y:=(g c)⁻¹)).mul
   continuous_id)using 1
  ext x;simp only[Set.mem_compl_iff,Set.mem_iUnion,Set.mem_ofPred_eq];exact⟨fun h=>⟨_,mt
   (eq_one_iff x).mp h,QuotientGroup.eq.mp (j _)⟩,fun⟨c,ne,m⟩ h=>ne (j c▸(eq_one_iff _).mpr (by
   simpa[mul_assoc]using S.mul_mem h (S.inv_mem m)))⟩
 have f:=s1_aC a S J;let o:b G:=⟨S,inferInstance,O⟩;obtain⟨_,U⟩:=IsPGroup.iff_card.mp (s1_p a o).2;
  obtain⟨Z,A,lb,_,lc⟩:=s1_H (G⧸S) U;set l:=s1_n p (G⧸S);have D:=Z.trans A;let d (N:b G):b S:=⟨
  N.1.comap S.subtype,N.2.1.comap _,N.2.2.preimage continuous_subtype_val⟩
 have I {N:b G} (h:N.1≤S) n:
  s1_c p (G⧸N.1) n≤S.index*s1_c p (S⧸(d N).1) n∧
  S.index*s1_c p (S⧸(d N).1) n≤s1_c p (G⧸N.1) (l*n):=by
  have:=(s1_p a N).1;have:= ‹S.Normal›.map (mk' N.1) mk_surjective;rcases s1_a0 S N.1 with⟨⟨E⟩,_⟩;
   let F:=quotientQuotientEquivQuotient N.1 S h
  have i:(S.map (mk' N.1)).index=S.index:=Nat.card_congr F.toEquiv;exact⟨i▸(s1_t E).1 n▸(s1_Q
   (S.map (mk' N.1))).1 n,i▸(s1_t E).1 n▸(s1_Q (S.map (mk' N.1))).2.1 l n (((s1_t F).2.2.1 l).mpr
   lb)⟩
 have L {M:b S} {k} n (h:s1_b p G (l*n)≤k):S.index*s1_c p (S⧸M.1) n≤k:=by
  obtain⟨N₀,V⟩:=s1_ag a S M.2.2 M.1.one_mem;let N:=s1_C N₀ o;have:=(s1_p f (d N)).1;exact((
   mul_le_mul_right (Nat.cast_le.mpr (s1_8 (N:=d N) (fun _ x=>V x.1) n)) _).trans (by
   exact_mod_cast(I inf_le_right n).2)).trans ((s1_X N _).trans h)
 have H:s1_d G↔s1_d S:=⟨fun u=>by_contra fun v=>by
  obtain⟨_,g,j⟩:=s1_R u;have:=(s1_J a g j (l*2)).1
  obtain⟨M,W⟩:=s1_a4 f v (finrank (ZMod p) (_⧸augIdealSubmodule p G (l*2)))
  exact W.not_ge ((Nat.le_mul_of_pos_left _ D).trans (by
   exact_mod_cast L 2 (if_pos (s1_j (p:=p) _).1).le)),
  fun u=>s1_at a S u (s1_aG _)⟩
 have w n:s1_b p G n≤S.index*s1_b p S n∧(S.index:ENNReal)*s1_b p S n≤s1_b p G (l*n)∧s1_b p G (l*n)≤
  s1_b p G (S.index*n):=
  ⟨if u:s1_d G then(s1_G a u n).trans_le<|iSup_le fun N₀=>
   let N:=s1_C N₀ o;have:=(s1_p a N).1
   (Nat.cast_le.mpr ((s1_8 (N:=N) inf_le_left n).trans (I inf_le_right n).1)).trans (by
    simpa using mul_le_mul_right (s1_X (d N) n) _)
   else by
    rcases n with _ | _ | n
    · simp[(s1_w _).1]
    · rw[(s1_w G).2,(s1_w S).2,mul_one];exact Nat.one_le_cast.mpr D
    · simp[s1_K f (mt H.mpr u) (Nat.le_add_left 2 _),mul_top (Nat.cast_ne_zero.mpr
       K.index_ne_zero)],
   if u:s1_d G then by rw[s1_G f (H.mp u) n,ENNReal.mul_iSup];exact iSup_le fun _=>L n le_rfl
   else by rcases n with _ | _ | n
           · simp[(s1_w _).1]
           · rw[(s1_w S).2,mul_one,l.mul_one]
             rcases le_or_gt 2 l with h | h; · simp[s1_K a u h]
             · have e:l=1:=by omega
               simp[e,show S.index=1 from(lc 1 e.le).symm.trans (s1_W _).2,(s1_w G).2]
           · simp[s1_K a u (show 2≤l*(n+2) by nlinarith)],
   s1_ah G (Nat.mul_le_mul_right n A)⟩
 have P:s1_a p G≤s1_a p S:=s1_Y fun R X rt=>let⟨C,q,z,t⟩:=s1_V X rt
  s1_N (C:=S.index*C) (mul_ne_zero (by positivity) (zero_lt_one.trans_le q).ne')
   (mul_ne_top (natCast_ne_top _) z)<| .of_forall fun n=>mul_assoc _ C _▸(w n).1.trans
    (mul_le_mul_right (t n) _)
 have Q:s1_a p S≤s1_a p G^(l:ℝ):=s1_Y fun T Y tt=>by
  have B:(0:ℝ)<l:=by positivity
  have lT:s1_a p G<T^(1/(l:ℝ)):=by
   have r:=rpow_lt_rpow Y (one_div_pos.mpr B);rwa[←rpow_mul,mul_one_div_cancel B.ne',rpow_one]at r
  obtain⟨C,q,z,t⟩:=s1_V lT (rpow_ne_top_of_nonneg (by positivity) tt)
  exact(s1_N (zero_lt_one.trans_le q).ne' z (.of_forall fun n=>(le_mul_of_one_le_left'
   (Nat.one_le_cast.mpr D)).trans ((w n).2.1.trans ((t _).trans_eq (by rw[pow_mul]))))).trans_eq
   (by rw[←rpow_natCast,←rpow_mul,one_div_mul_cancel B.ne',rpow_one])
 exact⟨O,f,w,P,Q,rpow_le_rpow_of_exponent_le (s1_u G) (Nat.cast_le.mpr A),⟨fun h=>le_antisymm (h▸P)
  (s1_u G),fun h=>le_antisymm (Q.trans (by simp[h])) (s1_u S)⟩⟩
private theorem s1_a5 (l : s1_e p H) (a : Type) [Finite a] [Nonempty a] :s1_e p (a→H)∧(s1_d H→s1_d
 (a→H))∧s1_a p (a→H)=s1_a p H:=by
 let P (A:Type) [Group A] [TopologicalSpace A]:=s1_e p A∧(s1_d H→s1_d A)∧s1_a p A=s1_a p H
 have g {A B:Type}[Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
  (e:A≃*B) (u:Continuous e) (v:Continuous e.symm):P A→P B:=fun⟨⟨_,_,_,_,b,i⟩,f,r⟩=>
  let q:A≃ₜB:=⟨e.toEquiv,u,v⟩;have z:IsTopologicalGroup B:=
   {continuous_mul:=(u.comp ((v.comp continuous_fst).mul (v.comp continuous_snd))).congr fun _=>(by
    simp[←map_mul]),continuous_inv:=(u.comp v.inv).congr fun _=>(by simp)}
  ⟨⟨hp.1,z,q.compactSpace,q.t2Space,
   fun _ o h=>let⟨N,n,w,s⟩:=b _ (o.preimage u) (by simpa using h)
    ⟨_,n.map _ e.surjective,(s1_T e v ⟨N,n,w⟩).2.2,fun _ ⟨_,x,r⟩=>r▸s x⟩,
   fun M n o=>let⟨k,h⟩:=i (M.comap e.toMonoidHom) (n.comap _) (o.preimage u)
    ⟨k,(M.index_comap_of_surjective e.surjective).symm.trans h⟩⟩,
   s1_aO (f:=e.toMonoidHom) u e.surjective∘f,(s1_aL e u v).2.symm.trans r⟩
 have t m:P (Fin (m+1)→H):=Nat.rec
  (g ⟨⟨fun h _=>h,(· 0),fun _=>rfl,fun _=>funext (Fin.forall_fin_one.mpr rfl)⟩,fun _ _=>rfl⟩
   (continuous_pi fun _=>continuous_id) (continuous_apply 0) ⟨l,id,rfl⟩)
  (fun m c=>let d:=s1_am l c.1
   g (s1_az H (m+1)).symm (continuous_pi (Fin.cases continuous_fst fun j=>(continuous_apply j).comp
    continuous_snd)) ((continuous_apply 0).prodMk (continuous_pi fun j=>continuous_apply j.succ))
    ⟨d.1,fun h=>d.2.1 h (c.2.1 h),d.2.2.trans (by simp[c.2.2])⟩) m
 cases nonempty_fintype a;obtain⟨m,y⟩:=Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α:=a)).ne';
  let e:=(Fintype.equivFin a).trans (finCongr y);exact g ⟨⟨(· ∘e),(· ∘e.symm),fun _=>funext fun
  i=>congrArg _ (e.apply_symm_apply i),fun _=>funext fun i=>congrArg _ (e.symm_apply_apply i)⟩,fun
  _ _=>rfl⟩ (continuous_pi fun i=>continuous_apply (e i)) (continuous_pi fun j=>continuous_apply
  (e.symm j)) (t m)
private theorem s1_au (u : s1_e p G) :(∀t,t<(s1_a p G)⁻¹→hilbertSeries p G t<⊤)∧(∀t,(s1_a p G)⁻¹<t→
 hilbertSeries p G t=⊤)∧(s1_d G→s1_a p G<⊤):=by
 obtain⟨o,q⟩:=s1_w (p:=p) G;refine⟨fun t c=> ?_,fun t c=> ?_,fun v=> ?_⟩
 · rcases eq_or_ne t 0 with rfl | a
   · simp[hilbertSeries,show∀n,augCodim p G n*0^n=0 from fun n=>by
      cases n<;>simp[show augCodim p G 0=0 from o]]
   · have i:=(c.trans_le (ENNReal.inv_le_one.mpr (s1_u G))).ne_top;obtain⟨S,y,St⟩:=exists_between
      (lt_inv_iff_lt_inv.mp c);obtain⟨C,_,s,r⟩:=s1_V y (St.trans (inv_lt_top.mpr a.bot_lt)).ne
     refine((ENNReal.tsum_le_tsum fun n=>(mul_le_mul_of_nonneg_right (r n) bot_le).trans_eq (by
      rw[mul_assoc,←mul_pow,mul_comm S])).trans_eq
      (by rw[ENNReal.tsum_mul_left,ENNReal.tsum_geometric])).trans_lt
      (mul_lt_top s.lt_top (inv_lt_top.mpr (tsub_pos_iff_lt.mpr (ENNReal.inv_mul_cancel a
       i▸mul_comm S t▸ENNReal.mul_lt_mul_left a i St))))
 · by_contra h;have a:t≠0:=fun e=>not_lt_bot (e▸c);have f:t≤hilbertSeries p G t:=(by
    simp[show augCodim p G 1=1 from q]:t=augCodim p G 1*t^1).trans_le (ENNReal.le_tsum 1)
   exact(s1_N (a.bot_lt.trans_le f).ne' h<| .of_forall fun n=>by
    rw[←ENNReal.inv_pow,←div_eq_mul_inv,ENNReal.le_div_iff_mul_le (.inl (pow_ne_zero n a)) (.inl
     (pow_ne_top (f.trans_lt (lt_top_iff_ne_top.mpr h)).ne))]
    exact ENNReal.le_tsum n).not_gt (inv_lt_iff_inv_lt.mp c)
 · obtain⟨d,g,w⟩:=s1_R v;have l m:∑j∈range m,d^j≤(d+2)^m:=Nat.rec (by simp) (fun k x=>by
    rw[sum_range_succ,pow_succ'];exact(add_le_add x
     (Nat.pow_le_pow_left (Nat.le_add_right d 2) k)).trans (by
      rw[←two_mul];exact Nat.mul_le_mul_right _ (Nat.le_add_left 2 d))) m
   exact(s1_N one_ne_zero one_ne_top<| .of_forall fun n=>by
    obtain⟨_,b⟩:=s1_J u g w n;have:Finite (_⧸augIdealSubmodule p G n):= ‹_›;rw[one_mul];unfold
     augCodim;rw[if_pos (s1_j (p:=p) _).1]
    exact_mod_cast b.trans (l n)).trans_lt (natCast_lt_top (d+2))
private theorem s1_bb (c : s1_e p G) (S : Subgroup G) [S.Normal] (k : IsClosed (S : Set G)) :s1_e p
 S∧s1_e p (G⧸S)∧(s1_d S→s1_d (G⧸S)→s1_d G∧∀n,s1_b p G n≤∑s∈range n,(s1_B p S s:ENNReal)*s1_b p (G⧸S)
 (n-s))∧(s1_a p (G⧸S)≤s1_a p G∧s1_a p G≤max (s1_a p S) (s1_a p (G⧸S))∧max (s1_a p S) (s1_a p (G⧸S))≤
 s1_a p S*s1_a p (G⧸S))∧(s1_a p S=1→s1_a p G=s1_a p (G⧸S))∧(s1_d S→s1_d (G⧸S)→(s1_a p S*s1_a p (G⧸S)
 =s1_a p G↔s1_a p S=1∨s1_a p (G⧸S)=1∧s1_a p G=s1_a p S)):=by
 have d:=s1_aC c S k;have g:=s1_aB c S k;have:=c.2.1;have t:=(s1_0 c g (f:=mk' S)
  continuous_quot_mk mk_surjective).2
 have x (u:s1_d S) (v:s1_d (G⧸S)) n:
  s1_b p G n≤∑s∈range n,(s1_B p S s:ENNReal)*s1_b p (G⧸S) (n-s):=by
  obtain⟨M,B⟩:=s1_ae d u n;obtain⟨N₁,A⟩:=s1_ag c S M.2.2 M.1.one_mem;refine(s1_G c (s1_at c S u v)
   n).trans_le<|iSup_le fun N₀=> ?_
  let N:=s1_C N₀ N₁;have:=(s1_p c N).1;have:= ‹S.Normal›.map (mk' N.1) mk_surjective;rcases s1_a0 S
   N.1 with⟨⟨y⟩,⟨z⟩⟩
  refine(Nat.cast_le.mpr ((s1_8 (N:=N) inf_le_left n).trans ((s1_Q (S.map (mk' N.1))).2.2.2.2
   n))).trans ?_
  rw[Nat.cast_sum];exact sum_le_sum fun s l=>by
   rw[Nat.cast_mul,(s1_t y).2.1,(B ⟨N.1.comap S.subtype,N.2.1.comap _,N.2.2.preimage
    continuous_subtype_val⟩ (fun _ h=>A h.2) s (mem_range.mp l)).2,(s1_t z).1];exact
    mul_le_mul_right (s1_X ⟨_,N.2.1.map _ mk_surjective,by
    simpa using isOpenMap_coe (N.1:Set G) N.2.2⟩ _) _
 have i:s1_a p G≤max (s1_a p S) (s1_a p (G⧸S)):=by
  by_cases u:s1_d S
  · by_cases v:s1_d (G⧸S); · exact s1_aQ d u (x u v)
    · simp[s1_O g v]
  · simp[s1_O d u]
 have w:=s1_u (p:=p) S;have j:=s1_u (p:=p) (G⧸S);have q:=max_le (le_mul_of_one_le_right' j)
  (le_mul_of_one_le_left' w);have o (h:s1_a p S=1):s1_a p G=s1_a p (G⧸S):=le_antisymm (i.trans (by
  simp[h,j])) t;refine⟨d,g,fun u v=>⟨s1_at c S u v,x u v⟩,⟨t,i,q⟩,o,fun u v=>⟨fun e=> ?_,fun
   h=>h.elim (fun e=>by simp[e,o e]) fun⟨a,b⟩=>by simp[a,b]⟩⟩
 have m:=le_antisymm (e▸i) q
 exact(le_total (s1_a p S) (s1_a p (G⧸S))).imp (fun h=>(ENNReal.mul_left_inj (zero_lt_one.trans_le
  j).ne' ((s1_au g).2.2 v).ne).mp (m.trans ((max_eq_right h).trans (one_mul _).symm)))
  fun h=>by
   have r:=(ENNReal.mul_right_inj (zero_lt_one.trans_le w).ne' ((s1_au d).2.2 u).ne).mp
    (m.trans ((max_eq_left h).trans (mul_one _).symm));exact⟨r,by simpa[r]using e.symm⟩
private theorem s1_ak :∀{k} {Q:ℕ→Type} (P:∀j,Q j→Prop) (a:∀j,Q (j+1)→Q j),(∀j q,P j q→∃z,a j z=q∧P
 (j+1) z)→(∀j q,P (j+1) q→P j (a j q))→∀q,P k q→∃x:∀j,Q j,(∀j,a j (x (j+1))=x j)∧x k=q∧∀j,P j (x j)
 | 0,_,P,_,hu,_,q,hq=>by
  choose f b using fun j (w:{w//P j w})=>hu j w.1 w.2;let z:∀j,{w//P j w}:=Nat.rec ⟨q,hq⟩ fun j w=>⟨
   f j w,(b j w).2⟩;exact⟨fun j=>(z j).1,fun j=>(b j (z j)).1,rfl,fun j=>(z j).2⟩
 | _+1,_,P,a,hu,hd,q,hq=>
  let⟨y,u,e,h⟩:=s1_ak (P<| · +1) (a<| · +1) (hu<| · +1) (hd<| · +1) q hq
  ⟨fun j=>Nat.casesOn j (a 0 (y 0)) y,fun j=>by
   cases j<;>[rfl;exact u _],e,
   fun j=>by cases j<;>[exact hd 0 _ (h 0);exact h _]⟩
private theorem s1_aS {Q : ℕ → Type} [∀ k, Group (Q k)] [∀ k, Finite (Q k)] (J : ∀ k, IsPGroup p (Q
 k)) (l : ∀ k, Q (k + 1) → Q k) (Y : ∀ k, l k 1 = 1) (R : ∀ k, Surjective (l k)) (L : Subgroup (∀
 k, Q k)) (y : ∀ x, x ∈ L ↔ ∀ k, l k (x (k + 1)) = x k) :
 let _:TopologicalSpace L:= .induced Subtype.val (@Pi.topologicalSpace ℕ Q fun _=>⊥)
 s1_e p L∧(∀{d} (g:Fin d→L),(∀k,Subgroup.closure (Set.range fun i=>(g i).1 k)=⊤)→∃S:Finset L,S.card≤
  d∧closure ((Subgroup.closure (S:Set L):Subgroup L):Set L)=Set.univ)∧(s1_d L→∀n,s1_b p L n=⨆k,(
  s1_c p (Q k) n:ENNReal)):=by
 classical
 let _ k:TopologicalSpace (Q k):=⊥;let _:TopologicalSpace L:= .induced Subtype.val
  inferInstance;have:∀k,DiscreteTopology (Q k):=fun _=>⟨rfl⟩;have:∀k,CompactSpace (Q k):=fun
  _=>Finite.compactSpace;have:∀k,IsTopologicalGroup (Q k):=fun _=>
  {continuous_mul:=continuous_of_discreteTopology,continuous_inv:=continuous_of_discreteTopology}
 have F:IsClosed (L:Set (∀k,Q k)):=by
  convert isClosed_iInter fun k=>isClosed_eq (f:=fun x:∀j,Q j=>l k (x (k+1)))
   (continuous_of_discreteTopology.comp (continuous_apply _)) (continuous_apply k)using 1;ext;simp[
   y]
 let b k:L→*Q k:=(Pi.evalMonoidHom Q k).comp L.subtype
 have v {U:Set L} (A:IsOpen U) (H:1∈U):∃M,((b M).ker:Set L)⊆U:=by
  obtain⟨V,K,rfl⟩:=isOpen_induced_iff.mp A;obtain⟨I,W,O,s⟩:=isOpen_pi_iff.mp K 1 H;refine⟨I.sup
   id,fun u (B:u.1 _=1)=>s fun j E=> ?_⟩
  obtain⟨r,e⟩:=Nat.exists_eq_add_of_le (le_sup (f:=id) E);have z t:u.1 (j+t)=1→u.1 j=1:=Nat.rec id
   (fun t X h=>X (by rw[←(y u.1).mp u.2 (j+t),show u.1 (j+t+1)=1 from h,Y])) t
  exact(z r (e▸B)).symm▸(O j E).2
 have C k:(L⧸(b k).ker)≃*Q k:=quotientKerEquivOfSurjective _ fun q=>
  let⟨x,u,e,_⟩:=s1_ak (fun _ _=>True) l (fun j w _=>let⟨z,h⟩:=R j w;⟨z,h,trivial⟩)
   (fun _ _ _=>trivial) q trivial
  ⟨⟨x,(y x).mpr u⟩,e⟩
 let c k:OpenNormalSubgroup L:=⟨(b k).ker,inferInstance,(isOpen_discrete {1}).preimage
  ((continuous_apply k).comp continuous_subtype_val)⟩
 have D:s1_e p L:=⟨hp.1,inferInstance,isCompact_iff_compactSpace.mp F.isCompact,
  inferInstance,fun _ u h=>let⟨M,m⟩:=v u h;⟨_,(c M).2.1,(c M).2.2,m⟩,
  fun N _ o=>let⟨M,m⟩:=v o N.one_mem;let⟨_,a⟩:=IsPGroup.iff_card.mp (J M)
   s1_9 ⟨_,by
    rw[mul_comm,Subgroup.relIndex_mul_index m,←a];exact(Nat.card_congr (C M).toEquiv).symm⟩⟩
 exact⟨D,fun g P=>⟨univ.image g,card_image_le.trans (by simp),
  Set.eq_univ_of_forall fun u=>mem_closure_iff.mpr fun U A B=>by
   obtain⟨M,m⟩:=v (A.preimage (continuous_const.mul continuous_id)) (by simpa using B)
   obtain⟨w,T,e⟩:b M u∈(Subgroup.closure (Set.range g)).map (b M):=by
    rw[MonoidHom.map_closure,←Set.range_comp];exact P M▸trivial
   exact⟨w,by simpa using m (show b M (u⁻¹*w)=1 by simp[e]),by simpa using T⟩⟩,
  fun G n=>(s1_G D G n).trans<|le_antisymm
   (iSup_le fun N=>let⟨M,m⟩:=v N.2.2 N.1.one_mem;have:=(s1_p D (c M)).1
    (Nat.cast_le.mpr (s1_8 (N:=c M) m n)).trans ((s1_t (C M)).1 n▸le_iSup (fun k=>(s1_c p (Q k)
     n:ENNReal)) M))
   (iSup_le fun k=>(s1_t (C k)).1 n▸le_iSup (fun N:OpenNormalSubgroup L=>(s1_c p (L⧸N.1) n:ENNReal))
    (c k))⟩
private theorem s1_bd (d : ℕ) :s1_e p (ZPadicPow p d)∧s1_d (ZPadicPow p d)∧(∀n,1≤n→s1_b p
 (ZPadicPow p d) n=(n-1+d).choose d)∧s1_a p (ZPadicPow p d)=1:=by
 let o:=finiteAugSubmodule p;let x:=ZPadicPow p d;classical
 have:∀k,NeZero (p^k):=fun k=>⟨pow_ne_zero k hp.1.ne_zero⟩;let M r:=Multiplicative (ZMod r)
 have E k:∀r {n},1≤n→n≤p^k→s1_c p (Fin r→M (p^k)) n=(n-1+r).choose r:=by
  let C:=M (p^k);let u:MonoidAlgebra (ZMod p) C:=single (ofAdd 1) 1-1;have:=s1_I p C;have:=(s1_m
   (p:=p) C).1
  have le s:s1_h p C s≤1:=by
   have A t:finiteAugIdeal p C^t=Ideal.span {u^t}:=Nat.rec (by
    rw[s1_o,pow_zero,Ideal.span_singleton_one]) (fun t e=>by
    rw[Submodule.pow_succ,e,s1_aJ (S:={(ofAdd 1:C)}) (top_unique fun q _=>(show q=ofAdd 1^(toAdd
     q).val by simp[←ofAdd_nsmul])▸pow_mem (Subgroup.subset_closure (Set.mem_singleton _)) _),
     Set.image_singleton,Ideal.span_singleton_mul_span_singleton,←pow_succ]) t
   have:=s1_l (o C s)
   have b:=(s1_aD (T:=o C (s+1)) (U:=o C s) (show o C (s+1)≤o C s from s1_k s.le_succ) (fun _:Fin
    1=>u^s) fun _ I=>by
    obtain⟨a,rfl⟩:=Ideal.mem_span_singleton'.mp (A s▸show _∈_^s from I)
    have m:a*u^s-s1_f p C a•u^s∈finiteAugIdeal p C^(s+1):=by
     rw[s1_1,←sub_mul,s1_ad];exact mul_mem_mul (show s1_f p C _=0 by simp[s1_f,s1_r])
      (A s▸Ideal.subset_span rfl)
    rw[show(o C (s+1)).mkQ (a*u^s)=s1_f p C a•(o C (s+1)).mkQ (u^s)from(Submodule.Quotient.eq
     _).mpr m]
    exact smul_mem _ _ (subset_span ⟨0,rfl⟩)).2
   have f:=s1_S (p:=p) C s;rw[Fintype.card_fin]at b;change s1_c p C (s+1)≤s1_c p C s+1 at b;unfold
    s1_c s1_h at*;omega
  have K m:s1_c p C m=∑s∈range m,s1_h p C s:=Nat.rec (s1_W C).1
   (fun m e=>by rw[s1_S C,e,sum_range_succ]) m
  have F s (h:s<p^k):s1_h p C s=1:=by_contra fun ne=>
   (sum_lt_sum (fun t _=>le t) ⟨s,mem_range.mpr h,(le s).lt_of_ne ne⟩).ne<|by
    rw[←K,(s1_H C (s1_D _)).2.2.2.2 _ (s1_aK k).1.le,s1_D];simp
  have w r m:∑t∈range (m+1),(t+r).choose r=(m+(r+1)).choose (r+1):=
   Nat.rec (by simp) (fun m e=>by
    rw[sum_range_succ,e,add_comm,add_right_comm m 1 r,add_assoc m r 1,←Nat.choose_succ_succ];congr
     1;omega) m
  intro r;induction r with
  | zero=>
   intro n h _;have c:Nat.card (Fin 0→C)=p^0:=by simp
   simpa[c]using(s1_H _ c).2.2.2.2 n ((s1_H _ c).2.1.trans (by simpa[c]using h))
  | succ r e=>
   rintro(_ | m) _ N; · omega
   rw[(s1_t (s1_az C r)).1,(s1_ar C _).1,sum_congr rfl fun s l=>show _=(m-s+r).choose r by
    have:=mem_range.mp l;rw[F s (by omega),one_mul,e (by omega) (by omega),
     show m+1-s-1=m-s by omega],show∑s∈range (m+1),(m-s+r).choose r=∑t∈range (m+1),(t+r).choose r
      by simpa using sum_range_reflect (fun t=>(t+r).choose r) (m+1),w];simp
 let Q k:=Fin d→M (p^k);let D {j k} (h:j≤k):Q k→*Q j:=⟨⟨fun f i=>ofAdd (ZMod.castHom
  (Nat.pow_dvd_pow p h) _ (toAdd (f i))),funext fun _=>congrArg ofAdd (map_zero _)⟩,fun _ _=>funext
  fun _=>congrArg ofAdd (map_add _ _ _)⟩
 have w {j k} (h:j≤k):Surjective (D h):=fun f=>
  ⟨fun i=>ofAdd (toAdd (f i)).val,funext fun _=>by change ofAdd _=_;simp⟩
 obtain⟨J,H,L⟩:=s1_aS (p:=p) (fun k=>IsPGroup.iff_card.mpr ⟨k*d,by simp[Q,M,pow_mul]⟩)
  (fun k=>D k.le_succ) (fun _=>map_one _) (fun k=>w k.le_succ) (zPadicPowSubgroup p d)
  fun _=>forall_congr' fun _=>funext_iff.symm
 let g (i:Fin d):x:=⟨fun _ j=>if j=i then ofAdd 1 else 1,
  fun k _=>by
   dsimp;split_ifs<;>[exact congrArg ofAdd (map_one (ZMod.castHom (Nat.pow_dvd_pow p k.le_succ) _));
    exact congrArg ofAdd (map_zero (ZMod.castHom (Nat.pow_dvd_pow p k.le_succ) _))]⟩
 obtain⟨S,_,z⟩:=H g fun k=>top_unique fun f _=>
  (show f=∏i,(g i).1 k^(toAdd (f i)).val from funext fun j=>by
   rw[Finset.prod_apply,Fintype.prod_eq_single j fun _ h=>by simp[g,h.symm]];simp[g,←ofAdd_nsmul])▸
  prod_mem fun i _=>pow_mem (Subgroup.subset_closure (Set.mem_range_self i)) _
 have B n:n≤p^n:=(Nat.lt_pow_self hp.1.one_lt).le
 have y n (v:1≤n):s1_b p (x) n=(n-1+d).choose d:=(L ⟨S,z⟩ n).trans<|le_antisymm (iSup_le fun
  k=>Nat.cast_le.mpr
   ((s1_aN (w (le_max_left k n)) n).trans_eq (E _ d v ((le_max_right k n).trans (B _)))))
   (E n d v (B n)▸le_iSup (fun k=>(s1_c p (Q k) n:ENNReal)) n)
 have G n t:(n-1+d).choose t≤(n+d)^t:=Nat.rec (by simp) (fun t e=>by
  rw[pow_succ];exact(Nat.le_mul_of_pos_right _ t.succ_pos).trans (Nat.choose_succ_right_eq _
   t▸Nat.mul_le_mul e (by omega))) t
 exact⟨J,⟨S,z⟩,y,s1_5 ⟨(d+1)^d,d,fun n v=>by
  rw[y n v,←Nat.cast_pow,←Nat.cast_mul,Nat.cast_le,←mul_pow]
  exact(G n d).trans (Nat.pow_le_pow_left (by nlinarith) d)⟩⟩
private theorem s1_ba {t : ℝ} (b : 0 < t) (c : t < 1) (n : ℕ) :(Nat.card {q:(Fin n→Fin p)×Fin n//∑r,
 (r.1+1)*(q.1 r).1+q.2.1<n}:ℝ)*t^n≤(1-t)⁻¹*Real.exp (p/(1-t)):=by
 classical have:NeZero p:=⟨hp.1.ne_zero⟩
 have d:∑i:Fin n,t^i.1≤(1-t)⁻¹:=by
  rw[Fin.sum_univ_eq_sum_range (t^ ·),←one_div,le_div_iff₀' (sub_pos.mpr c),mul_comm,
   geom_sum_mul_neg];linarith [pow_nonneg b.le n]
 let a (q:(Fin n→Fin p)×Fin n):=∑r,(r.1+1)*(q.1 r).1+q.2.1
 have h:(Nat.card {q//a q<n}:ℝ)*t^n≤∑q,t^a q:=by
  rw[Nat.card_eq_fintype_card,←card_univ,←nsmul_eq_mul,←sum_const]
  exact(sum_le_sum fun(q:{q//a q<n}) _=>pow_le_pow_of_le_one b.le c.le q.2.le).trans
   ((sum_subtype (univ.filter fun q=>a q<n) (fun _=>by simp[a]) (t^a ·)).symm.trans_le
    (sum_le_univ_sum_of_nonneg fun _=>pow_nonneg b.le _))
 have k:∑q,t^a q=(∑f:Fin n,t^f.1)*∏r:Fin n,∑e:Fin p,(t^(r.1+1))^e.1:=by
  rw[mul_comm,Fintype.sum_prod_type,Fintype.prod_sum,sum_mul];exact sum_congr rfl fun f _=>(
   sum_congr rfl fun e _=>by simp only[a,pow_add,←prod_pow_eq_pow_sum,pow_mul]).trans (mul_sum _ _
   _).symm
 exact(h.trans_eq k).trans
  (mul_le_mul d ((prod_le_prod (fun _ _=>sum_nonneg fun _ _=>by positivity) fun r _=>
   ((add_sum_erase _ _ (mem_univ (0:Fin p))).symm.trans_le (add_le_add_right (sum_le_sum fun j
    g=>pow_le_pow_of_le_one (by positivity) (pow_le_one₀ b.le c.le) (Nat.pos_of_ne_zero
    (Fin.val_ne_of_ne (ne_of_mem_erase g)))) _)).trans
    ((show(t^(r.1+1))^0+∑_∈univ.erase (0:Fin p),(t^(r.1+1))^1≤p*t^(r.1+1)+1 by
     rw[pow_zero,pow_one,sum_const,card_erase_of_mem (mem_univ _),card_fin,nsmul_eq_mul,
      Nat.cast_sub hp.1.pos,Nat.cast_one]
     linarith [pow_nonneg b.le (r.1+1)]).trans (Real.add_one_le_exp _))).trans<|by
   rw[←Real.exp_sum];refine Real.exp_le_exp.mpr ?_
   rw[←mul_sum,div_eq_mul_inv];simp_rw[pow_succ,←sum_mul]
   exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right d b.le).trans
    (mul_le_of_le_one_right (inv_nonneg.mpr (sub_pos.mpr c).le) c.le)) p.cast_nonneg)
   (prod_nonneg fun _ _=>sum_nonneg fun _ _=>pow_nonneg (pow_nonneg b.le _) _) (inv_nonneg.mpr
    (sub_pos.mpr c).le))
private theorem s1_a7 (k n : ℕ) :s1_c p (ProPWreath (Multiplicative (ZMod p)) (Multiplicative (ZMod
 (p^k)))) n≤Nat.card {q:(Fin n→Fin p)×Fin n//∑r,(r.1+1)*(q.1 r).1+q.2.1<n}:=by
 classical have:NeZero (p^k):=⟨pow_ne_zero k hp.1.ne_zero⟩
 let M r:=Multiplicative (ZMod r);let A:=M (p^k)→M p;let Q:=ProPWreath (M p) (M (p^k));have:Finite
  Q:= .of_equiv (A×M (p^k)) ⟨fun q=>⟨q.1,q.2⟩,fun u=>(u.1,u.2),fun _=>rfl,fun _=>rfl⟩;let
  fS:=finiteAugSubmodule p;let F:=finiteAugIdeal p;let L:A→*Q:=⟨⟨(⟨·,1⟩),rfl⟩,fun a
  b=>ProPWreath.ext (funext fun x=>by change a x*b x=a x*b (1⁻¹*x);simp) (one_mul 1).symm⟩;let C
  (x:M (p^k)):A:=fun y=>if y=x then ofAdd 1 else 1;let E:Q:=⟨1,ofAdd 1⟩;let Y n:={q:(Fin n→Fin
  p)×Fin n//∑r,(r.1+1)*(q.1 r).1+q.2.1<n}
 have I (j:ℕ):E^j=⟨1,ofAdd (j:ZMod (p^k))⟩:=Nat.rec (ProPWreath.ext rfl (by rw[Nat.cast_zero];rfl))
  (fun i e=>by rw[pow_succ,e];exact ProPWreath.ext (funext fun _=>one_mul 1) (by
   rw[Nat.cast_succ,ofAdd_add];rfl)) j
 have fp (f:A):f=∏x,C x^(toAdd (f x)).val:=funext fun y=>by
  rw[Finset.prod_apply,Fintype.prod_eq_single y fun _ h=>by
   rw[Pi.pow_apply];dsimp[C];rw[if_neg h.symm,one_pow]];rw[Pi.pow_apply];dsimp[C];rw[if_pos
    rfl,←ofAdd_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val,ofAdd_toAdd]
 have ws (w:Q):w=L w.1*E^(toAdd w.2).val:=by
  rw[I];exact ProPWreath.ext (funext fun _=>(mul_one _).symm) (by change w.2=1*_;simp)
 have:=(s1_m (p:=p) Q).1;have:=s1_I p Q;let D:=Ideal.Quotient.mkₐ (ZMod p) (F Q^n);let o:=s1_g p
  (L);let T:=s1_g p (⟨⟨fun f x=>f ((ofAdd 1)⁻¹*x),rfl⟩,fun _ _=>rfl⟩:A→*A);let S:MonoidAlgebra
  (ZMod p) Q:=single (E) 1
 have cj u:S*o u=o (T u)*S:=s1_q (f:=(LinearMap.mulLeft _ S).comp o.toLinearMap)
  (g:=(LinearMap.mulRight _ S).comp (o.comp T).toLinearMap) (fun _=>by
   simp only[LinearMap.comp_apply,LinearMap.mulLeft_apply,LinearMap.mulRight_apply,
    AlgHom.toLinearMap_apply,AlgHom.comp_apply,S,o,T,s1_g,mapDomainAlgHom_apply,mapDomain_single,
    single_mul_single,one_mul]
   exact congrArg (single · 1) (ProPWreath.ext (funext fun _=>(one_mul _).trans (mul_one _).symm)
    (by change(ofAdd 1:M _)*1=1*ofAdd 1;simp))) u
 let X:ℕ→MonoidAlgebra (ZMod p) A:=Nat.rec (single (C 1) 1-1) fun _ u=>T u-u
 have W r:o (X r)∈F Q^(r+1):=Nat.rec
  (by simpa[X,o,s1_g,map_sub,Submodule.pow_one]using s1_z (L (C 1))) (fun r B=>by
   have V:S*single (E)⁻¹ 1=1:=by simp[S,single_mul_single,←one_def]
   rw[show o (X (r+1))=((S-1)*o (X r)-o (X r)*(S-1))*single (E)⁻¹ 1 by
    change o (T (X r)-X r)=_;rw[map_sub,sub_mul S,one_mul,mul_sub _ S,mul_one,
     sub_sub_sub_cancel_right,sub_mul,cj,mul_assoc,V,mul_assoc,V,mul_one,mul_one]]
   exact s1_Z (sub_mem ((s1_ad (F Q) (r+1)).symm▸mul_mem_mul (s1_z _) B) ((Submodule.pow_succ (F
    Q)).symm▸mul_mem_mul B (s1_z _))) _) r
 have xp r:X r^p=0:=Nat.rec
  (by simpa[X]using s1_aI (k:=1) (q:=C 1) (funext fun _=>by
      rw[pow_one,Pi.pow_apply,Pi.one_apply];dsimp[C];split_ifs<;>[rw[←ofAdd_nsmul,nsmul_eq_mul,
       mul_one,ZMod.natCast_self,ofAdd_zero];exact one_pow _]))
  (fun r B=>by
   have:Fact (1<p):=⟨hp.1.one_lt⟩;let _:Field (ZMod p):= .ofIsUnitOrEqZero s1_2
   have:CharP (MonoidAlgebra (ZMod p) A) p:=⟨fun t=>by
    rw[←map_natCast (algebraMap (ZMod p) _),map_eq_zero_iff _ (RingHom.injective _),
     ZMod.natCast_eq_zero_iff]⟩
   change(T (X r)-X r)^p=0;rw[sub_pow_char,←map_pow,B,map_zero,sub_self]) r
 let c:=D.comp o;let y:=D (S-1);let P (e:Fin n→Fin p):=c (∏r,X r.1^(e r).1);let N (q:Y n):=P q.1.1*
  y^q.1.2.1;let K:=span (ZMod p) (Set.range N)
 have J (e:Fin n→Fin p) f:P e*y^f∈K:=
  if h:∑r,(r.1+1)*(e r).1+f<n then subset_span ⟨⟨(e,⟨f,by omega⟩),h⟩,rfl⟩
  else by
   have pb (s:Finset (Fin n)):o (∏r∈s,X r.1^(e r).1)∈F Q^∑r∈s,(r.1+1)*(e r).1:=
    Finset.induction_on s (by simp[s1_o]) fun a s O B=>by
     rw[prod_insert O,sum_insert O,map_mul,map_pow,s1_E];exact mul_mem_mul (Nat.rec (by simp[s1_o])
      (fun _ h=>by rw[pow_succ,Nat.mul_succ,s1_E];exact mul_mem_mul h (W a.1)) (e a).1) B
   rw[show P e*y^f=D (o (∏r,X r.1^(e r).1)*(S-1)^f) by
    simp[P,c,y],
    show D _=0 from Ideal.Quotient.eq_zero_iff_mem.mpr (s1_k (by omega)
     (s1_E (F Q) _ f▸mul_mem_mul (pb univ) (Ideal.pow_mem_pow (s1_z _) f)))];exact zero_mem _
 have xM t {z} (G:z∈K):c (X t)*z∈K:=span_induction (hx:=G) (fun _ ⟨q,h⟩=>by
  subst h;rcases lt_or_ge t n with R | R
  · let i:Fin n:=⟨t,R⟩;rcases q with⟨⟨e,d⟩,_⟩
    rw[←mul_assoc,←map_mul,←mul_prod_erase univ _ (mem_univ i),←mul_assoc,←pow_succ']
    by_cases he:(e i).1+1<p
    · let H:=update e i ⟨(e i).1+1,he⟩
      have pe:X i.1^((e i).1+1)*∏r∈univ.erase i,X r.1^(e r).1=∏r,X r.1^(H r).1:=by
       rw[←mul_prod_erase univ (fun r:Fin n=>X r.1^(H r).1) (mem_univ i)]
       exact congrArg₂ (· * ·) (by dsimp[H];rw[update_self]) (prod_congr rfl fun a r=>by
        dsimp[H];rw[update_of_ne (ne_of_mem_erase r)])
      change c (X i.1^_*_)*_∈K;rw[pe];exact J H d.1
    · rw[show(e i).1+1=p by omega,xp,zero_mul,map_zero,zero_mul];exact zero_mem _
  · simp[show c (X t)=0 from Ideal.Quotient.eq_zero_iff_mem.mpr (s1_k (by omega) (W t))])
  (by simp) (fun _ _ _ _ u v=>mul_add (c _) _ _▸add_mem u v) fun r _ _ u=>(mul_smul_comm r (c _)
   _).symm▸smul_mem _ r u
 have ia m a b:(T^[m]) (a+b)=(T^[m]) a+(T^[m]) b:=Nat.rec rfl (fun _ e=>by
  simp only[iterate_succ_apply',e,map_add]) m
 have tM m:∀r {z},z∈K→c ((T^[m]) (X r))*z∈K:=Nat.rec (fun r _ h=>xM r h) (fun l B r _ h=>by
  have eq:c ((T^[l+1]) (X r))=c ((T^[l]) (X (r+1)))+c ((T^[l]) (X r)):=(by
   rw[iterate_succ_apply,show T (X r)=X (r+1)+X r from(sub_add_cancel _ _).symm,ia,map_add])
  rw[eq,add_mul];exact K.add_mem (B (r+1) h) (B r h)) m
 have dM (j:ℕ) {z} (G:z∈K):c (single (C (ofAdd (j:ZMod _))) 1)*z∈K:=by
  have tj m:(T^[m]) (X 0)=single (C (ofAdd (m:ZMod _))) 1-1:=Nat.rec (by simp[X]) (fun m B=>by
   rw[iterate_succ_apply',B,map_sub,map_one];congr 1
   exact mapDomain_single.trans (congrArg (single · 1) (funext fun _=>by
    dsimp[C];exact if_congr (by rw[inv_mul_eq_iff_eq_mul,←ofAdd_add,Nat.cast_succ,add_comm]) rfl
     rfl))) m
  simpa[tj j,map_sub,sub_one_mul]using add_mem (tM j 0 G) G
 have Z (f:A) (s:Finset (M (p^k))):c (single (∏x∈s,C x^(toAdd (f x)).val) 1)∈K:=
  Finset.induction_on s (by simpa[←one_def,P]using J 0 0) fun x s hx B=>by
   rw[prod_insert hx,←one_mul (1:ZMod p),←single_mul_single,map_mul]
   exact Nat.rec (by simpa[←one_def]using B) (fun _ h=>by
    rw[pow_succ',←one_mul (1:ZMod p),←single_mul_single,map_mul,mul_assoc]
    simpa using dM (toAdd x).val h) (toAdd (f x)).val
 have yM f:∀{z},z∈K→z*y^f∈K:=fun{z} G=>span_induction (hx:=G)
  (fun _ ⟨q,h⟩=>h▸by rw[mul_assoc,←pow_add];exact J q.1.1 _) (by simp)
  (fun _ _ _ _ u v=>add_mul _ _ (y^f)▸add_mem u v) fun r _ _ u=>smul_mul_assoc r _ (y^f)▸smul_mem _
   r u
 have tp:K=⊤:=top_unique<|s1_v fun z _=>MonoidAlgebra.induction_on (motive:=(D · ∈K)) z
  (fun w=>by
   change D (single w 1)∈K;set j:=(toAdd w.2).val
   have sj:D (single (E^j) 1)=(y+1)^j:=by
    rw[show single (E^j) (1:ZMod p)=S^j from((single_pow E 1 j).trans (by rw[one_pow])).symm,
     map_pow];simp[y]
   rw[ws w,←one_mul (1:ZMod p),←single_mul_single,map_mul,sj,(Commute.one_right y).add_pow,mul_sum];
    refine sum_mem fun d _=> ?_
   have U:=Z w.1 univ;rw[←fp w.1]at U
   rw[one_pow,mul_one,←mul_assoc,←Nat.cast_comm,←nsmul_eq_mul];exact nsmul_mem (yM d (by
    simpa[c,o,s1_g]using U)) _)
  (fun _ _ u v=>map_add D _ _▸add_mem u v) fun r _ u=>map_smul D r _▸smul_mem _ r u
 have:=s1_l (fS Q n);exact((LinearEquiv.ofTop _ tp).finrank_eq.symm.trans_le (s1_a2 N).2).trans_eq
  Nat.card_eq_fintype_card.symm
private theorem s1_bc (k : ℕ) :Subgroup.closure ({(⟨fun y=>if y=1 then ofAdd 1 else 1,1⟩:ProPWreath
 (Multiplicative (ZMod p)) (Multiplicative (ZMod (p^k)))),⟨1,ofAdd 1⟩}:Set _)=⊤:=by
 classical
 have:NeZero (p^k):=⟨pow_ne_zero k hp.1.ne_zero⟩;let M r:=Multiplicative (ZMod r);let A:=M (p^k)→M
  p;let Q:=ProPWreath (M p) (M (p^k));let g:A→*Q:=⟨⟨(⟨·,1⟩),rfl⟩,fun a b=>ProPWreath.ext (funext
  fun x=>by change a x*b x=a x*b (1⁻¹*x);simp) (one_mul 1).symm⟩;let c (x:M (p^k)):A:=fun y=>if y=x
  then ofAdd 1 else 1;let i:Q:=⟨1,ofAdd 1⟩
 have l (j:ℕ):i^j=⟨1,ofAdd (j:ZMod (p^k))⟩:=Nat.rec (ProPWreath.ext rfl (by rw[Nat.cast_zero];rfl))
  (fun _ e=>by rw[pow_succ,e];exact ProPWreath.ext (funext fun _=>one_mul 1) (by push_cast;rfl)) j
 have n (f:A):f=∏x,c x^(toAdd (f x)).val:=funext fun y=>by
  rw[Finset.prod_apply,Fintype.prod_eq_single y fun _ h=>by
   rw[Pi.pow_apply];dsimp only[c];rw[if_neg h.symm,one_pow],Pi.pow_apply];dsimp only[c];rw[if_pos
    rfl,←ofAdd_nsmul,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val,ofAdd_toAdd]
 refine top_unique fun w _=> ?_
 have o:w=g w.1*i^(toAdd w.2).val:=by
  rw[l];exact ProPWreath.ext (funext fun _=>(mul_one _).symm) (by change w.2=1*_;simp)
 have d j:=pow_mem (Subgroup.subset_closure (Or.inr rfl:i∈{g (c 1),i})) j;rw[o,n w.1];refine
  mul_mem (show _∈(Subgroup.closure _).comap g from prod_mem fun x _=> ?_) (d _)
 have m:g (c x)=i^(toAdd x).val*g (c 1)*(i^(toAdd x).val)⁻¹:=eq_mul_inv_of_mul_eq<|by
  rw[l];refine ProPWreath.ext (funext fun y=> ?_) ((one_mul _).trans (mul_one _).symm)
  change c x y*1=1*c 1 (ofAdd _*y);rw[mul_one,one_mul,ZMod.natCast_zmod_val,ofAdd_toAdd];simp[c,
   inv_mul_eq_one,eq_comm]
 exact show g (c x^_)∈Subgroup.closure _ from map_pow g _ _▸m▸pow_mem (mul_mem (mul_mem (d _)
  (Subgroup.subset_closure (.inl rfl))) (inv_mem (d _))) _
private theorem s1_av (k : ℕ) (w : ProPWreath (Multiplicative (ZMod p)) (Multiplicative (ZMod (p ^
 k)))) :
 let a:=ZMod.castHom (Nat.pow_dvd_pow p k.le_succ) (ZMod (p^k))
 let _:NeZero (p^(k+1)):=⟨pow_ne_zero _ hp.1.ne_zero⟩
 ∃z:ProPWreath (Multiplicative (ZMod p)) (Multiplicative (ZMod (p^(k+1)))),
  (⟨fun y=>ofAdd (∑x,if a x=toAdd y then toAdd (z.1 (ofAdd x))else 0),ofAdd (a (toAdd z.2))⟩
   :ProPWreath _ _)=w∧(w.2=1→z.2=1):=by
 have b:=hp.1;have:NeZero (p^k):=⟨pow_ne_zero k b.ne_zero⟩
 have:NeZero (p^(k+1)):=⟨pow_ne_zero _ b.ne_zero⟩
 let a:=ZMod.castHom (Nat.pow_dvd_pow p k.le_succ) (ZMod (p^k))
 refine⟨⟨fun x=>if(toAdd x).val<p^k then w.1 (ofAdd (a (toAdd x)))else 1,ofAdd (toAdd w.2).val⟩,
  ProPWreath.ext (funext fun y=> ?_) (by change ofAdd _=_;simp),
  fun h=>by rw[h];exact congrArg ofAdd (by simp)⟩
 have lt:=(toAdd y).val_lt.trans_le (Nat.pow_le_pow_right b.pos k.le_succ)
 change ofAdd (∑x,_)=_;rw[sum_eq_single ((toAdd y).val:ZMod _) (fun x _ ne=>by
  split_ifs with c;swap; · rfl
  change toAdd (if x.val<p^k then _ else 1)=0;rw[if_neg fun d=>ne<|ZMod.val_injective _<|by
   rw[←ZMod.val_natCast_of_lt d,←show a x=x.val by
    rw[←map_natCast a,ZMod.natCast_zmod_val],c,ZMod.val_natCast_of_lt lt]];rfl) (by simp),if_pos
     (by simp)]
 change ofAdd (toAdd (if((toAdd y).val:ZMod (p^(k+1))).val<_ then _ else 1))=_
 rw[if_pos ((ZMod.val_natCast_of_lt lt).trans_lt (toAdd y).val_lt)];simp
private theorem s1_a9 :¬s1_d (proPLamplighterBase p):=fun⟨B,hB⟩=>by
 have g:=hp.1;have:NeZero p:=⟨g.ne_zero⟩;have:∀k,NeZero (p^k):=fun k=>⟨pow_ne_zero k g.ne_zero⟩
 let M r:=Multiplicative (ZMod r);let Q k:=ProPWreath (M p) (M (p^k))
 let q k:=ZMod.castHom (Nat.pow_dvd_pow p k.le_succ) (ZMod (p^k))
 let i k (w:Q (k+1)):Q k:=⟨fun y=>ofAdd (∑x,if q k x=toAdd y then toAdd (w.1 (ofAdd x))else 0),
  ofAdd (q k (toAdd w.2))⟩
 have C u:(∀k,i k (u (k+1))=u k)→u∈proPLamplighterSubgroup p:=by
  obtain⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero g.ne_zero;exact id
 let k:=B.card;let d (u:proPLamplighterBase p) (x:ZMod (p^k)):=toAdd ((u.1.1 k).1 (ofAdd x))
 have o a b:d (a*b)=d a+d b:=funext fun x=>by
  change toAdd (_*(b.1.1 k).1 ((a.1.1 k).2⁻¹*_))=_;simp[d,a.2 k]
 let _ j:TopologicalSpace (Q j):=⊥;have:DiscreteTopology (Q k):=⟨rfl⟩
 have A:Continuous fun u:ProPLamplighter p=>u.1 k:=(continuous_apply k).comp continuous_induced_dom
 have n:=Nat.card_le_card_of_surjective (fun c:B→ZMod p=>∑s,c s•d s.1) fun f=>by
  obtain⟨x,u,F,D⟩:=s1_ak (fun _ (w:Q _)=>w.2=1) i (fun j w h=>let⟨z,e,t⟩:=s1_av j w;⟨z,e,t h⟩)
   (fun _ _ h=>by simp[i,h]) ⟨fun y=>ofAdd (f (toAdd y)),1⟩ rfl
  obtain⟨v,H,G⟩:=mem_closure_iff.mp (hB▸Set.mem_univ (⟨⟨x,C x u⟩,D⟩:proPLamplighterBase p))
   {v:proPLamplighterBase p | (v.1.1 k).1=(x k).1} ((isOpen_discrete {w:Q k | w.1=(x k).1}).preimage
    (A.comp continuous_subtype_val)) rfl
  obtain⟨c,E⟩:=(mem_span_range_iff_exists_fun (ZMod p)).mp<|Subgroup.closure_induction (p:=fun u
   _=>d u∈span (ZMod p) (Set.range fun s:B=>d s.1)) (fun s l=>subset_span ⟨⟨s,l⟩,rfl⟩) (zero_mem _)
   (fun _ _ _ _=>o _ _▸add_mem)
    (fun a _ h=>eq_neg_of_add_eq_zero_left ((o a⁻¹ a).symm.trans (by rw[inv_mul_cancel];rfl))▸
     neg_mem h) G
  exact⟨c,E.trans (funext fun y=>by simp[d,show(v.1.1 k).1=_ from H,F])⟩
 simp only[Nat.card_pi,Nat.card_zmod,prod_const,card_univ,ZMod.card,Fintype.card_coe]at n
 exact(Nat.lt_pow_self g.one_lt).not_ge ((Nat.pow_le_pow_iff_right g.one_lt).mp n)
private theorem s1_a8 (f : ∀ n, s1_b p (ProPLamplighter p) n = ⨆ k, (s1_c p (ProPWreath
 (Multiplicative (ZMod p)) (Multiplicative (ZMod (p ^ k)))) n : ENNReal)) :s1_a p (ProPLamplighter
 p)=1:=
 le_antisymm (s1_Y fun R g c=>by
  have a:1<R.toReal:=by rwa[←toReal_one,toReal_lt_toReal one_ne_top c]
  have e:0<1-R.toReal⁻¹:=sub_pos.mpr (inv_lt_one_of_one_lt₀ a)
  have d:0<R.toReal⁻¹:=inv_pos.mpr (zero_lt_one.trans a)
  have b:0<(1-R.toReal⁻¹)⁻¹*Real.exp (p/(1-R.toReal⁻¹)):=mul_pos (inv_pos.mpr e) (Real.exp_pos _)
  exact s1_N (ofReal_pos.mpr b).ne' ofReal_ne_top<| .of_forall fun n=>
   (f n).trans_le<|iSup_le fun k=>by
    rw[←ofReal_natCast,←ofReal_toReal (pow_ne_top c),toReal_pow,←ofReal_mul b.le]
    exact ofReal_le_ofReal ((div_le_iff₀ (pow_pos (zero_lt_one.trans a) n)).mp<|by
     rw[div_eq_mul_inv,←inv_pow]
     exact(mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (s1_a7 k n)) (pow_nonneg d.le n)).trans
      (s1_ba d (inv_lt_one_of_one_lt₀ a) n))) (s1_u _)
private theorem s1_a6 :s1_e p (ProPLamplighter p)∧(∃S:Finset (ProPLamplighter p),S.card≤2∧closure
 ((Subgroup.closure (S:Set (ProPLamplighter p)):Subgroup (ProPLamplighter p)):Set (ProPLamplighter
 p))=Set.univ)∧IsClosed ((proPLamplighterBase p):Set (ProPLamplighter p))∧s1_a p (ProPLamplighter
 p)=1∧¬s1_d (proPLamplighterBase p):=by
 have c:=hp.1;have:NeZero p:=⟨c.ne_zero⟩;have:∀k,NeZero (p^k):=fun k=>⟨pow_ne_zero k c.ne_zero⟩;let
  a:=ProPLamplighter p;let M r:=Multiplicative (ZMod r);let A k:=M (p^k)→M p;let Q k:=ProPWreath (M
  p) (M (p^k));have:∀k,Finite (Q k):=fun k=> .of_equiv (A k×M (p^k)) ⟨fun q=>⟨q.1,q.2⟩,fun u=>(u.1,
  u.2),fun _=>rfl,fun _=>rfl⟩;let f k:=ZMod.castHom (Nat.pow_dvd_pow p k.le_succ) (ZMod (p^k));let
  n k (w:Q (k+1)):Q k:=⟨fun y=>ofAdd (∑x,if f k x=toAdd y then toAdd (w.1 (ofAdd x))else 0),ofAdd
  (f k (toAdd w.2))⟩
 have b u:u∈proPLamplighterSubgroup p↔∀k,n k (u (k+1))=u k:=by
  obtain⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero c.ne_zero;rfl
 have o k:(fun y:M (p^k)=>ofAdd (∑x,if f k x=toAdd y then toAdd (1:M p)else 0))=1:=
  funext fun _=>by simp[toAdd_one]
 obtain⟨z,v,C⟩:=s1_aS (p:=p) (fun k=>IsPGroup.iff_card.mpr ⟨p^k+k,by
  rw[Nat.card_congr ⟨fun u:Q k=>(u.1,u.2),fun q=>⟨q.1,q.2⟩,fun _=>rfl,fun _=>rfl⟩,Nat.card_prod,
   Nat.card_pi];simp[M,←Nat.card_eq_fintype_card,s1_D,pow_add]⟩) n
  (fun k=>ProPWreath.ext (o k) (congrArg ofAdd (map_zero _)))
  (fun k w=>⟨(s1_av k w).choose,(s1_av k w).choose_spec.1⟩) (proPLamplighterSubgroup p) b
 let d {k}:A k:=fun y=>if y=1 then ofAdd 1 else 1
 obtain⟨s,g⟩:∃u:a,∀k,u.1 k=⟨d,1⟩:=⟨⟨fun k=>⟨d,1⟩,(b _).mpr fun k=>ProPWreath.ext (funext fun y=>by
  change ofAdd (∑x,_)=_;rw[sum_eq_single 0 (fun x _ h=>by
   dsimp only[d];rw[if_neg (show ofAdd x≠(1:M _)from mt (congrArg toAdd) h),toAdd_one,ite_self])
    (by simp)]
  rcases eq_or_ne y 1 with rfl | h
  · rw[map_zero,toAdd_one,if_pos rfl,ofAdd_toAdd];exact(if_pos rfl).trans (if_pos rfl).symm
  · rw[map_zero,if_neg fun e:(0:ZMod (p^k))=toAdd y=>h (toAdd.injective e.symm),ofAdd_zero];exact(
     if_neg h).symm) (congrArg ofAdd (map_zero _))⟩,fun _=>rfl⟩
 obtain⟨t,j⟩:∃u:a,∀k,u.1 k=⟨1,ofAdd 1⟩:=⟨⟨fun _=>⟨1,ofAdd 1⟩,(b _).mpr fun k=>ProPWreath.ext (o k)
  (congrArg ofAdd (map_one _))⟩,fun _=>rfl⟩;obtain⟨S,B,l⟩:=v (fun i:Fin 2=>if i=0 then s else t)
  fun k=>s1_bc (p:=p) k▸congrArg Subgroup.closure (Set.ext fun _=>⟨fun⟨i,e⟩=>e▸if h:i=0 then .inl
  ((congrArg (fun u:a=>u.1 k) (if_pos h)).trans (g k))else .inr ((congrArg (fun u:a=>u.1 k) (if_neg
  h)).trans (j k)),fun h=>h.elim (fun e=>⟨0,(g k).trans e.symm⟩) fun e=>⟨1,(j k).trans e.symm⟩⟩);
  let _ k:TopologicalSpace (Q k):=⊥;have:∀k,DiscreteTopology (Q k):=fun _=>⟨rfl⟩
 exact⟨z,⟨S,B,l⟩,by
  convert isClosed_iInter fun k=>(isClosed_discrete {w:Q k | w.2=1}).preimage ((continuous_apply
   k).comp continuous_induced_dom:Continuous fun u:a=>u.1 k)using 1
  ext;simp[Set.mem_iInter];rfl,
  s1_a8 (C ⟨S,l⟩),s1_a9⟩
end Slice1
/-- Isomorphism invariance of growth. -/
theorem augGrowthRate_congr_of_mulEquiv {p : ℕ} {G H : Type}
    [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    (e : G ≃* H) (hc : Continuous e) (hci : Continuous e.symm) :
    (∀ n : ℕ, augCodim p G n = augCodim p H n) ∧ augGrowthRate p G = augGrowthRate p H := by
 exact s1_aL e hc hci
/-- Open-quotient supremum of `augCodim`. -/
theorem augCodim_eq_iSup_of_isTopFG {p : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    (hG : IsProPGroup p G) (hfg : IsTopFG G) (n : ℕ) :
    augCodim p G n =
      ⨆ N : OpenNormalSubgroup G, (finiteAugCodim p (G ⧸ N.1) n : ENNReal) := by
 have:Fact p.Prime:=⟨hG.1⟩;exact s1_G hG hfg n
/-- Infinite `augCodim` when not f.g. -/
theorem augCodim_eq_top_of_not_isTopFG {p : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    (hG : IsProPGroup p G) (hnfg : ¬ IsTopFG G) {n : ℕ} (hn : 2 ≤ n) :
    augCodim p G n = ⊤ := by
 have:Fact p.Prime:=⟨hG.1⟩;exact s1_K hG hnfg hn
/-- Infinite growth rate when not f.g. -/
theorem augGrowthRate_eq_top_of_not_isTopFG {p : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    (hG : IsProPGroup p G) (hnfg : ¬ IsTopFG G) :
    augGrowthRate p G = ⊤ := by
 have:Fact p.Prime:=⟨hG.1⟩;exact s1_O hG hnfg
/-- Loewy length bounds on finite p-groups. -/
theorem loewyLength_spec {p : ℕ} (hp : Nat.Prime p) (Q : Type) [Group Q] [Finite Q]
    (hQ : IsPGroup p Q) :
    1 ≤ loewyLength p Q ∧ loewyLength p Q ≤ Nat.card Q ∧
      finiteAugIdeal p Q ^ loewyLength p Q = ⊥ ∧
      (∀ s : ℕ, 1 ≤ s → finiteAugIdeal p Q ^ s = ⊥ → loewyLength p Q ≤ s) ∧
      (∀ n : ℕ, loewyLength p Q ≤ n → finiteAugCodim p Q n = Nat.card Q) := by
 have:Fact p.Prime:=⟨hp⟩;obtain⟨_,h⟩:=IsPGroup.iff_card.mp hQ;exact s1_H Q h
/-- Jennings lower bound on Loewy length. -/
theorem loewyLength_lower_bound {p k : ℕ} (hp : Nat.Prime p) (Q : Type) [Group Q] [Finite Q]
    (hcard : Nat.card Q = p ^ k) : 1 + k * (p - 1) ≤ loewyLength p Q := by
 have:Fact p.Prime:=⟨hp⟩;exact s1_aT k Q hcard
/-- Cyclic and elementary abelian Loewy lengths. -/
theorem loewyLength_cyclic_and_elemAbelian {p k : ℕ} (hp : Nat.Prime p) :
    loewyLength p (Multiplicative (ZMod (p ^ k))) = p ^ k ∧
      loewyLength p (Fin k → Multiplicative (ZMod p)) = 1 + k * (p - 1) := by
 have:Fact p.Prime:=⟨hp⟩;exact s1_aK k
/-- Finite-index closed normal Loewy sandwich. -/
theorem open_normal_loewy_sandwich {p : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    (hG : IsProPGroup p G) (H : Subgroup G) [H.Normal]
    (hclosed : IsClosed (H : Set G)) (hfin : H.FiniteIndex) :
    IsOpen (H : Set G) ∧
      IsProPGroup p H ∧
      (∀ n : ℕ,
        augCodim p G n ≤ (H.index : ENNReal) * augCodim p H n ∧
        (H.index : ENNReal) * augCodim p H n ≤
          augCodim p G (loewyLength p (G ⧸ H) * n) ∧
        augCodim p G (loewyLength p (G ⧸ H) * n) ≤ augCodim p G (H.index * n)) ∧
      augGrowthRate p G ≤ augGrowthRate p H ∧
      augGrowthRate p H ≤ augGrowthRate p G ^ (loewyLength p (G ⧸ H) : ℝ) ∧
      augGrowthRate p G ^ (loewyLength p (G ⧸ H) : ℝ) ≤
        augGrowthRate p G ^ (H.index : ℝ) ∧
      (augGrowthRate p H = 1 ↔ augGrowthRate p G = 1) := by
 have:Fact p.Prime:=⟨hG.1⟩;exact s1_a3 hG H hclosed hfin
/-- Product Kunneth formula and growth rate. -/
theorem direct_product_augGrowthRate_max {p : ℕ} {H K : Type}
    [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K]
    (hH : IsProPGroup p H) (hK : IsProPGroup p K) :
    IsProPGroup p (H × K) ∧
      (IsTopFG H → IsTopFG K → IsTopFG (H × K)) ∧
      augGrowthRate p (H × K) = max (augGrowthRate p H) (augGrowthRate p K) := by
 have:Fact p.Prime:=⟨hH.1⟩;exact s1_am hH hK
/-- Discrete finite p-groups have growth 1. -/
theorem finite_pGroup_augGrowthRate_eq_one {p : ℕ} (hp : Nat.Prime p) (Q : Type)
    [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q] (hQ : IsPGroup p Q) :
    IsProPGroup p Q ∧ IsTopFG Q ∧ augGrowthRate p Q = 1 := by
 have:Fact p.Prime:=⟨hp⟩;exact s1_4 Q hQ
/-- Graded Kunneth formula for direct products. -/
theorem direct_product_augGradedDim {p : ℕ} {H K : Type}
    [Group H] [TopologicalSpace H] [Group K] [TopologicalSpace K]
    (hH : IsProPGroup p H) (hK : IsProPGroup p K) :
    (∀ (A B : Type) [Group A] [Finite A] [Group B] [Finite B] (n : ℕ),
      finiteAugGradedDim p (A × B) n =
        ∑ s ∈ Finset.range (n + 1), finiteAugGradedDim p A s * finiteAugGradedDim p B (n - s)) ∧
    (IsTopFG H → IsTopFG K →
      (∀ n : ℕ, augGradedDim p (H × K) n =
        ∑ s ∈ Finset.range (n + 1), augGradedDim p H s * augGradedDim p K (n - s)) ∧
      (∀ n : ℕ, augCodim p (H × K) n =
        ∑ s ∈ Finset.range n, (augGradedDim p H s : ENNReal) * augCodim p K (n - s))) ∧
    (∀ (Q : Type) [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q],
      IsPGroup p Q → augGrowthRate p (H × Q) = augGrowthRate p H) := by
 have:Fact p.Prime:=⟨hH.1⟩
 exact⟨fun A B _ _ _ _=>(s1_ar A B).2,fun a b=>⟨fun n=>(s1_aA hH hK a b n).2,fun n=>(s1_aA hH hK a
  b n).1⟩,fun Q _ _ _ _ h=>(s1_am hH (s1_4 Q h).1).2.2.trans (max_eq_left ((s1_4 Q h).2.2.trans_le
  (s1_u H)))⟩
/-- Growth rate of a finite product power. -/
theorem finite_pi_augGrowthRate {p : ℕ} {H : Type} [Group H] [TopologicalSpace H]
    (hH : IsProPGroup p H) (ι : Type) [Finite ι] [Nonempty ι] :
    IsProPGroup p (ι → H) ∧
      (IsTopFG H → IsTopFG (ι → H)) ∧
      augGrowthRate p (ι → H) = augGrowthRate p H := by
 have:Fact p.Prime:=⟨hH.1⟩;exact s1_a5 hH ι
/-- Hilbert series radius and basic laws. -/
theorem hilbert_series_and_basic_properties {p : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    (hG : IsProPGroup p G) :
    augCodim p G 0 = 0 ∧
      augCodim p G 1 = 1 ∧
      1 ≤ augGrowthRate p G ∧
      (∀ t : ENNReal, t < (augGrowthRate p G)⁻¹ → hilbertSeries p G t < ⊤) ∧
      (∀ t : ENNReal, (augGrowthRate p G)⁻¹ < t → hilbertSeries p G t = ⊤) ∧
      (∀ (Q : Type) [Group Q] [Finite Q] [TopologicalSpace Q] [DiscreteTopology Q],
        IsPGroup p Q → augGrowthRate p Q = 1) ∧
      (IsTopFG G ↔ augGrowthRate p G < ⊤) ∧
      (IsTopFG G → ∀ n : ℕ,
        @IsClosed (∀ N : OpenNormalSubgroup G, MonoidAlgebra (ZMod p) (G ⧸ N.1))
          (@Pi.topologicalSpace _ _ fun _ => ⊥)
          ((CompletedGroupAlgebra p G).subtype ''
            ((augIdeal p G ^ n : Ideal (CompletedGroupAlgebra p G)) : Set _))) := by
 have:Fact p.Prime:=⟨hG.1⟩;obtain⟨a,b,c⟩:=s1_au hG
 exact⟨(s1_w G).1,(s1_w G).2,s1_u G,a,b,fun Q _ _ _ _ h=>(s1_4 Q h).2.2,⟨c,fun h=>by_contra
  (h.ne∘s1_O hG)⟩,
  fun h n=>let⟨_,_,g⟩:=s1_R h;(s1_aF hG _ g n).2.2⟩
/-- Quotient monotonicity of growth rate. -/
theorem quotient_augGrowthRate_le {p : ℕ} {G : Type} [Group G] [TopologicalSpace G]
    (hG : IsProPGroup p G) (H : Subgroup G) [H.Normal] (hclosed : IsClosed (H : Set G)) :
    IsProPGroup p (G ⧸ H) ∧
      (∀ n : ℕ, augCodim p (G ⧸ H) n ≤ augCodim p G n) ∧
      augGrowthRate p (G ⧸ H) ≤ augGrowthRate p G := by
 have:Fact p.Prime:=⟨hG.1⟩;have q:=s1_aB hG H hclosed
 exact⟨q,s1_0 hG q (f:=QuotientGroup.mk' H) continuous_quot_mk QuotientGroup.mk_surjective⟩
/-- Ultrametric extension bound on growth. -/
theorem ultrametric_extension_and_multiplicativity {p : ℕ} {G : Type}
    [Group G] [TopologicalSpace G] (hG : IsProPGroup p G) (H : Subgroup G) [H.Normal]
    (hclosed : IsClosed (H : Set G)) :
    IsProPGroup p H ∧
      IsProPGroup p (G ⧸ H) ∧
      (IsTopFG H → IsTopFG (G ⧸ H) →
        IsTopFG G ∧
        ∀ n : ℕ, augCodim p G n ≤
          ∑ s ∈ Finset.range n, (augGradedDim p H s : ENNReal) * augCodim p (G ⧸ H) (n - s)) ∧
      (augGrowthRate p (G ⧸ H) ≤ augGrowthRate p G ∧
        augGrowthRate p G ≤ max (augGrowthRate p H) (augGrowthRate p (G ⧸ H)) ∧
        max (augGrowthRate p H) (augGrowthRate p (G ⧸ H)) ≤
          augGrowthRate p H * augGrowthRate p (G ⧸ H)) ∧
      (augGrowthRate p H = 1 → augGrowthRate p G = augGrowthRate p (G ⧸ H)) ∧
      (IsTopFG H → IsTopFG (G ⧸ H) →
        (augGrowthRate p H * augGrowthRate p (G ⧸ H) = augGrowthRate p G ↔
          augGrowthRate p H = 1 ∨
            (augGrowthRate p (G ⧸ H) = 1 ∧ augGrowthRate p G = augGrowthRate p H))) := by
 have:Fact p.Prime:=⟨hG.1⟩;exact s1_bb hG H hclosed
/-- `Z_p^d` codimensions and polynomial growth. -/
theorem zPadic_and_polynomial_augGrowthRate {p d : ℕ} (hp : Nat.Prime p) :
    IsProPGroup p (ZPadicPow p d) ∧
      IsTopFG (ZPadicPow p d) ∧
      (∀ n : ℕ, 1 ≤ n →
        augCodim p (ZPadicPow p d) n = (Nat.choose (n - 1 + d) d : ENNReal)) ∧
      augGrowthRate p (ZPadicPow p d) = 1 ∧
      (∀ (G : Type) [Group G] [TopologicalSpace G], IsProPGroup p G →
        (∃ C D : ℕ, ∀ n : ℕ, 1 ≤ n → augCodim p G n ≤ (C : ENNReal) * (n : ENNReal) ^ D) →
        augGrowthRate p G = 1) ∧
      (∀ (G : Type) [Group G] [TopologicalSpace G], IsProPGroup p G →
        ∀ (H : Subgroup G) [H.Normal], IsClosed (H : Set G) → H.FiniteIndex →
        (∃ C D : ℕ, ∀ n : ℕ, 1 ≤ n → augCodim p H n ≤ (C : ENNReal) * (n : ENNReal) ^ D) →
        augGrowthRate p G = 1) := by
 have:Fact p.Prime:=⟨hp⟩;obtain⟨a,b,c,e⟩:=s1_bd (p:=p) d
 exact⟨a,b,c,e,fun _ _ _ _=>s1_5,fun _ _ _ h H _ k f P=>(s1_a3 h H k f).2.2.2.2.2.2.mp (s1_5 P)⟩
/-- Pro-p lamplighter normal-subgroup blowup. -/
theorem proPLamplighter_closed_normal_blowup {p : ℕ} (hp : Nat.Prime p) :
    IsProPGroup p (ProPLamplighter p) ∧
      IsTopFG (ProPLamplighter p) ∧
      (∃ S : Finset (ProPLamplighter p), S.card ≤ 2 ∧
        closure ((Subgroup.closure (S : Set (ProPLamplighter p)) :
          Subgroup (ProPLamplighter p)) : Set (ProPLamplighter p)) = Set.univ) ∧
      IsClosed ((proPLamplighterBase p) : Set (ProPLamplighter p)) ∧
      IsProPGroup p (proPLamplighterBase p) ∧
      (∀ a ∈ proPLamplighterBase p, ∀ b ∈ proPLamplighterBase p, a * b = b * a) ∧
      augGrowthRate p (ProPLamplighter p) = 1 ∧
      augGrowthRate p (ProPLamplighter p ⧸ proPLamplighterBase p) = 1 ∧
      (∀ n : ℕ, 2 ≤ n → augCodim p (proPLamplighterBase p) n = ⊤) ∧
      augGrowthRate p (proPLamplighterBase p) = ⊤ := by
 have:Fact p.Prime:=⟨hp⟩;obtain⟨c,⟨S,m,l⟩,e,j,i⟩:=s1_a6 (p:=p)
 have d:=s1_aC c _ e
 exact⟨c,⟨S,l⟩,⟨S,m,l⟩,e,d,fun a g b h=>Subtype.ext (funext fun k=>
  ProPWreath.ext (funext fun z=>(by
   change(a.1 k).1 z*(b.1 k).1 ((a.1 k).2⁻¹*z)=(b.1 k).1 z*(a.1 k).1 ((b.1 k).2⁻¹*z)
   simp[g k,h k,mul_comm]))
   (by change(a.1 k).2*(b.1 k).2=(b.1 k).2*(a.1 k).2;simp[g k,h k])),
  j,le_antisymm ((s1_0 c (s1_aB c _ e) (f:=QuotientGroup.mk' _) continuous_quot_mk
   QuotientGroup.mk_surjective).2.trans_eq j) (s1_u _),fun _=>s1_K d i,s1_O d i⟩

/-- Discrete topological group instance on `ProPQuot p G N`. -/
instance instIsTopologicalGroupProPQuot {p : ℕ} {Γ : Type} [Group Γ] (N : PIndexNormal p Γ) :
    IsTopologicalGroup (ProPQuot p Γ N) :=
  let _ : DiscreteTopology (ProPQuot p Γ N) := ⟨rfl⟩
  { continuous_mul := continuous_of_discreteTopology
    continuous_inv := continuous_of_discreteTopology }

/-- Topological group instance on `FreeProP p d`. -/
instance instIsTopologicalGroupFreeProP (p d : ℕ) : IsTopologicalGroup (FreeProP p d) :=
  inferInstanceAs (IsTopologicalGroup (proPCompletionSubgroup p (FreeGroup (Fin d))))

/-- Normality of `H.topologicalClosure` in `FreeProP p d`. -/
instance instNormalTopClosureFreeProP {p d : ℕ} (K : Subgroup (FreeProP p d)) [K.Normal] :
    K.topologicalClosure.Normal := Subgroup.is_normal_topologicalClosure K

/-- The `i`-th canonical generator of `FreeProP p d`. -/
noncomputable def freeProPGen (p d : ℕ) (i : Fin d) : FreeProP p d :=
  ⟨fun N => QuotientGroup.mk (s := N.1) (FreeGroup.of i), fun _ _ _ => rfl⟩

/-- Pro-`p` free product `Z_p *_p C_p`. -/
def FreeProdZCp (p : ℕ) : Type := FreeProP p 2 ⧸
  (Subgroup.normalClosure ({freeProPGen p 2 1 ^ p} : Set (FreeProP p 2))).topologicalClosure

/-- Group instance on `FreeProdZCp p`. -/
noncomputable instance instGroupFreeProdZCp (p : ℕ) : Group (FreeProdZCp p) :=
  inferInstanceAs (Group (FreeProP p 2 ⧸
    (Subgroup.normalClosure ({freeProPGen p 2 1 ^ p} : Set (FreeProP p 2))).topologicalClosure))

/-- Quotient topology on `FreeProdZCp p`. -/
instance instTopologicalSpaceFreeProdZCp (p : ℕ) : TopologicalSpace (FreeProdZCp p) :=
  inferInstanceAs (TopologicalSpace (FreeProP p 2 ⧸
    (Subgroup.normalClosure ({freeProPGen p 2 1 ^ p} : Set (FreeProP p 2))).topologicalClosure))

/-- Pro-`3` free product `C_3 *_3 C_3`. -/
def FreeProdC3C3 : Type := FreeProP 3 2 ⧸ (Subgroup.normalClosure
  ({freeProPGen 3 2 0 ^ 3, freeProPGen 3 2 1 ^ 3} : Set (FreeProP 3 2))).topologicalClosure

/-- Group instance on `FreeProdC3C3`. -/
noncomputable instance instGroupFreeProdC3C3 : Group FreeProdC3C3 :=
  inferInstanceAs (Group (FreeProP 3 2 ⧸ (Subgroup.normalClosure
    ({freeProPGen 3 2 0 ^ 3, freeProPGen 3 2 1 ^ 3} : Set (FreeProP 3 2))).topologicalClosure))

/-- Quotient topology on `FreeProdC3C3`. -/
instance instTopologicalSpaceFreeProdC3C3 : TopologicalSpace FreeProdC3C3 :=
  inferInstanceAs (TopologicalSpace (FreeProP 3 2 ⧸ (Subgroup.normalClosure
    ({freeProPGen 3 2 0 ^ 3, freeProPGen 3 2 1 ^ 3} : Set (FreeProP 3 2))).topologicalClosure))

/-- Count of length-`m` binary words without `p` consecutive `1`s. -/
noncomputable def noRunCount (p m : ℕ) : ℕ :=
  Nat.card { w : Fin m → Fin 2 // ¬ List.IsInfix (List.replicate p 1) (List.ofFn w) }

/-- Fibonacci sequence `fibSeq n`. -/
def fibSeq : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => fibSeq n + fibSeq (n + 1)

section Slice2
open MonoidAlgebra FreeMonoid QuotientGroup Filter Finset Function Multiplicative
open Submodule (subset_span mem_sup mem_sup_left mem_sup_right add_mem_sup span_induction
 span_le smul_mem mapQ mul_induction_on)
open Submodule.Quotient (mk_eq_zero)
open Subgroup (normalClosure closure_le eq_bot_iff_forall relIndex_mul_index)
open ENNReal (ofReal_le_ofReal ofReal_natCast ofReal_one rpow_le_rpow)
open List (ofFn ofFn_get replicate append_assoc ext_get)
open Module (finrank)
open Finsupp (single_eq_of_ne single_eq_same)
open Fintype (ofFinite card_fun)
open Nat (card_eq_fintype_card card_prod cast_le sub_add_cancel)
open Real (sqrt)
open Quotient (exists_rep sound' ind inductionOn' inductionOn₃' out_eq)
section
variable {p : ℕ} {Γ : Type} [Group Γ]
private instance s2_aR (N : PIndexNormal p Γ) :DiscreteTopology (ProPQuot p Γ N):=⟨rfl⟩
private theorem s2_ag {n k : ℕ} (a : p.Prime) (h : n ∣ p ^ k) :∃ m,n=p^m:=
 let⟨m,_,e⟩:=(Nat.dvd_prime_pow a).mp h;⟨m,e⟩
private theorem s2_af {B : Type} [Group B] [Finite B] {k : ℕ} (a : p.Prime)
 (b : Nat.card B = p ^ k) (f : Γ →* B) :∃ m,f.ker.index=p^m:=
 s2_ag a (b▸(Nat.card_congr (quotientKerEquivRange f).toEquiv).symm ▸f.range.card_subgroup_dvd_card)
private theorem s2_D (a : p.Prime) (N : PIndexNormal p Γ) :Finite (Γ⧸N.1):=
 let⟨k,e⟩:=N.2.2;Nat.finite_of_card_ne_zero (e▸pow_ne_zero k a.ne_zero:N.1.index≠0)
private theorem s2_ar [Finite Γ] (g : Γ) :∃ k,g⁻¹=g^k:=by
 let _:=ofFinite Γ;exact⟨orderOf g-1,inv_eq_of_mul_eq_one_right<|by
  rw[←pow_succ',sub_add_cancel (orderOf_pos g),pow_orderOf_eq_one]⟩
private noncomputable def s2_m :Γ→*proPCompletionSubgroup p Γ:=
 ⟨⟨fun g=>⟨fun N=>mk (s:=N.1) g,fun _ _ _=>rfl⟩,rfl⟩,fun _ _=>rfl⟩
section
variable (N : PIndexNormal p Γ)
private noncomputable def s2_R :proPCompletionSubgroup p Γ→*ProPQuot p Γ N:=⟨⟨(·.1 N),rfl⟩,fun _
 _=>rfl⟩
private theorem s2_ao :Surjective (s2_R N):=fun q=>let⟨g,h⟩:=mk_surjective q;⟨s2_m g,h⟩
private noncomputable def s2_b:=(s2_R N).ker
private instance s2_r :(s2_b N).Normal:=(s2_R N).normal_ker
private theorem s2_w :IsOpen ((s2_b N):Set (proPCompletionSubgroup p Γ)):=
 (isOpen_discrete {(1:ProPQuot p Γ N)}).preimage ((continuous_apply N).comp continuous_subtype_val)
private noncomputable def s2_Z:=quotientKerEquivOfSurjective (s2_R N) (s2_ao N)
private theorem s2_ad :(s2_b N).index=N.1.index:=Nat.card_congr (s2_Z N).toEquiv
end
private theorem s2_W {N M : PIndexNormal p Γ} (h : N.1 ≤ M.1) :s2_b N≤s2_b M:=
 fun x (e:x.1 N=1)=>(x.2 N M h).symm.trans<|e.symm▸map_one (map N.1 M.1 (.id Γ) h)
private theorem s2_av (c : p.Prime) (A B : Subgroup Γ) [A.Normal] :
 (∃ k,A.index=p^k)→(∃ k,B.index=p^k)→∃ k,(A⊓B).index=p^k
 | ⟨a,u⟩,⟨b,v⟩=>s2_ag (k:=a+b) c<|by
  rw[←relIndex_mul_index (inf_le_right:A⊓B≤B),A.inf_relIndex_right B,pow_add,
   ←u,←v];exact Nat.mul_dvd_mul_right (A.relIndex_dvd_index_of_normal B) _
private def s2_ab (a : p.Prime) (N M : PIndexNormal p Γ) :PIndexNormal p Γ:=
 ⟨N.1⊓M.1,inferInstance,s2_av a N.1 M.1 N.2.2 M.2.2⟩
private theorem s2_E (c : p.Prime) {U : Set (proPCompletionSubgroup p Γ)} (j : IsOpen U)
 (k : 1 ∈ U) :∃ K:PIndexNormal p Γ,(s2_b K:Set _)⊆U:=by
 classical
 rcases isOpen_induced_iff.mp j with⟨V,i,rfl⟩;rcases isOpen_pi_iff.mp i 1 k with⟨I,f,g,b⟩
 rcases Finset.induction_on (motive:=fun s=>∃ K:PIndexNormal p Γ,∀ N∈s,K.1≤N.1) I
  ⟨⟨⊤,Subgroup.normal_top,0,by simp⟩,by simp⟩ (fun N _ _ ⟨K,h⟩=>⟨s2_ab c N K,fun M m=>
   (mem_insert.mp m).elim (· ▸ inf_le_left) fun m=>inf_le_right.trans (h M m)⟩) with⟨K,h⟩
 exact⟨K,fun x a=>b fun N m=>by
  have e:x.1 N=(1:proPCompletionSubgroup p Γ).1 N:=s2_W (h N m) a
  exact e.symm▸(g N m).2⟩
private theorem s2_am (x : proPCompletionSubgroup p Γ) (L : PIndexNormal p Γ) :
 ∃ g,x⁻¹*s2_m g∈s2_b L∧mk (s:=L.1) g=x.1 L:=
 let⟨g,h⟩:=mk_surjective (x.1 L)
 ⟨g,by change(x.1 L)⁻¹*_=1;have e:(s2_m g).1 L=x.1 L:=h;rw[e,inv_mul_cancel],h⟩
private theorem s2_3 (a : p.Prime) (x : proPCompletionSubgroup p Γ)
 (K M : PIndexNormal p Γ) :∃ g,x⁻¹*s2_m g∈s2_b M∧mk (s:=K.1) g=x.1 K:=
 let⟨g,l,e⟩:=s2_am x (s2_ab a K M)
 ⟨g,s2_W inf_le_right l,by rw[←x.2 (s2_ab a K M) K inf_le_left,←e];rfl⟩
private theorem s2_x (a : p.Prime) :IsProPGroup p (proPCompletionSubgroup p Γ):=by
 let P:=∀ N,ProPQuot p Γ N;have _:∀ N,Finite (ProPQuot p Γ N):=s2_D a
 have b:IsClosed ((proPCompletionSubgroup p Γ):Set P):=by
  rw[show ((proPCompletionSubgroup p Γ):Set P)=⋂(N) (M) (h:N.1≤M.1),
   {x:P | (map N.1 M.1 (.id Γ) h (x N):ProPQuot p Γ M)=x M} by
    ext;simp only[Set.mem_iInter];rfl]
  exact isClosed_iInter fun N=>isClosed_iInter fun M=>isClosed_iInter fun _=>
   @isClosed_eq (ProPQuot p Γ M) P _ _ _ _ _
    (continuous_of_discreteTopology.comp (continuous_apply N)) (continuous_apply M)
 refine⟨a,inferInstance,isCompact_iff_compactSpace.mp b.isCompact,inferInstance,
  fun _ u h=>let⟨K,s⟩:=s2_E a u h;⟨s2_b K,inferInstance,s2_w K,s⟩,fun H _ o=> ?_⟩
 rcases s2_E a o H.one_mem with⟨K,s⟩;rcases K.2.2 with⟨k,e⟩
 exact s2_ag a ⟨_,by rw[mul_comm,relIndex_mul_index (s:s2_b K≤H),s2_ad,e]⟩
private theorem s2_Q (a : p.Prime) :DenseRange (s2_m (p:=p) (Γ:=Γ)):=
 fun x=>mem_closure_iff.mpr fun _ u h=>
  let⟨K,s⟩:=s2_E a (u.preimage (continuous_const_mul x)) (by simpa using h)
  let⟨g,m,_⟩:=s2_am x K;⟨_,by simpa using s m,g,rfl⟩
private theorem s2_az (a : p.Prime) (H : Subgroup (proPCompletionSubgroup p Γ)) (j : H.Normal)
 (b : IsOpen (H : Set (proPCompletionSubgroup p Γ))) :∃ K:PIndexNormal p Γ,H=s2_b
  K∧H.index=K.1.index:=by
 let φ:=(mk' H).comp s2_m
 have i:Surjective φ:=fun q=>let⟨x,e⟩:=mk_surjective q;e ▸
  (s2_Q a).exists_mem_open (s:=mk' H ⁻¹' {mk x}) (by
   convert b.preimage (continuous_const_mul x⁻¹) using 1;ext;simp[QuotientGroup.eq,eq_comm])
   ⟨x,rfl⟩
 have c:φ.ker.index=H.index:=Nat.card_congr (quotientKerEquivOfSurjective φ i).toEquiv
 rcases(s2_x (Γ:=Γ) a).2.2.2.2.2 H j b with⟨k,n⟩
 let K:PIndexNormal p Γ:=⟨φ.ker,φ.normal_ker,k,c.trans n⟩
 rcases s2_E a b H.one_mem with⟨M,o⟩;refine⟨K,SetLike.ext fun x=> ?_,c.symm⟩
 rcases s2_3 a x K M with⟨g,l,e⟩;have m:=o l
 have f:mk (s:=K.1) g=1↔s2_m g∈H:=(eq_one_iff g).trans (eq_one_iff _)
 exact⟨fun h=>e.symm.trans (f.mpr (by simpa using H.mul_mem h m)),
  fun h=>by simpa using H.mul_mem (f.mp (e.trans h)) (H.inv_mem m)⟩
end
private theorem s2_T {α G : Type} [Group G] {f g : FreeGroup α →* G}
 (h : ∀ a, f (.of a) = g (.of a)) :f=g:=DFunLike.ext f g fun x=>
 FreeGroup.induction_on x (by simp) h (fun _ e=>by simp[e]) fun _ _ a b=>by simp[a,b]
private theorem s2_v {p d : ℕ} (a : p.Prime) :IsTopFG (FreeProP p d):=by
 classical
 exact⟨univ.image (freeProPGen p d),Set.eq_univ_of_forall fun x=>_root_.closure_mono
  (by rintro _ ⟨g,rfl⟩;exact FreeGroup.induction_on g (one_mem _)
       (fun i=>Subgroup.subset_closure (mem_coe.mpr (mem_image_of_mem _ (mem_univ i))))
       (fun _=>inv_mem) fun _ _=>mul_mem) (s2_Q a x)⟩
private theorem s2_O {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
 {H : Subgroup G} (h : IsOpen (H : Set G)) :IsClosed (H:Set G):=
 isOpen_compl_iff.mp<|isOpen_iff_forall_mem_open.mpr fun x n=>⟨(x⁻¹ * ·) ⁻¹' H,fun _ a b=>
  n (by simpa using H.mul_mem b (H.inv_mem a)),h.preimage (continuous_const_mul x⁻¹),
  by simp[H.one_mem]⟩
private theorem s2_aA {p : ℕ} {G : Type} [Group G] [TopologicalSpace G] (e : IsProPGroup p G)
 (R : Subgroup G) [R.Normal] (b : IsClosed (R : Set G)) :IsProPGroup p (G⧸R):=by
 rcases e with⟨hp,_,_,_,c,a⟩;have q:IsOpenQuotientMap (mk' R):=isOpenQuotientMap_mk
 refine⟨hp,inferInstance,Quotient.compactSpace,?_,fun _ u h=> ?_,fun N n o=>
  N.index_comap_of_surjective (f:=mk' R) mk_surjective ▸
   a _ (n.comap _) (o.preimage continuous_quot_mk)⟩
 · rw[t2_iff_isClosed_diagonal,←(q.prodMap q).isQuotientMap.isClosed_preimage,
    show Prod.map (mk' R) (mk' R) ⁻¹' Set.diagonal _=(fun u:G×G=>u.1⁻¹*u.2) ⁻¹' R
     by ext⟨_,_⟩;simp[QuotientGroup.eq]]
   exact b.preimage (continuous_fst.inv.mul continuous_snd)
 · rcases c _ (u.preimage continuous_quot_mk) h with⟨M,n,o,s⟩
   exact⟨M.map (mk' R),n.map _ mk_surjective,q.isOpenMap _ o,by rintro _ ⟨_,m,rfl⟩;exact s m⟩
private theorem s2_9 {A B : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
 (j : IsTopFG A) (f : A →* B) (e : Continuous f) (c : Surjective f) :IsTopFG B:=by
 classical
 rcases j with⟨S,i⟩;refine⟨S.image f,Set.eq_univ_of_forall fun b=>
  mem_closure_iff.mpr fun _ u g=> ?_⟩
 rcases c b with⟨a,rfl⟩
 rcases mem_closure_iff.mp (i.symm▸trivial:a∈_root_.closure (Subgroup.closure (S:Set A):Set A))
  _ (u.preimage e) g with⟨x,m,v⟩
 exact⟨f x,m,(Subgroup.map_le_iff_le_comap.mpr<|(closure_le _).mpr fun _ h=>
  Subgroup.subset_closure (by simpa using Set.mem_image_of_mem f (mem_coe.mpr h))) ⟨x,v,rfl⟩⟩
private theorem s2_s {p d : ℕ} (a : p.Prime) :IsProPGroup p (FreeProP p d):=s2_x a
private theorem s2_y {p d : ℕ} (a : p.Prime) (S : Set (FreeProP p d)) :
 IsProPGroup p (FreeProP p d⧸(normalClosure S).topologicalClosure) ∧
  IsTopFG (FreeProP p d⧸(normalClosure S).topologicalClosure):=
 ⟨s2_aA (s2_s a) _ isClosed_closure,s2_9 (s2_v a) (mk' _) continuous_quot_mk mk_surjective⟩
private theorem s2_0 {A B : Type} [Group A] [TopologicalSpace A] [CompactSpace A] [Group B]
 [TopologicalSpace B] [T2Space B] (e : A ≃* B) (a : Continuous e) :Continuous e.symm:=
 continuous_iff_isClosed.mpr fun F c=>by
  convert(c.isCompact.image a).isClosed;ext b
  exact⟨fun h=>⟨_,h,e.apply_symm_apply b⟩,fun⟨_,h,r⟩=>r▸by simpa using h⟩
private theorem s2_ac {R₁ R₂ : Type} [Ring R₁] [Ring R₂] (f : R₁ →+* R₂) (I₁ : Ideal R₁)
 (I₂ : Ideal R₂) (c : ∀ x ∈ I₁, f x ∈ I₂) :∀ m {x},x∈I₁^m→f x∈I₂^m
 | 0,_,_=>by change _∈(1:Ideal R₂);rw[Ideal.one_eq_top];trivial
 | m+1,_,h=>mul_induction_on (h:_∈I₁^m*I₁)
  (fun u a v b=>(map_mul f u v).symm▸Submodule.mul_mem_mul (s2_ac f I₁ I₂ c m a) (c v b))
  fun _ _ a b=>(map_add f ..).symm▸add_mem a b
private theorem s2_2 {p : ℕ} {A B : Type} [Group A] [Group B] (φ : A →* B) (x : (ZMod p)[A]) :
 finiteAugmentation p B (mapDomainRingHom (ZMod p) φ x)=finiteAugmentation p A x:=
 MonoidAlgebra.induction_linear x (by simp) (fun _ _ a b=>by rw[map_add,map_add,map_add,a,b])
  fun _ _=>by simp[finiteAugmentation,mapDomainRingHom]
private theorem s2_5 {p : ℕ} {A B : Type} [Group A] [Group B] (e : A ≃* B) (n : ℕ) :
 finiteAugCodim p A n=finiteAugCodim p B n:=by
 have l:∀{X Y:Type} [Group X] [Group Y] (δ:X≃*Y),finiteAugSubmodule p X n ≤
  (finiteAugSubmodule p Y n).comap (domCongr (ZMod p) (ZMod p) δ).toLinearMap:=fun δ _=>
  s2_ac (domCongr (ZMod p) (ZMod p) δ).toRingHom _ _ (fun y=>(s2_2 δ.toMonoidHom y).trans) n
 let f:=domCongr (ZMod p) (ZMod p) e
 exact LinearEquiv.finrank_eq (.ofLinearMap (mapQ _ _ f.toLinearMap (l e))
  (mapQ _ _ f.symm.toLinearMap (l e.symm))
  (LinearMap.ext fun z=>inductionOn' z fun x=>congrArg _ (f.right_inv x))
  (LinearMap.ext fun z=>inductionOn' z fun x=>congrArg _ (f.left_inv x)))
private theorem s2_an {p d : ℕ} (b : p.Prime) (S : Set (FreeProP p d)) (n : ℕ) :
 augCodim p (FreeProP p d⧸(normalClosure S).topologicalClosure) n =
  ⨆ K:{N:PIndexNormal p (FreeGroup (Fin d)) // ∀ s∈S,s.1 N=1},
   (finiteAugCodim p (FreeGroup (Fin d)⧸K.1.1) n:ENNReal):=by
 let R:Subgroup (FreeProP p d):=(normalClosure S).topologicalClosure
 refine(augCodim_eq_iSup_of_isTopFG (s2_y b S).1 (s2_y b S).2 n).trans ?_
 have c:∀ K:PIndexNormal p _,R≤s2_b K → @finiteAugCodim p ((FreeProP p d⧸R)⧸(s2_b K).map (mk' R))
   (@Quotient.group _ _ _ ((s2_r K).map _ mk_surjective)) n =
  finiteAugCodim p (_⧸K.1) n:=fun K a=>by
  let M:Subgroup (FreeProP p d):=s2_b K;have _:M.Normal:=s2_r K
  have _:=Subgroup.Normal.map ‹M.Normal› (mk' R) mk_surjective;let ψ:=map R M (.id _) a
  refine(s2_5 ((quotientMulEquivOfEq (SetLike.ext fun q=>let⟨g,e⟩:=mk_surjective q;e ▸
   ⟨fun h=>⟨g,(eq_one_iff g).mp h,rfl⟩,fun⟨_,y,h⟩=>(eq_one_iff g).mpr<|by
    simpa using M.mul_mem y (a (QuotientGroup.eq.mp h))⟩:ψ.ker=_).symm).trans
   (quotientKerEquivOfSurjective ψ fun q=>let⟨g,e⟩:=mk_surjective q;⟨mk g,e⟩)) n).trans
   (s2_5 (s2_Z K) n)
 refine le_antisymm (iSup_le fun U=> ?_) (iSup_le fun K=>by
  let M:Subgroup (FreeProP p d):=s2_b K.1;have _:M.Normal:=s2_r K.1
  exact le_iSup_of_le ⟨M.map (mk' R),‹M.Normal›.map _ mk_surjective,
   (isOpenQuotientMap_mk (N:=R)).isOpenMap _ (s2_w K.1)⟩ (cast_le.mpr (c K.1
    (closure_minimal (Subgroup.normalClosure_le_normal K.2) (s2_O (H:=M) (s2_w K.1)))).ge))
 rcases s2_az b (U.1.comap (mk' R)) (U.2.1.comap _) (U.2.2.preimage continuous_quot_mk) with⟨K,f,_⟩
 have a:R≤s2_b K:=f▸fun g h=>show mk g∈U.1 from (eq_one_iff g).mpr h▸U.1.one_mem
 have _:((s2_b K:Subgroup _).map (mk' R)).Normal:=(s2_r K).map (mk' R) mk_surjective
 exact le_iSup_of_le ⟨K,fun _ h=>a (Subgroup.le_topologicalClosure _
  (Subgroup.subset_normalClosure h))⟩ (cast_le.mpr ((s2_5 (quotientMulEquivOfEq
   (f▸Subgroup.map_comap_eq_self_of_surjective mk_surjective U.1).symm) n).trans (c K a)).le)
private noncomputable def s2_M {p d : ℕ} (a : p.Prime) (i : Fin d) (k : ℕ) :
 {K:PIndexNormal p (FreeGroup (Fin d)) // K.1.index=p^k}:=
 let φ:FreeGroup (Fin d)→*Multiplicative (ZMod (p^k)):=
  FreeGroup.lift fun j=>if j=i then .ofAdd 1 else 1
 have h:φ.ker.index=p^k:=by
  have _:NeZero (p^k):=⟨pow_ne_zero k a.ne_zero⟩
  refine(Nat.card_congr (quotientKerEquivOfSurjective φ fun z=>
   ⟨.of i^(toAdd z).val,?_⟩).toEquiv).trans (by simp[card_eq_fintype_card])
  rw[map_pow,show φ (.of i)= .ofAdd 1 by simp[φ],←ofAdd_nsmul,nsmul_eq_mul,mul_one,
   ZMod.natCast_zmod_val,ofAdd_toAdd]
 ⟨⟨φ.ker,φ.normal_ker,k,h⟩,h⟩
section
variable {p d : ℕ}
private theorem s2_q [hp : Fact (p.Prime)] (V : Type) [AddCommGroup V] [Module (ZMod p) V]
 [Finite V] :Nat.card V=p^finrank (ZMod p) V:=by
 classical
 have _:NeZero p:=⟨hp.out.ne_zero⟩
 let _:Field (ZMod p):={(inferInstance:CommRing (ZMod p)) with
  exists_pair_ne:=(ZMod.nontrivial_iff.mpr hp.out.ne_one).1,inv:=Inv.inv,
  inv_zero:=ZMod.inv_zero p,nnqsmul:=_,nnqsmul_def:=fun _ _=>rfl,qsmul:=_,
  qsmul_def:=fun _ _=>rfl,mul_inv_cancel:=fun a h=>by
   simpa[(hp.out.coprime_iff_not_dvd.mpr fun m=>h<|by
    rwa[←ZMod.natCast_zmod_val a,ZMod.natCast_eq_zero_iff]).symm.gcd_eq_one] using
     ZMod.mul_inv_eq_gcd a}
 rcases exists_linearIndependent (ZMod p) (Set.univ:Set V) with⟨s,_,sp,li⟩
 let _:=ofFinite V;let _:=ofFinite s;let b:=Module.Basis.mk li (by simp[sp])
 have c:Fintype.card V=p^Fintype.card s:=by
  rw[Fintype.card_congr b.equivFun.toEquiv,card_fun,ZMod.card]
 rw[card_eq_fintype_card,c,Module.finrank_eq_of_rank_eq<|le_antisymm
  (Module.rank_def (ZMod p) V▸ciSup_le fun a:{t:Set V // LinearIndepOn _ id t}=>by
   rw[Cardinal.mk_fintype];exact cast_le.mpr ((Nat.pow_le_pow_iff_right hp.out.one_lt).mp
    (by simpa[ZMod.card,c] using Fintype.card_le_of_injective
         (fun f:a.1→ZMod p=>∑ x,f x•x.1) fun f g h=>funext fun x=>sub_eq_zero.mp
         (Fintype.linearIndependent_iff.mp a.2.linearIndependent (f-g)
          (by simp[sub_smul,sum_sub_distrib,sub_eq_zero.mpr h]) x))))
  (Cardinal.mk_fintype s▸li.cardinal_le_rank)]
private theorem s2_au [hp : Fact (p.Prime)] (ι : Type) [Fintype ι] :
 finrank (ZMod p) (ι→ZMod p)=Fintype.card ι:=by
 have _:NeZero p:=⟨hp.out.ne_zero⟩;exact Nat.pow_right_injective hp.out.two_le
  ((s2_q (ι→ZMod p)).symm.trans (by rw[Nat.card_fun];simp[card_eq_fintype_card]))
private theorem s2_at [hp : Fact (p.Prime)] (V : Type) [AddCommGroup V] [Module (ZMod p) V]
 [Subsingleton V] :finrank (ZMod p) V=0:=
 Nat.pow_right_injective hp.out.two_le<|(s2_q V).symm.trans (Nat.card_of_subsingleton 0)
private theorem s2_aa [hp : Fact (p.Prime)] {V W : Type} [AddCommGroup V] [Module (ZMod p) V]
 [Finite V] [AddCommGroup W] [Module (ZMod p) W] (f : V →ₗ[ZMod p] W)
 (a : Surjective f) :finrank (ZMod p) W≤finrank (ZMod p) V:=by
 have _:Finite W:= .of_surjective f a;refine(Nat.pow_le_pow_iff_right hp.out.one_lt).mp ?_
 rw[←s2_q W,←s2_q V];exact Nat.card_le_card_of_surjective f a
private def s2_t (d M : ℕ):=Σ m:Fin M,Fin m.1→Fin d
private noncomputable instance s2_aS (d M : ℕ) :Fintype (s2_t d M):=
 inferInstanceAs (Fintype (Σ m:Fin M,Fin m.1→Fin d))
private instance s2_aQ (d : ℕ) :DecidableEq (FreeMonoid (Fin d)):=fun a b=>
 decidable_of_iff (a.toList=b.toList)
  ⟨fun h=>by rw[←ofList_toList a,←ofList_toList b,h],congrArg FreeMonoid.toList⟩
private def s2_g (w : FreeMonoid (Fin d)) : (ZMod p)[FreeMonoid (Fin d)] →ₗ[ZMod p]ZMod p:=
 ⟨⟨fun a=>a.coeff w,fun _ _=>rfl⟩,fun _ _=>rfl⟩
private noncomputable def s2_f (l : List (Fin d)) :(ZMod p)[FreeMonoid (Fin d)]:=single (ofList l) 1
private theorem s2_aH (a b : List (Fin d)) :s2_f (p:=p) a*s2_f b=s2_f (a ++ b):=by
 simp[s2_f,single_mul_single,ofList_append]
private noncomputable def s2_e (i : Fin d) :(ZMod p)[FreeMonoid (Fin d)]:=s2_f [i]
private def s2_c (m : ℕ) :Submodule (ZMod p) ((ZMod p)[FreeMonoid (Fin d)]):=
 {carrier:={a | ∀ w,w.toList.length<m→s2_g w a=0},zero_mem':=fun _ _=>rfl,
  add_mem':=fun a b w h=>by rw[map_add,a w h,b w h,add_zero],
  smul_mem':=fun _ _ a w h=>by rw[map_smul,a w h,smul_zero]}
private theorem s2_P {a b : ℕ} (h : a ≤ b) :s2_c (p:=p) (d:=d) b≤s2_c a:=
 fun _ x w l=>x w (l.trans_le h)
private theorem s2_B {m n : ℕ} {a b} (f : a ∈ s2_c (p := p) (d := d) m) (e : b ∈ s2_c n) :
 a*b∈s2_c (m+n):=fun w c=>by
 change(a*b).coeff w=0;rw[coeff_mul,Finsupp.sum,sum_eq_zero];intro u _
 rw[Finsupp.sum,sum_eq_zero];intro v _;split_ifs with h
 · rw[←h,toList_mul,List.length_append] at c
   exact(by omega:u.toList.length<m∨v.toList.length<n).elim
    (fun l=>by rw[show a.coeff u=0 from f u l,zero_mul])
    fun l=>by rw[show b.coeff v=0 from e v l,mul_zero]
 · rfl
private theorem s2_I (a : (ZMod p)[FreeMonoid (Fin d)]) :a∈s2_c 0:=
 fun _ h=>(Nat.not_lt_zero _ h).elim
private theorem s2_7 {m : ℕ} (a) {b} (h : b ∈ s2_c (p := p) (d := d) m) :a*b∈s2_c m:=by
 simpa using s2_B (s2_I a) h
private theorem s2_8 {m : ℕ} {a} (h : a ∈ s2_c (p := p) (d := d) m) (b) :a*b∈s2_c m:=by
 simpa using s2_B h (s2_I b)
private theorem s2_V (i : Fin d) :s2_e (p:=p) i∈s2_c 1:=fun _ h=>
 single_eq_of_ne fun e=>by rw[e] at h;simp at h
private theorem s2_ae {B : Type} [Ring B] [Module (ZMod p) B] (a : p.Prime) (x : B) (m : ℕ) :
 (1+x)^p^m=1+x^p^m:=by
 simp[(Commute.one_left x).add_pow_prime_pow_eq a m,show (p:B)=0 by
  rw[←nsmul_one p,←Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]]
section
variable (S : Set ((ZMod p)[FreeMonoid (Fin d)]))
private noncomputable def s2_L:=Submodule.span (ZMod p) {z | ∃ u∈S,∃ a b,z=a*u*b}
private theorem s2_aj {S : Set ((ZMod p)[FreeMonoid (Fin d)])} (c) {x}
 (h : x ∈ s2_L S) :c*x∈s2_L S:=span_induction
 (fun _ ⟨u,m,a,b,e⟩=>e▸subset_span ⟨u,m,c*a,b,by simp[mul_assoc]⟩)
 (by simp) (fun _ _ _ _ a b=>by rw[mul_add];exact add_mem a b)
 (fun r _ _ a=>mul_smul_comm r c _▸smul_mem _ r a) h
private noncomputable def s2_a (M : ℕ):=s2_L S⊔s2_c M
private theorem s2_S [hp : Fact (p.Prime)] (M : ℕ) :Finite (_⧸s2_a S M):=by
 classical
 have _:NeZero p:=⟨hp.out.ne_zero⟩;let J:=s2_a S M
 refine .of_surjective (fun f:s2_t d M→ZMod p=>J.mkQ (∑ w,f w•s2_f (ofFn w.2)))
  fun q=>inductionOn' q fun a=>MonoidAlgebra.induction_linear a ⟨0,by simp;rfl⟩
   (fun _ _ ⟨f,a⟩ ⟨g,b⟩=>⟨f+g,by
    simp only[Pi.add_apply,add_smul,sum_add_distrib,map_add,a,b];rfl⟩) fun u r=> ?_
 by_cases l:u.toList.length<M
 · let w:s2_t d M:=⟨⟨_,l⟩,u.toList.get⟩
   refine⟨fun v=>if v=w then r else 0,congrArg J.mkQ ?_⟩
   rw[sum_eq_single w (fun _ _ h=>by simp[h]) (by simp)]
   simp[s2_f,show ofFn w.2=u.toList from ofFn_get _,ofList_toList,smul_single]
 · exact⟨0,(by simp:J.mkQ _=0).trans ((mk_eq_zero J).mpr
    (mem_sup_right fun _ h=>single_eq_of_ne fun e=>by rw[e] at h;omega)).symm⟩
private noncomputable instance s2_aT (M : ℕ) :Ring (_⧸s2_a S M):=
 let J:=s2_a S M
 {(inferInstance:AddCommGroup (_⧸J)) with
  one:=Submodule.Quotient.mk 1,
  mul:=fun x y=>Quotient.liftOn₂' x y (fun a b=>Submodule.Quotient.mk (a*b))
   fun i c f g k j=>(Submodule.Quotient.eq J).mpr<|by
    have q:=fun{u v}(h:(Submodule.quotientRel J).r u v)=>
     (mem_sup (p:=s2_L S)).mp ((Submodule.Quotient.eq J).mp (sound' h))
    rcases q k,q j with⟨⟨_,w,_,s,n⟩,_,t,_,o,l⟩
    rw[show i*c-f*g=(i-f)*c+f*(c-g) by noncomm_ring,←n,←l,add_mul,mul_add]
    exact add_mem (add_mem_sup (span_induction
     (fun _ ⟨u,m,a,b,e⟩=>e▸subset_span ⟨u,m,a,b*c,by simp[mul_assoc]⟩)
     (by simp) (fun _ _ _ _ a b=>by rw[add_mul];exact add_mem a b)
     (fun r _ _ a=>smul_mul_assoc r _ c▸smul_mem _ r a) w) (s2_8 s _))
     (add_mem_sup (s2_aj _ t) (s2_7 _ o)),
  zero_mul:=ind fun _=>congrArg _ (zero_mul _),mul_zero:=ind fun _=>congrArg _ (mul_zero _),
  one_mul:=ind fun _=>congrArg _ (one_mul _),mul_one:=ind fun _=>congrArg _ (mul_one _),
  mul_assoc:=fun x y z=>inductionOn₃' x y z fun _ _ _=>congrArg _ (mul_assoc ..),
  left_distrib:=fun x y z=>inductionOn₃' x y z fun _ _ _=>congrArg _ (mul_add ..),
  right_distrib:=fun x y z=>inductionOn₃' x y z fun _ _ _=>congrArg _ (add_mul ..)}
private noncomputable def s2_i (M : ℕ) :(ZMod p)[FreeMonoid (Fin d)]→+*(_⧸s2_a S M):=
 {toFun:=Submodule.Quotient.mk,map_one':=rfl,map_mul':=fun _ _=>rfl,
  map_zero':=rfl,map_add':=fun _ _=>rfl}
private noncomputable def s2_H (a : p.Prime) (M : ℕ) (x) (c : x ∈ s2_c (p := p) (d := d) 1) :
 (_⧸s2_a S M)ˣ:=
 let u:=1+s2_i S M x
 have e:∀ k,x^k∈s2_c k:=fun k=>Nat.recOn k (s2_I 1) fun k i=>pow_succ x k▸s2_B i c
 have h:u^p^M=1:=by
  rw[s2_ae a,←map_pow,show s2_i S M _=0 from (mk_eq_zero _).mpr
   (mem_sup_right (s2_P (Nat.lt_pow_self a.one_lt).le (e _))),add_zero]
 have b:=Nat.one_le_pow M p a.pos
 ⟨u,u^(p^M-1),by rw[←pow_succ',sub_add_cancel b,h],by rw[←pow_succ,sub_add_cancel b,h]⟩
section
variable (hp : p.Prime) (N : ℕ)
private noncomputable def s2_d :FreeGroup (Fin d)→*(_⧸s2_a S (N+1))ˣ:=
 FreeGroup.lift fun i=>s2_H S hp (N+1) (s2_e i) (s2_V i)
private noncomputable def s2_aG :Subgroup (_⧸s2_a S (N+1))ˣ:=
 let V:=(s2_c 1).map (s2_a S (N+1)).mkQ
 have m:∀{a b:_⧸s2_a S (N+1)},a-1∈V→b-1∈V→a*b-1∈V:=
  fun⟨x,u,e⟩ ⟨y,v,f⟩=>⟨x+y+x*y,add_mem (add_mem u v) (s2_7 x v),by
   change s2_i S _ _=_;rw[eq_add_of_sub_eq' e.symm,eq_add_of_sub_eq' f.symm,
    map_add,map_add,map_mul];noncomm_ring⟩
 {carrier:={u | u.1-1∈V},one_mem':=⟨0,zero_mem _,by simp⟩,mul_mem':=m,
  inv_mem':=fun{u}h=>by
   have _:Fact p.Prime:=⟨hp⟩;have _:=s2_S S (N+1);rcases s2_ar u with⟨k,e⟩
   exact e▸Nat.recOn (motive:=fun k=>(u^k).1-1∈V) k ⟨0,zero_mem _,by simp⟩
    fun _ i=>by rw[pow_succ,Units.val_mul];exact m i h}
private theorem s2_aF (g) :s2_d S hp N g∈s2_aG S hp N:=
 FreeGroup.induction_on g (one_mem _) (fun i=>⟨s2_e i,s2_V i,by simp[s2_d,s2_H];rfl⟩)
  (fun _ h=>(map_inv (s2_d S hp N) _).symm▸inv_mem h)
  fun _ _ a b=>(map_mul (s2_d S hp N) ..).symm▸mul_mem a b
private noncomputable def s2_l :PIndexNormal p (FreeGroup (Fin d)):=
 ⟨(s2_d S hp N).ker,MonoidHom.normal_ker _,by
  have _:Fact p.Prime:=⟨hp⟩;let J:=s2_a S (N+1);have _:=s2_S S (N+1)
  rw[show (s2_d S hp N).ker=((s2_d S hp N).codRestrict _ (s2_aF S hp N)).ker by ext;simp]
  exact s2_af hp ((Nat.card_congr (⟨fun u=>⟨u.1.1-1,u.2⟩,fun v=>⟨s2_H S hp _ _ v.2.choose_spec.1,
    show 1+J.mkQ _-1∈_ by rw[add_sub_cancel_left,v.2.choose_spec.2];exact v.2⟩,
   fun u=>Subtype.ext (Units.ext (show 1+J.mkQ _=u.1.1 by rw[u.2.choose_spec.2,add_sub_cancel])),
   fun v=>Subtype.ext (show 1+J.mkQ _-1=v.1 by
    rw[add_sub_cancel_left,v.2.choose_spec.2])⟩:s2_aG S hp N ≃ (s2_c 1).map J.mkQ)).trans
   (s2_q _)) _⟩
private noncomputable def s2_h : (ZMod p)[FreeGroup (Fin d)⧸(s2_l S hp N).1]→+*(_⧸s2_a S (N+1)):=
 let J:=s2_a S (N+1)
 let q:=(Units.coeHom (_⧸J)).comp (QuotientGroup.lift _ (s2_d S hp N) fun _ h=>h)
 liftNCRingHom
  {toFun:=(· • 1),map_one':=one_smul _ _,map_zero':=zero_smul _ _,
   map_add':=fun r s=>add_smul r s 1,map_mul':=fun r s=>show (r*s)•J.mkQ 1 =
    J.mkQ ((r•1)*(s•1)) by rw[smul_mul_assoc,mul_smul_comm,mul_one,smul_smul];rfl}
  q fun r b=>inductionOn' (q b) fun a=>show J.mkQ ((r•1)*a)=J.mkQ (a*(r•1))
   by rw[smul_mul_assoc,one_mul,mul_smul_comm,mul_one]
private theorem s2_1 (g) (r : ZMod p) : s2_h S hp N (single (mk g) r)=r•(s2_d S hp N g).1:=by
 rcases exists_rep (s2_d S hp N g).1 with⟨a,b⟩
 refine Eq.trans (by delta s2_h;exact liftNCRingHom_single _ _ _ (mk (s:=(s2_l S hp N).1) g) r) ?_
 change r•(1:_⧸s2_a S (N+1))*(s2_d S hp N g).1=r•(s2_d S hp N g).1;rw[←b];exact show (s2_a S
  (N+1)).mkQ ((r•1)*a) =r•(s2_a S (N+1)).mkQ a by rw[smul_mul_assoc,one_mul,map_smul]
private theorem s2_aE (r : ZMod p) (z) :s2_h S hp N (r•z)=r•s2_h S hp N z:=
 MonoidAlgebra.induction_linear z (by simp) (fun _ _ a b=>by simp[smul_add,a,b]) fun q s=>
  let⟨g,e⟩:=mk_surjective q;e▸by simp[smul_single,s2_1,mul_smul]
private theorem s2_ak :∀ m {z},z∈finiteAugIdeal p (_⧸(s2_l S hp N).1)^m →
 s2_h S hp N z∈(s2_c m).map (s2_a S (N+1)).mkQ
 | 0,z,_=>let⟨a,e⟩:=exists_rep (s2_h S hp N z);⟨a,s2_I a,e⟩
 | m+1,z,f=>by
  let Q:=_⧸(s2_l S hp N).1;let A:=finiteAugmentation p Q
  refine mul_induction_on (f:z∈finiteAugIdeal p Q^m*finiteAugIdeal p Q)
   (fun u i v h=> ?_) fun _ _ a b=>(map_add (s2_h S hp N) ..).symm▸add_mem a b
  rcases s2_ak m i with⟨a,k,n⟩
  have c:s2_h S hp N (v-single 1 (A v))∈(s2_c 1).map (s2_a S (N+1)).mkQ:=
   MonoidAlgebra.induction_linear v (by simp) (fun x y a b=>by
    rw[show x+y-single 1 (A (x+y))=x-single 1 (A x)+(y-single 1 (A y)) by
     simp[single_add];abel,map_add];exact add_mem a b) fun q r=>by
    rcases mk_surjective q with⟨g,rfl⟩
    rw[show single (mk g:Q) r-single 1 (A (single (mk g) r))=r•(single (mk g:Q) 1-1)
     by simp[A,finiteAugmentation,smul_sub,one_def],s2_aE,map_sub,map_one,s2_1,
     one_smul];exact smul_mem _ r (s2_aF S hp N g)
  rw[show A v=0 from h,single_zero,sub_zero] at c;rcases c with⟨b,j,l⟩
  exact⟨a*b,s2_B k j,by change s2_i S _ _=_;rw[map_mul,map_mul];exact congrArg₂ _ n l⟩
private theorem s2_aD :finrank (ZMod p) (_⧸s2_a S (N+1)) ≤
 finiteAugCodim p (_⧸(s2_l S hp N).1) (N+1):=by
 have _:Fact p.Prime:=⟨hp⟩;let Q:=_⧸(s2_l S hp N).1;have _:=s2_D hp (s2_l S hp N)
 have _:Finite ((ZMod p)[Q]):= .of_equiv _
  (Finsupp.equivFunOnFinite.symm.trans ⟨(⟨·⟩),(·.coeff),fun _=>rfl,fun _=>rfl⟩)
 let α:(ZMod p)[Q] →ₗ[ZMod p]_:=⟨⟨s2_h S hp N,map_add _⟩,s2_aE S hp N⟩
 have _:Finite (_⧸finiteAugSubmodule p Q (N+1)):=
  .of_surjective _ (Submodule.Quotient.mk_surjective _)
 refine s2_aa ((finiteAugSubmodule p Q (N+1)).liftQ α fun _ h=>
  let⟨_,a,e⟩:=s2_ak S hp N (N+1) h
  e.symm.trans ((mk_eq_zero _).mpr (mem_sup_right a)))<|
  ind fun a=> ?_
 suffices ∃ z,α z=(s2_a S (N+1)).mkQ a from let⟨z,h⟩:=this;⟨Submodule.Quotient.mk z,h⟩
 refine MonoidAlgebra.induction_linear a ⟨0,map_zero α⟩
  (fun _ _ ⟨u,a⟩ ⟨v,b⟩=>⟨u+v,by rw[map_add,a,b,map_add]⟩) fun u r=> ?_
 rcases List.recOn (motive:=fun l=>∃ z,s2_h S hp N z=s2_i S _ (s2_f l)) u.toList
  ⟨1,map_one _⟩ (fun i l ⟨z,e⟩=>⟨(single (mk (.of i)) 1-1)*z,by
   rw[map_mul,map_sub,map_one,s2_1,one_smul,e,show (s2_d S hp N (.of i)).1-1 =
    s2_i S _ (s2_e i) by simp[s2_d,s2_H],←map_mul,s2_e,s2_aH];rfl⟩) with⟨z,e⟩
 exact⟨r•z,(map_smul α r z).trans<|(congrArg (r • ·) e).trans<|
  (map_smul (s2_a S _).mkQ r _).symm.trans<|congrArg _ (by simp[s2_f,ofList_toList])⟩
end
end
end
private theorem s2_aK {p d N : ℕ} (o : p.Prime) (Q : Type) [Group Q] [Finite Q]
 (q : Fin d → Q) (s : Subgroup.closure (Set.range q) = ⊤) (P : List (Fin d) → Prop)
 [DecidablePred P] (b : ∀ l, ¬ P l → (l.map fun i => single (q i) (1 : ZMod p) - 1).prod = 0) :
 finiteAugCodim p Q (N+1)≤Fintype.card {w:s2_t d (N+1) // P (ofFn w.2)}:=by
 classical
 have _:Fact p.Prime:=⟨o⟩;let x:Fin d→(ZMod p)[Q]:=fun i=>single (q i) 1-1
 have C:∀ l:List (Fin d),(l.map x).prod∈finiteAugIdeal p Q^l.length:=fun l=>
  List.reverseRecOn l (by change 1∈(1:Ideal _);rw[Ideal.one_eq_top];trivial) fun _ i h=>by
   rw[List.map_append,List.prod_append,List.length_append,List.map_singleton,List.prod_singleton]
   exact Submodule.mul_mem_mul h
    (by simp[x,finiteAugIdeal,finiteAugmentation]:x i∈finiteAugIdeal p Q)
 let I:={w:s2_t d (N+1) // P (ofFn w.2)};let v:I→_:=fun w=>((ofFn w.1.2).map x).prod
 let f:(I→ZMod p)→ₗ[ZMod p]_:=⟨⟨fun c=>∑ w,c w•v w,
  fun _ _=>by simp[add_smul,sum_add_distrib]⟩,fun _ _=>by simp[smul_sum,mul_smul]⟩
 let W:=f.range⊔finiteAugSubmodule p Q (N+1)
 have m:∀ w,v w∈f.range:=fun w=>⟨Pi.single w 1,
  (sum_eq_single w (fun _ _ h=>by simp[h]) (by simp)).trans (by simp)⟩
 have n:∀ l:List (Fin d),(l.map x).prod∈W:=fun l=>if F:l.length<N+1 then
  if E:P l then mem_sup_left<|
   (show v ⟨⟨⟨_,F⟩,l.get⟩,by rwa[ofFn_get]⟩=(l.map x).prod by simp only[v,ofFn_get])▸m _
  else(b l E).symm▸zero_mem W
  else mem_sup_right (Ideal.pow_le_pow_right (by omega) (C l))
 have j:∀{u t:Q},(∀ a∈W,single u 1*a∈W)→(∀ a∈W,single t 1*a∈W) →
  ∀ a∈W,single (u*t) 1*a∈W:=fun u t a h=>by
  rw[←one_mul (1:ZMod p),←single_mul_single,mul_assoc];exact u _ (t a h)
 let H:Subgroup Q:=
  {carrier:={g | ∀ a∈W,single g 1*a∈W},one_mem':=fun a h=>by rwa[←one_def,one_mul],
   mul_mem':=j,inv_mem':=fun{g}u=>let⟨k,e⟩:=s2_ar g;e▸Nat.recOn
    (motive:=fun k=>∀ a∈W,single (g^k) 1*a∈W) k
    (fun a h=>by rwa[pow_zero,←one_def,one_mul]) fun _ i=>pow_succ g _▸j i u}
 have D:H=⊤:=eq_top_iff.mpr<|s▸(closure_le _).mpr (by
  rintro _ ⟨i,rfl⟩ _ h;rcases mem_sup.mp h with⟨_,⟨c,rfl⟩,z,b,rfl⟩
  rw[mul_add];refine add_mem ?_ (mem_sup_right (Ideal.mul_mem_left _ _ b))
  change single (q i) 1*∑ w,c w•v w∈W;rw[mul_sum]
  refine sum_mem fun w _=>mul_smul_comm (c w) (single (q i) 1) (v w)▸W.smul_mem _ ?_
  rw[show single (q i) 1*v w=v w+((i :: ofFn w.1.2).map x).prod by simp[v,x,sub_mul]]
  exact add_mem (mem_sup_left (m w)) (n _))
 rw[←s2_au (p:=p) I];refine s2_aa ((finiteAugSubmodule p Q (N+1)).mkQ.comp f)<|ind fun a=> ?_
 have y:a∈W:=MonoidAlgebra.induction_linear a (zero_mem W) (fun _ _=>W.add_mem)
  fun g r=>by simpa[smul_single] using W.smul_mem r ((D.symm▸trivial:g∈H) 1 (n []))
 rcases mem_sup.mp y with⟨_,⟨c,rfl⟩,z,b,rfl⟩
 exact⟨c,by
  let π:=(finiteAugSubmodule p Q (N+1)).mkQ;change π (f c)=π (f c+z)
  rw[map_add,show π z=0 from (mk_eq_zero _).mpr b,add_zero]⟩
private theorem s2_6 {p d : ℕ} (c : p.Prime) (R : Set (Fin d)) (n : ℕ) :
 augCodim p (FreeProP p d⧸(normalClosure
  ((freeProPGen p d · ^ p) '' R)).topologicalClosure) n=∑ m∈range n,(Nat.card
   {v:Fin m→Fin d // ∀ i∈R,¬ .replicate p i <:+: ofFn v}:ENNReal):=by
 classical
 have _:Fact p.Prime:=⟨c⟩;rw[s2_an c _ n]
 let P:List (Fin d)→Prop:=fun l=>∀ i∈R,¬ .replicate p i <:+: l
 cases n with
 | zero=>
  have z:∀ Q [Group Q],finiteAugCodim p Q 0=0:=fun Q _=> @s2_at p _ _ _ _
   (Submodule.Quotient.subsingleton_iff.mpr (eq_top_iff.mpr fun _ _=>by
    change _∈(1:Ideal _);rw[Ideal.one_eq_top];trivial))
  simp[z]
 | succ N=>
  have cW:Fintype.card {w:s2_t d (N+1) // P (ofFn w.2)} =
   ∑ m∈range (N+1),Fintype.card {v:Fin m→Fin d // P (ofFn v)}:=by
   rw[←Fin.sum_univ_eq_sum_range,←Fintype.card_sigma]
   exact Fintype.card_congr ⟨fun⟨⟨m,v⟩,h⟩=>⟨m,v,h⟩,fun⟨m,v,h⟩=>⟨⟨m,v⟩,h⟩,fun _=>rfl,fun _=>rfl⟩
  simp_rw[card_eq_fintype_card];rw[←Nat.cast_sum,←cW];let S:=s2_f (p:=p) '' (replicate p '' R)
  refine le_antisymm (iSup_le fun⟨K,u⟩=>cast_le.mpr ?_)
   (le_iSup_of_le ⟨s2_l S c N,?_⟩ (cast_le.mpr (le_trans ?_ (s2_aD S c N))))
  · have _:=s2_D c K;refine s2_aK c _ _ (eq_top_iff.mpr fun q _=>by
     rcases mk_surjective q with⟨g,rfl⟩;exact FreeGroup.induction_on g (one_mem _)
      (fun i=>Subgroup.subset_closure ⟨i,rfl⟩) (fun _ h=>by rw[mk_inv];exact inv_mem h)
      fun _ _ a b=>by rw[mk_mul];exact mul_mem a b) P fun l h=> ?_
    simp only[P,not_forall,Classical.not_not] at h;rcases h with⟨i,m,s,t,rfl⟩
    simp only[List.map_append,List.prod_append,List.map_replicate,List.prod_replicate]
    have j:=s2_ae c (single (mk (s:=K.1) (.of i)) (1:ZMod p)-1) 1
    rw[pow_one,add_sub_cancel,single_pow,one_pow,show mk (s:=K.1) (.of i)^p=1 from
     u _ ⟨i,m,rfl⟩,←one_def] at j
    rw[add_left_cancel (j.symm.trans (add_zero 1).symm),mul_zero,zero_mul]
  · rintro _ ⟨i,m,rfl⟩;change mk (s:=(s2_l S c N).1) (.of i)^p=1
    have C:∀ k,s2_e (p:=p) i^k=s2_f (.replicate k i):=fun k=>Nat.recOn k rfl
     fun k e=>by rw[pow_succ,e,s2_e,s2_aH,List.replicate_succ']
    have p1:=s2_ae c (s2_i S (N+1) (s2_e i)) 1;rw[pow_one] at p1
    rw[←mk_pow,eq_one_iff];refine Units.ext (show (s2_d S c N (.of i^p)).1=1 by
     rw[map_pow,Units.val_pow_eq_pow_val,show (s2_d S c N (.of i)).1=1+s2_i S _ (s2_e i)
      by simp[s2_d,s2_H],p1,←map_pow,C,show s2_i S _ _=0 from
      (mk_eq_zero _).mpr (mem_sup_left (subset_span ⟨_,⟨_,⟨i,m,rfl⟩,rfl⟩,1,1,by simp⟩)),add_zero])
  · let I:={w:s2_t d (N+1) // P (ofFn w.2)}
    let J:=s2_a S (N+1);have _:=s2_S S (N+1);rw[←s2_au (p:=p) I]
    refine s2_aa (J.liftQ (LinearMap.pi fun w:I=>s2_g (ofList (ofFn w.1.2)))<|
     sup_le (span_le.mpr<|by
      rintro _ ⟨_,⟨_,⟨i,o,rfl⟩,rfl⟩,a,b,rfl⟩;refine funext fun w=> ?_
      change s2_g _ (a*s2_f _*b)=0
      exact MonoidAlgebra.induction_linear a (by simp) (fun _ _ x y=>by simp[add_mul,x,y])
       fun α _=>MonoidAlgebra.induction_linear b (by simp)
        (fun _ _ x y=>by simp[mul_add,x,y]) fun β _=>by
         simp only[s2_f,single_mul_single];exact single_eq_of_ne fun h=>
          w.2 i o ⟨α.toList,β.toList,by simpa[toList_mul] using congrArg FreeMonoid.toList h.symm⟩)
     fun _ h=>funext fun w=>h _ (by simp[w.1.1.2])) fun f=>
     ⟨J.mkQ (∑ v:I,f v•s2_f (ofFn v.1.2)),funext fun w=> ?_⟩
    change s2_g _ (∑ v:I,_)=f w;rw[map_sum,sum_eq_single w (fun v _ h=> ?_) (by simp)]
    · rw[map_smul,show s2_g _ (s2_f _)=1 from single_eq_same,smul_eq_mul,mul_one]
    · refine(map_smul ..).trans (mul_eq_zero_of_right _ (single_eq_of_ne fun e=>h ?_))
      rcases v,w with⟨⟨⟨⟨m,_⟩,x⟩,_⟩,⟨⟨⟨n,_⟩,y⟩,_⟩⟩
      have l:ofFn x=ofFn y:=by simpa using congrArg FreeMonoid.toList e.symm
      obtain rfl:m=n:=by simpa using congrArg List.length l
      exact Subtype.ext (Sigma.ext (Fin.ext rfl) (heq_of_eq (List.ofFn_injective l)))
private theorem s2_C {p d : ℕ} (a : p.Prime) (n : ℕ) :
 augCodim p (FreeProP p d) n=∑ j∈range n,(d:ENNReal)^j:=by
 let S:=(freeProPGen p d · ^ p) '' (∅:Set (Fin d))
 have _:=(s2_s (d:=d) a).2.2.2.1;have _:=(s2_y a S).1.2.2.1
 let R:Subgroup (FreeProP p d):=(normalClosure S).topologicalClosure;have _:R.Normal:=inferInstance
 let e:=(quotientMulEquivOfEq ((eq_bot_iff_forall R).mpr fun _ h=>closure_minimal
  (by simp[S]) (isClosed_singleton (x:=(1:FreeProP p d))) h)).trans quotientBot
 have b:Continuous e:=(isOpenQuotientMap_mk (N:=R)).isQuotientMap.continuous_iff.mpr continuous_id
 refine((augGrowthRate_congr_of_mulEquiv e b (s2_0 e b)).1 n).symm.trans
  ((s2_6 a ∅ n).trans (sum_congr rfl fun _ _=> ?_))
 rw[Nat.card_congr (Equiv.subtypeUnivEquiv (by simp)),card_eq_fintype_card];simp
private theorem s2_X :∀{f:ℕ→ENNReal} {α a b:ℝ},1≤α→0<a→0<b→(∀ᶠ n in atTop,.ofReal (a*α^n)≤f n)→(∀ᶠ n
 in atTop,f n≤ .ofReal (b*α^n))→
 limsup (fun n:ℕ=>f n^(1/(n:ℝ))) atTop= .ofReal α:=fun{f}{α}{a}{b}e o m lo l=>by
 have k:0<α:=one_pos.trans_le e
 have i:∀{c:ℝ},0<c→limsup (fun n:ℕ=>ENNReal.ofReal (c*α^n)^(1/(n:ℝ)))
  atTop= .ofReal α:=fun{c}g=>Tendsto.limsup_eq<|by
  have j:=Real.continuous_exp.continuousAt.tendsto.comp
   ((tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
    Tendsto (fun n:ℕ=>(1:ℝ)/n) _ _).const_mul (Real.log c))
  rw[mul_zero,Real.exp_zero] at j
  refine((ENNReal.continuous_ofReal.tendsto α).comp
   (by simpa using (j.congr fun _=>(Real.rpow_def_of_pos g _).symm).mul_const α)).congr'
   ((eventually_ge_atTop 1).mono fun n hn=> ?_)
  simp only[comp_apply,one_div]
  rw[ENNReal.ofReal_rpow_of_pos (mul_pos g (pow_pos k n)),Real.mul_rpow g.le (by positivity),
   ←Real.rpow_natCast,←Real.rpow_mul k.le,mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
   Real.rpow_one]
 exact le_antisymm (i m▸limsup_le_limsup (l.mono fun _ h=>rpow_le_rpow h (by positivity)))
  (i o▸limsup_le_limsup (lo.mono fun _ h=>rpow_le_rpow h (by positivity)))
private theorem s2_ai :∀{a:ℕ→ℕ} {f:ℕ→ENNReal} {α K:ℝ},1<α→0<K→(∀ n,f n=∑ m∈range n,(a m:ENNReal))→(∀
 m,1≤m→α^m≤a m*α)→(∀ m,(a m:ℝ)≤K*α^m)→
 limsup (fun n:ℕ=>f n^(1/(n:ℝ))) atTop= .ofReal α:=fun{a}{f}{α}{K}b e i lo h=>by
 have g:0<α:=one_pos.trans b
 have c:∀ n,f n= .ofReal (∑ m∈range n,(a m:ℝ)):=fun n=>by
  rw[i n,ENNReal.ofReal_sum_of_nonneg fun _ _=>by positivity];simp
 refine s2_X b.le (by positivity:0<(α^2)⁻¹) (div_pos e (sub_pos.mpr b))
  ((eventually_ge_atTop 2).mono fun n hn=> ?_) ((eventually_ge_atTop 1).mono fun n _=> ?_)
 · rcases Nat.exists_eq_succ_of_ne_zero (by omega:n≠0) with⟨m,rfl⟩
   rw[c];refine ofReal_le_ofReal (le_trans ?_ (single_le_sum (f:=fun j=>(a j:ℝ))
    (fun _ _=>by positivity) (mem_range.mpr m.lt_succ_self)))
   rw[inv_mul_le_iff₀ (pow_pos g 2),pow_succ,sq];nlinarith[lo m (by omega),pow_pos g m]
 · rw[c];refine ofReal_le_ofReal ((sum_le_sum fun m _=>h m).trans ?_)
   rw[←mul_sum,geom_sum_eq b.ne',div_mul_eq_mul_div,mul_div_assoc]
   exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by linarith)) e.le
private theorem s2_J {p d : ℕ} (c : p.Prime) (hd : 1 ≤ d) : augGrowthRate p (FreeProP p d)=d:=by
 by_cases f:2≤d
 · exact(s2_ai (a:=(d ^ ·)) (α:=d) (K:=1) (by exact_mod_cast f) one_pos
    (fun n=>by simpa using s2_C c n) (fun _ _=>by
     push_cast;exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hd))
    fun _=>by simp).trans (ofReal_natCast d)
 · obtain rfl:d=1:=by omega
   refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε _ _=> ?_) ?_
   · let e:ℝ:=(min ε 1:NNReal);have b:0<e:=by positivity
     refine((limsup_le_limsup ((eventually_ge_atTop 1).mono fun n _=>rpow_le_rpow (by
      rw[s2_C c n,show (∑ _∈range n,((1:ℕ):ENNReal)^_)= .ofReal n by simp]
      exact ofReal_le_ofReal ((le_inv_mul_iff₀ b).mpr
       (by linarith[one_add_mul_le_pow (by linarith:(-2:ℝ)≤e) n]))) (by positivity))).trans
      (s2_X (α:=1+e) (by linarith) (inv_pos.mpr b) (inv_pos.mpr b)
       (.of_forall fun _=>le_rfl) (.of_forall fun _=>le_rfl)).le).trans ?_
     rw[Nat.cast_one,ENNReal.ofReal_add zero_le_one b.le,ofReal_one,
      ENNReal.ofReal_coe_nnreal];exact add_le_add le_rfl (ENNReal.coe_le_coe.mpr (min_le_left ..))
   · rw[Nat.cast_one,←show limsup (fun n:ℕ=>(1:ENNReal)^(1/(n:ℝ))) atTop=1 by
      simp[ENNReal.one_rpow]]
     exact limsup_le_limsup ((eventually_ge_atTop 1).mono fun n h=>
      rpow_le_rpow (by rw[s2_C c n];simpa using h) (by positivity))
private def s2_al (A B : Type):=A×B
private theorem s2_aM {d : ℕ} (hd : 1 ≤ d) (K : Subgroup (FreeGroup (Fin d))) [K.Normal]
 [K.FiniteIndex] :Nonempty (K≃*FreeGroup (Fin (1+K.index*(d-1)))):=by
 classical
 have _:IsFreeGroup K:=subgroupIsFreeOfIsFree K;let q:=IsFreeGroup.toFreeGroup K
 let ι:=IsFreeGroup.Generators K;let Q:=_⧸K;let _:=ofFinite Q
 let Z:=ZMod 2;let c:=mk' K;let t:Q→_:=fun x=>if x=1 then 1 else x.out
 have s:∀ x,c (t x)=x:=fun x=>by by_cases h:x=1<;>simp[t,c,h,out_eq]
 let J:=s2_al Q (Q→Z)
 let _:Group J:=
  {mul:=fun u v=>(u.1*v.1,fun x=>u.2 x+v.2 (x*u.1)),one:=(1,0),
   inv:=fun u=>(u.1⁻¹,fun x=> -u.2 (x*u.1⁻¹)),
   mul_assoc:=fun u v w=>Prod.ext (mul_assoc ..) (funext fun x=>(add_assoc (u.2 x) _ _).trans
    (congrArg (fun z=>u.2 x+(v.2 _+w.2 z)) (mul_assoc x u.1 v.1).symm)),
   one_mul:=fun u=>Prod.ext (one_mul _) (funext fun x=>(zero_add (u.2 (x*1))).trans
    (by rw[mul_one])),
   mul_one:=fun _=>Prod.ext (mul_one _) (funext fun _=>add_zero _),
   inv_mul_cancel:=fun _=>Prod.ext (inv_mul_cancel _) (funext fun _=>neg_add_cancel _)}
 let ρ:(Q×Fin d→Z)→FreeGroup (Fin d)→*J:=fun w=>FreeGroup.lift fun i=>(c (.of i),fun x=>w (x,i))
 have X:∀ w g,(ρ w g).1=c g:=fun w=>DFunLike.congr_fun
  (f:=(⟨⟨Prod.fst,rfl⟩,fun _ _=>rfl⟩:J→*Q).comp (ρ w)) (s2_T fun _=>rfl)
 let D:=fun w x g=>(ρ w g).2 x
 have o:∀ w x u v,D w x (u*v)=D w x u+D w (x*c u) v:=fun w x u v=>by
  change(ρ w (u*v)).2 x=_;rw[map_mul];change _+_=_;rw[X]
 have H:∀ w x,D w x 1=0:=fun w x=>by change(ρ w 1).2 x=0;rw[map_one];rfl
 let U:={x:Q // x≠1};let l:(U→Z)→Q→Z:=fun u x=>if h:x=1 then 0 else u ⟨x,h⟩
 have m:∀ g x,t x*g*(t (x*c g))⁻¹∈K:=fun g x=>(eq_one_iff _).mp (by change c _=1;simp[s])
 let M:(K→*Multiplicative Z)×(U→Z)→Q×Fin d→Z:=fun p e=>
  toAdd (p.1 ⟨_,m (.of e.2) e.1⟩)+l p.2 (e.1*c (.of e.2))-l p.2 e.1
 let F:(Q×Fin d→Z) ≃ (K→*Multiplicative Z)×(U→Z):=
  ⟨fun w=>(⟨⟨fun k=> .ofAdd (D w 1 k.1),congrArg _ (H w 1)⟩,fun a b=>
   (congrArg ofAdd (o w 1 a.1 b.1)).trans (by
    rw[show c a.1=1 from (eq_one_iff a.1).mpr a.2,mul_one,ofAdd_add])⟩,
   fun x=>D w 1 (t x.1)),M,
   fun w=>funext fun⟨x,i⟩=>by
    have O:∀ z,l (fun y:U=>D w 1 (t y.1)) z=D w 1 (t z):=fun z=>by by_cases h:z=1<;>simp[l,t,h,H]
    have C:=o w 1 (t (x*c (.of i))) (t (x*c (.of i)))⁻¹;rw[mul_inv_cancel,s,one_mul,H] at C
    change toAdd (.ofAdd _)+_-_=_
    rw[toAdd_ofAdd,O,O,o,o,one_mul,map_mul,one_mul,s,show D w x (.of i) =
     w (x,i) from congrFun (congrArg (fun z:J=>z.2) FreeGroup.lift_apply_of) x]
    linear_combination -C,
   fun⟨φ,u⟩=>by
    have R:∀ g x,D (M (φ,u)) x g =toAdd (φ ⟨_,m g x⟩)+l u (x*c g)-l u x:=fun g=>
     FreeGroup.induction_on g (fun x=>by rw[H,show (⟨_,m 1 x⟩:K)=1 by ext;simp];simp)
      (fun _ x=>congrFun (congrArg (fun z:J=>z.2) FreeGroup.lift_apply_of) x)
      (fun i Y x=>by
       have L:=(o (M (φ,u)) x (.of i)⁻¹ (.of i)).symm.trans (by rw[inv_mul_cancel,H])
       rw[show φ ⟨_,m (.of i)⁻¹ x⟩=(φ ⟨_,m (.of i) (x*c (.of i)⁻¹)⟩)⁻¹ by
        rw[←map_inv];congr 1;ext;simp[mul_assoc],toAdd_inv,
        eq_neg_of_add_eq_zero_left L,Y];simp;abel)
      fun a b W V x=>by
       rw[o,W,V,show φ ⟨_,m (a*b) x⟩=φ ⟨_,m a x⟩*φ ⟨_,m b (x*c a)⟩ by
        rw[←map_mul];congr 1;ext;simp[mul_assoc],toAdd_mul];simp[mul_assoc];abel
    exact Prod.ext (DFunLike.ext _ _ fun k=>toAdd.injective<|by
     simpa[l,t,show c k.1=1 from (eq_one_iff k.1).mpr k.2] using R k.1 1)
     (funext fun y=>by
      have h:=R (t y.1) 1;rw[show (⟨_,m (t y.1) 1⟩:K)=1 by ext;simp[t,s],
       map_one,toAdd_one,zero_add,one_mul,s,show l u y.1=u y from dif_neg y.2,
       show l u 1=0 from dif_pos rfl,sub_zero] at h;exact h)⟩
 let G:(ι→Z) ≃ (K→*Multiplicative Z):=⟨fun f=>(FreeGroup.lift (ofAdd∘f)).comp q.toMonoidHom,
   fun φ i=>toAdd (φ (q.symm (.of i))),fun _=>funext fun _=>by simp,
   fun φ=>DFunLike.ext _ _ fun k=>by
    have e:FreeGroup.lift (φ<|q.symm<| .of ·)=φ.comp q.symm.toMonoidHom:=s2_T fun _=>by simp
    simpa[comp_def] using DFunLike.congr_fun e (q k)⟩
 have E:=Nat.card_congr (F.trans (Equiv.prodCongr G.symm (.refl _)))
 have _:Finite (ι→Z):=Nat.finite_of_card_ne_zero fun h0=>by
  rw[card_prod,h0,zero_mul,Nat.card_fun,card_eq_fintype_card,ZMod.card] at E
  exact pow_ne_zero _ two_ne_zero E
 have _:Finite ι:= .of_injective (fun i j=>if j=i then(1:Z) else 0) fun i j h=>
  by_contra fun n=>one_ne_zero (α:=Z) (by simpa[n] using congr_fun h i)
 let _:=ofFinite ι;have T:Fintype.card U=Fintype.card Q-1:=
  (Fintype.card_subtype_compl (· = (1:Q))).trans (by rw[Fintype.card_subtype_eq])
 rw[card_prod] at E
 simp only[card_eq_fintype_card,card_fun,Fintype.card_prod,Fintype.card_fin,
  show Fintype.card Z=2 from ZMod.card 2,←pow_add] at E
 have C:K.index=Fintype.card Q:=card_eq_fintype_card
 have P:=Nat.pow_right_injective le_rfl E;have L:1≤K.index:=C▸Fintype.card_pos
 exact⟨q.trans (FreeGroup.freeGroupCongr (Fintype.equivFinOfCardEq
  (by rw[←C] at T P;zify[L,hd] at T P ⊢;linarith)))⟩
section
variable {p : ℕ} {A B : Type} [Group A] [Group B]
private def s2_p (a : p.Prime) (f : A →* B) (N : PIndexNormal p B) :PIndexNormal p A:=
 ⟨N.1.comap f,N.2.1.comap f,let⟨_,b⟩:=N.2.2;by
  have _:=s2_D a N;simpa[show N.1.comap f=((mk' N.1).comp f).ker by ext;simp[eq_one_iff]]
   using s2_af a b ((mk' N.1).comp f)⟩
private noncomputable def s2_G (b : p.Prime) (f : A →* B) (N : PIndexNormal p B) :
 ProPQuot p A (s2_p b f N)→*ProPQuot p B N:=
 QuotientGroup.lift _ ((mk' N.1).comp f) fun a=>(eq_one_iff (f a)).mpr
private noncomputable def s2_o (a : p.Prime) (f : A →* B) :
 proPCompletionSubgroup p A→*proPCompletionSubgroup p B:=
 ⟨⟨fun x=>⟨fun N=>s2_G a f N (x.1 _),fun N M h=>
  let⟨_,e⟩:=mk_surjective (x.1 (s2_p a f N))
  show map N.1 M.1 (.id B) h (s2_G a f N _)=s2_G a f M _ by
   rw[←x.2 (s2_p a f N) (s2_p a f M) fun _ z=>h z,←e];rfl⟩,
  Subtype.ext (funext fun N=>map_one (s2_G a f N))⟩,
  fun _ _=>Subtype.ext (funext fun N=>map_mul (s2_G a f N) ..)⟩
private theorem s2_A (a : p.Prime) (f : A →* B) :Continuous (s2_o a f):=
 Continuous.subtype_mk (continuous_pi fun N=>continuous_of_discreteTopology.comp
  ((continuous_apply (s2_p a f N)).comp continuous_subtype_val)) _
private theorem s2_4 (b : p.Prime) (f : A →* B) (x) (N : PIndexNormal p B) :
 ∃ a,mk (s:=(s2_p b f N).1) a=x.1 (s2_p b f N)∧(s2_o b f x).1 N=mk (f a):=
 let⟨a,e⟩:=mk_surjective (x.1 _);⟨a,e,show s2_G b f N _=_ by rw[←e];rfl⟩
private theorem s2_aL (n : p.Prime) (K : PIndexNormal p A) :
 ∃ e:proPCompletionSubgroup p K.1≃*s2_b K,Continuous e∧Continuous e.symm:=by
 classical
 have v:∀ y,s2_o n K.1.subtype y∈s2_b K:=fun y=>
  let⟨k,_,e⟩:=s2_4 n K.1.subtype y K;e.trans ((eq_one_iff k.1).mpr k.2)
 let Φ:=(s2_o n K.1.subtype).codRestrict (s2_b K) v
 have o:Continuous Φ:=(s2_A n K.1.subtype).subtype_mk v
 have _:=(s2_x (Γ:=K.1) n).2.2.1;have _:=(s2_x (Γ:=A) n).2.2.2.1
 let e:=MulEquiv.ofBijective Φ ⟨(MonoidHom.ker_eq_bot_iff _).mp<|
  (eq_bot_iff_forall _).mpr fun y w=>Subtype.ext<|funext fun M=>by
   have _:=s2_D n K;let _:=ofFinite (A⧸K.1)
   let α:A→K.1≃*K.1:=fun g=>⟨⟨fun x=>⟨g*x.1*g⁻¹,K.2.1.conj_mem _ x.2 g⟩,
    fun x=>⟨g⁻¹*x.1*g,by simpa using K.2.1.conj_mem _ x.2 g⁻¹⟩,
    fun _=>Subtype.ext (by dsimp;group),fun _=>Subtype.ext (by dsimp;group)⟩,
    fun _ _=>Subtype.ext (by dsimp;group)⟩
   let c:=fun g=>M.1.comap (α g).toMonoidHom;let L:=(M.1.map K.1.subtype).normalCore
   have H:L≤K.1:=fun _ h=>by rcases h 1 with⟨m,_,e⟩;rw[one_mul,inv_one,mul_one] at e;exact e▸m.2
   have J:L.comap K.1.subtype=⨅ q∈(univ:Finset (A⧸K.1)),c q.out:=SetLike.ext fun x=>by
    have m:∀ g,x∈c g↔g*x.1*g⁻¹∈M.1.map K.1.subtype:=fun g=>
     ⟨fun h=>⟨α g x,h,rfl⟩,fun⟨m,h,e⟩=>show α g x∈M.1 from (Subtype.ext e:m=α g x)▸h⟩
    simp only[Subgroup.mem_comap,Subgroup.coe_subtype,show x.1∈L↔∀ g,_ from Iff.rfl,
     Subgroup.mem_iInf,mem_univ,iInf_pos,←m]
    refine⟨fun h q=>h q.out,fun h g=> ?_⟩
    let u:K.1:=⟨g*(mk (s:=K.1) g).out⁻¹,by
     convert K.2.1.conj_mem _ (QuotientGroup.eq.mp (out_eq (mk (s:=K.1) g))) g using 1;group⟩
    change α g x∈M.1;convert M.2.1.conj_mem _ (h (mk g):α _ x∈M.1) u using 1
    exact Subtype.ext (show g*x.1*g⁻¹=u.1*(_*x.1*_)*u.1⁻¹ by dsimp[u];group)
   rcases Finset.induction_on (motive:=fun s:Finset (A⧸K.1)=>
    ∃ k,(⨅ q∈s,c q.out).index=p^k) univ ⟨0,by simp⟩ (fun q s _ i=>by
    rw[show (⨅ x∈insert q s,c x.out)=c q.out⊓⨅ x∈s,c x.out by ext;simp]
    have _:=M.2.1.comap (α q.out).toMonoidHom
    have j:=M.1.index_comap_of_surjective (f:=(α q.out).toMonoidHom) (α q.out).surjective
    exact s2_av n _ _ (j.symm▸M.2.2) i) with⟨a,E⟩
   rcases K.2.2 with⟨b,D⟩
   let P:PIndexNormal p A:=⟨L,inferInstance,a+b,by
    rw[←relIndex_mul_index H,pow_add,←D,←E,←J];rfl⟩
   rcases s2_4 n K.1.subtype y P with⟨k,z,C⟩
   exact s2_W (N:=s2_p n K.1.subtype P) (fun _ h=>by simpa using h 1)
    (show y.1 _=1 from z▸(eq_one_iff k).mpr ((eq_one_iff k.1).mp
     (C.symm.trans (congrFun (congrArg (·.1.1) w) P)))),
  fun⟨x,t⟩=>by
   suffices h:(⟨x,t⟩:s2_b K)∈closure (Set.range Φ) by
    rwa[(isCompact_range o).isClosed.closure_eq] at h
   refine mem_closure_iff.mpr fun _ u m=> ?_;rcases isOpen_induced_iff.mp u with⟨V,F,rfl⟩
   rcases s2_E n (F.preimage (continuous_const_mul x)) (by simpa using m) with⟨M,G⟩
   rcases s2_3 n x K M with⟨g,l,e⟩
   exact⟨Φ (s2_m ⟨g,(eq_one_iff g).mp (e.trans t)⟩),
    show s2_m g∈V by simpa using G l,_,rfl⟩⟩
 exact⟨e,o,s2_0 e o⟩
private theorem s2_aJ (b : p.Prime) (e : A ≃* B) :
 ∃ E:proPCompletionSubgroup p A≃*proPCompletionSubgroup p B,Continuous E∧Continuous E.symm:=by
 have i:∀{X Y:Type} [Group X] [Group Y] (f:X≃*Y) (x),
  s2_o b f.symm.toMonoidHom (s2_o b f.toMonoidHom x)=x:=fun{X Y} _ _ f x=>by
  have _:=(s2_x (Γ:=X) b).2.2.2.1
  exact congr_fun ((s2_Q b).equalizer ((s2_A b _).comp (s2_A b _)) continuous_id
   (funext fun a=>Subtype.ext (funext fun _=>congrArg mk (f.left_inv a)))) x
 exact⟨⟨⟨s2_o b e.toMonoidHom,s2_o b e.symm.toMonoidHom,i e,i e.symm⟩,map_mul _⟩,s2_A b _,s2_A b _⟩
end
section
variable {p d r : ℕ}
private noncomputable def s2_k (s : Fin d) : (ZMod p)[FreeMonoid (Fin d)] →ₗ[ZMod p]
  (ZMod p)[FreeMonoid (Fin d)]:=
 ⟨⟨fun a=>⟨Finsupp.lcomapDomain (FreeMonoid.of s * ·) (fun _ _ h=>by
  simpa[toList_mul,toList_of] using congrArg FreeMonoid.toList h) a.coeff⟩,
  fun a b=>MonoidAlgebra.ext (map_add _ a.coeff b.coeff)⟩,
  fun r a=>MonoidAlgebra.ext (map_smul _ r a.coeff)⟩
private theorem s2_aw {m : ℕ} (s : Fin d) {a} (h : a ∈ s2_c (p := p) (m + 1)) :
 s2_k s a∈s2_c m:=fun u l=>
 h (FreeMonoid.of s*u) (by simp[toList_mul,toList_of];omega)
private theorem s2_z (s : Fin d) (b : (ZMod p)[FreeMonoid (Fin d)]) : s2_g 1 (s2_e s*b)=0 ∧
  ∀ t u,s2_g (.of t*u) (s2_e s*b)=if s=t then s2_g u b else 0:=
 ⟨s2_8 (s2_V s) b 1 (by simp),fun t u=>MonoidAlgebra.induction_linear b (by simp)
  (fun _ _ x y=>by simp[mul_add,x,y];split_ifs<;>simp) fun v c=>by
   have i:FreeMonoid.of s*v= .of t*u↔s=t∧v=u:=⟨fun h=>by
    simpa[toList_mul,toList_of] using congrArg FreeMonoid.toList h,
    fun⟨a,b⟩=>a▸b▸rfl⟩
   change(s2_f [s]*single v c).coeff _=_;rw[s2_f,single_mul_single,one_mul]
   change Finsupp.single _ c _=if s=t then Finsupp.single v c u else 0
   by_cases h:s=t<;>simp[Finsupp.single_apply,i,h]⟩
private theorem s2_aq (a : (ZMod p)[FreeMonoid (Fin d)]) :
 a=s2_g 1 a•1+∑ s,s2_e s*s2_k s a:=MonoidAlgebra.ext<|Finsupp.ext fun w=>by
 change(s2_g (p:=p) w) a=(s2_g (p:=p) w) (_+_);rw[map_add,map_smul,map_sum]
 cases e:w.toList with
 | nil=>
  obtain rfl:w=1:=by rw[←ofList_toList w,e];rfl
  rw[sum_eq_zero fun s _=>(s2_z s _).1,add_zero]
  exact((congrArg (_ * ·) single_eq_same).trans (mul_one _)).symm
 | cons t u=>
  rw[show w= .of t*ofList u by rw[←ofList_toList w,e];rfl,one_def,
   show s2_g _ (single 1 1)=0 from single_eq_of_ne fun h=>by
    simpa[toList_mul] using congrArg FreeMonoid.toList h,smul_zero,zero_add,
   sum_eq_single t (fun s _ h=>by rw[(s2_z s _).2,if_neg h]) (by simp),
   (s2_z t _).2,if_pos rfl];rfl
private theorem s2_aN (G : p.Prime) (ρ : Fin r → (ZMod p)[FreeMonoid (Fin d)])
 (w : Fin r → ℕ) (F : ∀ i, 2 ≤ w i) (l : ∀ i, ρ i ∈ s2_c (w i)) :
 finrank (ZMod p) (_⧸s2_a (Set.range ρ) 0)=0∧∀ n,1+d*finrank (ZMod p) (_⧸s2_a (Set.range ρ) n) ≤
   finrank (ZMod p) (_⧸s2_a (Set.range ρ) (n+1)) +
    ∑ i,finrank (ZMod p) (_⧸s2_a (Set.range ρ) (n+1-w i)):=by
 have _:Fact p.Prime:=⟨G⟩;have _:NeZero p:=⟨G.ne_zero⟩
 let J:=s2_a (Set.range ρ);have _:=s2_S (Set.range ρ)
 refine⟨@s2_at p _ _ _ _ (Submodule.Quotient.subsingleton_iff.mpr
  (eq_top_iff.mpr fun a _=>mem_sup_right (s2_I a))),fun n=> ?_⟩
 let o:=(J (n+1)).liftQ (s2_g 1)<|(sup_le (span_le.mpr (by
  rintro _ ⟨_,⟨i,rfl⟩,a,b,rfl⟩
  exact s2_8 (s2_7 a (s2_P (by have:=F i;omega) (l i))) b))
  (s2_P n.succ_pos)).trans fun _ h=>h 1 (by simp)
 let D:Fin d→(_⧸J n)→ₗ[ZMod p](_⧸J (n+1)):=fun s=>(J n).mapQ (J (n+1))
  ⟨⟨(s2_e s * ·),mul_add _⟩,fun c=>mul_smul_comm c _⟩ fun _ h=>by
   rcases mem_sup.mp h with⟨y,E,z,x,rfl⟩
   exact show s2_e s*(y+z)∈J (n+1) from (mul_add (s2_e s) y z).symm ▸
    add_mem_sup (s2_aj _ E) (by simpa[add_comm 1 n] using s2_B (s2_V s) x)
 let Ψ:(Fin d→_⧸J n)→ₗ[ZMod p](_⧸J (n+1)):=
  ⟨⟨fun g=>∑ s,D s (g s),fun _ _=>by simp[sum_add_distrib]⟩,fun _ _=>by simp[smul_sum]⟩
 have H:Ψ.range≤o.ker:=by
  rintro _ ⟨g,rfl⟩;exact(map_sum o (fun s=>D s (g s)) univ).trans
   (sum_eq_zero fun s _=>inductionOn' (g s) fun _=>(s2_z s _).1)
 have C:∀ g:Ψ.ker,∃ h:∀ i,_⧸J (n+1-w i),
  ∀ t,g.1 t=(J n).mkQ (∑ i,s2_k t (ρ i)*(h i).out):=fun⟨g,L⟩=>by
  have Q:(J (n+1)).mkQ (∑ s,s2_e s*(g s).out)=0:=(map_sum (J (n+1)).mkQ _ _).trans
   ((sum_congr rfl fun s _=>congrArg (D s) (out_eq (g s):(J n).mkQ _=_)).trans L)
  rcases mem_sup.mp ((mk_eq_zero _).mp Q) with⟨z,x,f,M,P⟩
  rcases span_induction (p:=fun z _=>∃(q:Fin d→_) (c:Fin r→_),
   (∀ s,q s∈s2_L (Set.range ρ))∧z=(∑ s,s2_e s*q s)+∑ i,ρ i*c i)
   (by
    rintro _ ⟨_,⟨i,rfl⟩,a,b,rfl⟩
    refine⟨fun s=>s2_k s a*ρ i*b,fun j=>if j=i then s2_g 1 a•b else 0,
     fun _=>subset_span ⟨_,⟨i,rfl⟩,_,b,rfl⟩,?_⟩
    conv_lhs=>rw[s2_aq a]
    rw[add_mul,add_mul,sum_mul,sum_mul,add_comm,sum_eq_single i
     (fun _ _ h=>by simp[h]) (by simp)];simp[mul_assoc])
   ⟨0,0,fun _=>zero_mem _,by simp⟩
   (fun _ _ _ _ ⟨q,c,u,e⟩ ⟨q',c',v,e'⟩=>⟨q+q',c+c',fun s=>add_mem (u s) (v s),
    by simp[e,e',mul_add,sum_add_distrib];abel⟩)
   (fun k _ _ ⟨q,c,h,e⟩=>⟨k•q,k•c,fun s=>smul_mem _ k (h s),
    by simp[e,smul_add,smul_sum]⟩) x with⟨q,c,K,rfl⟩
  refine⟨fun i=>(J _).mkQ (c i),fun t=> ?_⟩
  have O:s2_k t f=(g t).out-q t-∑ i,s2_k t (ρ i)*c i:=by
   rw[show f=∑ s,s2_e s*((g s).out-q s-∑ i,s2_k s (ρ i)*c i) by
    simp only[mul_sub,sum_sub_distrib];rw[←P,
     (show (∑ i,ρ i*c i)=∑ i,∑ s,s2_e s*(s2_k s (ρ i)*c i) from sum_congr rfl fun i _=>by
       have h:=s2_aq (ρ i);rw[l i 1 (show 0<w i by have:=F i;omega),zero_smul,zero_add] at h
       conv_lhs=>rw[h]
       simp[sum_mul,mul_assoc]).trans (sum_comm.trans (sum_congr rfl fun _ _=>
      (mul_sum ..).symm))];abel]
   refine MonoidAlgebra.ext (Finsupp.ext fun u=> ?_);change(s2_g (p:=p) (.of t*u)) (∑ s,_)=_
   rw[map_sum,sum_eq_single t (fun s _ h=>by rw[(s2_z s _).2,if_neg h]) (by simp),
    (s2_z t _).2,if_pos rfl];rfl
  change g t=_;rw[←(out_eq (g t):(J n).mkQ _=g t)];refine(Submodule.Quotient.eq _).mpr ?_
  rw[show (g t).out-∑ i,s2_k t (ρ i)*((J _).mkQ (c i)).out=q t+s2_k t f +
   ∑ i,s2_k t (ρ i)*(c i-((J _).mkQ (c i)).out) by simp[O,mul_sub,sum_sub_distrib];abel]
  refine add_mem (add_mem_sup (K t) (s2_aw t M)) (sum_mem fun i _=> ?_)
  rcases mem_sup.mp ((Submodule.Quotient.eq (J _)).mp
   (out_eq ((J _).mkQ (c i))).symm) with⟨y,E,z,x,e⟩
  rw[←e,mul_add];have:=F i;exact add_mem_sup (s2_aj _ E) (s2_P (by omega)
   (s2_B (s2_aw t (m:=w i-1) ((show w i-1+1=w i by omega).symm▸l i)) x))
 refine(Nat.pow_le_pow_iff_right G.one_lt).mp ?_
 rw[pow_add,pow_one,mul_comm d,pow_mul,←s2_q (_⧸J n),show Nat.card (_⧸J n)^d =
  Nat.card (Fin d→_⧸J n) by simp[Nat.card_pi],←AddSubgroup.card_mul_index Ψ.ker.toAddSubgroup,
  show Nat.card ↥Ψ.ker.toAddSubgroup*Ψ.ker.toAddSubgroup.index=Nat.card Ψ.range*Nat.card Ψ.ker from
   (mul_comm ..).trans (congrArg (· * _) (Nat.card_congr Ψ.quotKerEquivRange.toEquiv)),
  ←mul_assoc,pow_add,←s2_q (_⧸J (n+1)),←AddSubgroup.card_mul_index o.ker.toAddSubgroup,
  show Nat.card ↥o.ker.toAddSubgroup*o.ker.toAddSubgroup.index=p*Nat.card o.ker from (mul_comm
   ..).trans (congrArg (· * _) ((Nat.card_congr (o.quotKerEquivOfSurjective fun z=>
    ⟨(J _).mkQ (single 1 z),single_eq_same⟩).toEquiv).trans (by simp[card_eq_fintype_card])))]
 exact Nat.mul_le_mul (Nat.mul_le_mul_left p (Nat.card_le_card_of_injective
  (Submodule.inclusion H) (Submodule.inclusion_injective H)))
  ((Nat.card_le_card_of_injective (fun g=>(C g).choose) fun a b (e:(C a).choose=_)=>
   Subtype.ext (funext fun t=>((C a).choose_spec t).trans
    (by rw[e];exact((C b).choose_spec t).symm))).trans_eq<|by
   rw[Nat.card_pi,←prod_pow_eq_pow_sum];exact prod_congr rfl fun _ _=>s2_q _)
private theorem s2_aO :p.Prime→∀(l:Fin r→FreeProP p d) (w:Fin r→ℕ),(∀ i,2≤w i)→(∀ i,groupLike p _ (l
 i)-1∈augIdeal p _^w i)→∀{t:ℝ},0<t→1-(d:ℝ)*t+∑ i,t^w i<0→∀(N:ℕ),
 .ofReal (t*(1/t)^(N+1))≤augCodim p (FreeProP p d ⧸
  (normalClosure (Set.range l)).topologicalClosure) (N+1):=fun b l w z hd {t} G P N=>by
 let c:Set ((ZMod p)[FreeMonoid (Fin d)]):=∅;let j:=s2_l c b N
 let U:OpenNormalSubgroup (FreeProP p d):=⟨s2_b j,s2_r j,s2_w j⟩;have _:U.1.Normal:=U.2.1
 have o:∀ i,∃ a∈s2_c (w i),s2_h c b N (single ((l i).1 j) 1-1)=s2_i c (N+1) a:=fun i=>by
  let f:=mapDomainRingHom (ZMod p) (s2_Z j).toMonoidHom
  have m:=s2_ac (f.comp ((Pi.evalRingHom _ U).comp (CompletedGroupAlgebra p _).subtype))
   (augIdeal p _) (finiteAugIdeal p _) (fun x (h:finiteAugmentation p _ (x.1 _)=0)=>by
    rw[←x.2 U (topOpenNormal _) fun _ _=>trivial] at h
    exact(s2_2 _ _).trans ((s2_2 _ (x.1 U)).symm.trans h)) (w i) (hd i)
  have e:f ((groupLike p (FreeProP p d) (l i)-1).1 U)=single ((l i).1 j) 1-1:=
   (map_sub f _ _).trans (congrArg₂ _ (mapDomain_single (f:=s2_Z j)) (map_one f))
  change f ((groupLike p (FreeProP p d) (l i)-1).1 U)∈_ at m;rw[e] at m
  exact let⟨a,h,e⟩:=s2_ak c b N (w i) m;⟨a,h,e.symm⟩
 let ρ:=fun i=>(o i).choose;let S:=Set.range ρ;let K:=s2_l S b N
 let π:(_⧸s2_a c (N+1))→+*(_⧸s2_a S (N+1)):=
  {toFun:=mapQ _ _ .id (sup_le_sup_right (Submodule.span_mono (by simp[c])) _),
   map_one':=rfl,map_zero':=rfl,map_add':=map_add _,
   map_mul':=fun x y=>Quotient.inductionOn₂' x y fun _ _=>rfl}
 have v:∀ g,π (s2_d c b N g).1=(s2_d S b N g).1:=fun g=>congrArg Units.val<|
  DFunLike.congr_fun (f:=(Units.map π.toMonoidHom).comp (s2_d c b N))
   (s2_T fun _=>Units.ext (by simp[s2_d,s2_H];rfl)) g
 have O:∀ s∈Set.range l,s.1 K=1:=by
  rintro _ ⟨i,rfl⟩;rcases mk_surjective ((l i).1 j) with⟨g,H⟩
  rw[←(l i).2 j K fun u h=>Units.ext ((v u).symm.trans
   ((congrArg π (Units.ext_iff.mp h)).trans (map_one π))),←H]
  refine(eq_one_iff g).mpr (Units.ext ((v g).symm.trans ?_))
  have V:(s2_d c b N g).1-1=s2_i c (N+1) (ρ i):=
   (by rw[map_sub,map_one,s2_1,one_smul]:s2_h c b N (single (mk (s:=j.1) g) 1-1)
        = _).symm.trans ((congrArg (fun q=>s2_h c b N (single q 1-1)) H).trans (o i).choose_spec.2)
  rw[eq_add_of_sub_eq' V,map_add,map_one,show π (s2_i c _ _)=0 from (mk_eq_zero _).mpr
    (mem_sup_left (subset_span ⟨_,⟨i,rfl⟩,1,1,by simp⟩)),add_zero];rfl
 rcases s2_aN b ρ w z (fun i=>(o i).choose_spec.1) with⟨W,R⟩
 let C:=fun m=>finrank (ZMod p) (_⧸s2_a S m);let F:ℕ→ℝ:=fun m=>C m*t^m
 let Q:=∑ m∈range (N+1),F m;have D:(C 0:ℝ)=0:=by exact_mod_cast W
 have L:∀ i M,(∑ n∈range M,(C (n+1-w i):ℝ)*t^(n+1)) ≤
  t^w i*∑ m∈range (M+1-w i),F m:=fun i M=>Nat.recOn M
  (by simp[show 1-w i=0 by have:=z i;omega]) fun k E=>by
       rw[sum_range_succ];by_cases h:w i≤k+1
       · rw[show k+2-w i=k+1-w i+1 by omega,sum_range_succ,mul_add]
         exact add_le_add E (by dsimp[F];rw[←mul_assoc,mul_comm (t^_),mul_assoc,←pow_add,
          Nat.add_sub_of_le h])
       · simpa[show k+1-w i=0 by omega,show k+2-w i=0 by omega,D] using E
 have J:=sum_le_sum (s:=range (N+1)) fun n _=>mul_le_mul_of_nonneg_right
  (show (1:ℝ)+d*C n≤C (n+1)+∑ i,(C (n+1-w i):ℝ) by exact_mod_cast R n)
  (pow_nonneg G.le (n+1))
 simp only[add_mul,one_mul,sum_add_distrib,sum_mul] at J
 have hL:t+d*t*Q≤(∑ n∈range (N+1),t^(n+1)) +∑ n∈range (N+1),(d:ℝ)*C n*t^(n+1):=by
  rw[show (d:ℝ)*t*Q=∑ n∈range (N+1),(d:ℝ)*C n*t^(n+1) by
   rw[mul_sum];exact sum_congr rfl fun _ _=>by dsimp[F];rw[pow_succ];ring]
  exact add_le_add_left ((pow_one t).symm.trans_le (single_le_sum (f:=fun n=>t^(n+1))
   (fun _ _=>by positivity) (mem_range.mpr N.succ_pos))) _
 have T:=sum_range_succ' F (N+1);simp only[F,D,zero_mul,add_zero] at T;rw[sum_comm] at J
 have hR:(∑ i,∑ n∈range (N+1),(C (n+1-w i):ℝ)*t^(n+1))≤(∑ i,t^w i)*Q:=by
  rw[sum_mul];exact sum_le_sum fun i _=>(L i _).trans (mul_le_mul_of_nonneg_left
   (sum_le_sum_of_subset_of_nonneg (range_mono (by have:=z i;omega)) fun _ _ _=>by positivity)
    (by positivity))
 rw[s2_an b _ (N+1)];refine(ofReal_le_ofReal (q:=C (N+1)) ?_).trans
  (ofReal_natCast _▸le_iSup_of_le ⟨K,O⟩ (cast_le.mpr (s2_aD S b N)))
 rw[one_div,inv_pow,←div_eq_mul_inv,div_le_iff₀ (pow_pos G _)]
 nlinarith[sum_range_succ F (N+1),mul_nonpos_of_nonpos_of_nonneg P.le
  (show 0≤Q from sum_nonneg fun _ _=>by positivity)]
end
private theorem s2_n :∀ a:Fin 2,a=0∨a=1 | ⟨0,_⟩=> .inl rfl | ⟨1,_⟩=> .inr rfl
private def s2_U (P : List (Fin 2) → Prop) (m : ℕ) :
 {v:Fin m→Fin 2 // P (ofFn v)} ≃ {l:List (Fin 2) // l.length=m∧P l}:=
 ⟨fun v=>⟨ofFn v.1,List.length_ofFn,v.2⟩,fun l=>⟨fun i=>l.1.get (i.cast l.2.1.symm),
  by convert l.2.2;exact ext_get (by simp[l.2.1]) fun _ _ _=>by simp⟩,
  fun _=>Subtype.ext (funext fun _=>by simp),
  fun l=>Subtype.ext (ext_get (by simp[l.2.1]) fun _ _ _=>by simp)⟩
private theorem s2_ax {p m : ℕ} (h : m < p) :noRunCount p m=2^m:=by
 classical
 rw[noRunCount,Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ⟨_,_,e⟩=>by
  have:=congrArg List.length e;simp at this;omega),card_eq_fintype_card];simp
private theorem s2_K :∀ a c (x y:List (Fin 2)),a<c → .replicate a 1 ++ 0 :: x≠ .replicate c 1 ++ y
 | 0,_+1,_,_,_,h=>absurd (List.cons.inj h).1 (by norm_num)
 | a+1,c+1,x,y,l,h=>s2_K a c x y (by omega) (List.cons.inj h).2
private theorem s2_ay {p m : ℕ} (n : p ≤ m) : noRunCount p m=∑ j∈range p,noRunCount p (m-1-j):=by
 classical
 let N:List (Fin 2)→Prop:=(¬ .replicate p 1 <:+: ·)
 have hp:∀ j<p,∀{r},N r→N (.replicate j 1 ++ 0 :: r):=fun j=>Nat.recOn j
  (fun l _ h ⟨s,t,e⟩=>s.casesOn (fun e=>s2_K 0 p _ t l e.symm) (fun _ s e=>h ⟨s,t,(List.cons.inj
   e).2⟩) e)
  fun j i l _ h ⟨s,t,e⟩=>s.casesOn (fun e=>s2_K (j+1) p _ t l e.symm)
   (fun _ s e=>i (by omega) h ⟨s,t,(List.cons.inj e).2⟩) e
 let T:=fun k=>{l // l.length=k∧N l};let _:∀ k,Fintype (T k):=(.ofEquiv _<|s2_U _ ·)
 have g:∀ k,noRunCount p k=Fintype.card (T k):=fun k=>
  (Nat.card_congr (s2_U N k)).trans card_eq_fintype_card
 refine(g m).trans ((Fintype.card_congr (.ofBijective (fun⟨j,r⟩=>(⟨.replicate j.1 1 ++ 0 :: r.1,
  by have:=r.2.1;have:=j.2;simp;omega,hp _ j.2 r.2.2⟩:T m) :
  (Σ j:Fin p,T (m-1-j.1))→T m)
  ⟨fun⟨⟨a,_⟩,x⟩ ⟨⟨b,_⟩,y⟩ h=>by
   have e:=congrArg Subtype.val h
   obtain rfl:a=b:=le_antisymm
    (not_lt.mp fun l=>s2_K b a y.1 _ l (by simpa[append_assoc] using e.symm))
    (not_lt.mp fun l=>s2_K a b x.1 _ l (by simpa[append_assoc] using e))
   exact Sigma.ext rfl (heq_of_eq (Subtype.ext (List.cons.inj (List.append_cancel_left e)).2)),
  fun⟨l,f,c⟩=>by
   rcases List.recOn (motive:=fun u:List (Fin 2)=>(∃ k,u= .replicate k 1) ∨
    ∃ j r,u= .replicate j 1 ++ 0 :: r) l (.inl ⟨0,rfl⟩) (fun a t i=>(s2_n a).elim
     (fun e=> .inr ⟨0,t,e▸rfl⟩) fun e=>i.elim
      (fun⟨k,h⟩=> .inl ⟨k+1,by simp[e,h,List.replicate_succ]⟩)
      fun⟨j,r,h⟩=> .inr ⟨j+1,r,by simp[e,h,List.replicate_succ]⟩)
    with⟨k,rfl⟩ | ⟨j,r,rfl⟩
   · rw[List.length_replicate] at f;exact(c ⟨[],.replicate (k-p) 1,by
      rw[List.nil_append,←List.replicate_add,Nat.add_sub_of_le (f▸n)]⟩).elim
   · exact⟨⟨⟨j,not_le.mp fun h=>c ⟨[],.replicate (j-p) 1 ++ 0 :: r,by
      rw[List.nil_append,←append_assoc,←List.replicate_add,Nat.add_sub_of_le h]⟩⟩,
      r,by dsimp;simp at f;omega,fun⟨s,t,e⟩=>c ⟨.replicate j 1 ++ 0 :: s,t,
       by simp[←e,append_assoc]⟩⟩,rfl⟩⟩)).symm.trans (Fintype.card_sigma.trans
        ((Fin.sum_univ_eq_sum_range (fun j=>Fintype.card (T (m-1-j))) p).trans (sum_congr rfl fun _
        _=>(g _).symm))))
private theorem s2_F :∀ m,noRunCount 2 m=fibSeq (m+2)
 | 0 | 1=>s2_ax (by omega)
 | m+2=>by rw[s2_ay (by omega),sum_range_succ,sum_range_one,
  show m+2-1-0=m+1 from rfl,s2_F (m+1),
  show m+2-1-1=m from rfl,s2_F m,add_comm];rfl
private theorem s2_aI {p : ℕ} (b : p.Prime) (n : ℕ) :
 augCodim p (FreeProdZCp p) n=∑ m∈range n,(noRunCount p m:ENNReal):=
 (Set.image_singleton (f:=(freeProPGen p 2 · ^ p)) (a:=1)▸s2_6 b {1} n).trans
  (sum_congr rfl fun _ _=>by simp only[Set.mem_singleton_iff,forall_eq];rfl)
private theorem s2_ah {p : ℕ} (o : p.Prime) : ∃ α:ℝ,1<α∧α<2∧α^(p+1)-2*α^p+1=0∧1-2*α⁻¹+α⁻¹^(p+1)=0 ∧
  (∀ β:ℝ,1<β→β^(p+1)-2*β^p+1=0→β=α) ∧
  (∀ m,α^m≤noRunCount p m∧(noRunCount p m:ℝ)≤(2/α)^(p-1)*α^m) ∧
  augGrowthRate p (FreeProdZCp p)= .ofReal α:=by
 let g:ℝ→ℝ:=fun x=>x^p-∑ j∈range p,x^j
 have t:∀ x,(x-1)*g x=x^(p+1)-2*x^p+1:=fun x=>by
  rw[mul_sub,mul_comm _ (∑ j∈range p,_),geom_sum_mul,pow_succ];ring
 have F:g 1<0:=by
  simp only[g,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,sub_neg];exact_mod_cast o.one_lt
 have E:0<g 2:=by have:=t 2;rw[pow_succ] at this;linarith
 rcases intermediate_value_Icc (f:=g) (by norm_num)
  ((continuous_pow p).sub (continuous_finsetSum _ fun j _=>continuous_pow j)).continuousOn
  ⟨F.le,E.le⟩ with⟨α,⟨D,C⟩,b⟩
 have a:1<α:=D.lt_of_ne fun e=>by subst e;linarith
 have n:α<2:=C.lt_of_ne fun e=>by subst e;linarith
 have c:0<α:=one_pos.trans a;have G:α^(p+1)-2*α^p+1=0:=by simp[←t,b]
 have y:∀{u v:ℝ},1<u→u<v→g u/u^p<g v/v^p:=fun{u v} hu h=>by
  have q:∀{x:ℝ},0<x→g x/x^p=1-∑ j∈range p,x⁻¹^(p-j):=fun{x}s=>by
   rw[sub_div,div_self (pow_ne_zero p s.ne'),div_eq_mul_inv,sum_mul]
   exact congrArg (1 - ·) (sum_congr rfl fun j m=>by
    rw[←div_eq_mul_inv,div_eq_iff (pow_ne_zero p s.ne'),inv_pow,show x^p=x^(p-j) *
     x^j by rw[←pow_add,sub_add_cancel (mem_range.mp m).le],←mul_assoc,
     inv_mul_cancel₀ (pow_ne_zero _ s.ne'),one_mul])
  rw[q (by linarith),q (by linarith)]
  exact sub_lt_sub_left (sum_lt_sum_of_nonempty ⟨0,mem_range.mpr o.pos⟩ fun j m=>
   pow_lt_pow_left₀ ((inv_lt_inv₀ (by linarith) (by linarith)).mpr h)
    (inv_nonneg.mpr (by linarith)) (by have:=mem_range.mp m;omega)) 1
 have w:∀ m,α^m≤noRunCount p m∧(noRunCount p m:ℝ)≤(2/α)^(p-1)*α^m:=
  fun m=>Nat.strong_induction_on m fun m i=>if h:m<p then by
   rw[s2_ax h,Nat.cast_pow,Nat.cast_ofNat];refine⟨pow_le_pow_left₀ c.le n.le m,?_⟩
   rw[show (2:ℝ)^m=(2/α)^m*α^m by rw[div_pow,div_mul_cancel₀ _ (pow_ne_zero m c.ne')]]
   exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by rw[one_le_div c];linarith)
    (by omega)) (by positivity)
  else by
   have e:α^m=∑ j∈range p,α^(m-1-j):=by
    conv_lhs=>rw[show m=m-p+p by omega,pow_add,sub_eq_zero.mp b,mul_sum]
    rw[←sum_range_reflect (fun k=>α^(m-p)*α^k) p]
    exact sum_congr rfl fun j l=>by rw[←pow_add];congr 1;have:=mem_range.mp l;omega
   rw[s2_ay (by omega),Nat.cast_sum];have:=o.pos
   exact⟨e▸sum_le_sum fun _ _=>(i _ (by omega)).1,
    by rw[e,mul_sum];exact sum_le_sum fun _ _=>(i _ (by omega)).2⟩
 exact⟨α,a,n,G,mul_right_cancel₀ (pow_ne_zero (p+1) c.ne') (by
  rw[zero_mul,add_mul,sub_mul,one_mul,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ c.ne'),
   pow_succ',←mul_assoc,mul_assoc 2,inv_mul_cancel₀ c.ne',mul_one,←pow_succ'];linarith),
  fun β u e=>by
   have z:=(mul_eq_zero.mp ((t β).trans e)).resolve_left (by linarith)
   exact(lt_trichotomy β α).elim (fun l=>by simpa[b,z] using y u l)
    (·.elim id fun l=>by simpa[b,z] using y a l),w,
  s2_ai a (by positivity) (s2_aI o) (fun m _=>(w m).1.trans
   (le_mul_of_one_le_right (by positivity) a.le)) fun m=>(w m).2⟩
private theorem s2_Y :1<(1+sqrt 5)/2 ∧((1+sqrt 5)/2)^3-2*((1+sqrt 5)/2)^2+1=0:=by
 have:(2:ℝ)<sqrt 5:=Real.sqrt_sq (by norm_num:(0:ℝ)≤2) ▸
  Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
 exact⟨by linarith,by nlinarith[Real.sq_sqrt (by norm_num:(0:ℝ)≤5)]⟩
private theorem s2_aP :∃ H:Subgroup (FreeProdZCp 2),
 H.Normal∧IsClosed (H:Set (FreeProdZCp 2))∧H.FiniteIndex∧H.index=2 ∧IsProPGroup 2 H∧IsTopFG H ∧
  (∃ e:H≃*FreeProP 2 2,Continuous e∧Continuous e.symm)∧augGrowthRate 2 H=2:=by
 have hp:=Nat.prime_two;have K:IsProPGroup 2 (FreeProdZCp 2):=(s2_y hp _).1
 let π:FreeProP 2 2→*FreeProdZCp 2:=mk' _
 have X:∀ M:PIndexNormal 2 (FreeGroup (Fin 2)),.of 1^2∈M.1 →
  ∀ x∈(normalClosure ({freeProPGen 2 2 1^2}:Set _)).topologicalClosure,x∈s2_b M:=fun M h=>by
    let S:Subgroup (FreeProP 2 2):=s2_b M;have _:S.Normal:=s2_r M
    exact closure_minimal (Subgroup.normalClosure_le_normal (by
     rintro _ rfl;exact(mk_pow ..).symm.trans ((eq_one_iff _).mpr h))) (s2_O (H:=S) (s2_w M))
 have _:=K.2.1;have _:=K.2.2.2.1;have _:=(s2_s (d:=2) hp).2.2.1
 let o:=(s2_M hp (1:Fin 2) 1).1;let O:Subgroup (FreeProP 2 2):=s2_b o
 let H:Subgroup (FreeProdZCp 2):=O.map π;have _:H.Normal:=(s2_r o).map π mk_surjective
 have L:IsClosed (H:Set (FreeProdZCp 2)):=s2_O (isOpenQuotientMap_mk.isOpenMap _ (s2_w o))
 have cM:H.comap π=O:=by
  ext x;exact⟨fun⟨_,y,e⟩=>by
  simpa using O.mul_mem y (X o (show (FreeGroup.lift _) _=(1:Multiplicative (ZMod 2)) by
   rw[map_pow];simp;rfl) _ (QuotientGroup.eq.mp e)),fun h=>⟨x,h,rfl⟩⟩
 have iH:H.index=2:=(H.index_comap_of_surjective (f:=π) mk_surjective).symm.trans
  (cM.symm▸(s2_ad o).trans ((s2_M hp _ 1).2.trans (pow_one 2)))
 have Z:H.FiniteIndex:=⟨by omega⟩
 let l:FreeGroup (Fin 2)→*FreeGroup (Fin 2):=
  FreeGroup.lift fun i=>if i=0 then .of 0 else .of 1* .of 0* .of 1
 let j:FreeProP 2 2→*FreeProdZCp 2:=π.comp (s2_o hp l);have c0:Continuous j:=continuous_quot_mk.comp
  (s2_A hp l)
 have s:∀ x,j x∈H:=fun x=>closure_minimal (by
  rintro _ ⟨g,rfl⟩;refine⟨s2_m (l g),(eq_one_iff _).mpr (FreeGroup.induction_on g
   o.1.one_mem (fun i=>by
    rcases s2_n i with rfl | rfl
    · change(FreeGroup.lift _) _=1;simp[l]
    · change(FreeGroup.lift _) _=1;simp[l];rfl)
   (fun _ h=>(map_inv l _).symm▸o.1.inv_mem h)
   fun _ _ a b=>(map_mul l ..).symm▸o.1.mul_mem a b),rfl⟩) (L.preimage c0) (s2_Q hp x)
 let Ψ:=j.codRestrict H s;have D:Continuous Ψ:=c0.subtype_mk s
 have hi:Injective Ψ:=(MonoidHom.ker_eq_bot_iff Ψ).mp<|
  (eq_bot_iff_forall _).mpr fun x E=>Subtype.ext<|funext fun N=>by
   let Q:=_⧸N.1;have _:=s2_D hp N;let q:=mk' N.1;let W:=s2_al (Q×Q) Bool
   let _:Group W:=
    {mul:=fun u v=>(u.1*bif u.2 then v.1.swap else v.1,xor u.2 v.2),one:=(1,false),
     inv:=fun u=>(bif u.2 then u.1⁻¹.swap else u.1⁻¹,u.2),mul_assoc:=fun⟨_,a⟩ ⟨_,b⟩ ⟨_,c⟩=>by
      cases a<;>cases b<;>cases c<;>exact Prod.ext (by ext<;>apply mul_assoc) rfl,
     one_mul:=fun⟨_,a⟩=>Prod.ext (one_mul _) (Bool.false_xor a),
     mul_one:=fun⟨_,a⟩=>by cases a<;>exact Prod.ext (mul_one _) rfl,
     inv_mul_cancel:=fun⟨_,a⟩=>by
      cases a<;>exact Prod.ext (by ext<;>apply inv_mul_cancel) rfl}
   let n:FreeGroup (Fin 2)→*W:=
    FreeGroup.lift fun i=>if i=0 then((q (.of 0),q (.of 1)),false) else(1,true)
   have _:Finite W:=inferInstanceAs (Finite ((Q×Q)×Bool));rcases N.2.2 with⟨k,hk⟩
   let M:PIndexNormal 2 _:=⟨n.ker,n.normal_ker,s2_af (k:=k+k+1) hp (by
    change Nat.card ((Q×Q)×Bool)=_
    rw[card_prod,card_prod,show Nat.card Q=2^k from hk];simp[pow_add]) n⟩
   let t:=q.comp (FreeGroup.lift fun i:Fin 2=> .of (1-i))
   have fE:n.comp l=⟨⟨fun u=>((q u,t u),false),rfl⟩,
    fun _ _=>Prod.ext (Prod.ext (map_mul q ..) (map_mul t ..)) rfl⟩:=s2_T fun i=>by
    rcases s2_n i with rfl | rfl
    · change n (.of 0)=_;simp[n,t];rfl
    · exact Prod.ext (Prod.ext (show 1*q (.of 1)*1=q (.of 1) by simp)
       (show 1*q (.of 0)*1=t (.of 1) by simp[t])) rfl
   rcases s2_4 hp l x M with⟨g,J,he⟩
   refine s2_W (N:=s2_p hp l M) (fun u (C:(n.comp l) u=1)=> ?_) (show x.1 _=1 by
     have z:n (l g)=1:=(eq_one_iff _).mp (he.symm.trans (X M
      (by change n (.of 1^2)=1;rw[map_pow,sq];simp[n];rfl) _
      ((eq_one_iff _).mp (congrArg Subtype.val E))))
     rw[←J];exact(eq_one_iff g).mpr z)
   rw[fE] at C;exact(eq_one_iff u).mp (Prod.mk.inj (congrArg Prod.fst C)).1
 have hs:Surjective Ψ:=by
  let ι:FreeGroup (Fin 2)→*FreeProP 2 2:=s2_m;let y:=π (ι (.of 1));let u:=π (ι (.of 0))
  have F:y*y=1:=(map_mul π ..).symm.trans<|(eq_one_iff _).mpr
   (Subgroup.le_topologicalClosure _ (Subgroup.subset_normalClosure (sq _).symm))
  have R:y⁻¹=y:=inv_eq_of_mul_eq_one_right F
  have C:u∈j.range:=⟨freeProPGen 2 2 0,by change π (ι (l _))=u;simp[l,u]⟩
  have T:y*u*y∈j.range:=⟨freeProPGen 2 2 1,by change π (ι (l _))=_;simp[l,u,y,map_mul]⟩
  let P:=fun z=>z∈j.range∨z*y∈j.range
  have U:∀ a∈j.range,y*a*y∈j.range→∀ z,P z→P (z*a):=fun a u1 u2 z=>
   (·.elim (fun m=> .inl (mul_mem m u1)) fun m=> .inr<|by
    convert mul_mem m u2 using 1
    rw[show z*a*y=z*(y*y)*a*y by simp[F]];group)
  have Y:∀ i z,P z→P (z*π (ι (.of i)))∧P (z*(π (ι (.of i)))⁻¹):=fun i z h=>by
   rcases s2_n i with rfl | rfl
   · exact⟨U u C T z h,U u⁻¹ (inv_mem C) (by simpa[mul_inv_rev,R,mul_assoc] using inv_mem T) z h⟩
   · change P (z*y)∧P (z*y⁻¹);simpa only[P,R,mul_assoc z y y,F,mul_one] using⟨h.symm,h.symm⟩
  rintro⟨_,x,E,rfl⟩
  suffices h:(⟨π x,x,E,rfl⟩:H)∈closure (Set.range Ψ) by
   rwa[(isCompact_range D).isClosed.closure_eq] at h
  refine mem_closure_iff.mpr fun _ hU G=> ?_
  rcases isOpen_induced_iff.mp hU with⟨V,hV,rfl⟩
  rcases s2_E hp ((hV.preimage (continuous_quot_mk:Continuous π)).preimage (continuous_const_mul x))
   (by
    have h:π ((x:FreeProP 2 2)*1)∈V:=by rw[mul_one];exact G
    exact h) with⟨M,hM⟩
  rcases s2_3 hp x o M with⟨g,hL,J⟩
  have hl:∀ b z,P z→P (z*π (ι b)):=fun b=>FreeGroup.induction_on b (by simp)
   (fun i z h=>(Y i z h).1) (fun i _ z h=>by rw[map_inv,map_inv];exact(Y i z h).2)
   fun _ _ a b z h=>by rw[map_mul,map_mul,←mul_assoc];exact b _ (a z h)
  rcases(by simpa only[P,one_mul] using hl g 1 (.inl (one_mem _))) with⟨w,e⟩ | ⟨w,e⟩
  · refine⟨Ψ w,show j w∈V from ?_,w,rfl⟩
    rw[e];have m:π (x*(x⁻¹*ι g))∈V:=hM hL;rwa[mul_inv_cancel_left] at m
  · have m:freeProPGen 2 2 1∈H.comap π:=by
     change y∈H;have:=H.mul_mem (H.inv_mem ⟨ι g,J.trans E,rfl⟩) (e▸s w)
     rwa[inv_mul_cancel_left] at this
    rw[cM] at m;exact(one_ne_zero (α:=ZMod 2)
     (ofAdd_eq_one.mp (by simpa[o,s2_M] using (eq_one_iff _).mp m))).elim
 let e:=(MulEquiv.ofBijective Ψ ⟨hi,hs⟩).symm;have cE:=s2_0 e.symm D
 exact⟨H,‹_›,L,Z,iH,(open_normal_loewy_sandwich K H L Z).2.1,
  s2_9 (s2_v hp) e.symm.toMonoidHom D e.symm.surjective,⟨e,cE,D⟩,
  by rw[(augGrowthRate_congr_of_mulEquiv e cE D).2,s2_J hp (by omega)];norm_num⟩
private def s2_j :Fin 2→List (Fin 2)→List (Fin 2)
 | _,[]=>[] | a,b :: t=>(1+a+b) :: s2_j b t
private def s2_u :Fin 2→List (Fin 2)→List (Fin 2)
 | _,[]=>[] | a,d :: t=>(1+a+d) :: s2_u (1+a+d) t
private theorem s2_N :IsProPGroup 3 FreeProdC3C3∧IsTopFG FreeProdC3C3 ∧
 (∀ n,augCodim 3 FreeProdC3C3 n =∑ m∈range n,((if m=0 then 1 else 2*fibSeq (m+1):ℕ):ENNReal)) ∧
 augGrowthRate 3 FreeProdC3C3= .ofReal ((1+sqrt 5)/2):=by
 classical
 have s:∀ a b:Fin 2,1+a+(1+a+b)=b:=fun a b=>by
  rcases s2_n a with rfl | rfl<;>rcases s2_n b with rfl | rfl<;>rfl
 have w:∀ t a,s2_u a (s2_j a t)=t∧(s2_j a t).length=t.length:=fun t=>
  List.recOn t (fun _=>⟨rfl,rfl⟩) fun b _ i a=>⟨by simp[s2_j,s2_u,s,(i b).1],congrArg (· + 1) (i
   b).2⟩
 have o:∀ d a,s2_j a (s2_u a d)=d∧(s2_u a d).length=d.length:=fun d=>
  List.recOn d (fun _=>⟨rfl,rfl⟩) fun _ _ i a=>⟨by simp[s2_j,s2_u,s,(i _).1],congrArg (· + 1) (i
   _).2⟩
 let g:List (Fin 2)→Prop:=fun l=>∀ i∈(Set.univ:Set (Fin 2)),¬ .replicate 3 i <:+: l
 let j:List (Fin 2)→Prop:=(¬ .replicate 2 1 <:+: ·)
 have v:∀ t a,g (a :: t)↔j (s2_j a t):=fun t=>by
  induction t with
  | nil=>simp[g,j,s2_j,replicate,List.infix_cons_iff]
  | cons b t i=>intro a;cases t with
   | nil=>simp[g,j,s2_j,replicate,List.infix_cons_iff]
   | cons c _=>
    simp only[g,Set.mem_univ,true_implies,j,s2_j,replicate,List.infix_cons_iff,
     List.cons_prefix_cons,List.nil_prefix,and_true,not_or,forall_and] at i ⊢
    rw[i b];refine and_congr ?_ Iff.rfl
    rcases s2_n a with rfl | rfl<;>rcases s2_n b with rfl | rfl<;>
     rcases s2_n c with rfl | rfl<;>simp
 have x:∀ n,augCodim 3 FreeProdC3C3 n =
  ∑ m∈range n,((if m=0 then 1 else 2*fibSeq (m+1):ℕ):ENNReal):=fun n=>by
  have h:=s2_6 (d:=2) Nat.prime_three Set.univ n
  rw[show (freeProPGen 3 2 · ^ 3) '' Set.univ={freeProPGen 3 2 0^3,freeProPGen 3 2 1^3} by
   ext;exact⟨fun⟨i,_,e⟩=>by rcases s2_n i with rfl | rfl<;>simp[←e],
    (·.elim (⟨0,trivial,·.symm⟩) (⟨1,trivial,·.symm⟩))⟩] at h
  refine h.trans (sum_congr rfl fun m _=>congrArg Nat.cast ?_)
  rw[Nat.card_congr (s2_U g m)];cases m with
  | zero=>
   have _:Unique {l // l.length=0∧g l}:=⟨⟨[],rfl,by simp[g,replicate]⟩,
    fun⟨_,e,_⟩=>Subtype.ext (List.eq_nil_of_length_eq_zero e)⟩
   exact Nat.card_unique
  | succ k=>
   rw[if_neg k.succ_ne_zero,Nat.card_congr (show {l // l.length=k+1∧g l} ≃
    Fin 2×{d // d.length=k∧j d} from⟨fun⟨l,e,n⟩=>match l,e,n with
    | a :: t,e,n=>⟨a,s2_j a t,(w t a).2.trans (Nat.succ.inj e),(v t a).mp n⟩,
    fun⟨a,d,e,n⟩=>⟨a :: s2_u a d,congrArg (· + 1) ((o d a).2.trans e),
     (v _ a).mpr ((o d a).1.symm▸n)⟩,
    fun⟨l,e,_⟩=>by cases l with | nil=>cases e | cons a t=>simp[(w t a).1],
    fun⟨a,d,_,_⟩=>Prod.ext rfl (Subtype.ext (o d a).1)⟩),
    card_prod,Nat.card_fin,←Nat.card_congr (s2_U j k),←noRunCount,s2_F]
 rcases s2_y Nat.prime_three {freeProPGen 3 2 0^3,freeProPGen 3 2 1^3} with⟨y,C⟩
 rcases s2_ah Nat.prime_two with⟨α,f,_,_,_,z,u,_⟩
 obtain rfl:=(z _ s2_Y.1 s2_Y.2).symm;have q:0<(1+sqrt 5)/2:=one_pos.trans f
 refine⟨y,C,x,s2_ai (K:=4) f (by norm_num) x (fun m hm=> ?_) fun m=>match m with
  | 0=>by norm_num
  | k+1=>by
   rw[if_neg k.succ_ne_zero,Nat.cast_mul,Nat.cast_ofNat,←s2_F,pow_succ]
   have h:=(u k).2;rw[pow_one,div_mul_eq_mul_div,le_div_iff₀ q] at h
   nlinarith[le_mul_of_one_le_right (Nat.cast_nonneg (noRunCount 2 k)) f.le,
    le_mul_of_one_le_right (pow_nonneg q.le k) f.le]⟩
 rcases Nat.exists_eq_succ_of_ne_zero (by omega:m≠0) with⟨k,rfl⟩
 rw[if_neg k.succ_ne_zero,Nat.cast_mul,Nat.cast_ofNat,←s2_F,pow_succ];nlinarith[(u k).1,pow_pos q k]
private theorem s2_ap {p : ℕ} (a : p.Prime) :augGrowthRate p (FreeProP p 0)=1:=by
 have e:∀ᶠ n in atTop,augCodim p (FreeProP p 0) n=1:=(eventually_ge_atTop 1).mono fun n h=>
  let⟨k,r⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:n≠0)
  by rw[r,s2_C a,sum_range_succ'];simp
 exact(s2_X le_rfl one_pos one_pos (e.mono fun _ h=>by simp[h])
  (e.mono fun _ h=>by simp[h])).trans ofReal_one
private theorem s2_as {p : ℕ} {Q : Type} [Group Q] [TopologicalSpace Q] (c : IsProPGroup p Q)
 [Finite Q] :augGrowthRate p Q=1:=by
 have _:=c.2.2.2.1;have _:(⊥:Subgroup Q).FiniteIndex:=⟨by simp[Nat.card_pos.ne']⟩
 exact(open_normal_loewy_sandwich c ⊥ (isClosed_singleton (x:=(1:Q))) ‹_›).2.2.2.2.2.2.mp<|
  (augGrowthRate_congr_of_mulEquiv (⟨⟨fun _:(⊥:Subgroup Q)=>1,fun _=>1,fun x=>Subtype.ext x.2.symm,
   fun x=>Subtype.ext<|funext fun N=>let⟨g,h⟩:=mk_surjective (x.1 N);(h ▸
    FreeGroup.induction_on g rfl (fun i=>i.elim0) (fun i _=>i.elim0) fun _ _ a b=>
     (mk_mul ..).trans ((congrArg₂ (· * ·) a b).trans (one_mul 1)):x.1 N=1).symm⟩,fun _
      _=>rfl⟩:_≃*FreeProP p 0)
   continuous_const continuous_const).2.trans (s2_ap c.1)
private theorem s2_aC {p d : ℕ} (a : p.Prime) (hd : 1 ≤ d) (H : Subgroup (FreeProP p d))
 [H.Normal] (x : IsClosed (H : Set (FreeProP p d))) (g : H.FiniteIndex) :
 IsOpen (H:Set (FreeProP p d))∧IsProPGroup p H∧IsTopFG H∧(∃ k,H.index=p^k) ∧
  (∃ e:H≃*FreeProP p (1+H.index*(d-1)),Continuous e∧Continuous e.symm) ∧
  (∀ n,augCodim p H n=∑ j∈range n,((1+H.index*(d-1):ℕ):ENNReal)^j) ∧
  augGrowthRate p H=((1+H.index*(d-1):ℕ):ENNReal):=by
 rcases open_normal_loewy_sandwich (s2_s a) H x g with⟨f,i,_⟩
 rcases s2_az a H ‹_› f with⟨K,v,c⟩;have _:K.1.FiniteIndex:=⟨c▸g.index_ne_zero⟩
 rcases s2_aM hd K.1 with⟨t⟩;rcases s2_aL a K with⟨s,w,l⟩
 rcases s2_aJ a (t.trans (FreeGroup.freeGroupCongr (finCongr (by rw[←c])))) with⟨u,z,m⟩
 let eh:H≃*(s2_b K:Subgroup (FreeProP p d)):=MulEquiv.subgroupCongr v
 let e:=(eh.trans s.symm).trans u
 have h:Continuous e:=z.comp (l.comp
  ((continuous_subtype_val:Continuous (Subtype.val:H→_)).subtype_mk _))
 have b:Continuous e.symm:=
  ((continuous_subtype_val:Continuous (Subtype.val:s2_b K→_)).subtype_mk _).comp (w.comp m)
 rcases augGrowthRate_congr_of_mulEquiv (p:=p) e h b with⟨y,q⟩
 exact⟨f,i,s2_9 (s2_v a) e.symm.toMonoidHom b e.symm.surjective,
  let⟨k,o⟩:=K.2.2;⟨k,c.trans o⟩,⟨e,h,b⟩,fun n=>(y n).trans (s2_C a n),
  q.trans (s2_J a (by omega))⟩
private theorem s2_aB {p a b : ℕ} (c : p.Prime) (hb : 1 ≤ b) :
 ∃(H:Subgroup (FreeProP p a×FreeProP p b)) (_:H.Normal),
  IsClosed (H:Set (FreeProP p a×FreeProP p b)) ∧ ¬H.FiniteIndex ∧
   IsProPGroup p (FreeProP p a×FreeProP p b)∧IsTopFG (FreeProP p a×FreeProP p b) ∧
   augGrowthRate p H=augGrowthRate p (FreeProP p a) ∧
   augGrowthRate p ((FreeProP p a×FreeProP p b)⧸H)=augGrowthRate p (FreeProP p b) ∧
   augGrowthRate p (FreeProP p a×FreeProP p b) =
    max (augGrowthRate p (FreeProP p a)) (augGrowthRate p (FreeProP p b)):=by
 let f:=MonoidHom.snd (FreeProP p a) (FreeProP p b)
 rcases direct_product_augGrowthRate_max (s2_s (d:=a) c) (s2_s (d:=b) c) with⟨g,m,k⟩
 have _:=(s2_s (d:=b) c).2.2.2.1;have _:=g.2.2.1
 have _:CompactSpace (_⧸f.ker):=Quotient.compactSpace
 let e:=quotientKerEquivOfSurjective f fun u=>⟨(1,u),rfl⟩
 have i:Continuous e:=isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr continuous_snd
 refine⟨f.ker,f.normal_ker,(isClosed_singleton (x:=(1:FreeProP p b))).preimage
  continuous_snd,fun l=> ?_,g,m (s2_v c) (s2_v c),
  (augGrowthRate_congr_of_mulEquiv ⟨⟨fun x=>x.1.1,fun u=>⟨(u,1),rfl⟩,
   fun⟨⟨_,_⟩,h⟩=>Subtype.ext (Prod.ext rfl h.symm),fun _=>rfl⟩,fun _ _=>rfl⟩
   (continuous_fst.comp continuous_subtype_val)
   ((continuous_id.prodMk continuous_const).subtype_mk _)).2,
  (augGrowthRate_congr_of_mulEquiv e i (s2_0 e i)).2,k⟩
 have _:Finite (FreeProP p b):=Nat.finite_of_card_ne_zero
  ((Nat.card_congr e.symm.toEquiv).trans_ne l.index_ne_zero)
 rcases s2_M c (⟨0,by omega⟩:Fin b) (Nat.card (FreeProP p b)) with⟨K,j⟩
 exact(Nat.lt_pow_self c.one_lt).not_ge
  (j.symm.trans_le (Nat.card_le_card_of_surjective _ (s2_ao K)))
end Slice2

/-- Augmentation codimensions and growth rate of `FreeProP p d`. -/
theorem freeProP_augCodim_and_growth {p d : ℕ} (hp : Nat.Prime p) :
    IsProPGroup p (FreeProP p d) ∧
      IsTopFG (FreeProP p d) ∧
      (∀ n : ℕ, augCodim p (FreeProP p d) n = ∑ j ∈ Finset.range n, (d : ENNReal) ^ j) ∧
      (1 ≤ d → augGrowthRate p (FreeProP p d) = (d : ENNReal)) := by
 exact⟨s2_x hp,s2_v hp,s2_C hp,s2_J hp⟩

/-- Growth rate `1` of the trivial group `FreeProP p 0`. -/
theorem freeProP_zero_augGrowthRate {p : ℕ} (hp : Nat.Prime p) :
    augGrowthRate p (FreeProP p 0) = 1 := by
 exact s2_ap hp

/-- Schreier growth formula for open normal subgroups of `FreeProP p d`. -/
theorem freeProP_open_normal_schreier_growth {p d : ℕ} (hp : Nat.Prime p) (hd : 1 ≤ d) :
    (∀ (H : Subgroup (FreeProP p d)) [H.Normal],
      IsClosed (H : Set (FreeProP p d)) → H.FiniteIndex →
        IsOpen (H : Set (FreeProP p d)) ∧ IsProPGroup p H ∧ IsTopFG H ∧
          (∃ k : ℕ, H.index = p ^ k) ∧
          (∃ e : H ≃* FreeProP p (1 + H.index * (d - 1)), Continuous e ∧ Continuous e.symm) ∧
          (∀ n : ℕ, augCodim p H n =
            ∑ j ∈ Finset.range n, ((1 + H.index * (d - 1) : ℕ) : ENNReal) ^ j) ∧
          augGrowthRate p H = ((1 + H.index * (d - 1) : ℕ) : ENNReal)) ∧
    (∀ k : ℕ, ∃ H : Subgroup (FreeProP p d),
      H.Normal ∧ IsClosed (H : Set (FreeProP p d)) ∧ H.FiniteIndex ∧
        H.index = p ^ k ∧ augGrowthRate p H = ((1 + p ^ k * (d - 1) : ℕ) : ENNReal)) := by
 refine⟨fun H _=>s2_aC hp hd H,fun k=> ?_⟩;rcases s2_M hp (⟨0,by omega⟩:Fin d) k with⟨K,hK⟩
 let H:Subgroup (FreeProP p d):=s2_b K;have _:H.Normal:=s2_r K
 have c:=s2_O (s2_w K);have i:H.index=p^k:=(s2_ad K).trans hK
 have f:H.FiniteIndex:=⟨i▸pow_ne_zero k hp.ne_zero⟩
 exact⟨H,‹_›,c,f,i,i▸(s2_aC hp hd H c f).2.2.2.2.2.2⟩

/-- Vinberg-Golod-Shafarevich lower bound for `FreeProP p d / R`. -/
theorem vinberg_golod_shafarevich_lower_bound {p d r : ℕ} (hp : Nat.Prime p) (hd : 1 ≤ d)
    (rels : Fin r → FreeProP p d) (w : Fin r → ℕ) (hw : ∀ i : Fin r, 2 ≤ w i)
    (hdepth : ∀ i : Fin r,
      groupLike p (FreeProP p d) (rels i) - 1 ∈ augIdeal p (FreeProP p d) ^ (w i)) :
    let R : Subgroup (FreeProP p d) := (Subgroup.normalClosure (Set.range rels)).topologicalClosure
    R.Normal ∧ IsClosed (R : Set (FreeProP p d)) ∧ IsProPGroup p (FreeProP p d ⧸ R) ∧
      IsTopFG (FreeProP p d ⧸ R) ∧
      ∀ t₀ : ℝ, 0 < t₀ → t₀ < 1 → 1 - (d : ℝ) * t₀ + (∑ i : Fin r, t₀ ^ (w i)) < 0 →
        ENNReal.ofReal (1 / t₀) ≤ augGrowthRate p (FreeProP p d ⧸ R) ∧
          1 < augGrowthRate p (FreeProP p d ⧸ R) ∧ Infinite (FreeProP p d ⧸ R) := by
 have _:=hd;rcases s2_y hp (Set.range rels) with⟨P,Q⟩
 refine⟨inferInstance,isClosed_closure,P,Q,fun t u v l=> ?_⟩;have m:1<1/t:=(one_lt_div u).mpr v
 have q:ENNReal.ofReal (1/t)≤augGrowthRate p (FreeProP p d⧸_):=
  (s2_X (f:=fun n=> .ofReal (t*(1/t)^n)) (α:=1/t) m.le u u
   (.of_forall fun _=>le_rfl) (.of_forall fun _=>le_rfl)).symm.trans_le<|Filter.limsup_le_limsup
   ((Filter.eventually_ge_atTop 1).mono fun n h=>by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega:n≠0) with⟨N,rfl⟩
    exact ENNReal.rpow_le_rpow (s2_aO hp rels w hw hdepth u l N) (by positivity))
 have z:=(ENNReal.ofReal_one▸(ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr m).trans_le q
 exact⟨q,z,not_finite_iff_infinite.mp fun _=>(s2_as P▸z).false⟩

/-- Golden-ratio and `p`-nacci growth rates of `FreeProdZCp p` and `FreeProdC3C3`. -/
theorem golden_ratio_and_pnacci_augGrowthRate :
    (∀ {p : ℕ}, Nat.Prime p →
      IsProPGroup p (FreeProdZCp p) ∧ IsTopFG (FreeProdZCp p) ∧
        (∀ n : ℕ, augCodim p (FreeProdZCp p) n =
          ∑ m ∈ Finset.range n, (noRunCount p m : ENNReal)) ∧
        ∃ α : ℝ, 1 < α ∧ α < 2 ∧ α ^ (p + 1) - 2 * α ^ p + 1 = 0 ∧
          1 - 2 * α⁻¹ + α⁻¹ ^ (p + 1) = 0 ∧
          (∀ β : ℝ, 1 < β → β ^ (p + 1) - 2 * β ^ p + 1 = 0 → β = α) ∧
          augGrowthRate p (FreeProdZCp p) = ENNReal.ofReal α) ∧
    (∀ m : ℕ, noRunCount 2 m = fibSeq (m + 2)) ∧
    augGrowthRate 2 (FreeProdZCp 2) = ENNReal.ofReal ((1 + Real.sqrt 5) / 2) ∧
    (∃ H : Subgroup (FreeProdZCp 2),
      H.Normal ∧ IsClosed (H : Set (FreeProdZCp 2)) ∧ H.FiniteIndex ∧ H.index = 2 ∧
        IsProPGroup 2 H ∧ IsTopFG H ∧
        (∃ e : H ≃* FreeProP 2 2, Continuous e ∧ Continuous e.symm) ∧ augGrowthRate 2 H = 2) ∧
    IsProPGroup 3 FreeProdC3C3 ∧ IsTopFG FreeProdC3C3 ∧
    (∀ n : ℕ, augCodim 3 FreeProdC3C3 n =
      ∑ m ∈ Finset.range n, ((if m = 0 then 1 else 2 * fibSeq (m + 1) : ℕ) : ENNReal)) ∧
    augGrowthRate 3 FreeProdC3C3 = ENNReal.ofReal ((1 + Real.sqrt 5) / 2) := by
 refine⟨fun{p}hp=> ?_,s2_F,?_,s2_aP,s2_N.1,s2_N.2.1,s2_N.2.2.1,s2_N.2.2.2⟩
 · rcases s2_ah hp with⟨α,a,b,c,d,u,_,g⟩;rcases s2_y hp {freeProPGen p 2 1^p} with⟨x,y⟩
   exact⟨x,y,s2_aI hp,α,a,b,c,d,u,g⟩
 · rcases s2_ah Nat.prime_two with⟨_,_,_,_,_,u,_,g⟩;rw[g,u _ s2_Y.1 s2_Y.2]

/-- Refutation of all three subgroup growth questions for every prime `p`. -/
theorem ray_all_three_questions_refuted {p : ℕ} (hp : Nat.Prime p) :
    (∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G), IsProPGroup p G ∧ IsTopFG G ∧
      ∃ (H : Subgroup G) (_ : H.Normal), IsClosed (H : Set G) ∧ H.FiniteIndex ∧ H.index = p ∧
        augGrowthRate p G = 2 ∧ augGrowthRate p H = (p + 1 : ENNReal) ∧
        augGrowthRate p (G ⧸ H) = 1 ∧ augGrowthRate p H ≠ augGrowthRate p G ∧
        ¬ (augGrowthRate p H ≤ augGrowthRate p G) ∧
        augGrowthRate p H * augGrowthRate p (G ⧸ H) ≠ augGrowthRate p G) ∧
    (∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G), IsProPGroup p G ∧ IsTopFG G ∧
      ∃ (H : Subgroup G) (_ : H.Normal), IsClosed (H : Set G) ∧
        augGrowthRate p H = 2 ∧ augGrowthRate p (G ⧸ H) = 2 ∧ augGrowthRate p G = 2 ∧
        augGrowthRate p H * augGrowthRate p (G ⧸ H) = 4 ∧
        augGrowthRate p G < augGrowthRate p H * augGrowthRate p (G ⧸ H)) ∧
    (∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G), IsProPGroup p G ∧ IsTopFG G ∧
      ∃ (H : Subgroup G) (_ : H.Normal), IsClosed (H : Set G) ∧ ¬ H.FiniteIndex ∧
        augGrowthRate p H = 1 ∧ augGrowthRate p G = 2 ∧
        augGrowthRate p H < augGrowthRate p G) := by
 have g1:augGrowthRate p (FreeProP p 1)=1:=by simpa using s2_J hp (d:=1) le_rfl
 have g2:augGrowthRate p (FreeProP p 2)=2:=by simpa using s2_J hp (d:=2) (by omega)
 refine⟨?_,?_,?_⟩
 · rcases(freeProP_open_normal_schreier_growth hp (d:=2) (by omega)).2 1 with⟨H,n,c,f,i,r⟩
   rw[pow_one] at i r;have _:H.Normal:=n;have _:Finite (FreeProP p 2⧸H):=Nat.finite_of_card_ne_zero
    f.index_ne_zero
   have x:augGrowthRate p H=p+1:=by simp[r,add_comm]
   have y:=s2_as (s2_aA (s2_s hp) H c)
   have l:(2:ENNReal)<p+1:=by exact_mod_cast (by have:=hp.two_le;omega:2<p+1)
   exact⟨FreeProP p 2,inferInstance,inferInstance,s2_x hp,s2_v hp,H,n,c,f,i,g2,x,y,
    by simpa[x,g2] using l.ne',by simpa[x,g2] using l.not_ge,by simpa[x,y,g2] using l.ne'⟩
 · rcases s2_aB (a:=2) (b:=2) hp (by omega) with⟨H,n,c,_,G,F,u,v,w⟩
   simp only[g2,max_self] at u v w
   exact⟨_,_,_,G,F,H,n,c,u,v,w,by norm_num [u,v],by norm_num [u,v,w]⟩
 · rcases s2_aB (a:=1) (b:=2) hp (by omega) with⟨H,n,c,f,G,F,u,_,w⟩
   simp only[g1,g2,max_eq_right one_le_two] at u w;exact⟨_,_,_,G,F,H,n,c,f,u,w,by norm_num [u,w]⟩

/-- Subgroup generated by `m`-th powers of `H`. -/
def subgroupPow {Q : Type} [Group Q] (H : Subgroup Q) (m : ℕ) : Subgroup Q :=
  Subgroup.closure { x : Q | ∃ g ∈ H, g ^ m = x }

/-- Modular Lazard-Zassenhaus filtration of a group. -/
def lazardSubgroup (p : ℕ) (Q : Type) [Group Q] (k : ℕ) : Subgroup Q :=
  ⨆ (c : ℕ) (_ : 1 ≤ c) (j : ℕ) (_ : k ≤ c * p ^ j),
    subgroupPow ((⊤ : Subgroup Q).lowerCentralSeries (c - 1)) (p ^ j)

section Slice3
open Subgroup Finset Submodule MonoidAlgebra QuotientGroup Function Filter ENNReal Fintype
open List (ofFn ofFn_succ ofFn_eq_map map_ofFn finRange range')
open Real (exp exp_pos)
open Fin (elim0)
open Nat (card_congr card_pos cast_pos zero_le succ_mul mul_le_mul_left succ_pos)
open Submodule (mul_induction_on mul_mem_mul)
open ENNReal (ofReal rpow_le_rpow rpow_mul rpow_one)
open IsPGroup (iff_card)
private theorem s3_o {G : Type} [Group G] {H K : Subgroup G} {g h : G} : g ∈ H → h ∈ K → g * h * g⁻¹
  * h⁻¹ ∈ ⁅H, K⁆:=commutator_mem_commutator
private theorem s3_B {a b c : ℝ} : a ≤ b → 0 ≤ c → c * a ≤ c * b:=mul_le_mul_of_nonneg_left
private noncomputable def s3_I:= @openNormalTransition
private def s3_l:= @zassenhausSubgroup
private theorem s3_z {G : Type} [Group G] {H K : Subgroup G} : H ≤ K → H.relIndex K * K.index =
  H.index:=relIndex_mul_index
private theorem s3_M {n m : ℕ} : m ≤ n → n - m + m = n:=Nat.sub_add_cancel
private noncomputable def s3_O:= @finiteAugSubmodule
private theorem s3_W {n : ℕ} : n ≠ 0 → 0 < n:=Nat.pos_of_ne_zero
private def s3_e:= @finiteZassenhaus
private theorem s3_p {G : Type} [Group G] (x : G) : x ∈ (⊤ : Subgroup G):=Subgroup.mem_top x
private def s3_t:= @Subgroup.closure
private noncomputable def s3_g:= @finiteAugIdeal
private theorem s3_k {G : Type} [Group G] (N : Subgroup G) [N.Normal] : Surjective (mk'
  N):=mk'_surjective N
private theorem s3_n {H Q : Type} {x y : ProPWreath H Q} : x.base = y.base → x.top = y.top → x =
  y:=ProPWreath.ext
private noncomputable def s3_C:= @finiteAugCodim
private noncomputable def s3_m:= @zassenhausDim
private def s3_Z:= @topOpenNormal
private def s3_J:= @IsProPGroup
private def s3_X:= @subgroupPow
variable {p : ℕ} {G H Q R : Type} [Group G] [Group H] [Group Q] [Group R]
private def s3_b (a b : G) : G:=a*b*a⁻¹*b⁻¹
private def s3_d : ℕ → Subgroup G:=(⊤:Subgroup G).lowerCentralSeries
private theorem s3_E : ∀ n, (s3_d (G := G) n).Normal
 | 0=>normal_top | n+1=>let _ :=s3_E n;commutator_normal (s3_d n) ⊤
private theorem s3_R : Antitone (s3_d (G := G)):=
 Subgroup.lowerCentralSeries_antitone ⊤
private def s3_K {D : Subgroup G} (J : D.Normal) (a : G) : Subgroup G:=
 ⟨⟨⟨{b | s3_b a b∈D},fun{x y} o O=>(by
  change s3_b a (x*y)∈D;rw[show s3_b a (x*y)=s3_b a x*(x*s3_b a y*x⁻¹) by simp[s3_b];group];exact
  mul_mem o (J.conj_mem _ O x))⟩,by simp[s3_b]⟩,fun{x} o=>(by
  simpa[show s3_b a x⁻¹=x⁻¹*(s3_b a x)⁻¹*x by simp[s3_b];group] using J.conj_mem _ (inv_mem o) x⁻¹)⟩
private theorem s3_A {D : Subgroup G} {a b : G} (h : s3_b a b ∈ D) : s3_b b a ∈ D:=by
 simpa[show s3_b b a=(s3_b a b)⁻¹ by simp[s3_b];group] using inv_mem h
private theorem s3_S : ∀ i j, ⁅s3_d (G := G) i, s3_d (G := G) j⁆ ≤ s3_d (i + j + 1)
 | _,0=>(Nat.add_zero _)▸le_rfl
 | i,j+1=>by
    have o:=s3_E (G:=G) (i+(j+1)+1);have J:= @commutator_mem_commutator G _;have h1: ⁅⁅s3_d i,s3_d
     j⁆,⊤⁆ ≤ _ :=commutator_mono (s3_S i j) le_rfl;have h2: ⁅⁅(⊤:Subgroup G),s3_d i⁆,s3_d j⁆ ≤s3_d
     (i+(j+1)+1):=(by rw[commutator_comm ⊤,(by omega:i+(j+1)+1=i+1+j+1)];exact s3_S (i+1) j)
    refine commutator_le.2 fun a ha _ hx=>(commutator_le.2 fun b hb c O=>show s3_b a (s3_b b c)∈ _
     from s3_A (show s3_b (s3_b b c) a∈s3_d (i+(j+1)+1) from ?_):s3_d (j+1)≤s3_K o a) hx
    rw[show s3_b (s3_b b c) a=b*((a*s3_b (s3_b a⁻¹ b⁻¹) c*a⁻¹)*(c*s3_b (s3_b c⁻¹ a) b⁻¹*c⁻¹))⁻¹*b⁻¹
     by simp[s3_b];group]
    exact o.conj_mem _ (inv_mem (mul_mem (o.conj_mem _ (h1 (J (J (inv_mem ha) (inv_mem hb)) O)) a)
     (o.conj_mem _ (h2 (J (J (inv_mem O) ha) (inv_mem hb))) c))) b
private def s3_f (f : ℕ → G) (n : ℕ) : G:=(f n)⁻¹*f (n+1)
private def s3_q : ℕ → (ℕ → G) → ℕ → G
 | 0,f=>f | j+1,f=>s3_q j (s3_f f)
private def s3_i (M : ℕ → Subgroup G) (K d : ℕ) (f : ℕ → G) : Prop:=
 ∀ j ≤ K,∀ n,s3_q j f n∈M (d+j)
private def s3_c (s K : ℕ) : Subgroup Q:=
 ⨆ (c:ℕ) (_ :s≤c) (a:ℕ) (_ :K≤c*p^a),s3_X (s3_d (c-1)) (p^a)
private theorem s3_ah {H : Subgroup Q} (J : H.Normal) (m : ℕ) : (s3_X H m).Normal:=
 ⟨fun _ o y=>closure_induction (fun _ ⟨g,hg,e⟩=>by
  rw[←e,←conj_pow];exact subset_closure ⟨_,(J.conj_mem g hg y),rfl⟩) (by simp) (fun _ _ _ _ a b=>by
  simpa[mul_assoc] using mul_mem a b) (fun _ _ a=>by simpa[mul_inv_rev,mul_assoc] using inv_mem a)
  o⟩
private theorem s3_F (s K : ℕ) : (s3_c (p := p) (Q := Q) s K).Normal:=
 @iSup_normal _ _ _ _ fun _ => @iSup_normal _ _ _ _ fun _ => @iSup_normal _ _ _ _ fun _ =>
  @iSup_normal _ _ _ _ fun _ =>s3_ah (s3_E (G:=Q) _) _
private theorem s3_j {a b A B : ℕ} (o : b ≤ a) (hK : B ≤ A) : s3_c (p := p) (Q := Q) a A ≤ s3_c (p
  := p) b B:=
 iSup₂_le fun c O=>iSup₂_le fun j J=>le_iSup₂_of_le c (o.trans O) (le_iSup₂_of_le j (hK.trans J)
  le_rfl)
private theorem s3_s {s K c a : ℕ} (o : s ≤ c) (O : K ≤ c * p ^ a) {g : Q} (J : g ∈ s3_d (c - 1)) :
  g ^ p ^ a ∈ s3_c (p := p) s K:=
 (le_iSup₂_of_le c o (le_iSup₂_of_le a O le_rfl): _ ≤s3_c s K) (subset_closure ⟨_,J,rfl⟩)
private theorem s3_af (hp : Nat.Prime p) {O J K1 K2 S K : ℕ} (hs1 : 1 ≤ O) (hs2 : O ≤ J) (hK1 : K1 ≤
  K2) (hS2 : J ≤ S) (hS : S ≤ O + J) (hKm : K ≤ p * (K1 + K2)) (hKp : K ≤ (p - 1) * K1 + K2) (hc : ∀
  a b A B, 1 ≤ a → 1 ≤ b → S ≤ a + b → ⁅s3_c (p := p) (Q := Q) a A, s3_c (p := p) (Q := Q) b B⁆ ≤
  s3_c (p := p) (a + b) (A + B))
 (hpw : ∀ a A, S ≤ a → ∀ g ∈ s3_c (p := p) (Q := Q) a A, g ^ p ∈ s3_c (p := p) a (p * A))
 {x z : Q} (hx : x ∈ s3_c (p := p) O K1) (hz : z ∈ s3_c (p := p) J K2) :
 (O = J → K1 = K2 → (x ^ p * z ^ p)⁻¹ * (x * z) ^ p ∈ s3_c (p := p) S K) ∧
 (z ^ p ∈ s3_c (p := p) J K → (x ^ p)⁻¹ * (x * z) ^ p ∈ s3_c (p := p) J K):=by
 have _ :=hp.two_le;let M:ℕ→Subgroup Q:=fun k=>if k=0 then ⊤ else s3_c (p:=p) ((k-1)*O+J) ((k-1)*K1+
  K2);have hnm:∀ i,(M i).Normal:=(fun i=>by dsimp[M];split_ifs<;> [exact normal_top;exact s3_F _ _])
 have han:Antitone M:=(antitone_nat_of_succ_le fun i=>by
  cases i<;>simp only[M,Nat.succ_ne_zero,↓reduceIte,le_top]
  exact s3_j (by dsimp;nlinarith) (by dsimp;nlinarith))
 have hcm (i j:ℕ) (hi:0< i) (o:0<j): ⁅M i,M j⁆ ≤M (i+j):=by
  have e:i+j-1=i-1+(j-1)+1:=by omega
  simp only[M,Nat.ne_of_gt hi,Nat.ne_of_gt o,Nat.ne_of_gt (add_pos hi o),↓reduceIte];exact(hc _ _ _
   _ (by nlinarith) (by nlinarith) (by nlinarith)).trans (s3_j (by rw[e];nlinarith) (by
   rw[e];nlinarith))
 have mo:∀ {K a b g},a≤b→s3_i M K b g→s3_i M K a g:=fun h hg j o n=>han (Nat.add_le_add_right h j)
  (hg j o n)
 have mk:∀ {K d g},(∀ n,g n∈M d)→s3_i M K (d+1) (s3_f g)→s3_i M (K+1) d g
  | _,_,_,h0,_,0,_,n=>h0 n
  | _,d,_,_,h1,j+1,o,n=>
     (by omega:d+1+j=d+(j+1))▸h1 j (Nat.le_of_succ_le_succ o) n
 have df:∀ {K d g},s3_i M (K+1) d g→s3_i M K (d+1) (s3_f g):=fun{_ d _} hg j o n=>(by
  omega:d+(j+1)=d+1+j)▸hg (j+1) (Nat.succ_le_succ o) n
 have wk:∀ {K d g},s3_i M (K+1) d g→s3_i M K d g:=fun hg j o=>hg j (Nat.le_succ_of_le o)
 have c0:∀ i j,⁅M i,M j⁆ ≤M (i+j)
  | 0,j=>(zero_add j).symm▸commutator_le.2 fun a _ b hb=>by
     simpa[commutatorElement_def,mul_assoc] using mul_mem ((hnm j).conj_mem b hb a) (inv_mem hb)
  | i+1,0=>commutator_le.2 fun a ha b _ =>by
     simpa[commutatorElement_def,mul_assoc] using mul_mem ha ((hnm _).conj_mem _ (inv_mem ha) b)
  | i+1,j+1=>hcm _ _ i.succ_pos j.succ_pos
 have ed:∀ (u:ℕ→Q) n,u (n+1)=u n*s3_f u n:=fun _ _ =>by simp[s3_f]
 have op:∀ K,(∀ d u,s3_i M K d u→s3_i M K d fun n=>(u n)⁻¹)∧(∀ d u v,s3_i M K d u→s3_i M K d v→s3_i
  M K d fun n=>u n*v n)∧(∀ d,1≤d→∀ x y,s3_i M K 0 x→s3_i M K d y→s3_i M K d fun n=>x n*y n*(x n)⁻¹)∧
  ∀ a b x y,s3_i M K a x→s3_i M K b y→s3_i M K (a+b) fun n=>s3_b (x n) (y n):=
  Nat.rec (let p0:∀ {d g},(∀ n,g n∈M d)→s3_i M 0 d g:=fun h j o=>Nat.eq_zero_of_le_zero o▸h
   ⟨fun _ _ u=>p0 fun n=>inv_mem (u 0 le_rfl n),fun _ _ _ u v=>p0 fun n=>mul_mem (u 0 le_rfl n) (v 0
    le_rfl n),fun d _ x _ _ y=>p0 fun n=>(hnm d).conj_mem _ (y 0 le_rfl n) (x n),fun a b _ _ x y=>p0
    fun n=>c0 a b (s3_o (x 0 le_rfl n) (y 0 le_rfl n))⟩)
   fun K ⟨iv,ml,cj,cm⟩=>by
    have ci:=fun d h x y hx hy=>by simpa using cj d h _ y (iv 0 x hx) hy
    have z:=K.succ.zero_le;refine⟨fun d u hu=>mk (fun n=>inv_mem (hu 0 z n)) ?_,fun d u v hu hv=>mk
     (fun n=>mul_mem (hu 0 z n) (hv 0 z n)) ?_,fun d _ x y hx hy=>mk (fun n=>(hnm d).conj_mem _ (hy
     0 z n) (x n)) ?_,fun a b x y hx hy=>mk (fun n=>c0 a b (s3_o (hx 0 z n) (hy 0 z n))) ?_⟩
    · exact(funext fun _ =>by
       simp[s3_f];group:s3_f (fun n=>(u n)⁻¹)=fun n=>u n*(s3_f u n)⁻¹*(u n)⁻¹)▸
       cj _ d.succ_pos _ _ (mo d.zero_le (wk hu)) (iv _ _ (df hu))
    · exact(funext fun _ =>by
       simp[s3_f];group:s3_f (fun n=>u n*v n)=fun n=>(v n)⁻¹*s3_f u n*v n*s3_f v n)▸
       ml _ _ _ (ci _ d.succ_pos _ _ (mo d.zero_le (wk hv)) (df hu)) (df hv)
    · exact(funext fun n=>by
       change _ *(x (n+1)*y (n+1)*(x (n+1))⁻¹)= _;rw[ed x,ed y];simp[s3_b];group:
       s3_f (fun n=>x n*y n*(x n)⁻¹)=fun n=>x n*(s3_b (y n)⁻¹ (s3_f x n)*(s3_f x n*s3_f y n*(s3_f x
        n)⁻¹))*(x n)⁻¹)▸
       cj _ d.succ_pos _ _ (wk hx) (ml _ _ _ (cm d 1 _ _ (iv _ _ (wk hy)) (df hx)) (cj _ d.succ_pos
        _ _ (mo (zero_le 1) (df hx)) (df hy)))
    · have x0:=mo a.zero_le (wk hx);have y0:=mo b.zero_le (wk hy);have sp:=(a+b).succ_pos;have se:∀
       k (u:ℕ→Q) m,s3_q k (fun i=>u (i+1)) m=s3_q k u (m+1):=Nat.rec (fun _ _ =>rfl) fun _ ik u=>ik
       (s3_f u)
      exact(funext fun n=>by change _ *s3_b (x (n+1)) (y (n+1))= _;rw[ed x,ed y];simp[s3_b];group:
       s3_f (fun n=>s3_b (x n) (y n))=fun n=>y n*(x n*((y n)⁻¹*s3_b (s3_f x n) (y n)*y n)*(x n)⁻¹)*
        (y n)⁻¹*(y n*s3_b (x (n+1)) (s3_f y n)*(y n)⁻¹))▸
       ml _ _ _ (cj _ sp _ _ y0 (cj _ sp _ _ x0 (ci _ sp _ _ y0 fun j o n=>(by
        omega:a+1+b+j=a+b+1+j)▸cm _ _ _ _ (df hx) (wk hy) j o n))) (cj _ sp _ _ y0 (cm a (b+1) _ _
        (fun j o n=>se j x n▸wk hx j o (n+1)) (df hy)))
 rcases op p with⟨iv,ml,_⟩;have bn:∀ k,∀ g ∈ M k,s3_i M p 0 fun n=>g^n.choose k:=fun k g hg=>by
  have e:∀ j (u:Q) m n,s3_q j (fun i=>u^i.choose m) n=if j≤m then u^n.choose (m-j) else 1:=Nat.rec
   (by simp[s3_q]) fun j ij u m n=>by
   cases m with
   | zero=>rw[s3_q,(funext fun _ =>by simp[s3_f]:s3_f _ =fun i=>(1:Q)^i.choose 0),ij];simp
   | succ m=>
      rw[s3_q,(funext fun i=>by simp[s3_f,Nat.choose_succ_succ,add_comm (i.choose m),pow_add]:
       s3_f _ =fun i=>u^i.choose m),ij];by_cases h:j≤m<;>simp[h]
  intro j _ n;rw[zero_add,e];split_ifs with h<;> [exact han h (pow_mem hg _);exact one_mem _]
 have fd:∀ f,s3_i M p 0 f→f 0=1→∃ c:ℕ→Q,c 1=f 1∧(∀ k,1≤k→k≤p→c k∈M k)∧f p=((range' 1 p).map fun k=>c
  k^p.choose k).prod:=fun f hf hf0=>by
  have zk:∀ k (g:ℕ→Q),(∀ n < k,g n=1)→s3_q k g 0=g k:=Nat.rec (fun _ _ =>rfl) fun k ik g hg=>by
    rw[s3_q,ik _ fun n _ =>by simp[s3_f,hg n (by omega),hg (n+1) (by omega)]];simp[s3_f,hg k
     k.lt_succ_self]
  let h:ℕ→ℕ→Q:=Nat.rec f fun r hm n=>(hm (r+1)^n.choose (r+1))⁻¹*hm n
  have hh:∀ m ≤ p,s3_i M p 0 (h m)∧(∀ n ≤ m,h m n=1)∧(1≤m→h (m-1) m∈M m):=Nat.rec (fun _ =>⟨hf,fun n
   hn=>Nat.eq_zero_of_le_zero hn▸hf0,fun h=>absurd h (Nat.not_succ_le_zero 0)⟩) fun m im hm=>by
    rcases im (by omega) with⟨hp',hz,_⟩;have cm':h m (m+1)∈M (m+1):=by
     rw[←zk _ _ fun n _ =>hz n (by omega)];simpa using hp' (m+1) hm 0
    refine⟨ml 0 _ _ (iv 0 _ (bn _ _ cm')) hp',fun n hn=> ?_,fun _ =>cm'⟩
    change(h m (m+1)^n.choose (m+1))⁻¹*h m n=1
    rcases lt_or_eq_of_le hn with lt | rfl<;> [simp[Nat.choose_eq_zero_of_lt lt,hz n (by
     omega)];simp]
  have pr:∀ m,f p=((range' 1 m).map fun k=>h (k-1) k^p.choose k).prod*h m p:=Nat.rec (by simp[h])
   fun m im=>by
    rw[im,List.range'_concat,List.map_append,List.prod_append];change _ = _ *((h m (m+1)^p.choose
     (m+1))⁻¹*h m p);simp[add_comm 1 m,mul_assoc]
  exact⟨fun k=>h (k-1) k,rfl,fun k h1 h2=>(hh k h2).2.2 h1,by
   rw[pr p,(hh p le_rfl).2.1 p le_rfl,mul_one]⟩
 have tl:∀ c:ℕ→Q,(∀ k,1≤k→k≤p→c k∈M k)→((range' 2 (p-1)).map fun k=>c k^p.choose k).prod∈s3_c S K:=
  fun c hck=>list_prod_mem fun _ hm=>by
   rcases List.mem_map.1 hm with⟨k,hk,rfl⟩;have _ :=List.mem_range'_1.1 hk;have cm':c k∈s3_c (p:=p)
    ((k-1)*O+J) ((k-1)*K1+K2):=by
    simpa[M,show k≠0 by omega] using hck k (by omega) (by omega)
   have k1:1≤k-1:=by omega
   have ks:S≤(k-1)*O+J:=by nlinarith
   rcases lt_or_eq_of_le (by omega:k≤p) with lt | ek
   · rcases pow_one p▸hp.dvd_choose_pow (by omega) (pow_one p▸lt.ne) with⟨r,hr⟩;rw[hr,mul_comm p r,
      pow_mul];exact s3_j ks (hKm.trans (mul_le_mul_left p (by nlinarith))) (hpw _ _ ks _ (pow_mem
      cm' r))
   · subst ek;simpa using s3_j ks hKp cm'
 have rg:range' 1 p=1::range' 2 (p-1):=by rcases p with _ | _ <;> [omega;simp[List.range'_succ]]
 refine⟨fun es eK=> ?_,fun hzp=> ?_⟩
 · subst es;subst eK
   have m1:∀ {u},u∈s3_c O K1→u∈M 1:=fun h=>by simpa[M] using h
   rcases fd (fun n=>(x^n*z^n)⁻¹*(x*z)^n) (ml 0 _ _ (iv 0 _ (ml 0 _ _ (by
    simpa using bn 1 x (m1 hx)) (by simpa using bn 1 z (m1 hz)))) (by
    simpa using bn 1 _ (m1 (mul_mem hx hz)))) (by simp) with⟨c,c1,ck,he⟩;rw[he,rg,List.map_cons,
    List.prod_cons,c1,(by group:(x^1*z^1)⁻¹*(x*z)^1=1),one_pow,one_mul];exact tl c ck
 · let w:ℕ→Q:=Nat.rec (x*z*x⁻¹) fun _ u=>s3_b u⁻¹ x
   have hw:∀ j,w j∈s3_c (j*O+J) (j*K1+K2):=Nat.rec (by simpa[w] using(s3_F J K2).conj_mem z hz x)
    fun j ij=>by
     rw[(by ring:(j+1)*O+J=j*O+J+O),(by ring:(j+1)*K1+K2=j*K1+K2+K1)];exact hc _ O _ K1 (by omega)
      hs1 (by nlinarith) (s3_o (inv_mem ij) hx)
   have hg:∀ j r n,s3_q j (fun m=>x^m*w r*(x^m)⁻¹) n=x^n*w (r+j)*(x^n)⁻¹:=Nat.rec (fun _ _ =>rfl)
    fun j ij r n=>by
     rw[s3_q,(funext fun _ =>by simp only[s3_f,w,s3_b,pow_succ];group:
      s3_f _ =fun m=>x^m*w (r+1)*(x^m)⁻¹),ij (r+1) n,show r+1+j=r+(j+1) by omega]
   rcases fd (fun n=>(x*z)^n*(x^n)⁻¹) (fun j _ n=>by
    cases j with
    | zero=>exact s3_p _
    | succ j=>
       rw[s3_q,(funext fun _ =>by simp[s3_f,w,pow_succ];group:
        s3_f _ =fun m=>x^m*w 0*(x^m)⁻¹),hg,zero_add,zero_add,show M (j+1)= _ from if_neg
         j.succ_ne_zero]
       exact(s3_F _ _).conj_mem _ (hw j) (x^n)) (by simp) with⟨c,c1,ck,he⟩
   simpa[mul_assoc] using(s3_F _ _).conj_mem _ (by
    rw[he,rg,List.map_cons,List.prod_cons,c1,Nat.choose_one_right];exact mul_mem (by
     simpa[←conj_pow] using(s3_F _ _).conj_mem _ hzp x) (s3_j hS2 le_rfl (tl c ck)):(x*z)^p*
     (x^p)⁻¹∈s3_c J K) (x^p)⁻¹
private theorem s3_ag (hp : Nat.Prime p) [Finite Q] (hQ : IsPGroup p Q) : (∀ a b A B, 1 ≤ a → 1 ≤ b
  → ⁅s3_c (p := p) (Q := Q) a A, s3_c (p := p) (Q := Q) b B⁆ ≤ s3_c (p := p) (a + b) (A + B)) ∧
 (∀ s K, 1 ≤ s → ∀ g ∈ s3_c (p := p) (Q := Q) s K, g ^ p ∈ s3_c (p := p) s (p * K)) ∧
 ∀ s K, 1 ≤ s → ∀ x ∈ s3_c (p := p) (Q := Q) s K, ∀ y ∈ s3_c (p := p) s K,(x ^ p * y ^ p)⁻¹ * (x *
  y) ^ p ∈ s3_c (p := p) (s + 1) (p * K):=by
 have _ :Fact p.Prime:=⟨hp⟩;have _ :=hp.two_le;rcases hQ.isNilpotent with⟨C,uC⟩
 have hC:s3_d C=⊥:=eq_bot_iff.2<|by
  simpa using(Nat.rec (fun _ =>by simp[s3_d,uC]) (fun k ik _ =>commutator_le.2 fun a ha b _ =>by
   rcases e:C-k with _ | r<;> [omega;simpa[(by omega:C-(k+1)=r)] using(e▸ik (by omega) ha) b]):
   ∀ k ≤ C,s3_d k≤Subgroup.upperCentralSeries Q (C-k)) C le_rfl
 have hle:∀ s K,s3_c (p:=p) (Q:=Q) s K≤s3_d (s-1):=fun s _ =>iSup₂_le fun _ _ =>iSup₂_le fun _ _ =>
  (closure_le _).2 fun _ ⟨_,hg,e⟩=>e▸pow_mem (s3_R (by omega) hg) _;have b0:∀ {s K},C+1≤s→∀ g ∈ s3_c
  (p:=p) (Q:=Q) s K,g=1:=fun _ _ hg=>mem_bot.1 (hC▸s3_R (by omega) (hle _ _ hg))
 have pk:∀ m,(p-1)*m+m=p*m:=fun _ =>by rcases p with _ | _ <;> [omega;simp[succ_mul]]
 suffices hm:∀ d s,C+1-s=d→ 1≤s→(∀ K,(∀ x ∈ s3_c (p:=p) s K,∀ y ∈ s3_c (p:=p) s K,(x^p*y^p)⁻¹*(x*
  y)^p∈s3_c (p:=p) (s+1) (p*K))∧∀ g ∈ s3_c (p:=p) s K,g^p∈s3_c (p:=p) s (p*K))∧∀ a b A B,1≤a→ 1≤b→s≤
  a+b→ ⁅s3_c (p:=p) (Q:=Q) a A,s3_c (p:=p) (Q:=Q) b B⁆ ≤s3_c (p:=p) (a+b) (A+B) from ⟨fun a b A B ha
  hb=>(hm _ _ rfl (by omega)).2 a b A B ha hb le_rfl,fun s K hs=>((hm _ s rfl hs).1 K).2,fun s K
  hs=>((hm _ s rfl hs).1 K).1⟩
 intro d;induction d using Nat.strong_induction_on with
 | h d ih=>
    intro s _ hs;by_cases hCs:C+1≤s
    · exact⟨fun _ =>⟨fun _ x _ y=>by simp[b0 hCs _ x,b0 hCs _ y],fun _ g=>by simp[b0 hCs _ g]⟩,
       fun a b A B _ _ _ =>(commutator_mono (hle a A) (hle b B)).trans ((s3_S _ _).trans ((s3_R (by
        omega:C≤ _)).trans (by simp[hC])))⟩
    have cg:=fun a b A B ha hb (h:s+1≤a+b)=>(ih _ (by omega) (s+1) rfl (by omega)).2 a b A B ha hb
     h;have pg:=fun a A (ha:s+1≤a)=>((ih _ (by omega) a rfl (by omega)).1 A).2
    have hB:∀ K,(∀ x ∈ s3_c (p:=p) s K,∀ y ∈ s3_c (p:=p) s K,(x^p*y^p)⁻¹*(x*y)^p∈s3_c (p:=p) (s+1)
     (p*K))∧∀ g ∈ s3_c (p:=p) s K,g^p∈s3_c (p:=p) s (p*K):=fun K=>by
     have cl:=fun x hx y hy=>(s3_af hp hs le_rfl le_rfl s.le_succ (by omega) (by nlinarith) (pk
      K).ge cg pg (x:=x) (z:=y) hx hy).1 rfl rfl
     let M:Subgroup Q:={
      carrier:={x∈s3_c (p:=p) s K | x^p∈s3_c (p:=p) s (p*K)},one_mem':=⟨one_mem _,by simp⟩
      inv_mem':=fun{x} hx=>⟨inv_mem hx.1,by rw[inv_pow];exact inv_mem hx.2⟩
      mul_mem':=fun hx hy=>⟨mul_mem hx.1 hy.1,by
       have m:=mul_mem (mul_mem hx.2 hy.2) (s3_j s.le_succ le_rfl (cl _ hx.1 _ hy.1));
       rwa[mul_inv_cancel_left] at m⟩}
     exact⟨cl,fun _ hg=>((iSup₂_le fun c hc=>iSup₂_le fun a ha=>(closure_le M).2 fun _ ⟨u,O,e⟩=>e▸
      show u^p^a∈M from⟨s3_s hc ha O,pow_mul u (p^a) p▸pow_succ p a▸s3_s hc (pow_succ p a▸mul_comm p
      K▸mul_assoc c (p^a) p▸Nat.mul_le_mul_right p ha) O⟩:s3_c (p:=p) s K≤M) hg).2⟩
    refine⟨hB,fun s1 s2 K1 K2 ha hb hsm=> ?_⟩
    by_cases gt:s+1≤s1+s2; · exact cg s1 s2 K1 K2 ha hb gt
    have pr:∀ t a b J o,a+b=t→ 1≤J→ 1≤o→J+o=s→∀ u ∈ s3_d (J-1),∀ v ∈ s3_d (o-1),s3_b (u^p^a)
     (v^p^b)∈s3_c (p:=p) s (J*p^a+o*p^b):=
     Nat.rec (fun a b _ _ (ab:a+b=0) _ _ ts u O v hv=>by
      rw[(by omega:a=0),(by omega:b=0)];simp only[pow_zero,mul_one,ts];rw[pow_one (u:Q),pow_one
       (v:Q)];have g:=s3_s (p:=p) (Q:=Q) (s:=s) (K:=s) (c:=s) (a:=0) le_rfl (by simp) (s3_R (by
       omega) (s3_S _ _ (s3_o O hv)));rwa[pow_zero,pow_one] at g)
      fun t it=>by
       have lf:∀ a b J o,a+b=t→ 1≤J→ 1≤o→J+o=s→∀ u ∈ s3_d (J-1),∀ v ∈ s3_d (o-1),s3_b (u^p^(a+1))
        (v^p^b)∈s3_c (p:=p) s (J*p^(a+1)+o*p^b):=fun a b J o ab h1 h2 ts u O v hv=>by
         have hz:=it a b J o ab h1 h2 ts u O v hv;have pm:=(s3_af (K:=p*(J*p^a)+o*p^b) hp h1 (by
          omega) (Nat.le_add_right _ _) s.le_succ (by omega) (by
          nlinarith[zero_le (J*p^a),zero_le (o*p^b)]) (by rw[←add_assoc,pk]) cg pg (inv_mem (s3_s
          (p:=p) le_rfl le_rfl O)) hz).2 (s3_j le_rfl (by nlinarith[zero_le (o*p^b)]) ((hB _).2 _
          hz))
         rwa[(by simp[s3_b];group:(u^p^a)⁻¹*s3_b (u^p^a) (v^p^b)=
          v^p^b*(u^p^a)⁻¹*(v^p^b)⁻¹),conj_pow,inv_pow,←pow_mul,←pow_succ,
          (by simp[s3_b];group:((u^p^(a+1))⁻¹)⁻¹*(v^p^b*(u^p^(a+1))⁻¹*(v^p^b)⁻¹)=
           s3_b (u^p^(a+1)) (v^p^b)),
          show p*(J*p^a)+o*p^b=J*p^(a+1)+o*p^b by rw[pow_succ];ring] at pm
       intro a b J o ab h1 h2 ts u O v hv;rcases a with _ | a
       · rcases b with _ | b; · omega
         exact add_comm (o*p^(b+1)) (J*p^0)▸s3_A (lf b 0 o J (by omega) h2 h1 (by omega) v hv u O)
       · exact lf a b J o (by omega) h1 h2 ts u O v hv
    have nm:=s3_F (p:=p) (Q:=Q) (s1+s2) (K1+K2)
    exact commutator_le.2 fun _ hx y hy=>s3_A ((iSup₂_le fun c1 hc1=>iSup₂_le fun a ha'=>
     (closure_le _).2 fun _ ⟨u,O,eu⟩=>by
      rw[←eu];exact show s3_b y (u^p^a)∈s3_c (p:=p) (s1+s2) (K1+K2) from s3_A ((iSup₂_le fun c2
       hc2=>iSup₂_le fun b hb'=>
      (closure_le _).2 fun _ ⟨v,hv,ev⟩=>ev▸show s3_b (u^p^a) (v^p^b)∈ _ from
      if cs:s+1≤c1+c2 then s3_j (by omega) le_rfl (cg c1 c2 K1 K2 (by omega) (by omega) cs (s3_o
       (s3_s (p:=p) le_rfl ha' O) (s3_s (p:=p) le_rfl hb' hv)))
      else by
       have e1:c1=s1:=by omega
       have e2:c2=s2:=by omega
       rw[e1] at O ha';rw[e2] at hv hb';exact(by omega:s=s1+s2)▸s3_j le_rfl (by omega) (pr _ a b s1
        s2 rfl ha hb (by omega) u O v hv):
      s3_c (p:=p) s2 K2≤s3_K nm (u^p^a)) hy):s3_c (p:=p) s1 K1≤s3_K nm y) hx)
private noncomputable def s3_T {R Q : Type} [Semiring R] [Finite Q] : MonoidAlgebra R Q ≃ (Q →
  R):=coeffAddEquiv.toEquiv.trans Finsupp.equivFunOnFinite
private theorem s3_v {A : Type} [Ring A] (I : Ideal A) : I ^ 0 = ⊤:=Ideal.one_eq_top
private noncomputable def s3_a (g : Q) : MonoidAlgebra (ZMod p) Q:=
 single g 1-1
private theorem s3_3 (g : Q) : s3_a g ∈ s3_g p Q:=by
 change finiteAugmentation p Q _ =0;simp[s3_a,finiteAugmentation]
private theorem s3_P {A : Type} [Ring A] {I : Ideal A} {a : A} (h : a ∈ I) : a ∈ I ^ 1:=
 (Submodule.pow_one I).symm▸h
private theorem s3_U {A B : Type} [Ring A] [Ring B] {f : A →+* B} {n : ℕ} {a : A} (o : a ∈
  RingHom.ker f ^ n) (b : A) : a * b ∈ RingHom.ker f ^ n:=by
 cases n with
 | zero=>rw[s3_v];exact Submodule.mem_top
 | succ n=>
    rw[Submodule.pow_succ] at o ⊢;exact mul_induction_on o (fun u O v J=>mul_assoc u v b▸mul_mem_mul
     O (show f (v*b)=0 by rw[map_mul,(J:f v=0),zero_mul])) fun _ _ u v=>add_mul _ _ b▸add_mem u v
private theorem s3_u {A B : Type} [Ring A] [Ring B] {f : A →+* B} {m n : ℕ} {a b : A} (ha : a ∈
  RingHom.ker f ^ m) (o : b ∈ RingHom.ker f ^ n) : a * b ∈ RingHom.ker f ^ (m + n):=by
 induction n generalizing b with
 | zero=>exact s3_U ha b
 | succ n J=>
    rw[Submodule.pow_succ] at o;exact mul_induction_on o (fun _ hu _ O=>Nat.add_assoc m n 1▸
     mul_assoc a _ _ ▸mul_mem_mul (J hu) O) fun _ _ u v=>mul_add a _ _ ▸add_mem u v
private theorem s3_Q {a b : ℕ} (h : a ≤ b) : s3_O p Q b ≤ s3_O p Q a:=by
 induction h with
 | refl=>exact le_rfl
 | @step m _ J=>exact fun _ o=>J (by
    change _ ∈s3_g p Q^(m+1) at o;rw[Submodule.pow_succ] at o;exact mul_induction_on o (fun _ u v _
     =>s3_U u v) fun _ _ a b=>add_mem a b)
private theorem s3_1 [Fintype Q] {v : MonoidAlgebra (ZMod p) Q} (o : v ∈ s3_g p Q) : v = ∑ g : Q,
  v.coeff g • s3_a g:=by
 classical
 have e:(∑ g,single g (v.coeff g))=v:=s3_T.injective<|funext fun q=>by
  change(∑ g,single g (v.coeff g)).coeff q=v.coeff q;simp
 have c:=(map_sum (finiteAugmentation p Q) _ univ).symm.trans ((congrArg _ e).trans o);conv_lhs=>
  rw[←e]
 simp[s3_a,smul_sub,sum_sub_distrib,←Finset.sum_smul,(by
  simpa[finiteAugmentation,liftNCRingHom_single] using c:∑ g,v.coeff g=0)]
private theorem s3_aa (o : Nat.Prime p) (g : Q) : s3_a (p := p) (g ^ p) = s3_a g ^ p:=by
 have _ :Fact p.Prime:=⟨o⟩;have h:=(Commute.one_right (s3_a (p:=p) g)).add_pow_prime_eq o;rw[show
  s3_a (p:=p) g+1=single g 1 from sub_add_cancel _ _,single_pow,one_pow,show(p:MonoidAlgebra (ZMod
  p) Q)=0 by
  rw[←map_natCast (algebraMap (ZMod p) _),ZMod.natCast_self,map_zero],zero_mul,zero_mul,zero_mul,
  add_zero,one_pow,←sub_eq_iff_eq_add] at h;exact h
private theorem s3_y (hp : Nat.Prime p) : s3_e p Q 1 = ⊤ ∧ (∀ k, (s3_e p Q k).Normal ∧ s3_e p Q (k +
  1) ≤ s3_e p Q k) ∧ (∀ i j, ⁅s3_e p Q i, s3_e p Q j⁆ ≤ s3_e p Q (i + j)) ∧ ∀ i, ∀ g ∈ s3_e p Q i, g
  ^ p ∈ s3_e p Q (p * i):=
 ⟨eq_top_iff.2 fun g _ =>s3_P (s3_3 g),fun k=>⟨⟨fun g o x=>show s3_a (x*g*x⁻¹)∈ _ from (by
  simp[s3_a,mul_sub,sub_mul,single_mul_single,one_def]:single x 1*s3_a g*single x⁻¹ 1=s3_a (x*g*
  x⁻¹))▸s3_U (Ideal.mul_mem_left _ _ o) _⟩,fun _ h=>s3_Q k.le_succ h⟩,fun i j=>commutator_le.2 fun a
  O b J=>show s3_a (s3_b a b)∈ _ from
   (by simp[s3_b,s3_a,sub_mul,mul_sub,single_mul_single,mul_assoc,←one_def];group;abel_nf:
    (s3_a a*s3_a b-s3_a b*s3_a a)*single (a⁻¹*b⁻¹) 1=s3_a (s3_b a b))▸
   s3_U (sub_mem (s3_u O J) (Nat.add_comm j i▸s3_u J O)) _,
  fun i g o=>show s3_a (g^p)∈ _ from s3_aa hp g▸(Nat.rec (by simp[s3_v,Submodule.mem_top]) (fun _
   im=>by rw[pow_succ,succ_mul];exact s3_u im o):∀ m,s3_a g^m∈s3_g p Q^(m*i)) p⟩
private theorem s3_7 (J : Nat.Prime p) [Finite Q] (hQ : IsPGroup p Q) {m : ℕ} (O : loewyLength p Q ≤
  m) : s3_e p Q m = ⊥:=
 eq_bot_iff.2 fun g hg=>mem_bot.2<|by_contra fun h=>by
  have _ :Fact p.Prime:=⟨J⟩;have o:s3_a g∈s3_g p Q^loewyLength p Q:=s3_Q O hg;erw[(loewyLength_spec
   J Q hQ).2.2.1,Submodule.mem_bot] at o;have c:Finsupp.single g (1:ZMod p) g=Finsupp.single 1 1 g:=
   congrArg (·.coeff g) (sub_eq_zero.1 o);simp[Ne.symm h] at c
private theorem s3_ao (O : p.Prime) (E : Type) [Group E] [Finite E] (hc : ∀ a b : E, a * b = b * a)
  (he : ∀ a : E, a ^ p = 1) : ∃ (d : ℕ) (xs : Fin d → E), Nat.card E = p ^ d ∧ ∀ g : E, ∃ e : Fin d
  → Fin p, g = (ofFn fun i => xs i ^ (e i).1).prod:=by
 generalize hn:Nat.card E=n;induction n using Nat.strong_induction_on generalizing E with
 | h n ih=>
    by_cases o:∀ g:E,g=1
    · exact⟨0,elim0,by rw[←hn,Nat.card_eq_one_iff_exists.2 ⟨1,o⟩,pow_zero],fun g=>⟨elim0,by
       simp[o g]⟩⟩
    push Not at o;rcases o with⟨x,hx⟩;let H:=zpowers x;have _ :H.Normal:=⟨fun _ ⟨k,hk⟩ g=>⟨k,by
     simpa[←hk,MulAut.conj_apply,hc g x] using(map_zpow (MulAut.conj g) x k).symm⟩⟩
    have hH:Nat.card H=p:=Nat.card_zpowers x▸(O.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one
     (he x))).resolve_left fun h=>hx (orderOf_eq_one_iff.1 h);have hm:=
     card_eq_card_quotient_mul_card_subgroup H;rcases ih _ (by
     rw[←hn,hm,hH];exact lt_mul_of_one_lt_right card_pos O.one_lt) (E⧸H) (fun a b=>by
     rcases s3_k H a with⟨u,rfl⟩;rcases s3_k H b with⟨v,rfl⟩;rw[←map_mul,←map_mul,hc u v]) (fun a=>
     by rcases s3_k H a with⟨u,rfl⟩;rw[←map_pow,he u,map_one]) rfl with⟨d,qs,qc,hq⟩;choose ys J
     using fun i=>s3_k H (qs i);refine⟨d+1,Fin.cons x ys,by rw[←hn,hm,qc,hH,pow_succ],fun g=> ?_⟩
    rcases hq (mk' H g) with⟨e,ge⟩;let w:=(ofFn fun i=>ys i^(e i).1).prod
    rcases (QuotientGroup.eq.1 (show mk' H w=mk' H g by
     rw[ge,map_list_prod,map_ofFn];congr 2;ext i;simp[←J i]):w⁻¹*g∈H) with⟨k,hk⟩
    have p0:(0:ℤ)<p:=cast_pos.2 O.pos;have m0:=Int.emod_nonneg k p0.ne';refine⟨Fin.cons ⟨(k %
     p).toNat,(Int.toNat_lt m0).2 (Int.emod_lt_of_pos k p0)⟩ e, ?_⟩
    have xk:x^(k % (p:ℤ)).toNat=x^k:=by
     conv_rhs=>rw[←Int.mul_ediv_add_emod k p]
     rw[zpow_add,zpow_mul,zpow_natCast,he x,one_zpow,one_mul,←zpow_natCast,Int.toNat_of_nonneg m0]
    rw[ofFn_succ,List.prod_cons,Fin.cons_zero];change g=x^(k % (p:ℤ)).toNat*w;have hk':x^k=w⁻¹*g:=
     hk;rw[xk,hk',hc _ w,mul_inv_cancel_left]
private theorem s3_ad (a b : Q) : s3_a (p := p) (a * b) = s3_a a + s3_a b + s3_a a * s3_a b:=by
 simp[s3_a,sub_mul,mul_sub,single_mul_single];abel
private theorem s3_ar (a b : Q) : s3_a (p := p) a * s3_a b = s3_a b * s3_a a +
 (1 + s3_a b + s3_a a + s3_a b * s3_a a) * s3_a (s3_b a⁻¹ b⁻¹):=by
 have e:(1+s3_a (p:=p) a)*(1+s3_a b)=(1+s3_a b)*(1+s3_a a)*(1+s3_a (s3_b a⁻¹ b⁻¹)):=by
  simp only[s3_a,add_sub_cancel,single_mul_single,one_mul];exact congrArg (single · 1) (by
   simp only[s3_b];group)
 simp only[mul_add,add_mul,one_mul,mul_one] at e ⊢;exact eq_of_sub_eq_zero (by
  rw[←sub_eq_zero.2 e];abel)
private theorem s3_ac {E : Type} [Monoid E] : ∀ {d} (u : Fin d → E) (j : Fin d), (∀ i, j < i → u i =
  1) → (ofFn u).prod = (ofFn (update u j 1)).prod * u j
 | 0,_,j,_ =>j.elim0
 | d+1,u,j,hj=>by
    induction j using Fin.cases with
    | zero=>
       simp[ofFn_succ,List.prod_eq_one (List.forall_mem_ofFn_iff.2 fun i:Fin d=>hj _ i.succ_pos)]
    | succ j=>
       simp only[ofFn_succ,List.prod_cons,update_of_ne j.succ_ne_zero.symm,mul_assoc];exact congrArg
        _ ((s3_ac (u∘Fin.succ) j fun _ h=>hj _ (Fin.succ_lt_succ_iff.2 h)).trans (by
        congr 3;ext i;by_cases e:i=j<;>simp[e,Fin.succ_inj]))
private theorem s3_ai : ∀ {d} (f : Fin d → MonoidAlgebra (ZMod p) Q) (g : Fin d → ℕ), (∀ i, f i ∈
  s3_g p Q ^ g i) → (ofFn f).prod ∈ s3_g p Q ^ ∑ i, g i
 | 0,_,_,_ =>by simp[s3_v,Submodule.mem_top]
 | _ +1,_,_,h=>by
    rw[ofFn_succ,List.prod_cons,Fin.sum_univ_succ];exact s3_u (h 0) (s3_ai _ _ fun i=>h i.succ)
private theorem s3_w (hp : Nat.Prime p) [Finite Q] (hQ : IsPGroup p Q) : (∀ k, s3_e p Q k =
  lazardSubgroup p Q k) ∧ (∀ k, 1 ≤ k → (s3_e p Q (k + 1)).relIndex (s3_e p Q k) = p ^ Nat.log p
  ((s3_e p Q (k + 1)).relIndex (s3_e p Q k))) ∧ ∃ (M : ℕ) (w : Fin M → ℕ), (∀ r, 1 ≤ w r ∧ w r <
  loewyLength p Q) ∧ (∀ k ∈ Ico 1 (loewyLength p Q), (univ.filter fun r => w r = k).card = Nat.log p
  ((s3_e p Q (k + 1)).relIndex (s3_e p Q k))) ∧ ∀ n, s3_C p Q n = (univ.filter fun e : Fin M → Fin p
  => ∑ r, (e r).1 * w r < n).card:=by
 classical
 have _ :Fact p.Prime:=⟨hp⟩;have _ :NeZero p:=⟨hp.ne_zero⟩;let _ :=ofFinite Q;let L:=loewyLength p
  Q;have hL:=(loewyLength_spec hp Q hQ).1;rcases s3_y (Q:=Q) hp with⟨z1,zn,zc,zp⟩;rcases s3_ag hp hQ
  with⟨nc,np,_⟩;obtain⟨F,eF⟩:∃ F:ℕ→Subgroup Q,F=lazardSubgroup p Q:=⟨_,rfl⟩;have fa:∀ {a b},a≤b→F b≤
  F a:=fun h=>eF▸s3_j le_rfl h
 have fc:∀ i j,⁅F i,F j⁆ ≤F (i+j):=fun i j=>eF▸(nc 1 1 i j le_rfl le_rfl).trans (s3_j (by omega)
  le_rfl);have fp:∀ i,∀ g ∈ F i,g^p∈F (p*i):=fun i=>eF▸np 1 i le_rfl;have _ :∀ k,(F k).Normal:=eF▸
  s3_F 1
 have fz:∀ k,F k≤s3_e p Q k:=fun k=>by
  have lc:∀ m,s3_d m≤s3_e p Q (m+1):=Nat.rec (by simp[s3_d,z1]) fun _ im=>(commutator_mono im
   le_top).trans (z1▸zc _ 1)
  rw[eF];exact iSup₂_le fun c hc=>iSup₂_le fun j hj=>(closure_le _).2 fun _ ⟨g,O,e⟩=>
   e▸s3_Q hj ((Nat.rec (by simpa using s3_M hc▸lc _ O) fun j ij=>by
    rw[pow_succ,pow_mul,(by ring:c*(p^j*p)=p*(c*p^j))];exact zp _ _ ij:
    ∀ j,g^p^j∈s3_e p Q (c*p^j)) j)
 have F1:F 1=⊤:=eF▸eq_top_iff.2 fun g _ =>by
  have h:=s3_s (p:=p) (s:=1) (K:=1) (c:=1) (a:=0) le_rfl (by simp) (s3_p g);rwa[pow_zero,pow_one]
   at h
 have FL:F L=⊥:=eq_bot_iff.2 ((fz L).trans (s3_7 hp hQ le_rfl).le);let ak:=fun k=>Nat.log p ((F (k+
  1)).relIndex (F k))
 have ly:∀ k,1≤k→(F (k+1)).relIndex (F k)=p^ak k∧∃ xs:Fin (ak k)→Q,(∀ i,xs i∈F k)∧∀ g ∈ F k,∃ (e:Fin
  (ak k)→Fin p) (h:Q),h∈F (k+1)∧g=(ofFn fun i=>xs i^(e i).1).prod*h:=fun k hk=>by
  let N:=(F (k+1)).subgroupOf (F k);have _ :N.Normal:=inferInstance
  rcases s3_ao hp (F k⧸N) (fun u v=>by
   rcases s3_k N u with⟨a,rfl⟩;rcases s3_k N v with⟨b,rfl⟩;simp only[←map_mul];exact
    QuotientGroup.eq.2 (show(a.1*b.1)⁻¹*(b.1*a.1)∈F (k+1) from (by
    simp[s3_b];group:s3_b b.1⁻¹ a.1⁻¹=(a.1*b.1)⁻¹*(b.1*a.1))▸fa (by omega) (fc k k (s3_o (inv_mem
    b.2) (inv_mem a.2)))))
   (fun u=>by
    rcases s3_k N u with⟨a,rfl⟩;rw[←map_pow];exact(eq_one_iff _).2 (fa (lt_mul_of_one_lt_left hk
     hp.one_lt) (fp k a.1 a.2))) with⟨d,qs,cd,hq⟩
  obtain rfl:d=ak k:=(Nat.log_pow hp.one_lt d).symm.trans (congrArg _ cd.symm);choose ys hys using
   fun i=>s3_k N (qs i);refine⟨cd,fun i=>(ys i).1,fun i=>(ys i).2,fun g O=> ?_⟩
  rcases hq (mk' N ⟨g,O⟩) with⟨e,he⟩;let u:F k:=(ofFn fun i=>ys i^(e i).1).prod;have eu:u.1=(ofFn
   fun i=>(ys i).1^(e i).1).prod:=by
   have:=map_list_prod (F k).subtype (ofFn fun i=>ys i^(e i).1);rwa[map_ofFn] at this
  exact⟨e,u.1⁻¹*g,(QuotientGroup.eq.1 (show mk' N u=mk' N ⟨g,O⟩ by
   rw[he,map_list_prod,map_ofFn];congr 2;ext i;simp[←hys i]):u⁻¹*⟨g,O⟩∈N),
   by rw[←eu,mul_inv_cancel_left]⟩
 have bs:∀ t k,L-k=t→ 1≤k→k≤L→∃ (M:ℕ) (w:Fin M→ℕ) (x:Fin M→Q),Monotone w∧(∀ r,k≤w r∧w r<L)∧(∀ r,x
  r∈F (w r))∧Nat.card (F k)=p^M∧(∀ j ∈ Ico k L,(univ.filter fun r=>w r=j).card=ak j)∧∀ m,k≤m→∀ g ∈ F
  m,∃ e:Fin M→Fin p,(∀ r,w r<m→e r=0)∧g=(ofFn fun r=>x r^(e r).1).prod:=Nat.rec (fun k (hk:L-k=0) _
  (kL:k≤L)=>(by omega:L=k)▸
   ⟨0,elim0,elim0,fun i=>i.elim0,fun i=>i.elim0,fun i=>i.elim0,by simp[FL],by simp,
    fun _ hm _ O=>⟨elim0,fun i=>i.elim0,by simp[mem_bot.1 (FL▸fa hm O)]⟩⟩)
   fun _ it k _ hk _ =>by
    rcases it (k+1) (by omega) (by omega) (by omega) with⟨M,w,x,wm,wb,xr,cf,wc,rp⟩;rcases ly k hk
     with⟨ri,xs,xF,dc⟩;let d:=ak k;let w':Fin (d+M)→ℕ:=fun r=>if h:r.1<d then k else w ⟨r.1-d,by
     omega⟩;let x':Fin (d+M)→Q:=fun r=>if h:r.1<d then xs ⟨r.1,h⟩ else x ⟨r.1-d,by omega⟩
    let ec:=fun(c:Fin d→Fin p) (e:Fin M→Fin p) (r:Fin (d+M))=>
     if h:r.1<d then c ⟨r.1,h⟩ else e ⟨r.1-d,by omega⟩
    have pa:∀ c e,(ofFn fun r=>x' r^(ec c e r).1).prod=(ofFn fun i=>xs i^(c i).1).prod*(ofFn fun s=>
     x s^(e s).1).prod:=fun c e=>by
     rw[List.ofFn_add,List.prod_append];exact congrArg₂ _ (congrArg List.prod (congrArg ofFn (funext
      fun i=>by simp[x',ec,i.2]))) (congrArg List.prod (congrArg ofFn (funext fun s=>by
      simp[x',ec,show ¬ d+s.1<d by omega])))
    refine⟨d+M,w',x',fun a b h=>by
     by_cases h1:a.1<d<;>by_cases h2:b.1<d<;>simp only[w',h1,h2,↓reduceDIte]
     · rfl
     · exact k.le_succ.trans (wb _).1
     · exact absurd h (by change ¬ a.1≤b.1;omega)
     · exact wm (Fin.le_def.2 (Nat.sub_le_sub_right h d)),
     fun r=>by dsimp[w'];split_ifs<;> [exact⟨le_rfl,by
      omega⟩;exact⟨k.le_succ.trans (wb _).1,(wb _).2⟩],
     fun r=>by dsimp[w',x'];split_ifs with h<;> [exact xF _;exact xr _],
     by
      have c2:Nat.card ((F (k+1)).subgroupOf (F k))=Nat.card (F (k+1)):=card_congr ⟨fun u=>⟨u.1.1,
       u.2⟩,fun u=>⟨⟨u.1,fa k.le_succ u.2⟩,u.2⟩,fun _ =>rfl,fun _ =>
       rfl⟩;exact(card_eq_card_quotient_mul_card_subgroup ((F (k+1)).subgroupOf (F k))).trans (by
       rw[c2];change(F (k+1)).relIndex (F k)* _ = _;rw[ri,cf,pow_add]),
     fun j hj=>by
      rw[card_filter,Fin.sum_univ_add];simp only[w',Fin.val_castAdd,Fin.is_lt,Fin.val_natAdd,show ∀
       s:Fin M,¬ d+s.1<d from fun _ =>by
       omega,↓reduceDIte,Nat.add_sub_cancel_left,←card_filter];rcases eq_or_lt_of_le (mem_Ico.1
       hj).1 with rfl | lt
      · simp[d,filter_eq_empty_iff.2 fun s _ =>((wb s).1.trans_lt' k.lt_succ_self).ne']
      · simp[lt.ne,wc j (mem_Ico.2 ⟨lt,(mem_Ico.1 hj).2⟩)],
     fun m km g O=>(eq_or_lt_of_le km).elim (fun em=>by
       rcases dc g (em▸O) with⟨c,h,hh,rfl⟩;rcases rp (k+1) le_rfl h hh with⟨e,_,rfl⟩;exact⟨ec c e,
        fun r hr=>absurd hr (by dsimp[w'];split_ifs<;> [omega;linarith[(wb ⟨r.1-d,by omega⟩).1]]),
        (pa c e).symm⟩)
      fun lt=>let⟨e,e0,eg⟩:=rp m lt g O
       ⟨ec 0 e,fun r hr=>by dsimp[w',ec] at hr ⊢;split_ifs with h<;> [rfl;exact e0 _ (by
        rwa[dif_neg h] at hr)],
        eg.trans (by simpa[ec] using(pa 0 e).symm)⟩⟩
 rcases bs _ 1 rfl le_rfl hL with⟨M,w,x,wm,wb,xr,c1,wc,rp⟩;let A:=MonoidAlgebra (ZMod p) Q;let y:Fin
  M→A:=fun r=>s3_a (x r);obtain⟨o,ewt⟩:∃ o:(Fin M→Fin p)→ℕ,o=fun e=>∑ r,(e r).1*w r:=⟨_,rfl⟩;
 obtain⟨J,emn⟩:∃ J:(Fin M→Fin p)→A,J=fun e=>(ofFn fun r=>y r^(e r).1).prod:=⟨_,rfl⟩;let S:ℕ→
  Submodule (ZMod p) A:=fun n=>span (ZMod p) {z | ∃ e,n≤o e∧J e=z}
 have sm0:∀ e,J e∈S (o e):=fun e=>subset_span ⟨e,le_rfl,rfl⟩;have sa:Antitone S:=fun _ _ h=>
  span_mono fun _ ⟨e,he,ez⟩=>⟨e,h.trans he,ez⟩;have sI:∀ n,S n≤s3_O p Q n:=fun n=>span_le.2 fun _
  ⟨e,he,ez⟩=>ez▸emn▸s3_Q (congrFun ewt e▸he) (s3_ai _ _ fun r=>(Nat.rec (by
  simp[s3_v,Submodule.mem_top]) (fun _ ic=>by rw[pow_succ,succ_mul];exact s3_u ic (fz _ (xr r))):∀
  c,y r^c∈s3_g p Q^(c*w r)) (e r).1)
 have sp:∀ (e:Fin M→Fin p) r,(∀ s,r<s→e s=0)→∀ v:Fin p,J (update e r v)=J (update e r 0)*y r^v.1:=
  fun e r h0 v=>by
  have fu:∀ a:Fin p,(fun s=>y s^(update e r a s).1)=update (fun s=>y s^(e s).1) r (y r^a.1):=fun _
   =>funext fun s=>by by_cases h:s=r<;>simp[h]
  simpa[emn,fu,pow_zero,update_idem] using s3_ac (update (fun s=>y s^(e s).1) r (y r^v.1)) r fun s
   hs=>by simp[hs.ne',h0 s hs]
 have wu:∀ (e:Fin M→Fin p) r v,o (update e r v)+(e r).1*w r=o e+v.1*w r:=fun e r v=>by
  simp only[ewt,←add_sum_erase _ _ (mem_univ r),update_self];rw[Finset.sum_congr rfl fun _ h=>by
   rw[update_of_ne (ne_of_mem_erase h)]];ring
 have fm:∀ dk k,L-k=dk→ 1≤k→∀ g ∈ F k,∀ m,∀ z ∈ S m,z*s3_a g∈S (m+k):=by
  intro dk;induction dk using Nat.strong_induction_on with
  | h dk ik=>
     intro k _ hk;by_cases kL:L≤k
     · exact fun _ O _ _ _ =>by simp[mem_bot.1 (FL▸fa kL O),s3_a,one_def]
     have fk:=fun k' (h:k<k')=>ik (L-k') (by omega) k' rfl (by omega);have sS:∀ {m t u},(∀ e,J e*u∈S
      (o e+t))→∀ z ∈ S m,z*u∈S (m+t):=fun{_ t u} hu _ =>span_induction (fun _ ⟨e,he,ez⟩=>ez▸sa
      (Nat.add_le_add_right he t) (hu e)) (by simp) (fun _ _ _ _ a b=>add_mul _ _ u▸add_mem a b) fun
      c _ _ a=>smul_mul_assoc c _ u▸smul_mem _ c a
     have hR:∀ dr (r:Fin M),M-r.1=dr→k≤w r→∀ e,J e*y r∈S (o e+w r):=by
      intro dr;induction dr using Nat.strong_induction_on with
      | h dr ir=>
         intro r _ kr e;rcases lt_or_eq_of_le kr with lt | wr; · exact fk _ lt _ (xr r) _ _ (sm0 e)
         have wr:=wr.symm;suffices ∀ tl (e:Fin M→Fin p),(∑ s,if r<s then(e s).1 else 0)=tl→J e*y r∈S
          (o e+k) from wr▸this _ e rfl
         intro tl;induction tl using Nat.strong_induction_on with
         | h tl it=>
            intro e htl;by_cases h0:∀ s,r<s→e s=0
            · have w0:o (update e r 0)+(e r).1*k=o e:=by simpa[wr] using wu e r 0
              rw[show J e=J (update e r 0)*y r^(e r).1 by
               simpa using sp e r h0 (e r),mul_assoc,←pow_succ];by_cases ep:(e r).1+1<p
              · exact sp e r h0 ⟨_,ep⟩▸sa (by
                 have:=wu e r ⟨(e r).1+1,ep⟩;rw[wr,add_mul,one_mul] at this;omega) (sm0 _)
              · have er:(e r).1+1=p:=by omega
                rw[er,←s3_aa hp,(by rw[←w0,add_assoc,←succ_mul,(by
                 omega:(e r).1.succ=p)]:o e+k=o (update e r 0)+p*k)];exact fk _
                 (lt_mul_of_one_lt_left hk hp.one_lt) _ (wr▸fp _ _ (xr r)) _ _ (sm0 _)
            push Not at h0;let Qs:=univ.filter fun s=>r<s∧e s≠0;have ne:Qs.Nonempty:=let⟨s,h⟩:=h0;
            ⟨s,mem_filter.2 ⟨mem_univ s,h⟩⟩
            let q:=Qs.max' ne;have hq:r<q∧e q≠0:=(mem_filter.1 (Qs.max'_mem ne)).2;have q0:∀ s,q<s→e
             s=0:=fun s hs=>by_contra fun h=>(Qs.le_max' s (mem_filter.2 ⟨mem_univ s,hq.1.trans hs,
             h⟩)).not_gt hs;have qp:0<(e q).1:=s3_W fun h=>hq.2 (Fin.ext h);let e':=update e q ⟨(e
             q).1-1,by omega⟩;have me:J e=J e'*y q:=by
             rw[show J e= _ by simpa using sp e q q0 (e q),show J e'= _ from sp e q q0 _,
              mul_assoc,←pow_succ,s3_M qp]
            have we:o e'+w q=o e:=by
             have h:=wu e q ⟨(e q).1-1,by omega⟩;have e2:=add_one_mul ((e q).1-1) (w q);rw[(by
              omega:(e q).1-1+1=(e q).1)] at e2;change o e'+ _ = _ +(_ - 1)* _ at h;omega
            have ur:=it _ (htl▸sum_lt_sum (fun s _ =>if h:s=q then by
             simp[e',h];split_ifs<;>omega else by simp[e',h]) ⟨q,mem_univ q,by simp[e',hq.1,qp]⟩) e'
             rfl
            have _ :=(wb q).1;have _ :r.1<q.1:=hq.1;have rq:J e'*y r*y q∈S (o e+k):=(by
             omega:o e+k=o e'+k+w q)▸sS (ir _ (by omega) q rfl (kr.trans (wm hq.1.le))) _ ur;rw[me,
             mul_assoc,s3_ar (x q) (x r),mul_add,←mul_assoc,←mul_assoc];refine add_mem rq (sa (by
             omega) (fk (w q+k) (by omega) _ (wr▸fc _ _ (s3_o (inv_mem (xr q)) (inv_mem (xr r)))) (o
             e') _ ?_))
            simp only[mul_add,mul_one,←mul_assoc];exact add_mem (add_mem (add_mem (sm0 e') (sa (by
             omega) ur)) (sa (by omega) (me▸sm0 e))) (sa (by omega) rq)
     have mP:∀ {a b},(∀ m,∀ z ∈ S m,z*s3_a a∈S (m+k))→(∀ m,∀ z ∈ S m,z*s3_a b∈S (m+k))→∀ m,∀ z ∈ S
      m,z*s3_a (a*b)∈S (m+k):=fun{a b} ha hb m z hz=>by
       rw[s3_ad _ _,mul_add,mul_add,←mul_assoc];exact add_mem (add_mem (ha m z hz) (hb m z hz)) (sa
        (by omega) (hb _ _ (ha m z hz)))
     intro g O;rcases rp k hk g O with⟨e,e0,rfl⟩
     simpa[ofFn_eq_map] using(List.rec (fun _ _ _ =>by simp[s3_a,one_def]) (fun r _ il=>by
      rw[List.map_cons,List.prod_cons];refine mP ?_ il;by_cases hr:k≤w r
      · exact Nat.rec (fun _ _ _ =>by simp[s3_a,one_def]) (fun _ in'=>
         pow_succ (x r) _ ▸mP in' fun _ z hz=>sa (by omega) (sS (hR _ r rfl hr) z hz)) (e r).1
      · simp[e0 r (by omega),s3_a,one_def]):
      ∀ l:List (Fin M),∀ m,∀ z ∈ S m,z*s3_a (l.map fun r=>x r^(e r).1).prod∈S (m+k)) (finRange M)
 have s1:(1:A)∈S 0:=subset_span ⟨0,zero_le,by simp[emn]⟩
 have IS:∀ n,s3_O p Q n=S n:=fun n=>le_antisymm (Nat.rec (fun z _ =>induction_linear z (zero_mem _)
  (fun _ _ =>add_mem) fun g c=>(by
  rw[s3_a,one_mul,add_sub_cancel,smul_single,smul_eq_mul,mul_one]:c•((1:A)+1*s3_a g)=single g c)▸
  smul_mem _ c (add_mem s1 (sa (zero_le 1) (fm _ 1 rfl le_rfl g (F1▸trivial) 0 1 s1))))
  (fun n ih z hz=>by
   change z∈s3_g p Q^(n+1) at hz;rw[Submodule.pow_succ] at hz
   exact mul_induction_on hz (fun u hu v hv=>by
    rw[s3_1 hv,mul_sum];exact sum_mem fun g _ =>mul_smul_comm (v.coeff g) u (s3_a g)▸smul_mem _ _
     (fm _ 1 rfl le_rfl g (F1▸trivial) n u (ih hu)))
    fun _ _ =>add_mem) n) (sI n)
 let ph:((Fin M→Fin p)→ZMod p) →ₗ[ZMod p] A:=
  ⟨⟨fun f=>∑ e,f e•J e,fun _ _ =>by simp[add_smul,sum_add_distrib]⟩,fun _ _ =>by
   simp[mul_smul,smul_sum]⟩
 have pu:∀ e,ph (update 0 e 1)=J e:=fun e=>by
  change(∑ a,update (0:(Fin M→Fin p)→ZMod p) e 1 a•J a)= _;rw[sum_eq_single e (fun _ _ h=>by
   simp[h]) (by simp),update_self,one_smul]
 let _ :Fintype A:=ofEquiv _ s3_T.symm
 obtain⟨eB,heB⟩:∃ eB:((Fin M→Fin p)→ZMod p) ≃ₗ[ZMod p] A,∀ f,eB f=ph f:=⟨LinearEquiv.ofBijective
  ph<|(bijective_iff_surjective_and_card ph).2 ⟨fun z=>span_induction (fun _ ⟨e,_,ez⟩=>⟨update 0 e
  1,ez▸pu e⟩) ⟨0,map_zero ph⟩ (fun _ _ _ _ ⟨f,hf⟩ ⟨g,O⟩=>⟨f+g,by rw[map_add,hf,O]⟩) (fun c _ _ ⟨f,
  hf⟩=>⟨c•f,by rw[map_smul,hf]⟩) (by
  rw[←IS 0];change z∈s3_g p Q^0;rw[s3_v];exact Submodule.mem_top:z∈S 0),
    by have cQ:Fintype.card Q=p^M:=by rw[←Nat.card_eq_fintype_card,←Subgroup.card_top (G:=Q),←F1,c1]
       rw[Fintype.card_congr s3_T];simp[cQ]⟩,fun _ =>rfl⟩
 have sm:∀ n z,z∈S n↔∀ e,o e<n→eB.symm z e=0:=fun n z=>⟨span_induction (fun _ ⟨_,_,ez⟩ _ _ =>by
   rw[←ez,←pu,←heB,eB.symm_apply_apply,update_of_ne (by rintro rfl;omega)];rfl)
   (fun _ _ =>by simp) (fun _ _ _ _ a b e h=>by simp[a e h,b e h]) (fun _ _ _ a e h=>by
    simp[a e h]),
   fun hz=>by
    rw[←eB.apply_symm_apply z,heB];exact sum_mem fun e _ =>if h:o e<n then by
     simp[hz e h] else smul_mem _ _ (sa (by omega) (sm0 e))⟩
 let u1:Fin p:=⟨1,hp.one_lt⟩;have ye:∀ s,eB (update 0 (update 0 s u1) 1)=y s:=fun s=>by
  rw[heB,pu,sp 0 s (fun _ _ =>rfl) u1,show update (0:Fin M→Fin p) s 0=0 from update_eq_self s 0];
  simp[emn,u1]
 have eq:∀ k,s3_e p Q k=F k:=Nat.rec ((eq_top_iff.2 fun _ _ =>show _ ∈s3_g p Q^0 by
  rw[s3_v];exact Submodule.mem_top).trans (eq_top_iff.2 (F1▸fa (zero_le 1))).symm)
  fun k ik=>le_antisymm (by
   rcases k with _ | k; · simp[F1]
   set m:=k+1;intro g O;rcases rp m k.succ_pos g (ik▸(zn m).2 O) with⟨e,e0,rfl⟩
   have im:∀ {a b},a∈F m→b∈F m→s3_a (a*b)-(s3_a a+s3_a b)∈S (m+1):=fun{a b} ha hb=>by
     rw[s3_ad,add_sub_cancel_left,←IS];exact s3_Q (by omega:m+1≤m+m) (s3_u (fz m ha) (fz m hb))
   have pw:∀ {a},a∈F m→∀ n:ℕ,a^n∈F m∧s3_a (a^n)-(n:ZMod p)•s3_a a∈S (m+1):=
    fun{a} ha=>Nat.rec (by simp[s3_a,one_def]) fun n ih=>⟨pow_succ a n▸mul_mem ih.1 ha,by
     convert add_mem (im ih.1 ha) ih.2 using 1;simp[pow_succ,add_smul];abel⟩
   have lp:∀ l:List (Fin M),(l.map fun r=>x r^(e r).1).prod∈F m∧s3_a (l.map fun r=>x r^(e
    r).1).prod-(l.map fun r=>((e r).1:ZMod p)•y r).sum∈S (m+1):=List.rec (by simp[s3_a,one_def]) fun
    r _ il=>by
     have pr:x r^(e r).1∈F m∧s3_a (x r^(e r).1)-((e r).1:ZMod p)•y r∈S (m+1):=if h:w r<m then by
      simp[e0 r h,s3_a,one_def] else pw (fa (by omega) (xr r)) (e r).1
     exact⟨by simp[mul_mem pr.1 il.1],by
      convert add_mem (im pr.1 il.1) (add_mem pr.2 il.2) using 1;simp;abel⟩
   have hs:(∑ r,((e r).1:ZMod p)•y r)∈S (m+1):=by
    have h:=sub_mem (by
     rwa[←ofFn_eq_map,←IS]:s3_a ((finRange M).map fun r=>x r^(e r).1).prod∈S (m+1)) (lp (finRange
     M)).2;rwa[_root_.sub_sub_cancel,←ofFn_eq_map,Fin.sum_ofFn] at h
   refine list_prod_mem (List.forall_mem_ofFn_iff.2 fun r=> ?_)
   rcases lt_trichotomy (w r) m with lt | er | gt
   · simp[e0 r lt]
   · have hv:=(sm (m+1) _).1 hs (update 0 r u1) (by
      rw[ewt];dsimp only;rw[sum_eq_single r (fun _ _ h=>by simp[h]) (by simp)];simp[u1,er])
     rw[map_sum,Fintype.sum_apply,sum_eq_single r (fun s _ ne=>by
      rw[map_smul,←ye s,eB.symm_apply_apply,Pi.smul_apply,update_of_ne fun q=>Nat.one_ne_zero
       (congrArg Fin.val (by simpa[ne.symm,u1] using congrFun q r:u1=0)),Pi.zero_apply,smul_zero])
      (by simp),map_smul,←ye r,eB.symm_apply_apply,Pi.smul_apply,update_self,smul_eq_mul,mul_one]
       at hv
     simp[Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff _ _).1 hv) (e r).2]
   · exact fa gt (pow_mem (xr r) _)) (fz _)
 rw[←eF];refine⟨eq,fun k hk=>by rw[eq,eq];exact(ly k hk).1,M,w,wb,
  fun k hk=>by simp only[wc k hk,ak,eq],fun n=> ?_⟩
 let T:={e:Fin M→Fin p//o e<n}
 let ps:A →ₗ[ZMod p] T→ZMod p:=⟨⟨fun z e=>eB.symm z e.1,fun _ _ =>by ext;simp⟩,fun _ _ =>by
  ext;simp⟩
 have kr:ps.ker=s3_O p Q n:=Submodule.ext fun z=>⟨fun h=>(IS n).symm▸(sm n z).2 fun e he=>congrFun h
  ⟨e,he⟩,fun h=>funext fun⟨e,he⟩=>(sm n z).1 (IS n▸h) e he⟩
 simp_rw[←congrFun ewt];exact((quotEquivOfEq _ _ kr.symm).trans (ps.quotKerEquivOfSurjective fun g=>
  ⟨eB fun e=>if h:o e<n then g ⟨e,h⟩ else 0,funext fun⟨e,he⟩=>(congrFun (eB.symm_apply_apply _)
  e).trans (dif_pos he)⟩)).finrank_eq.trans
  ((Module.finrank_eq_of_rank_eq (by
   simpa using le_antisymm (Module.rank_def (ZMod p) (T→ZMod p)▸ciSup_le fun s=>by
    let _ :=ofFinite s.1;have h:=Fintype.card_le_of_injective (fun f:s.1→ZMod p=>∑ i,f i•i.1) fun a
     b e=>funext fun i=>sub_eq_zero.1<|linearIndependent_iff'.1 s.2.linearIndependent univ (a-b) (by
     simpa[sub_smul,sum_sub_distrib,sub_eq_zero] using e) i (mem_univ i);simp only[Fintype.card_fun,
     ZMod.card] at h;simpa using(Nat.pow_le_pow_iff_right hp.one_lt).1 h)
    (Pi.basisFun (ZMod p) T).linearIndependent.cardinal_le_rank)).trans (card_subtype _))
private theorem s3_ap (O : Nat.Prime p) [Finite Q] (hQ : IsPGroup p Q) (t : ℝ) : (∑ n ∈ Finset.range
  (loewyLength p Q), ((s3_C p Q (n + 1) - s3_C p Q n : ℕ) : ℝ) * t ^ n) = ∏ k ∈ Ico 1 (loewyLength p
  Q), (∑ r ∈ Finset.range p, t ^ (r * k)) ^ Nat.log p ((s3_e p Q (k + 1)).relIndex (s3_e p Q k)):=by
 classical
 let _ :=ofFinite Q;rcases s3_w O hQ with⟨_,_,M,w,hw,wk,J⟩;let l:=loewyLength p Q;rcases
  loewyLength_spec O Q hQ with⟨_,_,_,_,cl⟩;let o:(Fin M→Fin p)→ℕ:=fun e=>∑ i,(e i).1*w i;have wl:∀
  e,o e<l:=fun e=>by_contra fun h=>(card_lt_card (s:=univ.filter (o · <l)) (t:=univ.filter (o · <o
  e+1)) ⟨fun _ u=>by simp at u ⊢;omega,fun s=>h (mem_filter.1 (s (by simp))).2⟩).ne' (by
  rw[←J,←J];exact(cl _ (by omega)).trans (cl l le_rfl).symm)
 refine((Finset.sum_congr rfl fun n _ => ?_).trans ((sum_fiberwise_of_maps_to (s:=univ) (t:=
  Finset.range l) (g:=o) (fun e _ =>mem_range.2 (wl e)) (fun e=>t^o e)).trans (Finset.sum_congr rfl
  fun e _ =>(prod_pow_eq_pow_sum univ (fun i=>(e i).1*w i) t).symm))).trans ?_
 · have es:univ.filter (o · <n+1)\univ.filter (o · <n)=univ.filter (o · =n):=by ext;simp;omega
   rw[J (n+1),J n,←card_sdiff_of_subset (fun _ h=>by simp at h ⊢;omega),es,←Finset.sum_congr rfl fun
    _ h=>by rw[(mem_filter.1 h).2],sum_const,nsmul_eq_mul]
 · rw[←prod_sum fun i (r:Fin p)=>t^(r.1*w i)];exact(prod_fiberwise_of_maps_to (fun i _ =>mem_Ico.2
    (hw i)) _).symm.trans (Finset.prod_congr rfl fun k hk=>by
    rw[Finset.prod_congr rfl fun i hi=>Finset.sum_congr rfl fun r _ =>by
    rw[(mem_filter.1 hi).2],prod_const,wk k hk];congr 1;exact Fin.sum_univ_eq_sum_range (fun r=>
    t^(r*k)) p)
private theorem s3_Y {H K : Subgroup G} (O : K.Normal) {x : G} (hx : x ∈ H ⊔ K) : ∃ a ∈ H, ∃ b ∈ K,
  a * b = x:=by
 let M:Subgroup G:=⟨⟨⟨{g | ∃ a ∈ H,∃ b ∈ K,a*b=g},fun⟨u,h1,b,k1,e1⟩ ⟨v,h2,c,k2,e2⟩=>⟨u*v,mul_mem h1
  h2,v⁻¹*b*v*c,
  mul_mem (by simpa using O.conj_mem b k1 v⁻¹) k2,by rw[←e1,←e2];group⟩⟩,⟨1,H.one_mem,1,K.one_mem,
   mul_one 1⟩⟩,fun⟨a,J,b,o,e⟩=>⟨a⁻¹,inv_mem J,a*b⁻¹*a⁻¹,O.conj_mem _ (inv_mem o) a,by rw[←e];group⟩⟩
 exact(sup_le (fun a J=>⟨a,J,1,K.one_mem,mul_one a⟩) (fun b o=>⟨1,H.one_mem,b,o,one_mul b⟩):H⊔K≤M)
  hx
private def s3_N (p l : ℕ) (o : Type) [Group o] (n : ℕ) : Subgroup o:=
 ⨆ (c:ℕ) (_ :1≤c) (j:ℕ) (_ :n≤(l*(c-1)+1)*p^j),s3_X (s3_d (c-1)) (p^j)
private theorem s3_an (hp : Nat.Prime p) [Finite Q] (hH0 : IsPGroup p Q) {d : ℕ} (gn : Fin d → Q)
  (hg : s3_t (Set.range gn) = ⊤) (l C k n : ℕ) (kC : ∀ c, C + 1 ≤ c → ∀ a, k ≤ c * p ^ a → n ≤ (l *
  (c - 1) + 1) * p ^ a) : (s3_N p l Q n).index ≤ (s3_e p Q k).index * p ^ (n * ∑ s ∈ Ico 1 (C + 1),
  d ^ s):=by
 classical
 have lfg:∀ s,∃ T:Finset Q,T.card≤d^(s+1)∧(T:Set Q)⊆(s3_d (G:=Q) s:Set Q)∧s3_d (G:=Q) s≤s3_t (T:Set
  Q)⊔s3_d (s+1):=Nat.rec ⟨univ.image gn,card_image_le.trans (by simp),by simp[s3_d],by
  simp[s3_d,hg]⟩ fun s ⟨T,tc,ts,hf⟩=>by
    let T':=(T×ˢ (univ:Finset (Fin d))).image fun x=>s3_b x.1 (gn x.2)
    have ts':(T':Set Q)⊆(s3_d (G:=Q) (s+1):Set Q):=fun _ o=>by
     rcases mem_image.1 o with⟨⟨a,j⟩,h,rfl⟩;exact s3_o (ts (mem_product.1 h).1) (s3_p _)
    let D:=s3_t (T':Set Q)⊔s3_d (s+2);have dn:D.Normal:=⟨fun _ hu g=>by
     rcases s3_Y (s3_E _) hu with⟨a,J,b,hb,rfl⟩;rw[show g*(a*b)*g⁻¹=g*a*g⁻¹*(g*b*g⁻¹) by group];
     exact mul_mem (closure_induction (fun x o=>(by simp only[s3_b];group:s3_b g x*x=g*x*g⁻¹)▸
      mul_mem (mem_sup_right (s3_A (s3_o (ts' o) (s3_p g)))) (mem_sup_left (subset_closure o))) (by
      simp) (fun _ _ _ _ x y=>by simpa[mul_assoc] using mul_mem x y) (fun _ _ x=>by
      simpa[mul_inv_rev,mul_assoc] using inv_mem x) J) (mem_sup_right ((s3_E _).conj_mem b hb g))⟩
    exact⟨T',card_image_le.trans (by simpa[card_product,pow_succ] using Nat.mul_le_mul_right d tc),
     ts',commutator_le.2 fun a J b _ =>(hg▸(closure_le (s3_K dn a)).2 fun _ ⟨j,hj⟩=>hj▸
      show s3_b a (gn j)∈D from s3_A ((sup_le ((closure_le (s3_K dn (gn j))).2 fun x o=>show s3_b
       (gn j) x∈D from s3_A (mem_sup_left (subset_closure (mem_coe.2 (mem_image_of_mem _
       (mk_mem_product o (mem_univ j))))))) (fun _ o=>show s3_b (gn j) _ ∈D from s3_A (mem_sup_right
       (s3_o o (s3_p _)))):
       _ ≤s3_K dn (gn j)) (hf J)):⊤≤s3_K dn a) (s3_p b)⟩
 let Kn:=s3_N p l Q n;have _ :Kn.Normal:= @iSup_normal _ _ _ _ fun _ => @iSup_normal _ _ _ _ fun _
  => @iSup_normal _ _ _ _ fun _ => @iSup_normal _ _ _ _ fun _ =>s3_ah (s3_E (G:=Q) _) _;let E:=fun
  s=>s3_c (p:=p) (Q:=Q) s k;have _ :=fun s=>s3_F (p:=p) (Q:=Q) s k;let L:=E 1⊓Kn;have nL:L.Normal:=
  inferInstance;let P:=fun s=>E s⊔L;rcases s3_ag hp hH0 with⟨nc,pw,cl⟩
 have st:∀ s,1≤s→(P (s+1)).relIndex (P s)≤p^(n*d^s):=fun s hs=>by
  let R:=E (s+1)⊔(E s⊓Kn);have _ :(E s⊓Kn).Normal:=inferInstance;have nR:R.Normal:=sup_normal _ _;
  have _ :(P (s+1)).Normal:=sup_normal _ _;have _ :(R.subgroupOf (E s)).Normal:=inferInstance;have _
   :((P (s+1)).subgroupOf (P s)).Normal:=inferInstance;let QS:=E s⧸R.subgroupOf (E s);let pi:=mk'
   (R.subgroupOf (E s))
  have pr:(P (s+1)).relIndex (P s)≤Nat.card QS:=Nat.card_le_card_of_surjective (QuotientGroup.lift _
   ((mk' ((P (s+1)).subgroupOf (P s))).comp ⟨⟨fun x=>⟨x.1,mem_sup_left x.2⟩,rfl⟩,fun _ _ =>rfl⟩) fun
   _ o=>(eq_one_iff _).2 ((sup_le le_sup_left fun _ h=>mem_sup_right ⟨s3_j hs le_rfl h.1,h.2⟩:R≤P
   (s+1)) o)) fun q=>by
    rcases s3_k _ q with⟨⟨_,hy⟩,rfl⟩;rcases s3_Y nL hy with⟨a,J,b,hb,rfl⟩;exact⟨pi ⟨a,J⟩,
     QuotientGroup.eq.2 (show a⁻¹*(a*b)∈P (s+1) by simpa using mem_sup_right hb)⟩
  have ne:∃ a,k≤s*p^a:=⟨k,(Nat.lt_pow_self hp.one_lt).le.trans (Nat.le_mul_of_pos_left _ hs)⟩;let
   b:=Nat.find ne;have kb:k≤s*p^b:=Nat.find_spec ne;have Es:E s≤s3_X (s3_d (s-1)) (p^b)⊔R:=iSup₂_le
   fun c hc=>iSup₂_le fun a J=>(eq_or_lt_of_le hc).elim (fun e=>e▸(closure_le _).2 fun _ ⟨g,gm,eg⟩=>
   eg▸mem_sup_left (by rw[show p^a=p^(a-b)*p^b by
   rw[←pow_add,s3_M (Nat.find_min' ne (e▸J))],pow_mul];exact subset_closure ⟨_,(pow_mem gm _),rfl⟩))
   fun lt=>(le_iSup₂_of_le c lt (le_iSup₂_of_le a J le_rfl): _ ≤E (s+1)).trans (le_sup_left.trans
   le_sup_right)
  have mc':∀ x y:QS,x*y=y*x:=fun x y=>by
   rcases s3_k _ x with⟨u,rfl⟩;rcases s3_k _ y with⟨v,rfl⟩;simp only[←map_mul];exact
    QuotientGroup.eq.2 (show(u.1*v.1)⁻¹*(v.1*u.1)∈R from (by
    simp[s3_b];group:s3_b v.1⁻¹ u.1⁻¹=(u.1*v.1)⁻¹*(v.1*u.1))▸mem_sup_left (s3_j (by omega) (by
    omega) (nc s s k k hs hs (s3_o (inv_mem v.2) (inv_mem u.2)))))
  let _ :CommGroup QS:={(inferInstance:Group QS) with mul_comm:=mc'}
  have p1:∀ m,∀ g ∈ s3_c (p:=p) (Q:=Q) s s,g^p^m∈s3_c (p:=p) s (s*p^m):=Nat.rec (by simp) fun m im g
   hg=>by
    rw[pow_succ,(by ring:s*(p^m*p)=p*(s*p^m)),pow_mul];exact pw s _ hs _ (im g hg)
  have p2:∀ m,∀ x ∈ s3_c (p:=p) (Q:=Q) s s,∀ y ∈ s3_c (p:=p) (Q:=Q) s s,(x^p^m*y^p^m)⁻¹*(x*
   y)^p^m∈s3_c (s+1) (s*p^m):=Nat.rec (by simp) fun m im x o y hy=>by
    let u:=x^p^m;let v:=y^p^m;let w:=(u*v)⁻¹*(x*y)^p^m;have q:=mul_mem (mul_mem (cl s _ hs u (p1 m x
     o) v (p1 m y hy)) (pw _ _ (by omega) w (im x o y hy))) (cl s _ hs _ (mul_mem (p1 m x o) (p1 m y
     hy)) w (s3_j s.le_succ le_rfl (im x o y hy)))
    rwa[show(u^p*v^p)⁻¹*(u*v)^p*w^p*(((u*v)^p*w^p)⁻¹*(u*v*w)^p)=
     (x^p^(m+1)*y^p^(m+1))⁻¹*(x*y)^p^(m+1) by
     rw[mul_inv_cancel_left (u*v)];simp only[u,v,←pow_mul,←pow_succ];group,
     show p*(s*p^m)=s*p^(m+1) by rw[pow_succ];ring] at q
  have in':∀ u ∈ s3_d (s-1),u∈s3_c s s:=fun _ hu=>by
   simpa using s3_s (p:=p) (Q:=Q) (c:=s) (a:=0) le_rfl (by simp) hu
  let O:s3_d (s-1)→*QS:=
   ⟨⟨fun u=>pi ⟨u.1^p^b,s3_j le_rfl kb (p1 b _ (in' _ u.2))⟩,by simp;rfl⟩,fun u v=>Eq.symm<|by
    change pi _ *pi _ =pi _;rw[←map_mul];exact QuotientGroup.eq.2 (mem_sup_left (s3_j le_rfl kb (p2
     b _ (in' _ u.2) _ (in' _ v.2))))⟩
  have ex:∀ u,O u^p^n=1:=fun u=>map_pow O u _ ▸(eq_one_iff _).2
   (mem_sup_right ⟨s3_j le_rfl kb (p1 b _ (in' _ (pow_mem u.2 _))),by
    change(u.1^p^n)^p^b∈Kn;rw[←pow_mul,mul_comm,pow_mul];exact(le_iSup₂_of_le s hs (le_iSup₂_of_le n
     ((Nat.lt_pow_self hp.one_lt).le.trans (Nat.le_mul_of_pos_left _ (succ_pos _))) le_rfl): _ ≤Kn)
     (subset_closure ⟨_,(pow_mem u.2 _),rfl⟩)⟩)
  rcases lfg (s-1) with⟨T,tc,ts,Tl⟩;have pn:0<p^n:=pow_pos hp.pos n
  have md:∀ u m,O u^(m % p^n)=O u^m:=fun u m=>by
   conv_rhs=>rw[←Nat.div_add_mod m (p^n),pow_add,pow_mul,ex,one_pow,one_mul]
  let ev:(T→Fin (p^n))→QS:=fun f=>∏ i,O ⟨i.1,ts i.2⟩^(f i).1;let M:Subgroup QS:={
   carrier:=Set.range ev,one_mem':=⟨fun _ =>⟨0,pn⟩,by simp[ev]⟩
   mul_mem':=fun⟨f,hf⟩ ⟨g,hg⟩=>⟨fun i=>⟨((f i).1+(g i).1) % p^n,Nat.mod_lt _ pn⟩,by
    simp[←hf,←hg,ev,←prod_mul_distrib,md,pow_add]⟩
   inv_mem':=fun⟨f,hf⟩=>⟨fun i=>⟨(p^n-(f i).1) % p^n,Nat.mod_lt _ pn⟩,eq_inv_of_mul_eq_one_left<|by
    simp only[←hf,ev,←prod_mul_distrib,md,←pow_add];exact prod_eq_one fun i _ =>by
     rw[s3_M (f i).2.le,ex]⟩}
  refine pr.trans ((Nat.card_le_card_of_surjective ev fun q=> ?_).trans (by
   rw[Nat.card_pi,prod_const,Nat.card_fin,card_univ,Fintype.card_coe,←pow_mul];exact
    Nat.pow_le_pow_right hp.pos (mul_le_mul_left n (s3_M hs▸tc))))
  rcases s3_k _ q with⟨⟨y,hy⟩,rfl⟩;rcases s3_Y nR (Es hy) with⟨a,J,r,hr,rfl⟩;have sb:s3_X (s3_d
   (s-1)) (p^b)≤E s:=le_iSup₂_of_le s le_rfl (le_iSup₂_of_le b kb le_rfl);rw[show pi ⟨a*r,hy⟩=pi ⟨a,
   sb J⟩ from QuotientGroup.eq.2 (show(a*r)⁻¹*a∈R by simpa using inv_mem hr)];refine
   closure_induction (p:=fun a J=>pi ⟨a,sb J⟩∈M) (fun _ ⟨u,hu,e⟩=> ?_) M.one_mem (fun _ _ _ _ =>
   M.mul_mem) (fun _ _ =>M.inv_mem) J
  subst e;rcases s3_Y (s3_E s) (s3_M hs▸Tl hu) with⟨x,o,z,hz,rfl⟩;have zm:z∈s3_d (s-1):=s3_R (by
   omega) hz;have cl':s3_t (T:Set Q)≤s3_d (s-1):=(closure_le _).2 ts;change O (⟨x,cl' o⟩*⟨z,
   zm⟩)∈M;rw[map_mul,show O ⟨z,zm⟩=1 from(eq_one_iff _).2 (mem_sup_left (s3_s (c:=s+1) le_rfl (by
   nlinarith) hz)),mul_one]
  exact closure_induction (p:=fun x o=>O ⟨x,cl' o⟩∈M)
   (fun w hw=>⟨update (fun _ =>⟨0,pn⟩) ⟨w,hw⟩ ⟨1 % p^n,Nat.mod_lt _ pn⟩,by
    dsimp only[ev];rw[prod_eq_single (⟨w,hw⟩:T) (fun _ _ h=>by simp[update_of_ne h]) (by simp),
     update_self,md,pow_one]⟩)
   (map_one O▸M.one_mem) (fun u v hu hv=>(map_mul O ⟨u,cl' hu⟩ ⟨v,cl' hv⟩).symm▸M.mul_mem)
   (fun u hu=>(map_inv O ⟨u,cl' hu⟩).symm▸M.inv_mem) o
 have tl:∀ m,L.relIndex (P 1)≤L.relIndex (P (m+1))*p^(n*∑ s ∈ Ico 1 (m+1),d^s):=Nat.rec (by simp)
  fun m im=>im.trans<|by
   rw[←relIndex_mul_relIndex L (P (m+2)) (P (m+1)) le_sup_right (sup_le_sup_right (s3_j (m+
    1).le_succ le_rfl) L),mul_assoc,sum_Ico_succ_top m.succ_pos (d^ ·),mul_add,pow_add,mul_comm (p^
    _) (p^(n*d^ _))];exact mul_le_mul_left _ (Nat.mul_le_mul_right _ (st (m+1) m.succ_pos))
 refine(s3_z (inf_le_right:L≤Kn)▸Nat.le_mul_of_pos_left _ (s3_W fun z=>index_ne_zero_of_finite (by
  rw[←s3_z (inf_le_right:L≤Kn),z,zero_mul]))).trans ?_
 rw[←s3_z (inf_le_left:L≤E 1),mul_comm,(s3_w hp hH0).1 k];exact mul_le_mul_left _ (by
  simpa[show P 1=E 1 from sup_eq_left.2 inf_le_left,show P (C+1)=L from sup_eq_right.2 fun _ o=>
   ⟨s3_j (by omega) le_rfl o,(iSup₂_le fun c hc=>iSup₂_le fun a J=>le_iSup₂_of_le c (by omega)
   (le_iSup₂_of_le a (kC c hc a J) le_rfl):E (C+1)≤Kn) o⟩] using tl C)
private noncomputable def s3_L (p : ℕ) (Q : Type) [Group Q] (k : ℕ) : ℕ:=
 Nat.log p ((s3_e p Q (k+1)).relIndex (s3_e p Q k))
private theorem s3_9 (hp : Nat.Prime p) [Finite Q] [Finite R] (hQ : IsPGroup p Q) (f : Q →* R) (hf :
  Surjective f) (k : ℕ) : (s3_e p Q k).map f = s3_e p R k:=by
 have ls:∀ m,(s3_d m).map f=s3_d m:=Nat.rec
  (eq_top_iff.2 fun z _ =>let⟨x,o⟩:=hf z;⟨x,s3_p x,o⟩) fun m im=>
   le_antisymm (map_le_iff_le_comap.2<|commutator_le.2 fun a ha b _ =>show f (s3_b a b)∈ _ by
    simp only[s3_b,map_mul,map_inv];exact s3_o (im▸mem_map_of_mem f ha) (s3_p _))
   (commutator_le.2 fun a ha b _ =>by
    have J:a∈(s3_d m).map f:=by rwa[im]
    rcases J with⟨u,hu,eu⟩;rcases hf b with⟨v,hv⟩;exact⟨s3_b u v,s3_o hu (s3_p v),by
     simp[s3_b,eu,hv];rfl⟩)
 rw[(s3_w hp hQ).1,(s3_w hp (hQ.of_surjective f hf)).1]
 exact le_antisymm (map_le_iff_le_comap.2<|iSup₂_le fun c hc=>iSup₂_le fun j O=>(closure_le _).2 fun
  _ ⟨g,hg,e⟩=>e▸show f (g^p^j)∈ _ from map_pow f g (p^j)▸s3_s hc O (ls _ ▸mem_map_of_mem f hg))
  (iSup₂_le fun c hc=>iSup₂_le fun j O=>(closure_le _).2 fun _ ⟨y,hy,ey⟩=>by
   have J:y∈(s3_d (c-1)).map f:=by rwa[ls]
   rcases J with⟨x,o,rfl⟩;exact ey▸⟨x^p^j,s3_s hc O o,map_pow f x _⟩)
private theorem s3_ab (f : Q →* R) (u : MonoidAlgebra (ZMod p) Q) : finiteAugmentation p R
  (mapDomain f u) = finiteAugmentation p Q u:=
 induction_linear u (by simp) (fun _ _ a b=>by simp[mapDomain_add,a,b]) fun _ _ =>by
  simp[mapDomain_single,finiteAugmentation,liftNCRingHom_single]
private theorem s3_ae (f : Q →* R) (n : ℕ) {z : MonoidAlgebra (ZMod p) Q} (o : z ∈ s3_g p Q ^ n) :
  mapDomain f z ∈ s3_g p R ^ n:=by
 induction n generalizing z with
 | zero=>rw[s3_v];exact Submodule.mem_top
 | succ n J=>
    rw[Submodule.pow_succ] at o;exact mul_induction_on o (fun u hu v O=>by
     change mapDomainRingHom (ZMod p) f (u*v)∈ _;rw[map_mul];exact s3_u (J hu) (s3_P ((s3_ab f
     v).trans O))) fun _ _ a b=>by rw[mapDomain_add];exact add_mem a b
variable [TopologicalSpace G] [TopologicalSpace H]
private theorem s3_h (o : s3_J p G) (N : OpenNormalSubgroup G) : Finite (G ⧸ N.1) ∧ IsPGroup p (G ⧸
  N.1):=by
 have _ :Fact p.Prime:=⟨o.1⟩;rcases o.2.2.2.2.2 N.1 N.2.1 N.2.2 with⟨k,J⟩;have _ :Finite (G⧸N.1):=
  Nat.finite_of_card_ne_zero (by change N.1.index≠0;rw[J];exact pow_ne_zero k o.1.ne_zero)
 exact⟨inferInstance,iff_card.2 ⟨k,J⟩⟩
private def s3_D (N M : OpenNormalSubgroup G) : OpenNormalSubgroup G:=
 ⟨N.1⊓M.1,inferInstance,N.2.2.inter M.2.2⟩
private theorem s3_2 (_ : IsTopologicalGroup G) {S : Finset G} (hS : _root_.closure ((s3_t (S : Set
  G) : Subgroup G) : Set G) = Set.univ) (N : OpenNormalSubgroup G) : s3_t (Set.range fun i : Fin
  S.card => mk' N.1 ((Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm i).1) = ⊤ :=
 eq_top_iff.2 fun q _ => by
  let o:=Fintype.equivFinOfCardEq (Fintype.card_coe S);rcases s3_k N.1 q with⟨g,rfl⟩;rcases
   mem_closure_iff.1 (hS▸Set.mem_univ g) _ ((Homeomorph.mulLeft g).isOpenMap _ N.2.2) ⟨1,
   N.1.one_mem,mul_one g⟩ with⟨_,⟨u,hu,rfl⟩,O⟩;rw[show mk' N.1 g=mk' N.1 (g*u) from
   QuotientGroup.eq.2 (by simpa using hu)];exact((closure_le ((s3_t (Set.range fun i=>mk' N.1
   (o.symm i).1)).comap (mk' N.1))).2 fun y J=>subset_closure ⟨o ⟨y,J⟩,by
   change mk' N.1 (o.symm (o _)).1= _;rw[o.symm_apply_apply]⟩) O
private theorem s3_V (O : s3_J p G) (hfg : IsTopFG G) (k : ℕ) (g : G) : g ∈ s3_l p G k ↔ ∀ N :
  OpenNormalSubgroup G, mk' N.1 g ∈ s3_e p (G ⧸ N.1) k:=by
 have _ :Fact p.Prime:=⟨O.1⟩;rcases hfg with⟨S,hS⟩;let d:=S.card;let s:Fin d→G:=fun i=>
  ((Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm i).1;let A:=fun N:OpenNormalSubgroup G=>
  MonoidAlgebra (ZMod p) (G⧸N.1);let ev:∀ N,CompletedGroupAlgebra p G→+*A N:=fun N=>(Pi.evalRingHom
  _ N).comp (CompletedGroupAlgebra p G).subtype;suffices ∀ m (z:CompletedGroupAlgebra p G),
  z∈augIdeal p G^m↔∀ N,ev N z∈s3_g p (G⧸N.1)^m from this k (groupLike p G g-1)
 have gn:∀ (N:OpenNormalSubgroup G) m,∀ z ∈ s3_g p (G⧸N.1)^(m+1),∃ u:Fin d→A N,(∀ i,u i∈s3_g p
  (G⧸N.1)^m)∧z=∑ i,u i*s3_a (mk' N.1 (s i)):=fun N m z hz=>by
  classical
  let _ :=(s3_h O N).1;let _ :=ofFinite (G⧸N.1);let r:=fun i=>s3_a (p:=p) (mk' N.1 (s i))
  choose w hw using fun q:G⧸N.1=>closure_induction (p:=fun q _ =>∃ u:Fin d→A N,s3_a q=∑ i,u i*r i)
   (fun _ h=>by rcases h with⟨i,rfl⟩;exact⟨update 0 i 1,by rw[sum_eq_single i (fun _ _ h=>by
   simp[h]) (by simp),update_self,one_mul]⟩) ⟨0,by simp[s3_a,one_def]⟩
   (fun a b _ _ ⟨u,o⟩ ⟨v,hv⟩=>⟨fun i=>u i+single a 1*v i,by
    rw[show s3_a (a*b)=s3_a a+single a 1*s3_a b by simp[s3_a,mul_sub,single_mul_single],
     o,hv,mul_sum,←sum_add_distrib];exact Finset.sum_congr rfl fun _ _ =>by
      simp[add_mul,mul_assoc]⟩)
   (fun a _ ⟨u,o⟩=>⟨fun i=> -(single a⁻¹ 1*u i),by
    rw[show s3_a a⁻¹= -(single a⁻¹ 1*s3_a a) by simp[s3_a,mul_sub,single_mul_single,one_def],
     o,mul_sum,←sum_neg_distrib];exact Finset.sum_congr rfl fun _ _ =>by rw[neg_mul,mul_assoc]⟩)
   (s3_2 O.2.1 hS N▸s3_p q)
  exact mul_induction_on (by rwa[←Submodule.pow_succ]:z∈s3_g p (G⧸N.1)^m* _) (fun a ha b hb=>⟨fun
   i=>∑ q,b.coeff q•(a*w q i),
    fun _ =>sum_mem fun _ _ =>(s3_O p _ m).smul_mem _ (s3_U ha _),by
     conv_lhs=>rw[s3_1 hb,mul_sum]
     simp_rw[mul_smul_comm];conv_lhs=>arg 2;ext q;rw[hw q]
     simp_rw[mul_sum,smul_sum];rw[sum_comm];exact Finset.sum_congr rfl fun _ _ =>by
      rw[sum_mul];exact Finset.sum_congr rfl fun _ _ =>by rw[smul_mul_assoc,mul_assoc]⟩)
   fun _ _ ⟨u,o,eu⟩ ⟨v,hv,ev⟩=>⟨u+v,fun i=>add_mem (o i) (hv i),by
    simp[eu,ev,add_mul,sum_add_distrib]⟩
 intro m;induction m with
 | zero=>simp[s3_v,Submodule.mem_top]
 | succ m im=>
    intro z;refine⟨fun hz N=>mul_induction_on (by rwa[←Submodule.pow_succ]:z∈augIdeal p G^m* _)
     (fun a ha b hb=>by
      rw[map_mul];exact s3_u ((im a).1 ha N) (s3_P (show finiteAugmentation p _ (b.1 N)=0 by
      rw[←s3_ab (s3_I N (s3_Z G) le_top) (b.1 N)];exact(congrArg _ (b.2 N _ le_top)).trans hb)))
     fun _ _ a b=>by rw[map_add];exact add_mem a b,fun al=> ?_⟩
    classical
    let _ :∀ N,Finite (A N):=fun N=>have _ :=(s3_h O N).1; .of_equiv _ s3_T.symm
    let _ :∀ N,TopologicalSpace (A N):=fun _ =>⊥;have _ :∀ N,DiscreteTopology (A N):=fun _ =>⟨rfl⟩;
    have _ :∀ N,CompactSpace (A N):=fun _ =>Finite.compactSpace
    let C:(Σ' (N M:OpenNormalSubgroup G),N.1≤M.1)→Set (∀ N,Fin d→A N):=fun⟨N,M,h⟩=>
     {f | (∀ i,f N i∈s3_g p (G⧸N.1)^m)∧z.1 N=∑ i,f N i*s3_a (mk' N.1 (s i))∧∀ i,mapDomain (s3_I N M
      h) (f N i)=f M i}
    have J:∀ N i,Continuous fun f:∀ N,Fin d→A N=>f N i:=fun N i=>(continuous_apply i).comp
     (continuous_apply N)
    have cl:∀ t,IsClosed (C t):=fun⟨N,M,h⟩=>
     (show IsClosed {f:∀ N,Fin d→A N | ∀ i,f N i∈s3_g p (G⧸N.1)^m} by
      convert isClosed_iInter fun i=>(isClosed_discrete ((s3_g p (G⧸N.1)^m:Ideal (A N)):Set (A
       N))).preimage (J N i);ext;simp).inter
     ((isClosed_eq continuous_const (continuous_finsetSum univ fun i _ =>
      (continuous_of_discreteTopology (f:=fun a:A N=>a*s3_a (mk' N.1 (s i)))).comp (J N i))).inter
      (show IsClosed {f:∀ N,Fin d→A N | ∀ i,mapDomain (s3_I N M h) (f N i)=f M i} by
       convert isClosed_iInter fun i=>isClosed_eq ((continuous_of_discreteTopology (f:=fun a:A N=>
        (mapDomain (s3_I N M h) a:A M))).comp (J N i)) (J M i);ext;simp))
    rcases IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (t:=fun F:Finset _ => ⋂
     t ∈ F,C t) (fun F1 F2=>⟨F1∪F2,Set.biInter_subset_biInter_left subset_union_left,
     Set.biInter_subset_biInter_left subset_union_right⟩)
     (fun F=>by
      obtain⟨L,hL⟩:∃ L:OpenNormalSubgroup G,∀ t ∈ F,L.1≤t.1.1:=Finset.induction_on F ⟨s3_Z G,by
       simp⟩ fun t _ _ ⟨L,hL⟩=>⟨s3_D L t.1,fun _ hj=>(mem_insert.1 hj).elim (fun e=>by
       rw[e];exact inf_le_right) fun mj=>inf_le_left.trans (hL _ mj)⟩
      rcases gn L m (z.1 L) (al L) with⟨u,o,eu⟩;refine⟨fun N=>if h:L.1≤N.1 then fun i=>mapDomain
       (s3_I L N h) (u i) else 0,Set.mem_iInter₂.2 fun⟨N,M,hNM⟩ ht=> ?_⟩
      have LN:=hL _ ht;simp only[C,Set.mem_ofPred_eq,dif_pos LN,dif_pos (LN.trans hNM)]
      refine⟨fun i=>s3_ae _ m (o i),(z.2 L N LN).symm.trans ?_,fun i=>induction_linear (u i) (by
       simp)
       (fun _ _ a b=>by simp[mapDomain_add,a,b]) fun q _ =>by
        rcases s3_k L.1 q with⟨_,rfl⟩;simp only[mapDomain_single];rfl⟩
      have e:=congrArg (mapDomainRingHom (ZMod p) (s3_I L N LN)) eu
      exact e.trans ((map_sum _ _ _).trans (Finset.sum_congr rfl fun _ _ =>by
       rw[map_mul];exact congrArg (_ * ·) (by
        change mapDomainRingHom (ZMod p) _ (single _ 1-1)= _;rw[map_sub,map_one];exact congrArg (· -
         1) mapDomain_single))))
     (fun _ =>(isClosed_biInter fun t _ =>cl t).isCompact)
     (fun _ =>isClosed_biInter fun t _ =>cl t) with⟨f,hf⟩
    have hc:=fun N M h=>Set.mem_iInter₂.1 (Set.mem_iInter.1 hf {⟨N,M,h⟩}) ⟨N,M,h⟩
     (mem_singleton_self _)
    let fi:Fin d→CompletedGroupAlgebra p G:=fun i=>⟨fun N=>f N i,fun N M h=>(hc N M h).2.2 i⟩;
    exact(Subtype.ext (funext fun N=>((hc N N le_rfl).2.1.trans (by simp;rfl)).symm):∑ i,fi i*
     (groupLike p G (s i)-1)=z)▸sum_mem fun i _ =>s3_u ((im (fi i)).2 fun N=>(hc N N le_rfl).1 i)
     (s3_P (s3_3 _))
private theorem s3_5 {f : ℕ → ENNReal} {R : ℝ} (hR : 1 ≤ R) (hb : ∃ C > 0, ∀ᶠ n in atTop, f n ≤
  ofReal (C * ((n : ℝ) + 1) * R ^ n)) : limsup (fun n : ℕ => f n ^ (1 / (n : ℝ))) atTop ≤ ofReal
  R:=by
 refine le_of_forall_gt_imp_ge_of_dense fun w hw=> ?_
 by_cases J:w=⊤; · exact J▸le_top
 lift w to NNReal using J
 have Rw:R<w:=by rwa[ofReal_lt_iff_lt_toReal (by linarith) coe_ne_top] at hw
 set a:=(w:ℝ)/R-1;have o:0<a:=by linarith[(one_lt_div (by linarith)).2 Rw]
 rcases hb with⟨C,hC,fv⟩;rcases exists_nat_gt (9*C/(a*a)) with⟨N,hN⟩;refine(limsup_le_of_le (by
  isBoundedDefault) (fv.mp (eventually_atTop.2 ⟨2*N+5,fun n hn fn=> ?_⟩))).trans
  ofReal_coe_nnreal.le
 set k:=n/2;have nk:(n:ℝ)+1≤3*k:=by exact_mod_cast(by omega:n+1≤3*k)
 have bn:C*((n:ℝ)+1)≤(1+a)^n:=by
  have h1:=(div_le_iff₀ (mul_pos o o)).1 (hN.le.trans (Nat.cast_le.2 (by omega:N≤k)));have h2:(k*
   a)^2≤(1+a)^n:=(by nlinarith[mul_nonneg k.cast_nonneg o.le]:(k*a)^2≤(1+k*a)^2).trans
   ((pow_le_pow_left₀ (by positivity) (one_add_mul_le_pow (by linarith) k) 2).trans (by
   rw[←pow_mul];exact pow_le_pow_right₀ (by linarith) (by omega)))
  nlinarith[s3_B h1 k.cast_nonneg,s3_B nk hC.le]
 have O:(0:ℝ)<w:=by linarith
 have np:(0:ℝ)<n:=cast_pos.2 (by omega);refine(rpow_le_rpow (y:=ofReal ((w:ℝ)^n)) (fn.trans
  (ofReal_le_ofReal ?_)) (by positivity)).trans ?_
 · rw[show(w:ℝ)^n=(1+a)^n*R^n by rw[←mul_pow];congr 1;dsimp[a];field_simp;ring]
   exact mul_le_mul_of_nonneg_right bn (by positivity)
 · rw[ofReal_rpow_of_pos (pow_pos O n),←Real.rpow_natCast,←Real.rpow_mul O.le,mul_one_div_cancel
    np.ne',Real.rpow_one]
private theorem s3_0 {a : ℕ → ENNReal} {v : ℝ} (hv : 1 < v) (O : limsup (fun k : ℕ => a k ^ (1 / (k
  : ℝ))) atTop < ofReal v) : ∃ K ≥ 1, ∀ k ≥ K, a k ≤ ofReal (v ^ k):=by
 rcases eventually_atTop.1 (eventually_lt_of_limsup_lt O) with⟨K,hK⟩;refine⟨max 1 K,le_max_left _ _,
  fun k J=> ?_⟩
 have o:(0:ℝ)<k:=cast_pos.2 ((le_max_left 1 K).trans J);have h:=rpow_le_rpow (hK k ((le_max_right 1
  K).trans J)).le o.le;rwa[←rpow_mul,one_div_mul_cancel o.ne',rpow_one,ofReal_rpow_of_pos (by
  linarith),Real.rpow_natCast] at h
private theorem s3_8 (J : s3_J p G) (o : IsTopFG G) {k : ℕ} (N : OpenNormalSubgroup G) (e0 : (s3_l p
  G k).index = (s3_e p (G ⧸ N.1) k).index) (e1 : (s3_l p G (k + 1)).index = (s3_e p (G ⧸ N.1) (k +
  1)).index) : s3_m p G k = s3_L p (G ⧸ N.1) k:=by
 let _ :=(s3_h J N).1;have m:=s3_z (H:=s3_l p G (k+1)) (K:=s3_l p G k) fun g O=>(s3_V J o k g).2 fun
  M=>((s3_y J.1).2.1 k).2 ((s3_V J o (k+1) g).1 O M);rw[e0,e1,←s3_z ((s3_y J.1).2.1 k).2] at m;exact
  congrArg (Nat.log p) (Nat.mul_right_cancel (s3_W index_ne_zero_of_finite) m)
private theorem s3_G (O : s3_J p G) (hfg : IsTopFG G) (k : ℕ) (hk : 1 ≤ k) : (s3_l p G k).Normal ∧
  IsOpen ((s3_l p G k) : Set G) ∧ (∃ o : OpenNormalSubgroup G, ∀ N : OpenNormalSubgroup G, N.1 ≤ o.1
  → (s3_l p G k).index = (s3_e p (G ⧸ N.1) k).index) ∧ (s3_l p G k).index = p ^ ∑ j ∈ Ico 1 k, s3_m
  p G j:=by
 have hp:=O.1;rcases hfg with⟨S,hS⟩;let J:=fun(N:OpenNormalSubgroup G) j=>(s3_e p (G⧸N.1) j).comap
  (mk' N.1);have ix:∀ N j,(J N j).index=(s3_e p (G⧸N.1) j).index:=fun N _ =>
  index_comap_of_surjective _ (s3_k N.1)
 have le:∀ {N M:OpenNormalSubgroup G},N.1≤M.1→∀ j,J N j≤J M j:=fun{N M} h j _ hg=>by
  let _ :=(s3_h O N).1;let _ :=(s3_h O M).1;change s3_I N M h (mk' N.1 _)∈s3_e p _ j
  rw[←s3_9 hp (s3_h O N).2 (s3_I N M h)
   (fun r=>let⟨x,hx⟩:=s3_k M.1 r;⟨mk' N.1 x,hx⟩) j];exact⟨_,hg,rfl⟩
 have h1:∀ j,1≤j→(s3_l p G j).Normal∧IsOpen ((s3_l p G j):Set G)∧∃ o:OpenNormalSubgroup G,∀
  N:OpenNormalSubgroup G,N.1≤o.1→(s3_l p G j).index=(s3_e p (G⧸N.1) j).index:=fun j _ =>by
   let B:=p^(j*∑ s ∈ Ico 1 (j+1),S.card^s);have bd:∀ N,(J N j).index≤B:=fun N=>by
    let _ :=(s3_h O N).1;have pg:=(s3_h O N).2;have ek:s3_N p 1 (G⧸N.1) j=s3_e p (G⧸N.1) j:=by
     rw[(s3_w hp pg).1];change ⨆ (c≥1) (a) (_ :j≤ _),_ =⨆ (c≥1) (a) (_ :j≤ _),_;exact iSup_congr fun
      c=>iSup_congr fun hc=>by simp[one_mul,s3_d,s3_X,s3_M hc]
    simpa[ix,ek,(s3_y hp).1] using s3_an hp pg _ (s3_2 O.2.1 hS N) 1 j 1 j fun c hc a _ =>by
     simpa[s3_M (by omega:1≤c)] using le_trans (by omega) (Nat.le_mul_of_pos_right c (pow_pos hp.pos
     a))
   obtain⟨o,mx⟩:∃ o,∀ N,(J N j).index≤(J o j).index:=by_contra fun h=>by
    push Not at h;rcases (Nat.rec ⟨s3_Z G,zero_le⟩ (fun _ ⟨N,_⟩=>let⟨M,_⟩:=h N;⟨M,by omega⟩)
     (B+1):∃ N,B+1≤(J N j).index) with⟨N,_⟩;exact absurd (bd N) (by omega)
   have eq:∀ N:OpenNormalSubgroup G,N.1≤o.1→J N j=J o j:=fun N hN=>le_antisymm (le hN j) fun x hx=>
    by
     have ip:∀ M,0<(J M j).index:=fun M=>let _ :=(s3_h O M).1;ix M j▸s3_W index_ne_zero_of_finite
     have hm:=s3_z (le hN j);have:=ip o;have:=ip N;have:=mx N;set r:=(J N j).relIndex (J o j)
     have:0<r:=s3_W fun z=>by rw[z,zero_mul] at hm;omega
     exact(index_eq_one.1 (by nlinarith:r=1)▸s3_p (⟨x,hx⟩:J o j):⟨x,hx⟩∈(J N j).subgroupOf _)
   have ez:s3_l p G j=J o j:=Subgroup.ext fun g=>(s3_V O ⟨S,hS⟩ j g).trans ⟨fun h=>h o,fun h N=>le
    (inf_le_right:(s3_D o N).1≤N.1) j ((eq (s3_D o N) inf_le_left).symm▸h)⟩;have _ :=((s3_y (Q:=
    G⧸o.1) hp).2.1 j).1;have _ :=O.2.1;exact⟨ez▸Normal.comap inferInstance _,ez▸
    isOpen_iff_forall_mem_open.2 fun g hg=>⟨(g* ·) '' (o.1:Set G),fun _ ⟨u,hu,e⟩=>e▸(J o j).mul_mem
    hg (show mk' o.1 u∈s3_e p _ j by rw[show mk' o.1 u=1 from(eq_one_iff u).2 hu];exact one_mem _),
    (Homeomorph.mulLeft g).isOpenMap _ o.2.2,⟨1,o.1.one_mem,mul_one g⟩⟩,o,fun N hN=>by
    rw[ez,←eq N hN,ix]⟩
 rcases h1 k hk with⟨nm,op,st⟩;refine⟨nm,op,st, ?_⟩
 rcases (Nat.rec ⟨s3_Z G,by simp⟩ (fun m ⟨L,hL⟩=>
  let⟨M,hM⟩:=(h1 (m+1) m.succ_pos).2.2;⟨s3_D L M,fun j hj N hN=>
   (lt_or_eq_of_le (by simp at hj;omega:j≤m+1)).elim (fun lt=>hL j (mem_Ico.2 ⟨(mem_Ico.1 hj).1,lt⟩)
    N (hN.trans inf_le_left)) fun e=>e▸hM N (hN.trans inf_le_right)⟩) k:
  ∃ L:OpenNormalSubgroup G,∀ j ∈ Ico 1 (k+1),∀ N:OpenNormalSubgroup G,N.1≤L.1→(s3_l p G j).index=
   (s3_e p (G⧸N.1) j).index) with⟨L,hL⟩
 let _ :=(s3_h O L).1;have pL:=(s3_h O L).2
 have zi:∀ m,(s3_e p (G⧸L.1) (m+1)).index=p^∑ j ∈ Ico 1 (m+1),s3_L p (G⧸L.1) j:=Nat.rec (by
  simp[(s3_y hp).1]) fun m im=>by
   rw[←s3_z ((s3_y hp).2.1 (m+1)).2,(s3_w hp pL).2.1 _ m.succ_pos,im,←pow_add,sum_Ico_succ_top
    m.succ_pos (s3_L p _),add_comm];rfl
 obtain⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:k≠0);rw[hL _ (by simp) L le_rfl,zi m];exact
  congrArg (p^ ·) (Finset.sum_congr rfl fun j hj=>(s3_8 O ⟨S,hS⟩ L (hL j (by simp at hj ⊢;omega) L
  le_rfl) (hL (j+1) (by simp at hj ⊢;omega) L le_rfl)).symm)
private theorem s3_4 (o : s3_J p G) (J : IsTopFG G) : augGrowthRate p G = max 1 (limsup (fun k : ℕ
  => (s3_m p G k : ENNReal) ^ (1 / (k : ℝ))) atTop):=by
 classical
 have O:=o.1;have _ :NeZero p:=⟨O.ne_zero⟩;have cd:=augCodim_eq_iSup_of_isTopFG o J
 have da:∀ (N:OpenNormalSubgroup G) k,1≤k→s3_L p (G⧸N.1) k≤s3_m p G k:=fun N k hk=>by
  rcases (s3_G o J k hk).2.2.1 with⟨N1,h1⟩;rcases (s3_G o J (k+1) (by omega)).2.2.1 with⟨N2,h2⟩;let
   L:=s3_D N (s3_D N1 N2);rw[s3_8 o J L (h1 L (inf_le_right.trans inf_le_left)) (h2 L
   (inf_le_right.trans inf_le_right))];let _ :=(s3_h o L).1;let _ :=(s3_h o N).1;let f:=s3_I L N
   inf_le_left;have sj:=s3_9 O (s3_h o L).2 f fun r=>let⟨x,hx⟩:=s3_k N.1 r;⟨mk' L.1 x,hx⟩
  have _ :=((s3_y (Q:=G⧸L.1) O).2.1 (k+1)).1;have _ :=((s3_y (Q:=G⧸N.1) O).2.1 (k+1)).1
  exact Nat.log_mono_right<|Nat.card_le_card_of_surjective (QuotientGroup.lift _ ((mk' ((s3_e p
   (G⧸N.1) (k+1)).subgroupOf _)).comp ⟨⟨fun x=>⟨f x.1,sj k▸⟨_,x.2,rfl⟩⟩,Subtype.ext (map_one f)⟩,fun
   a b=>Subtype.ext (map_mul f a.1 b.1)⟩) fun _ hx=>(eq_one_iff _).2 (sj (k+1)▸⟨_,hx,rfl⟩)) fun q=>
   by
    rcases s3_k _ q with⟨⟨_,hy⟩,rfl⟩;rcases sj k▸hy with⟨x,hx,rfl⟩;exact⟨mk ⟨x,hx⟩,rfl⟩
 have r1:(1:ENNReal)≤augGrowthRate p G:=by
  let N:=s3_Z G;let _ :=(s3_h o N).1;rcases (s3_w O (s3_h o N).2).2.2 with⟨_,_,_,_,cf⟩
  exact(limsup_const (1:ENNReal)).symm.le.trans (limsup_le_limsup (eventually_atTop.2 ⟨1,fun n hn=>
   by
   simpa using rpow_le_rpow (cd n▸le_iSup_of_le N (by exact_mod_cast cf n▸card_pos.2 ⟨0,by
    simp;omega⟩):1≤augCodim p G n) (by positivity)⟩))
 let la:=limsup (fun k:ℕ=>(s3_m p G k:ENNReal)^(1/(k:ℝ))) atTop;refine le_antisymm ?_ (max_le r1 ?_)
 · by_cases ht:max 1 la=⊤; · exact ht▸le_top
   set ml:=max 1 la;lift ml to NNReal using ht with R hR
   have R1:(1:ℝ)≤R:=by exact_mod_cast(hR▸le_max_left 1 la:(1:ENNReal)≤R)
   rw[←ofReal_coe_nnreal];refine le_of_forall_gt_imp_ge_of_dense fun w hw=> ?_
   by_cases wt:w=⊤; · exact wt▸le_top
   lift w to NNReal using wt
   have Rw:(R:ℝ)<w:=by rwa[ofReal_lt_iff_lt_toReal (by linarith) coe_ne_top] at hw
   let u:=((R:ℝ)+w)/2;let v:=((R:ℝ)+u)/2;have v1:1<v:=by dsimp[u,v];linarith
   have uv:v<u:=by dsimp[u,v];linarith
   rcases s3_0 v1 (lt_of_le_of_lt ((le_max_right 1 la).trans hR.symm.le) (ofReal_coe_nnreal▸
    (ofReal_lt_ofReal_iff (by positivity)).2 (by dsimp[u,v];linarith))) with⟨K,K1,aK⟩
   have u1:1<u:=by dsimp[u];linarith
   have up:0<u:=by linarith
   let t:=1/u;have t0:0<t:=one_div_pos.2 up;have t1:t<1:=(div_lt_one up).2 u1;have vt:v*t<1:=
    mul_one_div v u▸(div_lt_one up).2 uv;let C:=exp (p*((∑ k ∈ Ico 1 K,(s3_m p G k:ℝ))+1/(1-v*t)));
   refine(s3_5 u1.le ⟨C,exp_pos _,eventually_atTop.2 ⟨1,fun n _ =>cd n▸iSup_le fun N=> ?_⟩⟩).trans
    (ofReal_coe_nnreal▸ofReal_le_ofReal (by dsimp[u];linarith))
   let _ :=(s3_h o N).1;have pg:=(s3_h o N).2;let l:=loewyLength p (G⧸N.1);rcases (s3_w O pg).2.2
    with⟨_,_,_,_,cf⟩
   have tl:∀ m,(s3_C p (G⧸N.1) m:ℝ)=∑ j ∈ Finset.range m,((s3_C p (G⧸N.1) (j+1)-s3_C p (G⧸N.1)
    j:ℕ):ℝ):=Nat.rec (by simp[cf 0]) fun m im=>by
     rw[sum_range_succ,←im,←Nat.cast_add,Nat.add_sub_of_le (by
      rw[cf m,cf (m+1)];exact card_le_card fun _ x=>by simp at x ⊢;omega)]
   have cl:=(loewyLength_spec O _ pg).2.2.2.2;have mn:s3_C p (G⧸N.1) n=s3_C p (G⧸N.1) (min n l):=by
    rcases le_total n l with h | h<;> [rw[min_eq_left h];exact(min_eq_right h).symm▸(cl n h).trans
     (cl l le_rfl).symm]
   have cn:(s3_C p (G⧸N.1) n:ℝ)*t^n≤C:=by
    refine(le_of_eq_of_le (by rw[mn,tl,sum_mul]) ((sum_le_sum fun j hj=>s3_B (pow_le_pow_of_le_one
     t0.le t1.le ((mem_range.1 hj).le.trans (min_le_left n l))) (Nat.cast_nonneg _)).trans
     (sum_le_sum_of_subset_of_nonneg (range_mono (min_le_right n l)) fun _ _ _ =>by
     positivity))).trans ?_
    erw[s3_ap O pg t];refine((prod_le_prod (g:=fun k=>exp ((p:ℝ)*(s3_m p G k*t^k))) (fun _ _ =>
     pow_nonneg (sum_nonneg fun _ _ =>pow_nonneg t0.le _) _) fun k hk=> ?_).trans (Real.exp_sum _
     _).symm.le).trans (Real.exp_le_exp.2 ?_)
    · obtain⟨q,eq⟩:=Nat.exists_eq_succ_of_ne_zero O.ne_zero;have _ :=(mem_Ico.1 hk).1
      have fs:(∑ r ∈ Finset.range p,t^(r*k))≤exp (p*t^k):=by
       rw[eq,sum_range_succ',Nat.zero_mul,pow_zero];have:(∑ r ∈ Finset.range q,t^((r+1)*k))≤q*t^k:=
        (sum_le_sum (g:=fun _ =>t^k) fun _ _ =>pow_le_pow_of_le_one t0.le t1.le (by
        nlinarith)).trans (by simp);exact(by
        push_cast;linarith[pow_nonneg t0.le k]: _ ≤ ↑(q+1)*t^k+1).trans (Real.add_one_le_exp _)
      refine(pow_le_pow_left₀ (sum_nonneg fun _ _ =>pow_nonneg t0.le _) fs _).trans ?_
      rw[←Real.exp_nat_mul];exact Real.exp_le_exp.2 (by
       rw[←mul_assoc,mul_comm _ (p:ℝ),mul_assoc];exact s3_B (mul_le_mul_of_nonneg_right
        (Nat.cast_le.2 (da N k (by omega))) (by positivity)) p.cast_nonneg)
    · rw[←mul_sum];refine s3_B (((sum_le_sum_of_subset_of_nonneg
      (Ico_subset_Ico_right (le_max_left l K)) fun _ _ _ =>by positivity).trans
      (sum_Ico_consecutive _ K1 (le_max_right l K)).symm.le).trans (add_le_add (sum_le_sum fun _ _
       =>mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ t0.le t1.le)) ((sum_le_sum (g:=fun
       k=>(v*t)^k) fun k hk=>(mul_pow v t k).symm▸mul_le_mul_of_nonneg_right ((ofReal_le_ofReal_iff
       (by positivity)).1 (ofReal_natCast _ ▸aK k (mem_Ico.1 hk).1)) (by positivity)).trans
       ((sum_le_sum_of_subset_of_nonneg (fun _ h=>mem_range.2 (mem_Ico.1 h).2) fun _ _ _ =>by
       positivity).trans ?_)))) p.cast_nonneg
      rw[geom_sum_eq vt.ne,←neg_div_neg_eq,neg_sub,neg_sub];exact div_le_div_of_nonneg_right (by
       linarith[pow_nonneg (mul_nonneg (by linarith:0≤v) t0.le) (max l K)]) (by linarith)
   have cb:=le_of_mul_le_mul_right (cn.trans (by
    rw[mul_assoc,←mul_pow,mul_one_div_cancel up.ne',one_pow,mul_one])) (pow_pos t0 n)
   exact ofReal_natCast _ ▸ofReal_le_ofReal (cb.trans (by
    have:0≤C*u^n:=mul_nonneg (exp_pos _).le (pow_nonneg (by dsimp[u];linarith) n);
    nlinarith[n.cast_nonneg (α :=ℝ)]))
 · refine le_of_forall_gt_imp_ge_of_dense fun w hw=> ?_
   by_cases wt:w=⊤; · exact wt▸le_top
   lift w to NNReal using wt;have w1:(1:ℝ)<w:=by exact_mod_cast lt_of_le_of_lt r1 hw
   rcases s3_0 w1 (ofReal_coe_nnreal.symm▸hw) with⟨K,_,cK⟩;refine(s3_5 w1.le ⟨w,by
    linarith,eventually_atTop.2 ⟨K,fun k hk=> ?_⟩⟩).trans ofReal_coe_nnreal.le
   rcases (s3_G o J k (by omega)).2.2.1 with⟨N1,h1⟩;rcases (s3_G o J (k+1) (by omega)).2.2.1
    with⟨N2,h2⟩;let L:=s3_D N1 N2;let _ :=(s3_h o L).1;have pL:=(s3_h o L).2;have fl:s3_L p (G⧸L.1)
    k≤s3_C p (G⧸L.1) (k+1):=by
    by_cases lt:k<loewyLength p (G⧸L.1)
    · rcases (s3_w O pL).2.2 with⟨M,u,_,wk,cf⟩;rw[s3_L,←wk k (mem_Ico.2 ⟨by omega,lt⟩),cf (k+1)]
      exact card_le_card_of_injOn (fun r=>update 0 r ⟨1,O.one_lt⟩) (fun r hr=>by
        have:∑ i,(update (0:Fin M→Fin p) r ⟨1,O.one_lt⟩ i).1*u i=k:=by
         rw[sum_eq_single r (fun _ _ h=>by simp[h]) (by simp)];simp[(mem_filter.1 hr).2]
        simp[this])
       fun a _ _ _ h=>by_contra fun ab=>by simpa[ab] using congrArg (fun f=>(f a).1) h
    · simp[s3_L,s3_7 O pL (by omega: _ ≤k),s3_7 O pL (by omega: _ ≤k+1),Nat.log_one_right]
   refine((cd (k+1)▸le_iSup_of_le L (Nat.cast_le.2 (s3_8 o J L (h1 L inf_le_left) (h2 L
    inf_le_right)▸fl)):(s3_m p G k:ENNReal)≤ _).trans (cK (k+1) (by omega))).trans (ofReal_le_ofReal
    ?_)
   rw[pow_succ'];nlinarith[mul_nonneg (by linarith:(0:ℝ)≤w) (pow_nonneg (by linarith:0≤(w:ℝ)) k),
    k.cast_nonneg (α :=ℝ)]
private def s3_H : Q →* ProPWreath H Q:=
 ⟨⟨fun q=>⟨fun _ =>1,q⟩,rfl⟩,fun _ _ =>s3_n (funext fun _ =>(mul_one 1).symm) rfl⟩
private noncomputable def s3_r (q : Q) : H →* ProPWreath H Q:=
 ⟨⟨fun h=>⟨fun x=> @ite H (x=q) (Classical.propDecidable _) h 1,1⟩,s3_n (funext fun _ =>by
  dsimp;split_ifs<;>rfl) rfl⟩,
  fun a b=>s3_n (funext fun x=>by
   classical
   change @ite H (x=q) _ (a*b) 1= @ite H (x=q) _ a 1* @ite H ((1:Q)⁻¹*x=q) _ b 1;by_cases h:x=q<;>
    simp[h]) (mul_one 1).symm⟩
private theorem s3_aj (q : Q) (h : R) : (s3_H q : ProPWreath R Q) * s3_r 1 h * (s3_H q)⁻¹ = s3_r q
  h:=by
 classical
 exact s3_n (funext fun x=>show(1* @ite R (q⁻¹*x=1) _ h 1)*(1:R)⁻¹= @ite R (x=q) _ h 1 by
  simp[inv_mul_eq_one,eq_comm]) (show q*1*q⁻¹=1 by group)
private theorem s3_ak [Finite Q] (u : ProPWreath R Q) : ∃ l : List Q, ((l.map fun q => s3_r q
  (u.base q)).prod : ProPWreath R Q) = ⟨u.base, 1⟩:=by
 classical
 let _ :=ofFinite Q;exact⟨univ.toList,((List.rec (fun _ =>rfl) (fun q l J hd=>by
  rcases List.nodup_cons.1 hd with⟨o,dl⟩;rw[List.map_cons,List.prod_cons,J dl];refine s3_n (funext
   fun x=> ?_) (mul_one 1)
  change @ite R (x=q) _ (u.base q) 1*(if(1:Q)⁻¹*x∈l then u.base ((1:Q)⁻¹*x) else 1)= _;by_cases O:x=
   q<;>simp[O,o]):∀ l:List Q,l.Nodup→((l.map fun q=>s3_r q (u.base q)).prod:ProPWreath R Q)=⟨fun x=>
   if x∈l then u.base x else 1,1⟩) _ (nodup_toList _)).trans
  (s3_n (funext fun _ =>by simp) rfl)⟩
private def s3_x (N : Subgroup H) : Subgroup (ProPWreath H Q):=
 ⟨⟨⟨{u | u.top=1∧∀ q,u.base q∈N},fun{a b} o J=>⟨by
  change _ * _ =1;simp[o.1,J.1],fun q=>mul_mem (o.2 q) (J.2 _)⟩⟩,⟨rfl,fun _ =>N.one_mem⟩⟩,fun{a} o=>
  ⟨inv_eq_one.2 o.1,fun _ =>inv_mem (o.2 _)⟩⟩
private theorem s3_al [Finite Q] (N : Subgroup R) : (s3_x (Q := Q) N).index = Nat.card Q * N.index ^
  Nat.card Q:=by
 let _ :=ofFinite Q
 exact(card_congr ⟨Quotient.lift (fun u:ProPWreath R Q=>(u.top,fun q=>mk (u.base q))) fun a b h=>
   let⟨ht,hb⟩:=(leftRel_apply.1 h:a⁻¹*b∈s3_x N)
   Prod.ext (inv_mul_eq_one.1 ht) (funext fun q=>QuotientGroup.eq.2 (by
    have h:(a.base (a.top* _))⁻¹*b.base (a.top⁻¹⁻¹* _)∈N:=hb (a.top⁻¹*q);simpa using h)),
   fun p:Q×(Q→R⧸N)=>mk ⟨fun q=>(p.2 q).out,p.1⟩,
   fun z=>Quotient.inductionOn' z fun u=>QuotientGroup.eq.2 ⟨inv_mul_cancel u.top,fun q=>by
    change(Quotient.out (mk (u.base (u.top*q)):R⧸N))⁻¹*u.base (u.top⁻¹⁻¹*q)∈N;simpa using
     QuotientGroup.eq.1 (Quotient.out_eq' (mk (u.base (u.top*q)):R⧸N))⟩,
   fun⟨_,f⟩=>Prod.ext rfl (funext fun q=>Quotient.out_eq' (f q))⟩).trans
  (by simp[Nat.card_prod,Nat.card_pi];rfl)
private theorem s3_am [Finite Q] {N : Subgroup H} (o : IsOpen (N : Set H)) : IsOpen ((s3_x (Q := Q)
  N) : Set (ProPWreath H Q)):=by
 let _ :TopologicalSpace Q:=⊥;have _ :DiscreteTopology Q:=⟨rfl⟩;have c:Continuous fun u:ProPWreath H
  Q=>(u.base,u.top):=continuous_induced_dom;exact((isOpen_discrete {(1:Q)}).preimage
  (continuous_snd.comp c)).inter (show IsOpen {u:ProPWreath H Q | ∀ q,u.base q∈N} by
  convert(isOpen_set_pi Set.finite_univ fun _ _ =>o).preimage (continuous_fst.comp c);ext;simp)
private theorem s3_6 (hH : s3_J p H) {U : Set (ProPWreath H Q)} (hU : IsOpen U) (h1 : (1 :
  ProPWreath H Q) ∈ U) : ∃ N : OpenNormalSubgroup H, ((s3_x (Q := Q) N.1) : Set (ProPWreath H Q)) ⊆
  U:=by
 let _ :TopologicalSpace Q:=⊥;rcases (Topology.IsInducing.isOpen_iff (f:=fun u:ProPWreath H Q=>
  (u.base,u.top)) ⟨rfl⟩).1 hU with⟨W,hW,rfl⟩;rcases isOpen_prod_iff.1 hW _ 1 h1 with⟨W1,_,o1,_,m1,_,
  hs⟩;rcases isOpen_pi_iff.1 o1 _ m1 with⟨I,f,O,fW⟩;choose Ns o using fun q:I=>hH.2.2.2.2.1 (f q.1)
  (O q.1 q.2).1 (O q.1 q.2).2;exact⟨⟨⨅ q,Ns q,normal_iInf_normal fun q=>(o q).1,by
  simpa[Subgroup.coe_iInf] using isOpen_iInter_of_finite fun q=>(o q).2.1⟩,fun _ ⟨ht,hb⟩=>hs ⟨fW fun
  q J=>(o ⟨q,J⟩).2.2 (mem_iInf.1 (hb q) ⟨q,J⟩),by dsimp;rwa[ht]⟩⟩
private theorem s3_as (o : s3_J p H) [Finite Q] (hQ : IsPGroup p Q) : s3_J p (ProPWreath H Q) ∧ (∀
  (S1 : Finset H) (S2 : Finset Q), _root_.closure ((s3_t (S1 : Set H) : Subgroup H) : Set H) =
  Set.univ → s3_t (S2 : Set Q) = ⊤ → ∃ S : Finset (ProPWreath H Q), S.card ≤ S1.card + S2.card ∧
  _root_.closure ((s3_t (S : Set (ProPWreath H Q)) : Subgroup (ProPWreath H Q)) : Set (ProPWreath H
  Q)) = Set.univ) ∧ IsClosed ((wreathBase H Q) : Set (ProPWreath H Q)) ∧ (wreathBase H
  Q).FiniteIndex ∧ (wreathBase H Q).index = Nat.card Q ∧ Nonempty ((ProPWreath H Q ⧸ wreathBase H Q)
  ≃* Q) ∧ augGrowthRate p (wreathBase H Q) = augGrowthRate p H:=by
 let G:=ProPWreath H Q;let _ :TopologicalSpace Q:=⊥;have _ :DiscreteTopology Q:=⟨rfl⟩;have _ :Fact
  p.Prime:=⟨o.1⟩;have _ :=o.2.1;have _ :=o.2.2.1;have _ :=o.2.2.2.1;have _ :CompactSpace Q:=
  Finite.compactSpace;have _ :Nonempty Q:=⟨1⟩
 let eP:Homeomorph G ((Q→H)×Q):=⟨⟨fun u=>(u.base,u.top),fun p=>⟨p.1,p.2⟩,
  fun _ =>rfl,fun _ =>rfl⟩,continuous_induced_dom,continuous_induced_rng.2 continuous_id⟩
 have cb:=continuous_fst.comp eP.continuous;have J:=continuous_snd.comp eP.continuous
 have cd {X Z:Type} [TopologicalSpace X] [TopologicalSpace Z] {t:X→Q} (ht:Continuous t) (F:Q→X→Z)
  (hF:∀ q,Continuous (F q)):Continuous fun x=>F (t x) x:=
  continuous_iff_continuousAt.2 fun x=>(hF (t x)).continuousAt.congr (eventually_of_mem
   (((isOpen_discrete {t x}).preimage ht).mem_nhds rfl) fun _ (e: _ = _)=>by dsimp;rw[e])
 have _ :IsTopologicalGroup G:={
   continuous_mul:=continuous_induced_rng.2<|(cd (J.comp continuous_fst) (fun t (p:G×G) x=>p.1.base
    x*p.2.base (t⁻¹*x)) fun _ =>continuous_pi fun x=>((continuous_apply x).comp (cb.comp
    continuous_fst)).mul ((continuous_apply _).comp (cb.comp continuous_snd))).prodMk ((J.comp
    continuous_fst).mul (J.comp continuous_snd)),
   continuous_inv:=continuous_induced_rng.2<|(cd J (fun t (u:G) x=>(u.base (t*x))⁻¹) fun _ =>
    continuous_pi fun _ =>((continuous_apply _).comp cb).inv).prodMk J.inv}
 let eQ:(G⧸wreathBase H Q)≃*Q:=
  quotientKerEquivOfSurjective ⟨⟨ProPWreath.top,rfl⟩,fun _ _ =>rfl⟩ fun q=>⟨s3_H q,rfl⟩
 have bi:(wreathBase H Q).index=Nat.card Q:=card_congr eQ.toEquiv
 let eB:wreathBase H Q≃*(Q→H):=⟨⟨fun u=>u.1.base,fun f=>⟨⟨f,1⟩,rfl⟩,
  fun⟨_,h⟩=>Subtype.ext (s3_n rfl h.symm),fun _ =>rfl⟩,
  fun⟨a,ha⟩ b=>funext fun x=>show a.base x*b.1.base (a.top⁻¹*x)= _ by rw[ha,inv_one,one_mul];rfl⟩
 refine⟨⟨o.1,inferInstance,eP.symm.compactSpace,eP.symm.t2Space,
  fun _ hU h1=>let⟨N,hN⟩:=s3_6 o hU h1
   ⟨s3_x N.1,⟨fun u O g=>⟨by change g.top*u.top*g.top⁻¹=1;simp[O.1],fun q=>by
    change g.base q*u.base (g.top⁻¹*q)*(g.base (g.top*((g.top*u.top)⁻¹*q)))⁻¹∈N.1;simp[O.1,
     N.2.1.conj_mem _ (O.2 _)]⟩⟩,s3_am N.2.2,hN⟩,
  fun K _ hK=>by
   rcases s3_6 o hK K.one_mem with⟨N,hN⟩;rcases o.2.2.2.2.2 N.1 N.2.1 N.2.2 with⟨a,ha⟩;rcases
    iff_card.1 hQ with⟨b,hb⟩
   rcases (Nat.dvd_prime_pow o.1).1 ⟨(s3_x N.1).relIndex K,by
    rw[mul_comm,s3_z (hN:s3_x N.1≤K),s3_al,ha,hb,←pow_mul,←pow_add]⟩ with⟨c,_,hc⟩
   exact⟨c,hc⟩⟩,fun S1 S2 h1 h2=> ?_,(isClosed_discrete {(1:Q)}).preimage J,
  ⟨bi▸card_pos.ne'⟩,bi,⟨eQ⟩,(augGrowthRate_congr_of_mulEquiv eB (cb.comp continuous_subtype_val)
   ((show Continuous fun f:Q→H=>(⟨f,1⟩:G) from
    continuous_induced_rng.2 (continuous_id.prodMk continuous_const)).subtype_mk fun _ =>
     rfl)).2.trans
   (finite_pi_augGrowthRate o Q).2.2⟩
 classical
 let S:=S1.image (s3_r 1)∪S2.image (s3_H);let L:=s3_t (S:Set G);let K:=L.topologicalClosure;have
  sc:∀ q,(s3_H q:G)∈K:=fun q=>(subset_closure:(L:Set G)⊆K) (((closure_le (L.comap (s3_H (H:=H)))).2
  fun _ hy=>subset_closure (mem_coe.2 (mem_union_right _ (mem_image_of_mem _ hy)))) (eq_top_iff.1 h2
  (s3_p q)))
 have c1:Continuous (s3_r (H:=H) (Q:=Q) 1):=continuous_induced_rng.2<|(continuous_pi fun x=>by
  change Continuous fun h:H=> @ite H (x=1) _ h 1;by_cases hx:x=1<;>simp only[hx,↓reduceIte]<;>
   [exact continuous_id;exact continuous_const]).prodMk continuous_const
 refine⟨S,(card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le),
  Set.eq_univ_iff_forall.2 fun u=> ?_⟩
 rcases s3_ak u with⟨l,he⟩;rw[show u=⟨u.base,1⟩*s3_H u.top from s3_n (funext fun _ =>(mul_one
  _).symm) (one_mul _).symm,←he]
 exact K.mul_mem (list_prod_mem (List.forall_mem_map.2 fun q _ =>s3_aj q (u.base q)▸K.mul_mem
  (K.mul_mem (sc q) (mem_closure_iff.2 fun _ hU O=>
   let⟨_,xU,xS⟩:=mem_closure_iff.1 (h1▸Set.mem_univ (u.base q)) _ (hU.preimage c1) O
   ⟨_,xU,((closure_le (L.comap (s3_r 1))).2 fun _ hy=>subset_closure (mem_coe.2 (mem_union_left _
    (mem_image_of_mem _ hy)))) xS⟩)) (K.inv_mem (sc q)))) (sc u.top)
private theorem s3_aq {A B : Type} [Group A] [Group B] (e : A ≃* B) : loewyLength p A = loewyLength
  p B:=by
 have h {X Y:Type} [Group X] [Group Y] (f:X≃*Y) (s:ℕ) (O:s3_g p X^s=⊥):s3_g p Y^s=⊥:=eq_bot_iff.2
  fun z J=>by
   have o:mapDomain f.symm.toMonoidHom z=0:=(Submodule.mem_bot _).1 (O▸s3_ae _ s J);rw[←show
    mapDomain f.toMonoidHom (mapDomain f.symm.toMonoidHom z)=z from induction_linear z (by simp)
    (fun _ _ a b=>by rw[mapDomain_add,mapDomain_add,a,b]) fun _ _ =>by
    simp[mapDomain_single],o,mapDomain_zero];exact zero_mem _
 simp only[loewyLength];congr 1;ext s;exact⟨fun⟨a,b⟩=>⟨a,h e s b⟩,fun⟨a,b⟩=>⟨a,h e.symm s b⟩⟩
private theorem s3_au (hH : s3_J p H) (hfg : IsTopFG H) [Finite Q] (hQ : IsPGroup p Q) : IsTopFG
  (ProPWreath H Q) ∧ augGrowthRate p (ProPWreath H Q) = augGrowthRate p H ^ (1 / (loewyLength p Q :
  ℝ)):=by
 have O:=hH.1;have _ :Fact p.Prime:=⟨O⟩;let G:=ProPWreath H Q;rcases s3_as hH hQ with⟨hG,gn,cl,fi,_,
  ⟨eQ⟩,rB⟩;have fgG:IsTopFG G:=by
  let _ :=ofFinite Q;rcases hfg with⟨S1,h1⟩;rcases gn S1 univ h1 (by simp[s3_t]) with⟨S,_,hS⟩;
  exact⟨S,hS⟩
 let l:=loewyLength p Q;have _ :=(loewyLength_spec O Q hQ).1;have lp:(0:ℝ)<l:=by positivity
 refine⟨fgG,le_antisymm ?_ ?_⟩
 · by_cases ht:augGrowthRate p H=⊤; · rw[ht,top_rpow_of_pos (one_div_pos.2 lp)];exact le_top
   lift augGrowthRate p H to NNReal using ht with rH er
   have r1:(1:ℝ)≤rH:=by exact_mod_cast(er▸s3_4 hH hfg▸le_max_left _ _ :(1:ENNReal)≤rH)
   rw[←ofReal_coe_nnreal,ofReal_rpow_of_pos (by linarith),s3_4 hG fgG];refine max_le (ofReal_one▸
    ofReal_le_ofReal (Real.one_le_rpow r1 (by positivity))) ?_
   have bd:∀ v > (rH:ℝ),∀ e:ℝ,0<e→e<1→limsup (fun n:ℕ=>(s3_m p G n:ENNReal)^(1/(n:ℝ))) atTop≤ofReal
    (v^(1/((l:ℝ)*(1-e)))):=fun v hv e e0 e1=>by
    have v1:1<v:=by linarith
    have le1:0<(l:ℝ)*(1-e):=mul_pos lp (by linarith);let u:=v^(1/((l:ℝ)*(1-e)));have u1:1<u:=
     Real.one_lt_rpow v1 (by positivity);rcases s3_0 v1 (lt_of_le_of_lt ((le_max_right 1 _).trans
     ((s3_4 hH hfg).symm.trans er.symm).le) (ofReal_coe_nnreal▸(ofReal_lt_ofReal_iff (by
     positivity)).2 hv)) with⟨K,_,aH⟩;let S0:=∑ k ∈ Ico 1 K,(s3_m p H k:ℝ);let B:=S0+v/(v-1);have
     s0:0≤S0:=sum_nonneg fun _ _ =>Nat.cast_nonneg _;have Bp:0<B:=add_pos_of_nonneg_of_pos s0
     (div_pos (by linarith) (by linarith))
    have sH:∀ m,(∑ k ∈ Ico 1 m,(s3_m p H k:ℝ))≤B*v^m:=fun m=>((sum_le_sum_of_subset_of_nonneg (t:=
     Ico 1 K∪Ico K m) (fun _ h=>by simp at h ⊢;omega) fun _ _ _ =>by positivity).trans ((sum_union
     (disjoint_left.2 fun _ a b=>by simp at a b;omega)).le.trans (add_le_add (le_mul_of_one_le_right
     s0 (one_le_pow₀ v1.le)) (((sum_le_sum (g:=(v^ ·)) fun k hk=>(ofReal_le_ofReal_iff (by
     positivity)).1 (ofReal_natCast _ ▸aH k (mem_Ico.1 hk).1)).trans (sum_le_sum_of_subset_of_nonneg
     (fun _ h=>mem_range.2 (mem_Ico.1 h).2) fun _ _ _ =>by positivity)).trans
        (show(∑ k ∈ Finset.range m,v^k)≤v/(v-1)*v^m by
         rw[geom_sum_eq v1.ne',div_mul_eq_mul_div];exact div_le_div_of_nonneg_right (by
          nlinarith[pow_pos (by linarith:0<v) m]) (by linarith)))))).trans (add_mul S0 _ _).symm.le
    rcases hfg with⟨SH,hSH⟩;let C:=Nat.ceil (1/e);let RC:=∑ s ∈ Ico 1 (C+1),SH.card^s;let qC:=
     Nat.card Q;rcases iff_card.1 hQ with⟨bQ,hbQ⟩;let V:=v^(2+1/((l:ℝ)*(1-e)));have Vp:0<V:=
     Real.rpow_pos_of_pos (by linarith) _
    refine s3_5 u1.le ⟨bQ+qC*(B*V+RC),by have:(0:ℝ)<qC:=cast_pos.2 card_pos;positivity,
     eventually_atTop.2 ⟨1,fun n hn=> ?_⟩⟩
    set kn:=Nat.ceil (((n:ℝ)+1)/((l:ℝ)*(1-e)))+1;have ad:s3_m p G n≤bQ+qC*((∑ i ∈ Ico 1 kn,s3_m p H
     i)+(n+1)*RC):=by
     rcases (s3_G hG fgG (n+1) (by omega)).2.2.1 with⟨M1,hM1⟩;rcases s3_6 hH M1.2.2 M1.1.one_mem
      with⟨NH,hNH⟩;rcases (s3_G hH ⟨SH,hSH⟩ kn (succ_pos _)).2.2.1 with⟨N1,hN1⟩;let N:=s3_D NH N1;
     let J:=H⧸N.1;let _ :=(s3_h hH N).1;have pH:=(s3_h hH N).2
     let pW:G→*ProPWreath J Q:=⟨⟨fun u=>⟨mk' N.1∘u.base,u.top⟩,rfl⟩,
      fun _ _ =>s3_n (funext fun _ =>map_mul _ _ _) rfl⟩
     have kr:pW.ker=s3_x N.1:=Subgroup.ext fun _ =>⟨fun h=>⟨congrArg ProPWreath.top h,fun q=>
      (eq_one_iff _).1 (congrFun (congrArg ProPWreath.base h) q)⟩,fun⟨ht,hb⟩=>s3_n (funext fun q=>
      (eq_one_iff _).2 (hb q)) ht⟩;let KW:OpenNormalSubgroup G:=⟨_,pW.normal_ker,kr▸s3_am N.2.2⟩
     let eW:=quotientKerEquivOfSurjective pW fun u=>⟨⟨fun q=>(s3_k N.1 (u.base q)).choose,u.top⟩,
      s3_n (funext fun q=>(s3_k N.1 (u.base q)).choose_spec) rfl⟩
     let _ :=(s3_h hG KW).1;have _ :Finite (ProPWreath J Q):= .of_equiv _ eW.toEquiv
     have wK:=s3_an O pH _ (s3_2 hH.2.1 hSH N) l C kn (n+1) fun c hc a ha=>by
      have h2:(c:ℝ)*(1-e)≤(c-1:ℕ):=by
       rw[Nat.cast_sub (by omega),Nat.cast_one];nlinarith[(div_le_iff₀ e0).1 (Nat.le_ceil (1/e)),(by
        exact_mod_cast hc:(C:ℝ)+1≤c)]
      have h3:=(div_le_iff₀ le1).1 ((Nat.le_ceil _).trans (le_trans (by
       exact_mod_cast Nat.le_succ _) (by exact_mod_cast ha:(kn:ℝ)≤c*p^a)));have p1:(1:ℝ)≤(p:ℝ)^a:=
       one_le_pow₀ (by exact_mod_cast O.one_lt.le)
      exact_mod_cast(by push_cast;nlinarith[mul_le_mul_of_nonneg_right (s3_B h2 lp.le) (by
       positivity:0≤(p:ℝ)^a)]:
       (n:ℝ)+1≤((l*(c-1)+1:ℕ):ℝ)*p^a)
     have wk_le:s3_x (s3_N p l J (n+1))≤s3_e p (ProPWreath J Q) (n+1):=by
      let n':=n+1
      classical
      have _ :Fact p.Prime:=⟨O⟩;let _ :=ofFinite Q;rcases loewyLength_spec O Q hQ with⟨l1,_,l0,lm,
       _⟩;set l:=loewyLength p Q
      have ne:s3_g p Q^(l-1)≠⊥:=fun h=>(eq_or_lt_of_le l1).elim
       (fun _ =>one_ne_zero (α :=MonoidAlgebra (ZMod p) Q) ((Submodule.mem_bot _).1 (by
        rw[←h,(by omega:l-1=0),s3_v];exact Submodule.mem_top))) fun _ =>absurd (lm _ (by omega) h)
         (by omega)
      obtain⟨z,hz,zn⟩:∃ z ∈ s3_g p Q^(l-1),z≠0:=by_contra fun h=>by
       push Not at h;exact ne (eq_bot_iff.2 h)
      obtain⟨q1,hq1⟩:∃ q,z.coeff q≠0:=by_contra fun h=>by
       push Not at h;exact zn (s3_T.injective (funext h))
      have gm:∀ g (a:MonoidAlgebra (ZMod p) Q) q,(single g 1*a).coeff q=a.coeff (g⁻¹*q):=fun g a=>
       induction_linear a (by simp) (fun _ _ u v q=>by simp[mul_add,u q,v q]) fun x r q=>by
        rw[single_mul_single,one_mul];change Finsupp.single _ r q=Finsupp.single x r _;by_cases h:x=
         g⁻¹*q<;> [simp[h];simp[Ne.symm h,show q≠g*x from fun e=>h (by simp[e])]]
      have c1:z.coeff 1=z.coeff q1:=(sub_eq_zero.1<|by
       have c:(s3_a q1⁻¹*z).coeff 1=0:=by
        rw[show s3_a q1⁻¹*z=0 from(Submodule.mem_bot _).1 (l0▸(by omega:1+(l-1)=l)▸s3_u (s3_P (s3_3
         q1⁻¹)) hz)];rfl
       simpa[s3_a,sub_mul,gm] using c).symm
      let G0:=ProPWreath J Q;have bm:∀ (o:J) (A B:Q→ℤ),(⟨fun q=>o^(A q+B q),1⟩:G0)=⟨fun q=>o^A q,1⟩*
       ⟨fun q=>o^B q,1⟩:=fun o A B=>s3_n (funext fun q=>show _ =o^A q*o^B ((1:Q)⁻¹*q) by
       simp[zpow_add]) (mul_one 1).symm
      have lf:∀ m,∀ a ∈ s3_g p Q^m,∃ W:Q→ℤ,(∀ q,(W q:ZMod p)=a.coeff q)∧∀ o:J,(⟨fun q=>o^W q,
       1⟩:G0)∈s3_d m:=Nat.rec (fun a _ =>⟨fun q=>(a.coeff q).val,fun _ =>by simp,fun _ =>s3_p _⟩)
       fun m im a ha=>by
        have hm:a∈s3_g p Q*s3_g p Q^m:=by
         rcases eq_or_ne m 0 with rfl | m0
         · change a∈s3_g p Q^1 at ha;rw[Submodule.pow_one] at ha;rw[s3_v];simpa using mul_mem_mul ha
            (Submodule.mem_top:(1:MonoidAlgebra (ZMod p) Q)∈⊤)
         · change a∈s3_g p Q^(m+1) at ha;rw[Nat.add_comm m 1,Submodule.pow_add] at ha<;>
            [rwa[Submodule.pow_one] at ha;exact m0]
        exact mul_induction_on hm (fun u hu v hv=>by
         rcases im v hv with⟨W,cW,lW⟩;refine⟨fun q=>∑ g,((u.coeff g).val:ℤ)*(W (g⁻¹*q)-W q),fun q=>
          ?_,fun o=> ?_⟩
         · conv_rhs=>rw[s3_1 hu,sum_mul]
           change _ =(coeffAddEquiv (R:=ZMod p) (M:=Q)) (∑ g,_) q;rw[map_sum,
            Finsupp.finsetSum_apply,Int.cast_sum]
           exact Finset.sum_congr rfl fun g _ =>by rw[smul_mul_assoc];simp[cW,s3_a,sub_mul,gm]
         · exact Finset.induction_on univ
            (by simp only[Finset.sum_empty,zpow_zero];exact one_mem (s3_d _)) fun g s gs is=>by
             simp_rw[sum_insert gs];rw[bm];refine mul_mem ?_ is
             rw[(Nat.rec (s3_n (funext fun _ =>by simp;rfl) rfl) (fun n' i'=>by
              simp_rw[Nat.cast_succ,add_mul,one_mul];rw[bm,i',pow_succ]):
              ∀ n':ℕ,(⟨fun q=>o^((n':ℤ)*(W (g⁻¹*q)-W q)),1⟩:G0)=(⟨fun q=>o^(W (g⁻¹*q)-W q),
               1⟩:G0)^n') (u.coeff g).val]
             refine pow_mem ?_ _
             rw[show(⟨fun q=>o^(W (g⁻¹*q)-W q),1⟩:G0)=s3_b (s3_H g) ⟨fun q=>o^W q,1⟩ from
              s3_n (funext fun q=>by
               change _ =(1*o^W (g⁻¹*q)*(1:J)⁻¹)*(o^W (1*((g*1*g⁻¹)⁻¹*q)))⁻¹;simp[sub_eq_add_neg,
                zpow_add]) (show(1:Q)=g*1*g⁻¹*1⁻¹ by group)]
             exact s3_A (s3_o (lW o) (s3_p _)))
         fun _ _ ⟨A,cA,lA⟩ ⟨B,cB,lB⟩=>⟨A+B,fun q=>by
          simp[cA,cB],fun o=>bm o A B▸mul_mem (lA o) (lB o)⟩
      rcases lf (l-1) ((z.coeff q1)⁻¹•z) ((s3_O p Q _).smul_mem _ hz) with⟨W,cW,Wl⟩
      have W1:¬ (p:ℤ)∣W 1:=fun⟨k,hk⟩=>one_ne_zero (α :=ZMod p)<|by
       have w1:((z.coeff q1)⁻¹•z).coeff 1=1:=by
        change(z.coeff q1)⁻¹*z.coeff 1=1
        rw[c1,mul_comm,ZMod.mul_inv_eq_gcd,(O.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt
         (ZMod.val_pos.2 hq1) (ZMod.val_lt _))).symm.gcd_eq_one,Nat.cast_one]
       rw[←w1,←cW 1,hk];simp
      have pG:IsPGroup p G0:=let⟨b,hb⟩:=iff_card.1 pH;iff_card.2 ⟨bQ+b*qC,by
       rw[card_congr ⟨fun u:G0=>(u.top,u.base),fun x=>⟨x.2,x.1⟩,fun _ =>rfl,fun _ =>rfl⟩,
        Nat.card_prod,Nat.card_pi,prod_const,card_univ,←Nat.card_eq_fintype_card,hb,←pow_mul,hbQ,
        ←pow_add,←hbQ]⟩
      have cp0:IsCoprime (W 1) p:=⟨_,_,by
       rw[mul_comm (Int.gcdA _ _),mul_comm (Int.gcdB _ _),←Int.gcd_eq_gcd_ab];simp[Int.gcd,
        (O.coprime_iff_not_dvd.2 fun h=>W1 (Int.natCast_dvd.2 h)).symm.gcd_eq_one]⟩
      have lc:∀ c,s3_d (G:=J) c≤(s3_d (G:=G0) (l*c)).comap (s3_r 1):=Nat.rec (fun _ _ =>s3_p _) fun
       c ic=>commutator_le.2 fun v hv u _ =>by
        rcases pH u with⟨e,he⟩;rcases (cp0.pow_right:IsCoprime _ (_ ^e)) with⟨a,b,ab⟩;let o:=u^a;
        have hu:o^W 1=u:=by
         have h:=congrArg (u^ ·) ab;rwa[zpow_one,zpow_add,zpow_mul,mul_comm b,zpow_mul,
          ←Nat.cast_pow,zpow_natCast,he,one_zpow,mul_one] at h
        change s3_r 1 (s3_b v u)∈s3_d _
        rw[show s3_r 1 (s3_b v u)=s3_b (s3_r 1 v) ⟨fun q=>o^W q,1⟩ from s3_n (funext fun q=>by
          change @ite J (q=1) _ (s3_b v u) 1=(@ite J (q=1) _ v 1*o^W ((1:Q)⁻¹*q))*(@ite J (1*((1*
           1)⁻¹*q)=1) _ v 1)⁻¹*(o^W (1*((1*1*(1:Q)⁻¹)⁻¹*q)))⁻¹;by_cases hq:q=1<;>simp[hq,hu,s3_b])
           (show(1:Q)=1*1*1⁻¹*1⁻¹ by group),
         (by rw[mul_add,mul_one];omega:l*(c+1)=l*c+(l-1)+1)]
        exact s3_S _ _ (s3_o (ic hv) (Wl o))
      rintro u ⟨ut,ub⟩;rcases s3_ak u with⟨ql,he⟩;rw[show u=⟨u.base,1⟩ from s3_n rfl ut,←he,(s3_w O
       pG).1 n']
      exact list_prod_mem (List.forall_mem_map.2 fun q _ =>(iSup₂_le fun _ _ =>iSup₂_le fun j hj=>
       (closure_le _).2 fun _ ⟨v,hv,ev⟩=>ev▸show s3_r q (v^p^j)∈ _ by
        rw[map_pow,←s3_aj q v];exact s3_s (succ_pos _) hj ((s3_E (G:=G0) _).conj_mem _ (lc _ hv) _):
       s3_N p l J n'≤(lazardSubgroup p G0 n').comap (s3_r q)) (ub q))
     have ix:(s3_l p G (n+1)).relIndex (s3_l p G n)≤ _ :=(Nat.le_trans (m:=(s3_l p G (n+1)).index)
      (by rw[←s3_z (show s3_l p G (n+1)≤ _ from fun g hg=>(s3_V hG fgG n g).2 fun M=>((s3_y O).2.1
           n).2 ((s3_V hG fgG (n+1) g).1 hg M))];exact Nat.le_mul_of_pos_right _ ((s3_G hG fgG n
           hn).2.2.2▸pow_pos O.pos _))
       (by rw[hM1 KW fun _ hu=>by
        rw[show KW.1=s3_x N.1 from kr] at hu;exact hNH ⟨hu.1,fun q=>(hu.2 q).1⟩,
        show(s3_e p (G⧸KW.1) (n+1)).index=(s3_e p (ProPWreath J Q) (n+1)).index from s3_9 O (s3_h hG
         KW).2 eW.toMonoidHom eW.surjective (n+1)▸(index_map_equiv _ eW).symm];exact(s3_z wk_le▸
         Nat.le_mul_of_pos_left _ (s3_W fun z=>index_ne_zero_of_finite (by
         rw[←s3_z wk_le,z,zero_mul]))))).trans
       (s3_al (Q:=Q) (s3_N p l J (n+1))▸mul_le_mul_left qC (Nat.pow_le_pow_left wK qC))
     rw[s3_m];exact(Nat.log_mono_right ix).trans (by
      rw[←hN1 N inf_le_right,(s3_G hH ⟨SH,hSH⟩ kn (succ_pos _)).2.2.2,←pow_add,←pow_mul,show qC=p^bQ
       from hbQ,←pow_add,Nat.log_pow O.one_lt,mul_comm _ (p^bQ)];exact hbQ▸le_rfl)
    have vk:v^kn≤V*u^n:=by
     rw[←Real.rpow_natCast];refine(Real.rpow_le_rpow_of_exponent_le v1.le (show(kn:ℝ)≤(n+1)/(l*
      (1-e))+2 by rw[Nat.cast_succ];linarith[Nat.ceil_lt_add_one (by
      positivity:0≤((n:ℝ)+1)/((l:ℝ)*(1-e)))])).trans ?_
     dsimp[u,V];rw[←Real.rpow_natCast,←Real.rpow_mul (by linarith),←Real.rpow_add (by linarith)];
     exact le_of_eq (congrArg _ (by field_simp;ring))
    have o:1≤u^n:=one_le_pow₀ u1.le;have n1:1≤(n:ℝ)+1:=by linarith[n.cast_nonneg (α :=ℝ)]
    refine ofReal_natCast _ ▸ofReal_le_ofReal ((by
     exact_mod_cast ad:(s3_m p G n:ℝ)≤bQ+qC*((∑ i ∈ Ico 1 kn,(s3_m p H i:ℝ))+(n+1)*RC)).trans ?_)
    have s1:(∑ i ∈ Ico 1 kn,(s3_m p H i:ℝ))+(n+1)*RC≤(B*V+RC)*((n+1)*u^n):=by
     have:=(sH kn).trans (s3_B vk Bp.le);have r1:=s3_B o (by positivity:0≤((n:ℝ)+1)*RC);have r2:=
      s3_B (le_mul_of_one_le_left (by positivity:0≤u^n) n1) (mul_pos Bp Vp).le;nlinarith
    nlinarith[s3_B s1 qC.cast_nonneg,bQ.cast_nonneg (α :=ℝ),one_le_mul_of_one_le_of_one_le n1 o]
   let d (m:ℕ):ℝ:=1/(m+2);have dp:∀ m,0<d m:=fun _ =>by positivity
   have z0:Tendsto d atTop (nhds 0):=((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 :=ℝ)).comp
    (tendsto_add_atTop_nat 1)).congr fun _ =>by simp[d];ring_nf
   have tl:Tendsto (fun m=>((rH:ℝ)+d m)^(1/((l:ℝ)*(1-d m)))) atTop (nhds ((rH:ℝ)^(1/(l:ℝ)))):=by
    rw[Real.rpow_def_of_pos (by linarith),one_div];exact(((Real.continuous_exp.tendsto _).comp
     ((((Real.continuousAt_log (by linarith:(rH:ℝ)≠0)).tendsto.comp (by
     simpa using(tendsto_const_nhds (x:=(rH:ℝ))).add z0))).mul (by
     rw[←mul_one (l:ℝ),←sub_zero (1:ℝ)];exact((tendsto_const_nhds (x:=(l:ℝ))).mul
     ((tendsto_const_nhds (x:=(1:ℝ))).sub z0)).inv₀ (by linarith)))).congr fun m=>
     (Real.rpow_def_of_pos (by linarith[dp m]) _).symm.trans (congrArg _ (by
     rw[one_div,mul_inv,mul_comm (l:ℝ)⁻¹])))
   exact le_of_tendsto_of_tendsto tendsto_const_nhds ((continuous_ofReal.tendsto _).comp tl)
    (eventually_atTop.2 ⟨0,fun m _ =>bd _ (by linarith[dp m]) _ (dp m) ((div_lt_one (by
    positivity)).2 (by linarith[m.cast_nonneg (α :=ℝ)]))⟩)
 · have h:=(open_normal_loewy_sandwich hG (wreathBase H Q) cl fi).2.2.2.2.1;rw[rB,s3_aq eQ] at h;
   have h1:=rpow_le_rpow h (one_div_pos.2 lp).le;rwa[←rpow_mul,mul_one_div_cancel lp.ne',rpow_one]
    at h1
private theorem s3_at (o : Nat.Prime p) (k : ℕ) : Finite (Multiplicative (ZMod (p ^ k))) ∧ IsPGroup
  p (Multiplicative (ZMod (p ^ k))):=
 by have _ :Fact p.Prime:=⟨o⟩;have _ :NeZero (p^k):=⟨pow_ne_zero k o.ne_zero⟩;exact⟨inferInstance,
    iff_card.2 ⟨k,Nat.card_zmod _⟩⟩
end Slice3

/-- Jennings Hilbert identity. -/
theorem finite_jennings_hilbert_identity {p : ℕ} (hp : Nat.Prime p)
    (Q : Type) [Group Q] [Finite Q] (hQ : IsPGroup p Q) (t : ℝ) (ht : 0 ≤ t) :
    (∑ n ∈ Finset.range (loewyLength p Q),
      ((finiteAugCodim p Q (n + 1) - finiteAugCodim p Q n : ℕ) : ℝ) * t ^ n) =
      ∏ k ∈ Finset.Ico 1 (loewyLength p Q),
        (∑ r ∈ Finset.range p, t ^ (r * k)) ^
          Nat.log p ((finiteZassenhaus p Q (k + 1)).relIndex (finiteZassenhaus p Q k)) := by
 let _ :=ht;exact s3_ap hp hQ t

/-- Zassenhaus-Lazard equality. -/
theorem finite_zassenhaus_eq_lazard {p : ℕ} (hp : Nat.Prime p)
    (Q : Type) [Group Q] [Finite Q] (hQ : IsPGroup p Q) :
    finiteZassenhaus p Q 1 = ⊤ ∧
      (∀ k : ℕ, (finiteZassenhaus p Q k).Normal ∧
        finiteZassenhaus p Q (k + 1) ≤ finiteZassenhaus p Q k) ∧
      (∀ i j : ℕ,
        ⁅finiteZassenhaus p Q i, finiteZassenhaus p Q j⁆ ≤ finiteZassenhaus p Q (i + j)) ∧
      (∀ i : ℕ, ∀ g ∈ finiteZassenhaus p Q i, g ^ p ∈ finiteZassenhaus p Q (p * i)) ∧
      (∀ k : ℕ, 1 ≤ k →
        ⁅finiteZassenhaus p Q k, finiteZassenhaus p Q k⁆ ≤ finiteZassenhaus p Q (k + 1) ∧
        (∀ g ∈ finiteZassenhaus p Q k, g ^ p ∈ finiteZassenhaus p Q (k + 1)) ∧
        (finiteZassenhaus p Q (k + 1)).relIndex (finiteZassenhaus p Q k) =
          p ^ Nat.log p ((finiteZassenhaus p Q (k + 1)).relIndex (finiteZassenhaus p Q k))) ∧
      (∀ k : ℕ, finiteZassenhaus p Q k = lazardSubgroup p Q k) := by
 rcases s3_y (Q:=Q) hp with⟨z,v,o,l⟩;rcases s3_w hp hQ with⟨eq,s,_⟩;exact⟨z,v,o,l,fun k y=>⟨(o k
  k).trans fun _ h=>s3_Q (by omega:k+1≤k+k) h,fun _ h=>s3_Q (by nlinarith[hp.two_le]:k+1≤p*k) (l k _
  h),s k y⟩,eq⟩

/-- Zassenhaus growth formula. -/
theorem jennings_zassenhaus_augGrowthRate {p : ℕ} (G : Type) [Group G] [TopologicalSpace G]
    (hG : IsProPGroup p G) (hfg : IsTopFG G) :
    (∀ k : ℕ, 1 ≤ k →
      (zassenhausSubgroup p G k).Normal ∧
      IsOpen ((zassenhausSubgroup p G k) : Set G) ∧
      (zassenhausSubgroup p G k).index =
        p ^ (∑ j ∈ Finset.Ico 1 k, zassenhausDim p G j)) ∧
    augGrowthRate p G =
      max 1 (Filter.limsup
        (fun k : ℕ => (zassenhausDim p G k : ENNReal) ^ (1 / (k : ℝ))) Filter.atTop) := by
 exact⟨fun k l=>let⟨a,b,_,d⟩:=s3_G hG hfg k l;⟨a,b,d⟩,s3_4 hG hfg⟩

/-- Wreath Loewy-root theorem. -/
theorem wreath_product_loewy_root_theorem {p : ℕ} (H : Type) [Group H] [TopologicalSpace H]
    (hH : IsProPGroup p H) (hfg : IsTopFG H) (Q : Type) [Group Q] [Finite Q] (hQ : IsPGroup p Q) :
    IsProPGroup p (ProPWreath H Q) ∧
    IsTopFG (ProPWreath H Q) ∧
    (∀ (S₁ : Finset H) (S₂ : Finset Q),
      closure ((Subgroup.closure (S₁ : Set H) : Subgroup H) : Set H) = Set.univ →
      Subgroup.closure (S₂ : Set Q) = ⊤ →
      ∃ S : Finset (ProPWreath H Q), S.card ≤ S₁.card + S₂.card ∧
        closure ((Subgroup.closure (S : Set (ProPWreath H Q)) : Subgroup (ProPWreath H Q)) :
          Set (ProPWreath H Q)) = Set.univ) ∧
    IsClosed ((wreathBase H Q) : Set (ProPWreath H Q)) ∧
    (wreathBase H Q).FiniteIndex ∧
    (wreathBase H Q).index = Nat.card Q ∧
    Nonempty ((ProPWreath H Q ⧸ wreathBase H Q) ≃* Q) ∧
    augGrowthRate p (wreathBase H Q) = augGrowthRate p H ∧
    augGrowthRate p (ProPWreath H Q) = augGrowthRate p H ^ (1 / (loewyLength p Q : ℝ)) ∧
    augGrowthRate p (wreathBase H Q) =
      augGrowthRate p (ProPWreath H Q) ^ (loewyLength p (ProPWreath H Q ⧸ wreathBase H Q) : ℝ) ∧
    (∀ k : ℕ, augGrowthRate p (wreathBase H (Multiplicative (ZMod (p ^ k)))) =
      augGrowthRate p (ProPWreath H (Multiplicative (ZMod (p ^ k)))) ^
        ((wreathBase H (Multiplicative (ZMod (p ^ k)))).index : ℝ)) := by
 rcases s3_as hH hQ with⟨y,s,h4,h5,h6,⟨l⟩,h8⟩;rcases s3_au hH hfg hQ with⟨v,h9⟩
 refine⟨y,v,s,h4,h5,h6,⟨l⟩,h8,h9,by
  rw[h8,h9,s3_aq l,←ENNReal.rpow_mul,one_div_mul_cancel (Nat.cast_ne_zero.2 (by
   have:=(loewyLength_spec hH.1 Q hQ).1;omega)),ENNReal.rpow_one],fun k=> ?_⟩
 have c:=s3_at hH.1 k;let _ :=c.1;rcases s3_as hH c.2 with⟨_,_,_,_,o,_,z⟩;rw[z,(s3_au hH hfg c.2).2,
  (loewyLength_cyclic_and_elemAbelian (k:=k) hH.1).1,o,show Nat.card (Multiplicative (ZMod (p^k)))=
  p^k from Nat.card_zmod _,←ENNReal.rpow_mul,one_div_mul_cancel (Nat.cast_ne_zero.2 (pow_ne_zero k
  hH.1.ne_zero)),ENNReal.rpow_one]

/-- Growth density and no gap. -/
theorem augGrowthRate_spectrum_dense_and_no_gap {p : ℕ} (hp : Nat.Prime p) :
    (∀ (d : ℕ), 1 ≤ d → ∀ k : ℕ,
      augGrowthRate p (ProPWreath (FreeProP p d) (Multiplicative (ZMod (p ^ k)))) =
        ENNReal.ofReal ((d : ℝ) ^ (1 / ((p ^ k : ℕ) : ℝ))) ∧
      augGrowthRate p (ProPWreath (FreeProP p d) (Fin k → Multiplicative (ZMod p))) =
        ENNReal.ofReal ((d : ℝ) ^ (1 / ((1 + k * (p - 1) : ℕ) : ℝ)))) ∧
    (∀ α : ℝ, 1 ≤ α → ∀ ε : ℝ, 0 < ε →
      ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
        IsProPGroup p G ∧ IsTopFG G ∧ ∃ r : ℝ,
          augGrowthRate p G = ENNReal.ofReal r ∧ |r - α| < ε) ∧
    closure { r : ℝ | ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G),
      IsProPGroup p G ∧ IsTopFG G ∧ augGrowthRate p G = ENNReal.ofReal r } = Set.Ici (1 : ℝ) ∧
    (∀ k : ℕ,
      IsProPGroup p (ProPWreath (FreeProP p 2) (Multiplicative (ZMod (p ^ k)))) ∧
      (∃ S : Finset (ProPWreath (FreeProP p 2) (Multiplicative (ZMod (p ^ k)))),
        S.card ≤ 3 ∧
        closure ((Subgroup.closure
          (S : Set (ProPWreath (FreeProP p 2) (Multiplicative (ZMod (p ^ k))))) :
          Subgroup (ProPWreath (FreeProP p 2) (Multiplicative (ZMod (p ^ k))))) :
          Set (ProPWreath (FreeProP p 2) (Multiplicative (ZMod (p ^ k))))) = Set.univ) ∧
      1 < augGrowthRate p (ProPWreath (FreeProP p 2) (Multiplicative (ZMod (p ^ k)))) ∧
      augGrowthRate p (ProPWreath (FreeProP p 2) (Multiplicative (ZMod (p ^ k)))) < ⊤) ∧
    Filter.Tendsto
      (fun k : ℕ => augGrowthRate p (ProPWreath (FreeProP p 2) (Multiplicative (ZMod (p ^ k)))))
      Filter.atTop (nhds 1) := by
 classical
 have _ :Fact p.Prime:=⟨hp⟩;have s:=s3_at hp;have B:=fun(d:ℕ) (L:1≤d) (k:ℕ)=>show augGrowthRate p
  (ProPWreath (FreeProP p d) (Multiplicative (ZMod (p^k))))= .ofReal ((d:ℝ)^(1/((p^k:ℕ):ℝ)))∧
  augGrowthRate p (ProPWreath (FreeProP p d) (Fin k→Multiplicative (ZMod p)))= .ofReal
  ((d:ℝ)^(1/((1+k*(p-1):ℕ):ℝ))) by
  let _ :=(s k).1;rcases freeProP_augCodim_and_growth (d:=d) hp with⟨A,fg,_,X⟩;rcases
   loewyLength_cyclic_and_elemAbelian (k:=k) hp with⟨Z,Y⟩;rw[(s3_au A fg (s k).2).2,(s3_au A fg
   (IsPGroup.iff_card.2 ⟨k,by simp⟩)).2,X L,Z,Y,←ENNReal.ofReal_natCast,ENNReal.ofReal_rpow_of_pos
   (by positivity),ENNReal.ofReal_rpow_of_pos (by positivity)];exact⟨rfl,rfl⟩
 have F:Filter.Tendsto (fun k:ℕ=>(2:ℝ)^(1/((p^k:ℕ):ℝ))) .atTop (nhds 1):=by
  simpa[Function.comp_def,Real.rpow_def_of_pos zero_lt_two,one_div]
   using(Real.continuous_exp.tendsto (Real.log 2*0)).comp ((tendsto_const_nhds (x:=Real.log 2)).mul
   ((Filter.Tendsto.inv_tendsto_atTop (tendsto_pow_atTop_atTop_of_one_lt (by
   exact_mod_cast hp.one_lt:(1:ℝ)<p))).congr fun _ =>by simp))
 have j (a:ℝ) (v:1≤a) (e:ℝ) (y:0<e):∃ (G:Type) (_ :Group G) (_ :TopologicalSpace G),IsProPGroup p G∧
  IsTopFG G∧∃ r,augGrowthRate p G= .ofReal r∧ |r-a| <e:=by
  have P:Filter.Tendsto (fun k:ℕ=>a*((2:ℝ)^(1/((p^k:ℕ):ℝ))-1)) .atTop (nhds 0):=by
   simpa using(tendsto_const_nhds (x:=a)).mul (F.sub (tendsto_const_nhds (x:=(1:ℝ))))
  rcases Filter.eventually_atTop.1 (P.eventually (gt_mem_nhds y)) with⟨k,hk⟩;let _ :=(s k).1;let
   o:ℝ:=(p^k:ℕ);have D:0<o:=Nat.cast_pos.2 (pow_pos hp.pos k);let d:=Nat.floor (a^o);have t:1≤d:=
   (Nat.one_le_floor_iff _).2 (Real.one_le_rpow v D.le);rcases freeProP_augCodim_and_growth (d:=d)
   hp with⟨A,fg,_⟩
  let r:ℝ:=d^(1/o);have n:0<a:=by linarith
  have V:(a^o)^(1/o)=a:=by rw[←Real.rpow_mul n.le,mul_one_div_cancel D.ne',Real.rpow_one]
  have R:r≤a:=V▸Real.rpow_le_rpow d.cast_nonneg (Nat.floor_le (by positivity)) (by positivity);have
   Q:a<r*(2:ℝ)^(1/o):=by
   rw[mul_comm,←Real.mul_rpow zero_le_two d.cast_nonneg,←V];exact Real.rpow_lt_rpow (by positivity)
    (by linarith[Nat.lt_floor_add_one (a^o),(by exact_mod_cast t:(1:ℝ)≤d)]) (by positivity)
  exact⟨_,_,_,(s3_as A (s k).2).1,(s3_au A fg (s k).2).1,r,(B d t k).1,by
   rw[abs_of_nonpos (by linarith),neg_sub];exact(by
    nlinarith[Real.one_le_rpow one_lt_two.le (one_div_pos.2 D).le]:a-r< _).trans (hk k le_rfl)⟩
 refine⟨B,j,subset_antisymm (closure_minimal (fun r ⟨_,_,_,z,fg,hr⟩=>le_of_not_gt fun h=>(hr▸s3_4 z
  fg▸le_max_left _ _ :(1:ENNReal)≤ .ofReal r).not_gt (ENNReal.ofReal_one▸
  (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 h)) isClosed_Ici)
  (fun a v=>Metric.mem_closure_iff.2 fun e y=>let⟨G,i1,i2,z,fg,r,hr,L⟩:=j a v e y
   ⟨r,⟨G,i1,i2,z,fg,hr⟩,by rwa[Real.dist_eq,abs_sub_comm]⟩),fun k=> ?_,by
  simp_rw[(B 2 (by omega) _).1,←ENNReal.ofReal_one];exact(ENNReal.continuous_ofReal.tendsto 1).comp
   F⟩
 obtain⟨T,_,h1⟩:∃ S:Finset (FreeProP p 2),S.card≤2∧closure ((Subgroup.closure (S:Set (FreeProP p
  2)):Subgroup (FreeProP p 2)):Set (FreeProP p 2))=Set.univ:=by
  let g:Fin 2→FreeProP p 2:=fun i=>⟨fun N=>QuotientGroup.mk' N.1 (.of i),fun _ _ _ =>rfl⟩;
  refine⟨Finset.univ.image g,Finset.card_image_le.trans (by simp),Set.eq_univ_iff_forall.2 fun x=>
   mem_closure_iff.2 fun U hU hx=> ?_⟩
  rcases (Topology.IsInducing.isOpen_iff (f:=(Subtype.val:FreeProP p 2→ _)) ⟨rfl⟩).1 hU with⟨W,hW,
   rfl⟩;rcases isOpen_pi_iff.1 hW x.1 hx with⟨I,f,hf,fW⟩
  obtain⟨M,O⟩:∃ M:PIndexNormal p (FreeGroup (Fin 2)),∀ N ∈ I,M.1≤N.1:=Finset.induction_on I ⟨⟨⊤,
   inferInstance,0,by simp⟩,by simp⟩ fun N _ _ ⟨K,hK⟩=>
    ⟨⟨K.1⊓N.1,inferInstance,let⟨a,v⟩:=K.2.2;let⟨b,hb⟩:=N.2.2
     have _ :K.1.FiniteIndex:=⟨v▸pow_ne_zero a hp.ne_zero⟩;let⟨c,_,hc⟩:=(Nat.dvd_prime_pow hp).1 (v▸
      Subgroup.relIndex_dvd_index_of_normal K.1 N.1)
     ⟨c+b,by
      rw[←Subgroup.relIndex_mul_index (inf_le_right:K.1⊓N.1≤N.1),Subgroup.inf_relIndex_right,hc,hb,
      pow_add]⟩⟩,
     fun _ h=>(Finset.mem_insert.1 h).elim (fun e=>by rw[e];exact inf_le_right) fun m=>
      inf_le_left.trans (hK _ m)⟩
  rcases QuotientGroup.mk'_surjective M.1 (x.1 M) with⟨w,hw⟩;let l:=FreeGroup.lift g;have y:(l w).1
   M=QuotientGroup.mk' M.1 w:=DFunLike.congr_fun (FreeGroup.ext_hom (f:=MonoidHom.comp ⟨⟨fun
   u:FreeProP p 2=>u.1 M,rfl⟩,fun _ _ =>rfl⟩ l) (g:=QuotientGroup.mk' M.1) fun _ =>rfl) w;exact⟨l w,
   fW fun N E=>(by rw[←(l w).2 M N (O N E),y,hw,x.2 M N (O N E)]:(l w).1 N= _).symm▸(hf N E).2,
   FreeGroup.induction_on (C:=(l · ∈Subgroup.closure _)) w (Subgroup.one_mem _) (fun i=>
   Subgroup.subset_closure (Finset.mem_coe.2 (Finset.mem_image_of_mem g (by simp)))) (fun _ h=>
   (map_inv l _).symm▸Subgroup.inv_mem _ h) fun _ _ a b=>(map_mul l _ _).symm▸Subgroup.mul_mem _ a
   b⟩
 let _ :=(s k).1;rcases s3_as (freeProP_augCodim_and_growth (d:=2) hp).1 (s k).2 with⟨z,gn,_⟩;let
  c:Multiplicative (ZMod (p^k)):= .ofAdd 1
 rcases gn T {c} h1 (eq_top_iff.2 fun q _ =>(by change q= .ofAdd (q.toAdd.val•(1:ZMod _));simp:
  q=c^q.toAdd.val)▸pow_mem (Subgroup.subset_closure (by simp)) _) with⟨S,C,H⟩
 have J:=(B 2 (by omega) k).1;have _ :(0:ℝ)<(p^k:ℕ):=Nat.cast_pos.2 (pow_pos hp.pos k);exact⟨z,⟨S,by
  rw[Finset.card_singleton] at C;omega,H⟩,J▸ENNReal.ofReal_one▸(ENNReal.ofReal_lt_ofReal_iff (by
  positivity)).2 (Real.one_lt_rpow one_lt_two (by positivity)),J▸ENNReal.ofReal_lt_top⟩

section Slice4
open ENNReal Filter Finset Function Matrix Module MonoidAlgebra Multiplicative PowerSeries
open QuotientGroup Real SetLike Subgroup Submodule
private theorem s4_p {p} (d : p.Prime) {A : Type*} [Ring A] (c : ZMod p →+* A) {a b : A}
 (h : Commute a b) : (a + b) ^ p = a ^ p + b ^ p :=
 (subsingleton_or_nontrivial A).elim (fun _=>Subsingleton.elim _ _) fun _=>by
  simpa[show(p:A)=0 by rw[←map_natCast c,ZMod.natCast_self,map_zero]]using h.add_pow_prime_eq d
private theorem s4_z {R : Type*} [Ring R] {G : Type*} [Group G] (a : G →* R) (x y : G) :
 a (x * y * x⁻¹ * y⁻¹) - 1 = ((a x - 1) * (a y - 1) - (a y - 1) * (a x - 1)) * a (x⁻¹ * y⁻¹) :=by
 simp only[mul_sub,sub_mul,mul_one,one_mul,←map_mul,mul_assoc,mul_inv_cancel_left,mul_inv_cancel,
  map_one];abel
private theorem s4_E {R S : Type*} [Ring R] [Semiring S] (a : R →+* S) {G : Type*} [Group G]
 (b : G →* R) {k : ℕ} {x y : G} (d : b x - 1 ∈ RingHom.ker a) (c : b y - 1 ∈ RingHom.ker a ^ k) :
 b (x * y * x⁻¹ * y⁻¹) - 1 ∈ RingHom.ker a ^ (k + 1) :=by
 have:(RingHom.ker a).IsTwoSided:=⟨fun _ {_} (h:a _=0)=>show a _=0 by simp[h]⟩;rw[s4_z]
 exact Ideal.mul_mem_right _ _ (sub_mem ((Ideal.IsTwoSided.pow_succ (I:=RingHom.ker a)
  k).symm▸mul_mem_mul d c) (by rw[Submodule.pow_succ];exact mul_mem_mul c d))
private noncomputable def s4_a {p} {Q} [Group Q] : Q →* MonoidAlgebra (ZMod p) Q
 :=⟨⟨(MonoidAlgebra.single · 1),rfl⟩,fun _ _=>by simp[single_mul_single]⟩
private theorem s4_k {p} {Q} [Group Q] (q : Q) : s4_a q - 1 ∈ finiteAugIdeal p Q :=
 show finiteAugmentation p Q _=0 by simp[finiteAugmentation,s4_a]
private theorem s4_r {p} {Q} [Group Q] (r : ZMod p) (x : MonoidAlgebra (ZMod p) Q) :
 r • x = singleOneRingHom r * x :=
 induction_linear x (by simp) (fun _ _ a b=>by rw[smul_add,mul_add,a,b]) fun _ _=>by simp
private theorem s4_R (p n) [Fact p.Prime] (A : Type) [Group A] [Finite A] :
 Finite (MonoidAlgebra (ZMod p) A ⧸ finiteAugSubmodule p A n) :=
 have:Finite (MonoidAlgebra (ZMod p) A) := .of_equiv _
  (Finsupp.equivFunOnFinite.symm.trans MonoidAlgebra.coeffAddEquiv.symm.toEquiv)
 Quot.finite _
private theorem s4_u {p} (i : p.Prime) {A B : Type} [Group A] [Group B] [Finite A]
 (f : A →* B) (hφ : Surjective f) {m n : ℕ} (j : m ≤ n) :
 finiteAugCodim p B m ≤ finiteAugCodim p A n :=by
 have:Fact p.Prime:=⟨i⟩;have:=s4_R p n A;let c:=mapDomainAlgHom (ZMod p) (ZMod p) f
 exact Cardinal.toNat_le_toNat (LinearMap.rank_le_of_surjective (mapQ _ _ c.toLinearMap
  (fun z h=>Ideal.pow_le_pow_right j<|Nat.rec (motive:=fun k=>∀ z∈finiteAugIdeal p A^k,c
    z∈finiteAugIdeal p B^k)
   (by simp[Submodule.pow_zero,Ideal.one_eq_top]) (fun _ g _ h=>by
    rw[Submodule.pow_succ]at h ⊢;exact Submodule.mul_induction_on h (fun u a v b=>
     map_mul c u v▸mul_mem_mul (g u a) ((show finiteAugmentation p B (c v)=finiteAugmentation p A v
      from induction_linear v (by simp) (fun _ _ x y=>by simp[x,y]) fun _ _=>by
      simp[c,finiteAugmentation]).trans b))
     fun a b x y=>map_add c a b▸add_mem x y) n z h))
  (Quotient.ind fun y=>induction_linear y ⟨0,rfl⟩
   (fun _ _ ⟨a,e⟩ ⟨b,d⟩=>⟨a+b,by rw[map_add,e,d];rfl⟩) fun q r=>
    let⟨x,e⟩:=hφ q;⟨Submodule.Quotient.mk (.single x r),congrArg Submodule.Quotient.mk (by
     simp[c,e])⟩))
  ((rank_le_card _ _).trans_lt (Cardinal.lt_aleph0_of_finite _))
private theorem s4_B {p m} {U} [Group U] (F : ℕ → Subgroup U) (e : F 1 = ⊤)
 (b : ∀ k, 1 ≤ k → F (k + 1) ≤ F k) (d : ∀ k, 1 ≤ k → (F (k + 1)).relIndex (F k) = p ^ m) :
 (∀ i j, 1 ≤ i → i ≤ j → F j ≤ F i) ∧ ∀ k, 1 ≤ k → (F k).index = p ^ (m * (k - 1)) :=
 ⟨fun _ _ i h=>Nat.le_induction le_rfl (fun c h a=>(b c (i.trans h)).trans a) _ h,
  fun _ h=>Nat.le_induction (by simp[e]) (fun c h i=>by
   rw[Nat.add_sub_cancel,←relIndex_mul_index (b c h),d c h,i,←pow_add,
    show m+m*(c-1)=m*c by cases c<;>[omega;simp[mul_add,add_comm]]]) _ h⟩
private theorem s4_F {G} [Group G] [TopologicalSpace G] (a : IsTopologicalGroup G)
 {A B : Subgroup G} (h : A ≤ B) (b : IsOpen (A : Set G)) : IsOpen (B : Set G) :=by
 have:=a;exact isOpen_iff_mem_nhds.2 fun g m=>mem_of_superset
  ((b.preimage (continuous_const_mul g⁻¹)).mem_nhds (by simp))
  fun _ y=>by simpa[mul_inv_cancel_left]using mul_mem m (h y)
private theorem s4_M {G} [Group G] [TopologicalSpace G] (a : IsTopologicalGroup G)
 {H : Subgroup G} (b : IsOpen (H : Set G)) : IsClosed (H : Set G) :=by
 have:=a;exact isOpen_compl_iff.1<|isOpen_iff_mem_nhds.2 fun g m=>mem_of_superset
  ((b.preimage (continuous_const_mul g⁻¹)).mem_nhds (by simp))
  fun _ y c=>m (by simpa using mul_mem c (inv_mem y))
private theorem s4_Z {G} [Group G] (x y a b : G) :
 let c (u v : G) :=u*v*u⁻¹*v⁻¹
 (c x y)⁻¹*c a b=y*x*c y⁻¹ (x⁻¹*a)*(y*x)⁻¹*(y*c a (y⁻¹*b)*y⁻¹):=by group
private theorem s4_N {U} [Group U] [TopologicalSpace U] (E : IsTopologicalGroup U)
 (F : ℕ → Subgroup U) (O : F 1 = ⊤) (I : ∀ k, 1 ≤ k → (F k).Normal ∧ IsOpen (F k : Set U))
 (n : ∀ i j, 1 ≤ i → i ≤ j → F j ≤ F i) (A : ∀ i j, 1 ≤ i → 1 ≤ j → ⁅F i, F j⁆ ≤ F (i + j))
 (K : ∀ V, IsOpen V → (1 : U) ∈ V → ∃ k, 1 ≤ k ∧ (F k : Set U) ⊆ V)
 {s : ℕ} (G : ∀ k, 1 ≤ k → F (k + s) ≤ ⁅F 1, F k⁆) (S : Finset U)
 (M : ∀ u, ∃ h ∈ Subgroup.closure (S : Set U), h⁻¹ * u ∈ F (s + 1)) :
 _root_.closure ((Subgroup.closure (S : Set U) : Subgroup U) : Set U) = Set.univ :=by
 have:=E;let H:=Subgroup.closure (S:Set U)
 have J:∀ k,1≤k→∀ u,∃ h∈H,h⁻¹*u∈F k:=Nat.rec (by simp) fun k e _ u=>
  (le_or_gt k s).elim (fun h=>let⟨g,m,f⟩:=M u;⟨g,m,n _ _ k.succ_pos (Nat.succ_le_succ h) f⟩) fun
    h=>by
   have c:1≤k:=by omega
   let r:=k-s;have l:1≤r:=Nat.sub_pos_of_lt h;obtain⟨g,P,gm⟩:=e c u;have N:=(I _ k.succ_pos).1
   obtain⟨d,Q,hd⟩:=closure_induction (p:=fun z _=>∃ d∈H,d⁻¹*z∈F (k+1)) (by
     rintro _ ⟨a,-,b,bF,rfl⟩;obtain⟨x,t,D⟩:=e c a;obtain⟨y,o,w⟩:=e c b
     have B:y∈F r:=by
      simpa[mul_inv_rev,mul_inv_cancel_left]using mul_mem bF (inv_mem (n r k l (Nat.sub_le k s) w))
     refine⟨x*y*x⁻¹*y⁻¹,mul_mem (mul_mem (mul_mem t o) (inv_mem t)) (inv_mem o),?_⟩
     rw[commutatorElement_def,s4_Z]
     exact mul_mem (N.conj_mem _ (n _ _ k.succ_pos (by omega) (A r k l c (commutator_mem_commutator
       (inv_mem B) D))) _)
      (N.conj_mem _ (show _∈F (k+1)by
       rw[add_comm];exact A 1 k le_rfl c (commutator_mem_commutator (by rw[O];trivial) w)) y))
    ⟨1,one_mem _,by simp⟩
    (fun a b _ _ ⟨x,u,p⟩ ⟨y,v,q⟩=>⟨x*y,mul_mem u v,by
     simpa[mul_assoc]using mul_mem (N.conj_mem' _ p y) q⟩)
    (fun a _ ⟨x,u,p⟩=>⟨x⁻¹,inv_mem u,by simpa[mul_assoc]using N.conj_mem _ (inv_mem p) a⟩)
    ((Subgroup.commutator_def _ _).le (G r l (by rwa[Nat.sub_add_cancel h.le])))
   exact⟨g*d,mul_mem P Q,by rwa[mul_inv_rev,mul_assoc]⟩
 exact Set.eq_univ_iff_forall.2 fun u=>mem_closure_iff.2 fun W L hu=>
  let⟨k,hk,f⟩:=K _ (L.preimage (continuous_const_mul u)) (by simpa)
  let⟨h,m,g⟩:=J k hk u;⟨h,by simpa using f (inv_mem g),m⟩
private theorem s4_K {p m} (o : p.Prime) (hm : 1 ≤ m) {U : Type} [Group U]
 [TopologicalSpace U] (hU : IsProPGroup p U) (F : ℕ → Subgroup U) (h1 : F 1 = ⊤)
 (S : ∀ k, 1 ≤ k → (F k).Normal ∧ IsOpen (F k : Set U)) (ha : ∀ k, 1 ≤ k → F (k + 1) ≤ F k)
 (hr : ∀ k, 1 ≤ k → (F (k + 1)).relIndex (F k) = p ^ m)
 (hc : ∀ i j, 1 ≤ i → 1 ≤ j → ⁅F i, F j⁆ ≤ F (i + j))
 (hpw : ∀ i, 1 ≤ i → ∀ g ∈ F i, g ^ p ∈ F (p * i))
 (hb : ∀ V, IsOpen V → (1 : U) ∈ V → ∃ k, 1 ≤ k ∧ (F k : Set U) ⊆ V)
 {s : ℕ} (hsh : ∀ k, 1 ≤ k → F (k + s) ≤ ⁅F 1, F k⁆) :
 IsTopFG U ∧ ∃ I c₂ : ℝ, 0 < I ∧ 0 < c₂ ∧ ∃ N₀ : ℕ, ∀ n, N₀ ≤ n →
  ENNReal.ofReal (exp (I * √n)) ≤ augCodim p U n ∧
  augCodim p U n ≤ ENNReal.ofReal (exp (c₂ * √n)) :=by
 classical
 obtain⟨hl,hi⟩:=s4_B F h1 ha hr
 have hq:∀ k,1≤k→Nat.card (U⧸F k)=p^(m*(k-1)):=fun k h =>(index_eq_card _).symm.trans (hi k h)
 have qf:∀ k,1≤k→Finite (U⧸F k):=fun k h=>
  Nat.finite_of_card_ne_zero (hq k h▸pow_ne_zero _ o.ne_zero)
 have K:IsTopFG U:=by
  have:=(S _ s.succ_pos).1;have:=qf _ s.succ_pos;let _:=Fintype.ofFinite (U⧸F (s+1))
  choose r er using mk_surjective (s:=F (s+1))
  exact⟨univ.image r,s4_N hU.2.1 F h1 S hl hc hb hsh _ fun u =>⟨r (mk u),subset_closure
   (mem_image_of_mem _ (mem_univ _)),QuotientGroup.eq.1 (er _)⟩⟩
 have:=Real.log_pos (Nat.one_lt_cast.2 o.one_lt);let A:=(p-1)*m
 have J:0<A:=Nat.mul_pos (Nat.sub_pos_of_lt o.one_lt) hm;let I:ℝ:=m*log p/(3*A)
 refine⟨K,I,1+2*p*↑(m*s),by positivity,by positivity,4*A+1,fun n hN=>?_⟩
 rw[augCodim_eq_iSup_of_isTopFG hU K n];refine⟨?_,iSup_le fun N=>?_⟩
 · let L:=Nat.sqrt ((n-1)/A);have:2≤L:=Nat.le_sqrt.2 ((Nat.le_div_iff_mul_le J).2 (by omega))
   have aL:A*L^2≤n-1:=by
    simpa[sq,mul_comm A]using(Nat.mul_le_mul_right A (Nat.sqrt_le _)).trans (Nat.div_mul_le_self _
     _)
   have nL:(n:ℝ)≤(3*A*L:ℝ)^2:=by
    have:(n-1)/A<(L+1)^2:=by simpa[sq]using Nat.lt_succ_sqrt ((n-1)/A)
    have K:n≤A*((n-1)/A+1):=by
     have:=Nat.div_add_mod (n-1) A;have:=Nat.mod_lt (n-1) J;rw[Nat.mul_add_one];omega
    exact_mod_cast K.trans ((Nat.mul_le_mul_left A (by nlinarith:_≤9*A*L^2)).trans_eq (by ring))
   have:=(S _ L.succ_pos).1;have:=qf _ L.succ_pos
   have hQ:=IsPGroup.of_card (hq _ L.succ_pos);let O:=mk' (F (L+1));set Q:=U⧸F (L+1)
   have hℓ:loewyLength p Q≤1+A*L^2:=by
    have:=o.two_le;let G:=fun k=>(F k).map O;let u:Q→MonoidAlgebra (ZMod p) Q:=fun g=>s4_a g-1
    let P:=fun(H:ℕ→Submodule (ZMod p) _) k g=>∀ d,∀ z∈H d,u g*z∈H (k+d)
    let W:=fun H M k=>(∀{a b},a≤b→H b≤H a)∧(1:MonoidAlgebra (ZMod p) Q)∈H 0 ∧
     (∀ d,(p-1)*L*M<d→H d=⊥)∧∀ j,k≤j→∀ g∈G j,P H j g
    have zP:∀{H j g},L<j→ g∈G j→P H j g:=by
     rintro _ j _ l ⟨x,xF,rfl⟩ _ _ _
     simp[u,show O x=1 from(eq_one_iff x).2 (hl _ _ L.succ_pos l xF)]
    obtain⟨H,-,f0,fB,act⟩:=Nat.rec (motive:=fun n=>n≤L→∃ H,W H (n*m) (L+1-n))
     (fun _=>⟨fun d=>if d=0 then span (ZMod p) {1}else ⊥,
      fun{_ b} h=>by dsimp only;rcases eq_or_ne b 0 with rfl|q<;>[simp[Nat.le_zero.1 h];simp[q]],
      subset_span rfl,fun _ h=>if_neg (by omega),fun _ h _=>zP (by simpa using h)⟩)
     (fun n ih S=>by
      obtain⟨J,Z⟩:=ih (Nat.le_of_succ_le S);set k:=L-n;have k1:1≤k:=by omega
      obtain⟨C,H,cB,T,⟨K,f0,fB,aj⟩,pC⟩:=Nat.rec
       (motive:=fun t=>t≤m→∃ C H,C≤G k∧C.relIndex (G k)∣p^(m-t)∧W H (n*m+t) (k+1)∧∀ g∈C,P H k g)
       (fun _=>⟨G (k+1),J,Subgroup.map_mono (ha k k1),by
        have e:=relIndex_comap (G (k+1)) O (F k)
        rw[Subgroup.comap_map_eq_self ((ker_mk' _).trans_le (hl _ _ k.succ_pos (by omega)))]at e
        rw[←e,hr k k1,Nat.sub_zero],
        ⟨Z.1,Z.2.1,Z.2.2.1,fun j h=>Z.2.2.2 j (by omega)⟩,
        fun g gG d z W=>Z.1 (by omega) (Z.2.2.2 _ (by omega) g gG d z W)⟩)
       (fun t Y J=>by
        obtain⟨C,H,cB,T,⟨K,f0,fB,aj⟩,pC⟩:=Y (Nat.le_of_succ_le J)
        by_cases eq:C=G k;· exact⟨C,H,cB,by simp[eq],⟨K,f0,fun d h=>fB d (by nlinarith),aj⟩,pC⟩
        obtain⟨x,xB,Z⟩:∃ x∈G k,x∉C:=by_contra fun h=>by push Not at h;exact eq (cB.antisymm h)
        let C':=Subgroup.closure (insert x (C:Set Q))
        have cB':C'≤G k:=(closure_le _).2 (Set.insert_subset xB cB)
        have Y:=C.relIndex_mul_relIndex C' (G k) (fun _ m=>subset_closure (.inr m)) cB'
        obtain⟨a,-,J⟩:=(Nat.dvd_prime_pow o).1 (dvd_trans ⟨_,Y.symm⟩ T)
        obtain⟨b,-,eb⟩:=(Nat.dvd_prime_pow o).1 (dvd_of_mul_left_dvd (Y.symm▸T))
        have:0<a:=Nat.pos_of_ne_zero fun z=>Z (relIndex_eq_one.1 (J.trans (by simp[z]))
         (subset_closure (Set.mem_insert _ _)))
        have:a+b≤m-t:=(Nat.pow_le_pow_iff_right o.one_lt).1 (Nat.le_of_dvd (pow_pos o.pos _)
         (pow_add p a b▸J▸eb▸Y▸T))
        have gc:∀{j y},1≤j→y∈G j→y*x*y⁻¹*x⁻¹∈G (j+k):=fun j1 Z=>
         Subgroup.map_mono (hc _ k j1 k1) ((map_commutator _ _ O).symm▸commutator_mem_commutator Z
          xB)
        let E:=fun d=>⨆ r∈range p,(H (d-r*k)).map (LinearMap.mulLeft (ZMod p) (u x^r))
        have J:∀{c e},c≤e→E e≤E c:=fun h=>iSup₂_mono fun _ _=>map_mono (K (Nat.sub_le_sub_right h
         _))
        have fI:∀ r d z,r<p→z∈H (d-r*k)→u x^r*z∈E d:=fun r d z hr Z=>
         le_def.1 (le_iSup₂ (f:=fun r (_:r∈range p)=>(H (d-r*k)).map (LinearMap.mulLeft (ZMod p) (u
          x^r))) r (mem_range.2 hr)) ⟨z,Z,rfl⟩
        have px:P E k x:=fun d=>le_def.1<|show E d≤(E (k+d)).comap (LinearMap.mulLeft (ZMod
          p) (u x))from
         iSup₂_le fun r Z=>Submodule.map_le_iff_le_comap.2 fun w hw=>show u x*(u x^r*w)∈_ by
          rw[←mul_assoc,←_root_.pow_succ']
          rcases lt_or_eq_of_le (Nat.succ_le_of_lt (mem_range.1 Z))with lt|ep
          · exact fI (r+1) (k+d) w lt (K (by rw[Nat.add_one_mul];omega) hw)
          · have up:=s4_p o singleOneRingHom (.one_right (u x))
            rw[sub_add_cancel,one_pow,←map_pow]at up;rw[show r+1=p from ep,eq_sub_of_add_eq up.symm]
            have pk:p*k=k+r*k:=by rw[←ep,Nat.succ_mul,add_comm]
            change u (x^p)*w∈_;simpa using fI 0 (k+d) _ o.pos (K (by omega)
             (aj _ (by nlinarith) _ (let⟨w,m,e⟩:=xB;⟨w^p,hpw k k1 w m,e▸map_pow O w p⟩) _ w hw))
        have pT:∀{j g},P H j g→P E (j+k) (g*x*g⁻¹*x⁻¹)→P E j g:=fun{j g} pg pc d=>
         le_def.1<|show E d≤(E (j+d)).comap (LinearMap.mulLeft (ZMod p) (u g))from
          iSup₂_le fun r Z=>Submodule.map_le_iff_le_comap.2<|
           Nat.rec (motive:=fun r=>r<p→∀ d,∀ w∈H (d-r*k),u g*(u x^r*w)∈E (j+d))
            (fun _ d w hw=>by simpa using fI 0 (j+d) _ o.pos (by simpa using pg d w (by
             simpa using hw)))
            (fun r ir lt d w hw=>by
             have rl:=Nat.lt_of_succ_lt lt;set e:=d-k;set v:=u x^r*w
             have hw':w∈H (e-r*k):=by rwa[Nat.sub_sub,add_comm,←Nat.succ_mul]
             have mg:=ir rl e w hw'
             have ms:∀{y},y∈E e→s4_a x*y∈E e:=fun m=>by
              simpa[u,sub_mul]using add_mem (J (by omega) (px e _ m)) m
             have sg:s4_a g*v∈E e:=by
              simpa[u,sub_mul]using add_mem (J (by omega) mg) (fI r e w rl hw')
             rw[_root_.pow_succ',mul_assoc,show u g*(u x*v)=u x*(u g*v)+u (g*x*g⁻¹*x⁻¹)*(s4_a
               x*(s4_a g*v))by
              simp only[u,sub_mul,mul_sub,one_mul,←mul_assoc,←map_mul,show g*x*g⁻¹*x⁻¹*x*g=g*x by
               group];abel]
             exact add_mem (J (by omega) (px _ _ mg)) (J (by omega) (pc e _ (ms sg))))
            r (mem_range.1 Z) d
        have aj':∀ j,k+1≤j→∀ g∈G j,P E j g:=fun j hj=>
         Nat.rec (motive:=fun q=>∀ j,k+1≤j→L+1-j≤q→∀ g∈G j,P E j g) (fun a _ h _=>zP (j:=a)
          (Nat.lt_of_succ_le (Nat.le_of_sub_eq_zero (Nat.le_zero.1 h)))) (fun _ iq j hj _ g gG=>if
          h:j≤L then pT (aj j hj g gG) (iq _ (by omega) (by omega) _ (gc (by omega) gG))else zP
          (j:=j) (by omega) gG) (L+1-j) j hj le_rfl
        have pm:∀{a b},P E k a→P E k b→P E k (a*b):=fun{a b} pa pb d z W=>by
         rw[show u (a*b)*z=u a*z+u b*z+u a*(u b*z)by
          simp only[u,map_mul,mul_sub,sub_mul,one_mul,mul_assoc];abel]
         exact add_mem (add_mem (pa d z W) (pb d z W)) (J (by omega) (pa _ _ (pb d z W)))
        exact⟨C',E,cB',eb▸pow_dvd_pow p (by omega),⟨@J,by
          simpa using fI 0 0 1 o.pos (by simpa using f0),fun d hd=>le_bot_iff.1<|iSup₂_le fun r
           Z=>by
          have:=Nat.mul_le_mul (Nat.le_pred_of_lt (mem_range.1 Z)) (show k≤L by omega)
          rw[fB _ (by rw[Nat.add_succ,Nat.mul_succ]at hd;change r*k≤(p-1)*L at this;omega)]
          simp,aj'⟩,
         fun g Z=>closure_induction (fun y h=>(Set.mem_insert_iff.1 h).elim (·▸px) fun m=>
          pT (pC y m) (aj' _ (by omega) _ (gc k1 (cB m))))
          (fun _ _ _=>by simp[u]) (fun _ _ _ _=>pm)
          (fun y _ J=>eq_inv_of_mul_eq_one_right (a:=y) (b:=y^(Nat.card Q-1))
           (by rw[←_root_.pow_succ',Nat.sub_add_cancel Nat.card_pos,pow_card_eq_one'])▸
           Nat.rec (motive:=fun c=>P E k (y^c)) (fun _ _ _=>by simp[u]) (fun _ i=>(pow_succ y
            _).symm▸pm i J) _) Z⟩) m le_rfl
      exact⟨H,K,f0,by
       simpa[Nat.succ_mul]using fB,fun j hj=>(eq_or_lt_of_le (show k≤j by omega)).elim
       (fun e=>e▸cB.antisymm (relIndex_eq_one.1 (Nat.dvd_one.1 (by simpa using T)))▸pC) (aj j)⟩) L
        le_rfl
    have J:∀ y∈finiteAugIdeal p Q,∀ d,∀ z∈H d,y*z∈H (1+d):=fun y (K:_=0) d z W=>by
     simpa[K]using show(y-singleOneRingHom (finiteAugmentation p Q y))*z∈H (1+d)from
      induction_linear y (by simp) (fun _ _ a b=>by
        simpa[add_sub_add_comm,add_mul]using add_mem a b)
       fun q r=>by
         obtain⟨w,rfl⟩:=mk_surjective q
         simpa[O,u,finiteAugmentation,s4_a,smul_sub,s4_r r 1,←smul_mul_assoc]using
        smul_mem _ r (act 1 (by omega) _ ⟨w,h1.symm▸trivial,rfl⟩ d z W)
    set D:=A*L^2+1
    have iD:∀ n,1≤n→∀ d,∀ z∈H d,∀ y∈finiteAugIdeal p Q^n,y*z∈H (n+d):=
     Nat.le_induction (fun d z h y m=>J y (by rwa[Submodule.pow_one]at m) d z h)
      fun n _ ih d z h _ m=>by
       rw[Submodule.pow_succ]at m
       exact Submodule.mul_induction_on m
        (fun a v b w=>by rw[mul_assoc,add_assoc];exact ih _ _ (J b w d z h) a v)
        fun a b u v=>by rw[add_mul];exact add_mem u v
    exact add_comm _ 1▸(loewyLength_spec o Q hQ).2.2.2.1 D (Nat.succ_pos _) (eq_bot_iff.2 fun y m=>
     (Submodule.mem_bot (ZMod p)).1 (fB D (by dsimp[D,A];nlinarith)▸by
      simpa using iD D (Nat.succ_pos _) 0 1 f0 y m))
   refine(ofReal_le_ofReal ((exp_le_exp.2 ((mul_le_mul_of_nonneg_left
    ((sqrt_le_sqrt nL).trans_eq (sqrt_sq (by positivity))) (by positivity)).trans_eq
    (by simp only[I,Nat.cast_pow,log_pow];push_cast;field_simp))).trans_eq
    (exp_log (Nat.cast_pos.2 (pow_pos o.pos (m*L)))))).trans ?_
   rw[ofReal_natCast,←show finiteAugCodim p Q n=p^(m*L)by
    simpa[Q,hq _ L.succ_pos]using(loewyLength_spec o _ hQ).2.2.2.2 n (hℓ.trans (by omega))]
   exact le_iSup (fun N:OpenNormalSubgroup U=>(finiteAugCodim p (U⧸N.1) n:ENNReal)) ⟨_,S _
    L.succ_pos⟩
 · obtain⟨k,J,Z⟩:=hb N.1 N.2.2 N.1.one_mem;have:=(S k J).1;have:=qf k J
   have hQ:=IsPGroup.of_card (hq k J);let O:=mk' (F k)
   have K:∀ t,(F (s*t+1)).map O≤finiteZassenhaus p (U⧸F k) (t+1):=Nat.rec
    (fun q _=>show s4_a q-1∈finiteAugIdeal p (U⧸F k)^1 by rw[Submodule.pow_one];exact s4_k q) fun t
      i=>(by ring:s*(t+1)+1=s*t+1+s)▸
     (Subgroup.map_mono (hsh _ Nat.succ_pos')).trans ((map_commutator _ _ _).trans_le
      (commutator_le.2 (by
       rintro _ ⟨a,-,rfl⟩ _ b;exact s4_E (finiteAugmentation p (U⧸F k)) s4_a (s4_k (O a)) (i b))))
   rw[←ofReal_natCast]
   refine ofReal_le_ofReal ((Nat.cast_le.2 (s4_u o (QuotientGroup.map _ N.1 (.id U) Z) (Quotient.ind
    (⟨mk ·,rfl⟩)) le_rfl)).trans ?_)
   set Q:=U⧸F k;set B:=m*s;have S:1≤n:=by omega
   have zB:∀ r,1≤r→Nat.log p (finiteZassenhaus p Q (r+1)).index≤B*r:=fun r _=>by
    rcases le_or_gt k (s*r+1)with _|h
    · exact(Nat.log_mono_right (Nat.le_of_dvd (pow_pos o.pos _)
       (hq k J▸index_dvd_card _))).trans (by
        rw[Nat.log_pow o.one_lt,mul_assoc];exact Nat.mul_le_mul_left m (by omega))
    · have e:((F (s*r+1)).map O).index=p^(B*r):=by
       rw[←index_comap_of_surjective _ (mk'_surjective _),Subgroup.comap_map_eq_self ((ker_mk'
        _).trans_le (hl _ _ Nat.succ_pos' h.le)),hi _ Nat.succ_pos',Nat.succ_sub_one,←mul_assoc]
      exact(Nat.log_mono_right (Nat.le_of_dvd (e▸pow_pos o.pos _)
       ⟨_,(relIndex_mul_index (K r)).symm.trans (mul_comm _ _)⟩)).trans (by
        rw[e,Nat.log_pow o.one_lt])
   have:Fact p.Prime:=⟨o⟩;set Q:=U⧸F k;set B:=m*s;let D:=finiteZassenhaus p Q
   set L:=loewyLength p Q;set w:=√n;let a:=fun k=>Nat.log p ((D (k+2)).relIndex (D (k+1)))
   have W:∀ m,∑ k∈range m,(a k:ℝ)≤m*B:=fun m=>by
    rcases m.eq_zero_or_pos with rfl|hm;· simp
    exact_mod_cast(Nat.rec (motive:=fun m=>∑ k∈range m,a k=Nat.log p (D (m+1)).index) (by
      simp[D,Nat.log_one_right,show finiteZassenhaus p Q 1=⊤ from top_unique fun q _=>show s4_a
      q-1∈finiteAugIdeal p Q^1 by rw[Submodule.pow_one];exact s4_k q]) (fun r i=>by
     obtain⟨_,K⟩:=IsPGroup.iff_card.1 hQ
     have Y:=relIndex_mul_index (show D (r+2)≤D (r+1)from fun _ h=>Ideal.pow_le_pow_right
      (r+1).le_succ h)
     have T:=Y.symm▸K▸index_dvd_card (D (r+2))
     obtain⟨v,-,J⟩:=(Nat.dvd_prime_pow o).1 (dvd_of_mul_right_dvd T)
     obtain⟨u,-,K⟩:=(Nat.dvd_prime_pow o).1 (dvd_of_mul_left_dvd T)
     rw[sum_range_succ,i,show a r=v by
      simp[a,J,Nat.log_pow o.one_lt],←Y,J,K,←pow_add,
      Nat.log_pow o.one_lt,Nat.log_pow o.one_lt,add_comm]) m).trans_le (mul_comm B m▸zB m hm)
   have Z:(0:ℝ)<n:=by positivity
   have s1:1≤w:=sqrt_one▸sqrt_le_sqrt (Nat.one_le_cast.2 (by omega))
   set t:=exp (-(1/w));have K:0≤t:=exp_nonneg _
   have J:t≤1:=exp_le_one_iff.2 (by linarith [show 0≤1/w by positivity])
   have T:∀(f:ℕ→ℝ) m,∑ k∈range m,f k*t^k=(∑ j∈range m,f j)*t^m +
    (1-t)*∑ k∈range m,(∑ j∈range (k+1),f j)*t^k:=fun f=>
    Nat.rec (by simp) fun _ i=>by simp only[sum_range_succ,i,mul_add,pow_succ];ring
   have hs:∑ k∈Ico 1 L,(Nat.log p ((D (k+1)).relIndex (D k)):ℝ)*t^k≤B*(2*w):=by
    have h1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_one_le_exp (1/w)) K) (by
     positivity:0≤w)
    rw[mul_assoc,show(1/w+1)*w=1+w by field_simp,←exp_add,neg_add_cancel,exp_zero,one_mul]at h1
    set m:=L-1
    rw[show ∑ k∈Ico 1 L,(Nat.log p ((D (k+1)).relIndex (D k)):ℝ)*t^k=t*∑ k∈range m,a k*t^k by
     rw[sum_Ico_eq_sum_range,mul_sum];exact sum_congr rfl fun k _=>by
      dsimp[a];simp only[add_comm 1 k,_root_.pow_succ'];ring]
    have Y:∑ k∈range m,(a k:ℝ)*t^k≤B*∑ k∈range m,t^k:=by
     have e:=T (fun _=>(B:ℝ)) m;simp only[sum_const,card_range,nsmul_eq_mul,←mul_sum]at e
     rw[T _ m,e]
     exact add_le_add (mul_le_mul_of_nonneg_right (W m) (pow_nonneg K m))
      (mul_le_mul_of_nonneg_left (sum_le_sum fun k _=>mul_le_mul_of_nonneg_right (by
       simpa using W (k+1)) (pow_nonneg K k)) (sub_nonneg.2 J))
    have gs:t*∑ k∈range m,t^k≤2*w:=by
     nlinarith [geom_sum_mul_neg t m,pow_nonneg K m,sum_nonneg fun k (_:k∈range m)=>pow_nonneg K k]
    exact(mul_le_mul_of_nonneg_left Y K).trans (by
     rw[←mul_left_comm];exact mul_le_mul_of_nonneg_left gs B.cast_nonneg)
   have T:∀ k,0≤∑ r∈range p,t^(r*k):=fun _=>sum_nonneg fun _ _=>pow_nonneg K _
   have Y:∏ k∈Ico 1 L,(∑ r∈range p,t^(r*k))^Nat.log p ((D (k+1)).relIndex (D k))≤exp (2*p*B*w):=
    ((prod_le_prod (fun k _=>pow_nonneg (T k) _) fun k _=>(pow_le_pow_left₀ (T k) (by
      conv_lhs=>rw[←Nat.sub_add_cancel o.pos,sum_range_succ']
      have:=sum_le_card_nsmul (range (p-1)) (fun r=>t^((r+1)*k)) (t^k) fun r _
       =>pow_le_pow_of_le_one K J (Nat.le_mul_of_pos_left k r.succ_pos)
      simp only[zero_mul,pow_zero,card_range,nsmul_eq_mul,Nat.cast_sub o.pos,Nat.cast_one]at this ⊢
      nlinarith [pow_nonneg K k,add_one_le_exp ((p:ℝ)*t^k)]) _).trans_eq
     (exp_nat_mul ((p:ℝ)*t^k) _).symm).trans_eq (exp_sum _ _).symm).trans<|exp_le_exp.2<|by
      simpa only[mul_left_comm (_:ℝ) (p:ℝ),←mul_sum,mul_assoc]using(mul_le_mul_of_nonneg_left hs
       p.cast_nonneg).trans_eq (by ring)
   let c:=finiteAugCodim p Q;have st:=(loewyLength_spec o Q hQ).2.2.2.2;let M:=min n L
   have T:(c n:ℝ)*t^n≤∑ j∈range L,((c (j+1)-c j:ℕ):ℝ)*t^j:=by
    rw[show c n=c M from(le_total n L).elim (fun h=>by simp[M,min_eq_left h]) fun h=>by
     simp[c,M,min_eq_right h,st n h,st L le_rfl],
     Nat.rec (motive:=fun k=>(c k:ℝ)=∑ j∈range k,((c (j+1)-c j:ℕ):ℝ)) (by
       have:Subsingleton (_⧸finiteAugSubmodule p Q 0):=Submodule.Quotient.subsingleton_iff.2
        (by simp[finiteAugSubmodule,Submodule.pow_zero,Ideal.one_eq_top])
       simp[c,finiteAugCodim,Module.finrank,rank_eq_zero_of_not_faithfulSMul (R:=ZMod p)
        (M:=_⧸finiteAugSubmodule p Q 0) fun h=>one_ne_zero (h.eq_of_smul_eq_smul fun
         _=>Subsingleton.elim _ _)])
      (fun k i=>by rw[sum_range_succ,←i,Nat.cast_sub (s4_u o (.id _) surjective_id k.le_succ)];ring)
       M,sum_mul]
    exact(sum_le_sum fun j h=>mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one K J
     ((mem_range.1 h).le.trans (min_le_left _ _))) (by positivity)).trans
     (sum_le_sum_of_subset_of_nonneg (range_mono (min_le_right _ _)) fun _ _ _=>by positivity)
   have:=mul_le_mul_of_nonneg_right (T.trans ((finite_jennings_hilbert_identity o Q hQ t K).trans_le
    Y)) (exp_nonneg w)
   rwa[mul_assoc,←exp_nat_mul,←exp_add,show(n:ℝ)* -(1/w)+w=0 by
    field_simp;linarith [mul_self_sqrt Z.le],exp_zero,mul_one,←exp_add,
    show 2*(p:ℝ)*B*w+w=(1+2*p*B)*w by ring]at this
private theorem s4_G {p R} (g : p.Prime) {U : Type} [Group U] [TopologicalSpace U]
 (d : IsTopologicalGroup U) (c : U →* (Fin R → Multiplicative (ZMod p)))
 (k : IsOpen (c.ker : Set U)) (j : Surjective c) (S : Finset U)
 (l : _root_.closure ((Subgroup.closure (S : Set U) : Subgroup U) : Set U) = Set.univ) :
 R ≤ S.card :=by
 classical
 have:Fact p.Prime:=⟨g⟩;let f:U→Fin R→ZMod p:=fun u i=>toAdd (c u i)
 let T:=S.image f;let W:=span (ZMod p) (T:Set (Fin R→ZMod p))
 let K:Subgroup U:=⟨⟨⟨{u|f u∈W},fun{x y} a b=>show f _∈W from(show f x+f y=f (x*y)by
   ext;simp[f])▸add_mem a b⟩,
  show f 1∈W from(show 0=f 1 by ext;simp[f])▸W.zero_mem⟩,fun{x} a=>show f _∈W from(show -f x=f x⁻¹
   by ext;simp[f])▸neg_mem a⟩
 have m:=closure_minimal ((closure_le _).2 fun _ x=>subset_span (mem_image_of_mem f x))
  (s4_M d (s4_F (B:=K) d (fun u (h:c u=1)=>show f u∈W from(show 0=f u by ext;simp[f,h])▸W.zero_mem)
   k))
 have le:=Fintype.card_le_of_surjective (Fintype.linearCombination (ZMod p) ((↑):T→Fin R→ZMod p))
   fun v=>
  let⟨u,e⟩:=j (ofAdd∘v)
  LinearMap.mem_range.1<|by
   rw[Fintype.range_linearCombination,Subtype.range_coe];exact(show f u=v by
   ext i;exact congrArg toAdd (congrFun e i))▸m (l▸Set.mem_univ u)
 simp only[Fintype.card_fun,ZMod.card,Fintype.card_fin,Fintype.card_coe]at le
 exact((Nat.pow_le_pow_iff_right g.one_lt).1 le).trans card_image_le
private theorem s4_L {p} (g : p.Prime) {U : Type} [Group U] [TopologicalSpace U]
 (c : IsTopologicalGroup U) (a : U →* (ℕ → Multiplicative (ZMod p)))
 (j : ∀ r, IsOpen (((Pi.evalMonoidHom _ r).comp a).ker : Set U)) (d : Surjective a) :
 ¬ IsTopFG U :=fun⟨S,k⟩=>S.card.not_succ_le_self<|
 let b:(ℕ→Multiplicative (ZMod p)) →* (Fin (S.card+1)→Multiplicative (ZMod p)):=
  ⟨⟨fun f i=>f i.1,rfl⟩,fun _ _=>rfl⟩
 s4_G g c (b.comp a) ((Set.ext fun _=>⟨fun h=>Set.mem_iInter.2 (congrFun h),fun h=>funext fun
   i=>Set.mem_iInter.1 h i⟩:((b.comp a).ker:Set U)=_) ▸isOpen_iInter_of_finite fun i=>j i.1)
  (fun v=>let⟨u,e⟩:=d fun n=>if h:n<S.card+1 then v ⟨n,h⟩else 1
   ⟨u,funext fun i=>(congrFun e i.1).trans (dif_pos i.2)⟩) S k
private theorem s4_O {G} [Group G] [TopologicalSpace G] (o : IsTopologicalGroup G)
 (U : Subgroup G) [U.Normal] (B : IsOpen (U : Set G)) [U.FiniteIndex] :
 IsTopFG G ↔ IsTopFG U :=by
 classical
 have:=o;have:Finite (G⧸U):=finite_quotient_of_finiteIndex;let _:=Fintype.ofFinite (G⧸U)
 let r:G⧸U→G:=fun q=>if q=1 then 1 else(mk_surjective q).choose
 have e:∀ q,mk (r q)=q:=fun q=>by dsimp[r];split_ifs with h<;>simp[h,(mk_surjective q).choose_spec]
 refine⟨fun⟨S,D⟩=>?_,fun⟨T,hT⟩=>⟨T.image Subtype.val∪univ.image r,
  Set.eq_univ_iff_forall.2 fun g=>mem_closure_iff.2 fun W c A=>by
   obtain⟨y,j,k⟩:=mem_closure_iff.1
    (hT▸Set.mem_univ (⟨_,QuotientGroup.eq.1 (e (mk g))⟩:U)) (Subtype.val ⁻¹' ((r (mk g)* ·) ⁻¹' W))
    ((c.preimage (continuous_const_mul _)).preimage continuous_subtype_val) (by simpa using A)
   exact⟨_,j,mul_mem (subset_closure (mem_union_right _ (mem_image_of_mem r (mem_univ _))))
    (closure_induction (fun _ m=>subset_closure (mem_union_left _ (mem_image_of_mem _ m))) (one_mem
     _) (fun _ _ _ _=>mul_mem) (fun _ _=>inv_mem) k)⟩⟩⟩
 let b:G⧸U→G→U:=fun q s =>⟨r q*s*(r (q*mk' U s))⁻¹,(eq_one_iff _).1 (by simp[e])⟩
 let Y:=(univ ×ˢ S).image fun x=>b x.1 x.2
 refine⟨Y,Set.eq_univ_iff_forall.2 fun v=>mem_closure_iff.2 fun W c n=>?_⟩
 obtain⟨V,F,rfl⟩:=isOpen_induced_iff.1 c
 obtain⟨z,d,i⟩:=mem_closure_iff.1 (D▸Set.mem_univ v.1) _ (F.inter B) ⟨n,v.2⟩
 obtain⟨y,l,E⟩:=closure_induction
  (p:=fun w _=>∀ q,∃ y∈Subgroup.closure (Y:Set U),r q*w=y.1*r (q*mk' U w))
  (fun s m q=>⟨b q s,subset_closure (mem_image.2 ⟨(q,s),mem_product.2 ⟨mem_univ q,m⟩,rfl⟩),
   by simp[b,mul_assoc]⟩) (fun _=>⟨1,one_mem _,by simp⟩)
  (fun a _ _ _ f g q=>let⟨u,hu,eu⟩:=f q;let⟨w,hw,ew⟩:=g (q*mk' U a)
   ⟨u*w,mul_mem hu hw,by rw[←mul_assoc,eu,mul_assoc,ew,map_mul];simp[mul_assoc]⟩)
  (fun a _ f q=>let⟨u,hu,eu⟩:=f (q*mk' U a⁻¹)
   ⟨u⁻¹,inv_mem hu,by
    simpa[mul_assoc,←map_mul]using
    (congrArg (fun t=>u.1⁻¹*t*a⁻¹) eu).symm⟩) i 1
 exact⟨y,show y.1∈V from(by simpa[r,(eq_one_iff z).2 d.2]using E:z=y.1)▸d.1,l⟩
end Slice4
/-- Growth bounds for F_p[[T]]-analytic groups. -/
theorem fpT_analytic_dichotomy_and_stretched_exp {p m : ℕ} {G : Type}
    [Group G] [TopologicalSpace G] (hp : Nat.Prime p) (hm : 1 ≤ m)
    (hG : IsFpTAnalytic p m G) :
    ((IsTopFG G ∧ augGrowthRate p G = 1) ∨
      (¬ IsTopFG G ∧ (∀ n : ℕ, 2 ≤ n → augCodim p G n = ⊤) ∧ augGrowthRate p G = ⊤)) ∧
    (augGrowthRate p G = 1 ∨ augGrowthRate p G = ⊤) ∧
    ¬ (1 < augGrowthRate p G ∧ augGrowthRate p G < ⊤) ∧
    (IsTopFG G →
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ENNReal.ofReal (Real.exp (c₁ * Real.sqrt (n : ℝ))) ≤ augCodim p G n ∧
        augCodim p G n ≤ ENNReal.ofReal (Real.exp (c₂ * Real.sqrt (n : ℝ)))) ∧
      (∀ C D : ℕ, ∃ n : ℕ, 1 ≤ n ∧ ((C * n ^ D : ℕ) : ENNReal) < augCodim p G n)) := by
 let E:ℝ→ENNReal:=fun x=>.ofReal (Real.exp x)
 have S:∀{a b},a≤b→E a≤E b:=fun h=>ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)
 obtain⟨o,U,V,w,Q,F,A,l,z,j,u,Z,v,r⟩:=hG
 obtain⟨e,P⟩:=o.2.2.2.2.2 U V w;have W:0<U.index:=P.symm▸pow_pos hp.pos e
 have:=o.2.1;have:=V;have:U.FiniteIndex:=⟨W.ne'⟩;rcases r with⟨s,-,y⟩|⟨Y,e,y⟩
 · have B:=(open_normal_loewy_sandwich o U (s4_M o.2.1 w) ‹_›).2.2.1
   obtain⟨r,c₁,c₂,t,I,N₀,T⟩:=s4_K hp hm Q F A l z j u Z v y
   have R:=(s4_O o.2.1 U w).2 r;set f:=loewyLength p (G⧸U)
   have j:=(loewyLength_spec hp _ (.of_card P)).1;let d:=c₁/√(2*f);let g:=c₂+Real.log U.index+1
   have l:0<d:=div_pos t (Real.sqrt_pos.2 (by positivity))
   have r:0<g:=by have:=Real.log_natCast_nonneg U.index;positivity
   have v:∀ n,f*max N₀ 2≤n→E (d*√n)≤augCodim p G n ∧augCodim p G n≤E (g*√n):=fun n z=>by
    refine⟨?_,?_⟩
    · set q:=n/f;have O:max N₀ 2≤q:=(Nat.le_div_iff_mul_le j).2 (mul_comm f _▸z)
      have t:n≤2*f*q:=by
       have:=(le_max_right N₀ 2).trans O
       have:=(Nat.div_add_mod n f).symm.trans_lt (Nat.add_lt_add_left (Nat.mod_lt n j) (f*q))
       nlinarith
      have:=Real.sqrt_pos.2 (by positivity:(0:ℝ)<2*f)
      refine(S ((mul_le_mul_of_nonneg_left
       ((Real.sqrt_le_sqrt (by exact_mod_cast t:(n:ℝ)≤2*f*q)).trans_eq (Real.sqrt_mul (by
        positivity) _))
       l.le).trans_eq (by dsimp[d];field_simp))).trans
       (((T q ((le_max_left _ _).trans O)).1.trans (le_mul_of_one_le_left' (by exact_mod_cast
        W))).trans
       ((B q).2.1.trans ?_))
      simp only[augCodim_eq_iSup_of_isTopFG o R];refine iSup_mono fun N=>Nat.cast_le.2 ?_
      obtain⟨k,t⟩:=o.2.2.2.2.2 N.1 N.2.1 N.2.2
      have:Finite (G⧸N.1):=Nat.finite_of_card_ne_zero
       ((Subgroup.index_eq_card N.1).symm.trans t▸pow_ne_zero k hp.ne_zero)
      exact s4_u hp (.id _) Function.surjective_id (Nat.mul_div_le n f)
    · have:=(Nat.mul_le_mul j (le_max_right N₀ 2)).trans z
      have:1≤√n:=Real.sqrt_one▸Real.sqrt_le_sqrt (by exact_mod_cast show 1≤n by omega)
      refine(B n).1.trans ((mul_le_mul_right (T n (((le_max_left _ _).trans (Nat.le_mul_of_pos_left
       _ j)).trans z)).2 _).trans ?_)
      rw[←ENNReal.ofReal_natCast U.index,←Real.exp_log (by positivity:(0:ℝ)<U.index),←
       ENNReal.ofReal_mul (Real.exp_nonneg _),←Real.exp_add]
      exact S (by have:=Real.log_natCast_nonneg U.index;dsimp[g];nlinarith)
   let i:=f*max N₀ 2;have m0:0< i:=Nat.mul_pos j (by omega)
   have H:∀(c:ℝ) {n:ℕ},1≤n→E (c*√n)^(1/(n:ℝ))=E (c/√n):=fun c {n} h=>by
    have q:(0:ℝ)<n:=Nat.cast_pos.2 h;have:=Real.sqrt_pos.2 q
    rw[ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),Real.rpow_def_of_pos (Real.exp_pos
     _),Real.log_exp]
    congr 2;field_simp;rw[Real.sq_sqrt q.le]
   have L:∀ c,Filter.limsup (fun n:ℕ=>E (c/√n)) .atTop=1:=fun c =>(by
     simpa[E,Function.comp_def]using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp
     (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop))):Filter.Tendsto _ _ _).limsup_eq
   have gr:augGrowthRate p G=1:=le_antisymm
    ((Filter.limsup_le_limsup (Filter.eventually_atTop.2 ⟨i,fun n m =>(ENNReal.rpow_le_rpow (v n
     m).2 (by positivity)).trans_eq (H g (m0.trans_le m))⟩)).trans_eq (L g))
    ((L d).symm.trans_le (Filter.limsup_le_limsup (Filter.eventually_atTop.2 ⟨i,fun n m =>(H d
     (m0.trans_le m)).symm.trans_le (ENNReal.rpow_le_rpow (v n m).1 (by positivity))⟩)))
   refine⟨.inl ⟨R,gr⟩,.inl gr,fun h=>(gr▸h.1).false,fun _=>⟨⟨d,g,l,r,_,v⟩,fun C D=>?_⟩⟩
   let K:=2*(D+1);obtain⟨M,j⟩:=exists_nat_gt ((K.factorial:ℝ)*(C+1)/d^K)
   let n:=max i M;have J:(0:ℝ)<(n:ℝ)^D:=by have:=m0.trans_le (le_max_left i M);positivity
   have A:=(div_lt_iff₀ (pow_pos l K)).1 (j.trans_le (Nat.cast_le.2 (le_max_right i M)))
   refine⟨n,m0.trans_le (le_max_left _ _),ENNReal.ofReal_natCast (C*n^D)
    ▸((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).2 (lt_of_lt_of_le ?_
    (Real.pow_div_factorial_le_exp (d*√n) (by positivity) K))).trans_le (v n (le_max_left _ _)).1⟩
   rw[lt_div_iff₀ (by positivity),mul_pow,pow_mul (√n),Real.sq_sqrt n.cast_nonneg,_root_.pow_succ]
   push_cast
   linarith [mul_lt_mul_of_pos_right A J,mul_pos (Nat.cast_pos.2 K.factorial_pos:(0:ℝ)<_) J]
 · have u:=fun h=>s4_L hp Q.2.1 Y e y ((s4_O o.2.1 U w).1 h)
   have gr:=augGrowthRate_eq_top_of_not_isTopFG o u
   exact⟨.inr ⟨u,fun _=>augCodim_eq_top_of_not_isTopFG o u,gr⟩,.inr gr,fun h=>(gr▸h.2).false,
    (False.elim<|u ·)⟩
section Slice4
open Fin Finset Function Matrix Multiplicative Nat PowerSeries QuotientGroup Subgroup Submodule
 TopologicalSpace
private theorem s4_T {p m} (t : p.Prime) {G : Type} [Group G] (F : ℕ → Subgroup G)
 (h1 : F 1 = ⊤) (w : ∀ k, 1 ≤ k → (F k).Normal) (L : ∀ k, 1 ≤ k → F (k + 1) ≤ F k)
 (hr : ∀ k, 1 ≤ k → (F (k + 1)).relIndex (F k) = p ^ m)
 (Z : ∀ g, (∀ k, 1 ≤ k → g ∈ F k) → g = 1)
 (hc : ∀ u : ℕ → G, (∀ k, 1 ≤ k → (u k)⁻¹ * u (k + 1) ∈ F k) →∃ g, ∀ k, 1 ≤ k → (u k)⁻¹ * g ∈ F k)
  [tG : TopologicalSpace G]
 (I : tG = generateFrom { S | ∃ (k : ℕ) (g : G), 1 ≤ k ∧ S = (g * ·) '' (F k : Set G) }) :
 IsProPGroup p G ∧ (∀ k, 1 ≤ k → (F k).Normal ∧ IsOpen (F k : Set G)) ∧
  (∀ V, IsOpen V → (1 : G) ∈ V → ∃ k, 1 ≤ k ∧ (F k : Set G) ⊆ V) ∧
  ∀ k, 1 ≤ k → (F k).index = p ^ (m * (k - 1)) :=by
 obtain⟨J,A⟩:=s4_B F h1 L hr;let P:Set G→Prop:=fun W=>∀ x∈W,∃ k,1≤k∧∀ a∈F k,x*a∈W
 have s:∀(g:G) {k},1≤k→P ((g*·) '' (F k:Set G)):=fun _ {_} K=>by
  rintro _ ⟨b,hb,rfl⟩;exact⟨_,K,fun a m=>⟨b*a,mul_mem hb m,(mul_assoc _ _ _).symm⟩⟩
 have d:∀ U:Set G,IsOpen U↔P U:=fun U=>show tG.IsOpen U↔_ by
  rw[show tG=⟨P,fun _ _=>⟨1,le_rfl,fun _ _=>trivial⟩,
   fun _ _ f g x ⟨a,b⟩=>let⟨i,u,p⟩:=f x a;let⟨j,v,q⟩:=g x b
    ⟨max i j,u.trans (le_max_left _ _),fun y m =>⟨p y (J _ _ u (le_max_left _ _) m),q y (J _ _ v
     (le_max_right _ _) m)⟩⟩,
   fun _ f x ⟨W,m,a⟩=>let⟨k,u,p⟩:=f W m x a;⟨k,u,fun y b=>⟨W,m,p y b⟩⟩⟩from
   le_antisymm (fun W (B:P W)=>by
    rw[show W=⋃ x:W,(x.1*·) '' (F (B x.1 x.2).choose:Set G)from Set.ext fun y=>
     ⟨fun m=>Set.mem_iUnion.2 ⟨⟨y,m⟩,1,one_mem _,mul_one y⟩,
      fun m=>let⟨x,a,b,e⟩:=Set.mem_iUnion.1 m;e▸(B x.1 x.2).choose_spec.2 a b⟩,I]
    exact @isOpen_iUnion _ _ (.generateFrom _) _ fun x =>isOpen_generateFrom_of_mem ⟨_,x.1,(B x.1
     x.2).choose_spec.1,rfl⟩)
    (I▸le_generateFrom_iff_subset_isOpen.2 fun _ ⟨_,g,R,e⟩=>e▸s g R)];rfl
 have no:∀ k,1≤k→(F k).Normal∧IsOpen (F k:Set G):=fun k h=>⟨w k h,(d _).2 fun _ x=>⟨k,h,fun
  _=>mul_mem x⟩⟩
 have E:∀ V,IsOpen V→(1:G)∈V→∃ k,1≤k∧(F k:Set G)⊆V:=fun V h o=>
  let⟨k,u,f⟩:=(d V).1 h 1 o;⟨k,u,fun a m=>one_mul a▸f a m⟩
 have:∀ n:ℕ,(F (n+1)).Normal:=fun n=>w _ n.succ_pos
 let Q:=fun n:ℕ=>G⧸F (n+1);let _:∀ n,TopologicalSpace (Q n):=fun _=>⊥
 have:∀ n,DiscreteTopology (Q n):=fun _=>⟨rfl⟩
 have:∀ n,IsTopologicalGroup (Q n):=fun
  _=>{continuous_mul:=continuous_of_discreteTopology,continuous_inv:=continuous_of_discreteTopology}
 have:∀ n,Finite (Q n):=fun n=>finite_of_card_ne_zero
  ((index_eq_card _).symm.trans (A _ n.succ_pos)▸pow_ne_zero _ t.ne_zero)
 have D:∀ n q,IsOpen {z:∀ i,Q i|z n=q}:=fun n q=>(isOpen_discrete {q}).preimage (continuous_apply
  n)
 let l:G →* ∀ n,Q n:=MonoidHom.pi fun n=>mk' (F (n+1))
 have M:tG=TopologicalSpace.induced l inferInstance:=le_antisymm
  (continuous_pi fun n=>continuous_def.2 fun _ _=>(d _).2 fun x m=>⟨_,n.succ_pos,fun a y=>
   Set.mem_preimage.2 (by simpa[l,show mk' (F (n+1)) a=1 from(eq_one_iff _).2 y]using
    m)⟩).le_induced
  fun U h=>isOpen_induced_iff.2 ⟨⋃ (x) (m:x∈U),{z|z (((d U).1 h x m).choose-1)=mk x},
   isOpen_iUnion fun _=>isOpen_iUnion fun _=>D _ _,Set.ext fun y=>⟨fun m=>by
    obtain⟨x,Y,e⟩:=Set.mem_iUnion₂.1 m;have H:=((d U).1 h x Y).choose_spec
    exact mul_inv_cancel_left x y▸H.2 _ (Nat.sub_add_cancel H.1▸QuotientGroup.eq.1 e.symm),
    fun m=>Set.mem_iUnion₂.2 ⟨y,m,rfl⟩⟩⟩
 have O:IsTopologicalGroup G:=by cases M;exact topologicalGroup_induced l
 have hE:Topology.IsClosedEmbedding l :=⟨⟨⟨M⟩,
   fun _ _ e=>eq_of_inv_mul_eq_one (Z _ fun k h=>Nat.sub_add_cancel h▸QuotientGroup.eq.1 (congrFun e
    (k-1)))⟩,
   isOpen_compl_iff.1<|isOpen_iff_forall_mem_open.2 fun z T=>by
    let r:=fun n:ℕ=>QuotientGroup.map _ _ (.id G) (L _ n.succ_pos)
    obtain⟨n,ne⟩:∃ n,r n (z (n+1))≠z n:=by_contra fun h=>T<|by
     push Not at h;choose u s using fun n=>mk_surjective (z n)
     obtain⟨g,d⟩:=hc (fun k=>u (k-1)) fun k K=>by
      rcases k with _|n;· omega
      exact QuotientGroup.eq.1 ((s n).trans ((h n).symm.trans (congrArg (r n) (s _).symm)))
     exact⟨g,funext fun n=>(QuotientGroup.eq.2 (d _ n.succ_pos)).symm.trans (s n)⟩
    exact⟨{y|y n=z n}∩{y|y (n+1)=z (n+1)},fun _ ⟨a,b⟩ ⟨_,e⟩=>ne ((congrArg (r n) ((congrFun e
      _).trans b)).symm.trans ((congrFun e n).trans a)),
     (D n _).inter (D (n+1) _),rfl,rfl⟩⟩
 exact⟨⟨t,O,hE.compactSpace,hE.t2Space,fun U h o=>let⟨k,u,f⟩:=E U h o;⟨F k,w k u,(no k u).2,f⟩,
  fun N _ o=>by
   obtain⟨k,u,f⟩:=E N o N.one_mem
   obtain⟨c,-,e⟩:=(dvd_prime_pow t).1 (dvd_of_mul_left_dvd (A k u▸dvd_of_eq (relIndex_mul_index f)))
   exact⟨c,(index_eq_card N).symm.trans e⟩⟩,no,E,A⟩
private theorem s4_s {p m} {G} [Group G] [TopologicalSpace G]
 (h : IsFpTStandard p m G) : IsFpTAnalytic p m G :=by
 obtain⟨d,F,I,no,D,u,A,q,B,z⟩:=h;let e:=(topEquiv (G:=G)).toMonoidHom
 have mc:∀ H:Subgroup G,(H.comap e).map e=H:=fun _=>map_comap_eq_self (by simp[e])
 exact⟨d,⊤,inferInstance,isOpen_univ,
  (open_normal_loewy_sandwich d ⊤ isClosed_univ inferInstance).2.1,fun k=>(F k).comap e,
  by ext;simp[I],fun k h=>⟨(no k h).1.comap _,(no k h).2.preimage continuous_subtype_val⟩,
  fun k h _ m=>D k h m,
  fun k h=>(mc (F k)▸relIndex_comap (F (k+1)) e _).trans (u k h),
  fun i j x y=>commutator_le.2 fun _ a _ b=>A i j x y (commutator_mem_commutator a b),
  fun i x g m=>q i x g.1 m,
  (by
   rintro V h o;obtain⟨W,E,rfl⟩:=isOpen_induced_iff.1 h
   obtain⟨k,w,f⟩:=B W E o;exact⟨k,w,fun _ m=>f m⟩),
  z.imp (fun⟨s,c,n⟩=>⟨s,c,fun k h x m=>by
   obtain⟨y,t,J⟩:e x∈map e ⁅(F 1).comap e,(F k).comap e⁆:=by rw[map_commutator,mc,mc];exact n k h m
   exact topEquiv.injective J▸t⟩)
   fun⟨l,v,c⟩=>⟨l.comp e,fun r=>(v r).preimage continuous_subtype_val,c.comp topEquiv.surjective⟩⟩
private theorem s4_U {p} [Fact p.Prime] {G} [Group G] {H K : Subgroup G}
 (a : H →* Multiplicative (ZMod p)) (g : H) (c : a g = ofAdd 1) (b : ∀ x, a x = 1 ↔ x.1 ∈ K) :
 K.relIndex H = p ^ 1 :=
 by rw[relIndex,show K.subgroupOf H=a.ker from Subgroup.ext fun x=>(b x).symm,index_eq_card,
  Nat.card_congr (quotientKerEquivOfSurjective a fun v=>⟨g^(toAdd v).val,by
   simp[c,←ofAdd_nsmul]⟩).toEquiv,
  Nat.card_congr toAdd];simp[ZMod.card]
private theorem s4_H {p m} (d : p.Prime) {G : Type} [Group G] (F : ℕ → Subgroup G)
 (l : F 1 = ⊤) (s : ∀ k, 1 ≤ k → (F k).Normal) (h : ∀ k, 1 ≤ k → F (k + 1) ≤ F k)
 (c : ∀ k, 1 ≤ k → (F (k + 1)).relIndex (F k) = p ^ m)
 (q : ∀ g, (∀ k, 1 ≤ k → g ∈ F k) → g = 1)
 (hcp : ∀ u : ℕ → G, (∀ k, 1 ≤ k → (u k)⁻¹ * u (k + 1) ∈ F k) → ∃ g, ∀ k, 1 ≤ k → (u k)⁻¹ * g ∈ F k)
 (v : ∀ i j, 1 ≤ i → 1 ≤ j → ⁅F i, F j⁆ ≤ F (i + j))
 (n : ∀ i, 1 ≤ i → ∀ g ∈ F i, g ^ p ∈ F (p * i)) [tG : TopologicalSpace G]
 (o : tG = generateFrom { S | ∃ (k : ℕ) (g : G), 1 ≤ k ∧ S = (g * ·) '' (F k : Set G) })
 (a : G →* (ℕ → Multiplicative (ZMod p))) (sπ : Surjective a)
 (t : ∀ r, ∃ k, 1 ≤ k ∧ ∀ g ∈ F k, a g r = 1) : IsFpTStandard p m G ∧ ¬ IsTopFG G :=by
 obtain⟨b,no,w,-⟩:=s4_T d F l s h c q hcp o
 have e:∀ r,IsOpen (((Pi.evalMonoidHom _ r).comp a).ker:Set G):=fun r=>
  let⟨k,k1,f⟩:=t r;s4_F b.2.1 f (no k k1).2
 exact⟨⟨b,F,l,no,h,c,v,n,w,.inr ⟨a,e,sπ⟩⟩,s4_L d b.2.1 a e sπ⟩
private theorem s4_n {p R} (f : p.Prime) {G : Type} [Group G]
 (a : G →* (Fin R → Multiplicative (ZMod p))) (g : Fin R → G)
 (b : ∀ i j, a (g i) j = if j = i then ofAdd 1 else 1) :
 Injective g ∧ (∀ v, ∃ w ∈ Subgroup.closure (Set.range g), a w = v) ∧
  Surjective a ∧ a.ker.index = p ^ R :=by
 have:Fact p.Prime:=⟨f⟩
 have c:∀ v,∃ w∈Subgroup.closure (Set.range g),a w=v:=fun v=>
  ⟨((List.finRange R).map fun t=>g t^(toAdd (v t)).val).prod,list_prod_mem fun _ m=>by
    obtain⟨t,-,rfl⟩:=List.mem_map.1 m
    exact pow_mem (subset_closure (⟨t,rfl⟩:g t∈Set.range g):g t∈Subgroup.closure _) _,
   funext fun y=>(map_list_prod ((Pi.evalMonoidHom _ y).comp a) _).trans<|by
    rw[List.map_map,←Fin.prod_univ_def,prod_eq_single y (fun _ _ h=>by simp[b,h.symm]) (by simp)]
    simp[b,←ofAdd_nsmul]⟩
 have d:Surjective a:=fun v=>let⟨w,_,e⟩:=c v;⟨w,e⟩
 exact⟨fun i j e=>by_contra fun h=>(one_ne_zero (α:=ZMod p))<|ofAdd.injective<|by
  simpa[b,Ne.symm h]using(congrFun (congrArg a e) j).symm,c,d,by
  rw[index_eq_card,Nat.card_congr (quotientKerEquivOfSurjective a d).toEquiv,Nat.card_congr
   (Equiv.piCongrRight fun _=>toAdd)];simp[ZMod.card]⟩
private theorem s4_f {p d} {a b : SL1FpT p d} (h : a.1.1 = b.1.1) : a = b :=Subtype.ext (Subtype.ext
 h)
private theorem s4_q {p d} {S} [Ring S] (q : (ZMod p)⟦X⟧ →+* S) (i j : Fin d) :
 (1 : Matrix (Fin d) (Fin d) S) i j = q ((1 : Matrix _ _ _) i j) :=by
 rcases eq_or_ne i j with rfl|e<;>simp[one_apply, *]
private theorem s4_c {p d k} {g : SL1FpT p d} :
 g ∈ SLkFpT p d k ↔ ∀ i j, (X : (ZMod p)⟦X⟧) ^ k ∣ (g.1.1 - 1) i j :=
 Subtype.ext_iff.trans<|Matrix.ext_iff.symm.trans<|forall₂_congr fun _ _=>by
  change Ideal.Quotient.mk _ (g.1.1 _ _)=(1:Matrix _ _ _) _ _↔_
  rw[s4_q,←sub_eq_zero,←map_sub,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton];rfl
private theorem s4_i {p d k} {g : SL1FpT p d} :
 g ∈ SLkFpT p d k ↔ ∀ i j, ∀ r < k, coeff r ((g.1.1 - 1) i j) = 0 :=by simp[s4_c,X_pow_dvd_iff]
private theorem s4_h {p d} {M : SpecialLinearGroup (Fin d) ((ZMod p)⟦X⟧)} :
 M ∈ SL1FpTSubgroup p d ↔ ∀ i j, constantCoeff ((M.1 - 1) i j) = 0 :=
 Subtype.ext_iff.trans<|Matrix.ext_iff.symm.trans<|forall₂_congr fun _ _=>by
  change constantCoeff (M.1 _ _)=(1:Matrix _ _ _) _ _↔_;rw[s4_q,←sub_eq_zero,←map_sub];rfl
private theorem s4_l {p d k} (hk : 1 ≤ k) {a b : SL1FpT p d} (e : a ∈ SLkFpT p d k)
 (c : b ∈ SLkFpT p d k) (i j : Fin d) :
 coeff k (((a * b).1.1 - 1) i j) = coeff k ((a.1.1 - 1) i j) + coeff k ((b.1.1 - 1) i j) :=by
 rw[show(a*b).1.1-1=a.1.1-1+(b.1.1-1)+(a.1.1-1)*(b.1.1-1)by
  change a.1.1*b.1.1-1=_;noncomm_ring]
 simpa using X_pow_dvd_iff.1 (by
  rw[mul_apply,pow_add];exact dvd_sum fun l _=>
  mul_dvd_mul (s4_c.1 e i l) (s4_c.1 c l j):X^(k+k)∣_) k (by omega)
private theorem s4_g {p k} (a : 1 ≤ k) {f : (ZMod p)⟦X⟧} (h : X ^ k ∣ f) :
 constantCoeff f = 0 :=coeff_zero_eq_constantCoeff (R:=ZMod p)▸X_pow_dvd_iff.1 h 0 a
private theorem s4_e (p d) :
 SLkFpT p d 1 = ⊤ ∧ (∀ k, (SLkFpT p d k).Normal) ∧ (∀ k, SLkFpT p d (k + 1) ≤ SLkFpT p d k) ∧
  (∀ g : SL1FpT p d, (∀ k, 1 ≤ k → g ∈ SLkFpT p d k) → g = 1) ∧
  ∀ u : ℕ → SL1FpT p d, (∀ k, 1 ≤ k → (u k)⁻¹ * u (k + 1) ∈ SLkFpT p d k) →
   ∃ g, (∀ i j r, coeff r (g.1.1 i j) = coeff r ((u (r + 1)).1.1 i j)) ∧
    ∀ k, 1 ≤ k → (u k)⁻¹ * g ∈ SLkFpT p d k :=by
 refine⟨top_unique fun g _=>s4_i.2 fun i j r h=>by
  simpa[Nat.lt_one_iff.1 h]using s4_h.1 g.2 i j,fun _=>MonoidHom.normal_ker _,
  fun k _ h=>s4_c.2 fun i j=>(pow_dvd_pow _ k.le_succ).trans (s4_c.1 h i j),
  fun g h=>s4_f<|Matrix.ext fun i j=>PowerSeries.ext fun r=>sub_eq_zero.1<|(map_sub _ _
   _).symm.trans (s4_i.1 (h _ r.succ_pos) i j r r.lt_succ_self),fun u w=>?_⟩
 let M:Matrix (Fin d) (Fin d) ((ZMod p)⟦X⟧):=of fun i j=>mk fun r=>coeff r ((u (r+1)).1.1 i j)
 have st:∀{a b},1≤a→a≤b→∀ i j,X^a∣(u b).1.1 i j-(u a).1.1 i j:=fun{a b} x h=>
  le_induction (by simp) (fun c o v i j=>by
   have e:(u (c+1)).1.1 i j-(u a).1.1 i j=((u c).1.1*((u c).1⁻¹.1*(u (c+1)).1.1-1)) i j +
    ((u c).1.1 i j-(u a).1.1 i j):=by
    rw[mul_sub,mul_one,←mul_assoc,show(u c).1.1*(u c).1⁻¹.1=1 from congrArg Subtype.val
     (mul_inv_cancel (u c).1),one_mul,Matrix.sub_apply];abel
   rw[e,mul_apply]
   exact dvd_add (dvd_sum fun t _=>dvd_mul_of_dvd_right ((pow_dvd_pow _ o).trans (s4_c.1 (w c
    (x.trans o)) t j)) _) (v i j)) _ h
 have s:∀{n i j},X^n∣M i j-(u n).1.1 i j:=fun{n i j}=>X_pow_dvd_iff.2 fun r l=>by
  have:=X_pow_dvd_iff.1 (st r.succ_pos l i j) r r.lt_succ_self
  simp only[M,of_apply,map_sub,coeff_mk,sub_eq_zero]at this ⊢;exact this.symm
 refine⟨⟨⟨M,PowerSeries.ext fun r=>by
  let m:=Ideal.Quotient.mk (Ideal.span {(X:(ZMod p)⟦X⟧)^(r+1)})
  have q:∀{f},m f=0↔X^(r+1)∣f:=Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
  exact sub_eq_zero.1<|(map_sub _ _ _).symm.trans<|X_pow_dvd_iff.1 (q.1<|by
   rw[map_sub,m.map_det,show m.mapMatrix M=m.mapMatrix (u (r+1)).1.1 from
    Matrix.ext fun _ _=>sub_eq_zero.1 ((map_sub m _ _).symm.trans (q.2 s)),
    ← m.map_det,(u (r+1)).1.2,map_one,sub_self]) r r.lt_succ_self⟩,
  s4_h.2 fun i j=>by simpa[M,←coeff_zero_eq_constantCoeff]using s4_h.1 (u 1).2 i j⟩,fun _ _ r=>show
   coeff r (M _ _)=_ by simp[M],fun k _=>s4_c.2 fun i j=>?_⟩
 change _∣((u k)⁻¹.1.1*M-1) i j
 rw[show(u k)⁻¹.1.1*M-1=(u k)⁻¹.1.1*(M-(u k).1.1)by
  rw[mul_sub,show(u k)⁻¹.1.1*(u k).1.1=1 from congrArg Subtype.val (inv_mul_cancel (u k).1)],
   mul_apply]
 exact dvd_sum fun _ _=>dvd_mul_of_dvd_right s _
private noncomputable def s4_v {p} (f : (ZMod p)⟦X⟧) : ℕ → ZMod p
 | 0 => 1
 | n + 1 => -∑ j : range (n + 1), have :=mem_range.1 j.2;s4_v f j.1*coeff (n+1-j.1) f
private noncomputable def s4_j {p} (f : (ZMod p)⟦X⟧) (h : constantCoeff f = 0) : (ZMod p)⟦X⟧ˣ :=
 let g:(ZMod p)⟦X⟧ := .mk (s4_v (1+f))
 have e:g*(1+f)=1:=PowerSeries.ext fun n=>by
  rcases n with _|n;· simp[g,coeff_mul,s4_v,h]
  rw[coeff_mul,sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,Nat.sub_self,
   coeff_zero_eq_constantCoeff,map_add,map_one,h,add_zero,mul_one,coeff_mk,s4_v,coeff_one,if_neg
   n.succ_ne_zero,←sum_coe_sort];dsimp only[g];simp only[coeff_mk,add_neg_cancel]
 ⟨1+f,g,mul_comm g _▸e,e⟩
private noncomputable def s4_b {p d} {i j : Fin d} (h : i ≠ j) (f : (ZMod p)⟦X⟧)
 (a : constantCoeff f = 0) : SL1FpT p d :=
 ⟨⟨1+single i j f,det_transvection_of_ne i j h f⟩,
  s4_h.2 fun _ _=>by simp only[add_sub_cancel_left,single_apply];split_ifs<;>simp[a]⟩
private theorem s4_t {p d} {i j : Fin d} (h : i ≠ j) (f g : (ZMod p)⟦X⟧)
 (b : constantCoeff f = 0) (a : constantCoeff g = 0) :
 s4_b h f b * s4_b h g a = s4_b h (f + g) (by simp [b, a]) :=
 s4_f (transvection_mul_transvection_same i j h f g)
private theorem s4_o {p d k} {i j : Fin d} (h : i ≠ j) (f : (ZMod p)⟦X⟧)
 (c : constantCoeff f = 0) (e : X ^ k ∣ f) : s4_b h f c ∈ SLkFpT p d k :=s4_c.2 fun a b=>by
 change _∣(1+single i j f-1) a b;rw[add_sub_cancel_left,single_apply];split_ifs<;>simp[e]
private noncomputable def s4_d {p d} {i j : Fin d} (h : i ≠ j) (u : (ZMod p)⟦X⟧ˣ)
 (c : constantCoeff u.1 = 1) : SL1FpT p d :=
 ⟨⟨diagonal fun a=>if a=i then u.1 else if a=j then ↑u⁻¹ else 1,by
  rw[det_diagonal,←mul_prod_erase _ _ (mem_univ i),←mul_prod_erase _ _
   (mem_erase.2 ⟨h.symm,mem_univ j⟩),prod_eq_one fun _ m=>by
    simp[(mem_erase.1 m).1,(mem_erase.1 (mem_erase.1 m).2).1]];simp[h.symm]⟩,
  s4_h.2 fun a b=>by
   rcases eq_or_ne a b with rfl|e
   · simp only[Matrix.sub_apply,diagonal_apply_eq,one_apply_eq];split_ifs <;>
      simp[c,show constantCoeff (↑u⁻¹:(ZMod p)⟦X⟧)=1 by
       have q:=congrArg (constantCoeff (R:=ZMod p)) u.mul_inv;rwa[map_mul,c,one_mul,map_one]at q]
   · simp[diagonal_apply_ne _ e,one_apply_ne e]⟩
private theorem s4_A {p d k} {i j : Fin d} (h : i ≠ j) (u : (ZMod p)⟦X⟧ˣ)
 (f : constantCoeff u.1 = 1) (c : X ^ k ∣ u.1 - 1) : s4_d h u f ∈ SLkFpT p d k :=
 s4_c.2 fun a b=>by
  rcases eq_or_ne a b with rfl|e
  · dsimp only[s4_d];rw[Matrix.sub_apply,diagonal_apply_eq,one_apply_eq]
    split_ifs<;>simp[c,show X^k∣(↑u⁻¹:(ZMod p)⟦X⟧)-1 from(by
   rw[neg_mul,mul_sub,u.inv_mul,mul_one,neg_sub] : -↑u⁻¹*(u.1-1)=_)▸dvd_mul_of_dvd_right c _]
  · simp[s4_d,diagonal_apply_ne _ e,one_apply_ne e]
private theorem s4_W {p d k} (hk : 1 ≤ k) {g : SL1FpT p d} (j : g ∈ SLkFpT p d k) :
 ∑ i, coeff k ((g.1.1 - 1) i i) = 0 :=by
 have o:coeff k (g.1.1.det-1)=0:=by simp[g.1.2]
 rw[det_apply,←add_sum_erase _ _ (mem_univ 1),add_comm,add_sub_assoc,map_add,
  X_pow_dvd_iff.1 (dvd_sum fun e m=>by
   obtain⟨a,l⟩:∃ a,e a≠a:=by_contra fun n=>by push Not at n;exact(mem_erase.1 m).1 (Equiv.ext n)
   have f:∀ c,e c≠c→X^k∣g.1.1 (e c) c:=fun c h=>by simpa[one_apply_ne h]using s4_c.1 j (e c) c
   rw[←mul_prod_erase _ _ (mem_univ a),←mul_prod_erase _ _ (mem_erase.2 ⟨l,mem_univ _⟩)]
   rcases Int.units_eq_one_or (Equiv.Perm.sign e)with h|h<;>simpa[h,←mul_assoc,pow_add]using
    dvd_mul_of_dvd_left (mul_dvd_mul (f a l) (f _ (mt e.injective.eq_iff.1 l))) _ :
   X^(k+k)∣_) k (by omega),zero_add,Equiv.Perm.sign_one,one_smul]at o
 have c:=X_pow_dvd_iff.1 (Finset.induction (motive:=fun T:Finset (Fin d)=>
  X^(k+k)∣(∏ a∈T,g.1.1 a a)-1-∑ a∈T,(g.1.1-1) a a) (by simp)
  (fun a T m i=>by
   rw[prod_insert m,sum_insert m,show g.1.1 a a*_-1-(_+_)=
    g.1.1 a a*((∏ b∈T,g.1.1 b b)-1-∑ b∈T,(g.1.1-1) b b)+
    (g.1.1-1) a a*∑ b∈T,(g.1.1-1) b b by simp only[Matrix.sub_apply,one_apply_eq];ring]
   exact dvd_add (dvd_mul_of_dvd_right i _) (pow_add (X:(ZMod p)⟦X⟧) k k ▸mul_dvd_mul (s4_c.1 j a a)
    (dvd_sum fun b _=>s4_c.1 j b b))) univ) k (by omega)
 rwa[map_sub,show coeff k ((∏ i,g.1.1 i i)-1)=0 by
  simpa[add_sub_assoc]using o,zero_sub,neg_eq_zero,map_sum]at c
private theorem s4_Q {p d k} (B : p.Prime) (hd : 2 ≤ d) (y : 1 ≤ k) :
 ∃ (o : SLkFpT p d k →* (Fin (d ^ 2 - 1) → Multiplicative (ZMod p))) (g : _ → SLkFpT p d k),
  o.ker = (SLkFpT p d (k + 1)).comap (SLkFpT p d k).subtype ∧
  ∀ i j, o (g i) j = if j = i then ofAdd 1 else 1 :=by
 classical
 have:Fact p.Prime:=⟨B⟩;let f:Fin d:=⟨0,by omega⟩
 let e:Fin (d^2-1)≃{x:Fin d×Fin d // x≠(f,f)}:=
  (Fintype.equivFinOfCardEq (by simp[Fintype.card_subtype_compl,sq])).symm
 have v:=s4_g (p:=p) y dvd_rfl
 let o:SLkFpT p d k →*(Fin (d^2-1)→Multiplicative (ZMod p)):=
  ⟨⟨fun g t=>ofAdd (coeff k ((g.1.1.1-1) (e t).1.1 (e t).1.2)),funext fun _=>by
   change ofAdd (coeff k ((1-1:Matrix _ _ ((ZMod p)⟦X⟧)) _ _))=1;simp⟩,
   fun a b=>funext fun _=>(congrArg ofAdd (s4_l y a.2 b.2 _ _)).trans (ofAdd_add _ _)⟩
 let g:Fin (d^2-1)→SLkFpT p d k:=fun t=>
  if h:(e t).1.1≠(e t).1.2 then⟨s4_b h _ v,s4_o h _ v dvd_rfl⟩
  else have n:(e t).1.1≠f:=fun c=>(e t).2 (Prod.ext c ((not_not.1 h).symm.trans c))
   ⟨s4_d n (s4_j (X^k) v) (by change constantCoeff (1+_)=1;simp[v]),
    s4_A n _ _ (by change _∣1+_-1;simp)⟩
 refine⟨o,g,Subgroup.ext fun a=>⟨fun w=>s4_i.2 fun i j r l=>
  (Nat.lt_succ_iff_lt_or_eq.1 l).elim (s4_i.1 a.2 i j r) (by
   rintro rfl;by_cases h:(i,j)=(f,f)
   · rcases Prod.mk.inj h with⟨rfl,rfl⟩;have A:=s4_W y a.2
     rwa[←add_sum_erase _ _ (mem_univ f),sum_eq_zero fun b m=>ofAdd.injective (by
      have q:=congrFun w (e.symm ⟨(b,b),fun c=>(mem_erase.1 m).1 (Prod.mk.inj c).1⟩)
      simp only[o,MonoidHom.coe_mk,OneHom.coe_mk,Equiv.apply_symm_apply]at q;exact q),
      add_zero]at A
   · simpa[o]using ofAdd.injective (congrFun w (e.symm ⟨(i,j),h⟩))),
  fun w=>funext fun _=>congrArg ofAdd (s4_i.1 w _ _ k k.lt_succ_self)⟩,fun t s=>?_⟩
 change ofAdd (coeff k (((g t).1.1.1-1) (e s).1.1 (e s).1.2))=_
 by_cases h:(e t).1.1≠(e t).1.2
 · simp only[g,dif_pos h,s4_b,add_sub_cancel_left,single_apply]
   rcases eq_or_ne s t with rfl|q<;>[simp;simp[q,show ¬((e t).1.1=(e s).1.1∧(e t).1.2=(e s).1.2)from
    fun c=>q (e.injective (Subtype.ext (Prod.ext c.1.symm c.2.symm)))]]
 · have z:=not_not.1 h;simp only[g,dif_neg h,s4_d,Matrix.sub_apply,diagonal_apply,
    one_apply,show(s4_j (X^k) v).1=1+X^k from rfl]
   rcases eq_or_ne s t with rfl|q;· simp[←z]
   rcases eq_or_ne (e s).1.1 (e s).1.2 with u|u
   · simp[q,←u,show(e s).1.1≠(e t).1.1 from fun c=>q (e.injective (Subtype.ext (Prod.ext c
       (u.symm.trans (c.trans z))))),
      show(e s).1.1≠f from fun c=>(e s).2 (Prod.ext c (u.symm.trans c))]
   · simp[q,u]
private theorem s4_x {p d k} (a : p.Prime) (c : 2 ≤ d) (b : 1 ≤ k) :
 (SLkFpT p d (k + 1)).relIndex (SLkFpT p d k) = p ^ (d ^ 2 - 1) :=
 let⟨ψ,g,e,h⟩:=s4_Q a c b;(congrArg index e.symm).trans (s4_n a ψ g h).2.2.2
private theorem s4_w {p d} (q : p.Prime) :
 (∀ i j, 1 ≤ i → 1 ≤ j → ⁅SLkFpT p d i, SLkFpT p d j⁆ ≤ SLkFpT p d (i + j)) ∧
  ∀ i, 1 ≤ i → ∀ g ∈ SLkFpT p d i, g ^ p ∈ SLkFpT p d (p * i) :=by
 let e:SL1FpT p d →* Matrix (Fin d) (Fin d) _:=⟨⟨(·.1.1),rfl⟩,fun _ _=>rfl⟩
 have f:∀{m n} {A B:Matrix (Fin d) (Fin d) ((ZMod p)⟦X⟧)},(∀ r c,X^m∣A r c)→
  (∀ r c,X^n∣B r c)→∀ r c,X^(m+n)∣(A*B) r c:=fun a b r c=>by
  rw[mul_apply,pow_add];exact dvd_sum fun l _=>mul_dvd_mul (a r l) (b l c)
 exact⟨fun i j _ _=>commutator_le.2 fun a k b h=>s4_c.2 fun r c=>by
  change _∣(e (a*b*a⁻¹*b⁻¹)-1) r c;rw[s4_z e,mul_apply]
  exact dvd_sum fun l _=>dvd_mul_of_dvd_left (dvd_sub (f (s4_c.1 k) (s4_c.1 h) r l) (add_comm j i▸f
   (s4_c.1 h) (s4_c.1 k) r l)) _,
  fun i _ g s=>s4_c.2<|by
   rw[show(g^p).1.1-1=(g.1.1-1)^p by
    rw[show(g^p).1.1=(1+(g.1.1-1))^p by
     rw[add_sub_cancel];exact map_pow e g p,
     s4_p q ((scalar _).comp C) (.one_left _),one_pow,add_sub_cancel_left]]
   exact Nat.rec (motive:=fun n=>∀ r c,X^(n*i)∣((g.1.1-1)^n) r c)
    (by simp) (fun _ o=>by simpa[pow_succ,Nat.add_one_mul]using f o (s4_c.1 s)) p⟩
private theorem s4_D {p d k} (n : p.Prime) (I : 2 ≤ d) (F : 1 ≤ k) {i j : Fin d}
 (g : i ≠ j) (f : (ZMod p)⟦X⟧)
 (o : (X : (ZMod p)⟦X⟧) ^ (k + if d = 2 ∧ p = 2 then 2 else 1) ∣ f) :
 s4_b g f (s4_g (by split_ifs at o <;> omega) o) ∈ ⁅SLkFpT p d 1, SLkFpT p d k⁆ :=by
 have:Fact p.Prime:=⟨n⟩;obtain⟨q,r⟩:=o;have G:constantCoeff (X:(ZMod p)⟦X⟧)=0:=by simp
 have E:∀ x,x∈SLkFpT p d 1:=fun _=>(s4_e p d).1.symm▸trivial
 rcases eq_or_lt_of_le I with rfl|lt
 · let u:=s4_j X G;have H:constantCoeff u.1=1:=by change constantCoeff (1+X)=1;simp
   obtain⟨y,s,K⟩:∃ y,X^k∣y∧(u.1^2-1)*y=f :=if p2:p=2 then by
     subst p2;exact⟨X^k*q,dvd_mul_right _ _,by
      rw[r,if_pos ⟨rfl,rfl⟩,show u.1=1+X from rfl,s4_p n C (.one_left X),pow_add];simp;ring⟩
    else by
     let a:ZMod p:=((p+1)/2:ℕ);let w:=s4_j (C a*X) (by simp)
     have J:(2:ZMod p)*a=1:=by
      obtain⟨_,_⟩:=n.odd_of_ne_two p2
      simpa[a,ZMod.natCast_self]using congrArg ((↑):ℕ→ZMod p) (by omega:2*((p+1)/2)=p+1)
     have L:(2+X)*C a=w.1:=by
      change(C (2:ZMod p)+X)*C a=1+C a*X;rw[add_mul,←map_mul,J,map_one,mul_comm X]
     exact⟨C a*(↑w⁻¹:(ZMod p)⟦X⟧)*(X^k*q),dvd_mul_of_dvd_right (dvd_mul_right _ _) _,by
      rw[r,if_neg (p2 ·.2),pow_add,pow_one,show(u.1^2-1)*(C a*↑w⁻¹*(X^k*q))=(2+X)*C
       a*↑w⁻¹*(X^k*X*q)by change((1+X)^2-1)*_=_;ring,L,w.mul_inv,one_mul]⟩
   have m:=s4_g F s;let D:=s4_d g u H
   have M:D.1.1*(1+single i j y)=(1+single i j (u.1^2*y))*D.1.1:=Matrix.ext fun a b=>by
    simp only[D,s4_d,diagonal_mul,mul_diagonal,Matrix.add_apply,one_apply,single_apply]
    by_cases c:i=a∧j=b
    · rcases c with⟨rfl,rfl⟩;simp only[and_self,↓reduceIte,if_neg g,if_neg g.symm,zero_add,sq]
      rw[mul_comm (u.1*u.1),mul_assoc y,mul_assoc u.1,u.mul_inv,mul_one,mul_comm]
    · rcases eq_or_ne a b with rfl|e;· simp[show ¬(i=a∧j=a)from fun h=>g (h.1.trans h.2.symm)]
      simp[c,e]
   have u0:constantCoeff (u.1^2*y)=0:=by simp[m]
   have N:D*s4_b g y m*D⁻¹=s4_b g (u.1^2*y) u0:=mul_inv_eq_of_eq_mul (s4_f (a:=D*s4_b g y m)
    (b:=s4_b g (u.1^2*y) u0*D) M)
   convert commutator_mem_commutator (E D) (s4_o g y m s)using 1
   rw[commutatorElement_def,N,inv_eq_of_mul_eq_one_right ((s4_t g y (-y) m (by simp[m])).trans (s4_f
    (by change 1+single i j _=1;simp))),s4_t]
   exact s4_f (congrArg (transvection i j) (by rw[←K];ring))
 · let l:Fin d:=if i.1≠0∧j.1≠0 then⟨0,by omega⟩
    else if i.1≠1∧j.1≠1 then⟨1,by omega⟩else⟨2,by omega⟩
   have⟨li,lj⟩:i≠l∧l≠j:=by
    have:=val_ne_of_ne g;dsimp only[l]
    split_ifs with a b<;>simp only[ne_eq,Fin.ext_iff]<;>[omega;omega;(push Not at a b;omega)]
   have m:=s4_g F (dvd_mul_right (X^k) q);let A:=s4_b li X G;let B:=s4_b lj (X^k*q) m
   convert commutator_mem_commutator (E A) (s4_o lj _ m (dvd_mul_right _ _))using 1
   refine eq_mul_inv_of_mul_eq (eq_mul_inv_of_mul_eq<|s4_f ?_)
   change(1+single i j f)*B.1.1*A.1.1=A.1.1*B.1.1
   rw[r,if_neg (by omega),pow_add,show X^k*X^1*q=X*(X^k*q)by ring]
   rw[show A.1.1=1+single i l X from rfl,show B.1.1=1+single l j (X^k*q)from rfl]
   have z:∀{a b c e:Fin d} (u v:(ZMod p)⟦X⟧),b≠c→single a b u*single c e v=0:=fun{_ b _ _} _ _
    h=>Matrix.ext fun _ _=>(mul_apply ..).trans<|sum_eq_zero fun t _=>by
    rcases eq_or_ne b t with rfl|_<;>simp[single_apply, *,h.symm]
   simp only[mul_add,add_mul,mul_one,one_mul,single_mul_single_same,z _ _ lj.symm,z _ _
    g.symm,zero_mul];abel
private theorem s4_y {p d k} (hp : p.Prime) (hd : 2 ≤ d) (hk : 1 ≤ k) :
 SLkFpT p d (k + if d = 2 ∧ p = 2 then 2 else 1) ≤ ⁅SLkFpT p d 1, SLkFpT p d k⁆ :=by
 have:Fact p.Prime:=⟨hp⟩;set s:=if d=2∧p=2 then 2 else 1
 set K:=SLkFpT p d (k+s);let H:=⁅SLkFpT p d 1,SLkFpT p d k⁆;have:1≤s:=by dsimp[s];split_ifs<;>omega
 have I:1≤k+s:=by omega
 obtain⟨o,B⟩:∃ o:SL1FpT p d→SL1FpT p d,∀ g,(o g).1.1=g.1.1ᵀ:=
  ⟨fun g=>⟨⟨g.1.1ᵀ,det_transpose g.1.1▸g.1.2⟩,s4_h.2 fun i j=>by
   simpa[one_apply,eq_comm]using s4_h.1 g.2 j i⟩,fun _=>rfl⟩
 have F:o 1=1:=s4_f ((B 1).trans transpose_one)
 have t2:∀ x,o (o x)=x:=fun x=>s4_f ((B _).trans (by rw[B,transpose_transpose]))
 have N:∀{m g},g∈SLkFpT p d m→ o g∈SLkFpT p d m:=fun{m g} h=>
  s4_c.2 fun a b=>by simpa[B,one_apply,eq_comm]using s4_c.1 h b a
 have A:∀ x y,o (x*y)=o y*o x:=fun x y=>s4_f (by
  rw[B,show(x*y).1.1=x.1.1*y.1.1 from rfl,transpose_mul,←B,←B];rfl)
 have D:∀ x,o x⁻¹=(o x)⁻¹:=fun x=>eq_inv_of_mul_eq_one_left ((A x x⁻¹).symm.trans ((congrArg o
  (mul_inv_cancel x)).trans F))
 have tH:∀{g},g∈H→ o g∈H:=fun hg=>closure_induction
  (by
   rintro _ ⟨a,u,b,v,rfl⟩
   exact(show o (a*b*a⁻¹*b⁻¹)=((o a)⁻¹*(o b)⁻¹*((o a)⁻¹)⁻¹*((o b)⁻¹)⁻¹)⁻¹ by
    simp only[A,D,mul_inv_rev,inv_inv,mul_assoc])▸
    inv_mem (commutator_mem_commutator (inv_mem (N u)) (inv_mem (N v))))
  (F.symm▸one_mem _) (fun x y _ _ a b=>A x y▸mul_mem b a)
  (fun x _ a=>D x▸inv_mem a) ((Subgroup.commutator_def _ _).le hg)
 let n:=fun m (g:SL1FpT p d)=>∀ a:Fin d,m≤a.1→∀ b,g.1.1 a b=(1:Matrix _ _ _) a b∧g.1.1 b
  a=(1:Matrix _ _ _) b a
 have cl:∀{q} (A:q<d) r,r≤q→∀ g∈K,n (q+1) g→∃ w∈K,n (q+1) w ∧
  (∀ a:Fin d,a.1<r→w.1.1 a ⟨q,A⟩=0)∧(∀ b,w.1.1 ⟨q,A⟩ b=g.1.1 ⟨q,A⟩ b)∧(w∈H→ g∈H):=
  fun{q} A=>Nat.rec (fun _ g m c=>⟨g,m,c,by simp,fun _=>rfl,id⟩) fun r Q G g Y T=>by
   obtain⟨v,F,D,J,L,O⟩:=Q (le_of_succ_le G) g Y T;let j:Fin d:=⟨q,A⟩;let x:Fin d:=⟨r,by omega⟩
   have M:x≠j:=ne_of_val_ne (by dsimp[x,j];omega)
   have R:X^(k+s)∣v.1.1 j j-1:=by simpa using s4_c.1 F j j
   obtain⟨u,P⟩:∃ u:(ZMod p)⟦X⟧ˣ,u.1=v.1.1 j j:=⟨s4_j _ (s4_g I R),add_sub_cancel 1 _⟩
   have G:(X:(ZMod p)⟦X⟧)^(k+s)∣ -(v.1.1 x j*↑u⁻¹):=
    (dvd_mul_of_dvd_left (by simpa[one_apply_ne M]using s4_c.1 F x j) _).neg_right
   let E:=s4_b M _ (s4_g I G)
   have W:∀ a b,(E*v).1.1 a b=v.1.1 a b+if a=x then -(v.1.1 x j*↑u⁻¹)*v.1.1 j b else 0:=fun a b=>by
    change(transvection x j (-(v.1.1 x j*↑u⁻¹))*v.1.1) a b=_
    rcases eq_or_ne a x with
     rfl|h<;>simp[*,transvection_mul_apply_same,transvection_mul_apply_of_ne]
   exact⟨E*v,mul_mem (s4_o M _ _ G) F,fun a R b =>have S:a≠x:=ne_of_val_ne (by dsimp[x];omega)
    have aj:a≠j:=ne_of_val_ne (by dsimp[j];omega)
    ⟨by simp[W,S,(D a R b).1],by simp[W,(D a R j).2,one_apply_ne aj.symm,(D a R b).2]⟩,
    fun a h=>(Nat.lt_succ_iff_lt_or_eq.1 h).elim
     (fun l=>by simp[W,show a≠x from ne_of_val_ne l.ne,J a l])
     fun e=>by
      rw[show a=x from Fin.ext e,W,if_pos
      rfl,←P,neg_mul,mul_assoc,u.inv_mul,mul_one,add_neg_cancel],
    fun b=>by rw[W,if_neg M.symm,add_zero,L],
    fun h=>O (inv_mul_cancel_left E v▸mul_mem (inv_mem (s4_D hp hd hk M _ G)) h)⟩
 have W:∀{m x},n m x→ n m (o x):=fun c a h b=>by simpa[B,one_apply,eq_comm]using(c a h b).symm
 let f:Fin d:=⟨0,by omega⟩
 exact fun g hg=>Nat.rec (motive:=fun m=>m≤d→∀ x∈K,n m x→x∈H)
  (fun _ x _ h=>(s4_f (Matrix.ext fun a b=>(h a a.1.zero_le b).1):x=1)▸one_mem _)
  (fun q Q A g Y T=>q.eq_zero_or_pos.elim (fun e=>by
   subst e;have D:∀{x:Fin d},x≠f→1≤x.1:=fun h=>pos_of_ne_zero (val_ne_of_ne h)
   have F:g.1.1=diagonal (fun a=>if a=f then g.1.1 f f else 1):=Matrix.ext fun a b=>by
    rcases eq_or_ne a f with rfl|u
    · rcases eq_or_ne b f with rfl|v<;>[simp;simp[v.symm,(T b (D v) f).2]]
    rw[(T a (D u) b).1];rcases eq_or_ne a b with rfl|v<;>simp[*]
   have G:g.1.1 f f=1:=by simpa[det_diagonal]using(congrArg det F).symm.trans g.1.2
   exact(s4_f (F.trans (Matrix.ext fun a b=>show(diagonal _) a b=(1:Matrix _ _ _) a b by
    rcases eq_or_ne a b with rfl|h<;>[simp[G];simp[h]])):g=1)▸one_mem H) fun _=>by
   let j:Fin d:=⟨q,A⟩;have n:f≠j:=ne_of_val_ne (by dsimp[f,j];omega)
   obtain⟨S,P,G,L,-,V⟩:=cl A q le_rfl g Y T;obtain⟨F,D,Z,J,O,U⟩:=cl A q le_rfl _ (N P) (W G)
   let w:=o F;have M:=W Z;have T:X^(k+s)∣w.1.1 j j-1:=by simpa using s4_c.1 (N D) j j
   obtain⟨u,P⟩:∃ u:(ZMod p)⟦X⟧ˣ,u.1=w.1.1 j j:=⟨s4_j _ (s4_g I T),add_sub_cancel 1 _⟩
   have Y:=P.symm▸T;have G:constantCoeff u.1=1:=eq_of_sub_eq_zero (by simpa using s4_g I Y)
   have Z:s4_d n u G∈H:=by
    obtain⟨q,A⟩:X^(k+s)∣1-(↑u⁻¹:(ZMod p)⟦X⟧):=(by
     rw[mul_sub,u.inv_mul,mul_one]:↑u⁻¹*(u.1-1)=_)▸dvd_mul_of_dvd_right Y _
    let b:=X^(k+s-1)*q
    have W:X^k∣b:=⟨X^(s-1)*q,by simp[b,←mul_assoc,←pow_add,show k+(s-1)=k+s-1 by omega]⟩
    have I:=s4_g hk W;have o:constantCoeff (X:(ZMod p)⟦X⟧)=0:=by simp
    have T:1+u.1*b*X=u.1:=by
     have m:(1-X*b)*u.1=1:=(show(↑u⁻¹:(ZMod p)⟦X⟧)=1-X*b by
      rw[eq_sub_iff_add_eq',eq_comm,←sub_eq_iff_eq_add,A]
      simp[b,←mul_assoc,←_root_.pow_succ',Nat.sub_add_cancel (by omega:1≤k+s)])▸u.inv_mul
     rw[sub_mul,one_mul,sub_eq_iff_eq_add]at m;nth_rw 2 [m];ring
    convert mul_mem (mul_mem (s4_D hp hd hk n _ (dvd_mul_of_dvd_right Y X))
     (commutator_mem_commutator (by rw[(s4_e p d).1];trivial:s4_b n X o∈_) (s4_o n.symm b I W)))
     (s4_D hp hd hk n.symm _ (dvd_mul_of_dvd_right Y b).neg_right)using 1
    refine mul_right_cancel (b:=s4_b n.symm (u.1*b) (by simp[I])*s4_b n X o) ?_
    have W:(s4_b n.symm b I)⁻¹*s4_b n.symm (-(b*(u.1-1))) (by simp[I])*s4_b n.symm (u.1*b) (by
      simp[I])=1:=by
     refine mul_left_cancel (a:=s4_b n.symm b I) ?_
     simp only[←mul_assoc,mul_inv_cancel,one_mul,mul_one,s4_t]
     exact s4_f (congrArg (transvection j f) (by ring))
    change _=_*(_*_*_⁻¹*_⁻¹)*_*_
    rw[show ∀ x y z c e:SL1FpT p d,x*(y*z*y⁻¹*z⁻¹)*c*(e*y)=x*y*z*(y⁻¹*(z⁻¹*c*e)*y)by
     intros;group,
     W,mul_one,inv_mul_cancel,mul_one,s4_t]
    refine s4_f (Matrix.ext fun a c=>?_)
    have o:∀{r t:Fin d} (v y:(ZMod p)⟦X⟧),(1+single r t v)*(1+single t r y)=1+single r t v+single t
     r y+single r r (v*y):=fun _ _=>by
     simp only[mul_add,add_mul,mul_one,one_mul,single_mul_single_same,add_assoc]
    change((s4_d n u G).1.1*((1+single j f (u.1*b))*(1+single f j (X:(ZMod p)⟦X⟧)))) a c =((1+single
     f j ((X:(ZMod p)⟦X⟧)*(u.1-1)+X))*(1+single j f b):Matrix (Fin d) (Fin d) ((ZMod p)⟦X⟧)) a c
    rw[o,o,show X*(u.1-1)+X=X*u.1 by ring]
    simp only[s4_d,diagonal_mul,Matrix.add_apply,one_apply,single_apply]
    rcases eq_or_ne a f with rfl|I
    · rcases eq_or_ne c f with rfl|ci;· simpa[n.symm]using T.symm.trans (by ring)
      rcases eq_or_ne c j with rfl|o<;>simp[*,n.symm,Ne.symm,mul_comm]
    · rcases eq_or_ne a j with rfl|aj
      · rcases eq_or_ne c j with rfl|o;· simp[n,n.symm,T,u.inv_mul]
        rcases eq_or_ne c f with rfl|ci<;>[simp[n,n.symm,←mul_assoc,u.inv_mul];simp[*,Ne.symm]]
      · simp[*,Ne.symm I,Ne.symm aj]
   suffices wD:w*s4_d n u G∈H from V (t2 S▸tH (U (t2 F▸tH (show w∈H from mul_inv_cancel_right w
    _▸mul_mem wD (inv_mem Z)))))
   refine Q (le_of_succ_le A) _ (mul_mem (N D) (s4_A n u G Y)) fun a R b=>?_
   change(w.1.1*(s4_d n u G).1.1) a b=_∧(w.1.1*(s4_d n u G).1.1) b a=_;simp only[s4_d,mul_diagonal]
   rcases eq_or_lt_of_le R with e|l
   · obtain rfl:a=j:=Fin.ext e.symm
     rcases eq_or_ne b j with rfl|Q;· simp[n.symm,←P]
     have:w.1.1 b j=0∧w.1.1 j b=0:=(lt_or_gt_of_ne (val_ne_of_ne Q)).elim
      (fun l=>⟨by rw[B];exact(O b).trans (by rw[B];exact L b l),by rw[B];exact J b l⟩)
      fun l=>⟨(M b l j).1.trans (one_apply_ne Q),(M b l j).2.trans (one_apply_ne Q.symm)⟩
     simp[this,Q,Q.symm]
   · have o:a≠f:=ne_of_val_ne (by change a.1≠0;omega)
     have aj:a≠j:=ne_of_val_ne (by change a.1≠q;omega)
     rw[(M a l b).1,(M a l b).2];rcases eq_or_ne a b with rfl|h<;>[simp[o,aj];simp[h,h.symm]])
  d le_rfl g hg fun a h=>(a.2.not_ge h).elim
private theorem s4_m {p d} (a : p.Prime) (c : 2 ≤ d) : IsProPGroup p (SL1FpT p d) ∧
  (∀ k, 1 ≤ k → (SLkFpT p d k).Normal ∧ IsOpen (SLkFpT p d k : Set (SL1FpT p d))) ∧
  (∀ V, IsOpen V → (1 : SL1FpT p d) ∈ V → ∃ k, 1 ≤ k ∧ (SLkFpT p d k : Set _) ⊆ V) ∧
  (∀ k, 1 ≤ k → (SLkFpT p d k).index = p ^ ((d ^ 2 - 1) * (k - 1))) ∧
  ∀ i j, 1 ≤ i → i ≤ j → SLkFpT p d j ≤ SLkFpT p d i :=by
 obtain⟨g,m,e,l,n⟩:=s4_e p d;have r:=@s4_x p d
 obtain⟨P,o,b,i⟩:=s4_T a _ g (fun k _=>m k) (fun k _=>e k) (fun _=>r a c) l (fun u h=>(n u h).imp
  fun _ f=>f.2) rfl
 exact⟨P,o,b,i,(s4_B _ g (fun k _=>e k) (fun _=>r a c)).1⟩
end Slice4
/-- Growth theorem for SL1FpT p d. -/
theorem SL1FpT_all_dp_theorem {p d : ℕ} (hp : Nat.Prime p) (hd : 2 ≤ d) :
    IsProPGroup p (SL1FpT p d) ∧
    (∀ k : ℕ, 1 ≤ k →
      (SLkFpT p d (k + 1)).relIndex (SLkFpT p d k) = p ^ (d ^ 2 - 1) ∧
      (SLkFpT p d k).index = p ^ ((d ^ 2 - 1) * (k - 1))) ∧
    IsFpTStandard p (d ^ 2 - 1) (SL1FpT p d) ∧
    IsFpTAnalytic p (d ^ 2 - 1) (SL1FpT p d) ∧
    IsTopFG (SL1FpT p d) ∧
    augGrowthRate p (SL1FpT p d) = 1 ∧
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ENNReal.ofReal (Real.exp (c₁ * Real.sqrt (n : ℝ))) ≤ augCodim p (SL1FpT p d) n ∧
      augCodim p (SL1FpT p d) n ≤ ENNReal.ofReal (Real.exp (c₂ * Real.sqrt (n : ℝ)))) ∧
    (∀ C D : ℕ, ∃ n : ℕ, 1 ≤ n ∧ ((C * n ^ D : ℕ) : ENNReal) < augCodim p (SL1FpT p d) n) := by
 obtain⟨a,no,i,o,-⟩:=s4_m hp hd;obtain⟨m,e⟩:=s4_w (p:=p) (d:=d) hp
 obtain⟨l,-,j,-⟩:=s4_e p d;have ri:∀ k,1≤k→_:=fun _=>s4_x hp hd;have c:∀ k,1≤k→_:=fun _=>s4_y hp hd
 have f:IsFpTStandard p (d^2-1) (SL1FpT p d):=⟨a,_,l,no,fun k _=>j k,ri,m,e,i,.inl ⟨_,by
  split_ifs<;>omega,c⟩⟩
 have g:1≤d^2-1:=Nat.sub_pos_of_lt (by nlinarith);have n:=s4_s f
 obtain⟨q,-,-,se⟩:=fpT_analytic_dichotomy_and_stretched_exp hp g n
 obtain⟨b,gr⟩:=q.resolve_right fun h=>h.1 (s4_K hp g a _ l no (fun k _=>j k) ri m e i c).1
 exact⟨a,fun k h=>⟨s4_x hp hd h,o k h⟩,f,n,b,gr,(se b).1,(se b).2⟩
section Slice4
open Cardinal CharTwo Fin Finset Fintype Function LinearMap Matrix Module Multiplicative Nat
open PowerSeries QuotientGroup Subgroup Submodule
private theorem s4_C {p} {G} [Group G] [TopologicalSpace G] (g : G) :
 groupLike p G g - 1 ∈ augIdeal p G :=by
 change finiteAugmentation p (G⧸(topOpenNormal G).1) (MonoidAlgebra.single _ 1-1)=0
 simp[finiteAugmentation]
private theorem s4_I {p k} {G} [Group G] [TopologicalSpace G] {g : G}
 (e : g ∈ zassenhausSubgroup p G k) (N : OpenNormalSubgroup G) :
 (mk g : G ⧸ N.1) ∈ finiteZassenhaus p (G ⧸ N.1) k :=by
 let c:CompletedGroupAlgebra p G →+* _:=⟨⟨⟨(·.1 N),rfl⟩,fun _ _=>rfl⟩,rfl,fun _ _=>rfl⟩
 exact Nat.rec (motive:=fun m=>∀ x∈augIdeal p G^m,c x∈finiteAugIdeal p (G⧸N.1)^m)
  (by simp[Submodule.pow_zero]) (fun _ d _ h=>by
   rw[Submodule.pow_succ]at h ⊢;exact Submodule.mul_induction_on h
    (fun u a v b=>map_mul c u v▸mul_mem_mul (d u a)
     ((show finiteAugmentation p _ (MonoidAlgebra.mapDomain (openNormalTransition N (topOpenNormal
       G) le_top) (v.1 N))=
      finiteAugmentation p _ (v.1 N)from MonoidAlgebra.induction_linear (v.1 N) (by simp)
       (fun _ _ x y=>by simp[MonoidAlgebra.mapDomain_add,x,y])
       fun _ _=>by simp[MonoidAlgebra.mapDomain_single,finiteAugmentation]).symm.trans
      ((congrArg (finiteAugmentation p _) (v.2 N (topOpenNormal G) le_top)).trans b)))
    fun x y a b=>map_add c x y▸add_mem a b) k _ e
private theorem s4_X {p d k} (e : p.Prime) (i : 2 ≤ d) (h : 1 ≤ k) :
 SLkFpT p d ((if d = 2 ∧ p = 2 then 2 else 1) * (k - 1) + 1) ≤zassenhausSubgroup p (SL1FpT p d) k :=
 Nat.rec (by simp) (fun m c _=>m.eq_zero_or_pos.elim (by
   rintro rfl g _;change groupLike p _ g-1∈augIdeal p _^1
   rw[Submodule.pow_one];exact s4_C g) fun f=>
   ((by
    set s:=if d=2∧p=2 then 2 else 1;cases m<;>[omega;(dsimp;ring)] :
    _*m+1=(if d=2∧p=2 then 2 else 1)*(m-1)+1+(if d=2∧p=2 then 2 else 1))▸s4_y e i
     succ_pos').trans
   (commutator_le.2 fun a _ b j=>s4_E (augmentation p _) (groupLike p _) (s4_C a) (c f j))) k h
private theorem s4_P {p d k K} (o : k ≤ K) {g : SL1FpT p d} :
 have :=(s4_e p d).2.1 K
 (mk g:SL1FpT p d⧸SLkFpT p d K)∈finiteZassenhaus p (SL1FpT p d⧸SLkFpT p d K) k →
  g∈SLkFpT p d k:=fun E=>by
 have:=(s4_e p d).2.1 K;let q:=Ideal.Quotient.mk (Ideal.span {(X:(ZMod p)⟦X⟧)^k})
 have s:∀ f,q f=0↔X^k∣f:=fun _=>Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
 let J:=Ideal.span {q X}
 let c:=MonoidAlgebra.liftNCRingHom ((scalar (Fin d)).comp (q.comp C))
  (lift _ ⟨⟨fun x:SL1FpT p d=>x.1.1.map q,Matrix.ext fun i j=>(s4_q q i j).symm⟩,
   fun x y=>Matrix.ext fun i j=>by change q ((x.1.1*y.1.1) i j)=_;simp[mul_apply]⟩
   fun x h=>Matrix.ext fun i j=>sub_eq_zero.1<|by
    simpa[←s4_q q]using(s _).2 ((pow_dvd_pow _ o).trans (s4_c.1 h i j)))
  fun _ _=>scalar_commute _ (Commute.all _) _
 have n:∀ x:SL1FpT p d,∀ i j,c (s4_a (mk x)-1) i j=q ((x.1.1-1) i j):=fun x i j=>by
  have e:c (s4_a (mk x))=x.1.1.map q:=(MonoidAlgebra.liftNCRingHom_single _ _ _ (mk x) 1).trans (by
   simp;rfl)
  rw[map_sub,map_one,e,Matrix.sub_apply,map_apply,s4_q q,←map_sub,←Matrix.sub_apply]
 have A:∀ z∈finiteAugIdeal p _,∀ i j,c z i j∈J:=fun z (h:_=0)=>by
  suffices ∀ i j,c (z-MonoidAlgebra.singleOneRingHom (finiteAugmentation p _ z)) i j∈J by
   simpa[h]using this
  refine MonoidAlgebra.induction_linear z (by simp) (fun _ _ a b i j=>by
   simpa[add_sub_add_comm]using add_mem (a i j) (b i j)) fun y r i j => ?_
  obtain⟨x,rfl⟩:=mk_surjective y;obtain⟨w,D⟩:=s4_c.1 ((s4_e p d).1.symm▸trivial:x∈SLkFpT p d 1) i j
  have F:c (MonoidAlgebra.singleOneRingHom r)=scalar (Fin d) (q (C r)):=by simp[c]
  have:c (r•(s4_a (mk x)-1)) i j∈J:=by
   rw[s4_r,map_mul];change(c _*c _) i j∈J;rw[F,scalar_apply,diagonal_mul,n,D,pow_one,map_mul]
   exact J.mul_mem_left _ (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl))
  simpa[finiteAugmentation,s4_a,smul_sub,s4_r r 1]using this
 have t:=Nat.rec (motive:=fun m=>∀ z∈finiteAugIdeal p _^m,∀ i j,c z i j∈J^m)
  (by simp[Submodule.pow_zero,Ideal.one_eq_top])
  (fun _ B _ h=>by
   rw[Submodule.pow_succ]at h ⊢;exact Submodule.mul_induction_on h (fun u a v b i j=>by
     rw[map_mul,mul_apply];exact sum_mem fun l _=>mul_mem_mul (B u a i l) (A v b l j))
    fun _ _ a b i j=>by simpa using add_mem (a i j) (b i j)) k _ E
 exact s4_c.2 fun i j=>(s _).1<|n g i j▸(Submodule.mem_bot _).1
  ((by simp[J,Ideal.span_singleton_pow,←map_pow,(s _).2 dvd_rfl]:J^k=⊥)▸t i j)
private theorem s4_J {p d r K₀} (D : p.Prime) (R : 2 ≤ d) (J : 1 ≤ K₀)
 (B : SL1FpT p d →* (Fin r → Multiplicative (ZMod p))) (g : Fin r → SL1FpT p d)
 (H : ∀ i j, B (g i) j = if j = i then ofAdd 1 else 1) (FM : SLkFpT p d K₀ ≤ B.ker)
 (hD : ∀ K, K₀ ≤ K → have := (s4_e p d).2.1 K
  B.ker ≤ (finiteZassenhaus p (SL1FpT p d ⧸ SLkFpT p d K) 2).comap (mk' _)) :
 augCodim p (SL1FpT p d) 2 = ((r + 1 : ℕ) : ENNReal) ∧
  zassenhausSubgroup p (SL1FpT p d) 2 ≤ B.ker :=by
 classical
 have:Fact p.Prime:=⟨D⟩;obtain⟨P,no,O,G,hl⟩:=s4_m D R;have F:=(s4_e p d).2.1
 have S:∀ K,1≤K→have:=F K;Finite (_⧸SLkFpT p d K):=fun K h =>have:=F K
  finite_of_card_ne_zero ((index_eq_card _).symm.trans (G K h)▸pow_ne_zero _ D.ne_zero)
 have I:∀{Q:Type} [Group Q] (E:Q →* Multiplicative (ZMod p)),
  ∃ δ:MonoidAlgebra (ZMod p) Q →ₗ[ZMod p] ZMod p,(∀ a c,δ (.single a c)=c*toAdd (E a))∧
   ∀ z∈finiteAugSubmodule p Q 2,δ z=0:=fun{Q} _ E=>by
  let f:=MonoidAlgebra.liftNC (AddMonoidHom.id (ZMod p)) fun a=>toAdd (E a)
  have M:∀ a c,f (.single a c)=c*toAdd (E a):=MonoidAlgebra.liftNC_single _ _
  let n:=finiteAugmentation p Q
  exact⟨⟨f.toAddHom,fun c w=>show f (c•w)=c*f w from MonoidAlgebra.induction_linear w (by simp)
   (fun _ _ a b=>by simp[a,b,mul_add]) fun _ _=>by simp[M,mul_assoc]⟩,M,fun z h=>by
   change z∈finiteAugIdeal p Q^2 at h;rw[Submodule.pow_succ,Submodule.pow_one]at h
   exact Submodule.mul_induction_on h (fun x a y b=>show f (x*y)=0 by
    rw[show f (x*y)=n x*f y+n y*f x from MonoidAlgebra.induction_linear x (by simp)
     (fun _ _ u v=>by simp[add_mul,u,v];ring) fun _ _=>MonoidAlgebra.induction_linear y (by simp)
      (fun _ _ u v=>by simp[mul_add,u,v];ring) fun _ _=>by
       simp[MonoidAlgebra.single_mul_single,M,toAdd_mul,n,finiteAugmentation];ring,
     (a:n x=0),(b:n y=0)];simp) fun _ _ (a:f _=0) (b:f _=0)=>(f.map_add _ _).trans (by
      rw[a,b,add_zero])⟩
 have Y:Module.rank (ZMod p) (Fin (r+1)→ZMod p)≤((r+1:ℕ):Cardinal):=
  Module.rank_def (ZMod p) (Fin (r+1)→ZMod p)▸ciSup_le fun⟨s,E⟩=>by
   let _:=ofFinite s
   have le:=card_le_of_injective (fun c:s→ZMod p=>∑ x,c x•x.1) fun a b e=>
    funext fun x=>sub_eq_zero.1<|linearIndependent_iff'.1 E univ (a-b)
     (by simpa[sub_smul,sum_sub_distrib,sub_eq_zero]using e) x (mem_univ x)
   simp only[Fintype.card_fun,ZMod.card,Fintype.card_fin]at le
   exact(Cardinal.mk_fintype s).trans_le ((Nat.cast_le (α:=Cardinal)).2 ((Nat.pow_le_pow_iff_right
    D.one_lt).1 le))
 have:=F K₀;have:=S K₀ J;set l:=SL1FpT p d⧸SLkFpT p d K₀
 choose δ G T using fun t:Fin r=>I ((Pi.evalMonoidHom _ t).comp (lift _ B FM))
 refine⟨(augCodim_eq_iSup_of_isTopFG P (SL1FpT_all_dp_theorem D R).2.2.2.2.1 2).trans<|
  le_antisymm (iSup_le fun N=>?_) ?_,fun x m=>funext fun t=>toAdd.injective<|by
   have z:=T t _ (s4_I m ⟨_,no K₀ J⟩)
   change δ t (.single (mk x) 1 - .single 1 1)=0 at z;simpa[G]using z⟩
 · obtain⟨k,P,E⟩:=O N.1 N.2.2 N.1.one_mem;let K:=max k K₀
   have:=F K;have:=S K (P.trans (le_max_left _ _))
   set Q:=SL1FpT p d⧸SLkFpT p d K;let A:=mk' (SLkFpT p d K);let o:=(finiteAugSubmodule p Q 2).mkQ
   have O:∀ x y:Q,o (s4_a (x*y)-1)=o (s4_a x-1)+o (s4_a y-1):=fun x y=>
    (Submodule.Quotient.eq _).2<|show _∈finiteAugIdeal p Q^2 by
     rw[show s4_a (p:=p) (x*y)-1-(s4_a x-1+(s4_a y-1))=(s4_a x-1)*(s4_a y-1)by
      simp only[map_mul,mul_sub,sub_mul,mul_one,one_mul];abel,Submodule.pow_succ,Submodule.pow_one]
     exact mul_mem_mul (s4_k x) (s4_k y)
   let b:Fin (r+1)→_:=Fin.cases (o 1) fun t=>o (s4_a (A (g t))-1)
   let W:=span (ZMod p) (Set.range b)
   have V:Surjective (Fintype.linearCombination (ZMod p) b):=
    (span_range_eq_top_iff_surjective_fintypeLinearCombination _ _).1<|top_unique fun q _=>
     Quotient.inductionOn q fun z=>MonoidAlgebra.induction_linear z W.zero_mem (fun _ _ a b=>add_mem
       a b) fun q c=>
      Quotient.inductionOn q fun y=>by
       obtain⟨w,U,F⟩:=(s4_n D B g H).2.1 (B y)
       have Z:o (s4_a (A w)-1)∈W:=closure_induction
        (by rintro _ ⟨t,rfl⟩;exact subset_span ⟨t.succ,rfl⟩) (by simp[o])
        (fun u v _ _ x y=>by rw[map_mul,O];exact add_mem x y)
        (fun u _ x=>eq_neg_of_add_eq_zero_left ((O (A u⁻¹) (A u)).symm.trans (by simp))▸neg_mem x) U
       have z0:o (s4_a (A (w⁻¹*y))-1)=0:=(Submodule.Quotient.mk_eq_zero _).2 (hD K (le_max_right _
        _) (by simp[F]))
       change o (.single (A y) c)∈W;rw[show MonoidAlgebra.single (A y) c=c•1+c•(s4_a (A y)-1)by
        simp[s4_a,smul_sub,s4_r],map_add,map_smul,map_smul,←mul_inv_cancel_left w
         y,map_mul,O,z0,add_zero]
       exact add_mem (W.smul_mem c (subset_span ⟨0,rfl⟩)) (W.smul_mem c Z)
   exact Nat.cast_le.2<|(s4_u D (QuotientGroup.map _ _ (.id _) ((hl k K P (le_max_left _ _)).trans
    E)) (Quotient.ind (⟨mk ·,rfl⟩)) le_rfl).trans<|finrank_le_of_rank_le
    ((rank_le_of_surjective _ V).trans Y)
 · let n:MonoidAlgebra (ZMod p) l →ₗ[ZMod p] ZMod p:=⟨(finiteAugmentation p l).toAddHom,
    fun _ _=>show finiteAugmentation p l _=_ by simp[s4_r,finiteAugmentation]⟩
   let L:=liftQ (finiteAugSubmodule p l 2) (LinearMap.pi (Fin.cases (motive:=fun _=>_ →ₗ[ZMod p]
     ZMod p) n δ))
    fun z h=>LinearMap.mem_ker.2<|funext<|Fin.cases (show n z=0 from Ideal.pow_le_self (by omega) h)
     (T · z h)
   have:=s4_R p 2 l
   refine(Nat.cast_le.2 ((toNat_natCast (r+1)).symm.trans_le (toNat_le_toNat
    ((le_rank_iff.2 ⟨_,Pi.linearIndependent_single_one _ _⟩).trans
      (rank_le_of_surjective L fun v=>⟨Submodule.Quotient.mk (.single 1 (v 0)+∑ i,v
      i.succ•(s4_a (mk (g i))-1)),
     funext<|Fin.cases (by
      simp only[L,liftQ_apply,pi_apply,Fin.cases_zero,map_add,map_sum,map_smul,
       smul_eq_mul,show ∀ i,n (s4_a (mk (g i))-1)=0 from fun _=>s4_k _]
      simp[n,finiteAugmentation]) fun t=>by
      have E:∀ i,δ t (s4_a (mk (g i))-1)=if t=i then 1 else 0:=fun i=>by
       change δ t (.single (mk (g i)) 1 - .single 1 1)=_
       rw[map_sub,G,G,map_one,toAdd_one,mul_zero,sub_zero,one_mul]
       change toAdd (B (g i) t)=_;rcases eq_or_ne t i with rfl|h<;>[simp[H];simp[H,h]]
      simp only[L,liftQ_apply,pi_apply,Fin.cases_succ,map_add,map_sum,map_smul,smul_eq_mul,E]
      simp[G]⟩))
    ((rank_le_card _ _).trans_lt (lt_aleph0_of_finite _))))).trans
    (le_iSup (fun N:OpenNormalSubgroup _=>(finiteAugCodim p (_⧸N.1) 2:ENNReal)) ⟨_,no K₀ J⟩)
private theorem s4_0 : ∃ (k : SL1FpT 2 2 →* (Fin 5 → Multiplicative (ZMod 2)))
 (l : Fin 5 → SL1FpT 2 2), SLkFpT 2 2 3 ≤ k.ker ∧(∀ i j, k (l i) j = if j = i then ofAdd 1 else 1) ∧
  ∀ g ∈ k.ker, g ∈ SLkFpT 2 2 3 ∨ (l 0 ^ 2)⁻¹ * g ∈ SLkFpT 2 2 3 :=by
 have B:=prime_two;have:Fact (Nat.Prime 2):=⟨B⟩;have F:=@add_self_eq_zero (ZMod 2) _ _
 have v:∀ g,g∈SLkFpT 2 2 1:=fun _=>(s4_e 2 2).1.symm▸trivial
 let c:=fun(g:SL1FpT 2 2) r i j=>coeff r ((g.1.1-1) i j)
 have A:∀ g,c g 1 1 1=c g 1 0 0:=fun g=>
  CharTwo.add_eq_zero.1 (by simpa[c,sum_univ_two,add_comm]using s4_W le_rfl (v g))
 let w:=fun g=>![c g 1 0 0,c g 1 0 1,c g 1 1 0,
  c g 2 0 1+c g 1 0 0*c g 1 0 1,c g 2 1 0+c g 1 0 0*c g 1 1 0]
 have G:∀(g h:SL1FpT 2 2) (a:Fin 2),let b:=1-a
  c (g*h) 2 a b+c (g*h) 1 0 0*c (g*h) 1 a b =
   c g 2 a b+c g 1 0 0*c g 1 a b+(c h 2 a b+c h 1 0 0*c h 1 a b):=fun g h a=>by
  have e:c (g*h) 2 a (1-a)=c g 2 a (1-a)+c h 2 a (1-a)+
   (c g 1 a 0*c h 1 0 (1-a)+c g 1 a 1*c h 1 1 (1-a)):=by
   dsimp only[c];rw[show(g*h).1.1-1=g.1.1-1+(h.1.1-1)+(g.1.1-1)*(h.1.1-1)by
    change g.1.1*h.1.1-1=_;noncomm_ring]
   simp only[Matrix.add_apply,map_add,mul_apply,sum_univ_two,coeff_mul,
    sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ,sum_range_zero,zero_add,Nat.sub_self,
    coeff_zero_eq_constantCoeff,s4_h.1 g.2,s4_h.1 h.2,zero_mul,mul_zero,add_zero]
  have H:∀ i j,c (g*h) 1 i j=c g 1 i j+c h 1 i j:=s4_l le_rfl (v g) (v h);dsimp only;rw[e,H,H]
  have u:=F (c g 1 0 0*c h 1 a (1-a)+c g 1 a (1-a)*c h 1 0 0)
  fin_cases a<;>simp only[Fin.isValue,zero_eta,Fin.mk_one,sub_zero,sub_self,A g,A h]at u ⊢
   <;>linear_combination u
 let k:SL1FpT 2 2 →*(Fin 5→Multiplicative (ZMod 2)):=⟨⟨fun g t=>ofAdd (w g t),funext fun t=>by
   fin_cases t<;>simp[w,c,show(1:SL1FpT 2 2).1.1=1 from rfl]⟩,
   fun g h=>funext fun t=>(congrArg ofAdd (by
    fin_cases t<;>[exact s4_l le_rfl (v g) (v h) 0 0;exact s4_l le_rfl (v g) (v h) 0 1;exact s4_l
     le_rfl (v g) (v h) 1 0;exact G g h 0;exact G g h 1])).trans (ofAdd_add _ _)⟩
 have o:(0:Fin 2)≠1:=by omega
 have E:constantCoeff (X:(ZMod 2)⟦X⟧)=0:=by simp
 have I:=s4_g (p:=2) one_le_two dvd_rfl
 let l:Fin 5→SL1FpT 2 2:=![s4_d o (s4_j X E) (by change constantCoeff (1+_)=1;simp),
  s4_b o X E,s4_b o.symm X E,s4_b o (X^2) I,s4_b o.symm (X^2) I]
 have J:SLkFpT 2 2 3≤k.ker:=fun g m=>funext fun t=>congrArg ofAdd<|by
  have f:∀ r<3,∀ i j,c g r i j=0:=fun r h i j=>s4_i.1 m i j r h
  fin_cases t<;>simp[w,f 1 (by omega),f 2 (by omega)]
 have y:∀ i j,k (l i) j=if j=i then ofAdd 1 else 1:=fun i j=>by
  fin_cases i<;>fin_cases j<;>simp[k,w,l,c,s4_d,s4_b,s4_j,coeff_X]
 let z:=l 0^2
 have K:z∈k.ker:=funext fun _=>by change k (l 0^2) _=1;rw[sq,map_mul];exact congrArg ofAdd (F _)
 have z3:z∉SLkFpT 2 2 3:=fun m=>one_ne_zero (α:=ZMod 2)<|by
  have e:(z.1.1-1) 0 0=X^2:=by
   rw[Matrix.sub_apply];change((l 0^2).1.1) 0 0-1=_;rw[sq];change((l 0).1.1*(l 0).1.1) 0 0-1=_
   simp[l,s4_d,s4_j,←sq,s4_p B C (.one_left X)]
  simpa[e]using(s4_i.1 m 0 0 2 (by omega)).symm
 exact⟨k,l,J,y,fun g L=>by_contra fun h=>by
  push Not at h;let N:=(SLkFpT 2 2 3).subgroupOf k.ker;have:=((s4_e 2 2).2.1 3).subgroupOf k.ker
  have M:Nat.card (k.ker⧸N)=2:=(index_eq_card N).symm.trans<|by
   have:=relIndex_mul_index J
   rw[(s4_n B k l y).2.2.2,(s4_m (p:=2) (d:=2) B le_rfl).2.2.2.1 3 (by omega)]at this
   change(SLkFpT 2 2 3).relIndex k.ker=2;omega
  have:Finite (k.ker⧸N):=finite_of_card_ne_zero (by omega);let _:=ofFinite (k.ker⧸N)
  let t:Fin 3→k.ker:=![1,⟨z,K⟩,⟨g,L⟩]
  have le:=card_le_of_injective (fun i=>mk (s:=N) (t i)) fun i j e=>by
   have q:((t i)⁻¹*t j).1∈SLkFpT 2 2 3:=(QuotientGroup.eq (s:=N)).1 e
   have D:∀{x},x∉SLkFpT 2 2 3→x⁻¹∉SLkFpT 2 2 3:=fun u m=>u (by simpa using inv_mem m)
   have:∀ x∈({z,g,z⁻¹*g,z⁻¹,g⁻¹,g⁻¹*z}:Set _),x∉SLkFpT 2 2 3:=by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl);exacts [z3,h.1,h.2,D z3,D h.1,by
     simpa[mul_inv_rev]using D h.2]
   by_contra n;exact this _ (by fin_cases i<;>fin_cases j<;>simp[t]at n ⊢) q
  rw[Fintype.card_fin,←card_eq_fintype_card,M]at le;omega⟩
private theorem s4_V {R} [Ring R] (a : ZMod 2 →+* R) (I : Ideal R) {x : R}
 (h : x - 1 ∈ I) : x ^ 2 - 1 ∈ I ^ 2 :=by
 have e:=s4_p prime_two a (.one_right (x-1));rw[sub_add_cancel,one_pow]at e
 rw[show x^2-1=(x-1)*(x-1)by rw[e,sq];abel,Submodule.pow_succ,Submodule.pow_one]
 exact mul_mem_mul h h
private theorem s4_S {p d n} (a : p.Prime) (c : 2 ≤ d) (f : Fin n → SL1FpT p d) (e : Injective f)
 (h : ∀ u, ∃ w ∈ Subgroup.closure (Set.range f), w⁻¹ * u ∈ SLkFpT p d ((if d = 2 ∧ p = 2 then 2 else
  1) + 1)) :
 ∃ S : Finset (SL1FpT p d), S.card = n ∧ _root_.closure ((Subgroup.closure (S : Set (SL1FpT p d)) :
  Subgroup (SL1FpT p d)) : Set (SL1FpT p d)) = Set.univ :=by
 classical
 obtain⟨P,o,b,-,l⟩:=s4_m a c
 exact⟨univ.image f,by
  simp[card_image_of_injective _ e],
  s4_N P.2.1 _ (s4_e _ _).1 o l (s4_w a).1 b (fun _=>s4_y a c) _ (by simpa using h)⟩
end Slice4
/-- Zassenhaus series and rank of SL1FpT p d. -/
theorem SL1FpT_zassenhaus_and_exceptional_22 :
    (∀ p d : ℕ, Nat.Prime p → 2 ≤ d → ¬ (d = 2 ∧ p = 2) →
      (∀ k : ℕ, 1 ≤ k →
        zassenhausSubgroup p (SL1FpT p d) k = SLkFpT p d k ∧
        zassenhausDim p (SL1FpT p d) k = d ^ 2 - 1) ∧
      augCodim p (SL1FpT p d) 2 = (d ^ 2 : ENNReal) ∧
      (∃ S : Finset (SL1FpT p d), S.card = d ^ 2 - 1 ∧
        closure ((Subgroup.closure (S : Set (SL1FpT p d)) : Subgroup (SL1FpT p d)) :
          Set (SL1FpT p d)) = Set.univ) ∧
      (∀ S : Finset (SL1FpT p d),
        closure ((Subgroup.closure (S : Set (SL1FpT p d)) : Subgroup (SL1FpT p d)) :
          Set (SL1FpT p d)) = Set.univ → d ^ 2 - 1 ≤ S.card)) ∧
    ((∀ k : ℕ, 1 ≤ k →
        SLkFpT 2 2 (2 * k - 1) ≤ zassenhausSubgroup 2 (SL1FpT 2 2) k ∧
        zassenhausSubgroup 2 (SL1FpT 2 2) k ≤ SLkFpT 2 2 k) ∧
      zassenhausDim 2 (SL1FpT 2 2) 1 = 5 ∧
      augCodim 2 (SL1FpT 2 2) 2 = 6 ∧
      (∃ S : Finset (SL1FpT 2 2), S.card = 5 ∧
        closure ((Subgroup.closure (S : Set (SL1FpT 2 2)) : Subgroup (SL1FpT 2 2)) :
          Set (SL1FpT 2 2)) = Set.univ) ∧
      (∀ S : Finset (SL1FpT 2 2),
        closure ((Subgroup.closure (S : Set (SL1FpT 2 2)) : Subgroup (SL1FpT 2 2)) :
          Set (SL1FpT 2 2)) = Set.univ → 5 ≤ S.card) ∧
      IsTopFG (SL1FpT 2 2) ∧
      augGrowthRate 2 (SL1FpT 2 2) = 1) := by
 classical
 have D:∀{p d K:ℕ},p.Prime→2≤d→have:=(s4_e p d).2.1 K
  SLkFpT p d (1+if d=2∧p=2 then 2 else 1)≤(finiteZassenhaus p (SL1FpT p d⧸SLkFpT p d K) 2).comap
   (QuotientGroup.mk' _):=
  fun{p d K} c n=>by
   have:=(s4_e p d).2.1 K;let r:=QuotientGroup.mk' (SLkFpT p d K)
   exact(s4_y c n le_rfl).trans<|Subgroup.commutator_le.2 fun a _ b _=>by
    change s4_a (r a*r b*(r a)⁻¹*(r b)⁻¹)-1∈finiteAugIdeal p _^(1+1)
    exact s4_E (finiteAugmentation p (SL1FpT p d⧸SLkFpT p d K)) s4_a (s4_k _) (by
     rw[Submodule.pow_one];exact s4_k _)
 refine⟨fun p d c n ne=>?_,?_⟩
 · obtain⟨t,no,-,-,-⟩:=s4_m c n;have H:=(s4_e p d).1
   have o:∀ k,1≤k→zassenhausSubgroup p (SL1FpT p d) k=SLkFpT p d k:=fun k h =>
    le_antisymm (fun _ m=>s4_P le_rfl (s4_I m ⟨_,no k h⟩))
     (by simpa[if_neg ne,Nat.sub_add_cancel h]using s4_X c n h)
   obtain⟨J,g,L,G⟩:=s4_Q (p:=p) (d:=d) c n le_rfl
   let j:=J.comp ⟨⟨fun x=>⟨x,H.symm▸trivial⟩,rfl⟩,fun _ _=>rfl⟩
   let f:Fin (d^2-1)→SL1FpT p d:=fun i=>(g i).1;obtain⟨B,A,y,-⟩:=s4_n c j f G
   have l:j.ker=SLkFpT p d 2:=Subgroup.ext fun x=>SetLike.ext_iff.1 L ⟨x,H.symm▸trivial⟩
   exact⟨fun k h=>⟨o k h,by simp[zassenhausDim,o k h,o _ k.succ_pos,s4_x c n h,Nat.log_pow
     c.one_lt]⟩,
    (by exact_mod_cast Nat.sub_add_cancel (by nlinarith:1≤d^2):((d^2-1+1:ℕ):ENNReal)=d^2)▸(s4_J c n
     one_le_two j f G l.symm.le fun K _=>by simpa[l,if_neg ne]using D (K:=K) c n).1,
    s4_S c n f B (fun u=>let⟨w,m,e⟩:=A (j u);⟨w,m,by simp[if_neg ne,←l,e]⟩),
    s4_G c t.2.1 j (l▸(no 2 one_le_two).2) y⟩
 · have c:=Nat.prime_two;obtain⟨t,no,-,-,-⟩:=s4_m (p:=2) (d:=2) c le_rfl
   obtain⟨-,-,-,-,O,gr,-⟩:=SL1FpT_all_dp_theorem c le_rfl;have N:=(s4_e 2 2).2.1
   have o:∀ k,1≤k→SLkFpT 2 2 (2*k-1)≤zassenhausSubgroup 2 (SL1FpT 2 2) k ∧
    zassenhausSubgroup 2 (SL1FpT 2 2) k≤SLkFpT 2 2 k:=fun k h =>
    ⟨by
     simpa[show 2*(k-1)+1=2*k-1 by omega]using s4_X c le_rfl h,
     fun _ m=>s4_P le_rfl (s4_I m ⟨_,no k h⟩)⟩
   obtain⟨j,v,I,s,F⟩:=s4_0;obtain⟨B,A,y,M⟩:=s4_n c j v s;let z:=v 0^2
   obtain⟨P,E⟩:=s4_J c le_rfl (by omega) j v s I fun K _=>by
    have:=N K;let r:=QuotientGroup.mk' (SLkFpT 2 2 K)
    exact fun g m=>(F g m).elim (D c le_rfl ·) fun h=>mul_inv_cancel_left z g ▸
     mul_mem (show s4_a (r z)-1∈_ by
      rw[map_pow,map_pow];exact s4_V MonoidAlgebra.singleOneRingHom _ (s4_k _)) (D c le_rfl h)
   have Q:=E.antisymm fun g m=>(F g m).elim ((o 2 one_le_two).1 ·) fun h=>mul_inv_cancel_left z g ▸
    mul_mem (show groupLike 2 _ z-1∈_ by
     rw[map_pow];exact s4_V (completedScalarHom 2 _) _ (s4_C _)) ((o 2 one_le_two).1 h)
   exact⟨o,by
    rw[zassenhausDim,top_unique ((s4_e 2 2).1.symm.le.trans (o 1 le_rfl).1),Q,
    Subgroup.relIndex_top_right,M,Nat.log_pow c.one_lt],P,
    s4_S (p:=2) (d:=2) c le_rfl v B (fun u=>let⟨w,m,e⟩:=A (j u);(F (w⁻¹*u) (by simp[e])).elim (fun
      q=>⟨w,m,q⟩) fun q =>
     ⟨w*z,mul_mem m (pow_mem (Subgroup.subset_closure (Set.mem_range_self (0:Fin 5))) 2),by
      rwa[mul_inv_rev,mul_assoc]⟩),
    s4_G c t.2.1 j (s4_F t.2.1 I (no 3 (by omega)).2) y,O,gr⟩
/-- Group T F_p[[T]]. -/
def AddFpT (p : ℕ) : Type :=
  Multiplicative (RingHom.ker (PowerSeries.constantCoeff (R := ZMod p)))
/-- CommGroup on AddFpT p. -/
noncomputable instance instCommGroupAddFpT (p : ℕ) : CommGroup (AddFpT p) :=
  inferInstanceAs (CommGroup (Multiplicative (RingHom.ker _)))
/-- Topology on AddFpT p. -/
instance instTopologicalSpaceAddFpT (p : ℕ) : TopologicalSpace (AddFpT p) :=
  .generateFrom {S | ∃ k g, 1 ≤ k ∧
   S=(g*·)''{x | ∀ r<k,PowerSeries.coeff r (Multiplicative.toAdd x).1=0}}
/-- Group 1 + T F_p[[T]]. -/
def Mul1FpT (p : ℕ) : Type :=
  MonoidHom.ker (Units.map (PowerSeries.constantCoeff (R := ZMod p)).toMonoidHom)
/-- CommGroup on Mul1FpT p. -/
noncomputable instance instCommGroupMul1FpT (p : ℕ) : CommGroup (Mul1FpT p) :=
  inferInstanceAs (CommGroup (MonoidHom.ker (Units.map _)))
/-- Topology on Mul1FpT p. -/
instance instTopologicalSpaceMul1FpT (p : ℕ) : TopologicalSpace (Mul1FpT p) :=
  .generateFrom {S | ∃ k g, 1 ≤ k ∧
   S=(g*·)''{x:Mul1FpT p | ∀ r<k,PowerSeries.coeff r (x.1.1-1)=0}}
/-- Unitriangular part of SL1FpT p d. -/
noncomputable def unitriFpTSubgroup (p d : ℕ) : Subgroup (SL1FpT p d) where
  carrier := {M | (∀ i j,j < i→M.1.1 i j = 0) ∧ ∀ i,M.1.1 i i = 1}
  one_mem' := ⟨fun _ _ h=>Matrix.one_apply_ne h.ne',Matrix.one_apply_eq⟩
  mul_mem' {A B} a b :=
   let z {i k j} : k < i ∨ j < k→A.1.1 i k * B.1.1 k j = 0 :=
    (·.elim (fun l=>mul_eq_zero_of_left (a.1 _ _ l) _) (mul_eq_zero_of_right _<|b.1 _ _ ·))
   ⟨fun i _ h=>(Matrix.mul_apply ..).trans<|Finset.sum_eq_zero fun k _ =>
     z ((lt_or_ge k i).imp_right h.trans_le),fun i=>(Finset.sum_eq_single_of_mem i
     (Finset.mem_univ i) fun _ _ h=>z (lt_or_gt_of_ne h)).trans
     ((congrArg₂ _ (a.2 i) (b.2 i)).trans (one_mul 1))⟩
  inv_mem' {M} m :=
   let f (n) : ∀ i j : Fin d,j.1 = n→j ≤ i→M⁻¹.1.1 i j = (1 : Matrix _ _ _) i j :=
    Nat.strongRecOn n fun _ g i j e h=>(m.2 j ▸ mul_one _).symm.trans <|
     (Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun k _ q=>(lt_or_gt_of_ne q).elim
      (fun l=>mul_eq_zero_of_left ((g _ (e ▸ Fin.lt_def.1 l) i k rfl (l.le.trans h)).trans
       (Matrix.one_apply_ne (l.trans_le h).ne')) _)
      (mul_eq_zero_of_right _<|m.1 k j ·)).symm.trans <|
     congrFun (congrFun (congrArg Subtype.val (inv_mul_cancel M.1)) i) j
   ⟨fun _ _ h=>(f _ _ _ rfl h.le).trans (Matrix.one_apply_ne h.ne'),
    fun _=>(f _ _ _ rfl le_rfl).trans (Matrix.one_apply_eq _)⟩
/-- Unitriangular F_p[[T]]-group. -/
def UnitriFpT (p d : ℕ) : Type :=
  unitriFpTSubgroup p d
/-- Group on UnitriFpT p d. -/
noncomputable instance instGroupUnitriFpT (p d : ℕ) : Group (UnitriFpT p d) :=
  inferInstanceAs (Group (unitriFpTSubgroup p d))
/-- Topology on UnitriFpT p d. -/
instance instTopologicalSpaceUnitriFpT (p d : ℕ) : TopologicalSpace (UnitriFpT p d) :=
  .generateFrom {S | ∃ k g, 1 ≤ k ∧ S=(g*·)''{x:UnitriFpT p d | x.1∈SLkFpT p d k}}
section Slice4
open Fin Finset Function Matrix Multiplicative Nat PowerSeries QuotientGroup Subgroup
private theorem s4_Y {p} (d : p.Prime) : IsFpTStandard p 1 (AddFpT p) ∧ ¬ IsTopFG (AddFpT p) :=by
 have:Fact p.Prime:=⟨d⟩
 let F:ℕ→Subgroup (AddFpT p):=fun k=>⟨⟨⟨{x|∀ r<k,coeff r (toAdd x).1=0},
  fun a b r h=>by change coeff r (_+_)=0;simp[a r h,b r h]⟩,fun _ _=>map_zero _⟩,
  fun a r h=>by change coeff r (-_)=0;simp[a r h]⟩
 exact s4_H d F (top_unique fun x _ r h=>by
   rw[Nat.lt_one_iff.1 h,coeff_zero_eq_constantCoeff];exact(toAdd x).2)
  (fun _ _=>inferInstance) (fun _ _ _ x r h=>x r (Nat.lt_succ_of_lt h))
  (fun k j=>s4_U ⟨⟨fun x=>ofAdd (coeff k (toAdd x.1).1),by change ofAdd (coeff k 0)=1;simp⟩,
   fun _ _=>by change ofAdd (coeff k (_+_))=_;simp[ofAdd_add]⟩
   ⟨ofAdd ⟨X^k,s4_g j dvd_rfl⟩,X_pow_dvd_iff.1 dvd_rfl⟩ (by change ofAdd (coeff k (X^k))=_;simp)
   fun x=>⟨fun h r l=>(Nat.lt_succ_iff_lt_or_eq.1 l).elim (x.2 r) (by
     rintro rfl;exact ofAdd.injective h),
    fun h=>congrArg ofAdd (h k k.lt_succ_self)⟩)
  (fun _ h=>toAdd.injective<|Subtype.ext<|PowerSeries.ext fun r=>h _ r.succ_pos r r.lt_succ_self)
  (fun u f=>⟨ofAdd ⟨.mk fun r=>coeff r (toAdd (u (r+1))).1,show constantCoeff _=0 by
   rw[←coeff_zero_eq_constantCoeff,coeff_mk,coeff_zero_eq_constantCoeff];exact(toAdd (u 1)).2⟩,
   fun k _ r l=>by
    have st:coeff r (toAdd (u k)).1=coeff r (toAdd (u (r+1))).1:=le_induction rfl
     (fun c e i=>(eq_of_sub_eq_zero<|by
      have q:coeff r (-(toAdd (u c)).1+(toAdd (u (c+1))).1)=0:=f c (r.succ_pos.trans_le e) r
       (r.lt_succ_self.trans_le e)
      rwa[map_add,map_neg,neg_add_eq_sub]at q).trans i) k l
    change coeff r (-_+_)=0;simp[st]⟩)
  (fun _ _ _ _=>commutator_le.2 fun _ _ _ _=>by simp[commutatorElement_def])
  (fun _ _ _ _ r _=>by change coeff r (p•_)=0;rw[map_nsmul,nsmul_eq_mul,ZMod.natCast_self,zero_mul])
   rfl
  ⟨⟨fun g r=>ofAdd (coeff (r+1) (toAdd g).1),funext fun _=>by change ofAdd (coeff _ 0)=1;simp⟩,
   fun _ _=>funext fun _=>by change ofAdd (coeff _ (_+_))=_;simp[ofAdd_add]⟩
  (fun c=>⟨ofAdd ⟨.mk fun n=>if n=0 then 0 else toAdd (c (n-1)),by simp⟩,funext fun _=>by simp⟩)
  fun r=>⟨r+2,succ_pos',fun _ h=>congrArg ofAdd (h _ (r+1).lt_succ_self)⟩
private theorem s4_1 {p} (A : p.Prime) : IsFpTStandard p 1 (Mul1FpT p) ∧ ¬ IsTopFG (Mul1FpT p) :=by
 have:Fact p.Prime:=⟨A⟩;have d:(0:Fin 2)≠1:=by omega
 let dg:Mul1FpT p→SL1FpT p 2:=fun u=>s4_d d u.1 (congrArg Units.val u.2)
 let o:Mul1FpT p →* SL1FpT p 2:=⟨⟨dg,s4_f (Matrix.ext fun i j=>by fin_cases i<;>fin_cases j<;>rfl)⟩,
  fun u v=>s4_f<|Matrix.ext fun i j=>show(dg (u*v)).1.1 i j=((dg u).1.1*(dg v).1.1) i j by
   fin_cases i<;>fin_cases j<;>simp[dg,s4_d,mul_comm,show(u*v).1=u.1*v.1 from rfl]⟩
 let F:ℕ→Subgroup (Mul1FpT p):=fun k=>(SLkFpT p 2 k).comap o
 have t:∀{k u},u∈F k↔X^k∣u.1.1-1:=fun{_ u}=>⟨fun h=>by
   have q:_∣((dg u).1.1-1) 0 0:=s4_c.1 h 0 0
   simpa[dg,s4_d]using q,s4_A d u.1 (congrArg Units.val u.2)⟩
 let I:∀ f:(ZMod p)⟦X⟧,constantCoeff f=0→Mul1FpT p:=fun f h=>⟨s4_j f h,Units.ext (by
  change constantCoeff (1+f)=1;simp[h])⟩
 have M:∀ u:ℕ→Mul1FpT p,(∀ k,1≤k→(u k)⁻¹*u (k+1)∈F k)→∃ g,∀ k,1≤k→(u k)⁻¹*g∈F k:=fun u P=>by
  obtain⟨g,V,S⟩:=(s4_e p 2).2.2.2.2 (o∘u) fun k h=>by simpa[F,←map_inv,←map_mul]using P k h
  have G:∀ i j,i≠j→ g.1.1 i j=0:=fun i j h=>PowerSeries.ext fun r=>
   (V i j r).trans (by change coeff r ((dg (u (r+1))).1.1 i j)=0;simp[dg,s4_d,diagonal_apply_ne _
    h])
  have L:g.1.1 0 0*g.1.1 1 1=1:=by have q:=g.1.2;rwa[det_fin_two,G 0 1 d,zero_mul,sub_zero]at q
  let y:Mul1FpT p:=⟨⟨g.1.1 0 0,g.1.1 1 1,L,mul_comm (g.1.1 0 0) _▸L⟩,Units.ext (sub_eq_zero.1 (by
   simpa using s4_h.1 g.2 0 0))⟩
  exact⟨y,fun k h=>show o ((u k)⁻¹*y)∈_ by
   rw[map_mul,map_inv,show o y=g from s4_f (Matrix.ext fun i j=>
    show(dg y).1.1 i j=_ by fin_cases i<;>fin_cases j<;>simp[dg,s4_d,y,G,d,d.symm])]
   exact S k h⟩
 let D:(ZMod p)⟦X⟧ →(ZMod p)⟦X⟧:=fun f=>.mk fun n=>(n+1:ZMod p)*coeff (n+1) f
 have B:∀ n a b,coeff n (D a*b)=∑ x∈antidiagonal (n+1),↑x.1*coeff x.1 a*coeff x.2 b:=fun _ _ _=>by
  simp[coeff_mul,sum_antidiagonal_eq_sum_range_succ_mk,sum_range_succ',D,mul_assoc]
 let z:Mul1FpT p →*(ℕ→Multiplicative (ZMod p)):=
  ⟨⟨fun u r=>ofAdd (coeff (p*r) (D u.1.1*↑u.1⁻¹)),funext fun _=>by
    change ofAdd (coeff _ (D 1*1))=1;simp[D]⟩,
   fun u v=>funext fun r=>(congrArg (ofAdd∘coeff (p*r))<|by
    change D (u.1.1*v.1.1)*(↑v.1⁻¹*↑u.1⁻¹)=D u.1.1*↑u.1⁻¹+D v.1.1*↑v.1⁻¹
    rw[show D (u.1.1*v.1.1)=D u.1.1*v.1.1+D v.1.1*u.1.1 from PowerSeries.ext fun n=>by
     rw[map_add,B,B,←sum_antidiagonal_swap (f:=fun x=>_*coeff x.1 v.1.1*_),←sum_add_distrib,
      coeff_mk,coeff_mul,mul_sum]
     exact sum_congr rfl fun x h=>by
      dsimp only[Prod.fst_swap,Prod.snd_swap];rw[show(n:ZMod p)+1=((n+1:ℕ):ZMod p)by
      push_cast;rfl,←mem_antidiagonal.1 h];push_cast;ring]
    linear_combination D u.1.1*↑u.1⁻¹*v.1.mul_inv+D v.1.1*↑v.1⁻¹*u.1.mul_inv).trans (ofAdd_add _ _)⟩
 have E:∀ r,∀ u∈F (p*r+2),z u r=1:=fun r u h=>congrArg ofAdd<|
  (coeff_mul _ _ _).trans<|sum_eq_zero fun x m=>by
   have c:=X_pow_dvd_iff.1 (t.1 h) (x.1+1) (by have:=mem_antidiagonal.1 m;omega)
   simp[coeff_one]at c;simp[D,c]
 let e:ℕ→Mul1FpT p:=fun a=>I (X^(p*a+1)) (s4_g succ_pos' dvd_rfl)
 have N:∀ r a,r≤a→toAdd (z (e a) r)=if r=a then 1 else 0:=fun r a h=>by
  change coeff _ (D (1+X^(p*a+1))*(e a).1⁻¹.1)=_
  rw[show D (1+X^(p*a+1))=X^(p*a)from PowerSeries.ext fun k=>by
   simp only[D,map_add,coeff_mk,coeff_one,coeff_X_pow];split_ifs<;>simp_all]
  rcases eq_or_lt_of_le h with rfl|l
  · have q:=congrArg (constantCoeff (R:=ZMod p)) (e r).1.mul_inv
    rw[map_mul,show constantCoeff (e r).1.1=1 from congrArg Units.val (e r).2,one_mul,map_one]at q
    simpa[coeff_X_pow_mul']using q
  · simp[l.ne,coeff_X_pow_mul',mul_lt_mul_of_pos_left l A.pos]
 obtain⟨U,-,T,Q,-⟩:=s4_e p 2
 exact s4_H A F (by ext;simp[F,U]) (fun _ _=>inferInstance) (fun k _ _ m=>T k m)
  (fun k J=>s4_U (H:=F k) (K:=F (k+1)) ⟨⟨fun g=>ofAdd (coeff k (g.1.1.1-1)),by
    change ofAdd (coeff k ((1:(ZMod p)⟦X⟧)-1))=1;simp⟩,
   fun a b=>(congrArg ofAdd (by
    simpa[←map_mul,show ∀ u,(o u).1.1 0 0=u.1.1 from fun _=>rfl]using s4_l J a.2 b.2 0 0)).trans
    (ofAdd_add _ _)⟩
   ⟨I (X^k) (s4_g J dvd_rfl),t.2 (by change _∣1+_-1;simp)⟩
   (by change ofAdd (coeff k (1+X^k-1))=_;simp)
   fun x=>⟨fun h=>t.2<|X_pow_dvd_iff.2 fun r l=>(Nat.lt_succ_iff_lt_or_eq.1 l).elim (X_pow_dvd_iff.1
    (t.1 x.2) r) (by rintro rfl;exact ofAdd.injective h),fun h=>congrArg ofAdd (X_pow_dvd_iff.1 (t.1
    h) k k.lt_succ_self)⟩)
  (fun u h=>Subtype.ext<|Units.ext (congrFun (congrFun (congrArg (·.1.1) (Q (o u) h)) 0) 0))
  M (fun _ _ _ _=>commutator_le.2 fun _ _ _ _=>by simp[commutatorElement_def])
  (fun i h x m=>show o (x^p)∈_ by rw[map_pow];exact(s4_w A).2 i h _ m)
  (congrArg _<|by
   simp_rw [show ∀ k,(F k:Set (Mul1FpT p))={x|∀ r<k,coeff r (x.1.1-1)=0}from fun _=>Set.ext fun
   _=>t.trans X_pow_dvd_iff]) z
  (fun v=>by
   let u:ℕ→Mul1FpT p:=Nat.rec 1 fun a w=>w*e a^(toAdd (v a)-toAdd (z w a)).val
   obtain⟨w,O⟩:=M u fun k _=>show(u k)⁻¹*(u k*_)∈_ from inv_mul_cancel_left (u k) _ ▸
    pow_mem (t.2 (by change _∣1+_-1;simpa using pow_dvd_pow (X:(ZMod p)⟦X⟧) (by
     have:=A.pos;nlinarith:k≤p*k+1))) _
   exact⟨w,funext fun r=>(inv_mul_eq_one.1 (by simpa using E r _ (O _ succ_pos'))).symm.trans<|
    Nat.rec (motive:=fun k=>∀ s<k,z (u k) s=v s) (by simp) (fun a i s h=>toAdd.injective<|by
     have l:=Nat.lt_succ_iff.1 h;change toAdd (z (u a*_) s)=_
     simp only[map_mul,map_pow,Pi.mul_apply,Pi.pow_apply,toAdd_mul,toAdd_pow,N s a l]
     rcases eq_or_lt_of_le l with rfl|m<;>[simp[u];simp[m.ne,i s m]]) (p*r+2) r (by
      have:=A.pos;nlinarith)⟩)
  fun r=>⟨p*r+2,succ_pos',E r⟩
private theorem s4_2 {p d} (H : p.Prime) (T : 2 ≤ d) :
 IsFpTStandard p (d * (d - 1) / 2) (UnitriFpT p d) ∧ ¬ IsTopFG (UnitriFpT p d) ∧
  Group.IsNilpotent (UnitriFpT p d) :=by
 classical
 have:Fact p.Prime:=⟨H⟩;obtain⟨W,S,V,R,U⟩:=s4_e p d;obtain⟨Y,L⟩:=s4_w (p:=p) (d:=d) H
 let F:ℕ→Subgroup (UnitriFpT p d):=fun k=>(SLkFpT p d k).comap (unitriFpTSubgroup p d).subtype
 let s:Fin d:=⟨0,by omega⟩;let o:Fin d:=⟨1,by omega⟩;have w:s≠o:=by simp[s,o,Fin.ext_iff]
 have Z:Fintype.card {x:Fin d×Fin d // x.1<x.2}=d*(d-1)/2:=by
  rw[Fintype.card_congr (β:=Σ j:Fin d,Fin j.1) ⟨fun x=>⟨x.1.2,x.1.1.1,x.2⟩,
   fun y=>⟨(⟨y.2.1,y.2.2.trans y.1.2⟩,y.1),y.2.2⟩,fun _=>rfl,fun _=>rfl⟩,
   Fintype.card_sigma];simpa using(sum_univ_eq_sum_range id d).trans (sum_range_id d)
 obtain⟨st,O⟩:=s4_H (m:=d*(d-1)/2) H F (top_unique fun _ _=>show _∈SLkFpT p d 1 from W.symm▸trivial)
  (fun k _=>(S k).comap _) (fun k _ _ m=>V k m)
  (fun k K=>by
   let z:F k →*({x:Fin d×Fin d // x.1<x.2}→Multiplicative (ZMod p)):=
    ⟨⟨fun g x=>ofAdd (coeff k ((g.1.1.1.1-1) x.1.1 x.1.2)),
     funext fun _=>by change ofAdd (coeff k (((1:Matrix _ _ ((ZMod p)⟦X⟧))-1) _ _))=1;simp⟩,
     fun a b=>funext fun _=>(congrArg ofAdd (s4_l K a.2 b.2 _ _)).trans (ofAdd_add _ _)⟩
   have sj:Surjective z:=fun v=>by
    let M:Matrix (Fin d) (Fin d) _:=of fun i j=>(1:Matrix _ _ _) i j+if h:i<j then C (toAdd (v
     ⟨(i,j),h⟩))*X^k else 0
    have J:∀ i j,j < i→M i j=0:=fun _ _ h=>by simp[M,one_apply_ne h.ne',h.not_gt]
    exact⟨⟨⟨⟨⟨M,by
     rw[det_apply,sum_eq_single 1 (fun D _ hσ=>?_) (by simp)];· simp[M]
     obtain⟨a,l⟩:∃ a,a<D a:=by_contra fun h=>by
      push Not at h;exact hσ (Equiv.ext fun a=>Fin.ext ((sum_eq_sum_iff_of_le
       fun b _=>Fin.le_def.1 (h b)).1 (Equiv.sum_comp D Fin.val) a (mem_univ a)))
     rw[prod_eq_zero (f:=fun i=>M (D i) i) (mem_univ a) (J _ a l),smul_zero]⟩,
     s4_h.2 fun _ _=>by dsimp[M];split_ifs<;>simp[s4_g K (dvd_mul_left _ _)]⟩,J,fun _=>by simp[M]⟩,
     s4_c.2 fun i j=>show _∣(M-1) i j by dsimp[M];split_ifs<;>simp⟩,funext fun⟨_,h⟩=>by simp[z,M,h]⟩
   rw[relIndex,show(F (k+1)).subgroupOf (F k)=z.ker from Subgroup.ext fun g=>
    ⟨fun m=>funext fun _=>congrArg ofAdd (s4_i.1 m _ _ k k.lt_succ_self),
     fun m=>s4_i.2 fun i j r l=>(Nat.lt_succ_iff_lt_or_eq.1 l).elim (s4_i.1 g.2 i j r) (by
      rintro rfl;rcases lt_trichotomy i j with h|rfl|h
      · exact ofAdd.injective (congrFun m ⟨(i,j),h⟩)
      · change coeff _ (g.1.1.1.1 i i-(1:Matrix _ _ _) i i)=0;simp[g.1.2.2 i]
      · change coeff _ (g.1.1.1.1 i j-(1:Matrix _ _ _) i j)=0
        simp[g.1.2.1 i j h,one_apply_ne h.ne'])⟩,
    index_eq_card,Nat.card_congr (quotientKerEquivOfSurjective z sj).toEquiv,
    Nat.card_congr (Equiv.piCongrRight fun _=>toAdd)];simp[ZMod.card,Z])
  (fun g h=>Subtype.ext (R g.1 h))
  (fun u Q=>let⟨g,cf,hg⟩:=U (fun k=>(u k).1) Q
   ⟨⟨g,fun i j h=>PowerSeries.ext fun r=>by
    simp[cf,(u _).2.1 i j h],
    fun i=>PowerSeries.ext fun r=>by rw[cf,(u _).2.2 i]⟩,hg⟩)
  (fun i j x y=>commutator_le.2 fun _ a _ b=>Y i j x y (commutator_mem_commutator a b))
  (fun i x g m=>L i x g.1 m) rfl
  ⟨⟨fun g r=>ofAdd (coeff (r+1) (g.1.1.1 s o)),funext fun _=>by
    simp[show(1:UnitriFpT p d).1.1.1 s o=0 from one_apply_ne w]⟩,
   fun a b=>funext fun _=>(congrArg ofAdd<|by
    change coeff _ (∑ l,a.1.1.1 s l*b.1.1.1 l o)=_
    rw[←sum_subset (subset_univ {s,o}) fun l _ m=>by
     simp only[mem_insert,mem_singleton,not_or,Fin.ext_iff,s,o]at m
     rw[b.2.1 l o (Fin.lt_def.2 (by dsimp[o];omega)),mul_zero],sum_pair w]
    simp[a.2.2,b.2.2,add_comm]).trans (ofAdd_add _ _)⟩
  (fun c=>⟨⟨s4_b w (.mk fun n=>if n=0 then 0 else toAdd (c (n-1))) (by simp),fun i j h=>by
    simp only[s4_b,Matrix.add_apply,one_apply_ne
    h.ne',single_apply,zero_add,ite_eq_right_iff,and_imp];rintro rfl rfl;simp[Fin.lt_def,s,o]at h,
   fun i=>by simp[s4_b,show ¬(s=i∧o=i)from fun q=>w (q.1.trans q.2.symm)]⟩,funext fun _=>by
    simp[s4_b,w]⟩)
  fun r=>⟨r+2,succ_pos',fun x h=>congrArg ofAdd (by
   have q:coeff _ ((x.1.1.1-1) _ _)=0:=s4_i.1 h s o _ (r+1).lt_succ_self
   simpa[one_apply_ne w]using q)⟩
 let N:=fun c (A:Matrix (Fin d) (Fin d) ((ZMod p)⟦X⟧))=>∀ i j:Fin d,j.1 < i.1+c→A i j=0
 have G:∀{a b A B},N a A→N b B→N (a+b) (A*B):=fun{a _ _ _} u v i j _=>
  (mul_apply ..).trans<|sum_eq_zero fun t _=>(lt_or_ge t.1 (i.1+a)).elim (by simp[u i t ·]) fun
   _=>by simp[v t j (by omega)]
 have E:∀ g:UnitriFpT p d,N 1 (g.1.1.1-1):=fun g i j h=>(lt_or_eq_of_le (Nat.lt_succ_iff.1 h)).elim
  (fun l=>by simp[g.2.1 i j l,one_apply_ne (Fin.ne_of_gt l)]) fun e=>by
   cases Fin.ext e;simp[g.2.2 i]
 exact⟨st,O,d-1,top_unique fun g _=>Nat.rec
  (motive:=fun m=>m≤d-1→∀ x:UnitriFpT p d,N (d-m) (x.1.1.1-1)→x∈Subgroup.upperCentralSeries _ m)
  (fun _ _ h=>mem_bot.2<|Subtype.ext<|s4_f<|Matrix.ext fun i j=>sub_eq_zero.1 (h i j (j.2.trans_le
   (by simp))))
  (fun m P _ a u=>Subgroup.mem_upperCentralSeries_succ_iff.2 fun b=>P (by omega) _<|by
   let I:UnitriFpT p d →* Matrix _ _ _:=⟨⟨(·.1.1.1),rfl⟩,fun _ _=>rfl⟩
   change N (d-m) (I (a*b*a⁻¹*b⁻¹)-1);rw[s4_z I a b]
   exact G (a:=d-m) (b:=0) (fun i j _=>show((a.1.1.1-1)*(b.1.1.1-1)-(b.1.1.1-1)*(a.1.1.1-1)) i j=0
     by rw[Matrix.sub_apply,G u (E b) i j (by omega),G (E b) u i j (by omega),sub_self])
    fun i j l=>(a⁻¹*b⁻¹).2.1 i j (by omega))
  (d-1) le_rfl g (by simpa[Nat.sub_sub_self (one_le_two.trans T)]using E g)⟩
end Slice4
/-- Solvable F_p[[T]]-groups of infinite growth. -/
theorem fpT_solvable_infinite_augGrowthRate :
    (∀ p : ℕ, Nat.Prime p →
      IsProPGroup p (AddFpT p) ∧
      IsFpTStandard p 1 (AddFpT p) ∧
      IsFpTAnalytic p 1 (AddFpT p) ∧
      (∀ x y : AddFpT p, x * y = y * x) ∧
      Group.IsSolvable (AddFpT p) ∧
      ¬ IsTopFG (AddFpT p) ∧
      (∀ n : ℕ, 2 ≤ n → augCodim p (AddFpT p) n = ⊤) ∧
      augGrowthRate p (AddFpT p) = ⊤) ∧
    (∀ p : ℕ, Nat.Prime p →
      IsProPGroup p (Mul1FpT p) ∧
      IsFpTStandard p 1 (Mul1FpT p) ∧
      IsFpTAnalytic p 1 (Mul1FpT p) ∧
      (∀ x y : Mul1FpT p, x * y = y * x) ∧
      Group.IsSolvable (Mul1FpT p) ∧
      ¬ IsTopFG (Mul1FpT p) ∧
      (∀ n : ℕ, 2 ≤ n → augCodim p (Mul1FpT p) n = ⊤) ∧
      augGrowthRate p (Mul1FpT p) = ⊤) ∧
    (∀ p d : ℕ, Nat.Prime p → 2 ≤ d →
      IsProPGroup p (UnitriFpT p d) ∧
      IsFpTStandard p (d * (d - 1) / 2) (UnitriFpT p d) ∧
      IsFpTAnalytic p (d * (d - 1) / 2) (UnitriFpT p d) ∧
      Group.IsNilpotent (UnitriFpT p d) ∧
      Group.IsSolvable (UnitriFpT p d) ∧
      ¬ IsTopFG (UnitriFpT p d) ∧
      (∀ n : ℕ, 2 ≤ n → augCodim p (UnitriFpT p d) n = ⊤) ∧
      augGrowthRate p (UnitriFpT p d) = ⊤) := by
 have c:=@augCodim_eq_top_of_not_isTopFG;have r:=@augGrowthRate_eq_top_of_not_isTopFG
 exact⟨fun _ h=>let⟨s,n⟩:=s4_Y h;⟨s.1,s,s4_s s,mul_comm,inferInstance,n,fun _=>c s.1 n,r s.1 n⟩,
  fun _ h=>let⟨s,n⟩:=s4_1 h;⟨s.1,s,s4_s s,mul_comm,inferInstance,n,fun _=>c s.1 n,r s.1 n⟩,
  fun _ _ h d=>let⟨s,n,i⟩:=s4_2 h d;have:=i
   ⟨s.1,s,s4_s s,i,inferInstance,n,fun _=>c s.1 n,r s.1 n⟩⟩

end Mathoverflow437505

/-- Disproof of finite-index normal invariance for the augmentation growth rate `r_G` of a pro-`p`
group (Anwesh Ray, MathOverflow 437505): already at `p = 2` on the free pro-`2` group of rank `2`,
an index-`2` closed normal subgroup has `r_H = 3 ≠ 2 = r_G`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_437505.main) := by
  intro hmain
  rcases Mathoverflow437505.ray_all_three_questions_refuted Nat.prime_two with
    ⟨⟨G, iG, tG, hG, _, H, hHn, hHc, hHf, _, _, _, _, hne, _, _⟩, _, _⟩
  exact hne (@hmain 2 G iG tG hG H hHn hHc hHf)
