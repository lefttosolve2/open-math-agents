import OMAStatements.S_mo_202245
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Classification of Iterated Group Kernels for Finite Inverse Monoids (MathOverflow 202245)

This file resolves MathOverflow question 202245 (asked by user182085, April 7, 2015) by proving
the exact necessary and sufficient condition for the iterated group kernel identity
`K_V(K_W(M)) = K_{V * W}(M)` across all finite inverse monoids `M`.

For pseudovarieties `V` and `W` of finite groups, `K_V(K_W(M)) = K_{V * W}(M)` holds for every
finite inverse monoid `M` if and only if at least one of `V`, `W` is the trivial pseudovariety or
the pseudovariety of all finite groups:
1. Inverse-monoid foundations, the Preston-Wagner partial-bijection representation, and the exact
   all-group kernel theorem `K_G(M) = E(M)` for arbitrary finite inverse monoids.
2. Closure, associativity, and wreath-product characterization of the semidirect product `V * W`
   of group pseudovarieties, together with the universal forward inclusion
   `K_V(K_W(M)) <= K_{V * W}(M)` and relational-morphism kernel calculus.
3. Universal separation via the finite simple-group bridge inverse monoids `M(S, s0)` for every
   non-trivial, non-universal pair `(V, W)` (using a minimal non-`W` simple group `S`, with
   `AlternatingGroup (Fin 5)` and maximal `p`-group quotients), paired with exact equality in all
   four corner regimes.
-/

namespace Mathoverflow202245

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

/-- The trivial group pseudovariety `I`, consisting of all one-element finite groups. -/
def TrivialGroupPV : GroupPV :=
  fun G _ _ => Subsingleton G

/-- The group pseudovariety `G` of all finite groups. -/
def AllGroupPV : GroupPV :=
  fun _ _ _ => True

/-- The group pseudovariety `G_p` of all finite `p`-groups. -/
def PGroupPV (p : ℕ) : GroupPV :=
  fun G _ _ => IsPGroup p G

/-- The group pseudovariety `G_sol` of all finite solvable groups. -/
def SolvableGroupPV : GroupPV :=
  fun G _ _ => Group.IsSolvable G

/-- Predicate asserting that `V` is the trivial group pseudovariety. -/
def IsTrivialPV (V : GroupPV) : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], V G ↔ Subsingleton G

/-- Predicate asserting that `V` is the pseudovariety of all finite groups. -/
def IsAllGroupPV (V : GroupPV) : Prop :=
  ∀ (G : Type) [Group G] [Fintype G], V G

/-- The set `E(M) = {e in M | e * e = e}` of idempotents of a monoid `M`. -/
def idempotents (M : Type) [Monoid M] : Set M :=
  {e : M | e * e = e}

/-- The natural partial order on an inverse monoid `M`, given by `x <= y` if and only if
`x = e * y` for some idempotent `e in E(M)`. -/
def invMonoidLE {M : Type} [InverseMonoid M] (x y : M) : Prop :=
  ∃ e ∈ idempotents M, x = e * y

/-- A combinatorial (maximal-subgroup-trivial) inverse monoid: every element with equal domain and
range idempotents `x * x⁻¹ = x⁻¹ * x` is itself an idempotent. -/
def IsCombinatorialInv (M : Type) [InverseMonoid M] : Prop :=
  ∀ x : M, x * x⁻¹ = x⁻¹ * x → x ∈ idempotents M

/-- An aperiodic monoid: every element satisfies `x ^ (n + 1) = x ^ n` for some `n : Nat`. -/
def IsAperiodicMonoid (M : Type) [Monoid M] : Prop :=
  ∀ x : M, ∃ n : ℕ, x ^ (n + 1) = x ^ n

/-- The symmetric inverse monoid `PartBij X` of partial bijections on a type `X`, composed in
left-to-right diagram order `(f * g)(x) = (f x).bind g`. -/
structure PartBij (X : Type) : Type where
  /-- Forward partial map. -/
  toFun : X → Option X
  /-- Inverse partial map. -/
  invFun : X → Option X
  /-- Adjointness characterizing mutual partial inverses. -/
  mem_iff : ∀ x y : X, toFun x = some y ↔ invFun y = some x

/-- Extensionality for partial bijections from equality of forward and inverse maps. -/
theorem PartBij.ext {X : Type} {f g : PartBij X}
    (h₁ : f.toFun = g.toFun) (h₂ : f.invFun = g.invFun) : f = g :=
  match f, g, h₁, h₂ with
  | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl, rfl => rfl

/-- Sequential left-to-right composition of partial bijections on `X`. -/
def PartBij.comp {X : Type} (f g : PartBij X) : PartBij X where
  toFun x := Option.bind (f.toFun x) g.toFun
  invFun z := Option.bind (g.invFun z) f.invFun
  mem_iff x z :=
    ⟨fun h =>
      match hfx : f.toFun x, h with
      | some y, hgy =>
        have h1 : g.invFun z = some y := (g.mem_iff y z).mp hgy
        have h2 : f.invFun y = some x := (f.mem_iff x y).mp hfx
        Eq.trans (congrArg (fun o => Option.bind o f.invFun) h1) h2,
     fun h =>
      match hgz : g.invFun z, h with
      | some y, hfy =>
        have h1 : f.toFun x = some y := (f.mem_iff x y).mpr hfy
        have h2 : g.toFun y = some z := (g.mem_iff y z).mpr hgz
        Eq.trans (congrArg (fun o => Option.bind o g.toFun) h1) h2⟩

/-- Identity partial bijection on `X`. -/
def PartBij.id (X : Type) : PartBij X where
  toFun := some
  invFun := some
  mem_iff _ _ := ⟨fun h => congrArg some (Option.some.inj h).symm,
    fun h => congrArg some (Option.some.inj h).symm⟩

/-- Inverse of a partial bijection on `X`. -/
def PartBij.symm {X : Type} (f : PartBij X) : PartBij X where
  toFun := f.invFun
  invFun := f.toFun
  mem_iff x y := (f.mem_iff y x).symm

/-- Canonical inverse-monoid structure on the symmetric inverse monoid `PartBij X`. -/
instance instInverseMonoidPartBij (X : Type) : InverseMonoid (PartBij X) where
  mul := PartBij.comp
  one := PartBij.id X
  inv := PartBij.symm
  mul_assoc a b c := PartBij.ext
    (funext fun x => Option.bind_assoc (a.toFun x) b.toFun c.toFun)
    (funext fun z => (Option.bind_assoc (c.invFun z) b.invFun a.invFun).symm)
  one_mul a := PartBij.ext rfl
    (funext fun z => match h : a.invFun z with
      | none => Eq.trans (congrArg (Option.bind · some) h) rfl
      | some _ => Eq.trans (congrArg (Option.bind · some) h) rfl)
  mul_one a := PartBij.ext
    (funext fun x => match h : a.toFun x with
      | none => Eq.trans (congrArg (Option.bind · some) h) rfl
      | some _ => Eq.trans (congrArg (Option.bind · some) h) rfl) rfl
  mul_inv_self_mul a := PartBij.ext
    (funext fun x =>
      match h : a.toFun x with
      | none => Eq.trans (congrArg (fun o => Option.bind (Option.bind o a.invFun) a.toFun) h) rfl
      | some y =>
        Eq.trans (congrArg (fun o => Option.bind (Option.bind o a.invFun) a.toFun) h)
          (Eq.trans (congrArg (fun o => Option.bind o a.toFun) ((a.mem_iff x y).mp h)) h))
    (funext fun z =>
      match h : a.invFun z with
      | none =>
        Eq.trans (congrArg (fun o => Option.bind o (fun w => Option.bind (a.toFun w) a.invFun)) h)
          rfl
      | some x =>
        Eq.trans (congrArg (fun o => Option.bind o (fun w => Option.bind (a.toFun w) a.invFun)) h)
          (Eq.trans (congrArg (fun o => Option.bind o a.invFun) ((a.mem_iff x z).mpr h)) h))
  inv_mul_self_inv a := PartBij.ext
    (funext fun y =>
      match h : a.invFun y with
      | none =>
        Eq.trans (congrArg (fun o => Option.bind (Option.bind o a.toFun) a.invFun) h) h.symm
      | some x =>
        Eq.trans (congrArg (fun o => Option.bind (Option.bind o a.toFun) a.invFun) h)
          (Eq.trans (congrArg (fun o => Option.bind o a.invFun) ((a.mem_iff x y).mpr h))
            (Eq.trans h h.symm)))
    (funext fun x =>
      match h : a.toFun x with
      | none =>
        Eq.trans (congrArg (fun o => Option.bind o (fun w => Option.bind (a.invFun w) a.toFun)) h)
          h.symm
      | some y =>
        Eq.trans (congrArg (fun o => Option.bind o (fun w => Option.bind (a.invFun w) a.toFun)) h)
          (Eq.trans (congrArg (fun o => Option.bind o a.toFun) ((a.mem_iff x y).mp h))
            (Eq.trans h h.symm)))
  inv_unique a b hab hba :=
    have hfwd : ∀ y x : X, b.toFun y = some x ↔ a.invFun y = some x := fun y x =>
      ⟨fun hby =>
        have hba_y : Option.bind (a.toFun x) b.toFun = some x :=
          Eq.trans (congrArg (fun o => Option.bind (Option.bind o a.toFun) b.toFun) hby).symm
            (Eq.trans (congrArg (fun f => f.toFun y) hba) hby)
        match hax : a.toFun x with
        | none => False.elim (Option.some_ne_none x
            (Eq.trans (congrArg (Option.bind · b.toFun) hax).symm hba_y).symm)
        | some y' =>
          have hby' : b.toFun y' = some x :=
            Eq.trans (congrArg (fun o => Option.bind o b.toFun) hax).symm hba_y
          have hyy : y' = y := Option.some.inj
            (Eq.trans ((b.mem_iff y' x).mp hby').symm ((b.mem_iff y x).mp hby))
          (a.mem_iff x y).mp (hyy ▸ hax),
       fun hai =>
        have hax : a.toFun x = some y := (a.mem_iff x y).mpr hai
        have hab_x : Option.bind (b.toFun y) a.toFun = some y :=
          Eq.trans (congrArg (fun o => Option.bind (Option.bind o b.toFun) a.toFun) hax).symm
            (Eq.trans (congrArg (fun f => f.toFun x) hab) hax)
        match hby : b.toFun y with
        | none => False.elim (Option.some_ne_none y
            (Eq.trans (congrArg (Option.bind · a.toFun) hby).symm hab_x).symm)
        | some x' =>
          have hax' : a.toFun x' = some y :=
            Eq.trans (congrArg (fun o => Option.bind o a.toFun) hby).symm hab_x
          have hxx : x' = x := Option.some.inj
            (Eq.trans ((a.mem_iff x' y).mp hax').symm hai)
          congrArg some hxx⟩
    have hto : b.toFun = a.invFun := funext fun y =>
      match hb : b.toFun y, ha : a.invFun y with
      | none, none => rfl
      | some x, some _ => congrArg some (Option.some.inj (Eq.trans ((hfwd y x).mp hb).symm ha))
      | some x, none =>
        False.elim (Option.some_ne_none x (Eq.trans ((hfwd y x).mp hb).symm ha))
      | none, some x =>
        False.elim (Option.some_ne_none x (Eq.trans ((hfwd y x).mpr ha).symm hb))
    have hinv : b.invFun = a.toFun := funext fun x =>
      match hb : b.invFun x, ha : a.toFun x with
      | none, none => rfl
      | some y, some _ =>
        congrArg some (Option.some.inj
          (Eq.trans ((a.mem_iff x y).mpr ((hfwd y x).mp ((b.mem_iff y x).mpr hb))).symm ha))
      | some y, none =>
        False.elim (Option.some_ne_none y
          (Eq.trans ((a.mem_iff x y).mpr ((hfwd y x).mp ((b.mem_iff y x).mpr hb))).symm ha))
      | none, some y =>
        False.elim (Option.some_ne_none y
          (Eq.trans ((b.mem_iff y x).mp ((hfwd y x).mpr ((a.mem_iff x y).mp ha))).symm hb))
    PartBij.ext hto hinv

/-- An inverse submonoid of an inverse monoid `M`: a submonoid closed under `⁻¹`. -/
structure InvSubmonoid (M : Type) [InverseMonoid M] extends Submonoid M where
  /-- Closure of the carrier under generalized inversion. -/
  inv_mem' : ∀ {x : M}, x ∈ carrier → x⁻¹ ∈ carrier

/-- Coercion of an inverse submonoid `S` to its carrier subtype. -/
instance instSetLikeInvSubmonoid (M : Type) [InverseMonoid M] :
    SetLike (InvSubmonoid M) M where
  coe S := S.carrier
  coe_injective S T h :=
    match S, T, Submonoid.ext (Set.ext_iff.mp h) with
    | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- Induced inverse-monoid structure on an inverse submonoid `S` of `M`. -/
instance instInverseMonoidInvSubmonoid {M : Type} [InverseMonoid M] (S : InvSubmonoid M) :
    InverseMonoid S where
  mul a b := ⟨a.1 * b.1, S.toSubmonoid.mul_mem a.2 b.2⟩
  one := ⟨1, S.toSubmonoid.one_mem⟩
  inv a := ⟨a.1⁻¹, S.inv_mem' a.2⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  mul_inv_self_mul a := Subtype.ext (InverseMonoid.mul_inv_self_mul a.1)
  inv_mul_self_inv a := Subtype.ext (InverseMonoid.inv_mul_self_inv a.1)
  inv_unique a b hab hba := Subtype.ext (InverseMonoid.inv_unique a.1 b.1
    (congrArg Subtype.val hab) (congrArg Subtype.val hba))

/-- Inductive membership in the inverse submonoid of `M` generated by a subset `S`. -/
inductive InvClosureMem {M : Type} [InverseMonoid M] (S : Set M) : M → Prop
  /-- Every element of `S` belongs to the inverse closure. -/
  | of {x : M} : x ∈ S → InvClosureMem S x
  /-- Every inverse of an element of `S` belongs to the inverse closure. -/
  | of_inv {x : M} : x ∈ S → InvClosureMem S x⁻¹
  /-- The identity belongs to the inverse closure. -/
  | one : InvClosureMem S 1
  /-- The inverse closure is closed under multiplication. -/
  | mul {x y : M} : InvClosureMem S x → InvClosureMem S y → InvClosureMem S (x * y)
  /-- The inverse closure is closed under generalized inversion. -/
  | inv {x : M} : InvClosureMem S x → InvClosureMem S x⁻¹

/-- The inverse submonoid of `M` generated by a subset `S`. -/
def invClosure {M : Type} [InverseMonoid M] (S : Set M) : InvSubmonoid M where
  carrier := {x : M | InvClosureMem S x}
  one_mem' := InvClosureMem.one
  mul_mem' := InvClosureMem.mul
  inv_mem' := InvClosureMem.inv

/-- Canonical direct-product inverse-monoid instance on `M1 x M2`. -/
instance instInverseMonoidProd (M₁ M₂ : Type) [InverseMonoid M₁] [InverseMonoid M₂] :
    InverseMonoid (M₁ × M₂) where
  inv p := (p.1⁻¹, p.2⁻¹)
  mul_inv_self_mul p := Prod.ext (InverseMonoid.mul_inv_self_mul p.1)
    (InverseMonoid.mul_inv_self_mul p.2)
  inv_mul_self_inv p := Prod.ext (InverseMonoid.inv_mul_self_inv p.1)
    (InverseMonoid.inv_mul_self_inv p.2)
  inv_unique p q hpq hqp := Prod.ext
    (InverseMonoid.inv_unique p.1 q.1 (congrArg Prod.fst hpq) (congrArg Prod.fst hqp))
    (InverseMonoid.inv_unique p.2 q.2 (congrArg Prod.snd hpq) (congrArg Prod.snd hqp))

/-- Type wrapper equipping any group `G` with its canonical `InverseMonoid` instance. -/
structure GroupAsInv (G : Type) : Type where
  /-- The underlying element of the group `G`. -/
  val : G

/-- Canonical `InverseMonoid` instance on `GroupAsInv G` for any group `G`. -/
instance instInverseMonoidGroupAsInv (G : Type) [Group G] : InverseMonoid (GroupAsInv G) where
  mul a b := ⟨a.val * b.val⟩
  one := ⟨1⟩
  inv a := ⟨a.val⁻¹⟩
  mul_assoc a b c := congrArg GroupAsInv.mk (mul_assoc a.val b.val c.val)
  one_mul a := congrArg GroupAsInv.mk (one_mul a.val)
  mul_one a := congrArg GroupAsInv.mk (mul_one a.val)
  mul_inv_self_mul a := congrArg GroupAsInv.mk
    (Eq.trans (congrArg (· * a.val) (mul_inv_cancel a.val)) (one_mul a.val))
  inv_mul_self_inv a := congrArg GroupAsInv.mk
    (Eq.trans (congrArg (· * a.val⁻¹) (inv_mul_cancel a.val)) (one_mul a.val⁻¹))
  inv_unique a b hab _ := congrArg GroupAsInv.mk
    (have h1 : a.val * b.val * a.val = a.val := congrArg GroupAsInv.val hab
     have h2 : a.val * b.val = 1 := mul_right_cancel (Eq.trans h1 (one_mul a.val).symm)
     mul_left_cancel (Eq.trans h2 (mul_inv_cancel a.val).symm))

/-- Canonical `Fintype` instance on `GroupAsInv G` for any finite group `G`. -/
instance instFintypeGroupAsInv (G : Type) [Fintype G] : Fintype (GroupAsInv G) :=
  Fintype.ofEquiv G
    { toFun := GroupAsInv.mk
      invFun := GroupAsInv.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem inv_inv_eq {M : Type} [InverseMonoid M] (x : M) : (x⁻¹)⁻¹ = x :=
  (InverseMonoid.inv_unique x⁻¹ x (InverseMonoid.inv_mul_self_inv x)
    (InverseMonoid.mul_inv_self_mul x)).symm

private theorem inv_one_eq {M : Type} [InverseMonoid M] : (1 : M)⁻¹ = 1 :=
  (InverseMonoid.inv_unique 1 1 (by simp) (by simp)).symm

private theorem mul_inv_idem {M : Type} [InverseMonoid M] (x : M) :
    x * x⁻¹ ∈ idempotents M := by
  change (x * x⁻¹) * (x * x⁻¹) = x * x⁻¹
  rw [← mul_assoc, InverseMonoid.mul_inv_self_mul]

private theorem inv_mul_idem {M : Type} [InverseMonoid M] (x : M) :
    x⁻¹ * x ∈ idempotents M := by
  change (x⁻¹ * x) * (x⁻¹ * x) = x⁻¹ * x
  rw [← mul_assoc, InverseMonoid.inv_mul_self_inv]

private theorem idem_inv_eq {M : Type} [InverseMonoid M] {e : M} (he : e ∈ idempotents M) :
    e⁻¹ = e := by
  have he' : e * e = e := he
  symm
  apply InverseMonoid.inv_unique
  · rw [he', he']
  · rw [he', he']

private theorem idem_mul_idem {M : Type} [InverseMonoid M] {e f : M}
    (he : e ∈ idempotents M) (hf : f ∈ idempotents M) : e * f ∈ idempotents M := by
  have he' : e * e = e := he
  have hf' : f * f = f := hf
  let z : M := f * (e * f)⁻¹ * e
  have hz1 : e * f * z * (e * f) = e * f := by
    calc e * f * (f * (e * f)⁻¹ * e) * (e * f)
        = e * (f * f) * (e * f)⁻¹ * (e * e) * f := by simp [mul_assoc]
      _ = (e * f) * (e * f)⁻¹ * (e * f) := by rw [hf', he']; simp [mul_assoc]
      _ = e * f := InverseMonoid.mul_inv_self_mul (e * f)
  have hz2 : z * (e * f) * z = z := by
    calc f * (e * f)⁻¹ * e * (e * f) * (f * (e * f)⁻¹ * e)
        = f * (e * f)⁻¹ * (e * e) * (f * f) * (e * f)⁻¹ * e := by simp [mul_assoc]
      _ = f * ((e * f)⁻¹ * (e * f) * (e * f)⁻¹) * e := by rw [he', hf']; simp [mul_assoc]
      _ = f * (e * f)⁻¹ * e := by rw [InverseMonoid.inv_mul_self_inv]
  have hzeq : z = (e * f)⁻¹ := InverseMonoid.inv_unique (e * f) z hz1 hz2
  have hinv_idem : (e * f)⁻¹ ∈ idempotents M := by
    change (e * f)⁻¹ * (e * f)⁻¹ = (e * f)⁻¹
    rw [← hzeq]
    calc f * (e * f)⁻¹ * e * (f * (e * f)⁻¹ * e)
        = f * ((e * f)⁻¹ * (e * f) * (e * f)⁻¹) * e := by simp [mul_assoc]
      _ = f * (e * f)⁻¹ * e := by rw [InverseMonoid.inv_mul_self_inv]
  have heq : e * f = (e * f)⁻¹ := by
    have h := idem_inv_eq hinv_idem
    rwa [inv_inv_eq] at h
  rw [heq]
  exact hinv_idem

private theorem idem_comm {M : Type} [InverseMonoid M] {e f : M}
    (he : e ∈ idempotents M) (hf : f ∈ idempotents M) : e * f = f * e := by
  have he' : e * e = e := he
  have hf' : f * f = f := hf
  have hef : e * f ∈ idempotents M := idem_mul_idem he hf
  have hfe : f * e ∈ idempotents M := idem_mul_idem hf he
  have hinv : f * e = (e * f)⁻¹ := by
    apply InverseMonoid.inv_unique
    · calc e * f * (f * e) * (e * f) = e * (f * f) * (e * e) * f := by simp [mul_assoc]
        _ = (e * f) * (e * f) := by rw [hf', he']; simp [mul_assoc]
        _ = e * f := hef
    · calc f * e * (e * f) * (f * e) = f * (e * e) * (f * f) * e := by simp [mul_assoc]
        _ = (f * e) * (f * e) := by rw [he', hf']; simp [mul_assoc]
        _ = f * e := hfe
  rw [hinv, idem_inv_eq hef]

private theorem idem_mul {M : Type} [InverseMonoid M] {e f : M}
    (he : e ∈ idempotents M) (hf : f ∈ idempotents M) : e * f ∈ idempotents M :=
  idem_mul_idem he hf

private theorem idem_one {M : Type} [Monoid M] : (1 : M) ∈ idempotents M :=
  one_mul 1

private theorem mul_inv_rev_eq {M : Type} [InverseMonoid M] (x y : M) :
    (x * y)⁻¹ = y⁻¹ * x⁻¹ := by
  symm
  apply InverseMonoid.inv_unique
  · calc x * y * (y⁻¹ * x⁻¹) * (x * y)
        = x * (y * y⁻¹) * (x⁻¹ * x) * y := by simp [mul_assoc]
      _ = x * ((x⁻¹ * x) * (y * y⁻¹)) * y := by
          rw [mul_assoc x (y * y⁻¹) (x⁻¹ * x), idem_comm (mul_inv_idem y) (inv_mul_idem x)]
      _ = (x * x⁻¹ * x) * (y * y⁻¹ * y) := by simp [mul_assoc]
      _ = x * y := by rw [InverseMonoid.mul_inv_self_mul, InverseMonoid.mul_inv_self_mul]
  · calc y⁻¹ * x⁻¹ * (x * y) * (y⁻¹ * x⁻¹)
        = y⁻¹ * ((x⁻¹ * x) * (y * y⁻¹)) * x⁻¹ := by simp [mul_assoc]
      _ = y⁻¹ * ((y * y⁻¹) * (x⁻¹ * x)) * x⁻¹ := by
          rw [idem_comm (inv_mul_idem x) (mul_inv_idem y)]
      _ = (y⁻¹ * y * y⁻¹) * (x⁻¹ * x * x⁻¹) := by simp [mul_assoc]
      _ = y⁻¹ * x⁻¹ := by rw [InverseMonoid.inv_mul_self_inv, InverseMonoid.inv_mul_self_inv]

private theorem conj_idem {M : Type} [InverseMonoid M] (x : M) {e : M}
    (he : e ∈ idempotents M) : x * e * x⁻¹ ∈ idempotents M := by
  change (x * e * x⁻¹) * (x * e * x⁻¹) = x * e * x⁻¹
  calc x * e * x⁻¹ * (x * e * x⁻¹)
      = x * (e * (x⁻¹ * x)) * e * x⁻¹ := by simp [mul_assoc]
    _ = x * ((x⁻¹ * x) * e) * e * x⁻¹ := by rw [idem_comm he (inv_mul_idem x)]
    _ = (x * x⁻¹ * x) * (e * e) * x⁻¹ := by simp [mul_assoc]
    _ = x * e * x⁻¹ := by rw [InverseMonoid.mul_inv_self_mul, show e * e = e from he]

private theorem invMonoidLE_iff {M : Type} [InverseMonoid M] (x y : M) :
    invMonoidLE x y ↔ x = x * x⁻¹ * y := by
  constructor
  · rintro ⟨e, he, rfl⟩
    calc e * y = (e * e) * (y * y⁻¹ * y) := by
          rw [show e * e = e from he, InverseMonoid.mul_inv_self_mul]
      _ = e * (e * (y * y⁻¹)) * y := by simp [mul_assoc]
      _ = e * ((y * y⁻¹) * e) * y := by rw [idem_comm he (mul_inv_idem y)]
      _ = e * y * (y⁻¹ * e⁻¹) * y := by rw [idem_inv_eq he]; simp [mul_assoc]
      _ = (e * y) * (e * y)⁻¹ * y := by rw [mul_inv_rev_eq]
  · intro h
    exact ⟨x * x⁻¹, mul_inv_idem x, h⟩

private theorem invMonoidLE_right {M : Type} [InverseMonoid M] {x y : M}
    (h : invMonoidLE x y) : ∃ f ∈ idempotents M, x = y * f := by
  rcases h with ⟨e, he, rfl⟩
  refine ⟨y⁻¹ * e * y, ?_, ?_⟩
  · have := conj_idem y⁻¹ he
    rwa [inv_inv_eq] at this
  · calc e * y = e * (y * y⁻¹ * y) := by rw [InverseMonoid.mul_inv_self_mul]
      _ = (e * (y * y⁻¹)) * y := by simp [mul_assoc]
      _ = ((y * y⁻¹) * e) * y := by rw [idem_comm he (mul_inv_idem y)]
      _ = y * (y⁻¹ * e * y) := by simp [mul_assoc]

private noncomputable def wagnerPreston_map {M : Type} [InverseMonoid M] (m : M) : PartBij M :=
  let _ : DecidableEq M := Classical.decEq M
  { toFun := fun x => if x * m * m⁻¹ = x then some (x * m) else none
    invFun := fun y => if y * m⁻¹ * m = y then some (y * m⁻¹) else none
    mem_iff := fun x y => by
      constructor
      · intro h
        split_ifs at h with hx
        cases h
        have hy : x * m * m⁻¹ * m = x * m := by
          rw [mul_assoc x m m⁻¹, mul_assoc x (m * m⁻¹) m, InverseMonoid.mul_inv_self_mul]
        rw [if_pos hy, hx]
      · intro h
        split_ifs at h with hy
        cases h
        have hx : y * m⁻¹ * m * m⁻¹ = y * m⁻¹ := by
          rw [mul_assoc y m⁻¹ m, mul_assoc y (m⁻¹ * m) m⁻¹, InverseMonoid.inv_mul_self_inv]
        rw [if_pos hx, hy] }

private theorem wagnerPreston_spec {M : Type} [InverseMonoid M] (m x y : M) :
    (wagnerPreston_map m).toFun x = some y ↔ x * m * m⁻¹ = x ∧ y = x * m := by
  unfold wagnerPreston_map
  dsimp only
  split_ifs with hc
  · exact ⟨fun h => ⟨hc, (Option.some.inj h).symm⟩, fun ⟨_, hy⟩ => by rw [hy]⟩
  · simp [hc]

private theorem partBij_ext_toFun {X : Type} {f g : PartBij X} (h : f.toFun = g.toFun) :
    f = g := by
  refine PartBij.ext h (funext fun y => ?_)
  cases hfy : f.invFun y with
  | none =>
    cases hgy : g.invFun y with
    | none => rfl
    | some x =>
      have h1 : f.toFun x = some y := by rw [h]; exact (g.mem_iff x y).mpr hgy
      have h2 : f.invFun y = some x := (f.mem_iff x y).mp h1
      rw [hfy] at h2
      cases h2
  | some x =>
    have h1 : g.toFun x = some y := by rw [← h]; exact (f.mem_iff x y).mpr hfy
    exact ((g.mem_iff x y).mp h1).symm

private theorem partBij_mul_toFun {X : Type} (f g : PartBij X) (x : X) :
    (f * g).toFun x = Option.bind (f.toFun x) g.toFun :=
  rfl

private theorem partBij_idem_iff {X : Type} (f : PartBij X) :
    f ∈ idempotents (PartBij X) ↔ ∀ x y : X, f.toFun x = some y → y = x := by
  constructor
  · intro hf x y hxy
    have hff : Option.bind (f.toFun x) f.toFun = some y := by
      have heq : f * f = f := hf
      calc Option.bind (f.toFun x) f.toFun = (f * f).toFun x := rfl
        _ = f.toFun x := by rw [heq]
        _ = some y := hxy
    rw [hxy] at hff
    have h1 : f.invFun y = some x := (f.mem_iff x y).mp hxy
    have h2 : f.invFun y = some y := (f.mem_iff y y).mp hff
    exact (Option.some.inj (h1.symm.trans h2)).symm
  · intro h
    apply partBij_ext_toFun
    funext x
    cases hfx : f.toFun x with
    | none => change Option.bind (f.toFun x) f.toFun = none; rw [hfx]; rfl
    | some y =>
      have hyx := h x y hfx
      subst hyx
      change Option.bind (f.toFun y) f.toFun = some y
      rw [hfx]
      exact hfx

private theorem partBij_extend_perm {X : Type} [Finite X] (f : PartBij X) :
    ∃ σ : Equiv.Perm X, ∀ x y : X, f.toFun x = some y → σ x = y := by
  let _ : Fintype X := Fintype.ofFinite X
  let _ : DecidableEq X := Classical.decEq X
  let D : Finset X := Finset.univ.filter fun x => (f.toFun x).isSome
  let I : Finset X := Finset.univ.filter fun y => (f.invFun y).isSome
  let eDI : {x // x ∈ D} ≃ {y // y ∈ I} :=
    { toFun := fun ⟨x, hx⟩ =>
        have hs : (f.toFun x).isSome := (Finset.mem_filter.mp hx).2
        ⟨Option.get (f.toFun x) hs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hm : f.toFun x = some (Option.get (f.toFun x) hs) := (Option.some_get hs).symm
          rw [(f.mem_iff x _).mp hm]
          rfl⟩⟩
      invFun := fun ⟨y, hy⟩ =>
        have hs : (f.invFun y).isSome := (Finset.mem_filter.mp hy).2
        ⟨Option.get (f.invFun y) hs, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hm : f.invFun y = some (Option.get (f.invFun y) hs) := (Option.some_get hs).symm
          rw [(f.mem_iff _ y).mpr hm]
          rfl⟩⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        have hs : (f.toFun x).isSome := (Finset.mem_filter.mp hx).2
        have hm : f.toFun x = some (Option.get (f.toFun x) hs) := (Option.some_get hs).symm
        have hi : f.invFun (Option.get (f.toFun x) hs) = some x := (f.mem_iff x _).mp hm
        simp [hi]
      right_inv := fun ⟨y, hy⟩ => by
        apply Subtype.ext
        have hs : (f.invFun y).isSome := (Finset.mem_filter.mp hy).2
        have hm : f.invFun y = some (Option.get (f.invFun y) hs) := (Option.some_get hs).symm
        have hf : f.toFun (Option.get (f.invFun y) hs) = some y := (f.mem_iff _ y).mpr hm
        simp [hf] }
  have hcardDI : D.card = I.card := by
    simpa [Fintype.card_coe] using Fintype.card_congr eDI
  have hcardC : Dᶜ.card = Iᶜ.card := by
    have h1 := Finset.card_add_card_compl D
    have h2 := Finset.card_add_card_compl I
    omega
  have hne : Nonempty ({x // x ∈ Dᶜ} ≃ {y // y ∈ Iᶜ}) :=
    Fintype.card_eq.mp (by rw [Fintype.card_coe, Fintype.card_coe, hcardC])
  rcases hne with ⟨eC⟩
  let σ : Equiv.Perm X :=
    { toFun := fun x =>
        if hx : x ∈ D then (eDI ⟨x, hx⟩).1
        else (eC ⟨x, Finset.mem_compl.mpr hx⟩).1
      invFun := fun y =>
        if hy : y ∈ I then (eDI.symm ⟨y, hy⟩).1
        else (eC.symm ⟨y, Finset.mem_compl.mpr hy⟩).1
      left_inv := fun x => by
        dsimp only
        by_cases hx : x ∈ D
        · rw [dif_pos hx, dif_pos (eDI ⟨x, hx⟩).2]
          exact congrArg Subtype.val (eDI.symm_apply_apply ⟨x, hx⟩)
        · rw [dif_neg hx, dif_neg (Finset.mem_compl.mp (eC ⟨x, Finset.mem_compl.mpr hx⟩).2)]
          exact congrArg Subtype.val (eC.symm_apply_apply _)
      right_inv := fun y => by
        dsimp only
        by_cases hy : y ∈ I
        · rw [dif_pos hy, dif_pos (eDI.symm ⟨y, hy⟩).2]
          exact congrArg Subtype.val (eDI.apply_symm_apply ⟨y, hy⟩)
        · rw [dif_neg hy, dif_neg (Finset.mem_compl.mp (eC.symm ⟨y, Finset.mem_compl.mpr hy⟩).2)]
          exact congrArg Subtype.val (eC.apply_symm_apply _) }
  refine ⟨σ, fun x y hxy => ?_⟩
  have hx : x ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hxy]; rfl⟩
  dsimp [σ, eDI]
  rw [dif_pos hx]
  simp [hxy]

private noncomputable def wagnerPrestonHom (M : Type) [InverseMonoid M] :
    M →* PartBij M where
  toFun := wagnerPreston_map
  map_one' := by
    apply partBij_ext_toFun
    funext x
    cases h : (wagnerPreston_map (1 : M)).toFun x with
    | none =>
      exfalso
      have hm : (wagnerPreston_map (1 : M)).toFun x = some x :=
        (wagnerPreston_spec 1 x x).mpr ⟨by rw [inv_one_eq, mul_one, mul_one], (mul_one x).symm⟩
      rw [h] at hm
      cases hm
    | some y =>
      rcases (wagnerPreston_spec 1 x y).mp h with ⟨_, rfl⟩
      rw [mul_one]
      rfl
  map_mul' a b := by
    apply partBij_ext_toFun
    funext x
    have hiff : ∀ z : M, (wagnerPreston_map (a * b)).toFun x = some z ↔
        (wagnerPreston_map a * wagnerPreston_map b).toFun x = some z := by
      intro z
      rw [wagnerPreston_spec, partBij_mul_toFun]
      constructor
      · rintro ⟨hdom, rfl⟩
        have hda : x * a * a⁻¹ = x := by
          calc x * a * a⁻¹ = (x * (a * b) * (a * b)⁻¹) * a * a⁻¹ := by
                nth_rewrite 1 [← hdom]; rfl
            _ = x * a * ((b * b⁻¹) * (a⁻¹ * a)) * a⁻¹ := by
                rw [mul_inv_rev_eq]; simp [mul_assoc]
            _ = x * a * ((a⁻¹ * a) * (b * b⁻¹)) * a⁻¹ := by
                rw [idem_comm (mul_inv_idem b) (inv_mul_idem a)]
            _ = (x * (a * a⁻¹ * a)) * (b * b⁻¹) * a⁻¹ := by simp [mul_assoc]
            _ = x * (a * b) * (a * b)⁻¹ := by
                rw [InverseMonoid.mul_inv_self_mul, mul_inv_rev_eq]; simp [mul_assoc]
            _ = x := hdom
        have hfa : (wagnerPreston_map a).toFun x = some (x * a) :=
          (wagnerPreston_spec a x (x * a)).mpr ⟨hda, rfl⟩
        rw [hfa]
        change (wagnerPreston_map b).toFun (x * a) = some (x * (a * b))
        rw [wagnerPreston_spec]
        refine ⟨?_, (mul_assoc x a b).symm⟩
        calc x * a * b * b⁻¹ = x * (a * a⁻¹ * a) * (b * b⁻¹) := by
              rw [InverseMonoid.mul_inv_self_mul]; simp [mul_assoc]
          _ = x * a * ((a⁻¹ * a) * (b * b⁻¹)) := by simp [mul_assoc]
          _ = x * a * ((b * b⁻¹) * (a⁻¹ * a)) := by
              rw [idem_comm (inv_mul_idem a) (mul_inv_idem b)]
          _ = (x * (a * b) * (a * b)⁻¹) * a := by rw [mul_inv_rev_eq]; simp [mul_assoc]
          _ = x * a := by rw [hdom]
      · intro h
        cases hfa : (wagnerPreston_map a).toFun x with
        | none => rw [hfa] at h; cases h
        | some y =>
          rw [hfa] at h
          change (wagnerPreston_map b).toFun y = some z at h
          rcases (wagnerPreston_spec a x y).mp hfa with ⟨hda, rfl⟩
          rcases (wagnerPreston_spec b (x * a) z).mp h with ⟨hdb, rfl⟩
          refine ⟨?_, mul_assoc x a b⟩
          calc x * (a * b) * (a * b)⁻¹ = (x * a * b * b⁻¹) * a⁻¹ := by
                rw [mul_inv_rev_eq]; simp [mul_assoc]
            _ = x * a * a⁻¹ := by rw [hdb]
            _ = x := hda
    cases hl : (wagnerPreston_map (a * b)).toFun x with
    | none =>
      cases hr : (wagnerPreston_map a * wagnerPreston_map b).toFun x with
      | none => rfl
      | some z =>
        have := (hiff z).mpr hr
        rw [hl] at this
        cases this
    | some z => exact ((hiff z).mp hl).symm

private theorem wagnerPreston_map_inv {M : Type} [InverseMonoid M] (m : M) :
    wagnerPrestonHom M m⁻¹ = (wagnerPrestonHom M m)⁻¹ := by
  apply partBij_ext_toFun
  funext x
  change (wagnerPreston_map m⁻¹).toFun x = (wagnerPreston_map m).invFun x
  unfold wagnerPreston_map
  dsimp only
  rw [inv_inv_eq]

private theorem wagnerPreston_injective (M : Type) [InverseMonoid M] :
    Function.Injective (wagnerPrestonHom M) := by
  intro a b hab
  have ha : (wagnerPrestonHom M a).toFun (a * a⁻¹) = some a := by
    change (wagnerPreston_map a).toFun (a * a⁻¹) = some a
    rw [wagnerPreston_spec]
    exact ⟨by rw [InverseMonoid.mul_inv_self_mul], (InverseMonoid.mul_inv_self_mul a).symm⟩
  have ha' : (wagnerPrestonHom M b).toFun (a * a⁻¹) = some a := hab ▸ ha
  rcases (wagnerPreston_spec b (a * a⁻¹) a).mp ha' with ⟨_, hab1⟩
  have hb : (wagnerPrestonHom M b).toFun (b * b⁻¹) = some b := by
    change (wagnerPreston_map b).toFun (b * b⁻¹) = some b
    rw [wagnerPreston_spec]
    exact ⟨by rw [InverseMonoid.mul_inv_self_mul], (InverseMonoid.mul_inv_self_mul b).symm⟩
  have hb' : (wagnerPrestonHom M a).toFun (b * b⁻¹) = some b := hab.symm ▸ hb
  rcases (wagnerPreston_spec a (b * b⁻¹) b).mp hb' with ⟨_, hba1⟩
  calc a = a * a⁻¹ * b := hab1
    _ = a * a⁻¹ * (b * b⁻¹ * a) := by rw [← hba1]
    _ = ((a * a⁻¹) * (b * b⁻¹)) * a := by simp [mul_assoc]
    _ = ((b * b⁻¹) * (a * a⁻¹)) * a := by rw [idem_comm (mul_inv_idem a) (mul_inv_idem b)]
    _ = b * b⁻¹ * (a * a⁻¹ * a) := by simp [mul_assoc]
    _ = b * b⁻¹ * a := by rw [InverseMonoid.mul_inv_self_mul]
    _ = b := hba1.symm

private theorem idem_pow_succ {M : Type} [Monoid M] {e : M} (he : e ∈ idempotents M) (n : ℕ) :
    e ^ (n + 1) = e := by
  induction n with
  | zero => exact pow_one e
  | succ n ih =>
    rw [pow_succ, ih]
    exact he

private theorem idem_mem_rel {M G : Type} [Monoid M] [Group G] [Finite G]
    (R : Submonoid (M × G)) (hR : IsRelMorphism M G R) {e : M} (he : e ∈ idempotents M) :
    (e, (1 : G)) ∈ R := by
  let _ : Fintype G := Fintype.ofFinite G
  rcases hR e with ⟨g, hg⟩
  have hpow : (e, g) ^ Fintype.card G ∈ R := R.pow_mem hg (Fintype.card G)
  have hc : Fintype.card G = (Fintype.card G - 1) + 1 :=
    (Nat.sub_add_cancel Fintype.card_pos).symm
  have hep : e ^ Fintype.card G = e := by rw [hc]; exact idem_pow_succ he _
  have hgp : g ^ Fintype.card G = 1 := pow_card_eq_one
  have hpair : (e, g) ^ Fintype.card G = (e ^ Fintype.card G, g ^ Fintype.card G) :=
    Prod.pow_def (e, g) (Fintype.card G)
  rwa [hpair, hep, hgp] at hpow

private theorem idem_subset_vKernel (V : GroupPV) (M : Type) [Monoid M] :
    idempotents M ⊆ vKernel V M :=
  fun _ he _ _ _ _ R hR => idem_mem_rel R hR he

private theorem rel_inv_mem {M G : Type} [InverseMonoid M] [Group G] [Finite G]
    (R : Submonoid (M × G)) (hR : IsRelMorphism M G R) {m : M} {g : G}
    (hmg : (m, g) ∈ R) : (m⁻¹, g⁻¹) ∈ R := by
  let _ : Fintype G := Fintype.ofFinite G
  rcases hR m⁻¹ with ⟨k, hk⟩
  by_cases hc : Fintype.card G = 1
  · have hs : Subsingleton G := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hc)
    have : g⁻¹ = k := Subsingleton.elim _ _
    rwa [this]
  · have hge : 2 ≤ Fintype.card G := by
      have hp := Fintype.card_pos (α := G)
      omega
    have hprod : (m * m⁻¹, g * k) ∈ R := R.mul_mem hmg hk
    have hpow : (m * m⁻¹, g * k) ^ (Fintype.card G - 1) ∈ R :=
      R.pow_mem hprod (Fintype.card G - 1)
    rw [Prod.pow_def] at hpow
    have hsub : Fintype.card G - 1 = (Fintype.card G - 2) + 1 := by omega
    have hemp : (m * m⁻¹) ^ (Fintype.card G - 1) = m * m⁻¹ := by
      rw [hsub]; exact idem_pow_succ (mul_inv_idem m) _
    have hgkp : (g * k) ^ (Fintype.card G - 1) = k⁻¹ * g⁻¹ := by
      have h1 : (g * k) * (g * k) ^ (Fintype.card G - 1) = 1 := by
        rw [← pow_succ', show Fintype.card G - 1 + 1 = Fintype.card G by omega]
        exact pow_card_eq_one
      have h2 : (g * k) ^ (Fintype.card G - 1) = (g * k)⁻¹ :=
        mul_left_cancel (h1.trans (mul_inv_cancel (g * k)).symm)
      rw [h2, mul_inv_rev]
    rw [hemp, hgkp] at hpow
    have hfin := R.mul_mem hk hpow
    change (m⁻¹ * (m * m⁻¹), k * (k⁻¹ * g⁻¹)) ∈ R at hfin
    rw [← mul_assoc m⁻¹ m m⁻¹, InverseMonoid.inv_mul_self_inv, ← mul_assoc k k⁻¹ g⁻¹,
      mul_inv_cancel, one_mul] at hfin
    exact hfin

private theorem vKernel_inv_mem (V : GroupPV) {M : Type} [InverseMonoid M] {m : M}
    (hm : m ∈ vKernel V M) : m⁻¹ ∈ vKernel V M := by
  intro G _ _ hG R hR
  have := rel_inv_mem R hR (hm G hG R hR)
  rwa [inv_one] at this

private theorem vKernel_allGroup_eq_idem (M : Type) [InverseMonoid M] [Finite M] :
    vKernel AllGroupPV M = idempotents M := by
  let _ : Fintype M := Fintype.ofFinite M
  let _ : DecidableEq M := Classical.decEq M
  let _ : Fintype (MulOpposite (Equiv.Perm M)) :=
    Fintype.ofEquiv (Equiv.Perm M) MulOpposite.opEquiv
  apply Set.Subset.antisymm
  · intro m hm
    let R' : Submonoid (M × MulOpposite (Equiv.Perm M)) :=
      { carrier := {p | ∀ x y : M,
          (wagnerPrestonHom M p.1).toFun x = some y → (MulOpposite.unop p.2) x = y}
        one_mem' := by
          intro x y h
          change (wagnerPrestonHom M 1).toFun x = some y at h
          rw [map_one] at h
          exact Option.some.inj h
        mul_mem' := by
          intro p q hp hq x z h
          change (wagnerPrestonHom M (p.1 * q.1)).toFun x = some z at h
          rw [map_mul, partBij_mul_toFun] at h
          cases hfx : (wagnerPrestonHom M p.1).toFun x with
          | none => rw [hfx] at h; cases h
          | some y =>
            rw [hfx] at h
            change (MulOpposite.unop q.2) ((MulOpposite.unop p.2) x) = z
            rw [hp x y hfx]
            exact hq y z h }
    have hR' : IsRelMorphism M (MulOpposite (Equiv.Perm M)) R' := fun a => by
      rcases partBij_extend_perm (wagnerPrestonHom M a) with ⟨σ, hσ⟩
      exact ⟨MulOpposite.op σ, hσ⟩
    have hm1 : (m, (1 : MulOpposite (Equiv.Perm M))) ∈ R' :=
      hm (MulOpposite (Equiv.Perm M)) trivial R' hR'
    have hpid : wagnerPrestonHom M m ∈ idempotents (PartBij M) :=
      (partBij_idem_iff _).mpr fun x y hxy => (hm1 x y hxy).symm
    apply wagnerPreston_injective M
    rw [map_mul]
    exact hpid
  · exact idem_subset_vKernel AllGroupPV M

private theorem aperiodic_iff_combinatorial (M : Type) [InverseMonoid M] [Finite M] :
    IsCombinatorialInv M ↔ IsAperiodicMonoid M := by
  constructor
  · intro hcomb x
    obtain ⟨i, j, hij, hpow⟩ : ∃ i j : ℕ, i < j ∧ x ^ i = x ^ j := by
      by_contra hall
      have hinj : Function.Injective (fun n : ℕ => x ^ n) := by
        intro a b hab
        rcases lt_trichotomy a b with hlt | heq | hgt
        · exact False.elim (hall ⟨a, b, hlt, hab⟩)
        · exact heq
        · exact False.elim (hall ⟨b, a, hgt, hab.symm⟩)
      have _ : Finite ℕ := Finite.of_injective _ hinj
      exact not_finite ℕ
    let d : ℕ := j - i
    have hd : 0 < d := Nat.sub_pos_of_lt hij
    have hstep : ∀ t : ℕ, i ≤ t → x ^ (t + d) = x ^ t := by
      intro t ht
      calc x ^ (t + d) = x ^ (i + d + (t - i)) := by congr 1; omega
        _ = x ^ (i + d) * x ^ (t - i) := pow_add x (i + d) (t - i)
        _ = x ^ i * x ^ (t - i) := by rw [show i + d = j by omega, ← hpow]
        _ = x ^ t := by rw [← pow_add, show i + (t - i) = t by omega]
    let m : ℕ := (i + 1) * d
    have hm_ge : i ≤ m := by
      have : i + 1 ≤ (i + 1) * d := Nat.le_mul_of_pos_right (i + 1) hd
      omega
    have he : x ^ m ∈ idempotents M := by
      have h2m : ∀ r : ℕ, x ^ (m + r * d) = x ^ m := by
        intro r
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [Nat.add_mul, one_mul, ← add_assoc, hstep _ (by omega), ihr]
      change x ^ m * x ^ m = x ^ m
      rw [← pow_add]
      exact h2m (i + 1)
    let y : M := x ^ m * x
    let z : M := x ^ (m + (d - 1))
    have hyz : y * z = x ^ m := by
      dsimp [y, z]
      calc x ^ m * x * x ^ (m + (d - 1))
          = x ^ (m + 1 + (m + (d - 1))) := by rw [← pow_succ, ← pow_add]
        _ = (x ^ m * x ^ m) * x ^ d := by rw [← pow_add, ← pow_add]; congr 1; omega
        _ = x ^ m * x ^ d := by rw [show x ^ m * x ^ m = x ^ m from he]
        _ = x ^ (m + d) := (pow_add x m d).symm
        _ = x ^ m := hstep m hm_ge
    have hzy : z * y = x ^ m := by
      dsimp [y, z]
      calc x ^ (m + (d - 1)) * (x ^ m * x)
          = x ^ (m + (d - 1) + (m + 1)) := by rw [← pow_succ, ← pow_add]
        _ = x ^ m * x ^ (m + d) := by rw [← pow_add]; congr 1; omega
        _ = x ^ m * x ^ m := by rw [hstep m hm_ge]
        _ = x ^ m := he
    have hyinv : z = y⁻¹ := by
      apply InverseMonoid.inv_unique
      · rw [hyz]
        dsimp [y]
        rw [← mul_assoc, show x ^ m * x ^ m = x ^ m from he]
      · rw [hzy]
        dsimp [z]
        rw [pow_add, ← mul_assoc, show x ^ m * x ^ m = x ^ m from he]
    have hdom_eq : y * y⁻¹ = y⁻¹ * y := by rw [← hyinv, hyz, hzy]
    have hy_idem : y ∈ idempotents M := hcomb y hdom_eq
    refine ⟨m, ?_⟩
    calc x ^ (m + 1) = y := by dsimp [y]; rw [pow_succ]
      _ = y * y := (show y * y = y from hy_idem).symm
      _ = y * z := by rw [hyinv, idem_inv_eq hy_idem]
      _ = x ^ m := hyz
  · intro hap x hxx
    rcases hap x with ⟨n, hn⟩
    let e : M := x * x⁻¹
    have he : e ∈ idempotents M := mul_inv_idem x
    have hex : e * x = x := InverseMonoid.mul_inv_self_mul x
    have hxinv_mul : ∀ k : ℕ, (x⁻¹) ^ k * x ^ (k + 1) = x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        calc (x⁻¹) ^ (k + 1) * x ^ (k + 2)
            = (x⁻¹) ^ k * ((x⁻¹ * x) * x ^ (k + 1)) := by
                rw [pow_succ, pow_succ']; simp [mul_assoc]
          _ = (x⁻¹) ^ k * (e * x ^ (k + 1)) := by rw [← hxx]
          _ = (x⁻¹) ^ k * x ^ (k + 1) := by
              rw [pow_succ', ← mul_assoc e x (x ^ k), hex]
          _ = x := ih
    have hxinv_eq : ∀ k : ℕ, 1 ≤ k → (x⁻¹) ^ k * x ^ k = e := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; simp [e, hxx]
        · calc (x⁻¹) ^ (k + 1) * x ^ (k + 1)
              = (x⁻¹) ^ k * ((x⁻¹ * x) * x ^ k) := by
                  rw [pow_succ, pow_succ']; simp [mul_assoc]
            _ = (x⁻¹) ^ k * (e * x ^ k) := by rw [← hxx]
            _ = (x⁻¹) ^ k * x ^ k := by
                have hkx : x ^ k = x * x ^ (k - 1) := by
                  rw [← pow_succ', show k - 1 + 1 = k by omega]
                rw [hkx, ← mul_assoc e x, hex]
            _ = e := ih (by omega)
    by_cases hn0 : n = 0
    · subst hn0
      have hx1 : x = 1 := by simpa using hn
      rw [hx1]; exact idem_one
    · have hxeq : x = e := by
        calc x = (x⁻¹) ^ n * x ^ (n + 1) := (hxinv_mul n).symm
          _ = (x⁻¹) ^ n * x ^ n := by rw [hn]
          _ = e := hxinv_eq n (by omega)
      rw [hxeq]; exact he

/-- Fundamental structure of inverse monoids and identification of the all-group kernel:
(1) generalized inversion is an anti-multiplicative involution fixing `1`, and `idempotents M` is a
commutative idempotent submonoid fixed pointwise by `⁻¹`;
(2) `invMonoidLE` is a partial order compatible with multiplication and inversion;
(3) every inverse monoid embeds via the Wagner-Preston representation as an inverse submonoid of
`PartBij M`, and on finite `M` every partial bijection extends to a total permutation in
`Equiv.Perm M`, combinatoriality coincides with aperiodicity, and `K_G(M) = E(M)`. -/
theorem inverse_monoid_foundation_and_all_group_kernel (M : Type) [InverseMonoid M] :
    ((∀ x : M, (x⁻¹)⁻¹ = x) ∧ (1 : M)⁻¹ = 1 ∧ (∀ x y : M, (x * y)⁻¹ = y⁻¹ * x⁻¹) ∧
      (1 : M) ∈ idempotents M ∧
      (∀ e ∈ idempotents M, e⁻¹ = e) ∧
      (∀ e ∈ idempotents M, ∀ f ∈ idempotents M, e * f = f * e ∧ e * f ∈ idempotents M)) ∧
    ((∀ x : M, invMonoidLE x x) ∧
      (∀ x y : M, invMonoidLE x y → invMonoidLE y x → x = y) ∧
      (∀ x y z : M, invMonoidLE x y → invMonoidLE y z → invMonoidLE x z) ∧
      (∀ x₁ y₁ x₂ y₂ : M, invMonoidLE x₁ y₁ → invMonoidLE x₂ y₂ →
        invMonoidLE (x₁ * x₂) (y₁ * y₂)) ∧
      (∀ x y : M, invMonoidLE x y → invMonoidLE x⁻¹ y⁻¹)) ∧
    (∃ φ : M →* PartBij M, Function.Injective φ ∧ ∀ x : M, φ x⁻¹ = (φ x)⁻¹) ∧
    (∀ [Fintype M],
      (∀ f : PartBij M, ∃ σ : Equiv.Perm M, ∀ x y : M, f.toFun x = some y → σ x = y) ∧
      (IsCombinatorialInv M ↔ IsAperiodicMonoid M) ∧
      vKernel AllGroupPV M = idempotents M) := by
  refine ⟨⟨inv_inv_eq, inv_one_eq, mul_inv_rev_eq, idem_one, fun _ he => idem_inv_eq he,
    fun _ he _ hf => ⟨idem_comm he hf, idem_mul he hf⟩⟩, ?_, ?_, ?_⟩
  · refine ⟨fun x => ⟨1, idem_one, (one_mul x).symm⟩, ?_, ?_, ?_, ?_⟩
    · intro x y ⟨e, he, hx⟩ ⟨f, hf, hyeq⟩
      subst hx
      calc e * y = e * (f * (e * y)) := congrArg (e * ·) hyeq
        _ = (e * f) * e * y := by simp [mul_assoc]
        _ = (f * e) * e * y := by rw [idem_comm he hf]
        _ = f * (e * e) * y := by simp [mul_assoc]
        _ = f * (e * y) := by rw [show e * e = e from he, mul_assoc]
        _ = y := hyeq.symm
    · rintro x y z ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
      exact ⟨e * f, idem_mul he hf, (mul_assoc e f z).symm⟩
    · rintro x₁ y₁ x₂ y₂ ⟨e, he, rfl⟩ ⟨f, hf, rfl⟩
      refine ⟨e * (y₁ * f * y₁⁻¹), idem_mul he (conj_idem y₁ hf), ?_⟩
      calc e * y₁ * (f * y₂) = e * ((y₁ * y₁⁻¹ * y₁) * f) * y₂ := by
            rw [InverseMonoid.mul_inv_self_mul]; simp [mul_assoc]
        _ = e * (y₁ * ((y₁⁻¹ * y₁) * f)) * y₂ := by simp [mul_assoc]
        _ = e * (y₁ * (f * (y₁⁻¹ * y₁))) * y₂ := by rw [idem_comm (inv_mul_idem y₁) hf]
        _ = e * (y₁ * f * y₁⁻¹) * (y₁ * y₂) := by simp [mul_assoc]
    · intro x y hxy
      rcases invMonoidLE_right hxy with ⟨f, hf, rfl⟩
      refine ⟨f, hf, ?_⟩
      rw [mul_inv_rev_eq, idem_inv_eq hf]
  · exact ⟨wagnerPrestonHom M, wagnerPreston_injective M, wagnerPreston_map_inv⟩
  · intro _
    exact ⟨partBij_extend_perm, aperiodic_iff_combinatorial M, vKernel_allGroup_eq_idem M⟩

private abbrev fintypeSemidirect {N Q : Type} [Group N] [Fintype N] [Group Q] [Fintype Q]
    (φ : Q →* MulAut N) : Fintype (N ⋊[φ] Q) :=
  Fintype.ofEquiv (N × Q)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun s => (s.left, s.right)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem pv_of_injective {V : GroupPV} (hV : IsGroupPseudovariety V)
    {H G : Type} [Group H] [Fintype H] [Group G] [Fintype G]
    (f : H →* G) (hf : Function.Injective f) (hG : V G) : V H := by
  let _ : DecidablePred (· ∈ f.range) := Classical.decPred _
  have hsub : V f.range := hV.subgroup f.range hG
  exact hV.iso (MulEquiv.ofBijective f.rangeRestrict
    ⟨fun a b h => hf (congrArg Subtype.val h), f.rangeRestrict_surjective⟩).symm hsub

private theorem pv_pi {V : GroupPV} (hV : IsGroupPseudovariety V)
    {ι : Type} [Finite ι] (G : ι → Type) [∀ i, Group (G i)] [∀ i, Fintype (G i)]
    [Fintype (∀ i, G i)] (hG : ∀ i, V (G i)) : V (∀ i, G i) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  suffices h : ∀ (n : ℕ) (κ : Type) [Fintype κ], Fintype.card κ = n →
      ∀ (F : κ → Type) [∀ k, Group (F k)] [∀ k, Fintype (F k)] [Fintype (∀ k, F k)],
      (∀ k, V (F k)) → V (∀ k, F k) from h (Fintype.card ι) ι rfl G hG
  intro n
  induction n with
  | zero =>
    intro κ _ hκ F _ _ _ _
    have _ : IsEmpty κ := Fintype.card_eq_zero_iff.mp hκ
    exact hV.unit (∀ k, F k) inferInstance
  | succ n ih =>
    intro κ _ hκ F _ _ _ hF
    let _ : DecidableEq κ := Classical.decEq κ
    have hne : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
    rcases hne with ⟨k₀⟩
    let κ' : Type := {k : κ // k ≠ k₀}
    let _ : Fintype (∀ k : κ', F k.1) := Fintype.ofFinite _
    have hcard' : Fintype.card κ' = n := by
      have h1 : Fintype.card {k : κ // k = k₀} = 1 := Fintype.card_unique
      have h2 := Fintype.card_subtype_or_disjoint (p := fun k : κ => k = k₀)
        (q := fun k : κ => k ≠ k₀) (Set.disjoint_iff.mpr fun _ ⟨a, b⟩ => b a)
      have h3 : Fintype.card {k : κ // k = k₀ ∨ k ≠ k₀} = Fintype.card κ :=
        Fintype.card_congr (Equiv.subtypeUnivEquiv fun k => em (k = k₀))
      have hsum : Fintype.card κ = 1 + Fintype.card κ' := by
        calc Fintype.card κ = Fintype.card {k : κ // k = k₀ ∨ k ≠ k₀} := h3.symm
          _ = Fintype.card {k : κ // k = k₀} + Fintype.card κ' := h2
          _ = 1 + Fintype.card κ' := by rw [h1]
      omega
    have hrest : V (∀ k : κ', F k.1) := ih κ' hcard' (fun k => F k.1) (fun k => hF k.1)
    have hprod : V (F k₀ × (∀ k : κ', F k.1)) := hV.prod (hF k₀) hrest
    let e : F k₀ × (∀ k : κ', F k.1) ≃* (∀ k : κ, F k) :=
      { toFun := fun p k => if hk : k = k₀ then hk ▸ p.1 else p.2 ⟨k, hk⟩
        invFun := fun f => (f k₀, fun k => f k.1)
        left_inv := fun p =>
          Prod.ext (dif_pos rfl) (funext fun k => dif_neg k.2)
        right_inv := fun f => by
          funext k
          by_cases hk : k = k₀
          · subst hk; simp
          · simp [hk]
        map_mul' := fun p q => by
          funext k
          by_cases hk : k = k₀
          · subst hk; simp
          · simp [hk] }
    exact hV.iso e hprod

private theorem isGroupPV_semidirect (V W : GroupPV) :
    IsGroupPseudovariety (SemidirectGroupPV V W) where
  unit G _ _ hG _ hU _ := hU.unit G hG
  iso e h U hU hsd := hU.iso e (h U hU hsd)
  subgroup K _ h U hU hsd := hU.subgroup K (h U hU hsd)
  quotient f hf h U hU hsd := hU.quotient f hf (h U hU hsd)
  prod h1 h2 U hU hsd := hU.prod (h1 U hU hsd) (h2 U hU hsd)

private theorem semidirect_mem_of_sd {V W : GroupPV}
    {N Q : Type} [Group N] [Fintype N] [Group Q] [Fintype Q]
    (φ : Q →* MulAut N) [Fintype (N ⋊[φ] Q)] (hN : V N) (hQ : W Q) :
    SemidirectGroupPV V W (N ⋊[φ] Q) :=
  fun _ _ hsd => hsd N Q φ hN hQ

private theorem kaloujnine_krasner_mem {V W : GroupPV}
    (hV : IsGroupPseudovariety V) {G : Type} [Group G] [Fintype G]
    (N : Subgroup G) [N.Normal] [Fintype N] [Fintype (G ⧸ N)]
    (hN : V N) (hQ : W (G ⧸ N)) : SemidirectGroupPV V W G := by
  let Q : Type := G ⧸ N
  let π : G →* Q := QuotientGroup.mk' N
  have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective N
  let s : Q → G := fun q => Classical.choose (hsurj q)
  have hs : ∀ q : Q, π (s q) = q := fun q => Classical.choose_spec (hsurj q)
  have hcocy : ∀ (q : Q) (g : G), (s (q * π g))⁻¹ * (s q * g) ∈ N := by
    intro q g
    rw [← QuotientGroup.eq]
    change π (s (q * π g)) = π (s q * g)
    rw [hs, map_mul, hs]
  let B : Type := Q → N
  let _ : Fintype B := Fintype.ofFinite _
  have hB : V B := pv_pi hV (fun _ => N) (fun _ => hN)
  let act : Q →* MulAut B :=
    { toFun := fun q₁ =>
        { toFun := fun f q => f (q * q₁)
          invFun := fun f q => f (q * q₁⁻¹)
          left_inv := fun f => by funext q; simp [mul_assoc]
          right_inv := fun f => by funext q; simp [mul_assoc]
          map_mul' := fun _ _ => rfl }
      map_one' := by ext f q; simp
      map_mul' := fun q₁ q₂ => by ext f q; simp [mul_assoc] }
  let _ : Fintype (B ⋊[act] Q) := fintypeSemidirect act
  have hwr : SemidirectGroupPV V W (B ⋊[act] Q) := semidirect_mem_of_sd act hB hQ
  let emb : G →* (B ⋊[act] Q) :=
    { toFun := fun g =>
        ⟨fun q => ⟨(s q * g) * (s (q * π g))⁻¹, by
            have hc := hcocy q g
            have hconj : s (q * π g) * ((s (q * π g))⁻¹ * (s q * g)) * (s (q * π g))⁻¹ ∈ N :=
              Subgroup.Normal.conj_mem inferInstance _ hc (s (q * π g))
            simpa [mul_assoc] using hconj⟩,
         π g⟩
      map_one' := by
        ext
        · next q => simp; rfl
        · exact map_one π
      map_mul' := fun g₁ g₂ => by
        ext
        · next q =>
          change (s q * (g₁ * g₂)) * (s (q * π (g₁ * g₂)))⁻¹ =
            ((s q * g₁) * (s (q * π g₁))⁻¹) *
              ((s (q * π g₁) * g₂) * (s (q * π g₁ * π g₂))⁻¹)
          rw [map_mul π g₁ g₂]
          group
        · exact map_mul π g₁ g₂ }
  have hinj : Function.Injective emb := by
    intro g₁ g₂ h
    have hπ : π g₁ = π g₂ := congrArg SemidirectProduct.right h
    have hf : (emb g₁).left 1 = (emb g₂).left 1 :=
      congrFun (congrArg SemidirectProduct.left h) 1
    have hv : (s 1 * g₁) * (s (1 * π g₁))⁻¹ = (s 1 * g₂) * (s (1 * π g₂))⁻¹ :=
      congrArg Subtype.val hf
    rw [hπ] at hv
    exact mul_left_cancel (mul_right_cancel hv)
  exact pv_of_injective (isGroupPV_semidirect V W) emb hinj hwr

private theorem semidirect_iff_ext {V W : GroupPV}
    (hV : IsGroupPseudovariety V) (hW : IsGroupPseudovariety W)
    (G : Type) [Group G] [Fintype G] :
    SemidirectGroupPV V W G ↔
      ∃ (N : Subgroup G) (_ : N.Normal) (_ : Fintype N) (_ : Fintype (G ⧸ N)),
        V N ∧ W (G ⧸ N) := by
  constructor
  · intro hG
    let E : GroupPV := fun H _ _ =>
      ∃ (N : Subgroup H) (_ : N.Normal) (_ : Fintype N) (_ : Fintype (H ⧸ N)),
        V N ∧ W (H ⧸ N)
    have hE : IsGroupPseudovariety E :=
      { unit := fun H _ _ hH => by
          let _ : Fintype (⊥ : Subgroup H) := Fintype.ofFinite _
          let _ : Fintype (H ⧸ (⊥ : Subgroup H)) := Fintype.ofFinite _
          have hsQ : Subsingleton (H ⧸ (⊥ : Subgroup H)) :=
            ⟨fun a b => QuotientGroup.induction_on a fun _ =>
              QuotientGroup.induction_on b fun _ =>
                QuotientGroup.eq.mpr (Subgroup.mem_bot.mpr (Subsingleton.elim _ _))⟩
          exact ⟨⊥, inferInstance, inferInstance, inferInstance,
            hV.unit _ inferInstance, hW.unit _ hsQ⟩
        iso := fun {H₁ H₂} _ _ _ _ e ⟨N, _, _, _, hNV, hQW⟩ => by
          let N₂ : Subgroup H₂ := N.map e.toMonoidHom
          have _ : N₂.Normal := Subgroup.Normal.map inferInstance e.toMonoidHom e.surjective
          let _ : Fintype N₂ := Fintype.ofFinite _
          let _ : Fintype (H₂ ⧸ N₂) := Fintype.ofFinite _
          have eN : N ≃* N₂ := e.subgroupMap N
          have eQ : (H₁ ⧸ N) ≃* (H₂ ⧸ N₂) :=
            QuotientGroup.congr N N₂ e rfl
          exact ⟨N₂, inferInstance, inferInstance, inferInstance,
            hV.iso eN hNV, hW.iso eQ hQW⟩
        subgroup := fun {H} _ _ K _ ⟨N, _, _, _, hNV, hQW⟩ => by
          let NK : Subgroup K := N.comap K.subtype
          have _ : NK.Normal := Subgroup.Normal.comap inferInstance K.subtype
          let _ : Fintype NK := Fintype.ofFinite _
          let _ : Fintype (K ⧸ NK) := Fintype.ofFinite _
          let iN : NK →* N :=
            { toFun := fun x => ⟨x.1.1, x.2⟩
              map_one' := rfl
              map_mul' := fun _ _ => rfl }
          have hiN : Function.Injective iN := fun _ _ h =>
            Subtype.ext (Subtype.ext (congrArg (fun z : N => z.1) h))
          let iQ : K ⧸ NK →* H ⧸ N :=
            QuotientGroup.lift NK ((QuotientGroup.mk' N).comp K.subtype) (fun _ hx =>
              (QuotientGroup.eq_one_iff _).mpr hx)
          have hiQ : Function.Injective iQ := by
            intro a b h
            induction a using QuotientGroup.induction_on with
            | H ka =>
              induction b using QuotientGroup.induction_on with
              | H kb =>
                have h1 : (ka.1)⁻¹ * kb.1 ∈ N := QuotientGroup.eq.mp h
                exact QuotientGroup.eq.mpr h1
          exact ⟨NK, inferInstance, inferInstance, inferInstance,
            pv_of_injective hV iN hiN hNV, pv_of_injective hW iQ hiQ hQW⟩
        quotient := fun {H₁ H₂} _ _ _ _ f hf ⟨N, _, _, _, hNV, hQW⟩ => by
          let N₂ : Subgroup H₂ := N.map f
          have _ : N₂.Normal := Subgroup.Normal.map inferInstance f hf
          let _ : Fintype N₂ := Fintype.ofFinite _
          let _ : Fintype (H₂ ⧸ N₂) := Fintype.ofFinite _
          let pN : N →* N₂ :=
            { toFun := fun x => ⟨f x.1, ⟨x.1, x.2, rfl⟩⟩
              map_one' := Subtype.ext (map_one f)
              map_mul' := fun a b => Subtype.ext (map_mul f a.1 b.1) }
          have hpN : Function.Surjective pN := by
            rintro ⟨_, x, hx, rfl⟩
            exact ⟨⟨x, hx⟩, rfl⟩
          let pQ : H₁ ⧸ N →* H₂ ⧸ N₂ :=
            QuotientGroup.lift N ((QuotientGroup.mk' N₂).comp f) (fun x hx =>
              (QuotientGroup.eq_one_iff (f x)).mpr ⟨x, hx, rfl⟩)
          have hpQ : Function.Surjective pQ := by
            intro q₂
            induction q₂ using QuotientGroup.induction_on with
            | H y =>
              rcases hf y with ⟨x, rfl⟩
              exact ⟨QuotientGroup.mk' N x, rfl⟩
          exact ⟨N₂, inferInstance, inferInstance, inferInstance,
            hV.quotient pN hpN hNV, hW.quotient pQ hpQ hQW⟩
        prod := fun {H₁ H₂} _ _ _ _ ⟨N₁, _, _, _, hN₁, hQ₁⟩ ⟨N₂, _, _, _, hN₂, hQ₂⟩ => by
          let NP : Subgroup (H₁ × H₂) := N₁.prod N₂
          have _ : NP.Normal := Subgroup.prod_normal N₁ N₂
          let _ : Fintype NP := Fintype.ofFinite _
          let _ : Fintype ((H₁ × H₂) ⧸ NP) := Fintype.ofFinite _
          let eN : N₁ × N₂ ≃* NP :=
            { toFun := fun p => ⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩
              invFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_mul' := fun _ _ => rfl }
          let qHom : H₁ × H₂ →* (H₁ ⧸ N₁) × (H₂ ⧸ N₂) :=
            { toFun := fun p => (QuotientGroup.mk' N₁ p.1, QuotientGroup.mk' N₂ p.2)
              map_one' := rfl
              map_mul' := fun _ _ => rfl }
          have hker : qHom.ker = NP := by
            ext p
            simp [qHom, NP, Subgroup.mem_prod, Prod.ext_iff, QuotientGroup.eq_one_iff]
          have hqsurj : Function.Surjective qHom := fun ⟨q₁, q₂⟩ => by
            rcases QuotientGroup.mk'_surjective N₁ q₁ with ⟨x₁, rfl⟩
            rcases QuotientGroup.mk'_surjective N₂ q₂ with ⟨x₂, rfl⟩
            exact ⟨(x₁, x₂), rfl⟩
          let eQ : (H₁ × H₂) ⧸ NP ≃* (H₁ ⧸ N₁) × (H₂ ⧸ N₂) :=
            (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
              (QuotientGroup.quotientKerEquivOfSurjective qHom hqsurj)
          exact ⟨NP, inferInstance, inferInstance, inferInstance,
            hV.iso eN (hV.prod hN₁ hN₂), hW.iso eQ.symm (hW.prod hQ₁ hQ₂)⟩ }
    refine hG E hE fun N Q _ _ _ _ φ _ hNV hQW => ?_
    let K : Subgroup (N ⋊[φ] Q) := (SemidirectProduct.rightHom (φ := φ)).ker
    have _ : K.Normal := MonoidHom.normal_ker _
    let _ : Fintype K := Fintype.ofFinite _
    let _ : Fintype ((N ⋊[φ] Q) ⧸ K) := Fintype.ofFinite _
    let eN : N ≃* K :=
      { toFun := fun n => ⟨SemidirectProduct.inl n, by simp [K]⟩
        invFun := fun k => k.1.left
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨n, q⟩, hq⟩ => by
          change q = 1 at hq
          subst hq
          rfl
        map_mul' := fun a b => Subtype.ext (map_mul SemidirectProduct.inl a b) }
    have hsurjR : Function.Surjective (SemidirectProduct.rightHom (φ := φ)) :=
      fun q => ⟨SemidirectProduct.inr q, rfl⟩
    let eQ : (N ⋊[φ] Q) ⧸ K ≃* Q :=
      QuotientGroup.quotientKerEquivOfSurjective _ hsurjR
    exact ⟨K, inferInstance, inferInstance, inferInstance,
      hV.iso eN hNV, hW.iso eQ.symm hQW⟩
  · rintro ⟨N, _, _, _, hNV, hQW⟩
    exact kaloujnine_krasner_mem hV N hNV hQW

private theorem subsingleton_quot_top (G : Type) [Group G] :
    Subsingleton (G ⧸ (⊤ : Subgroup G)) :=
  ⟨fun a b => QuotientGroup.induction_on a fun _ =>
    QuotientGroup.induction_on b fun _ => QuotientGroup.eq.mpr trivial⟩

private abbrev fintype_mult_zmod (n : ℕ) [NeZero n] :
    Fintype (Multiplicative (ZMod n)) :=
  Fintype.ofEquiv (ZMod n) Multiplicative.ofAdd

private theorem pv_nontrivial_iff_prime {V : GroupPV} (hV : IsGroupPseudovariety V) :
    ¬ IsTrivialPV V ↔
      ∃ (p : ℕ) (hp : p.Prime),
        @V (Multiplicative (ZMod p)) inferInstance (@fintype_mult_zmod p ⟨hp.ne_zero⟩) := by
  constructor
  · intro hnt
    have hex : ∃ (G : Type) (_ : Group G) (_ : Fintype G), V G ∧ ¬ Subsingleton G := by
      by_contra hall
      apply hnt
      intro G _ _
      exact ⟨fun hG => by by_contra hns; exact hall ⟨G, inferInstance, inferInstance, hG, hns⟩,
        fun hs => hV.unit G hs⟩
    rcases hex with ⟨G, _, _, hG, hns⟩
    have hgt : 1 < Fintype.card G := Fintype.one_lt_card_iff_nontrivial.mpr
      (not_subsingleton_iff_nontrivial.mp hns)
    rcases Nat.exists_prime_and_dvd (by omega : Fintype.card G ≠ 1) with ⟨p, hp, hdvd⟩
    have _ : Fact p.Prime := ⟨hp⟩
    rcases exists_prime_orderOf_dvd_card p hdvd with ⟨x, hx⟩
    have _ : NeZero p := ⟨hp.ne_zero⟩
    let _ : Fintype (Multiplicative (ZMod p)) := fintype_mult_zmod p
    let f : Multiplicative (ZMod p) →* G :=
      { toFun := fun a => x ^ (Multiplicative.toAdd a).val
        map_one' := by change x ^ (0 : ZMod p).val = 1; simp
        map_mul' := fun a b => by
          change x ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
            x ^ (Multiplicative.toAdd a).val * x ^ (Multiplicative.toAdd b).val
          have hmv : ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) % p =
              ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) % orderOf x := by
            rw [hx]
          rw [ZMod.val_add, hmv, pow_mod_orderOf, pow_add] }
    have hfinj : Function.Injective f := by
      intro a b hab
      change x ^ (Multiplicative.toAdd a).val = x ^ (Multiplicative.toAdd b).val at hab
      have hmod : (Multiplicative.toAdd a).val ≡ (Multiplicative.toAdd b).val [MOD orderOf x] :=
        pow_eq_pow_iff_modEq.mp hab
      rw [hx] at hmod
      have hva : (Multiplicative.toAdd a).val < p := ZMod.val_lt _
      have hvb : (Multiplicative.toAdd b).val < p := ZMod.val_lt _
      have hveq : (Multiplicative.toAdd a).val = (Multiplicative.toAdd b).val := by
        rw [Nat.ModEq, Nat.mod_eq_of_lt hva, Nat.mod_eq_of_lt hvb] at hmod
        exact hmod
      exact Multiplicative.toAdd.injective (ZMod.val_injective p hveq)
    exact ⟨p, hp, pv_of_injective hV f hfinj hG⟩
  · rintro ⟨p, hp, hVp⟩ htriv
    have _ : NeZero p := ⟨hp.ne_zero⟩
    let _ : Fintype (Multiplicative (ZMod p)) := fintype_mult_zmod p
    have hs : Subsingleton (Multiplicative (ZMod p)) := (htriv _).mp hVp
    have hle : Fintype.card (Multiplicative (ZMod p)) ≤ 1 :=
      Fintype.card_le_one_iff_subsingleton.mpr hs
    have hcard : Fintype.card (Multiplicative (ZMod p)) = p :=
      (Fintype.card_congr (Multiplicative.ofAdd (α := ZMod p)).symm).trans (ZMod.card p)
    have := hp.two_le
    omega

private theorem nonabelian_simple_mem_semidirect {V W : GroupPV}
    (hV : IsGroupPseudovariety V) (hW : IsGroupPseudovariety W)
    (S : Type) [Group S] [Fintype S] [IsSimpleGroup S] :
    SemidirectGroupPV V W S ↔ V S ∨ W S := by
  constructor
  · intro hS
    rcases (semidirect_iff_ext hV hW S).mp hS with ⟨N, hNn, _, _, hNV, hQW⟩
    rcases hNn.eq_bot_or_eq_top with rfl | rfl
    · right
      let e : S ⧸ (⊥ : Subgroup S) ≃* S :=
        QuotientGroup.quotientBot
      exact hW.iso e hQW
    · left
      exact hV.iso Subgroup.topEquiv hNV
  · rintro (hVS | hWS)
    · let _ : Fintype (⊤ : Subgroup S) := Fintype.ofFinite _
      let _ : Fintype (S ⧸ (⊤ : Subgroup S)) := Fintype.ofFinite _
      exact kaloujnine_krasner_mem hV ⊤ (hV.iso Subgroup.topEquiv.symm hVS)
        (hW.unit _ (subsingleton_quot_top S))
    · let _ : Fintype (⊥ : Subgroup S) := Fintype.ofFinite _
      let _ : Fintype (S ⧸ (⊥ : Subgroup S)) := Fintype.ofFinite _
      exact kaloujnine_krasner_mem hV ⊥ (hV.unit _ inferInstance)
        (hW.iso QuotientGroup.quotientBot.symm hWS)

private theorem embed_group_in_alternating (G : Type) [Group G] [Fintype G]
    (n : ℕ) (hn : Fintype.card G + 2 ≤ n) :
    ∃ f : G →* alternatingGroup (Fin n), Function.Injective f := by
  let k : ℕ := Fintype.card G
  have hneG : Nonempty (G ≃ Fin k) := ⟨Fintype.equivFin G⟩
  rcases hneG with ⟨eG⟩
  let cayley : G →* Equiv.Perm (Fin k) :=
    { toFun := fun g => eG.symm.trans ((Equiv.mulLeft g).trans eG)
      map_one' := by ext i; simp
      map_mul' := fun g₁ g₂ => by ext i; simp }
  have hcay_inj : Function.Injective cayley := by
    intro g₁ g₂ h
    have h1 : cayley g₁ (eG 1) = cayley g₂ (eG 1) := congrFun (congrArg DFunLike.coe h) (eG 1)
    simpa [cayley] using h1
  let i0 : Fin n := ⟨k, by omega⟩
  let i1 : Fin n := ⟨k + 1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  let liftPerm : Equiv.Perm (Fin k) →* Equiv.Perm (Fin n) :=
    { toFun := fun σ =>
        { toFun := fun i => if hi : i.val < k then ⟨(σ ⟨i.val, hi⟩).val, by omega⟩ else i
          invFun := fun i => if hi : i.val < k then ⟨(σ.symm ⟨i.val, hi⟩).val, by omega⟩ else i
          left_inv := fun i => by
            by_cases hi : i.val < k
            · simp [dif_pos hi]
            · simp [dif_neg hi]
          right_inv := fun i => by
            by_cases hi : i.val < k
            · simp [dif_pos hi]
            · simp [dif_neg hi] }
      map_one' := by ext i; by_cases hi : i.val < k <;> simp
      map_mul' := fun σ τ => by
        ext i
        by_cases hi : i.val < k
        · have ht : (τ ⟨i.val, hi⟩).val < k := (τ ⟨i.val, hi⟩).isLt
          simp [hi, ht]
        · simp [hi] }
  let sw : Equiv.Perm (Fin n) := Equiv.swap i0 i1
  have hcomm : ∀ σ : Equiv.Perm (Fin k), liftPerm σ * sw = sw * liftPerm σ := by
    intro σ
    apply Equiv.ext
    intro i
    by_cases hi : i.val < k
    · have hs : (σ ⟨i.val, hi⟩).val < k := (σ ⟨i.val, hi⟩).isLt
      have hni0 : i ≠ i0 := by intro h; subst h; dsimp [i0] at hi; omega
      have hni1 : i ≠ i1 := by intro h; subst h; dsimp [i1] at hi; omega
      have hsi0 : (⟨(σ ⟨i.val, hi⟩).val, by omega⟩ : Fin n) ≠ i0 := by
        intro h; have := congrArg Fin.val h; dsimp [i0] at this; omega
      have hsi1 : (⟨(σ ⟨i.val, hi⟩).val, by omega⟩ : Fin n) ≠ i1 := by
        intro h; have := congrArg Fin.val h; dsimp [i1] at this; omega
      change (liftPerm σ) (sw i) = sw ((liftPerm σ) i)
      rw [Equiv.swap_apply_of_ne_of_ne hni0 hni1]
      have hlp : (liftPerm σ) i = ⟨(σ ⟨i.val, hi⟩).val, by omega⟩ := dif_pos hi
      rw [hlp, Equiv.swap_apply_of_ne_of_ne hsi0 hsi1]
    · have hsw_ge : ¬ (sw i).val < k := by
        by_cases h0 : i = i0
        · subst h0; simp [sw, i1]
        · by_cases h1 : i = i1
          · subst h1; simp [sw, i0]
          · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]; exact hi
      change (liftPerm σ) (sw i) = sw ((liftPerm σ) i)
      have hlp1 : (liftPerm σ) (sw i) = sw i := dif_neg hsw_ge
      have hlp2 : (liftPerm σ) i = i := dif_neg hi
      rw [hlp1, hlp2]
  have hsw_sq : sw * sw = 1 := Equiv.swap_mul_self i0 i1
  have hsw_sign : Equiv.Perm.sign sw = -1 := Equiv.Perm.sign_swap hi01
  let toAlt : Equiv.Perm (Fin k) →* alternatingGroup (Fin n) :=
    { toFun := fun σ =>
        ⟨if Equiv.Perm.sign (liftPerm σ) = 1 then liftPerm σ else liftPerm σ * sw, by
          rw [Equiv.Perm.mem_alternatingGroup]
          split_ifs with hs
          · exact hs
          · have hpm := Int.units_eq_one_or (Equiv.Perm.sign (liftPerm σ))
            rcases hpm with h1 | hm1
            · exact False.elim (hs h1)
            · rw [map_mul, hm1, hsw_sign]; rfl⟩
      map_one' := by
        apply Subtype.ext
        simp
      map_mul' := fun σ τ => by
        apply Subtype.ext
        change (if Equiv.Perm.sign (liftPerm (σ * τ)) = 1 then liftPerm (σ * τ)
          else liftPerm (σ * τ) * sw) =
          (if Equiv.Perm.sign (liftPerm σ) = 1 then liftPerm σ else liftPerm σ * sw) *
          (if Equiv.Perm.sign (liftPerm τ) = 1 then liftPerm τ else liftPerm τ * sw)
        rw [map_mul liftPerm σ τ, map_mul Equiv.Perm.sign]
        rcases Int.units_eq_one_or (Equiv.Perm.sign (liftPerm σ)) with hσ | hσ <;>
          rcases Int.units_eq_one_or (Equiv.Perm.sign (liftPerm τ)) with hτ | hτ
        · simp [hσ, hτ]
        · have hne : (-1 : ℤˣ) ≠ 1 := by intro h; cases h
          simp [hσ, hτ, hne, mul_assoc]
        · have hne : (-1 : ℤˣ) ≠ 1 := by intro h; cases h
          simp only [hσ, hτ, mul_one, hne, if_true, if_false]
          rw [mul_assoc (liftPerm σ) sw (liftPerm τ), ← hcomm τ, ← mul_assoc]
        · have hne : (-1 : ℤˣ) ≠ 1 := by intro h; cases h
          have hm1m1 : (-1 : ℤˣ) * (-1) = 1 := rfl
          simp only [hσ, hτ, hm1m1, hne, if_true, if_false]
          calc liftPerm σ * liftPerm τ
              = liftPerm σ * liftPerm τ * (sw * sw) := by rw [hsw_sq, mul_one]
            _ = liftPerm σ * (liftPerm τ * sw) * sw := by simp [mul_assoc]
            _ = liftPerm σ * (sw * liftPerm τ) * sw := by rw [hcomm τ]
            _ = (liftPerm σ * sw) * (liftPerm τ * sw) := by simp [mul_assoc] }
  have htoAlt_inj : Function.Injective toAlt := by
    intro σ τ h
    ext i
    have hval : ∀ ρ : Equiv.Perm (Fin k),
        ((toAlt ρ).1 ⟨i.val, by omega⟩).val = (ρ i).val := by
      intro ρ
      have hni0 : (⟨i.val, by omega⟩ : Fin n) ≠ i0 := by
        intro he; have := congrArg Fin.val he; dsimp [i0] at this; omega
      have hni1 : (⟨i.val, by omega⟩ : Fin n) ≠ i1 := by
        intro he; have := congrArg Fin.val he; dsimp [i1] at this; omega
      dsimp [toAlt]
      split_ifs
      · change ((liftPerm ρ) ⟨i.val, by omega⟩).val = (ρ i).val
        simp [liftPerm]
      · change ((liftPerm ρ) (sw ⟨i.val, by omega⟩)).val = (ρ i).val
        rw [Equiv.swap_apply_of_ne_of_ne hni0 hni1]
        simp [liftPerm]
    have hv' : ((toAlt σ).1 ⟨i.val, by omega⟩).val = ((toAlt τ).1 ⟨i.val, by omega⟩).val :=
      congrArg (fun p : alternatingGroup (Fin n) => (p.1 ⟨i.val, by omega⟩).val) h
    rwa [hval σ, hval τ] at hv'
  exact ⟨toAlt.comp cayley, htoAlt_inj.comp hcay_inj⟩

private theorem not_allGroup_avoids_alt {V W : GroupPV}
    (hV : IsGroupPseudovariety V) (hW : IsGroupPseudovariety W)
    (hnV : ¬ IsAllGroupPV V) (hnW : ¬ IsAllGroupPV W) :
    ∃ n : ℕ, 5 ≤ n ∧ ¬ V (alternatingGroup (Fin n)) ∧ ¬ W (alternatingGroup (Fin n)) := by
  have hexV : ∃ (G : Type) (_ : Group G) (_ : Fintype G), ¬ V G := by
    by_contra h
    exact hnV fun G _ _ => by by_contra hg; exact h ⟨G, inferInstance, inferInstance, hg⟩
  have hexW : ∃ (G : Type) (_ : Group G) (_ : Fintype G), ¬ W G := by
    by_contra h
    exact hnW fun G _ _ => by by_contra hg; exact h ⟨G, inferInstance, inferInstance, hg⟩
  rcases hexV with ⟨G₁, _, _, hG₁⟩
  rcases hexW with ⟨G₂, _, _, hG₂⟩
  let n : ℕ := max 5 (Fintype.card (G₁ × G₂) + 2)
  refine ⟨n, le_max_left _ _, ?_, ?_⟩
  · rcases embed_group_in_alternating (G₁ × G₂) n (le_max_right _ _) with ⟨f, hf⟩
    intro hA
    have hP : V (G₁ × G₂) := pv_of_injective hV f hf hA
    exact hG₁ (pv_of_injective hV (MonoidHom.inl G₁ G₂) (fun a b h => (Prod.mk.inj h).1) hP)
  · rcases embed_group_in_alternating (G₁ × G₂) n (le_max_right _ _) with ⟨f, hf⟩
    intro hA
    have hP : W (G₁ × G₂) := pv_of_injective hW f hf hA
    exact hG₂ (pv_of_injective hW (MonoidHom.inr G₁ G₂) (fun a b h => (Prod.mk.inj h).2) hP)

private theorem semidirect_assoc {U V W : GroupPV}
    (hU : IsGroupPseudovariety U) (hV : IsGroupPseudovariety V) (hW : IsGroupPseudovariety W)
    (G : Type) [Group G] [Fintype G] :
    SemidirectGroupPV (SemidirectGroupPV U V) W G ↔
      SemidirectGroupPV U (SemidirectGroupPV V W) G := by
  constructor
  · intro h
    rcases (semidirect_iff_ext (isGroupPV_semidirect U V) hW G).mp h with
      ⟨N, _, _, _, hN, hQ⟩
    rcases (semidirect_iff_ext hU hV N).mp hN with ⟨M, _, _, _, hMU, hNV⟩
    let Q : Type := G ⧸ N
    let π : G →* Q := QuotientGroup.mk' N
    have hsurj : Function.Surjective π := QuotientGroup.mk'_surjective N
    let s : Q → G := fun q => Classical.choose (hsurj q)
    have hs : ∀ q : Q, π (s q) = q := fun q => Classical.choose_spec (hsurj q)
    let _ : Fintype (Q → N) := Fintype.ofFinite _
    let _ : Fintype (Q → M) := Fintype.ofFinite _
    let _ : Fintype (Q → N ⧸ M) := Fintype.ofFinite _
    let actN : Q →* MulAut (Q → N) :=
      { toFun := fun q₁ =>
          { toFun := fun f q => f (q * q₁)
            invFun := fun f q => f (q * q₁⁻¹)
            left_inv := fun f => by funext q; simp [mul_assoc]
            right_inv := fun f => by funext q; simp [mul_assoc]
            map_mul' := fun _ _ => rfl }
        map_one' := by ext f q; simp
        map_mul' := fun q₁ q₂ => by ext f q; simp [mul_assoc] }
    let _ : Fintype ((Q → N) ⋊[actN] Q) := fintypeSemidirect actN
    let emb : G →* ((Q → N) ⋊[actN] Q) :=
      { toFun := fun g =>
          ⟨fun q => ⟨(s q * g) * (s (q * π g))⁻¹, by
              have hc : (s (q * π g))⁻¹ * (s q * g) ∈ N := by
                rw [← QuotientGroup.eq]; change π _ = π _; rw [hs, map_mul, hs]
              simpa [mul_assoc] using
                Subgroup.Normal.conj_mem inferInstance _ hc (s (q * π g))⟩,
           π g⟩
        map_one' := by ext; (next q => simp); exact map_one π
        map_mul' := fun g₁ g₂ => by
          ext
          · next q =>
            change (s q * (g₁ * g₂)) * (s (q * π (g₁ * g₂)))⁻¹ =
              ((s q * g₁) * (s (q * π g₁))⁻¹) *
                ((s (q * π g₁) * g₂) * (s (q * π g₁ * π g₂))⁻¹)
            rw [map_mul π g₁ g₂]; group
          · exact map_mul π g₁ g₂ }
    have hinj : Function.Injective emb := by
      intro g₁ g₂ he
      have hπ : π g₁ = π g₂ := congrArg SemidirectProduct.right he
      have hv : (s 1 * g₁) * (s (1 * π g₁))⁻¹ = (s 1 * g₂) * (s (1 * π g₂))⁻¹ :=
        congrArg Subtype.val (congrFun (congrArg SemidirectProduct.left he) 1)
      rw [hπ] at hv
      exact mul_left_cancel (mul_right_cancel hv)
    let actNV : Q →* MulAut (Q → N ⧸ M) :=
      { toFun := fun q₁ =>
          { toFun := fun f q => f (q * q₁)
            invFun := fun f q => f (q * q₁⁻¹)
            left_inv := fun f => by funext q; simp [mul_assoc]
            right_inv := fun f => by funext q; simp [mul_assoc]
            map_mul' := fun _ _ => rfl }
        map_one' := by ext f q; simp
        map_mul' := fun q₁ q₂ => by ext f q; simp [mul_assoc] }
    let _ : Fintype ((Q → N ⧸ M) ⋊[actNV] Q) := fintypeSemidirect actNV
    let proj : ((Q → N) ⋊[actN] Q) →* ((Q → N ⧸ M) ⋊[actNV] Q) :=
      { toFun := fun w => ⟨fun q => QuotientGroup.mk' M (w.left q), w.right⟩
        map_one' := rfl
        map_mul' := fun w₁ w₂ => by ext <;> rfl }
    have hproj_surj : Function.Surjective proj := by
      rintro ⟨f, q⟩
      refine ⟨⟨fun r => Classical.choose (QuotientGroup.mk'_surjective M (f r)), q⟩, ?_⟩
      ext
      · next r => exact Classical.choose_spec (QuotientGroup.mk'_surjective M (f r))
      · rfl
    let K : Subgroup ((Q → N) ⋊[actN] Q) := proj.ker
    have _ : K.Normal := proj.normal_ker
    let _ : Fintype K := Fintype.ofFinite _
    let _ : Fintype (((Q → N) ⋊[actN] Q) ⧸ K) := Fintype.ofFinite _
    let eK : (Q → M) ≃* K :=
      { toFun := fun f => ⟨⟨fun q => (f q).1, 1⟩, by
          change proj ⟨fun q => (f q).1, 1⟩ = 1
          ext
          · next q => exact (QuotientGroup.eq_one_iff (f q).1).mpr (f q).2
          · rfl⟩
        invFun := fun k q => ⟨k.1.left q, by
          have hk : proj k.1 = 1 := k.2
          have hq : QuotientGroup.mk' M (k.1.left q) = 1 :=
            congrFun (congrArg SemidirectProduct.left hk) q
          exact (QuotientGroup.eq_one_iff _).mp hq⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨⟨f, q⟩, hk⟩ => by
          have hq : q = 1 := congrArg SemidirectProduct.right hk
          subst hq; rfl
        map_mul' := fun f₁ f₂ => by
          apply Subtype.ext; ext
          · next q => simp [SemidirectProduct.mul_left, actN]
          · exact (mul_one 1).symm }
    have hKU : U K := hU.iso eK (pv_pi hU (fun _ => M) (fun _ => hMU))
    have hQVW : SemidirectGroupPV V W (((Q → N) ⋊[actN] Q) ⧸ K) :=
      (isGroupPV_semidirect V W).iso
        (QuotientGroup.quotientKerEquivOfSurjective proj hproj_surj).symm
        (semidirect_mem_of_sd actNV (pv_pi hV (fun _ => N ⧸ M) (fun _ => hNV)) hQ)
    exact pv_of_injective (isGroupPV_semidirect U (SemidirectGroupPV V W)) emb hinj
      (kaloujnine_krasner_mem hU K hKU hQVW)
  · intro h
    rcases (semidirect_iff_ext hU (isGroupPV_semidirect V W) G).mp h with
      ⟨M, _, _, _, hMU, hQ⟩
    rcases (semidirect_iff_ext hV hW (G ⧸ M)).mp hQ with ⟨L, _, _, _, hLV, hRW⟩
    let π : G →* G ⧸ M := QuotientGroup.mk' M
    let N : Subgroup G := L.comap π
    have _ : N.Normal := Subgroup.Normal.comap inferInstance π
    let _ : Fintype N := Fintype.ofFinite _
    let _ : Fintype (G ⧸ N) := Fintype.ofFinite _
    let MN : Subgroup N := M.comap N.subtype
    have _ : MN.Normal := Subgroup.Normal.comap inferInstance N.subtype
    let _ : Fintype MN := Fintype.ofFinite _
    let _ : Fintype (N ⧸ MN) := Fintype.ofFinite _
    have hMle : M ≤ N := fun x hx => by
      change π x ∈ L
      rw [show π x = 1 from (QuotientGroup.eq_one_iff x).mpr hx]
      exact L.one_mem
    let eMN : M ≃* MN :=
      { toFun := fun x => ⟨⟨x.1, hMle x.2⟩, x.2⟩
        invFun := fun y => ⟨y.1.1, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    let fNL : N →* L :=
      { toFun := fun x => ⟨π x.1, x.2⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun a b => Subtype.ext (map_mul π a.1 b.1) }
    have hfNL_surj : Function.Surjective fNL := by
      rintro ⟨q, hq⟩
      rcases QuotientGroup.mk'_surjective M q with ⟨x, rfl⟩
      exact ⟨⟨x, hq⟩, rfl⟩
    have hfNL_ker : fNL.ker = MN := by
      ext x
      rw [MonoidHom.mem_ker, Subtype.ext_iff]
      exact QuotientGroup.eq_one_iff x.1
    let eNL : N ⧸ MN ≃* L :=
      (QuotientGroup.quotientMulEquivOfEq hfNL_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective fNL hfNL_surj)
    have hNUV : SemidirectGroupPV U V N :=
      kaloujnine_krasner_mem hU MN (hU.iso eMN hMU) (hV.iso eNL.symm hLV)
    let fGR : G →* (G ⧸ M) ⧸ L := (QuotientGroup.mk' L).comp π
    have hfGR_surj : Function.Surjective fGR :=
      (QuotientGroup.mk'_surjective L).comp (QuotientGroup.mk'_surjective M)
    have hfGR_ker : fGR.ker = N := by
      ext x
      change QuotientGroup.mk' L (π x) = 1 ↔ π x ∈ L
      exact QuotientGroup.eq_one_iff (π x)
    let eGR : G ⧸ N ≃* (G ⧸ M) ⧸ L :=
      (QuotientGroup.quotientMulEquivOfEq hfGR_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective fGR hfGR_surj)
    exact kaloujnine_krasner_mem (isGroupPV_semidirect U V) N hNUV (hW.iso eGR.symm hRW)

private theorem semidirect_trivial_left {V W : GroupPV}
    (hV : IsGroupPseudovariety V) (hW : IsGroupPseudovariety W) (ht : IsTrivialPV V)
    (G : Type) [Group G] [Fintype G] : SemidirectGroupPV V W G ↔ W G := by
  rw [semidirect_iff_ext hV hW]
  constructor
  · rintro ⟨N, _, _, _, hNV, hQW⟩
    have _ : Subsingleton N := (ht N).mp hNV
    have hbot : N = ⊥ := by
      ext x
      refine ⟨fun hx => ?_, fun hx => by rw [Subgroup.mem_bot.mp hx]; exact N.one_mem⟩
      have : (⟨x, hx⟩ : N) = 1 := Subsingleton.elim _ _
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val this)
    subst hbot
    exact hW.iso QuotientGroup.quotientBot hQW
  · intro hWG
    let _ : Fintype (⊥ : Subgroup G) := Fintype.ofFinite _
    let _ : Fintype (G ⧸ (⊥ : Subgroup G)) := Fintype.ofFinite _
    exact ⟨⊥, inferInstance, inferInstance, inferInstance,
      hV.unit _ inferInstance, hW.iso QuotientGroup.quotientBot.symm hWG⟩

private theorem semidirect_trivial_right {V W : GroupPV}
    (hV : IsGroupPseudovariety V) (hW : IsGroupPseudovariety W) (ht : IsTrivialPV W)
    (G : Type) [Group G] [Fintype G] : SemidirectGroupPV V W G ↔ V G := by
  rw [semidirect_iff_ext hV hW]
  constructor
  · rintro ⟨N, _, _, _, hNV, hQW⟩
    have _ : Subsingleton (G ⧸ N) := (ht (G ⧸ N)).mp hQW
    have htop : N = ⊤ := by
      ext x
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      have : QuotientGroup.mk' N x = 1 := Subsingleton.elim _ _
      exact (QuotientGroup.eq_one_iff x).mp this
    subst htop
    exact hV.iso Subgroup.topEquiv hNV
  · intro hVG
    let _ : Fintype (⊤ : Subgroup G) := Fintype.ofFinite _
    let _ : Fintype (G ⧸ (⊤ : Subgroup G)) := Fintype.ofFinite _
    exact ⟨⊤, inferInstance, inferInstance, inferInstance,
      hV.iso Subgroup.topEquiv.symm hVG, hW.unit _ (subsingleton_quot_top G)⟩

private theorem semidirect_all_iff {V W : GroupPV}
    (hV : IsGroupPseudovariety V) (hW : IsGroupPseudovariety W) :
    IsAllGroupPV (SemidirectGroupPV V W) ↔ IsAllGroupPV V ∨ IsAllGroupPV W := by
  constructor
  · intro hall
    by_contra hnor
    have hnV : ¬ IsAllGroupPV V := fun h => hnor (Or.inl h)
    have hnW : ¬ IsAllGroupPV W := fun h => hnor (Or.inr h)
    rcases not_allGroup_avoids_alt hV hW hnV hnW with ⟨n, hn5, hVA, hWA⟩
    have hcard : 5 ≤ Nat.card (Fin n) := by simpa [Nat.card_fin] using hn5
    have _ : IsSimpleGroup (alternatingGroup (Fin n)) := alternatingGroup.isSimpleGroup hcard
    have hmem := (nonabelian_simple_mem_semidirect hV hW (alternatingGroup (Fin n))).mp
      (hall (alternatingGroup (Fin n)))
    exact hmem.elim hVA hWA
  · rintro (haV | haW) G _ _
    · let _ : Fintype (⊤ : Subgroup G) := Fintype.ofFinite _
      let _ : Fintype (G ⧸ (⊤ : Subgroup G)) := Fintype.ofFinite _
      exact kaloujnine_krasner_mem hV ⊤ (haV _) (hW.unit _ (subsingleton_quot_top G))
    · let _ : Fintype (⊥ : Subgroup G) := Fintype.ofFinite _
      let _ : Fintype (G ⧸ (⊥ : Subgroup G)) := Fintype.ofFinite _
      exact kaloujnine_krasner_mem hV ⊥ (hV.unit _ inferInstance) (haW _)

/-- Structure of the semidirect product of group pseudovarieties:
(1) `SemidirectGroupPV V W` is a group pseudovariety characterized via Kaloujnine-Krasner wreath
embeddings as the class of all finite extensions of a group in `V` by a group in `W`;
(2) `SemidirectGroupPV` is associative with `IsTrivialPV` as two-sided identity;
(3) a group pseudovariety is nontrivial if and only if it contains a cyclic group of prime order;
(4) every finite simple group belongs to `V * W` if and only if it belongs to `V` or `W`, and
`V * W` equals all finite groups if and only if `V` or `W` equals all finite groups. -/
theorem semidirect_pseudovariety_structure (U V W : GroupPV)
    (hU : IsGroupPseudovariety U) (hV : IsGroupPseudovariety V) (hW : IsGroupPseudovariety W) :
    IsGroupPseudovariety (SemidirectGroupPV V W) ∧
    (∀ (G : Type) [Group G] [Fintype G],
      SemidirectGroupPV V W G ↔
        ∃ (N : Subgroup G) (_ : N.Normal) (_ : Fintype N) (_ : Fintype (G ⧸ N)),
          V N ∧ W (G ⧸ N)) ∧
    (∀ (G : Type) [Group G] [Fintype G],
      SemidirectGroupPV (SemidirectGroupPV U V) W G ↔
        SemidirectGroupPV U (SemidirectGroupPV V W) G) ∧
    (IsTrivialPV V → ∀ (G : Type) [Group G] [Fintype G], SemidirectGroupPV V W G ↔ W G) ∧
    (IsTrivialPV W → ∀ (G : Type) [Group G] [Fintype G], SemidirectGroupPV V W G ↔ V G) ∧
    (¬ IsTrivialPV V ↔
      ∃ (p : ℕ), p.Prime ∧ ∃ (_ : Fintype (Multiplicative (ZMod p))),
        V (Multiplicative (ZMod p))) ∧
    (∀ (S : Type) [Group S] [Fintype S] [IsSimpleGroup S],
      SemidirectGroupPV V W S ↔ V S ∨ W S) ∧
    (IsAllGroupPV (SemidirectGroupPV V W) ↔ IsAllGroupPV V ∨ IsAllGroupPV W) :=
  ⟨isGroupPV_semidirect V W, semidirect_iff_ext hV hW, semidirect_assoc hU hV hW,
    semidirect_trivial_left hV hW, semidirect_trivial_right hV hW,
    (pv_nontrivial_iff_prime hV).trans
      ⟨fun ⟨p, hp, hVp⟩ => ⟨p, hp, @fintype_mult_zmod p ⟨hp.ne_zero⟩, hVp⟩,
       fun ⟨p, hp, ft, hVp⟩ =>
        ⟨p, hp, @IsGroupPseudovariety.iso V hV _ _ _ ft _ (@fintype_mult_zmod p ⟨hp.ne_zero⟩)
          (MulEquiv.refl _) hVp⟩⟩,
    fun S _ _ _ => nonabelian_simple_mem_semidirect hV hW S,
    semidirect_all_iff hV hW⟩

private theorem vKernel_self_conj (V : GroupPV) {M : Type} [InverseMonoid M]
    (x : M) {k : M} (hk : k ∈ vKernel V M) : x * k * x⁻¹ ∈ vKernel V M := by
  intro G _ _ hG R hR
  rcases hR x with ⟨g, hg⟩
  have hgi : (x⁻¹, g⁻¹) ∈ R := rel_inv_mem R hR hg
  have hk1 : (k, (1 : G)) ∈ R := hk G hG R hR
  have hprod := R.mul_mem (R.mul_mem hg hk1) hgi
  change (x * k * x⁻¹, g * 1 * g⁻¹) ∈ R at hprod
  rwa [mul_one, mul_inv_cancel] at hprod

private theorem vKernel_realizing_rel {V : GroupPV} (hV : IsGroupPseudovariety V)
    (M : Type) [Monoid M] [Finite M] :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G), V G ∧
      ∃ R : Submonoid (M × G), IsRelMorphism M G R ∧
        {m : M | (m, (1 : G)) ∈ R} = vKernel V M := by
  let ι : Type := {m : M // m ∉ vKernel V M}
  have hex : ∀ i : ι, ∃ (P : Σ (H : Type), Group H × Fintype H),
      @V P.1 P.2.1 P.2.2 ∧
      ∃ R : @Submonoid (M × P.1) (@Prod.instMulOneClass M P.1 _ P.2.1.toMulOneClass),
        @IsRelMorphism M P.1 _ P.2.1.toMonoid R ∧
        (i.1, P.2.1.one) ∉ R := by
    intro ⟨m, hm⟩
    by_contra hall
    apply hm
    intro H instGH instFH hH R hR
    by_contra hnot
    exact hall ⟨⟨H, (instGH, instFH)⟩, hH, R, hR, hnot⟩
  let P : ι → Σ (H : Type), Group H × Fintype H := fun i => Classical.choose (hex i)
  let H : ι → Type := fun i => (P i).1
  let _ : ∀ i, Group (H i) := fun i => (P i).2.1
  let _ : ∀ i, Fintype (H i) := fun i => (P i).2.2
  have hHV : ∀ i, V (H i) := fun i => (Classical.choose_spec (hex i)).1
  have hHR : ∀ i, ∃ R : Submonoid (M × H i),
      IsRelMorphism M (H i) R ∧ (i.1, (1 : H i)) ∉ R :=
    fun i => (Classical.choose_spec (hex i)).2
  let Ri : ∀ i, Submonoid (M × H i) := fun i => Classical.choose (hHR i)
  have hRi_rel : ∀ i, IsRelMorphism M (H i) (Ri i) := fun i => (Classical.choose_spec (hHR i)).1
  have hRi_not : ∀ i, (i.1, (1 : H i)) ∉ Ri i := fun i => (Classical.choose_spec (hHR i)).2
  let G : Type := ∀ i : ι, H i
  let _ : Fintype G := Fintype.ofFinite _
  have hGV : V G := pv_pi hV H hHV
  let R : Submonoid (M × G) :=
    { carrier := {p | ∀ i : ι, (p.1, p.2 i) ∈ Ri i}
      one_mem' := fun i => (Ri i).one_mem
      mul_mem' := fun ha hb i => (Ri i).mul_mem (ha i) (hb i) }
  have hR : IsRelMorphism M G R := fun m =>
    ⟨fun i => Classical.choose (hRi_rel i m),
     fun i => Classical.choose_spec (hRi_rel i m)⟩
  refine ⟨G, inferInstance, inferInstance, hGV, R, hR, ?_⟩
  apply Set.Subset.antisymm
  · intro m hm
    by_contra hnot
    exact hRi_not ⟨m, hnot⟩ (hm ⟨m, hnot⟩)
  · intro m hm
    exact hm G hGV R hR

private theorem vKernel_antitone {V W : GroupPV}
    (hVW : ∀ (G : Type) [Group G] [Fintype G], V G → W G)
    (M : Type) [Monoid M] : vKernel W M ⊆ vKernel V M :=
  fun _ hm G _ _ hG R hR => hm G (hVW G hG) R hR

private theorem vKernel_trivial {V : GroupPV} (ht : IsTrivialPV V)
    (M : Type) [Monoid M] : vKernel V M = Set.univ := by
  ext m
  refine ⟨fun _ => trivial, fun _ G _ _ hG R hR => ?_⟩
  have _ : Subsingleton G := (ht G).mp hG
  rcases hR m with ⟨g, hg⟩
  rwa [Subsingleton.elim g 1] at hg

private theorem vKernel_congr_equiv (V : GroupPV) {M₁ M₂ : Type} [Monoid M₁] [Monoid M₂]
    (e : M₁ ≃* M₂) (m : M₁) : e m ∈ vKernel V M₂ ↔ m ∈ vKernel V M₁ := by
  constructor
  · intro hm G _ _ hG R hR
    let R₂ : Submonoid (M₂ × G) :=
      R.map (MulEquiv.prodCongr e (MulEquiv.refl G)).toMonoidHom
    have hR₂ : IsRelMorphism M₂ G R₂ := fun m₂ => by
      rcases hR (e.symm m₂) with ⟨g, hg⟩
      exact ⟨g, ⟨(e.symm m₂, g), hg, Prod.ext (e.apply_symm_apply m₂) rfl⟩⟩
    rcases hm G hG R₂ hR₂ with ⟨⟨m', g'⟩, hmem, heq⟩
    have hm' : m' = m := e.injective (congrArg Prod.fst heq)
    have hg' : g' = 1 := congrArg Prod.snd heq
    subst hm'; subst hg'; exact hmem
  · intro hm G _ _ hG R₂ hR₂
    let R₁ : Submonoid (M₁ × G) :=
      R₂.map (MulEquiv.prodCongr e.symm (MulEquiv.refl G)).toMonoidHom
    have hR₁ : IsRelMorphism M₁ G R₁ := fun m₁ => by
      rcases hR₂ (e m₁) with ⟨g, hg⟩
      exact ⟨g, ⟨(e m₁, g), hg, Prod.ext (e.symm_apply_apply m₁) rfl⟩⟩
    rcases hm G hG R₁ hR₁ with ⟨⟨m', g'⟩, hmem, heq⟩
    have hm' : m' = e m := by
      have h1 : e.symm m' = m := congrArg Prod.fst heq
      rw [← h1, e.apply_symm_apply]
    have hg' : g' = 1 := congrArg Prod.snd heq
    subst hm'; subst hg'; exact hmem

private theorem vKernel_prod {V : GroupPV} (hV : IsGroupPseudovariety V)
    (M₁ M₂ : Type) [Monoid M₁] [Monoid M₂] :
    vKernel V (M₁ × M₂) = vKernel V M₁ ×ˢ vKernel V M₂ := by
  ext ⟨m₁, m₂⟩
  constructor
  · intro hm
    refine ⟨fun G _ _ hG R₁ hR₁ => ?_, fun G _ _ hG R₂ hR₂ => ?_⟩
    · let R : Submonoid ((M₁ × M₂) × G) :=
        { carrier := {p | (p.1.1, p.2) ∈ R₁}
          one_mem' := R₁.one_mem
          mul_mem' := fun ha hb => R₁.mul_mem ha hb }
      exact hm G hG R (fun p => hR₁ p.1)
    · let R : Submonoid ((M₁ × M₂) × G) :=
        { carrier := {p | (p.1.2, p.2) ∈ R₂}
          one_mem' := R₂.one_mem
          mul_mem' := fun ha hb => R₂.mul_mem ha hb }
      exact hm G hG R (fun p => hR₂ p.2)
  · rintro ⟨hm₁, hm₂⟩ G _ _ hG R hR
    let R₁ : Submonoid (M₁ × G) :=
      { carrier := {p | ((p.1, (1 : M₂)), p.2) ∈ R}
        one_mem' := R.one_mem
        mul_mem' := fun {a b} ha hb => by
          have := R.mul_mem ha hb
          change ((a.1 * b.1, (1 : M₂) * 1), a.2 * b.2) ∈ R at this
          rwa [one_mul] at this }
    let R₂ : Submonoid (M₂ × G) :=
      { carrier := {p | (((1 : M₁), p.1), p.2) ∈ R}
        one_mem' := R.one_mem
        mul_mem' := fun {a b} ha hb => by
          have := R.mul_mem ha hb
          change (((1 : M₁) * 1, a.1 * b.1), a.2 * b.2) ∈ R at this
          rwa [one_mul] at this }
    have _ := hV
    have h1 : ((m₁, (1 : M₂)), (1 : G)) ∈ R := hm₁ G hG R₁ (fun a => hR (a, 1))
    have h2 : (((1 : M₁), m₂), (1 : G)) ∈ R := hm₂ G hG R₂ (fun b => hR (1, b))
    have h12 := R.mul_mem h1 h2
    change ((m₁ * 1, 1 * m₂), (1 : G) * 1) ∈ R at h12
    rwa [mul_one, one_mul, one_mul] at h12

private theorem iteratedVKernel_prod {V W : GroupPV}
    (hV : IsGroupPseudovariety V) (hW : IsGroupPseudovariety W)
    (M₁ M₂ : Type) [Monoid M₁] [Monoid M₂] :
    iteratedVKernel V W (M₁ × M₂) = iteratedVKernel V W M₁ ×ˢ iteratedVKernel V W M₂ := by
  let e : vKernelSubmonoid W (M₁ × M₂) ≃*
      (vKernelSubmonoid W M₁ × vKernelSubmonoid W M₂) :=
    { toFun := fun x =>
        have hx := Set.ext_iff.mp (vKernel_prod hW M₁ M₂) x.1 |>.mp x.2
        (⟨x.1.1, hx.1⟩, ⟨x.1.2, hx.2⟩)
      invFun := fun p =>
        ⟨(p.1.1, p.2.1),
          Set.ext_iff.mp (vKernel_prod hW M₁ M₂) (p.1.1, p.2.1) |>.mpr ⟨p.1.2, p.2.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  ext ⟨m₁, m₂⟩
  constructor
  · rintro ⟨x, hx, heq⟩
    have hx' : e x ∈ vKernel V (vKernelSubmonoid W M₁ × vKernelSubmonoid W M₂) :=
      (vKernel_congr_equiv V e x).mpr hx
    rw [vKernel_prod hV] at hx'
    have h1 : m₁ = (e x).1.1 := (congrArg Prod.fst heq).symm
    have h2 : m₂ = (e x).2.1 := (congrArg Prod.snd heq).symm
    exact ⟨⟨(e x).1, hx'.1, h1.symm⟩, ⟨(e x).2, hx'.2, h2.symm⟩⟩
  · rintro ⟨⟨x₁, hx₁, rfl⟩, ⟨x₂, hx₂, rfl⟩⟩
    have hp : (x₁, x₂) ∈ vKernel V (vKernelSubmonoid W M₁ × vKernelSubmonoid W M₂) := by
      rw [vKernel_prod hV]; exact ⟨hx₁, hx₂⟩
    refine ⟨e.symm (x₁, x₂), ?_, rfl⟩
    exact (vKernel_congr_equiv V e (e.symm (x₁, x₂))).mp (by simpa using hp)

private theorem iterated_subset_semidirect {V W : GroupPV}
    (hV : IsGroupPseudovariety V) (hW : IsGroupPseudovariety W)
    (M : Type) [Monoid M] :
    iteratedVKernel V W M ⊆ vKernel (SemidirectGroupPV V W) M ∧
      vKernel (SemidirectGroupPV V W) M ⊆ vKernel W M := by
  refine ⟨?_, vKernel_antitone (fun G _ _ hWG => by
    let _ : Fintype (⊥ : Subgroup G) := Fintype.ofFinite _
    let _ : Fintype (G ⧸ (⊥ : Subgroup G)) := Fintype.ofFinite _
    exact kaloujnine_krasner_mem hV ⊥ (hV.unit _ inferInstance)
      (hW.iso QuotientGroup.quotientBot.symm hWG)) M⟩
  rintro _ ⟨⟨m, hmW⟩, hmV, rfl⟩ H _ _ hHVW R hR
  rcases (semidirect_iff_ext hV hW H).mp hHVW with ⟨N, _, _, _, hNV, hQW⟩
  let π : H →* H ⧸ N := QuotientGroup.mk' N
  let RQ : Submonoid (M × H ⧸ N) :=
    R.map (MonoidHom.prodMap (MonoidHom.id M) π)
  have hRQ : IsRelMorphism M (H ⧸ N) RQ := fun a => by
    rcases hR a with ⟨h, hh⟩
    exact ⟨π h, ⟨(a, h), hh, rfl⟩⟩
  let RN : Submonoid (vKernelSubmonoid W M × N) :=
    { carrier := {p | (p.1.1, p.2.1) ∈ R}
      one_mem' := R.one_mem
      mul_mem' := fun ha hb => R.mul_mem ha hb }
  have hRN : IsRelMorphism (vKernelSubmonoid W M) N RN := fun ⟨k, hk⟩ => by
    rcases hk (H ⧸ N) hQW RQ hRQ with ⟨⟨k', h⟩, hhR, heq⟩
    have hk' : k' = k := congrArg Prod.fst heq
    have hhN : h ∈ N := (QuotientGroup.eq_one_iff h).mp (congrArg Prod.snd heq)
    subst hk'
    exact ⟨⟨h, hhN⟩, hhR⟩
  exact hmV N hNV RN hRN

/-- General calculus of group kernels and unconditional forward inclusion:
(1) for every inverse monoid `M` and group pseudovariety `V`, `vKernel V M` is a full (`E(M)`
contained in `K_V(M)`) self-conjugate inverse submonoid, and every relational morphism into a
finite group is closed under componentwise inversion;
(2) for every finite monoid `M` and group pseudovariety `V`, there exists a single finite group
`G` in `V` and a relational morphism `R` from `M` into `G` whose preimage of `1` is `vKernel V M`;
(3) `vKernel` is antitone in `V` and commutes with binary direct products (as does
`iteratedVKernel`);
(4) for every monoid `M`, `K_V(K_W(M)) <= K_{V * W}(M) <= K_W(M)`. -/
theorem vKernel_calculus_and_forward_inclusion (V W : GroupPV)
    (hV : IsGroupPseudovariety V) (hW : IsGroupPseudovariety W) :
    (∀ (M : Type) [InverseMonoid M],
      idempotents M ⊆ vKernel V M ∧
      (∀ m ∈ vKernel V M, m⁻¹ ∈ vKernel V M) ∧
      (∀ x : M, ∀ k ∈ vKernel V M, x * k * x⁻¹ ∈ vKernel V M) ∧
      (∀ (G : Type) [Group G] [Fintype G] (R : Submonoid (M × G)),
        IsRelMorphism M G R → ∀ m : M, ∀ g : G, (m, g) ∈ R ↔ (m⁻¹, g⁻¹) ∈ R)) ∧
    (∀ (M : Type) [Monoid M] [Fintype M],
      ∃ (G : Type) (_ : Group G) (_ : Fintype G), V G ∧
        ∃ R : Submonoid (M × G), IsRelMorphism M G R ∧
          {m : M | (m, (1 : G)) ∈ R} = vKernel V M) ∧
    ((∀ (G : Type) [Group G] [Fintype G], V G → W G) →
      ∀ (M : Type) [Monoid M], vKernel W M ⊆ vKernel V M) ∧
    (∀ (M₁ M₂ : Type) [Monoid M₁] [Monoid M₂],
      vKernel V (M₁ × M₂) = vKernel V M₁ ×ˢ vKernel V M₂ ∧
      iteratedVKernel V W (M₁ × M₂) = iteratedVKernel V W M₁ ×ˢ iteratedVKernel V W M₂) ∧
    (∀ (M : Type) [Monoid M],
      iteratedVKernel V W M ⊆ vKernel (SemidirectGroupPV V W) M ∧
      vKernel (SemidirectGroupPV V W) M ⊆ vKernel W M) :=
  ⟨fun M _ => ⟨idem_subset_vKernel V M, fun _ hm => vKernel_inv_mem V hm,
    fun x _ hk => vKernel_self_conj V x hk,
    fun _ _ _ R hR m g => ⟨rel_inv_mem R hR, fun h => by
      have := rel_inv_mem R hR h
      rwa [inv_inv_eq, inv_inv] at this⟩⟩,
   fun M _ _ => vKernel_realizing_rel hV M,
   fun hVW M _ => vKernel_antitone hVW M,
   fun M₁ M₂ _ _ => ⟨vKernel_prod hV M₁ M₂, iteratedVKernel_prod hV hW M₁ M₂⟩,
   fun M _ => iterated_subset_semidirect hV hW M⟩

/-- Right-translation partial bijection `inl x |-> inl (x * s)` on `S + Bool`, undefined on the
`Bool` summand. -/
def simpleBridgeRight (S : Type) [Group S] (s : S) : PartBij (S ⊕ Bool) where
  toFun
    | Sum.inl x => some (Sum.inl (x * s))
    | Sum.inr _ => none
  invFun
    | Sum.inl y => some (Sum.inl (y * s⁻¹))
    | Sum.inr _ => none
  mem_iff u v :=
    match u, v with
    | Sum.inl x, Sum.inl y =>
      ⟨fun h =>
        have hy : x * s = y := Sum.inl.inj (Option.some.inj h)
        congrArg (fun z => some (Sum.inl z))
          (Eq.trans (congrArg (· * s⁻¹) hy.symm)
            (Eq.trans (mul_assoc x s s⁻¹) (Eq.trans (congrArg (x * ·) (mul_inv_cancel s))
              (mul_one x)))),
       fun h =>
        have hx : y * s⁻¹ = x := Sum.inl.inj (Option.some.inj h)
        congrArg (fun z => some (Sum.inl z))
          (Eq.trans (congrArg (· * s) hx.symm)
            (Eq.trans (mul_assoc y s⁻¹ s) (Eq.trans (congrArg (y * ·) (inv_mul_cancel s))
              (mul_one y))))⟩
    | Sum.inl _, Sum.inr _ =>
      ⟨fun h => False.elim (Sum.inl_ne_inr (Option.some.inj h)),
       fun h => False.elim (Option.some_ne_none _ h.symm)⟩
    | Sum.inr _, Sum.inl _ =>
      ⟨fun h => False.elim (Option.some_ne_none _ h.symm),
       fun h => False.elim (Sum.inl_ne_inr (Option.some.inj h))⟩
    | Sum.inr _, Sum.inr _ =>
      ⟨fun h => False.elim (Option.some_ne_none _ h.symm),
       fun h => False.elim (Option.some_ne_none _ h.symm)⟩

/-- Two-point cross-bridge partial bijection `c` on `S + Bool` sending `inl 1 |-> inr false` and
`inl s0 |-> inr true` for `s0 != 1`, undefined everywhere else. -/
def simpleBridgeCross (S : Type) [Group S] [DecidableEq S] (s₀ : S) (hs₀ : s₀ ≠ 1) :
    PartBij (S ⊕ Bool) where
  toFun
    | Sum.inl x =>
      if x = 1 then some (Sum.inr false)
      else if x = s₀ then some (Sum.inr true)
      else none
    | Sum.inr _ => none
  invFun
    | Sum.inl _ => none
    | Sum.inr false => some (Sum.inl 1)
    | Sum.inr true => some (Sum.inl s₀)
  mem_iff u v :=
    match u, v with
    | Sum.inl x, Sum.inl _ =>
      ⟨fun h =>
        if hx1 : x = 1 then
          False.elim (Sum.inr_ne_inl (Option.some.inj (Eq.trans (if_pos hx1).symm h)))
        else if hxs : x = s₀ then
          False.elim (Sum.inr_ne_inl (Option.some.inj
            (Eq.trans (if_pos hxs).symm (Eq.trans (if_neg hx1).symm h))))
        else
          False.elim (Option.some_ne_none _
            (Eq.trans (if_neg hxs).symm (Eq.trans (if_neg hx1).symm h)).symm),
       fun h => False.elim (Option.some_ne_none _ h.symm)⟩
    | Sum.inl x, Sum.inr false =>
      ⟨fun h =>
        if hx1 : x = 1 then congrArg (fun z => some (Sum.inl z)) hx1.symm
        else if hxs : x = s₀ then
          False.elim (Bool.false_ne_true (Sum.inr.inj (Option.some.inj
            (Eq.trans (if_pos hxs).symm (Eq.trans (if_neg hx1).symm h)))).symm)
        else
          False.elim (Option.some_ne_none _
            (Eq.trans (if_neg hxs).symm (Eq.trans (if_neg hx1).symm h)).symm),
       fun h => if_pos (Sum.inl.inj (Option.some.inj h)).symm⟩
    | Sum.inl x, Sum.inr true =>
      ⟨fun h =>
        if hx1 : x = 1 then
          False.elim (Bool.false_ne_true (Sum.inr.inj (Option.some.inj
            (Eq.trans (if_pos hx1).symm h))))
        else if hxs : x = s₀ then congrArg (fun z => some (Sum.inl z)) hxs.symm
        else
          False.elim (Option.some_ne_none _
            (Eq.trans (if_neg hxs).symm (Eq.trans (if_neg hx1).symm h)).symm),
       fun h =>
        have hxs : x = s₀ := (Sum.inl.inj (Option.some.inj h)).symm
        have hx1 : x ≠ 1 := fun h1 => hs₀ (Eq.trans hxs.symm h1)
        Eq.trans (if_neg hx1) (if_pos hxs)⟩
    | Sum.inr _, Sum.inl _ =>
      ⟨fun h => False.elim (Option.some_ne_none _ h.symm),
       fun h => False.elim (Option.some_ne_none _ h.symm)⟩
    | Sum.inr _, Sum.inr false =>
      ⟨fun h => False.elim (Option.some_ne_none _ h.symm),
       fun h => False.elim (Sum.inl_ne_inr (Option.some.inj h))⟩
    | Sum.inr _, Sum.inr true =>
      ⟨fun h => False.elim (Option.some_ne_none _ h.symm),
       fun h => False.elim (Sum.inl_ne_inr (Option.some.inj h))⟩

/-- Generating set `{rho_s | s in S} union {c}` of the simple-group bridge inverse monoid
`SimpleBridgeMonoid S s0 hs0`. -/
def simpleBridgeGenSet (S : Type) [Group S] [DecidableEq S] (s₀ : S) (hs₀ : s₀ ≠ 1) :
    Set (PartBij (S ⊕ Bool)) :=
  Set.range (simpleBridgeRight S) ∪ {simpleBridgeCross S s₀ hs₀}

/-- The universal simple-group bridge inverse monoid `M(S, s0)` inside `PartBij (S + Bool)`,
generated by all right translations `simpleBridgeRight S s` (`s : S`) and the two-point bridge
`simpleBridgeCross S s0 hs0`. -/
def SimpleBridgeMonoid (S : Type) [Group S] [DecidableEq S] (s₀ : S) (hs₀ : s₀ ≠ 1) :
    InvSubmonoid (PartBij (S ⊕ Bool)) :=
  invClosure (simpleBridgeGenSet S s₀ hs₀)

/-- The separating witness `m* = c⁻¹ * rho_{s0} * c = (inr false |-> inr true)` in
`SimpleBridgeMonoid S s0 hs0`. -/
def simpleBridgeWitness (S : Type) [Group S] [DecidableEq S] (s₀ : S) (hs₀ : s₀ ≠ 1) :
    SimpleBridgeMonoid S s₀ hs₀ :=
  ⟨(simpleBridgeCross S s₀ hs₀)⁻¹ * simpleBridgeRight S s₀ * simpleBridgeCross S s₀ hs₀,
    InvClosureMem.mul
      (InvClosureMem.mul (InvClosureMem.of_inv (Or.inr rfl))
        (InvClosureMem.of (Or.inl ⟨s₀, rfl⟩)))
      (InvClosureMem.of (Or.inr rfl))⟩

private theorem mult_ofAdd_add {α : Type} [Add α] (a b : α) :
    Multiplicative.ofAdd a * Multiplicative.ofAdd b = Multiplicative.ofAdd (a + b) :=
  rfl

private theorem mult_ofAdd_inv {α : Type} [Neg α] (a : α) :
    (Multiplicative.ofAdd a)⁻¹ = Multiplicative.ofAdd (-a) :=
  rfl

private theorem finite_partBij (X : Type) [Finite X] : Finite (PartBij X) :=
  Finite.of_injective PartBij.toFun (fun _ _ h => partBij_ext_toFun h)

private theorem isGroupPV_trivial : IsGroupPseudovariety TrivialGroupPV where
  unit _ _ _ h := h
  iso e h := @Equiv.subsingleton _ _ e.symm.toEquiv h
  subgroup _ _ h := ⟨fun a b => Subtype.ext (@Subsingleton.elim _ h a.1 b.1)⟩
  quotient _ hf h := ⟨fun a b => by
    rcases hf a with ⟨x, rfl⟩; rcases hf b with ⟨y, rfl⟩
    exact congrArg _ (@Subsingleton.elim _ h x y)⟩
  prod h1 h2 := @instSubsingletonProd _ _ h1 h2

private theorem isGroupPV_all : IsGroupPseudovariety AllGroupPV where
  unit _ _ _ _ := trivial
  iso _ _ := trivial
  subgroup _ _ _ := trivial
  quotient _ _ _ := trivial
  prod _ _ := trivial

private theorem isGroupPV_solvable : IsGroupPseudovariety SolvableGroupPV where
  unit _ _ _ h :=
    Group.isSolvable_of_comm fun a b => @Subsingleton.elim _ h (a * b) (b * a)
  iso {G _} _ _ _ _ e h := by
    have _ : Group.IsSolvable G := h
    exact Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
  subgroup {G} _ _ K _ h := by
    have _ : Group.IsSolvable G := h
    exact (inferInstance : Group.IsSolvable K)
  quotient {G _} _ _ _ _ _ hf h := by
    have _ : Group.IsSolvable G := h
    exact Group.isSolvable_of_surjective hf
  prod {G H} _ _ _ _ h1 h2 := by
    have _ : Group.IsSolvable G := h1
    have _ : Group.IsSolvable H := h2
    exact (inferInstance : Group.IsSolvable (G × H))

private theorem bridgeRight_mul (S : Type) [Group S] (s₁ s₂ : S) :
    simpleBridgeRight S s₁ * simpleBridgeRight S s₂ = simpleBridgeRight S (s₁ * s₂) := by
  apply partBij_ext_toFun
  funext u
  cases u with
  | inl x => change some (Sum.inl (x * s₁ * s₂)) = some (Sum.inl (x * (s₁ * s₂))); rw [mul_assoc]
  | inr _ => rfl

private theorem bridgeRight_inv (S : Type) [Group S] (s : S) :
    (simpleBridgeRight S s)⁻¹ = simpleBridgeRight S s⁻¹ := by
  apply partBij_ext_toFun
  funext u
  cases u <;> rfl

private theorem bridgeWitness_toFun (S : Type) [Group S] [DecidableEq S] (s₀ : S) (hs₀ : s₀ ≠ 1)
    (hs₀_sq : s₀ * s₀ ≠ 1) (u : S ⊕ Bool) :
    (simpleBridgeWitness S s₀ hs₀).1.toFun u =
      match u with
      | Sum.inr false => some (Sum.inr true)
      | _ => none := by
  cases u with
  | inl _ => rfl
  | inr b =>
    cases b with
    | false =>
      change (simpleBridgeCross S s₀ hs₀).toFun (Sum.inl (1 * s₀)) = some (Sum.inr true)
      rw [one_mul]
      dsimp [simpleBridgeCross]
      rw [if_neg hs₀, if_pos rfl]
    | true =>
      change (simpleBridgeCross S s₀ hs₀).toFun (Sum.inl (s₀ * s₀)) = none
      dsimp [simpleBridgeCross]
      rw [if_neg hs₀_sq]
      have h2 : s₀ * s₀ ≠ s₀ := fun h => hs₀ (mul_left_cancel (h.trans (mul_one s₀).symm))
      rw [if_neg h2]

private theorem bridge_mem_kernel_of_not_mem {U : GroupPV} (hU : IsGroupPseudovariety U)
    (S : Type) [Group S] [DecidableEq S] [Fintype S] [IsSimpleGroup S]
    (s₀ : S) (hs₀ : s₀ ≠ 1) (hUS : ¬ U S) :
    simpleBridgeWitness S s₀ hs₀ ∈ vKernel U (SimpleBridgeMonoid S s₀ hs₀) := by
  intro G _ _ hG R hR
  let M : Type := SimpleBridgeMonoid S s₀ hs₀
  let ρ : S → M := fun s => ⟨simpleBridgeRight S s, InvClosureMem.of (Or.inl ⟨s, rfl⟩)⟩
  let c : M := ⟨simpleBridgeCross S s₀ hs₀, InvClosureMem.of (Or.inr rfl)⟩
  have hρ_mul : ∀ s₁ s₂ : S, ρ s₁ * ρ s₂ = ρ (s₁ * s₂) := fun s₁ s₂ =>
    Subtype.ext (bridgeRight_mul S s₁ s₂)
  have hρ_inv : ∀ s : S, (ρ s)⁻¹ = ρ s⁻¹ := fun s =>
    Subtype.ext (bridgeRight_inv S s)
  have he1 : ρ 1 ∈ idempotents M := by
    change ρ 1 * ρ 1 = ρ 1
    rw [hρ_mul, one_mul]
  let g : S → G := fun s => Classical.choose (hR (ρ s))
  have hg : ∀ s : S, (ρ s, g s) ∈ R := fun s => Classical.choose_spec (hR (ρ s))
  rcases hR c with ⟨gc, hgc⟩
  have hgci : (c⁻¹, gc⁻¹) ∈ R := rel_inv_mem R hR hgc
  let π : FreeGroup S →* S := FreeGroup.lift id
  have hπ_surj : Function.Surjective π := fun s => ⟨FreeGroup.of s, FreeGroup.lift_apply_of⟩
  let ψ : FreeGroup S →* G := FreeGroup.lift g
  have hword : ∀ w : FreeGroup S, (ρ (π w), ψ w) ∈ R := by
    intro w
    induction w using FreeGroup.induction_on with
    | C1 =>
      rw [map_one, map_one]
      exact idem_mem_rel R hR he1
    | of s =>
      simp only [π, ψ, FreeGroup.lift_apply_of, id_eq]
      exact hg s
    | inv_of s =>
      simp only [π, ψ, map_inv, FreeGroup.lift_apply_of, id_eq, ← hρ_inv]
      exact rel_inv_mem R hR (hg s)
    | mul w₁ w₂ ih₁ ih₂ =>
      rw [map_mul, map_mul, ← hρ_mul]
      exact R.mul_mem ih₁ ih₂
  let G₀ : Subgroup G := ψ.range
  let _ : Fintype G₀ := Fintype.ofFinite _
  have hG₀ : U G₀ := hU.subgroup G₀ hG
  let ψ₀ : FreeGroup S →* G₀ := ψ.rangeRestrict
  have hψ₀_surj : Function.Surjective ψ₀ := ψ.rangeRestrict_surjective
  let K : Subgroup G₀ := π.ker.map ψ₀
  have _ : K.Normal := Subgroup.Normal.map π.normal_ker ψ₀ hψ₀_surj
  let L : Subgroup (FreeGroup S) := K.comap ψ₀
  have _ : L.Normal := Subgroup.Normal.comap inferInstance ψ₀
  have hker_le : π.ker ≤ L := fun w hw => ⟨w, hw, rfl⟩
  let LS : Subgroup S := L.map π
  have hLSn : LS.Normal := Subgroup.Normal.map inferInstance π hπ_surj
  have hKtop : K = ⊤ := by
    rcases hLSn.eq_bot_or_eq_top with hbot | htop
    · exfalso
      have hLeq : L = π.ker := by
        apply le_antisymm _ hker_le
        intro w hw
        have hmem : π w ∈ LS := ⟨w, hw, rfl⟩
        rw [hbot, Subgroup.mem_bot] at hmem
        exact hmem
      let qmap : FreeGroup S →* G₀ ⧸ K := (QuotientGroup.mk' K).comp ψ₀
      have hq_surj : Function.Surjective qmap :=
        (QuotientGroup.mk'_surjective K).comp hψ₀_surj
      have hq_ker : qmap.ker = L := by
        ext w
        exact QuotientGroup.eq_one_iff (ψ₀ w)
      let _ : Fintype (G₀ ⧸ K) := Fintype.ofFinite _
      have hUQ : U (G₀ ⧸ K) := hU.quotient (QuotientGroup.mk' K)
        (QuotientGroup.mk'_surjective K) hG₀
      let eQS : G₀ ⧸ K ≃* S :=
        (QuotientGroup.quotientKerEquivOfSurjective qmap hq_surj).symm.trans
          ((QuotientGroup.quotientMulEquivOfEq (hq_ker.trans hLeq)).trans
            (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj))
      exact hUS (hU.iso eQS hUQ)
    · ext u
      refine ⟨fun _ => trivial, fun _ => ?_⟩
      rcases hψ₀_surj u with ⟨w, rfl⟩
      have hmem : π w ∈ LS := by rw [htop]; trivial
      rcases hmem with ⟨w', hw', hww'⟩
      have hdiff : w * w'⁻¹ ∈ π.ker := by
        change π (w * w'⁻¹) = 1
        rw [map_mul, map_inv, hww', mul_inv_cancel]
      have hwL : w ∈ L := by
        have := L.mul_mem (hker_le hdiff) hw'
        simpa [mul_assoc] using this
      exact hwL
  have hmemK : (ψ₀ (FreeGroup.of s₀))⁻¹ ∈ K := by rw [hKtop]; trivial
  rcases hmemK with ⟨w, hw_ker, hw_val⟩
  have hψw : ψ w = (g s₀)⁻¹ := by
    have h1 : (ψ₀ w).1 = ((ψ₀ (FreeGroup.of s₀))⁻¹).1 := congrArg Subtype.val hw_val
    change ψ w = (ψ (FreeGroup.of s₀))⁻¹ at h1
    simpa only [ψ, FreeGroup.lift_apply_of] using h1
  have he_inv : (ρ 1, (g s₀)⁻¹) ∈ R := by
    have hw := hword w
    have hπw : π w = 1 := hw_ker
    rwa [hπw, hψw] at hw
  have h1 : (c⁻¹ * ρ 1 * c, gc⁻¹ * (g s₀)⁻¹ * gc) ∈ R :=
    R.mul_mem (R.mul_mem hgci he_inv) hgc
  have h2 : (c⁻¹ * ρ s₀ * c, gc⁻¹ * g s₀ * gc) ∈ R :=
    R.mul_mem (R.mul_mem hgci (hg s₀)) hgc
  have h12 := R.mul_mem h1 h2
  have hg_cancel : (gc⁻¹ * (g s₀)⁻¹ * gc) * (gc⁻¹ * g s₀ * gc) = 1 := by group
  have hm_eq : (c⁻¹ * ρ 1 * c) * (c⁻¹ * ρ s₀ * c) = simpleBridgeWitness S s₀ hs₀ := by
    apply Subtype.ext
    apply partBij_ext_toFun
    funext u
    cases u with
    | inl _ => rfl
    | inr b =>
      cases b with
      | false =>
        change Option.bind ((simpleBridgeCross S s₀ hs₀).toFun (Sum.inl (1 * 1)))
          (c⁻¹ * ρ s₀ * c).1.toFun = (c⁻¹ * ρ s₀ * c).1.toFun (Sum.inr false)
        rw [one_mul]
        have hc1 : (simpleBridgeCross S s₀ hs₀).toFun (Sum.inl 1) = some (Sum.inr false) :=
          if_pos rfl
        rw [hc1]
        rfl
      | true =>
        change Option.bind ((simpleBridgeCross S s₀ hs₀).toFun (Sum.inl (s₀ * 1)))
          (c⁻¹ * ρ s₀ * c).1.toFun = (c⁻¹ * ρ s₀ * c).1.toFun (Sum.inr true)
        rw [mul_one]
        have hcs : (simpleBridgeCross S s₀ hs₀).toFun (Sum.inl s₀) = some (Sum.inr true) := by
          dsimp [simpleBridgeCross]
          rw [if_neg hs₀, if_pos rfl]
        rw [hcs]
        rfl
  change ((c⁻¹ * ρ 1 * c) * (c⁻¹ * ρ s₀ * c),
    (gc⁻¹ * (g s₀)⁻¹ * gc) * (gc⁻¹ * g s₀ * gc)) ∈ R at h12
  rwa [hg_cancel, hm_eq] at h12

private def bridgeGradeRel (S : Type) [Group S] [DecidableEq S] (s₀ : S) (hs₀ : s₀ ≠ 1)
    (q : ℕ) : Submonoid (SimpleBridgeMonoid S s₀ hs₀ × Multiplicative (ZMod q)) where
  carrier := {p |
    (∀ x y : S, p.1.1.toFun (Sum.inl x) = some (Sum.inl y) → p.2 = Multiplicative.ofAdd 0) ∧
    (∀ b₁ b₂ : Bool, p.1.1.toFun (Sum.inr b₁) = some (Sum.inr b₂) →
      p.2 = Multiplicative.ofAdd 0) ∧
    (∀ (x : S) (b : Bool), p.1.1.toFun (Sum.inl x) = some (Sum.inr b) →
      p.2 = Multiplicative.ofAdd 1) ∧
    (∀ (b : Bool) (x : S), p.1.1.toFun (Sum.inr b) = some (Sum.inl x) →
      p.2 = Multiplicative.ofAdd (-1))}
  one_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ h => False.elim (Sum.inl_ne_inr (Option.some.inj h)),
    fun _ _ h => False.elim (Sum.inr_ne_inl (Option.some.inj h))⟩
  mul_mem' := by
    rintro ⟨f₁, d₁⟩ ⟨f₂, d₂⟩ ⟨h1ll, h1rr, h1lr, h1rl⟩ ⟨h2ll, h2rr, h2lr, h2rl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x z h
      change Option.bind (f₁.1.toFun (Sum.inl x)) f₂.1.toFun = some (Sum.inl z) at h
      cases hm : f₁.1.toFun (Sum.inl x) with
      | none => rw [hm] at h; cases h
      | some v =>
        rw [hm] at h
        cases v with
        | inl y =>
          change d₁ * d₂ = _; rw [show d₁ = _ from h1ll x y hm,
            show d₂ = _ from h2ll y z h, mult_ofAdd_add, add_zero]
        | inr b =>
          change d₁ * d₂ = _; rw [show d₁ = _ from h1lr x b hm,
            show d₂ = _ from h2rl b z h, mult_ofAdd_add, add_neg_cancel]
    · intro b₁ b₂ h
      change Option.bind (f₁.1.toFun (Sum.inr b₁)) f₂.1.toFun = some (Sum.inr b₂) at h
      cases hm : f₁.1.toFun (Sum.inr b₁) with
      | none => rw [hm] at h; cases h
      | some v =>
        rw [hm] at h
        cases v with
        | inl y =>
          change d₁ * d₂ = _; rw [show d₁ = _ from h1rl b₁ y hm,
            show d₂ = _ from h2lr y b₂ h, mult_ofAdd_add, neg_add_cancel]
        | inr b =>
          change d₁ * d₂ = _; rw [show d₁ = _ from h1rr b₁ b hm,
            show d₂ = _ from h2rr b b₂ h, mult_ofAdd_add, add_zero]
    · intro x b₂ h
      change Option.bind (f₁.1.toFun (Sum.inl x)) f₂.1.toFun = some (Sum.inr b₂) at h
      cases hm : f₁.1.toFun (Sum.inl x) with
      | none => rw [hm] at h; cases h
      | some v =>
        rw [hm] at h
        cases v with
        | inl y =>
          change d₁ * d₂ = _; rw [show d₁ = _ from h1ll x y hm,
            show d₂ = _ from h2lr y b₂ h, mult_ofAdd_add, zero_add]
        | inr b =>
          change d₁ * d₂ = _; rw [show d₁ = _ from h1lr x b hm,
            show d₂ = _ from h2rr b b₂ h, mult_ofAdd_add, add_zero]
    · intro b₁ z h
      change Option.bind (f₁.1.toFun (Sum.inr b₁)) f₂.1.toFun = some (Sum.inl z) at h
      cases hm : f₁.1.toFun (Sum.inr b₁) with
      | none => rw [hm] at h; cases h
      | some v =>
        rw [hm] at h
        cases v with
        | inl y =>
          change d₁ * d₂ = _; rw [show d₁ = _ from h1rl b₁ y hm,
            show d₂ = _ from h2ll y z h, mult_ofAdd_add, add_zero]
        | inr b =>
          change d₁ * d₂ = _; rw [show d₁ = _ from h1rr b₁ b hm,
            show d₂ = _ from h2rl b z h, mult_ofAdd_add, zero_add]

private theorem bridgeGradeRel_total (S : Type) [Group S] [DecidableEq S] (s₀ : S) (hs₀ : s₀ ≠ 1)
    (q : ℕ) :
    IsRelMorphism (SimpleBridgeMonoid S s₀ hs₀) (Multiplicative (ZMod q))
      (bridgeGradeRel S s₀ hs₀ q) := by
  have hinv_mem : ∀ (f : SimpleBridgeMonoid S s₀ hs₀) (d : Multiplicative (ZMod q)),
      (f, d) ∈ bridgeGradeRel S s₀ hs₀ q → (f⁻¹, d⁻¹) ∈ bridgeGradeRel S s₀ hs₀ q := by
    rintro f d ⟨hll, hrr, hlr, hrl⟩
    refine ⟨fun x y h => ?_, fun b₁ b₂ h => ?_, fun x b h => ?_, fun b x h => ?_⟩
    · rw [show d = _ from hll y x ((f.1.mem_iff _ _).mpr h), mult_ofAdd_inv, neg_zero]
    · rw [show d = _ from hrr b₂ b₁ ((f.1.mem_iff _ _).mpr h), mult_ofAdd_inv, neg_zero]
    · rw [show d = _ from hrl b x ((f.1.mem_iff _ _).mpr h), mult_ofAdd_inv, neg_neg]
    · rw [show d = _ from hlr x b ((f.1.mem_iff _ _).mpr h), mult_ofAdd_inv]
  have hgen : ∀ (g : PartBij (S ⊕ Bool)) (hg : g ∈ simpleBridgeGenSet S s₀ hs₀),
      ∃ d : Multiplicative (ZMod q),
        ((⟨g, InvClosureMem.of hg⟩ : SimpleBridgeMonoid S s₀ hs₀), d) ∈
          bridgeGradeRel S s₀ hs₀ q := by
    intro g hg
    rcases hg with ⟨s, rfl⟩ | rfl
    · refine ⟨Multiplicative.ofAdd 0, fun _ _ _ => rfl, (fun _ _ h => by cases h),
        (fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩
    · refine ⟨Multiplicative.ofAdd 1, fun x y h => ?_, (fun _ _ h => by cases h),
        fun _ _ _ => rfl, (fun _ _ h => by cases h)⟩
      dsimp [simpleBridgeCross] at h
      split_ifs at h <;> cases h
  rintro ⟨f, hf⟩
  induction hf with
  | of hg => exact hgen _ hg
  | of_inv hg =>
    rcases hgen _ hg with ⟨d, hd⟩
    exact ⟨d⁻¹, hinv_mem _ d hd⟩
  | one => exact ⟨1, (bridgeGradeRel S s₀ hs₀ q).one_mem⟩
  | mul _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨d₁, hd₁⟩
    rcases ih₂ with ⟨d₂, hd₂⟩
    exact ⟨d₁ * d₂, (bridgeGradeRel S s₀ hs₀ q).mul_mem hd₁ hd₂⟩
  | inv _ ih =>
    rcases ih with ⟨d, hd⟩
    exact ⟨d⁻¹, hinv_mem _ d hd⟩

private def bridgePairInv {S : Type} [Group S] (s₀ : S) (g : PartBij (S ⊕ Bool)) : Prop :=
  (∀ x₁ x₂ : S, g.toFun (Sum.inl x₁) = some (Sum.inr false) →
    g.toFun (Sum.inl x₂) = some (Sum.inr true) → x₂ = s₀ * x₁) ∧
  (∀ x₁ x₂ : S, g.toFun (Sum.inr false) = some (Sum.inl x₁) →
    g.toFun (Sum.inr true) = some (Sum.inl x₂) → x₂ = s₀ * x₁) ∧
  (∀ x₁ x₂ y₁ y₂ : S, g.toFun (Sum.inl x₁) = some (Sum.inl y₁) →
    g.toFun (Sum.inl x₂) = some (Sum.inl y₂) → y₂ * y₁⁻¹ = x₂ * x₁⁻¹) ∧
  ¬ (g.toFun (Sum.inr false) = some (Sum.inr true) ∧
     g.toFun (Sum.inr true) = some (Sum.inr false))

private theorem bridge_no_swap (S : Type) [Group S] [DecidableEq S] (s₀ : S) (hs₀ : s₀ ≠ 1)
    (hs₀_sq : s₀ * s₀ ≠ 1) (f : SimpleBridgeMonoid S s₀ hs₀) :
    ¬ (f.1.toFun (Sum.inr false) = some (Sum.inr true) ∧
       f.1.toFun (Sum.inr true) = some (Sum.inr false)) := by
  suffices hinv : ∀ m : SimpleBridgeMonoid S s₀ hs₀, bridgePairInv s₀ m.1 from (hinv f).2.2.2
  have hinv_cl : ∀ g : PartBij (S ⊕ Bool), bridgePairInv s₀ g → bridgePairInv s₀ g⁻¹ := by
    rintro g ⟨hlr, hrl, hll, hns⟩
    exact ⟨fun x₁ x₂ h1 h2 => hrl x₁ x₂ ((g.mem_iff _ _).mpr h1) ((g.mem_iff _ _).mpr h2),
      fun x₁ x₂ h1 h2 => hlr x₁ x₂ ((g.mem_iff _ _).mpr h1) ((g.mem_iff _ _).mpr h2),
      fun x₁ x₂ y₁ y₂ h1 h2 =>
        (hll y₁ y₂ x₁ x₂ ((g.mem_iff _ _).mpr h1) ((g.mem_iff _ _).mpr h2)).symm,
      fun ⟨h1, h2⟩ => hns ⟨(g.mem_iff _ _).mpr h2, (g.mem_iff _ _).mpr h1⟩⟩
  have hgen : ∀ g ∈ simpleBridgeGenSet S s₀ hs₀, bridgePairInv s₀ g := by
    intro g hg
    rcases hg with ⟨s, rfl⟩ | rfl
    · refine ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
        fun x₁ x₂ y₁ y₂ h1 h2 => ?_, (fun ⟨h, _⟩ => by cases h)⟩
      have hy1 : x₁ * s = y₁ := Sum.inl.inj (Option.some.inj h1)
      have hy2 : x₂ * s = y₂ := Sum.inl.inj (Option.some.inj h2)
      subst hy1; subst hy2; group
    · refine ⟨fun x₁ x₂ h1 h2 => ?_, (fun _ _ h => by cases h),
        fun _ _ _ _ h => ?_, (fun ⟨h, _⟩ => by cases h)⟩
      · have hx1 : x₁ = 1 := (Sum.inl.inj (Option.some.inj
          (((simpleBridgeCross S s₀ hs₀).mem_iff _ _).mp h1))).symm
        have hx2 : x₂ = s₀ := (Sum.inl.inj (Option.some.inj
          (((simpleBridgeCross S s₀ hs₀).mem_iff _ _).mp h2))).symm
        rw [hx1, hx2, mul_one]
      · dsimp [simpleBridgeCross] at h; split_ifs at h <;> cases h
  have hno_mix_r : ∀ (m : SimpleBridgeMonoid S s₀ hs₀) (u₁ u₂ : Bool) (x : S) (v : Bool),
      m.1.toFun (Sum.inr u₁) = some (Sum.inl x) →
      m.1.toFun (Sum.inr u₂) = some (Sum.inr v) → False := by
    intro m u₁ u₂ x v h1 h2
    rcases bridgeGradeRel_total S s₀ hs₀ 2 m with ⟨d, hd⟩
    have heq := Multiplicative.ofAdd.injective ((hd.2.2.2 u₁ x h1).symm.trans (hd.2.1 u₂ v h2))
    exact one_ne_zero (neg_eq_zero.mp heq)
  have hno_mix_l : ∀ (m : SimpleBridgeMonoid S s₀ hs₀) (x₁ x₂ y : S) (v : Bool),
      m.1.toFun (Sum.inl x₁) = some (Sum.inl y) →
      m.1.toFun (Sum.inl x₂) = some (Sum.inr v) → False := by
    intro m x₁ x₂ y v h1 h2
    rcases bridgeGradeRel_total S s₀ hs₀ 2 m with ⟨d, hd⟩
    have heq := Multiplicative.ofAdd.injective ((hd.2.2.1 x₂ v h2).symm.trans (hd.1 x₁ y h1))
    exact one_ne_zero heq
  rintro ⟨g, hg⟩
  induction hg with
  | of h => exact hgen _ h
  | of_inv h => exact hinv_cl _ (hgen _ h)
  | one =>
    exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h),
      fun _ _ _ _ h1 h2 => by
        rw [Sum.inl.inj (Option.some.inj h1), Sum.inl.inj (Option.some.inj h2)],
      (fun ⟨h, _⟩ => by cases h)⟩
  | inv _ ih => exact hinv_cl _ ih
  | @mul g₁ g₂ hg₁ hg₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨hlr₁, hrl₁, hll₁, hns₁⟩
    rcases ih₂ with ⟨hlr₂, hrl₂, hll₂, hns₂⟩
    have hstep : ∀ {a₁ a₂ c₁ c₂ : S ⊕ Bool},
        (g₁ * g₂).toFun a₁ = some c₁ → (g₁ * g₂).toFun a₂ = some c₂ →
        ∃ b₁ b₂ : S ⊕ Bool, g₁.toFun a₁ = some b₁ ∧ g₂.toFun b₁ = some c₁ ∧
          g₁.toFun a₂ = some b₂ ∧ g₂.toFun b₂ = some c₂ := by
      intro a₁ a₂ c₁ c₂ h1 h2
      change Option.bind (g₁.toFun a₁) g₂.toFun = some c₁ at h1
      change Option.bind (g₁.toFun a₂) g₂.toFun = some c₂ at h2
      cases hb1 : g₁.toFun a₁ with
      | none => rw [hb1] at h1; cases h1
      | some b₁ =>
        cases hb2 : g₁.toFun a₂ with
        | none => rw [hb2] at h2; cases h2
        | some b₂ =>
          rw [hb1] at h1; rw [hb2] at h2
          exact ⟨b₁, b₂, rfl, h1, rfl, h2⟩
    refine ⟨fun x₁ x₂ h1 h2 => ?_, fun x₁ x₂ h1 h2 => ?_,
      fun x₁ x₂ z₁ z₂ h1 h2 => ?_, fun ⟨h1, h2⟩ => ?_⟩
    · rcases hstep h1 h2 with ⟨b₁, b₂, ha1, hc1, ha2, hc2⟩
      cases b₁ with
      | inl y₁ =>
        cases b₂ with
        | inr v₂ => exact False.elim (hno_mix_l ⟨g₁, hg₁⟩ x₁ x₂ y₁ v₂ ha1 ha2)
        | inl y₂ =>
          have hq := hll₁ x₁ x₂ y₁ y₂ ha1 ha2
          rw [hlr₂ y₁ y₂ hc1 hc2] at hq
          calc x₂ = (x₂ * x₁⁻¹) * x₁ := by group
            _ = (s₀ * y₁ * y₁⁻¹) * x₁ := by rw [← hq]
            _ = s₀ * x₁ := by group
      | inr v₁ =>
        cases b₂ with
        | inl y₂ => exact False.elim (hno_mix_l ⟨g₁, hg₁⟩ x₂ x₁ y₂ v₁ ha2 ha1)
        | inr v₂ =>
          cases v₁ <;> cases v₂
          · rw [hc1] at hc2; cases hc2
          · exact hlr₁ x₁ x₂ ha1 ha2
          · exact False.elim (hns₂ ⟨hc2, hc1⟩)
          · rw [hc1] at hc2; cases hc2
    · rcases hstep h1 h2 with ⟨b₁, b₂, ha1, hc1, ha2, hc2⟩
      cases b₁ with
      | inl y₁ =>
        cases b₂ with
        | inr v₂ => exact False.elim (hno_mix_r ⟨g₁, hg₁⟩ false true y₁ v₂ ha1 ha2)
        | inl y₂ =>
          have hq := hll₂ y₁ y₂ x₁ x₂ hc1 hc2
          rw [hrl₁ y₁ y₂ ha1 ha2] at hq
          calc x₂ = (x₂ * x₁⁻¹) * x₁ := by group
            _ = (s₀ * y₁ * y₁⁻¹) * x₁ := by rw [hq]
            _ = s₀ * x₁ := by group
      | inr v₁ =>
        cases b₂ with
        | inl y₂ => exact False.elim (hno_mix_r ⟨g₁, hg₁⟩ true false y₂ v₁ ha2 ha1)
        | inr v₂ =>
          cases v₁ <;> cases v₂
          · have hfls := ((g₁.mem_iff _ _).mp ha1).symm.trans ((g₁.mem_iff _ _).mp ha2)
            cases hfls
          · exact hrl₂ x₁ x₂ hc1 hc2
          · exact False.elim (hns₁ ⟨ha1, ha2⟩)
          · have hfls := ((g₁.mem_iff _ _).mp ha1).symm.trans ((g₁.mem_iff _ _).mp ha2)
            cases hfls
    · rcases hstep h1 h2 with ⟨b₁, b₂, ha1, hc1, ha2, hc2⟩
      cases b₁ with
      | inl y₁ =>
        cases b₂ with
        | inr v₂ => exact False.elim (hno_mix_l ⟨g₁, hg₁⟩ x₁ x₂ y₁ v₂ ha1 ha2)
        | inl y₂ => exact (hll₂ y₁ y₂ z₁ z₂ hc1 hc2).trans (hll₁ x₁ x₂ y₁ y₂ ha1 ha2)
      | inr v₁ =>
        cases b₂ with
        | inl y₂ => exact False.elim (hno_mix_l ⟨g₁, hg₁⟩ x₂ x₁ y₂ v₁ ha2 ha1)
        | inr v₂ =>
          cases v₁ <;> cases v₂
          · have hx : x₁ = x₂ := Sum.inl.inj (Option.some.inj
              (((g₁.mem_iff _ _).mp ha1).symm.trans ((g₁.mem_iff _ _).mp ha2)))
            subst hx
            have hz : z₁ = z₂ := Sum.inl.inj (Option.some.inj (hc1.symm.trans hc2))
            subst hz; rw [mul_inv_cancel, mul_inv_cancel]
          · rw [hlr₁ x₁ x₂ ha1 ha2, hrl₂ z₁ z₂ hc1 hc2]
            have h1g : s₀ * z₁ * z₁⁻¹ = s₀ := by group
            have h2g : s₀ * x₁ * x₁⁻¹ = s₀ := by group
            exact h1g.trans h2g.symm
          · rw [hlr₁ x₂ x₁ ha2 ha1, hrl₂ z₂ z₁ hc2 hc1]
            have h1g : z₂ * (s₀ * z₂)⁻¹ = s₀⁻¹ := by group
            have h2g : x₂ * (s₀ * x₂)⁻¹ = s₀⁻¹ := by group
            exact h1g.trans h2g.symm
          · have hx : x₁ = x₂ := Sum.inl.inj (Option.some.inj
              (((g₁.mem_iff _ _).mp ha1).symm.trans ((g₁.mem_iff _ _).mp ha2)))
            subst hx
            have hz : z₁ = z₂ := Sum.inl.inj (Option.some.inj (hc1.symm.trans hc2))
            subst hz; rw [mul_inv_cancel, mul_inv_cancel]
    · rcases hstep h1 h2 with ⟨b₁, b₂, ha1, hc1, ha2, hc2⟩
      cases b₁ with
      | inl y₁ =>
        cases b₂ with
        | inr v₂ => exact hno_mix_r ⟨g₁, hg₁⟩ false true y₁ v₂ ha1 ha2
        | inl y₂ =>
          have hy2 := hrl₁ y₁ y₂ ha1 ha2
          have hy1 := hlr₂ y₂ y₁ hc2 hc1
          have hsq : s₀ * s₀ * y₁ = 1 * y₁ := by rw [one_mul, mul_assoc, ← hy2, ← hy1]
          exact hs₀_sq (mul_right_cancel hsq)
      | inr v₁ =>
        cases b₂ with
        | inl y₂ => exact hno_mix_r ⟨g₁, hg₁⟩ true false y₂ v₁ ha2 ha1
        | inr v₂ =>
          cases v₁ <;> cases v₂
          · rw [hc1] at hc2; cases hc2
          · exact hns₂ ⟨hc1, hc2⟩
          · exact hns₁ ⟨ha1, ha2⟩
          · rw [hc1] at hc2; cases hc2

private theorem bridge_not_mem_iterated {V W : GroupPV}
    (hV : IsGroupPseudovariety V) (hW : IsGroupPseudovariety W)
    (hnV : ¬ IsTrivialPV V) (hnW : ¬ IsTrivialPV W)
    (S : Type) [Group S] [DecidableEq S] (s₀ : S) (hs₀ : s₀ ≠ 1) (hs₀_sq : s₀ * s₀ ≠ 1) :
    simpleBridgeWitness S s₀ hs₀ ∉ iteratedVKernel V W (SimpleBridgeMonoid S s₀ hs₀) := by
  rcases (pv_nontrivial_iff_prime hV).mp hnV with ⟨p, hp, hVp⟩
  rcases (pv_nontrivial_iff_prime hW).mp hnW with ⟨q, hq, hWq⟩
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : NeZero q := ⟨hq.ne_zero⟩
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : Fact q.Prime := ⟨hq⟩
  let _ : Fintype (Multiplicative (ZMod p)) := fintype_mult_zmod p
  let _ : Fintype (Multiplicative (ZMod q)) := fintype_mult_zmod q
  let M : Type := SimpleBridgeMonoid S s₀ hs₀
  have hno_cross : ∀ k : vKernelSubmonoid W M, ∀ (b : Bool) (x : S),
      k.1.1.toFun (Sum.inr b) ≠ some (Sum.inl x) := by
    intro k b x h
    have hk0 : (k.1, (1 : Multiplicative (ZMod q))) ∈ bridgeGradeRel S s₀ hs₀ q :=
      k.2 (Multiplicative (ZMod q)) hWq (bridgeGradeRel S s₀ hs₀ q)
        (bridgeGradeRel_total S s₀ hs₀ q)
    have heq := Multiplicative.ofAdd.injective (hk0.2.2.2 b x h)
    exact one_ne_zero (neg_eq_zero.mp heq.symm)
  let pot : Bool → ZMod p := fun b => if b then 1 else 0
  let Rp : Submonoid (vKernelSubmonoid W M × Multiplicative (ZMod p)) :=
    { carrier := {r | ∀ b₁ b₂ : Bool,
        r.1.1.1.toFun (Sum.inr b₁) = some (Sum.inr b₂) →
        r.2 = Multiplicative.ofAdd (pot b₂ - pot b₁)}
      one_mem' := fun b₁ b₂ h => by
        have hb : b₁ = b₂ := Sum.inr.inj (Option.some.inj h)
        subst hb; rw [sub_self]; rfl
      mul_mem' := fun {r₁ r₂} hr₁ hr₂ b₁ b₃ h => by
        change Option.bind (r₁.1.1.1.toFun (Sum.inr b₁)) r₂.1.1.1.toFun = some (Sum.inr b₃) at h
        cases hm : r₁.1.1.1.toFun (Sum.inr b₁) with
        | none => rw [hm] at h; cases h
        | some v =>
          rw [hm] at h
          cases v with
          | inl x => exact False.elim (hno_cross r₁.1 b₁ x hm)
          | inr b₂ =>
            change r₁.2 * r₂.2 = _; rw [show r₁.2 = _ from hr₁ b₁ b₂ hm,
              show r₂.2 = _ from hr₂ b₂ b₃ h, mult_ofAdd_add]
            congr 1; ring }
  have hRp : IsRelMorphism (vKernelSubmonoid W M) (Multiplicative (ZMod p)) Rp := by
    intro k
    by_cases hft : k.1.1.toFun (Sum.inr false) = some (Sum.inr true)
    · refine ⟨Multiplicative.ofAdd 1, fun b₁ b₂ hb => ?_⟩
      cases b₁ with
      | false =>
        rw [hft] at hb
        have : b₂ = true := (Sum.inr.inj (Option.some.inj hb)).symm
        subst this; simp [pot]
      | true =>
        cases b₂ with
        | false => exact False.elim (bridge_no_swap S s₀ hs₀ hs₀_sq k.1 ⟨hft, hb⟩)
        | true =>
          have hi1 := (k.1.1.mem_iff _ _).mp hft
          have hi2 := (k.1.1.mem_iff _ _).mp hb
          cases hi1.symm.trans hi2
    · by_cases htf : k.1.1.toFun (Sum.inr true) = some (Sum.inr false)
      · refine ⟨Multiplicative.ofAdd (-1), fun b₁ b₂ hb => ?_⟩
        cases b₁ with
        | true =>
          rw [htf] at hb
          have : b₂ = false := (Sum.inr.inj (Option.some.inj hb)).symm
          subst this; simp [pot]
        | false =>
          cases b₂ with
          | true => exact False.elim (hft hb)
          | false =>
            have hi1 := (k.1.1.mem_iff _ _).mp htf
            have hi2 := (k.1.1.mem_iff _ _).mp hb
            cases hi1.symm.trans hi2
      · refine ⟨Multiplicative.ofAdd 0, fun b₁ b₂ hb => ?_⟩
        cases b₁ <;> cases b₂
        · simp [pot]
        · exact False.elim (hft hb)
        · exact False.elim (htf hb)
        · simp [pot]
  rintro ⟨k, hkV, hkeq⟩
  have hk1 : (k, (1 : Multiplicative (ZMod p))) ∈ Rp :=
    hkV (Multiplicative (ZMod p)) hVp Rp hRp
  have hwt : k.1.1.toFun (Sum.inr false) = some (Sum.inr true) := by
    rw [hkeq, bridgeWitness_toFun S s₀ hs₀ hs₀_sq]
  have h01 : (0 : ZMod p) = 1 := by
    have h : (0 : ZMod p) = (1 : ZMod p) - 0 :=
      Multiplicative.ofAdd.injective (hk1 false true hwt)
    rwa [sub_zero] at h
  exact one_ne_zero h01.symm

private def altThreeCycle (n : ℕ) (hn : 5 ≤ n) : alternatingGroup (Fin n) :=
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  ⟨Equiv.swap i0 i1 * Equiv.swap i1 i2, by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega),
      Equiv.Perm.sign_swap (by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega)]
    rfl⟩

private theorem altThreeCycle_spec (n : ℕ) (hn : 5 ≤ n) :
    altThreeCycle n hn ≠ 1 ∧ altThreeCycle n hn * altThreeCycle n hn ≠ 1 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
  have ha0 : (altThreeCycle n hn).1 i0 = i1 := by
    change Equiv.swap i0 i1 (Equiv.swap i1 i2 i0) = i1
    rw [Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left]
  have ha1 : (altThreeCycle n hn).1 i1 = i2 := by
    change Equiv.swap i0 i1 (Equiv.swap i1 i2 i1) = i2
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have : (altThreeCycle n hn).1 i0 = i0 :=
      congrArg (fun g : alternatingGroup (Fin n) => g.1 i0) h
    exact h01 (this.symm.trans ha0)
  · have : (altThreeCycle n hn).1 ((altThreeCycle n hn).1 i0) = i0 :=
      congrArg (fun g : alternatingGroup (Fin n) => g.1 i0) h
    rw [ha0, ha1] at this
    exact h02 this.symm

private theorem altFive_not_solvable : ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by
  have hc : 5 ≤ Nat.card (Fin 5) := by simp
  have _ : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup hc
  intro hsol
  have _ : Group.IsSolvable (alternatingGroup (Fin 5)) := hsol
  have hcomm := IsSimpleGroup.comm_iff_isSolvable (G := alternatingGroup (Fin 5)).mpr hsol
  let s : alternatingGroup (Fin 5) := altThreeCycle 5 (le_refl 5)
  let t : alternatingGroup (Fin 5) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 3, by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap (by intro h; cases h),
        Equiv.Perm.sign_swap (by intro h; cases h)]
      rfl⟩
  have hst : (s * t).1 0 = 2 := by
    change Equiv.swap (0 : Fin 5) 1 (Equiv.swap 1 2
      (Equiv.swap 0 1 (Equiv.swap 1 3 0))) = 2
    have n01 : (0 : Fin 5) ≠ 1 := by intro h; cases h
    have n02 : (0 : Fin 5) ≠ 2 := by intro h; cases h
    have n03 : (0 : Fin 5) ≠ 3 := by intro h; cases h
    have n21 : (2 : Fin 5) ≠ 1 := by intro h; cases h
    rw [Equiv.swap_apply_of_ne_of_ne n01 n03, Equiv.swap_apply_left,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne n02.symm n21]
  have hts : (t * s).1 0 = 3 := by
    change Equiv.swap (0 : Fin 5) 1 (Equiv.swap 1 3
      (Equiv.swap 0 1 (Equiv.swap 1 2 0))) = 3
    have n01 : (0 : Fin 5) ≠ 1 := by intro h; cases h
    have n02 : (0 : Fin 5) ≠ 2 := by intro h; cases h
    have n03 : (0 : Fin 5) ≠ 3 := by intro h; cases h
    have n31 : (3 : Fin 5) ≠ 1 := by intro h; cases h
    rw [Equiv.swap_apply_of_ne_of_ne n01 n02, Equiv.swap_apply_left,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne n03.symm n31]
  have heq : (s * t).1 0 = (t * s).1 0 :=
    congrArg (fun g : alternatingGroup (Fin 5) => g.1 0) (hcomm s t)
  rw [hst, hts] at heq
  cases heq

/-- Universal simple-group bridge separation theorem:
(1) for every finite simple group `S` and element `s0 in S` with `s0 != 1` and `s0 * s0 != 1`, the
witness `m* = c⁻¹ * rho_{s0} * c = (inr false |-> inr true)` in the finite inverse monoid
`SimpleBridgeMonoid S s0 hs0` is non-idempotent and belongs to `vKernel U` for every group
pseudovariety `U` omitting `S`, yet falls outside `iteratedVKernel V W` for every pair of
nontrivial group pseudovarieties `V` and `W`;
(2) whenever `V` and `W` are nontrivial and both omit `S`,
`iteratedVKernel V W (SimpleBridgeMonoid S s0 hs0)` is strictly contained in
`vKernel (SemidirectGroupPV V W) (SimpleBridgeMonoid S s0 hs0)`;
(3) there exists a single finite inverse monoid `M` on `62` points (`A_5 + Bool`) that
simultaneously yields strict inclusion `K_V(K_W(M)) < K_{V * W}(M)` for every pair of nontrivial
group pseudovarieties `V` and `W` omitting `alternatingGroup (Fin 5)`, including all pairs of
nontrivial solvable, nilpotent, or abelian group pseudovarieties. -/
theorem simple_bridge_universal_separation :
    (∀ (S : Type) [Group S] [DecidableEq S] [Fintype S] [IsSimpleGroup S]
      (s₀ : S) (hs₀ : s₀ ≠ 1), s₀ * s₀ ≠ 1 →
      simpleBridgeWitness S s₀ hs₀ ∉ idempotents (SimpleBridgeMonoid S s₀ hs₀) ∧
      (∀ (U : GroupPV), IsGroupPseudovariety U → ¬ U S →
        simpleBridgeWitness S s₀ hs₀ ∈ vKernel U (SimpleBridgeMonoid S s₀ hs₀)) ∧
      (∀ (V W : GroupPV), IsGroupPseudovariety V → IsGroupPseudovariety W →
        ¬ IsTrivialPV V → ¬ IsTrivialPV W →
        simpleBridgeWitness S s₀ hs₀ ∉ iteratedVKernel V W (SimpleBridgeMonoid S s₀ hs₀)) ∧
      (∀ (V W : GroupPV), IsGroupPseudovariety V → IsGroupPseudovariety W →
        ¬ IsTrivialPV V → ¬ IsTrivialPV W → ¬ V S → ¬ W S →
        iteratedVKernel V W (SimpleBridgeMonoid S s₀ hs₀) ⊂
          vKernel (SemidirectGroupPV V W) (SimpleBridgeMonoid S s₀ hs₀))) ∧
    (∃ (M : Type) (_ : InverseMonoid M) (_ : Fintype M),
      ∀ (V W : GroupPV), IsGroupPseudovariety V → IsGroupPseudovariety W →
        ¬ IsTrivialPV V → ¬ IsTrivialPV W →
        (¬ V (alternatingGroup (Fin 5)) ∧ ¬ W (alternatingGroup (Fin 5)) ∨
          (∀ (G : Type) [Group G] [Fintype G], V G → SolvableGroupPV G) ∧
          (∀ (G : Type) [Group G] [Fintype G], W G → SolvableGroupPV G)) →
        iteratedVKernel V W M ⊂ vKernel (SemidirectGroupPV V W) M) := by
  refine ⟨fun S _ _ _ _ s₀ hs₀ hs₀_sq => ?_, ?_⟩
  · refine ⟨?_, fun U hU hUS => bridge_mem_kernel_of_not_mem hU S s₀ hs₀ hUS,
      fun V W hV hW hnV hnW => bridge_not_mem_iterated hV hW hnV hnW S s₀ hs₀ hs₀_sq,
      fun V W hV hW hnV hnW hVS hWS => ?_⟩
    · intro hid
      have hpid : (simpleBridgeWitness S s₀ hs₀).1 ∈ idempotents (PartBij (S ⊕ Bool)) :=
        congrArg Subtype.val hid
      have hft : (simpleBridgeWitness S s₀ hs₀).1.toFun (Sum.inr false) = some (Sum.inr true) :=
        bridgeWitness_toFun S s₀ hs₀ hs₀_sq (Sum.inr false)
      have := (partBij_idem_iff _).mp hpid _ _ hft
      cases this
    · refine Set.ssubset_iff_subset_ne.mpr
        ⟨(iterated_subset_semidirect hV hW _).1, fun heq => ?_⟩
      have hnVW : ¬ SemidirectGroupPV V W S := fun h =>
        ((nonabelian_simple_mem_semidirect hV hW S).mp h).elim hVS hWS
      have hmem := bridge_mem_kernel_of_not_mem (isGroupPV_semidirect V W) S s₀ hs₀ hnVW
      rw [← heq] at hmem
      exact bridge_not_mem_iterated hV hW hnV hnW S s₀ hs₀ hs₀_sq hmem
  · let _ : DecidableEq (alternatingGroup (Fin 5)) := Classical.decEq _
    have hc5 : 5 ≤ Nat.card (Fin 5) := by simp
    have _ : IsSimpleGroup (alternatingGroup (Fin 5)) := alternatingGroup.isSimpleGroup hc5
    let s₀ : alternatingGroup (Fin 5) := altThreeCycle 5 (le_refl 5)
    rcases altThreeCycle_spec 5 (le_refl 5) with ⟨hs₀, hs₀_sq⟩
    let M : Type := SimpleBridgeMonoid (alternatingGroup (Fin 5)) s₀ hs₀
    have _ : Finite (PartBij (alternatingGroup (Fin 5) ⊕ Bool)) := finite_partBij _
    let _ : Fintype M := Fintype.ofFinite M
    refine ⟨M, inferInstance, inferInstance, fun V W hV hW hnV hnW hcond => ?_⟩
    have hav : ¬ V (alternatingGroup (Fin 5)) ∧ ¬ W (alternatingGroup (Fin 5)) := by
      rcases hcond with h | ⟨hVs, hWs⟩
      · exact h
      · exact ⟨fun h => altFive_not_solvable (hVs _ h),
          fun h => altFive_not_solvable (hWs _ h)⟩
    refine Set.ssubset_iff_subset_ne.mpr
      ⟨(iterated_subset_semidirect hV hW M).1, fun heq => ?_⟩
    have hnVW : ¬ SemidirectGroupPV V W (alternatingGroup (Fin 5)) := fun h =>
      ((nonabelian_simple_mem_semidirect hV hW _).mp h).elim hav.1 hav.2
    have hmem := bridge_mem_kernel_of_not_mem (isGroupPV_semidirect V W) _ s₀ hs₀ hnVW
    rw [← heq] at hmem
    exact bridge_not_mem_iterated hV hW hnV hnW _ s₀ hs₀ hs₀_sq hmem

private theorem vKernel_eq_of_iff {U₁ U₂ : GroupPV}
    (h : ∀ (G : Type) [Group G] [Fintype G], U₁ G ↔ U₂ G)
    (M : Type) [Monoid M] : vKernel U₁ M = vKernel U₂ M := by
  ext m
  exact ⟨fun hm G _ _ hG R hR => hm G ((h G).mpr hG) R hR,
    fun hm G _ _ hG R hR => hm G ((h G).mp hG) R hR⟩

private abbrev invMonoid_vKernelSub (W : GroupPV) (M : Type) [InverseMonoid M] :
    InverseMonoid (vKernelSubmonoid W M) where
  inv x := ⟨x.1⁻¹, vKernel_inv_mem W x.2⟩
  mul_inv_self_mul x := Subtype.ext (InverseMonoid.mul_inv_self_mul x.1)
  inv_mul_self_inv x := Subtype.ext (InverseMonoid.inv_mul_self_inv x.1)
  inv_unique x y hxy hyx := Subtype.ext
    (InverseMonoid.inv_unique x.1 y.1 (congrArg Subtype.val hxy) (congrArg Subtype.val hyx))

private theorem four_corners_equality {V W : GroupPV}
    (hV : IsGroupPseudovariety V) (hW : IsGroupPseudovariety W)
    (hcorner : IsTrivialPV V ∨ IsTrivialPV W ∨ IsAllGroupPV V ∨ IsAllGroupPV W)
    (M : Type) [InverseMonoid M] [Finite M] :
    iteratedVKernel V W M = vKernel (SemidirectGroupPV V W) M := by
  rcases hcorner with htV | htW | haV | haW
  · rw [vKernel_eq_of_iff (semidirect_trivial_left hV hW htV) M]
    unfold iteratedVKernel
    rw [vKernel_trivial htV (vKernelSubmonoid W M), Set.image_univ]
    ext m; constructor
    · rintro ⟨x, rfl⟩; exact x.2
    · intro hm; exact ⟨⟨m, hm⟩, rfl⟩
  · rw [vKernel_eq_of_iff (semidirect_trivial_right hV hW htW) M]
    have huniv : vKernel W M = Set.univ := vKernel_trivial htW M
    let e : vKernelSubmonoid W M ≃* M :=
      { toFun := Subtype.val
        invFun := fun m => ⟨m, show m ∈ vKernel W M by rw [huniv]; trivial⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl }
    ext m
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (vKernel_congr_equiv V e x).mpr hx
    · intro hm; exact ⟨e.symm m, (vKernel_congr_equiv V e (e.symm m)).mp hm, rfl⟩
  · have haVW : IsAllGroupPV (SemidirectGroupPV V W) :=
      (semidirect_all_iff hV hW).mpr (Or.inl haV)
    rw [vKernel_eq_of_iff (U₂ := AllGroupPV)
      (fun G _ _ => ⟨fun _ => trivial, fun _ => haVW G⟩) M,
      vKernel_allGroup_eq_idem M]
    let instInv : InverseMonoid (vKernelSubmonoid W M) := invMonoid_vKernelSub W M
    have heqV : vKernel V (vKernelSubmonoid W M) = idempotents (vKernelSubmonoid W M) := by
      have h1 := vKernel_eq_of_iff (U₁ := V) (U₂ := AllGroupPV)
        (fun G _ _ => ⟨fun _ => trivial, fun _ => haV G⟩) (vKernelSubmonoid W M)
      exact h1.trans (@vKernel_allGroup_eq_idem (vKernelSubmonoid W M) instInv inferInstance)
    unfold iteratedVKernel
    rw [heqV]
    ext m
    constructor
    · rintro ⟨x, hx, rfl⟩; exact congrArg Subtype.val hx
    · intro hm; exact ⟨⟨m, idem_subset_vKernel W M hm⟩, Subtype.ext hm, rfl⟩
  · have haVW : IsAllGroupPV (SemidirectGroupPV V W) :=
      (semidirect_all_iff hV hW).mpr (Or.inr haW)
    rw [vKernel_eq_of_iff (U₂ := AllGroupPV)
      (fun G _ _ => ⟨fun _ => trivial, fun _ => haVW G⟩) M,
      vKernel_allGroup_eq_idem M]
    have hKW : vKernel W M = idempotents M :=
      (vKernel_eq_of_iff (U₂ := AllGroupPV)
        (fun G _ _ => ⟨fun _ => trivial, fun _ => haW G⟩) M).trans
        (vKernel_allGroup_eq_idem M)
    ext m
    constructor
    · rintro ⟨x, _, rfl⟩
      have hx : x.1 ∈ vKernel W M := x.2
      rwa [hKW] at hx
    · intro hm
      have hxW : m ∈ vKernel W M := by rw [hKW]; exact hm
      have hxid : (⟨m, hxW⟩ : vKernelSubmonoid W M) ∈ idempotents (vKernelSubmonoid W M) :=
        Subtype.ext hm
      exact ⟨⟨m, hxW⟩, idem_subset_vKernel V _ hxid, rfl⟩

/-- Exact classification of all pairs `(V, W)` of pseudovarieties of finite groups for which the
iterated kernel `K_V(K_W(M))` coincides with `K_{V * W}(M)` across all finite inverse monoids
`M`: equality holds for every finite inverse monoid `M` if and only if `V` is trivial, `W` is
trivial, `V` consists of all finite groups, or `W` consists of all finite groups. -/
theorem mathoverflow_202245 :
    ∀ (V W : GroupPV), IsGroupPseudovariety V → IsGroupPseudovariety W →
      ((∀ (M : Type) [InverseMonoid M] [Fintype M],
        iteratedVKernel V W M = vKernel (SemidirectGroupPV V W) M) ↔
      ((∀ (G : Type) [Group G] [Fintype G], V G ↔ Subsingleton G) ∨
        (∀ (G : Type) [Group G] [Fintype G], W G ↔ Subsingleton G) ∨
        (∀ (G : Type) [Group G] [Fintype G], V G) ∨
        (∀ (G : Type) [Group G] [Fintype G], W G))) := by
  intro V W hV hW
  constructor
  · intro hall
    by_contra hnor
    have hnV : ¬ IsTrivialPV V := fun h => hnor (Or.inl h)
    have hnW : ¬ IsTrivialPV W := fun h => hnor (Or.inr (Or.inl h))
    have haV : ¬ IsAllGroupPV V := fun h => hnor (Or.inr (Or.inr (Or.inl h)))
    have haW : ¬ IsAllGroupPV W := fun h => hnor (Or.inr (Or.inr (Or.inr h)))
    rcases not_allGroup_avoids_alt hV hW haV haW with ⟨n, hn5, hVA, hWA⟩
    let S : Type := alternatingGroup (Fin n)
    let _ : DecidableEq S := Classical.decEq S
    have hcard : 5 ≤ Nat.card (Fin n) := by simpa [Nat.card_fin] using hn5
    have _ : IsSimpleGroup S := alternatingGroup.isSimpleGroup hcard
    let s₀ : S := altThreeCycle n hn5
    rcases altThreeCycle_spec n hn5 with ⟨hs₀, hs₀_sq⟩
    let M : Type := SimpleBridgeMonoid S s₀ hs₀
    have _ : Finite (PartBij (S ⊕ Bool)) := finite_partBij _
    let _ : Fintype M := Fintype.ofFinite M
    have hnVW : ¬ SemidirectGroupPV V W S := fun h =>
      ((nonabelian_simple_mem_semidirect hV hW S).mp h).elim hVA hWA
    have hmem : simpleBridgeWitness S s₀ hs₀ ∈ vKernel (SemidirectGroupPV V W) M :=
      bridge_mem_kernel_of_not_mem (isGroupPV_semidirect V W) S s₀ hs₀ hnVW
    rw [← hall M] at hmem
    exact bridge_not_mem_iterated hV hW hnV hnW S s₀ hs₀ hs₀_sq hmem
  · intro hcorner M _ _
    exact four_corners_equality hV hW hcorner M

end Mathoverflow202245

/-- Complete proof of the four-corner classification of iterated group kernels
`K_V(K_W(M)) = K_{V * W}(M)` across all finite inverse monoids (MathOverflow 202245). -/
theorem OMA.solution : type_of% @OMA.S_mo_202245.main := by
  intro V W hV hW
  have hV' : Mathoverflow202245.IsGroupPseudovariety V :=
    ⟨hV.unit, hV.iso, hV.subgroup, hV.quotient, hV.prod⟩
  have hW' : Mathoverflow202245.IsGroupPseudovariety W :=
    ⟨hW.unit, hW.iso, hW.subgroup, hW.quotient, hW.prod⟩
  have hsd : ∀ (G : Type) [Group G] [Fintype G],
      OMA.S_mo_202245.SemidirectGroupPV V W G ↔ Mathoverflow202245.SemidirectGroupPV V W G :=
    fun G _ _ =>
      ⟨fun h U hU hcl => h U ⟨hU.unit, hU.iso, hU.subgroup, hU.quotient, hU.prod⟩ hcl,
       fun h U hU hcl => h U ⟨hU.unit, hU.iso, hU.subgroup, hU.quotient, hU.prod⟩ hcl⟩
  have hker : ∀ (M : Type) [Monoid M],
      OMA.S_mo_202245.vKernel (OMA.S_mo_202245.SemidirectGroupPV V W) M =
        Mathoverflow202245.vKernel (Mathoverflow202245.SemidirectGroupPV V W) M :=
    fun M _ => Set.ext fun m =>
      ⟨fun hm G _ _ hG => hm G ((hsd G).mpr hG), fun hm G _ _ hG => hm G ((hsd G).mp hG)⟩
  rw [← Mathoverflow202245.mathoverflow_202245 V W hV' hW']
  exact
    ⟨fun h M im _ => by
      let _ : OMA.S_mo_202245.InverseMonoid M :=
        { toMonoid := im.toMonoid, toInv := im.toInv,
          mul_inv_self_mul := im.mul_inv_self_mul, inv_mul_self_inv := im.inv_mul_self_inv,
          inv_unique := im.inv_unique }
      exact (hker M) ▸ h M,
     fun h M im _ => by
      let _ : Mathoverflow202245.InverseMonoid M :=
        { toMonoid := im.toMonoid, toInv := im.toInv,
          mul_inv_self_mul := im.mul_inv_self_mul, inv_mul_self_inv := im.inv_mul_self_inv,
          inv_unique := im.inv_unique }
      exact (hker M).symm ▸ h M⟩
