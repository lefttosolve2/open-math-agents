import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# MathOverflow Question 50236: Bounded Derived Models for DG-Modules with Bounded Cohomology

Source: https://mathoverflow.net/questions/50236
Title: For which dg-algebras is a dg-module with bounded cohomology quasi-isomorphic to a bounded
dg-module
Author: Hanno (asked December 23, 2010), with grading and commutativity conventions clarified in
comments by Tom Goodwillie and Hanno.

Let `S` be a commutative regular local Noetherian ring and let `A` be a bounded, degreewise
`S`-free, graded-commutative cohomological differential graded `S`-algebra (`d_A : A^n → A^{n+1}`).
The question asks whether every bounded-above differential graded `A`-module `M` with bounded
cohomology is isomorphic in the derived category `D(A)` (connected by a finite zigzag of
quasi-isomorphisms) to a bounded differential graded `A`-module `N`.
-/

namespace OMA.S_mo_50236

universe u

/-- Degree transport along an equality `m = n` in a `ℤ`-graded family `P`. -/
def castPart {P : ℤ → Type u} {m n : ℤ} (h : m = n) (x : P m) : P n :=
  Eq.rec (motive := fun k _ => P k) x h

/-- `S`-linear degree transport along `m = n` in a `ℤ`-graded family of `S`-modules. -/
def castLinear (S : Type u) [CommRing S] (P : ℤ → Type u) [∀ n, AddCommGroup (P n)]
    [∀ n, Module S (P n)] {m n : ℤ} (h : m = n) : P m →ₗ[S] P n :=
  Eq.rec (motive := fun k _ => P m →ₗ[S] P k) LinearMap.id h

/-- Koszul sign `(-1)^i ∈ ℤ` attached to a cohomological degree `i : ℤ`. -/
def koszulSign (i : ℤ) : ℤ :=
  (-1 : ℤ) ^ i.natAbs

/-- A cohomological differential graded `S`-algebra `A = ⨁_{n ∈ ℤ} A^n` with degree-`+1`
differential `d n : A^n →ₗ[S] A^{n+1}` satisfying `d² = 0`, `d(1) = 0`, unital associativity,
and the graded Leibniz rule `d(a b) = d(a) b + (-1)^{|a|} a d(b)`. -/
structure DGAlgebra (S : Type u) [CommRing S] : Type (u + 1) where
  /-- Degree-`n` homogeneous component `A^n`. -/
  part : ℤ → Type u
  /-- Additive commutative group structure on `A^n`. -/
  instAddCommGroup : ∀ n : ℤ, AddCommGroup (part n)
  /-- `S`-module structure on `A^n`. -/
  instModule : ∀ n : ℤ, Module S (part n)
  /-- Cohomological differential `d^n : A^n →ₗ[S] A^{n+1}`. -/
  d : ∀ n : ℤ, part n →ₗ[S] part (n + 1)
  /-- Cochain condition `d^{n+1} ∘ d^n = 0`. -/
  d_sq : ∀ (n : ℤ) (a : part n), d (n + 1) (d n a) = 0
  /-- Multiplicative identity `1 ∈ A^0`. -/
  one : part 0
  /-- The identity element is a degree-`0` cocycle. -/
  d_one : d 0 one = 0
  /-- `S`-bilinear graded multiplication `A^i × A^j → A^{i+j}`. -/
  mul : ∀ {i j : ℤ}, part i →ₗ[S] part j →ₗ[S] part (i + j)
  /-- Left unit law `1 · a = a`. -/
  one_mul : ∀ {n : ℤ} (a : part n), castPart (zero_add n) (mul one a) = a
  /-- Right unit law `a · 1 = a`. -/
  mul_one : ∀ {n : ℤ} (a : part n), castPart (add_zero n) (mul a one) = a
  /-- Graded associativity `(a · b) · c = a · (b · c)`. -/
  mul_assoc : ∀ {i j k : ℤ} (a : part i) (b : part j) (c : part k),
    castPart (add_assoc i j k) (mul (mul a b) c) = mul a (mul b c)
  /-- Graded Leibniz rule `d(a · b) = d(a) · b + (-1)^{|a|} a · d(b)`. -/
  leibniz : ∀ {i j : ℤ} (a : part i) (b : part j),
    d (i + j) (mul a b) =
      castPart (add_right_comm i 1 j) (mul (d i a) b) +
        koszulSign i • castPart (add_assoc i j 1).symm (mul a (d j b))

/-- Additive commutative group instance on the degree-`n` component `A.part n`. -/
instance instAddCommGroupDGAlgPart {S : Type u} [CommRing S] (A : DGAlgebra S) (n : ℤ) :
    AddCommGroup (A.part n) :=
  A.instAddCommGroup n

/-- `S`-module instance on the degree-`n` component `A.part n`. -/
instance instModuleDGAlgPart {S : Type u} [CommRing S] (A : DGAlgebra S) (n : ℤ) :
    Module S (A.part n) :=
  A.instModule n

/-- Strict graded-commutativity of a cohomological dg-`S`-algebra `A`: `b · a = (-1)^{|a||b|} a · b`
for all homogeneous `a, b`, and `a · a = 0` for every homogeneous element `a` of odd degree. -/
def DGAlgebra.IsGradedCommutative {S : Type u} [CommRing S] (A : DGAlgebra S) : Prop :=
  (∀ {i j : ℤ} (a : A.part i) (b : A.part j),
    A.mul b a = ((-1 : ℤ) ^ (i.natAbs * j.natAbs)) • castPart (add_comm i j) (A.mul a b)) ∧
  (∀ {i : ℤ}, Odd i → ∀ a : A.part i, A.mul a a = 0)

/-- A dg-`S`-algebra `A` is supported in the degree interval `[lo, hi]`. -/
def DGAlgebra.SupportedIn {S : Type u} [CommRing S] (A : DGAlgebra S) (lo hi : ℤ) : Prop :=
  ∀ n : ℤ, (n < lo ∨ hi < n) → Subsingleton (A.part n)

/-- A dg-`S`-algebra `A` is bounded if `A^n = 0` outside some finite interval `[lo, hi]`. -/
def DGAlgebra.IsBounded {S : Type u} [CommRing S] (A : DGAlgebra S) : Prop :=
  ∃ lo hi : ℤ, A.SupportedIn lo hi

/-- A dg-`S`-algebra `A` is degreewise `S`-free if `A^n` is a free `S`-module for every `n : ℤ`. -/
def DGAlgebra.IsDegreewiseFree {S : Type u} [CommRing S] (A : DGAlgebra S) : Prop :=
  ∀ n : ℤ, Module.Free S (A.part n)

/-- A left cohomological differential graded module `M = ⨁_{n ∈ ℤ} M^n` over `A : DGAlgebra S`,
with degree-`+1` differential `d n : M^n →ₗ[S] M^{n+1}` satisfying `d² = 0`, unital and
associative graded `A`-action, and `d(a · m) = d_A(a) · m + (-1)^{|a|} a · d(m)`. -/
structure DGModule {S : Type u} [CommRing S] (A : DGAlgebra S) : Type (u + 1) where
  /-- Degree-`n` homogeneous component `M^n`. -/
  part : ℤ → Type u
  /-- Additive commutative group structure on `M^n`. -/
  instAddCommGroup : ∀ n : ℤ, AddCommGroup (part n)
  /-- `S`-module structure on `M^n`. -/
  instModule : ∀ n : ℤ, Module S (part n)
  /-- Cohomological differential `d^n : M^n →ₗ[S] M^{n+1}`. -/
  d : ∀ n : ℤ, part n →ₗ[S] part (n + 1)
  /-- Cochain condition `d^{n+1} ∘ d^n = 0`. -/
  d_sq : ∀ (n : ℤ) (m : part n), d (n + 1) (d n m) = 0
  /-- `S`-bilinear graded action `A^i × M^j → M^{i+j}`. -/
  act : ∀ {i j : ℤ}, A.part i →ₗ[S] part j →ₗ[S] part (i + j)
  /-- Unitality `1 · m = m`. -/
  one_act : ∀ {n : ℤ} (m : part n), castPart (zero_add n) (act A.one m) = m
  /-- Associativity `(a · b) · m = a · (b · m)`. -/
  mul_act : ∀ {i j k : ℤ} (a : A.part i) (b : A.part j) (m : part k),
    act (A.mul a b) m = castPart (add_assoc i j k).symm (act a (act b m))
  /-- Graded Leibniz rule `d(a · m) = d_A(a) · m + (-1)^{|a|} a · d(m)`. -/
  leibniz : ∀ {i j : ℤ} (a : A.part i) (m : part j),
    d (i + j) (act a m) =
      castPart (add_right_comm i 1 j) (act (A.d i a) m) +
        koszulSign i • castPart (add_assoc i j 1).symm (act a (d j m))

/-- Additive commutative group instance on the degree-`n` component `M.part n`. -/
instance instAddCommGroupDGModPart {S : Type u} [CommRing S] {A : DGAlgebra S}
    (M : DGModule A) (n : ℤ) : AddCommGroup (M.part n) :=
  M.instAddCommGroup n

/-- `S`-module instance on the degree-`n` component `M.part n`. -/
instance instModuleDGModPart {S : Type u} [CommRing S] {A : DGAlgebra S}
    (M : DGModule A) (n : ℤ) : Module S (M.part n) :=
  M.instModule n

/-- Degree-`n` cocycle submodule `Z^n(M) = ker(d^n : M^n → M^{n+1})`. -/
def DGModule.cocycles {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) (n : ℤ) :
    Submodule S (M.part n) :=
  LinearMap.ker (M.d n)

/-- Degree-`n` coboundary map `M^{n-1} →ₗ[S] M^n` obtained from `d^{n-1}` via `(n - 1) + 1 = n`. -/
def DGModule.prevDiff {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) (n : ℤ) :
    M.part (n - 1) →ₗ[S] M.part n :=
  (castLinear S M.part (sub_add_cancel n 1)).comp (M.d (n - 1))

/-- Degree-`n` coboundary submodule `B^n(M) = im(d^{n-1} : M^{n-1} → M^n)`. -/
def DGModule.coboundaries {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) (n : ℤ) :
    Submodule S (M.part n) :=
  LinearMap.range (M.prevDiff n)

/-- Degree-`n` cohomology `S`-module `H^n(M) = Z^n(M) / B^n(M)`. -/
def DGModule.cohomology {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) (n : ℤ) :
    Type u :=
  M.cocycles n ⧸ (M.coboundaries n).comap (M.cocycles n).subtype

/-- Additive commutative group instance on `H^n(M)`. -/
instance instAddCommGroupCohomology {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A)
    (n : ℤ) : AddCommGroup (M.cohomology n) :=
  Submodule.Quotient.addCommGroup _

/-- `S`-module instance on `H^n(M)`. -/
instance instModuleCohomology {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A)
    (n : ℤ) : Module S (M.cohomology n) :=
  Submodule.Quotient.module _

/-- A dg-`A`-module `M` is supported in the degree interval `[lo, hi]`. -/
def DGModule.SupportedIn {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A)
    (lo hi : ℤ) : Prop :=
  ∀ n : ℤ, (n < lo ∨ hi < n) → Subsingleton (M.part n)

/-- A dg-`A`-module `M` is bounded above if `M^n = 0` for all `n > hi` for some `hi : ℤ`. -/
def DGModule.IsBoundedAbove {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) : Prop :=
  ∃ hi : ℤ, ∀ n : ℤ, hi < n → Subsingleton (M.part n)

/-- A dg-`A`-module `M` is bounded if `M^n = 0` outside some finite interval `[lo, hi]`. -/
def DGModule.IsBounded {S : Type u} [CommRing S] {A : DGAlgebra S} (M : DGModule A) : Prop :=
  ∃ lo hi : ℤ, M.SupportedIn lo hi

/-- A dg-`A`-module `M` has bounded cohomology if `H^n(M) = 0` outside some `[lo, hi]`. -/
def DGModule.HasBoundedCohomology {S : Type u} [CommRing S] {A : DGAlgebra S}
    (M : DGModule A) : Prop :=
  ∃ lo hi : ℤ, ∀ n : ℤ, (n < lo ∨ hi < n) → Subsingleton (M.cohomology n)

/-- A (degree-`0`, strict) morphism `φ : M → N` of left dg-`A`-modules: a family of `S`-linear
maps `φ^n : M^n →ₗ[S] N^n` commuting with differentials and with the graded `A`-action. -/
structure DGHom {S : Type u} [CommRing S] {A : DGAlgebra S} (M N : DGModule A) : Type u where
  /-- Degree-`n` component `φ^n : M^n →ₗ[S] N^n`. -/
  f : ∀ n : ℤ, M.part n →ₗ[S] N.part n
  /-- Compatibility with differentials `φ^{n+1}(d_M m) = d_N(φ^n m)`. -/
  comm_d : ∀ (n : ℤ) (m : M.part n), f (n + 1) (M.d n m) = N.d n (f n m)
  /-- Graded `A`-linearity `φ^{i+j}(a · m) = a · φ^j(m)`. -/
  comm_act : ∀ {i j : ℤ} (a : A.part i) (m : M.part j), f (i + j) (M.act a m) = N.act a (f j m)

/-- Restriction of a dg-`A`-module morphism `φ : M → N` to cocycles `Z^n(M) →ₗ[S] Z^n(N)`. -/
def DGHom.cocycleMap {S : Type u} [CommRing S] {A : DGAlgebra S} {M N : DGModule A}
    (φ : DGHom M N) (n : ℤ) : M.cocycles n →ₗ[S] N.cocycles n :=
  LinearMap.codRestrict (N.cocycles n) ((φ.f n).comp (M.cocycles n).subtype) fun z =>
    LinearMap.mem_ker.mpr ((φ.comm_d n z.1).symm.trans
      ((congrArg (φ.f (n + 1)) (LinearMap.mem_ker.mp z.2)).trans (map_zero (φ.f (n + 1)))))

/-- Induced `S`-linear map `H^n(φ) : H^n(M) →ₗ[S] H^n(N)` on degree-`n` cohomology. -/
def DGHom.cohomologyMap {S : Type u} [CommRing S] {A : DGAlgebra S} {M N : DGModule A}
    (φ : DGHom M N) (n : ℤ) : M.cohomology n →ₗ[S] N.cohomology n :=
  Submodule.mapQ ((M.coboundaries n).comap (M.cocycles n).subtype)
    ((N.coboundaries n).comap (N.cocycles n).subtype) (φ.cocycleMap n)
    (fun _ hz => Exists.elim hz fun w hw => ⟨φ.f (n - 1) w,
      (Eq.rec (motive := fun k hk =>
          φ.f k (castLinear S M.part hk (M.d (n - 1) w)) =
            castLinear S N.part hk (N.d (n - 1) (φ.f (n - 1) w)))
        (φ.comm_d (n - 1) w) (sub_add_cancel n 1)).symm.trans (congrArg (φ.f n) hw)⟩)

/-- A morphism `φ : M → N` of dg-`A`-modules is a quasi-isomorphism if `H^n(φ)` is bijective for
every `n : ℤ`. -/
def DGHom.IsQuasiIso {S : Type u} [CommRing S] {A : DGAlgebra S} {M N : DGModule A}
    (φ : DGHom M N) : Prop :=
  ∀ n : ℤ, Function.Bijective (φ.cohomologyMap n)

/-- Isomorphism of dg-`A`-modules in the derived category `D(A)`: existence of a finite zigzag of
quasi-isomorphisms connecting `M` and `N`. -/
def DerivedIso {S : Type u} [CommRing S] {A : DGAlgebra S} (M N : DGModule A) : Prop :=
  Relation.EqvGen (fun X Y : DGModule A => ∃ φ : DGHom X Y, φ.IsQuasiIso) M N

/-- MathOverflow Question 50236 (posed by Hanno, with cohomological grading and commutativity
clarified with Tom Goodwillie): for every commutative regular local Noetherian base ring `S`, every
bounded, degreewise `S`-free, graded-commutative cohomological dg-`S`-algebra `A`, and every
bounded-above left dg-`A`-module `M` with bounded cohomology, is `M` isomorphic in the derived
category `D(A)` to a bounded left dg-`A`-module `N`. -/
theorem main :
    ∀ (S : Type) [CommRing S] [IsRegularLocalRing S] (A : DGAlgebra S),
      A.IsBounded → A.IsDegreewiseFree → A.IsGradedCommutative →
      ∀ M : DGModule A, M.IsBoundedAbove → M.HasBoundedCohomology →
        ∃ N : DGModule A, N.IsBounded ∧ DerivedIso M N := by
  sorry

end OMA.S_mo_50236
