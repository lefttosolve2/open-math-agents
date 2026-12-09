import Mathlib

/-!
# Model structures on noncommutative non-negatively graded DGAs (Case 2)

Source: https://mathoverflow.net/questions/186098

Over a field `k`, consider the category of non-negatively graded (not necessarily
graded-commutative) unital differential graded `k`-algebras (`d : A^n → A^{n+1}`,
`d ∘ d = 0`, graded Leibniz rule), with weak equivalences the quasi-isomorphisms.

Case 2 of MathOverflow 186098 asks for a Quillen model structure whose fibrations
are the Beggs–Brzeziński noncommutative fibration maps `ι : B → A` (Acta Math.
195(2), 2005, Def. 4.1) characterized by the canonical multiplication map
`ι(B^p) ⊗ (A^{n-p} / F^1 A^{n-p}) → F^p A^n / F^{p+1} A^n` being an isomorphism,
where `F^p A^n = ∑_{r=p}^n ι(B^r) · A^{n-r}` is the decreasing filtration induced
by `ι` (which equals `ι(B^p) · A^{n-p}` whenever `B` is generated in degrees 0
and 1). We formalize the existence question over an arbitrary field `k` for both
the `ι(B^0)`-balanced tensor product (Beggs–Brzeziński, where bijectivity of the
induced map on `(ι(B^p) ⊗_k (A^{n-p}/F^1 A^{n-p})) / balancedSub` is equivalently
surjectivity with kernel equal to `balancedSub`) and the `k`-tensor product, in
both polarities (as fibrations or, contravariantly, as cofibrations), with or
without requiring `ι` to be injective.
-/

namespace OMA.S_mo_186098

open CategoryTheory

/-- A non-negatively graded (not necessarily graded-commutative) unital
differential graded algebra over a field `k`. -/
structure DGA (k : Type) [Field k] : Type 1 where
  /-- Underlying `k`-algebra carrier. -/
  carrier : Type
  /-- Associative unital ring structure. -/
  ring : Ring carrier
  /-- `k`-algebra structure. -/
  algebra : Algebra k carrier
  /-- Homogeneous components `A^n` for `n : ℕ`. -/
  grade : ℕ → Submodule k carrier
  /-- Direct-sum grading compatible with multiplication and unit. -/
  gradedAlgebra : GradedAlgebra grade
  /-- Cohomological differential `d : A →ₗ[k] A` of degree `+1`. -/
  d : carrier →ₗ[k] carrier
  /-- `d` maps `A^n` into `A^{n+1}`. -/
  d_mapsTo : ∀ n : ℕ, ∀ x ∈ grade n, d x ∈ grade (n + 1)
  /-- `d ∘ d = 0`. -/
  d_sq : ∀ x : carrier, d (d x) = 0
  /-- Graded Leibniz rule `d(x * y) = d(x) * y + (-1)^n x * d(y)` for `x ∈ A^n`. -/
  d_mul : ∀ (n : ℕ), ∀ x ∈ grade n, ∀ y : carrier,
    d (x * y) = d x * y + ((-1 : k) ^ n) • (x * d y)

instance instDGARing {k : Type} [Field k] (A : DGA k) : Ring A.carrier := A.ring

instance instDGAAlgebra {k : Type} [Field k] (A : DGA k) : Algebra k A.carrier := A.algebra

instance instDGAGradedAlgebra {k : Type} [Field k] (A : DGA k) : GradedAlgebra A.grade :=
  A.gradedAlgebra

/-- A morphism of non-negatively graded DGAs over `k`. -/
structure DGAHom {k : Type} [Field k] (B A : DGA k) where
  /-- Underlying unital `k`-algebra homomorphism. -/
  toAlgHom : B.carrier →ₐ[k] A.carrier
  /-- Preservation of homogeneous degrees. -/
  map_grade : ∀ (n : ℕ), ∀ x ∈ B.grade n, toAlgHom x ∈ A.grade n
  /-- Compatibility with the differential. -/
  map_d : ∀ x : B.carrier, toAlgHom (B.d x) = A.d (toAlgHom x)

/-- Identity morphism of DGAs. -/
def DGAHom.id {k : Type} [Field k] (A : DGA k) : DGAHom A A :=
  { toAlgHom := AlgHom.id k A.carrier
    map_grade := fun _ _ hx => hx
    map_d := fun _ => rfl }

/-- Composition of DGA morphisms. -/
def DGAHom.comp {k : Type} [Field k] {A B C : DGA k}
    (g : DGAHom B C) (f : DGAHom A B) : DGAHom A C :=
  { toAlgHom := g.toAlgHom.comp f.toAlgHom
    map_grade := fun n x hx => g.map_grade n (f.toAlgHom x) (f.map_grade n x hx)
    map_d := fun x => Eq.trans (congrArg g.toAlgHom (f.map_d x)) (g.map_d (f.toAlgHom x)) }

/-- Category structure on `DGA k`. -/
instance dgaCategory (k : Type) [Field k] : Category.{0, 1} (DGA k) :=
  let extEq : ∀ {B A : DGA k} {f g : DGAHom B A}, f.toAlgHom = g.toAlgHom → f = g :=
    fun {_ _ f g} h =>
      match f, g, h with
      | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl
  { Hom := fun B A => DGAHom B A
    id := fun A => DGAHom.id A
    comp := fun f g => DGAHom.comp g f
    id_comp := fun _ => extEq (AlgHom.comp_id _)
    comp_id := fun _ => extEq (AlgHom.id_comp _)
    assoc := fun _ _ _ => extEq (AlgHom.comp_assoc _ _ _) }

/-- Cocycles `Z^n(A) = A^n ∩ ker(d)` as a submodule of `A`. -/
abbrev cocycle {k : Type} [Field k] (A : DGA k) (n : ℕ) : Submodule k A.carrier :=
  A.grade n ⊓ LinearMap.ker A.d

/-- Coboundaries `B^n(A) = d(A^{n-1})` (with `B^0(A) = 0`) as a submodule of `A`. -/
abbrev coboundary {k : Type} [Field k] (A : DGA k) : (n : ℕ) → Submodule k A.carrier
  | 0 => ⊥
  | m + 1 => (A.grade m).map A.d

/-- Cohomology `H^n(A) = Z^n(A) / B^n(A)`. -/
abbrev cohomology {k : Type} [Field k] (A : DGA k) (n : ℕ) : Type :=
  (cocycle A n) ⧸ (coboundary A n).comap (cocycle A n).subtype

/-- Cocycle map induced by a DGA morphism `f : B → A`. -/
def cocycleMap {k : Type} [Field k] {B A : DGA k} (f : DGAHom B A) (n : ℕ) :
    cocycle B n →ₗ[k] cocycle A n :=
  LinearMap.codRestrict (cocycle A n) (f.toAlgHom.toLinearMap.comp (cocycle B n).subtype)
    (fun x =>
      ⟨f.map_grade n x.1 x.2.1,
        LinearMap.mem_ker.mpr
          (Eq.trans
            (f.map_d x.1).symm
            (Eq.trans (congrArg f.toAlgHom (LinearMap.mem_ker.mp x.2.2)) (map_zero f.toAlgHom)))⟩)

/-- Cohomology map `H^n(f) : H^n(B) →ₗ[k] H^n(A)` induced by a DGA morphism. -/
def cohomologyMap {k : Type} [Field k] {B A : DGA k} (f : DGAHom B A) :
    (n : ℕ) → cohomology B n →ₗ[k] cohomology A n
  | 0 =>
    Submodule.mapQ
      ((coboundary B 0).comap (cocycle B 0).subtype)
      ((coboundary A 0).comap (cocycle A 0).subtype)
      (cocycleMap f 0)
      (fun _ hx =>
        Submodule.mem_comap.mpr
          ((Submodule.mem_bot k).mpr
            (Eq.trans (congrArg f.toAlgHom ((Submodule.mem_bot k).mp (Submodule.mem_comap.mp hx)))
              (map_zero f.toAlgHom))))
  | m + 1 =>
    Submodule.mapQ
      ((coboundary B (m + 1)).comap (cocycle B (m + 1)).subtype)
      ((coboundary A (m + 1)).comap (cocycle A (m + 1)).subtype)
      (cocycleMap f (m + 1))
      (fun _ hx =>
        match Submodule.mem_comap.mp hx with
        | ⟨y, hy, hdy⟩ =>
          Submodule.mem_comap.mpr
            ⟨f.toAlgHom y, f.map_grade m y hy,
              Eq.trans (f.map_d y).symm (congrArg f.toAlgHom hdy)⟩)

/-- A DGA morphism is a quasi-isomorphism if it induces bijections on all cohomology groups. -/
def IsQuasiIso {k : Type} [Field k] {B A : DGA k} (f : DGAHom B A) : Prop :=
  ∀ n : ℕ, Function.Bijective (cohomologyMap f n)

/-- The decreasing Beggs–Brzeziński filtration `F^p A^n = ∑_{r=p}^n f(B^r) · A^{n-r}`. -/
abbrev filtSub {k : Type} [Field k] {B A : DGA k} (f : DGAHom B A) (p n : ℕ) :
    Submodule k A.carrier :=
  Submodule.span k
    {x : A.carrier |
      ∃ r : ℕ, p ≤ r ∧ r ≤ n ∧ ∃ b ∈ B.grade r, ∃ a ∈ A.grade (n - r), x = f.toAlgHom b * a}

/-- The image `f(B^p) ⊆ A`. -/
abbrev imgGrade {k : Type} [Field k] {B A : DGA k} (f : DGAHom B A) (p : ℕ) :
    Submodule k A.carrier :=
  (B.grade p).map f.toAlgHom.toLinearMap

/-- The vertical/fibre-form quotient `A^q / F^1 A^q`. -/
abbrev fiberForm {k : Type} [Field k] {B A : DGA k} (f : DGAHom B A) (q : ℕ) : Type :=
  (A.grade q) ⧸ (filtSub f 1 q).comap (A.grade q).subtype

/-- The associated graded piece `F^p A^n / F^{p+1} A^n`. -/
abbrev grFilt {k : Type} [Field k] {B A : DGA k} (f : DGAHom B A) (p n : ℕ) : Type :=
  (filtSub f p n) ⧸ (filtSub f (p + 1) n).comap (filtSub f p n).subtype

/-- Raw bilinear multiplication `f(B^p) × A^{n-p} → F^p A^n`. -/
def bbRawMul {k : Type} [Field k] {B A : DGA k} (f : DGAHom B A) (p n : ℕ) (hp : p ≤ n) :
    imgGrade f p →ₗ[k] A.grade (n - p) →ₗ[k] filtSub f p n :=
  LinearMap.mk₂ k
    (fun β ξ =>
      ⟨β.1 * ξ.1,
        match β.2 with
        | ⟨b, hb, hfb⟩ =>
          Submodule.subset_span
            ⟨p, le_refl p, hp, b, hb, ξ.1, ξ.2, congrArg (· * ξ.1) hfb.symm⟩⟩)
    (fun β₁ β₂ ξ => Subtype.ext (add_mul β₁.1 β₂.1 ξ.1))
    (fun c β ξ => Subtype.ext (smul_mul_assoc c β.1 ξ.1))
    (fun β ξ₁ ξ₂ => Subtype.ext (mul_add β.1 ξ₁.1 ξ₂.1))
    (fun c β ξ => Subtype.ext (mul_smul_comm c β.1 ξ.1))

/-- Raw bilinear multiplication `f(B^p) × A^{n-p} → F^p A^n / F^{p+1} A^n`. -/
def bbRawBilin {k : Type} [Field k] {B A : DGA k} (f : DGAHom B A) (p n : ℕ) (hp : p ≤ n) :
    imgGrade f p →ₗ[k] A.grade (n - p) →ₗ[k] grFilt f p n :=
  LinearMap.compr₂ (bbRawMul f p n hp)
    (Submodule.mkQ ((filtSub f (p + 1) n).comap (filtSub f p n).subtype))

/-- Bilinear map `f(B^p) × (A^{n-p} / F^1 A^{n-p}) → F^p A^n / F^{p+1} A^n`. -/
def bbBilin {k : Type} [Field k] {B A : DGA k} (f : DGAHom B A) (p n : ℕ) (hp : p ≤ n) :
    imgGrade f p →ₗ[k] fiberForm f (n - p) →ₗ[k] grFilt f p n :=
  { toFun := fun β =>
      Submodule.liftQ
        ((filtSub f 1 (n - p)).comap (A.grade (n - p)).subtype)
        (bbRawBilin f p n hp β)
        (fun _ hξ =>
          LinearMap.mem_ker.mpr
            ((Submodule.Quotient.mk_eq_zero _).mpr
              (Submodule.mem_comap.mpr
                (match β.2 with
                | ⟨b, hb, hfb⟩ =>
                  Submodule.span_induction
                    (p := fun x _ => β.1 * x ∈ filtSub f (p + 1) n)
                    (fun _ hx =>
                      match Set.mem_ofPred.mp hx with
                      | ⟨r, hr1, hrn, b', hb', a', ha', hxeq⟩ =>
                        Submodule.subset_span
                          (⟨p + r,
                            Nat.add_le_add_left hr1 p,
                            (Nat.le_sub_iff_add_le' hp).mp hrn,
                            b * b',
                            SetLike.GradedMul.mul_mem hb hb',
                            a',
                            (Nat.sub_sub n p r).symm ▸ ha',
                            Eq.trans (congrArg (β.1 * ·) hxeq)
                              (Eq.trans (congrArg (· * (f.toAlgHom b' * a')) hfb.symm)
                                (Eq.trans (mul_assoc (f.toAlgHom b) (f.toAlgHom b') a').symm
                                  (congrArg (· * a') (map_mul f.toAlgHom b b').symm)))⟩ :
                            ∃ s : ℕ, p + 1 ≤ s ∧ s ≤ n ∧
                              ∃ b'' ∈ B.grade s, ∃ a'' ∈ A.grade (n - s),
                                β.1 * _ = f.toAlgHom b'' * a''))
                    ((mul_zero β.1).symm ▸ Submodule.zero_mem _)
                    (fun x y _ _ hx hy => (mul_add β.1 x y).symm ▸ Submodule.add_mem _ hx hy)
                    (fun c x _ hx => (mul_smul_comm c β.1 x).symm ▸ Submodule.smul_mem _ c hx)
                    (Submodule.mem_comap.mp hξ)))))
    map_add' := fun β₁ β₂ =>
      LinearMap.ext (fun q =>
        Quotient.inductionOn' q (fun ξ =>
          congrArg (fun g : A.grade (n - p) →ₗ[k] grFilt f p n => g ξ)
            ((bbRawBilin f p n hp).map_add β₁ β₂)))
    map_smul' := fun c β =>
      LinearMap.ext (fun q =>
        Quotient.inductionOn' q (fun ξ =>
          congrArg (fun g : A.grade (n - p) →ₗ[k] grFilt f p n => g ξ)
            ((bbRawBilin f p n hp).map_smul c β))) }

/-- The `k`-tensor Beggs–Brzeziński map
`f(B^p) ⊗_k (A^{n-p} / F^1 A^{n-p}) → F^p A^n / F^{p+1} A^n`. -/
def bbMapOverField {k : Type} [Field k] {B A : DGA k} (f : DGAHom B A) (p n : ℕ) (hp : p ≤ n) :
    TensorProduct k (imgGrade f p) (fiberForm f (n - p)) →ₗ[k] grFilt f p n :=
  TensorProduct.lift (bbBilin f p n hp)

/-- The `f(B^0)`-balancing submodule inside `f(B^p) ⊗_k (A^q / F^1 A^q)`. -/
abbrev balancedSub {k : Type} [Field k] {B A : DGA k} (f : DGAHom B A) (p q : ℕ) :
    Submodule k (TensorProduct k (imgGrade f p) (fiberForm f q)) :=
  Submodule.span k
    {t : TensorProduct k (imgGrade f p) (fiberForm f q) |
      ∃ (β : imgGrade f p) (b₀ : B.grade 0) (ξ : A.grade q),
        let βr : imgGrade f p :=
          ⟨β.1 * f.toAlgHom b₀.1,
            match β.2 with
            | ⟨b, hb, hfb⟩ =>
              ⟨b * b₀.1,
                Eq.ndrec (motive := fun m => b * b₀.1 ∈ B.grade m)
                  (SetLike.GradedMul.mul_mem hb b₀.2) (Nat.add_zero p),
                Eq.trans (map_mul f.toAlgHom b b₀.1) (congrArg (· * f.toAlgHom b₀.1) hfb)⟩⟩
        let ξl : A.grade q :=
          ⟨f.toAlgHom b₀.1 * ξ.1,
            Eq.ndrec (motive := fun m => f.toAlgHom b₀.1 * ξ.1 ∈ A.grade m)
              (SetLike.GradedMul.mul_mem (f.map_grade 0 b₀.1 b₀.2) ξ.2) (Nat.zero_add q)⟩
        t = TensorProduct.tmul k βr (Submodule.Quotient.mk ξ) -
              TensorProduct.tmul k β (Submodule.Quotient.mk ξl)}

/-- Which base ring the tensor product in Case 2 is taken over. -/
inductive TensorRing
  | overImageB0
  | overField

/-- Beggs–Brzeziński Case 2 condition for a DGA morphism `f : B → A`.
For `.overImageB0`, the induced map out of the `f(B^0)`-balanced tensor product
`(f(B^p) ⊗_k (A^{n-p} / F^1 A^{n-p})) / balancedSub` is bijective iff `bbMapOverField`
is surjective with kernel equal to `balancedSub`. -/
def IsBBFibration {k : Type} [Field k] (tr : TensorRing) {B A : DGA k} (f : DGAHom B A) : Prop :=
  match tr with
  | .overImageB0 =>
    ∀ (n p : ℕ) (hp : p ≤ n),
      Function.Surjective (bbMapOverField f p n hp) ∧
        LinearMap.ker (bbMapOverField f p n hp) = balancedSub f p (n - p)
  | .overField =>
    ∀ (n p : ℕ) (hp : p ≤ n), Function.Bijective (bbMapOverField f p n hp)

/-- Quasi-isomorphisms as a `MorphismProperty` on `DGA k`. -/
def quasiIsoProperty (k : Type) [Field k] : MorphismProperty (DGA k) :=
  fun _ _ f => IsQuasiIso f

/-- Beggs–Brzeziński Case 2 maps as a `MorphismProperty` on `DGA k`. -/
def bbProperty (tr : TensorRing) (k : Type) [Field k] : MorphismProperty (DGA k) :=
  fun _ _ f => IsBBFibration tr f

/-- Injective Beggs–Brzeziński Case 2 maps as a `MorphismProperty` on `DGA k`. -/
def injBBProperty (tr : TensorRing) (k : Type) [Field k] : MorphismProperty (DGA k) :=
  fun _ _ f => Function.Injective f.toAlgHom ∧ IsBBFibration tr f

/-- Existence of a Quillen model structure on `DGA k` with weak equivalences equal
to quasi-isomorphisms and fibrations equal to `F`. -/
def HasModelStructureWithFibrations (k : Type) [Field k] (F : MorphismProperty (DGA k)) : Prop :=
  ∃ _ : HomotopicalAlgebra.ModelCategory (DGA k),
    HomotopicalAlgebra.weakEquivalences (DGA k) = quasiIsoProperty k ∧
    HomotopicalAlgebra.fibrations (DGA k) = F

/-- Existence of a Quillen model structure on `DGA k` with weak equivalences equal
to quasi-isomorphisms and cofibrations equal to `C`. -/
def HasModelStructureWithCofibrations (k : Type) [Field k] (C : MorphismProperty (DGA k)) : Prop :=
  ∃ _ : HomotopicalAlgebra.ModelCategory (DGA k),
    HomotopicalAlgebra.weakEquivalences (DGA k) = quasiIsoProperty k ∧
    HomotopicalAlgebra.cofibrations (DGA k) = C

/-- Does there exist a field `k` and a Quillen model structure on non-negatively
graded (not necessarily graded-commutative) DGAs over `k` with weak equivalences
the quasi-isomorphisms and Case 2 Beggs–Brzeziński maps (over `ι(B^0)` or `k`,
with or without injectivity) as fibrations or cofibrations? -/
theorem main :
    ∃ (k : Type) (_ : Field k) (tr : TensorRing),
      HasModelStructureWithFibrations k (bbProperty tr k) ∨
      HasModelStructureWithFibrations k (injBBProperty tr k) ∨
      HasModelStructureWithCofibrations k (bbProperty tr k) ∨
      HasModelStructureWithCofibrations k (injBBProperty tr k) := by
  sorry

end OMA.S_mo_186098
