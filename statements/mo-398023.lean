import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
import Mathlib.Algebra.Homology.TotalComplex
import Mathlib.CategoryTheory.Abelian.RightDerived

/-!
# Edge morphisms on the Grothendieck spectral sequence when one functor is exact

Source: https://mathoverflow.net/questions/398023

Let `A`, `B`, `C` be abelian categories such that `A` and `B` have enough injectives, and let
`G : A ⥤ B` and `F : B ⥤ C` be left exact additive functors such that `G` sends injective objects
of `A` to `F`-acyclic objects of `B` (the hypotheses of the Grothendieck spectral sequence).

Given an object `X : A`, an injective resolution `I` of `X`, and a Cartan-Eilenberg injective
resolution `CE` of `G(I)`, the double complex `F(CE.J)` has total complex `Tot(F(CE.J))`,
augmentation `Φ_n : R^n(F ∘ G)(X) ⟶ H^n(Tot(F(CE.J)))` (an isomorphism by `F`-acyclicity of
`G(I^q)`), and Grothendieck spectral sequence edge morphisms
- `eL p : R^p F ∘ G ⟶ R^p(F ∘ G)` (from the `q = 0` horizontal-cycles inclusion into `Tot`),
- `eR q : R^q(F ∘ G) ⟶ F ∘ R^q G` (from the `p = 0` projection out of `Tot`).

MathOverflow question 398023 asks:
1. When `F` is exact, does the right edge morphism `eR q` equal the canonical injective-resolution
   isomorphism `R^q(F ∘ G) ≅ F ∘ R^q G`?
2. When `G` is exact, how does the natural comparison morphism `c p : R^p(F ∘ G) ⟶ R^p F ∘ G`
   constructed from injective resolutions relate to the left edge morphism `eL p` — specifically,
   are they two-sided inverses?

We state existence of Cartan-Eilenberg resolutions, existence and uniqueness of the natural edge
morphisms `eL` and `eR` characterized by the Grothendieck double-complex equations, and affirmative
answers to both questions: when `F` is exact, `eR q` equals the canonical isomorphism; when `G` is
exact, the injective-resolution comparison morphism `c p` exists uniquely as a natural
transformation and is the two-sided inverse of `eL p`.
-/

namespace OMA.S_mo_398023

open CategoryTheory Category Limits Preadditive

universe v u

/-- `TensorSigns` on `ComplexShape.up ℕ` (dual to Mathlib's `ComplexShape.down ℕ`), equipping
first-quadrant cochain bicomplexes with `TotalComplexShape (up ℕ) (up ℕ) (up ℕ)`. -/
instance tensorSignsUpNat : (ComplexShape.up ℕ).TensorSigns where
  ε' := MonoidHom.mk' (fun (i : ℕ) => (-1 : ℤˣ) ^ i) (pow_add (-1 : ℤˣ))
  rel_add p q r (hpq : p + 1 = q) := Eq.trans (Nat.add_right_comm p r 1) (congrArg (· + r) hpq)
  add_rel p q r (hpq : p + 1 = q) := Eq.trans (Nat.add_assoc r p 1) (congrArg (r + ·) hpq)
  ε'_succ p q (hpq : p + 1 = q) :=
    Eq.trans (congrArg (fun k : ℕ => (-1 : ℤˣ) ^ k) hpq.symm)
      (Eq.trans (pow_succ (-1 : ℤˣ) p) (Eq.trans (mul_neg _ _) (congrArg Neg.neg (mul_one _))))

/-- The fiber of `ℕ × ℕ → ℕ`, `(p, q) ↦ p + q`, over `n : ℕ` is equivalent to `Fin (n + 1)`. -/
def addFiberEquivFin (n : ℕ) :
    ((fun x : ℕ × ℕ => x.1 + x.2) ⁻¹' {n}) ≃ Fin (n + 1) where
  toFun x :=
    ⟨x.1.1, Nat.lt_succ_of_le (Eq.subst (motive := fun k => x.1.1 ≤ k) x.2
      (Nat.le_add_right x.1.1 x.1.2))⟩
  invFun k := ⟨(k.1, n - k.1), Nat.add_sub_of_le (Nat.le_of_lt_succ k.2)⟩
  left_inv x := Subtype.ext (Prod.ext rfl (Nat.eq_sub_of_add_eq' x.2).symm)
  right_inv _ := Fin.ext rfl

/-- Every first-quadrant bicomplex in an abelian category has a total complex (each diagonal
is a finite coproduct). -/
instance hasTotalUpNat {D : Type u} [Category.{v} D] [Abelian D]
    (M : HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    M.HasTotal (ComplexShape.up ℕ) :=
  fun n =>
    Limits.hasCoproduct_of_equiv_of_iso
      (fun k : Fin (n + 1) =>
        M.toGradedObject.mapObjFun
          (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)) n
          ((addFiberEquivFin n).symm k))
      _ (addFiberEquivFin n)
      (fun x => eqToIso (congrArg
        (M.toGradedObject.mapObjFun
          (ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ)) n)
        ((addFiberEquivFin n).symm_apply_apply x).symm))

/-- Apply an additive functor `F : B ⥤ C` entrywise to a first-quadrant cochain bicomplex. -/
noncomputable def mapBicomplex {B C : Type u} [Category.{v} B] [Category.{v} C]
    [Preadditive B] [Preadditive C] (F : B ⥤ C) [F.Additive]
    (J : HomologicalComplex₂ B (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    HomologicalComplex₂ C (ComplexShape.up ℕ) (ComplexShape.up ℕ) :=
  ((F.mapHomologicalComplex (ComplexShape.up ℕ)).mapHomologicalComplex (ComplexShape.up ℕ)).obj J

/-- The `q`-th column `p ↦ (J.X p).X q` of a first-quadrant bicomplex `J`. -/
noncomputable def bicomplexCol {D : Type u} [Category.{v} D] [Abelian D]
    (J : HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (q : ℕ) :
    CochainComplex D ℕ :=
  ((HomologicalComplex.eval D (ComplexShape.up ℕ) q).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj J

/-- The `q`-th column of horizontal cycles `p ↦ (J.X p).cycles q` of a bicomplex `J`. -/
noncomputable def bicomplexColCycles {D : Type u} [Category.{v} D] [Abelian D]
    (J : HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (q : ℕ) :
    CochainComplex D ℕ :=
  ((HomologicalComplex.cyclesFunctor D (ComplexShape.up ℕ) q).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj J

/-- The `q`-th column of horizontal homologies `p ↦ (J.X p).homology q` of a bicomplex `J`. -/
noncomputable def bicomplexColHomology {D : Type u} [Category.{v} D] [Abelian D]
    (J : HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ)) (q : ℕ) :
    CochainComplex D ℕ :=
  ((HomologicalComplex.homologyFunctor D (ComplexShape.up ℕ) q).mapHomologicalComplex
    (ComplexShape.up ℕ)).obj J

/-- A Cartan-Eilenberg injective resolution of a cochain complex `K : CochainComplex B ℕ`:
a first-quadrant bicomplex `J` with augmentation `ε : K ⟶ J.X 0` (`ε ≫ J.d 0 1 = 0`) whose
columns of objects, horizontal cycles, and horizontal homologies are injective resolutions of
`K.X q`, `K.cycles q`, and `K.homology q`, and whose horizontal boundaries
`kernel ((J.X p).homologyπ q)` are injective (which in an abelian category automatically implies
that the boundary columns are injective resolutions of `B^q(K)` as well). -/
structure CartanEilenbergResolution {B : Type u} [Category.{v} B] [Abelian B]
    (K : CochainComplex B ℕ) where
  /-- The underlying first-quadrant cochain bicomplex (`p` vertical, `q` horizontal). -/
  J : HomologicalComplex₂ B (ComplexShape.up ℕ) (ComplexShape.up ℕ)
  /-- Augmentation cochain map into the `p = 0` row. -/
  ε : K ⟶ J.X 0
  /-- The augmentation composes to zero with the first vertical differential. -/
  ε_comp_d : ε ≫ J.d 0 1 = 0
  /-- Each column `p ↦ (J.X p).X q` is an injective resolution of `K.X q`. -/
  colRes (q : ℕ) : InjectiveResolution (K.X q)
  colRes_cocomplex (q : ℕ) : (colRes q).cocomplex = bicomplexCol J q
  colRes_ι (q : ℕ) :
    (colRes q).ι.f 0 ≫ (eqToIso (congrArg (fun L : CochainComplex B ℕ => L.X 0)
      (colRes_cocomplex q))).hom = ε.f q
  /-- Each column of horizontal cycles `p ↦ (J.X p).cycles q` resolves `K.cycles q`. -/
  cyclesRes (q : ℕ) : InjectiveResolution (K.cycles q)
  cyclesRes_cocomplex (q : ℕ) : (cyclesRes q).cocomplex = bicomplexColCycles J q
  cyclesRes_ι (q : ℕ) :
    (cyclesRes q).ι.f 0 ≫ (eqToIso (congrArg (fun L : CochainComplex B ℕ => L.X 0)
      (cyclesRes_cocomplex q))).hom = HomologicalComplex.cyclesMap ε q
  /-- Each column of horizontal homologies `p ↦ (J.X p).homology q` resolves `K.homology q`. -/
  homologyRes (q : ℕ) : InjectiveResolution (K.homology q)
  homologyRes_cocomplex (q : ℕ) : (homologyRes q).cocomplex = bicomplexColHomology J q
  homologyRes_ι (q : ℕ) :
    (homologyRes q).ι.f 0 ≫ (eqToIso (congrArg (fun L : CochainComplex B ℕ => L.X 0)
      (homologyRes_cocomplex q))).hom = HomologicalComplex.homologyMap ε q
  /-- Every horizontal boundary object `B^q(J.X p) = ker (homologyπ q)` is injective. -/
  injective_boundaries (p q : ℕ) : Injective (kernel ((J.X p).homologyπ q))

/-- Cochain map `L ⟶ M.total (up ℕ)` induced by an augmentation `α : L ⟶ M.X 0` satisfying
`α ≫ M.d 0 1 = 0`, placing `α.f n` in bidegree `(0, n)`. -/
noncomputable def totAug {D : Type u} [Category.{v} D] [Abelian D]
    {M : HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ)}
    {L : CochainComplex D ℕ} (α : L ⟶ M.X 0) (hα : α ≫ M.d 0 1 = 0) :
    L ⟶ M.total (ComplexShape.up ℕ) where
  f n := α.f n ≫ M.ιTotal (ComplexShape.up ℕ) 0 n n (Nat.zero_add n)
  comm' i j hij :=
    Eq.trans (Category.assoc _ _ _)
      (Eq.trans
        (congrArg (α.f i ≫ ·)
          (Eq.trans (Preadditive.comp_add _ _ _ _ _ _)
            (congrArg₂ (· + ·)
              (Eq.trans (M.ι_D₁ (ComplexShape.up ℕ) i j 0 i (Nat.zero_add i))
                (Eq.trans (M.d₁_eq' (ComplexShape.up ℕ) (rfl : 0 + 1 = 1) i j)
                  (one_smul ℤˣ _)))
              (Eq.trans (M.ι_D₂ (ComplexShape.up ℕ) i j 0 i (Nat.zero_add i))
                (Eq.trans (M.d₂_eq (ComplexShape.up ℕ) 0 hij j (Nat.zero_add j))
                  (Eq.trans (congrArg (· • _) (ComplexShape.ε_zero (ComplexShape.up ℕ)))
                    (one_smul ℤˣ _)))))))
        (Eq.trans (Preadditive.comp_add _ _ _ _ _ _)
          (Eq.trans
            (congrArg (· + _)
              (Eq.trans (Category.assoc _ _ _).symm
                (Eq.trans
                  (congrArg (· ≫ _)
                    (Eq.trans (HomologicalComplex.comp_f α (M.d 0 1) i).symm
                      (Eq.trans (congrArg (fun φ : L ⟶ M.X 1 => φ.f i) hα)
                        (HomologicalComplex.zero_f L (M.X 1) i))))
                  (Limits.zero_comp))))
            (Eq.trans (zero_add _)
              (Eq.trans (Category.assoc _ _ _).symm
                (Eq.trans (congrArg (· ≫ _) (α.comm i j))
                  (Category.assoc _ _ _)))))))

/-- Cochain map `M.total (up ℕ) ⟶ M.X 0` projecting onto the `p = 0` summand (`F^0 / F^1`). -/
noncomputable def totProjZero {D : Type u} [Category.{v} D] [Abelian D]
    (M : HomologicalComplex₂ D (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    M.total (ComplexShape.up ℕ) ⟶ M.X 0 where
  f _ := M.totalDesc fun p q hpq =>
    if hp : p = 0 then
      eqToHom (congrArg₂ (fun a b => (M.X a).X b) hp (Eq.trans (Nat.zero_add q).symm (hp ▸ hpq)))
    else 0
  comm' i j hij :=
    HomologicalComplex₂.total.hom_ext (ComplexShape.up ℕ) fun p q hpq =>
      let descJ : ∀ (p' q' : ℕ),
          ComplexShape.π (ComplexShape.up ℕ) (ComplexShape.up ℕ) (ComplexShape.up ℕ) (p', q') = j →
          ((M.X p').X q' ⟶ (M.X 0).X j) := fun p' q' h' =>
        if hp' : p' = 0 then
          eqToHom (congrArg₂ (fun a b => (M.X a).X b) hp'
            (Eq.trans (Nat.zero_add q').symm (hp' ▸ h')))
        else 0
      let h1 : (p + 1) + q = j :=
        Eq.trans (Nat.add_right_comm p 1 q) (Eq.trans (congrArg (· + 1) hpq) hij)
      let h2 : p + (q + 1) = j :=
        Eq.trans (Nat.add_assoc p q 1).symm (Eq.trans (congrArg (· + 1) hpq) hij)
      let hD1 : M.d₁ (ComplexShape.up ℕ) p q j ≫ M.totalDesc descJ = 0 :=
        Eq.trans (congrArg (· ≫ M.totalDesc descJ)
          (M.d₁_eq (ComplexShape.up ℕ) (rfl : p + 1 = p + 1) q j h1))
          (Eq.trans (Linear.units_smul_comp _ _ _)
            (Eq.trans (congrArg (_ • ·)
              (Eq.trans (Category.assoc _ _ _)
                (Eq.trans (congrArg (_ ≫ ·)
                  (Eq.trans (M.ι_totalDesc descJ (p + 1) q h1) (dif_neg (Nat.succ_ne_zero p))))
                  Limits.comp_zero)))
              (smul_zero _)))
      let hD : M.ιTotal (ComplexShape.up ℕ) p q i hpq ≫
          (M.total (ComplexShape.up ℕ)).d i j ≫ M.totalDesc descJ =
          M.d₂ (ComplexShape.up ℕ) p q j ≫ M.totalDesc descJ :=
        Eq.trans (Category.assoc _ _ _).symm
          (Eq.trans
            (congrArg (fun x : (M.X p).X q ⟶ (M.total (ComplexShape.up ℕ)).X j =>
                x ≫ M.totalDesc descJ)
              (Eq.trans (Preadditive.comp_add _ _ _ _ _ _)
                (congrArg₂ (· + ·) (M.ι_D₁ (ComplexShape.up ℕ) i j p q hpq)
                  (M.ι_D₂ (ComplexShape.up ℕ) i j p q hpq))))
            (Eq.trans (Preadditive.add_comp _ _ _ _ _ _)
              (Eq.trans (congrArg (· + _) hD1) (zero_add _))))
      dite (p = 0)
        (fun hp =>
          let hLHS := Eq.trans (Category.assoc _ _ _).symm
            (congrArg (· ≫ (M.X 0).d i j) (Eq.trans (M.ι_totalDesc _ p q hpq) (dif_pos hp)))
          let hRHS := Eq.trans hD
            (Eq.trans (congrArg (· ≫ M.totalDesc descJ)
              (M.d₂_eq (ComplexShape.up ℕ) p (rfl : q + 1 = q + 1) j h2))
              (Eq.trans (Linear.units_smul_comp _ _ _)
                (Eq.trans (congrArg₂ (· • ·)
                  (Eq.trans (congrArg (fun k : ℕ => (-1 : ℤˣ) ^ k) hp)
                    (ComplexShape.ε_zero (ComplexShape.up ℕ)))
                  (Eq.trans (Category.assoc _ _ _)
                    (congrArg (_ ≫ ·) (Eq.trans (M.ι_totalDesc descJ p (q + 1) h2) (dif_pos hp)))))
                  (one_smul ℤˣ _))))
          let hEq : eqToHom (congrArg₂ (fun a b => (M.X a).X b) hp
              (Eq.trans (Nat.zero_add q).symm (hp ▸ hpq))) ≫ (M.X 0).d i j =
              (M.X p).d q (q + 1) ≫ eqToHom (congrArg₂ (fun a b => (M.X a).X b) hp
                (Eq.trans (Nat.zero_add (q + 1)).symm (hp ▸ h2))) :=
            Eq.rec (motive := fun p' (h : 0 = p') =>
              ∀ (q' : ℕ) (hqi : p' + q' = i) (hqj : p' + (q' + 1) = j),
                eqToHom (congrArg₂ (fun a b => (M.X a).X b) h.symm
                  (Eq.trans (Nat.zero_add q').symm (h.symm ▸ hqi))) ≫ (M.X 0).d i j =
                (M.X p').d q' (q' + 1) ≫ eqToHom (congrArg₂ (fun a b => (M.X a).X b) h.symm
                  (Eq.trans (Nat.zero_add (q' + 1)).symm (h.symm ▸ hqj))))
              (fun q' hqi hqj =>
                Eq.rec (motive := fun i' (hi' : q' = i') =>
                  ∀ (hj' : q' + 1 = j),
                    eqToHom (congrArg₂ (fun a b => (M.X a).X b) rfl hi') ≫ (M.X 0).d i' j =
                    (M.X 0).d q' (q' + 1) ≫
                      eqToHom (congrArg₂ (fun a b => (M.X a).X b) rfl hj'))
                  (fun hj' =>
                    Eq.rec (motive := fun j' (hjj : q' + 1 = j') =>
                      eqToHom (congrArg₂ (fun a b => (M.X a).X b) rfl rfl) ≫ (M.X 0).d q' j' =
                      (M.X 0).d q' (q' + 1) ≫
                        eqToHom (congrArg₂ (fun a b => (M.X a).X b) rfl hjj))
                      (Eq.trans (Category.id_comp _) (Category.comp_id _).symm) hj')
                  (Eq.trans (Nat.zero_add q').symm hqi)
                  (Eq.trans (Nat.zero_add (q' + 1)).symm hqj))
              hp.symm q hpq h2
          Eq.trans hLHS (Eq.trans hEq hRHS.symm))
        (fun hp =>
          let hLHS := Eq.trans (Category.assoc _ _ _).symm
            (Eq.trans (congrArg (· ≫ (M.X 0).d i j)
              (Eq.trans (M.ι_totalDesc _ p q hpq) (dif_neg hp))) Limits.zero_comp)
          let hRHS := Eq.trans hD
            (Eq.trans (congrArg (· ≫ M.totalDesc descJ)
              (M.d₂_eq (ComplexShape.up ℕ) p (rfl : q + 1 = q + 1) j h2))
              (Eq.trans (Linear.units_smul_comp _ _ _)
                (Eq.trans (congrArg (_ • ·)
                  (Eq.trans (Category.assoc _ _ _)
                    (Eq.trans (congrArg ((M.X p).d q (q + 1) ≫ ·)
                      (Eq.trans (M.ι_totalDesc descJ p (q + 1) h2)
                        (show descJ p (q + 1) h2 = 0 from dif_neg hp)))
                      Limits.comp_zero)))
                  (smul_zero _))))
          Eq.trans hLHS hRHS.symm)

/-- Cochain map `F(Z_h^{•, 0}) ⟶ (F(J)).total (up ℕ)` induced by the horizontal 0-cycles
inclusion `(J.X p).iCycles 0 : (J.X p).cycles 0 ⟶ (J.X p).X 0` into bidegree `(p, 0)`. -/
noncomputable def totInclCyclesZero {B C : Type u} [Category.{v} B] [Category.{v} C]
    [Abelian B] [Abelian C] (F : B ⥤ C) [F.Additive]
    (J : HomologicalComplex₂ B (ComplexShape.up ℕ) (ComplexShape.up ℕ)) :
    (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj (bicomplexColCycles J 0) ⟶
      (mapBicomplex F J).total (ComplexShape.up ℕ) where
  f p := F.map ((J.X p).iCycles 0) ≫
    (mapBicomplex F J).ιTotal (ComplexShape.up ℕ) p 0 p (Nat.add_zero p)
  comm' i j hij :=
    Eq.trans (Category.assoc _ _ _)
      (Eq.trans
        (congrArg (F.map ((J.X i).iCycles 0) ≫ ·)
          (Eq.trans (Preadditive.comp_add _ _ _ _ _ _)
            (congrArg₂ (· + ·)
              (Eq.trans ((mapBicomplex F J).ι_D₁ (ComplexShape.up ℕ) i j i 0 (Nat.add_zero i))
                (Eq.trans ((mapBicomplex F J).d₁_eq (ComplexShape.up ℕ) hij 0 j (Nat.add_zero j))
                  (one_smul ℤˣ _)))
              (Eq.trans ((mapBicomplex F J).ι_D₂ (ComplexShape.up ℕ) i j i 0 (Nat.add_zero i))
                ((mapBicomplex F J).d₂_eq' (ComplexShape.up ℕ) i (rfl : 0 + 1 = 1) j)))))
        (Eq.trans (Preadditive.comp_add _ _ _ _ _ _)
          (Eq.trans
            (congrArg (_ + ·)
              (Eq.trans (Linear.comp_units_smul _ _ _)
                (Eq.trans
                  (congrArg (_ • ·)
                    (Eq.trans (Category.assoc _ _ _).symm
                      (Eq.trans
                        (congrArg (· ≫ _)
                          (Eq.trans (F.map_comp _ _).symm
                            (Eq.trans (congrArg F.map ((J.X i).iCycles_d 0 1)) (F.map_zero _ _))))
                        Limits.zero_comp)))
                  (smul_zero _))))
            (Eq.trans (add_zero _)
              (Eq.trans (Category.assoc _ _ _).symm
                (Eq.trans
                  (congrArg (· ≫ _)
                    (Eq.trans (F.map_comp _ _).symm
                      (Eq.trans (congrArg F.map (HomologicalComplex.cyclesMap_i (J.d i j) 0).symm)
                        (F.map_comp _ _))))
                  (Category.assoc _ _ _)))))))

/-- For a left exact additive functor `F : B ⥤ C` and any short complex `S : ShortComplex B`,
the canonical cycles comparison morphism `(S.map F).cycles ⟶ F.obj S.cycles` obtained from
`F` preserving the kernel `S.cyclesIsKernel`. -/
noncomputable def cyclesComp {B C : Type u} [Category.{v} B] [Category.{v} C]
    [Abelian B] [Abelian C] (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    (S : ShortComplex B) : (S.map F).cycles ⟶ F.obj S.cycles :=
  (KernelFork.mapIsLimit _ S.cyclesIsKernel F).lift
    (KernelFork.ofι (S.map F).iCycles (S.map F).iCycles_g)

/-- For a left exact additive functor `F : B ⥤ C` and any short complex `S : ShortComplex B`,
the canonical homology comparison morphism `(S.map F).homology ⟶ F.obj S.homology`. -/
noncomputable def canHomology {B C : Type u} [Category.{v} B] [Category.{v} C]
    [Abelian B] [Abelian C] (F : B ⥤ C) [F.Additive] [PreservesFiniteLimits F]
    (S : ShortComplex B) : (S.map F).homology ⟶ F.obj S.homology :=
  (S.map F).descHomology (cyclesComp F S ≫ F.map S.homologyπ)
    (Eq.trans (Category.assoc _ _ _).symm
      (Eq.trans
        (congrArg (· ≫ F.map S.homologyπ)
          (Fork.IsLimit.hom_ext (KernelFork.mapIsLimit _ S.cyclesIsKernel F)
            (Eq.trans (Category.assoc _ _ _)
              (Eq.trans
                (congrArg ((S.map F).toCycles ≫ ·)
                  (Fork.IsLimit.lift_ι (KernelFork.mapIsLimit _ S.cyclesIsKernel F)))
                (Eq.trans (S.map F).toCycles_i
                  (Eq.trans (congrArg F.map S.toCycles_i.symm)
                    (F.map_comp S.toCycles S.iCycles)))))))
        (Eq.trans (F.map_comp S.toCycles S.homologyπ).symm
          (Eq.trans (congrArg F.map S.toCycles_comp_homologyπ) (F.map_zero _ _)))))

/-- The Grothendieck spectral sequence hypothesis: `G` sends injective objects of `A` to
`F`-acyclic objects of `B`. -/
def SendsInjectivesToAcyclics {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [Abelian A] [Abelian B] [Abelian C] [EnoughInjectives B]
    (G : A ⥤ B) (F : B ⥤ C) [F.Additive] : Prop :=
  ∀ (I : A) [Injective I] (p : ℕ), IsZero ((F.rightDerived (p + 1)).obj (G.obj I))

/-- When `F : B ⥤ C` is exact, the canonical injective-resolution isomorphism
`((G ⋙ F).rightDerived q).obj X ≅ F.obj ((G.rightDerived q).obj X)` computed from a chosen
injective resolution `I` of `X` using `ShortComplex.mapHomologyIso`. -/
noncomputable def exactRightIsoAt {A B C : Type u} [Category.{v} A] [Category.{v} B]
    [Category.{v} C] [Abelian A] [Abelian B] [Abelian C] [EnoughInjectives A]
    (G : A ⥤ B) (F : B ⥤ C) [G.Additive] [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (q : ℕ) {X : A} (I : InjectiveResolution X) :
    ((G ⋙ F).rightDerived q).obj X ≅ F.obj ((G.rightDerived q).obj X) :=
  I.isoRightDerivedObj (G ⋙ F) q ≪≫
    ((((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).sc q).mapHomologyIso F) ≪≫
    F.mapIso (I.isoRightDerivedObj G q).symm

/-- The left-edge spectral sequence equation for a natural transformation
`eL : G ⋙ F.rightDerived p ⟶ (G ⋙ F).rightDerived p` at an object `X`, injective resolution `I`,
and Cartan-Eilenberg resolution `CE` of `G(I)`:
`eL.app X ≫ Φ_p = κ_p`. -/
def IsLeftEdge {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [Abelian A] [Abelian B] [Abelian C] [EnoughInjectives A] [EnoughInjectives B]
    (G : A ⥤ B) (F : B ⥤ C) [G.Additive] [F.Additive] [PreservesFiniteLimits G]
    (p : ℕ) (eL : G ⋙ F.rightDerived p ⟶ (G ⋙ F).rightDerived p) : Prop :=
  ∀ (X : A) (I : InjectiveResolution X)
    (CE : CartanEilenbergResolution
      ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)),
    eL.app X ≫
      (I.isoRightDerivedObj (G ⋙ F) p).hom ≫
      HomologicalComplex.homologyMap
        (totAug ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map CE.ε)
          (Eq.trans (Functor.map_comp _ _ _).symm
            (Eq.trans (congrArg ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map) CE.ε_comp_d)
              (Functor.map_zero _ _ _)))) p =
    (F.rightDerived p).map (I.toRightDerivedZero' G) ≫
      ((CE.cyclesRes 0).isoRightDerivedObj F p).hom ≫
      HomologicalComplex.homologyMap
        ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map
          (eqToIso (CE.cyclesRes_cocomplex 0)).hom) p ≫
      HomologicalComplex.homologyMap (totInclCyclesZero F CE.J) p

/-- The right-edge spectral sequence equation for a natural transformation
`eR : (G ⋙ F).rightDerived q ⟶ G.rightDerived q ⋙ F` at an object `X`, injective resolution `I`,
and Cartan-Eilenberg resolution `CE` of `G(I)`:
`eR.app X ≫ ι_R^q = Φ_q ≫ π_q ≫ canHomology`. -/
def IsRightEdge {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [Abelian A] [Abelian B] [Abelian C] [EnoughInjectives A] [EnoughInjectives B]
    (G : A ⥤ B) (F : B ⥤ C) [G.Additive] [F.Additive] [PreservesFiniteLimits F]
    (q : ℕ) (eR : (G ⋙ F).rightDerived q ⟶ G.rightDerived q ⋙ F) : Prop :=
  ∀ (X : A) (I : InjectiveResolution X)
    (CE : CartanEilenbergResolution
      ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex)),
    eR.app X ≫
      F.map (I.isoRightDerivedObj G q).hom ≫
      F.map (HomologicalComplex.homologyMap CE.ε q) =
    (I.isoRightDerivedObj (G ⋙ F) q).hom ≫
      HomologicalComplex.homologyMap
        (totAug ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map CE.ε)
          (Eq.trans (Functor.map_comp _ _ _).symm
            (Eq.trans (congrArg ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map) CE.ε_comp_d)
              (Functor.map_zero _ _ _)))) q ≫
      HomologicalComplex.homologyMap (totProjZero (mapBicomplex F CE.J)) q ≫
      canHomology F ((CE.J.X 0).sc q)

/-- Characterization of the injective-resolution comparison morphism
`c : (G ⋙ F).rightDerived p ⟶ G ⋙ F.rightDerived p` when `G` is exact: for any injective
resolutions `I` of `X` and `L` of `G.obj X` and any cochain map `ψ : G(I) ⟶ L` extending
`𝟙 (G.obj X)` (i.e. `G.map (I.ι.f 0) ≫ ψ.f 0 = L.ι.f 0`), `c.app X` is induced by `H^p(F(ψ))`. -/
def IsInjResComparison {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
    [Abelian A] [Abelian B] [Abelian C] [EnoughInjectives A] [EnoughInjectives B]
    (G : A ⥤ B) (F : B ⥤ C) [G.Additive] [F.Additive]
    (p : ℕ) (c : (G ⋙ F).rightDerived p ⟶ G ⋙ F.rightDerived p) : Prop :=
  ∀ (X : A) (I : InjectiveResolution X) (L : InjectiveResolution (G.obj X))
    (ψ : (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex ⟶ L.cocomplex),
    G.map (I.ι.f 0) ≫ ψ.f 0 = L.ι.f 0 →
    c.app X =
      (I.isoRightDerivedObj (G ⋙ F) p).hom ≫
      HomologicalComplex.homologyMap ((F.mapHomologicalComplex (ComplexShape.up ℕ)).map ψ) p ≫
      (L.isoRightDerivedObj F p).inv

/-- Resolution of both questions of MathOverflow 398023:
1. Every cochain complex in `B` admits a Cartan-Eilenberg injective resolution, and under the
   Grothendieck spectral sequence hypotheses, the total augmentation `Φ_n` is an isomorphism,
   `canHomology F ((CE.J.X 0).sc q)` is an isomorphism, `F.map (homologyMap CE.ε q)` is a
   monomorphism, and the left and right edge natural transformations `eL p` and `eR q` exist
   uniquely.
2. (Question 1) If `F` is exact, the right edge morphism `eR q` equals the canonical
   injective-resolution isomorphism `exactRightIsoAt G F q I` for every `X` and `I`.
3. (Question 2) If `G` is exact, a comparison cochain map `ψ : G(I) ⟶ L` extending `𝟙 (G.obj X)`
   exists for all `X, I, L`, the induced natural transformation `c p : R^p(F ∘ G) ⟶ R^p F ∘ G`
   exists uniquely, and `eL p` and `c p` are two-sided inverses (`eL p ≫ c p = 𝟙 _` and
   `c p ≫ eL p = 𝟙 _`). -/
theorem main :
    ∀ {A B C : Type u} [Category.{v} A] [Category.{v} B] [Category.{v} C]
      [Abelian A] [Abelian B] [Abelian C] [EnoughInjectives A] [EnoughInjectives B]
      (G : A ⥤ B) (F : B ⥤ C) [G.Additive] [F.Additive]
      [PreservesFiniteLimits G] [PreservesFiniteLimits F],
      SendsInjectivesToAcyclics G F →
      (∀ (K : CochainComplex B ℕ), Nonempty (CartanEilenbergResolution K)) ∧
      (∀ (p : ℕ), ∃! (eL : G ⋙ F.rightDerived p ⟶ (G ⋙ F).rightDerived p),
        IsLeftEdge G F p eL) ∧
      (∀ (q : ℕ), ∃! (eR : (G ⋙ F).rightDerived q ⟶ G.rightDerived q ⋙ F),
        IsRightEdge G F q eR) ∧
      (∀ [PreservesFiniteColimits F] (q : ℕ)
        (eR : (G ⋙ F).rightDerived q ⟶ G.rightDerived q ⋙ F),
        IsRightEdge G F q eR →
        ∀ (X : A) (I : InjectiveResolution X),
          eR.app X = (exactRightIsoAt G F q I).hom) ∧
      (∀ [PreservesFiniteColimits G] (p : ℕ)
        (eL : G ⋙ F.rightDerived p ⟶ (G ⋙ F).rightDerived p),
        IsLeftEdge G F p eL →
        (∀ (X : A) (I : InjectiveResolution X) (L : InjectiveResolution (G.obj X)),
          ∃ ψ : (G.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex ⟶ L.cocomplex,
            G.map (I.ι.f 0) ≫ ψ.f 0 = L.ι.f 0) ∧
        (∃! (c : (G ⋙ F).rightDerived p ⟶ G ⋙ F.rightDerived p),
          IsInjResComparison G F p c ∧
          eL ≫ c = 𝟙 (G ⋙ F.rightDerived p) ∧
          c ≫ eL = 𝟙 ((G ⋙ F).rightDerived p))) := by
  sorry

end OMA.S_mo_398023
