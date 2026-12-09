import Mathlib

/-!
# MathOverflow 167929: Normal crossing hypothesis in Kawamata-Viehweg vanishing

Kawamata-Viehweg vanishing states that on a smooth projective complex variety `X` of dimension `n`,
for a nef and big `ℚ`-divisor `D` whose fractional part `D - ⌊D⌋` has normal crossings,
`H^i(X, O_X(⌊-D⌋)) = 0` for all `i ≤ n - 1`.

This statement asserts that the normal crossing condition cannot be dropped: there exist a smooth
projective integral complex variety `X` of dimension `n ≥ 1`, an ample (hence nef and big)
`ℚ`-divisor `D` on `X`, an index `i ≤ n - 1`, and a finite affine open cover `U` of `X` such that
the `i`-th Čech cohomology group of the divisorial sheaf `O_X(⌊-D⌋)` with respect to `U` is
nontrivial. On a separated Noetherian scheme, Čech cohomology of a quasi-coherent sheaf on any
finite affine open cover computes Zariski sheaf cohomology.
-/

namespace OMA.S_mo_167929

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped Classical

/-- A `ℚ`-Weil divisor on a scheme `X`: a finitely supported `ℚ`-linear combination of
codimension-1 points. -/
def IsQDivisor (X : Scheme.{0}) (D : X →₀ ℚ) : Prop :=
  ∀ z ∈ D.support, Order.coheight z = 1

/-- The integral round-down `⌊-D⌋` of `-D` for a `ℚ`-divisor `D`. -/
noncomputable def floorNeg {X : Scheme.{0}} (D : X →₀ ℚ) : X →₀ ℤ :=
  D.mapRange (fun q => ⌊-q⌋) (Eq.trans (congrArg Int.floor neg_zero) Int.floor_zero)

/-- Sections of the divisorial sheaf `O_X(E)` over an open set `U`: rational functions `g` on `X`
satisfying `ord_z(g) + E(z) ≥ 0` at every codimension-1 point `z ∈ U` (and `{0}` when `U = ⊥`). -/
noncomputable def divisorialSections (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X]
    (hDVR : ∀ z : X, Order.coheight z = 1 → IsDiscreteValuationRing (X.presheaf.stalk z))
    (E : X →₀ ℤ) (U : X.Opens) : AddSubgroup X.functionField where
  carrier := {g : X.functionField |
    g = 0 ∨ ((U : Set X).Nonempty ∧
      ∀ z ∈ U, Order.coheight z = 1 → (0 : ℤ) ≤ X.ord g z + E z)}
  zero_mem' := Or.inl rfl
  add_mem' {a b} ha hb :=
    Or.elim (Classical.em (a + b = 0)) Or.inl fun hab =>
      Or.elim ha
        (fun ha0 => Eq.symm (Eq.trans (congrArg (· + b) ha0) (zero_add b)) ▸ hb)
        (fun ⟨hU, ha'⟩ =>
          Or.elim hb
            (fun hb0 => Eq.symm (Eq.trans (congrArg (a + ·) hb0) (add_zero a)) ▸ ha)
            (fun ⟨_, hb'⟩ =>
              Or.inr ⟨hU, fun z hz hco =>
                le_trans
                  (Eq.symm (min_add_add_right (X.ord a z) (X.ord b z) (E z)) ▸
                    le_min (ha' z hz hco) (hb' z hz hco))
                  (add_le_add (@Scheme.ord_add X _ _ z (hDVR z hco) a b hab) le_rfl)⟩))
  neg_mem' {a} ha :=
    Or.elim (Classical.em (a = 0))
      (fun ha0 => Or.inl (Eq.trans (congrArg Neg.neg ha0) neg_zero))
      (fun ha0 =>
        Or.elim ha (fun h => absurd h ha0) fun ⟨hU, ha'⟩ =>
          Or.inr ⟨hU, fun z hz hco =>
            letI : Nonempty (⊤ : X.Opens) := ⟨⟨z, Set.mem_univ z⟩⟩
            have hneg1 : (X.germToFunctionField ⊤).hom (-1) = (-1 : X.functionField) :=
              Eq.trans (map_neg (X.germToFunctionField ⊤).hom 1)
                (congrArg Neg.neg (map_one (X.germToFunctionField ⊤).hom))
            have hord1 : X.ord (-1 : X.functionField) z = 0 :=
              hneg1 ▸ @Scheme.ord_of_isUnit X _ _ ⊤ ⟨⟨z, Set.mem_univ z⟩⟩
                (-1) isUnit_one.neg z (Set.mem_univ z)
            have hord : X.ord (-a) z = X.ord a z :=
              Eq.trans (congrArg (fun t => X.ord t z) (neg_eq_neg_one_mul a))
                (Eq.trans (Scheme.ord_mul (neg_ne_zero.mpr one_ne_zero) ha0)
                  (Eq.trans (congrArg (· + X.ord a z) hord1) (zero_add (X.ord a z))))
            Eq.symm hord ▸ ha' z hz hco⟩)

/-- The divisorial sheaf `O_X(E)` as an `AddCommGrpCat`-valued presheaf on `X.Opens`. -/
noncomputable def divisorialPresheaf (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X]
    (hDVR : ∀ z : X, Order.coheight z = 1 → IsDiscreteValuationRing (X.presheaf.stalk z))
    (E : X →₀ ℤ) : (X.Opens)ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj U := AddCommGrpCat.of (divisorialSections X hDVR E U.unop)
  map {U V} f :=
    AddCommGrpCat.ofHom
      (if hV : (V.unop : Set X).Nonempty then
        AddSubgroup.inclusion fun g (hg : g = 0 ∨ ((U.unop : Set X).Nonempty ∧
            ∀ z ∈ U.unop, Order.coheight z = 1 → (0 : ℤ) ≤ X.ord g z + E z)) =>
          Or.elim hg Or.inl fun ⟨_, hord⟩ =>
            Or.inr ⟨hV, fun z hz => hord z (leOfHom f.unop hz)⟩
      else 0)
  map_id U :=
    dite ((U.unop : Set X).Nonempty)
      (fun hU =>
        Eq.trans (congrArg AddCommGrpCat.ofHom (dif_pos hU))
          (AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => rfl)))
      (fun hU =>
        Eq.trans (congrArg AddCommGrpCat.ofHom (dif_neg hU))
          (AddCommGrpCat.hom_ext (AddMonoidHom.ext fun x =>
            Subtype.ext (Or.elim (show (x : X.functionField) = 0 ∨ ((U.unop : Set X).Nonempty ∧
                ∀ z ∈ U.unop, Order.coheight z = 1 → (0 : ℤ) ≤ X.ord x z + E z) from x.2)
              Eq.symm (fun ⟨h, _⟩ => absurd h hU)))))
  map_comp {_ V W} _ g :=
    dite ((W.unop : Set X).Nonempty)
      (fun hW =>
        have hV : (V.unop : Set X).Nonempty := hW.mono (leOfHom g.unop)
        Eq.trans (congrArg AddCommGrpCat.ofHom (dif_pos hW))
          (Eq.symm (Eq.trans
            (congrArg₂ CategoryStruct.comp
              (congrArg AddCommGrpCat.ofHom (dif_pos hV))
              (congrArg AddCommGrpCat.ofHom (dif_pos hW)))
            (AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => rfl)))))
      (fun hW =>
        Eq.trans (congrArg AddCommGrpCat.ofHom (dif_neg hW))
          (Eq.symm (Eq.trans
            (congrArg (fun h => CategoryStruct.comp _ (AddCommGrpCat.ofHom h)) (dif_neg hW))
            (AddCommGrpCat.hom_ext (AddMonoidHom.ext fun _ => rfl)))))

/-- An integral Weil divisor `E` is Cartier if it is locally defined by a single nonzero rational
function at every point of `X`. -/
def IsCartierDivisor (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X]
    (E : X →₀ ℤ) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (_ : x ∈ U) (g : X.functionField) (_ : g ≠ 0),
    ∀ z ∈ U, Order.coheight z = 1 → X.ord g z + E z = 0

/-- The nonvanishing locus `X_s` of a global section `s` of `O_X(E)` for a Cartier divisor `E`:
points `x` where `s` equals a unit times a local generator `g` of `O_X(E)` on some neighborhood
`U` of `x`. -/
def nonvanishingSet (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X]
    (E : X →₀ ℤ) (s : X.functionField) : Set X :=
  {x : X | ∃ (U : X.Opens) (hx : x ∈ U) (g : X.functionField) (_ : g ≠ 0),
    letI : Nonempty U := ⟨⟨x, hx⟩⟩
    (∀ z ∈ U, Order.coheight z = 1 → X.ord g z + E z = 0) ∧
    ∃ r : Γ(X, U), IsUnit r ∧ s = X.germToFunctionField U r * g}

/-- A `ℚ`-divisor `D` on `X` is ample if some positive integer multiple `E = k D` is an ample
Cartier divisor (EGA II 4.5.3 / Stacks Project Tag 01PR): the affine nonvanishing opens `X_s` of
global sections `s ∈ Γ(X, O_X(m E))` (`m > 0`) form a basis for the Zariski topology of `X`.
Every ample `ℚ`-divisor on a smooth projective variety is nef and big. -/
def IsAmpleQDivisor (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X]
    (D : X →₀ ℚ) : Prop :=
  ∃ (k : ℕ) (E : X →₀ ℤ),
    0 < k ∧
    (∀ z : X, (k : ℚ) * D z = (E z : ℚ)) ∧
    IsCartierDivisor X E ∧
    TopologicalSpace.IsTopologicalBasis
      {V : Set X | ∃ (m : ℕ) (s : X.functionField) (U : X.Opens),
        0 < m ∧ s ≠ 0 ∧
        (∀ z : X, Order.coheight z = 1 → (0 : ℤ) ≤ X.ord s z + (m : ℤ) * E z) ∧
        IsAffineOpen U ∧ (U : Set X) = nonvanishingSet X ((m : ℤ) • E) s ∧ V = (U : Set X)}

/-- A scheme `π : X ⟶ Spec ℂ` is projective over `ℂ` if it admits a closed immersion into
`ℙ^N_ℂ = Proj ℂ[Z_0, …, Z_N]` over `Spec ℂ` for some `N : ℕ`. -/
def IsProjectiveOverC {X : Scheme.{0}} (π : X ⟶ Spec (CommRingCat.of ℂ)) : Prop :=
  ∃ (N : ℕ),
    letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) :=
      MvPolynomial.gradedAlgebra (σ := Fin (N + 1)) (R := ℂ)
    ∃ (ι : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)),
      IsClosedImmersion ι ∧
      ι ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) ≫
        Spec.map (CommRingCat.ofHom
          { toFun := fun c => ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin (N + 1)) c⟩
            map_one' := Subtype.ext (map_one MvPolynomial.C)
            map_mul' := fun x y => Subtype.ext (map_mul MvPolynomial.C x y)
            map_zero' := Subtype.ext (map_zero MvPolynomial.C)
            map_add' := fun x y => Subtype.ext (map_add MvPolynomial.C x y) }) = π

/-- Counterexample showing that the normal crossing hypothesis cannot be dropped from
Kawamata-Viehweg vanishing: there exist a smooth projective integral variety `X` over `ℂ` of
dimension `n ≥ 1`, an ample (hence nef and big) `ℚ`-divisor `D` on `X`, an integer `i ≤ n - 1`,
and a finite affine open cover `U` of `X` such that the `i`-th Čech cohomology of `O_X(⌊-D⌋)` on
`U` does not vanish. -/
theorem main :
    ∃ (n i : ℕ) (X : Scheme.{0}) (π : X ⟶ Spec (CommRingCat.of ℂ))
      (_ : IsIntegral X) (_ : IsLocallyNoetherian X) (_ : Scheme.IsSeparated X)
      (hDVR : ∀ z : X, Order.coheight z = 1 →
        IsDiscreteValuationRing (X.presheaf.stalk z))
      (D : X →₀ ℚ),
      1 ≤ n ∧ i ≤ n - 1 ∧
      Smooth π ∧ IsProper π ∧ IsProjectiveOverC π ∧
      topologicalKrullDim X = (n : WithBot ℕ∞) ∧
      IsQDivisor X D ∧ IsAmpleQDivisor X D ∧
      ∃ (m : ℕ) (U : Fin m → X.Opens),
        (∀ j, IsAffineOpen (U j)) ∧ (⨆ j, U j) = ⊤ ∧
        ¬ Subsingleton
          (((CategoryTheory.cechComplexFunctor U).obj
            (divisorialPresheaf X hDVR (floorNeg D))).homology i) := by
  sorry

end OMA.S_mo_167929
