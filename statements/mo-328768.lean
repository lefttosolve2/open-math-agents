import Mathlib

/-!
# Classification of connected finite-dimensional algebras stably equivalent to `B_n`

For `n ≥ 2` and a field `K`, let `B_n = UpperTriangular K n` be the `K`-algebra of `n × n`
upper triangular matrices over `K`, and let `C_n = CyclicUpperTriangular K n hn` be its
subalgebra of matrices whose `(0, 0)` and `(n - 1, n - 1)` diagonal entries coincide
(`K[x]/(x²)` for `n = 2`, and the cyclic Nakayama algebra with Kupisch series `[n, n-1, ..., 2]`
for `n ≥ 3`).

We formalize the classification of all connected finite-dimensional `K`-algebras stably
equivalent to `B_n` (up to `K`-linear Morita equivalence): for every `n ≥ 2`, there are
precisely `b_n = 2` Morita equivalence classes, represented by `B_n` and `C_n`.
-/

namespace OMA.S_mo_328768

open CategoryTheory

universe u

/-- The `K`-algebra `B_n` of `n × n` upper triangular matrices over `K`. -/
def UpperTriangular (K : Type u) [Field K] (n : ℕ) :
    Subalgebra K (Matrix (Fin n) (Fin n) K) :=
  Matrix.blockTriangularSubalgebra K K (id : Fin n → Fin n)

/-- The `i`-th diagonal entry as a `K`-algebra homomorphism on upper triangular matrices. -/
def upperTriDiagHom (K : Type u) [Field K] (n : ℕ) (i : Fin n) :
    UpperTriangular K n →ₐ[K] K where
  toFun M := M.1 i i
  map_one' := Matrix.one_apply_eq i
  map_mul' M N :=
    Eq.trans
      (Finset.sum_eq_single i
        (fun k _ hki =>
          Or.elim (lt_or_gt_of_ne hki)
            (fun hlt => Eq.trans (congrArg (· * N.1 k i) (M.2 hlt)) (zero_mul _))
            (fun hgt => Eq.trans (congrArg (M.1 i k * ·) (N.2 hgt)) (mul_zero _)))
        (fun hi => False.elim (hi (Finset.mem_univ i))))
      rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' r :=
    Eq.trans
      (congrArg (fun M : Matrix (Fin n) (Fin n) K => M i i) (Matrix.algebraMap_eq_diagonal r))
      (Matrix.diagonal_apply_eq (fun _ => r) i)

/-- The subalgebra `C_n ⊆ B_n` of `n × n` upper triangular matrices whose `(0, 0)` and
`(n - 1, n - 1)` diagonal entries coincide. -/
def CyclicUpperTriangular (K : Type u) [Field K] (n : ℕ) (hn : 2 ≤ n) :
    Subalgebra K (Matrix (Fin n) (Fin n) K) :=
  Subalgebra.map (UpperTriangular K n).val
    (AlgHom.equalizer
      (upperTriDiagHom K n ⟨0, lt_of_lt_of_le Nat.zero_lt_two hn⟩)
      (upperTriDiagHom K n ⟨n - 1, Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_two hn) Nat.one_pos⟩))

/-- A ring `A` is connected if it is nontrivial and has no nontrivial central idempotents. -/
def IsConnected (A : Type u) [Ring A] : Prop :=
  Nontrivial A ∧ ∀ e : A, (∀ a : A, e * a = a * e) → e * e = e → e = 0 ∨ e = 1

/-- A morphism `f : M ⟶ N` in `FGModuleCat A` factors through a finitely generated projective
left `A`-module. -/
def FactorsThroughProj (A : Type u) [Ring A] {M N : FGModuleCat.{u} A} (f : M ⟶ N) : Prop :=
  ∃ (P : FGModuleCat.{u} A) (_ : Module.Projective A P.obj)
    (g : M ⟶ P) (h : P ⟶ N), g ≫ h = f

/-- The `K`-submodule of morphisms `M ⟶ N` in `FGModuleCat A` factoring through a projective
module. -/
def projSubmodule (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A]
    (M N : FGModuleCat.{u} A) : Submodule K (M ⟶ N) :=
  Submodule.span K {f : M ⟶ N | FactorsThroughProj A f}

/-- Objects of the stable module category `mod̲ A` (finitely generated left `A`-modules modulo
morphisms factoring through projectives). -/
structure StableModCat (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A] where
  /-- The underlying finitely generated left `A`-module. -/
  as : FGModuleCat.{u} A

/-- Bilinear composition on stable Hom spaces. -/
def stableComp (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A]
    (L M N : StableModCat K A) :
    ((L.as ⟶ M.as) ⧸ projSubmodule K A L.as M.as) →ₗ[K]
    ((M.as ⟶ N.as) ⧸ projSubmodule K A M.as N.as) →ₗ[K]
    ((L.as ⟶ N.as) ⧸ projSubmodule K A L.as N.as) :=
  Submodule.liftQ (projSubmodule K A L.as M.as)
    { toFun := fun f =>
        Submodule.liftQ (projSubmodule K A M.as N.as)
          ((projSubmodule K A L.as N.as).mkQ.comp
            ({ toFun := fun g => f ≫ g
               map_add' := fun g1 g2 => Preadditive.comp_add L.as M.as N.as f g1 g2
               map_smul' := fun c g => Linear.comp_smul L.as M.as N.as f c g } :
              (M.as ⟶ N.as) →ₗ[K] (L.as ⟶ N.as)))
          (Submodule.span_le.mpr fun _ hg =>
            Exists.elim hg fun P hP =>
            Exists.elim hP fun instP hP =>
            Exists.elim hP fun g1 hP =>
            Exists.elim hP fun g2 hcomp =>
              (Submodule.Quotient.mk_eq_zero _).mpr
                (Submodule.subset_span
                  ⟨P, instP, f ≫ g1, g2,
                    Eq.trans (Category.assoc f g1 g2) (congrArg (f ≫ ·) hcomp)⟩))
      map_add' := fun f1 f2 =>
        LinearMap.ext fun q =>
          Submodule.Quotient.induction_on _ q fun g =>
            congrArg (Submodule.Quotient.mk (p := projSubmodule K A L.as N.as))
              (Preadditive.add_comp L.as M.as N.as f1 f2 g)
      map_smul' := fun c f =>
        LinearMap.ext fun q =>
          Submodule.Quotient.induction_on _ q fun g =>
            congrArg (Submodule.Quotient.mk (p := projSubmodule K A L.as N.as))
              (Linear.smul_comp L.as M.as N.as c f g) }
    (Submodule.span_le.mpr fun _ hf =>
      Exists.elim hf fun P hP =>
      Exists.elim hP fun instP hP =>
      Exists.elim hP fun f1 hP =>
      Exists.elim hP fun f2 hcomp =>
        LinearMap.ext fun q =>
          Submodule.Quotient.induction_on _ q fun g =>
            (Submodule.Quotient.mk_eq_zero _).mpr
              (Submodule.subset_span
                ⟨P, instP, f1, f2 ≫ g,
                  Eq.trans (Eq.symm (Category.assoc f1 f2 g)) (congrArg (· ≫ g) hcomp)⟩))

instance (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A] :
    Category (StableModCat K A) where
  Hom M N := (M.as ⟶ N.as) ⧸ projSubmodule K A M.as N.as
  id M := Submodule.Quotient.mk (𝟙 M.as)
  comp f g := stableComp K A _ _ _ f g
  id_comp f :=
    Submodule.Quotient.induction_on _ f fun f0 =>
      congrArg Submodule.Quotient.mk (Category.id_comp f0)
  comp_id f :=
    Submodule.Quotient.induction_on _ f fun f0 =>
      congrArg Submodule.Quotient.mk (Category.comp_id f0)
  assoc f g h :=
    Submodule.Quotient.induction_on _ f fun f0 =>
    Submodule.Quotient.induction_on _ g fun g0 =>
    Submodule.Quotient.induction_on _ h fun h0 =>
      congrArg Submodule.Quotient.mk (Category.assoc f0 g0 h0)

instance (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A] :
    Preadditive (StableModCat K A) where
  homGroup M N := inferInstanceAs (AddCommGroup ((M.as ⟶ N.as) ⧸ projSubmodule K A M.as N.as))
  add_comp _ _ _ f1 f2 g := LinearMap.congr_fun ((stableComp K A _ _ _).map_add f1 f2) g
  comp_add _ _ _ f g1 g2 := (stableComp K A _ _ _ f).map_add g1 g2

instance (K : Type u) [Field K] (A : Type u) [Ring A] [Algebra K A] :
    Linear K (StableModCat K A) where
  homModule M N := inferInstanceAs (Module K ((M.as ⟶ N.as) ⧸ projSubmodule K A M.as N.as))
  smul_comp _ _ _ c f g := LinearMap.congr_fun ((stableComp K A _ _ _).map_smul c f) g
  comp_smul _ _ _ f c g := (stableComp K A _ _ _ f).map_smul c g

/-- Two `K`-algebras are Morita equivalent if their categories of finitely generated left modules
are `K`-linearly equivalent. -/
def IsMoritaEquiv (K : Type u) [Field K] (A B : Type u)
    [Ring A] [Algebra K A] [Ring B] [Algebra K B] : Prop :=
  ∃ (e : FGModuleCat.{u} A ≌ FGModuleCat.{u} B), e.functor.Linear K

/-- Two `K`-algebras are stably equivalent if their stable module categories are `K`-linearly
equivalent. -/
def IsStablyEquiv (K : Type u) [Field K] (A B : Type u)
    [Ring A] [Algebra K A] [Ring B] [Algebra K B] : Prop :=
  ∃ (e : StableModCat K A ≌ StableModCat K B), e.functor.Linear K

/-- For every field `K` and integer `n ≥ 2`, there are precisely `b_n = 2` Morita equivalence
classes of connected finite-dimensional `K`-algebras stably equivalent to the upper triangular
matrix algebra `B_n`, represented by `B_n` itself and the cyclic subalgebra `C_n`. -/
theorem main :
    ∀ (K : Type) [Field K] (n : ℕ) (hn : 2 ≤ n),
      IsConnected (UpperTriangular K n) ∧
      IsConnected (CyclicUpperTriangular K n hn) ∧
      IsStablyEquiv K (CyclicUpperTriangular K n hn) (UpperTriangular K n) ∧
      ¬ IsMoritaEquiv K (UpperTriangular K n) (CyclicUpperTriangular K n hn) ∧
      ∀ (A : Type) [Ring A] [Algebra K A] [Module.Finite K A],
        IsConnected A →
        IsStablyEquiv K A (UpperTriangular K n) →
        IsMoritaEquiv K A (UpperTriangular K n) ∨
        IsMoritaEquiv K A (CyclicUpperTriangular K n hn) := by
  sorry

end OMA.S_mo_328768
