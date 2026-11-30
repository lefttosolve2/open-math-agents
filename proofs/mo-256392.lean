import OMAStatements.S_mo_256392
import Mathlib

open OMA.S_mo_256392

open CategoryTheory

universe v u

namespace OMA.P_mo_256392

/-! The argument is formal and works over any category `C`: for `F ⊣ U` with
`U : Endofunctor.Algebra (𝟭 C) ⥤ C` the forgetful functor, an endo `X` is recovered from its
comparison algebra as `X.str = η ≫ σ ≫ U ε_X` (with `σ` the structure map of the free endo), a
`T`-algebra `a` comes from the endo `η ≫ σ ≫ a`, and algebra maps are endo maps by the same
formula. -/

section General

variable {C : Type u} [Category.{v} C] {F : C ⥤ Endofunctor.Algebra (𝟭 C)}
  (adj : F ⊣ Endofunctor.Algebra.forget (𝟭 C))

/-- σ naturality -/
lemma sigma_nat {A B : C} (g : A ⟶ B) :
    (F.map g).f ≫ (F.obj B).str = (F.obj A).str ≫ (F.map g).f := (F.map g).h

lemma str_eq (X : Endofunctor.Algebra (𝟭 C)) :
    X.str = adj.unit.app X.a ≫ (F.obj X.a).str ≫ (adj.counit.app X).f := by
  have h1 := (adj.counit.app X).h
  have h2 := adj.right_triangle_components X
  dsimp at h1 h2 ⊢
  erw [← h1, ← Category.assoc, h2, Category.id_comp]

lemma alg_ext {T : Monad C} {M N : T.Algebra} (h1 : M.A = N.A) (h2 : HEq M.a N.a) : M = N := by
  cases M; cases N; cases h1; cases h2; rfl

lemma comparison_bijective : Function.Bijective (Monad.comparison adj).obj := by
  constructor
  · rintro ⟨A, s⟩ ⟨B, t⟩ h
    have hA : A = B := congrArg Monad.Algebra.A h
    subst hA
    have h3 : (adj.counit.app ⟨A, s⟩).f = (adj.counit.app ⟨A, t⟩).f := by
      have h' := congr_arg_heq (fun M : adj.toMonad.Algebra => M.a) h
      exact eq_of_heq h'
    have hs := str_eq adj ⟨A, s⟩
    have ht := str_eq adj ⟨A, t⟩
    dsimp only at hs ht
    rw [h3] at hs
    congr 1
    exact hs.trans ht.symm
  · rintro ⟨A, a, hu, ha⟩
    let X : Endofunctor.Algebra (𝟭 C) := ⟨A, adj.unit.app A ≫ (F.obj A).str ≫ a⟩
    have e1 : a ≫ adj.unit.app A = adj.unit.app (adj.toMonad.obj A) ≫ (F.map a).f :=
      (adj.unit_naturality a).symm
    have e2 := sigma_nat (F := F) a
    have e3 : (F.map a).f ≫ a = (adj.counit.app (F.obj A)).f ≫ a := ha.symm
    have e4 := (adj.counit.app (F.obj A)).h
    have e5 := adj.right_triangle_components (F.obj A)
    dsimp at e4 e5
    let φ : F.obj A ⟶ X :=
      { f := a
        h := by
          change a ≫ adj.unit.app A ≫ (F.obj A).str ≫ a = (F.obj A).str ≫ a
          erw [← Category.assoc a, e1, Category.assoc, ← Category.assoc (F.map a).f, e2,
            Category.assoc, e3, ← Category.assoc (F.obj _).str, ← e4, Category.assoc,
            ← Category.assoc (adj.unit.app _), e5, Category.id_comp] }
    have hu' : adj.unit.app A ≫ (Endofunctor.Algebra.forget (𝟭 C)).map φ = 𝟙 A := hu
    have hφ : φ = adj.counit.app X := by
      have h := adj.homEquiv_counit (X := A) (Y := X)
        (g := adj.unit.app A ≫ (Endofunctor.Algebra.forget (𝟭 C)).map φ)
      rw [← Adjunction.homEquiv_unit, Equiv.symm_apply_apply] at h
      erw [Adjunction.homEquiv_unit, hu', F.map_id, Category.id_comp] at h
      exact h
    refine ⟨X, alg_ext rfl ?_⟩
    apply heq_of_eq
    change (adj.counit.app X).f = a
    rw [← hφ]

/-- the structure map `σ_Z` of the free endo on `Z` -/
def σ' (Z : C) : (F.obj Z).a ⟶ (F.obj Z).a := (F.obj Z).str
def η' (Z : C) : Z ⟶ (F.obj Z).a := adj.unit.app Z
def ε' (X : Endofunctor.Algebra (𝟭 C)) : (F.obj X.a).a ⟶ X.a := (adj.counit.app X).f
def Fm {Z W : C} (f : Z ⟶ W) : (F.obj Z).a ⟶ (F.obj W).a := (F.map f).f
def s' (X : Endofunctor.Algebra (𝟭 C)) : X.a ⟶ X.a := X.str

lemma comparison_full : (Monad.comparison adj).Full := by
  constructor
  intro X Y g
  let f : X.a ⟶ Y.a := g.f
  have hg : Fm (F := F) f ≫ ε' adj Y = ε' adj X ≫ f := g.h
  have e2 : Fm (F := F) f ≫ σ' (F := F) Y.a = σ' X.a ≫ Fm f := sigma_nat f
  have e1 : η' adj X.a ≫ Fm f = f ≫ η' adj Y.a := adj.unit_naturality f
  have hX : s' X = η' adj X.a ≫ σ' X.a ≫ ε' adj X := str_eq adj X
  have hY : s' Y = η' adj Y.a ≫ σ' Y.a ≫ ε' adj Y := str_eq adj Y
  refine ⟨⟨f, ?_⟩, ?_⟩
  · change f ≫ s' Y = s' X ≫ f
    rw [hX, hY]
    simp only [Category.assoc]
    rw [← reassoc_of% e1, reassoc_of% e2, hg]
  · ext
    rfl

end General

/-! The free endo on `A` is `A × ℕ` with `(a, n) ↦ (a, n + 1)` (Lawvere). -/

def freeObj (A : Type u) : OMA.S_mo_256392.Endo.{u} := ⟨A × ℕ, ↾(fun p : A × ℕ => (p.1, p.2 + 1))⟩

lemma iter_hom {A : Type u} {Y : OMA.S_mo_256392.Endo.{u}} (φ : freeObj A ⟶ Y) (a : A) (n : ℕ) :
    φ.f (a, n) = Y.str^[n] (φ.f (a, 0)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := types_congr_hom φ.h (a, n)
    rw [Function.iterate_succ_apply', ← ih]
    exact h.symm

def freeEquiv (A : Type u) (Y : OMA.S_mo_256392.Endo.{u}) : (freeObj A ⟶ Y) ≃ (A ⟶ OMA.S_mo_256392.U.obj Y) where
  toFun φ := ↾(fun a => φ.f (a, 0))
  invFun g :=
    { f := ↾(fun p : A × ℕ => Y.str^[p.2] (g p.1))
      h := by
        ext ⟨a, n⟩
        simp [freeObj]
        exact (Function.iterate_succ_apply' _ n _).symm.trans (Function.iterate_succ_apply _ n _) }
  left_inv φ := by
    apply Endofunctor.Algebra.Hom.ext
    ext ⟨a, n⟩
    exact (iter_hom φ a n).symm
  right_inv g := by
    ext a
    rfl

theorem exists_left : ∃ F : Type u ⥤ OMA.S_mo_256392.Endo.{u}, Nonempty (F ⊣ OMA.S_mo_256392.U.{u}) :=
  ⟨Adjunction.leftAdjointOfEquiv freeEquiv (fun _ _ _ _ _ => rfl),
    ⟨Adjunction.adjunctionOfEquivLeft _ _⟩⟩


end OMA.P_mo_256392

theorem OMA.solution : type_of% @OMA.S_mo_256392.main := by
  refine ⟨OMA.P_mo_256392.exists_left, fun F adj => ⟨OMA.P_mo_256392.comparison_bijective adj,
    OMA.P_mo_256392.comparison_full adj, inferInstance⟩⟩
