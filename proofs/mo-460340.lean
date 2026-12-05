import OMAStatements.S_mo_460340
import Mathlib

open MvPolynomial
universe u
namespace OMA.ConvRep
variable {k A C : Type u} [CommRing k] [CommRing A] [Algebra k A]
  [AddCommGroup C] [Module k C] [Coalgebra k C] [Coalgebra.IsCocomm k C]
abbrev P (k A C : Type u) [CommRing k] := MvPolynomial (A × C) k
noncomputable def ev {B : Type u} [CommRing B] [Algebra k B] (f : A →ₐ[k] WithConv (C →ₗ[k] B)) : P k A C →ₐ[k] B := aeval fun i => (f i.1).ofConv i.2
def rel (x y : P k A C) := ∀ (B : Type u) [CommRing B] [Algebra k B] (f : A →ₐ[k] WithConv (C →ₗ[k] B)), ev f x = ev f y
abbrev T (k A C : Type u) [CommRing k] [CommRing A] [Algebra k A]
    [AddCommGroup C] [Module k C] [Coalgebra k C] [Coalgebra.IsCocomm k C] :=
  RingQuot (rel (k := k) (A := A) (C := C))
noncomputable abbrev q := RingQuot.mkAlgHom k (rel (k := k) (A := A) (C := C))
noncomputable def d {B : Type u} [CommRing B] [Algebra k B] (f : A →ₐ[k] WithConv (C →ₗ[k] B)) : T k A C →ₐ[k] B := RingQuot.liftAlgHom k ⟨ev f, fun {_ _} h => h B f⟩
@[simp] theorem dq {B : Type u} [CommRing B] [Algebra k B] (f : A →ₐ[k] WithConv (C →ₗ[k] B)) (x : P k A C) : d f (q x) = ev f x := RingQuot.liftAlgHom_mkAlgHom_apply ..
@[simp] theorem evX {B : Type u} [CommRing B] [Algebra k B] (f : A →ₐ[k] WithConv (C →ₗ[k] B)) (a : A) (c : C) : ev f (X (a,c)) = (f a).ofConv c := by simp [ev]
theorem sep {x y : T k A C} (h : ∀ (B : Type u) [CommRing B] [Algebra k B] (f : A →ₐ[k] WithConv (C →ₗ[k] B)), d f x = d f y) : x = y := by
  obtain ⟨x,rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
  obtain ⟨y,rfl⟩ := RingQuot.mkAlgHom_surjective k _ y
  apply RingQuot.mkAlgHom_rel k
  intro B _ _ f
  exact (dq f x).symm.trans ((h B f).trans (dq f y))
noncomputable def L (a : A) : C →ₗ[k] T k A C where
  toFun c := q (X (a,c))
  map_add' c e := by apply sep; intro B _ _ f; simp
  map_smul' r c := by apply sep; intro B _ _ f; simp
noncomputable def U : A →ₐ[k] WithConv (C →ₗ[k] T k A C) where
  toFun a := WithConv.toConv (L a)
  map_zero' := by apply WithConv.ext; ext c; apply sep; intro B _ _ f; change d f (q (X (0,c))) = d f 0; simp
  map_add' a b := by apply WithConv.ext; ext c; apply sep; intro B _ _ f; change d f (q (X (a+b,c))) = d f (q (X (a,c)) + q (X (b,c))); simp
  map_one' := by apply WithConv.ext; ext c; apply sep; intro B _ _ f; change d f (q (X (1,c))) = d f ((WithConv.ofConv 1 : C →ₗ[k] T k A C) c); simp [LinearMap.convOne_apply]
  commutes' r := by apply WithConv.ext; ext c; apply sep; intro B _ _ f; change d f (q (X (algebraMap k A r,c))) = d f ((WithConv.ofConv (algebraMap k _ r) : C →ₗ[k] T k A C) c); simp [Algebra.algebraMap_eq_smul_one, LinearMap.convOne_apply]
  map_mul' a b := by
    apply WithConv.ext; ext c; apply sep; intro B _ _ f
    let z : WithConv (C →ₗ[k] T k A C) :=
      WithConv.toConv (L a) * WithConv.toConv (L b)
    change d f (q (X (a*b,c))) = d f (z.ofConv c)
    change d f (q (X (a*b,c))) =
      d f ((WithConv.ofConv (WithConv.toConv (L a) * WithConv.toConv (L b)) : C →ₗ[k] T k A C) c)
    simp only [dq, evX, map_mul, LinearMap.convMul_apply, WithConv.ofConv_toConv]
    generalize CoalgebraStruct.comul (R := k) c = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [L, LinearMap.mul'_apply]
    | add x y hx hy => simp [hx,hy]
end OMA.ConvRep
open OMA.ConvRep

theorem OMA.solution : type_of% @OMA.S_mo_460340.main := by
  intro k A C _ _ _ _ _ _ _
  refine ⟨T k A C, inferInstance, inferInstance, U, ?_⟩
  intro B _ _ f
  refine ⟨d f, ?_, ?_⟩
  · intro a c
    change d f (q (X (a,c))) = (f a).ofConv c
    exact (dq f _).trans (evX f a c)
  · intro g hg
    apply RingQuot.ringQuot_ext'
    apply MvPolynomial.algHom_ext
    rintro ⟨a,c⟩
    change g (q (X (a,c))) = d f (q (X (a,c)))
    exact (hg a c).trans ((dq f _).trans (evX f a c)).symm
