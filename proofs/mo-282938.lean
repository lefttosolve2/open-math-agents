import OMAStatements.S_mo_282938
import Mathlib
namespace CohomExample
abbrev G := ℤˣ
abbrev A := Multiplicative (ℕ → ℤ)

instance trivial (K : Type) [Group K] : MulDistribMulAction G K where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_mul _ _ _ := rfl
  smul_one _ := rfl

def unitAut (u : G) : MulAut A where
  toFun a := Multiplicative.ofAdd (fun n => (u : ℤ)*a.toAdd n)
  invFun a := Multiplicative.ofAdd (fun n => ((u⁻¹ : G) : ℤ)*a.toAdd n)
  left_inv a := by ext n; change ((u⁻¹ : G) : ℤ)*((u : ℤ)*a.toAdd n)=a.toAdd n; simp [←mul_assoc]
  right_inv a := by ext n; change (u : ℤ)*(((u⁻¹ : G) : ℤ)*a.toAdd n)=a.toAdd n; simp [←mul_assoc]
  map_mul' a b := by
    ext n
    change (u : ℤ)*(a.toAdd n+b.toAdd n)=(u : ℤ)*a.toAdd n+(u : ℤ)*b.toAdd n
    ring

def action : G →* MulAut A where
  toFun := unitAut
  map_one' := by ext a n; change (1 : ℤ)*a.toAdd n=a.toAdd n; simp
  map_mul' u v := by
    ext a n
    change ((u*v : G) : ℤ)*a.toAdd n=(u : ℤ)*((v : ℤ)*a.toAdd n)
    simp [mul_assoc]

abbrev B := A ⋊[action] G
abbrev Z1 (K : Type) [Group K] := OMA.S_mo_282938.Z1 G K
abbrev Cohomologous (K : Type) [Group K] := OMA.S_mo_282938.Cohomologous G K
abbrev H1 (K : Type) [Group K] := OMA.S_mo_282938.H1 G K

lemma cocycle_one {K : Type} [Group K] (f : Z1 K) : f.1 1=1 := by
  have h := f.2 1 1
  change f.1 (1*1)=f.1 1*f.1 1 at h
  simp only [one_mul] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

lemma cocycle_A_one (f : Z1 A) (g : G) : f.1 g=1 := by
  rcases Int.units_eq_one_or g with rfl | rfl
  · exact cocycle_one f
  · have h := f.2 (-1) (-1)
    change f.1 ((-1)*(-1))=f.1 (-1)*f.1 (-1) at h
    rw [neg_mul_neg,one_mul,cocycle_one] at h
    ext n
    have hh := congrArg (fun a : A => a.toAdd n) h
    change 0=(f.1 (-1)).toAdd n+(f.1 (-1)).toAdd n at hh
    change (f.1 (-1)).toAdd n=0
    omega

instance finiteH1A : Finite (H1 A) := by
  letI : Subsingleton (Z1 A) := ⟨fun f g => Subtype.ext (funext fun u =>
    (cocycle_A_one f u).trans (cocycle_A_one g u).symm)⟩
  change Finite (Quot (Cohomologous A))
  infer_instance

instance finiteH1G : Finite (H1 G) := by
  letI : Finite (Z1 G) := Finite.of_injective (fun f : Z1 G => f.1) Subtype.val_injective
  change Finite (Quot (Cohomologous G))
  infer_instance

lemma units_parity (u : G) : (((u : ℤ) : ZMod 2))=1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

def parity : B →* Multiplicative (ℕ → ZMod 2) where
  toFun x := Multiplicative.ofAdd (fun n => ((x.left.toAdd n : ℤ) : ZMod 2))
  map_one' := by ext n; rfl
  map_mul' x y := by
    ext n
    change (((x.left.toAdd n+(x.right : ℤ)*y.left.toAdd n : ℤ) : ZMod 2)) =
      ((x.left.toAdd n : ℤ) : ZMod 2)+((y.left.toAdd n : ℤ) : ZMod 2)
    simp [units_parity]

def reflection (a : A) : B := ⟨a,-1⟩
lemma reflection_sq (a : A) : reflection a*reflection a=1 := by
  apply SemidirectProduct.ext
  · ext n
    change a.toAdd n+(-1 : ℤ)*a.toAdd n=0
    ring
  · change (-1 : G)*(-1)=1
    simp

def cocycle (a : A) : Z1 B :=
  ⟨fun g => if g=1 then 1 else reflection a,by
    intro g h
    change (if g*h=1 then 1 else reflection a)=
      (if g=1 then 1 else reflection a)*(if h=1 then 1 else reflection a)
    rcases Int.units_eq_one_or g with rfl | rfl <;>
      rcases Int.units_eq_one_or h with rfl | rfl <;>
      simp [reflection_sq]⟩

def invariant : H1 B → Multiplicative (ℕ → ZMod 2) :=
  Quot.lift (fun f : Z1 B => parity (f.1 (-1))) (by
    rintro f g ⟨a,ha⟩
    rw [ha (-1)]
    change parity (f.1 (-1))=parity (a⁻¹*f.1 (-1)*a)
    simp [mul_comm])

def basis (n : ℕ) : A := Multiplicative.ofAdd (fun k => if k=n then 1 else 0)
def classes (n : ℕ) : H1 B := Quot.mk _ (cocycle (basis n))

lemma invariant_classes (n k : ℕ) : (invariant (classes n)).toAdd k=if k=n then 1 else 0 := by
  simp [invariant,classes,cocycle,parity,reflection,basis]

lemma classes_injective : Function.Injective classes := by
  intro n m h
  by_contra hnm
  have hh := congrArg (fun c => (invariant c).toAdd n) h
  rw [invariant_classes,invariant_classes] at hh
  simp [hnm] at hh

instance infiniteH1B : Infinite (H1 B) := Infinite.of_injective classes classes_injective

end CohomExample

open CohomExample in
theorem OMA.solution : type_of% @OMA.S_mo_282938.main := by
  refine ⟨G,inferInstance,inferInstance,A,B,G,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,
    (SemidirectProduct.inl : A →* B),(SemidirectProduct.rightHom : B →* G),
    ?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro g a
    rfl
  · intro g b
    rfl
  · exact SemidirectProduct.inl_injective
  · exact SemidirectProduct.range_inl_eq_ker_rightHom
  · exact SemidirectProduct.rightHom_surjective
  · exact finiteH1A
  · exact finiteH1G
  · exact infiniteH1B
