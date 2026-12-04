import OMAStatements.S_mo_365454

open OMA.S_mo_365454
open CategoryTheory MonoidAlgebra TensorProduct
open scoped TensorProduct

namespace OMA.Mo365454

variable {k : Type*} [Field k]

noncomputable def ev {I : Type*} (i : I) : (I → k) →ₐ[k] k :=
  Pi.evalAlgHom k (fun _ => k) i

@[simp] lemma ev_apply {I : Type*} (i : I) (f : I → k) : ev i f = f i := rfl

noncomputable def pair {A B C : Type*} [Semiring A] [Semiring B] [CommSemiring C]
    [Algebra k A] [Algebra k B] [Algebra k C] (f : A →ₐ[k] C) (g : B →ₐ[k] C) :
    A ⊗[k] B →ₐ[k] C :=
  Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _)

@[simp] lemma pair_tmul {A B C : Type*} [Semiring A] [Semiring B] [CommSemiring C]
    [Algebra k A] [Algebra k B] [Algebra k C] (f : A →ₐ[k] C) (g : B →ₐ[k] C)
    (a : A) (b : B) : pair f g (a ⊗ₜ[k] b) = f a * g b :=
  Algebra.TensorProduct.lift_tmul ..

lemma pair_map {A B C D E : Type*} [Semiring A] [Semiring B] [Semiring C] [Semiring D]
    [CommSemiring E] [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k D] [Algebra k E]
    (f : A →ₐ[k] C) (g : B →ₐ[k] D) (p : C →ₐ[k] E) (q : D →ₐ[k] E) (z : A ⊗[k] B) :
    pair p q (Algebra.TensorProduct.map f g z) = pair (p.comp f) (q.comp g) z := by
  change ((pair p q).comp (Algebra.TensorProduct.map f g)) z = _
  congr 1
  apply Algebra.TensorProduct.ext'
  intro a b
  simp

lemma pair_post {A B C D : Type*} [Semiring A] [Semiring B] [CommSemiring C] [CommSemiring D]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k D]
    (f : A →ₐ[k] C) (g : B →ₐ[k] C) (p : C →ₐ[k] D) (z : A ⊗[k] B) :
    p (pair f g z) = pair (p.comp f) (p.comp g) z := by
  change (p.comp (pair f g)) z = _
  congr 1
  apply Algebra.TensorProduct.ext'
  intro a b
  simp

lemma pair_assoc {A B C : Type*} [Semiring A] [Semiring B] [Semiring C]
    [Algebra k A] [Algebra k B] [Algebra k C]
    (p : A →ₐ[k] k) (q : B →ₐ[k] k) (r : C →ₐ[k] k) (z : (A ⊗[k] B) ⊗[k] C) :
    pair p (pair q r) (Algebra.TensorProduct.assoc k k k A B C z) = pair (pair p q) r z := by
  change ((pair p (pair q r)).comp (Algebra.TensorProduct.assoc k k k A B C).toAlgHom) z = _
  congr 1
  apply Algebra.TensorProduct.ext'
  intro t c
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [mul_assoc]
  | add x y hx hy => simp only [add_tmul, map_add, hx, hy]

noncomputable def er {J A : Type*} [CommSemiring A] [Algebra k A] (j : J) :
    A ⊗[k] (J → k) →ₐ[k] A :=
  pair (AlgHom.id k A) ((Algebra.ofId k A).comp (ev j))

lemma er_sep {J A : Type*} [Finite J] [CommSemiring A] [Algebra k A]
    {x y : A ⊗[k] (J → k)} (h : ∀ j : J, er (k := k) (A := A) j x = er (k := k) (A := A) j y) : x = y := by
  classical
  let := Fintype.ofFinite J
  apply (TensorProduct.piScalarRight k k A J).injective
  funext j
  simp only [TensorProduct.piScalarRight_apply]
  have he (z : A ⊗[k] (J → k)) : (TensorProduct.piScalarRightHom k k A J) z j = er (k := k) (A := A) j z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp [er, TensorProduct.piScalarRightHom_tmul, Algebra.smul_def, mul_comm]
    | add x y hx hy => simp [hx, hy]
  simpa only [he] using h j

lemma pair_er {J A : Type*} [CommSemiring A] [Algebra k A]
    (p : A →ₐ[k] k) (j : J) (z : A ⊗[k] (J → k)) :
    p (er (k := k) (A := A) j z) = pair p (ev j) z := by
  rw [er, pair_post]
  rw [AlgHom.comp_id]
  have hp : p.comp ((Algebra.ofId k A).comp (ev j)) = ev j := by
    apply AlgHom.ext
    intro a
    exact (p.commutes (a j)).trans (by simp)
  rw [hp]

lemma eval_sep {I J : Type*} [Finite J] {x y : (I → k) ⊗[k] (J → k)}
    (h : ∀ i j, pair (ev i) (ev j) x = pair (ev i) (ev j) y) : x = y := by
  apply er_sep
  intro j
  funext i
  change ev i (er (k := k) (A := I → k) j x) = ev i (er (k := k) (A := I → k) j y)
  simpa only [pair_er] using h i j

noncomputable def coords (I J : Type*) [Finite J] :
    ((I → k) ⊗[k] (J → k)) ≃ₐ[k] (J → I → k) := by
  classical
  letI := Fintype.ofFinite J
  let e := TensorProduct.piScalarRight k k (I → k) J
  have he (z : (I → k) ⊗[k] (J → k)) (j : J) : e z j = er (k := k) (A := I → k) j z := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp [e, er, TensorProduct.piScalarRight_apply, TensorProduct.piScalarRightHom_tmul,
        Algebra.smul_def, mul_comm]
    | add x y hx hy => simp [hx, hy]
  let E := AlgHom.pi (fun j : J => er (k := k) (A := I → k) j)
  have he' : ⇑E = ⇑e := funext (fun z => funext (fun j => (he z j).symm))
  exact AlgEquiv.ofBijective E (by rw [he']; exact e.bijective)

lemma coords_apply {I J : Type*} [Finite J] (z : (I → k) ⊗[k] (J → k)) (i : I) (j : J) :
    coords (k := k) I J z j i = pair (ev i) (ev j) z :=
  pair_er (ev i) j z

variable {G : Type*} [Group G] [Finite G]

noncomputable def delta : (G → k) →ₐ[k] (G → k) ⊗[k] (G → k) :=
  (coords (k := k) G G).symm.toAlgHom.comp (AlgHom.pi (fun j : G => AlgHom.pi (fun i : G => ev (i * j))))

@[simp] lemma pair_delta (f : G → k) (i j : G) : pair (ev i) (ev j) (delta (k := k) f) = f (i * j) := by
  rw [← coords_apply]
  exact congrFun (congrFun ((coords (k := k) G G).apply_symm_apply _) j) i

lemma triple_sep {I J L : Type*} [Finite J] [Finite L]
    {x y : (I → k) ⊗[k] ((J → k) ⊗[k] (L → k))}
    (h : ∀ i j l, pair (ev i) (pair (ev j) (ev l)) x = pair (ev i) (pair (ev j) (ev l)) y) :
    x = y := by
  let e := Algebra.TensorProduct.assoc k k k (I → k) (J → k) (L → k)
  apply e.symm.injective
  apply er_sep
  intro l
  apply eval_sep
  intro i j
  rw [pair_er, pair_er, ← pair_assoc, ← pair_assoc]
  simpa [e] using h i j l

lemma delta_comp (i j : G) :
    (pair (ev (k := k) i) (ev j)).comp delta = ev (i * j) := by
  apply AlgHom.ext
  intro f
  exact pair_delta (k := k) f i j

lemma pair_lid {I : Type*} (i : I) (z : k ⊗[k] (I → k)) :
    pair (AlgHom.id k k) (ev i) z = ev i (Algebra.TensorProduct.lid k (I → k) z) := by
  change _ = ((ev i).comp (Algebra.TensorProduct.lid k (I → k)).toAlgHom) z
  congr 1
  apply Algebra.TensorProduct.ext'
  intro a b
  simp [Algebra.smul_def]

lemma pair_rid {I : Type*} (i : I) (z : (I → k) ⊗[k] k) :
    pair (ev i) (AlgHom.id k k) z = ev i (Algebra.TensorProduct.rid k k (I → k) z) := by
  change _ = ((ev i).comp (Algebra.TensorProduct.rid k k (I → k)).toAlgHom) z
  congr 1
  apply Algebra.TensorProduct.ext'
  intro a b
  simp [Algebra.smul_def, mul_comm]

noncomputable instance functionsBialgebra : Bialgebra k (G → k) :=
  Bialgebra.ofAlgHom delta (ev 1)
    (by
      apply AlgHom.ext
      intro f
      apply triple_sep
      intro i j l
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, pair_assoc, pair_map, delta_comp,
        AlgHom.comp_id, pair_delta, mul_assoc])
    (by
      apply AlgHom.ext
      intro f
      apply (Algebra.TensorProduct.lid k (G → k)).injective
      funext i
      change ev i _ = ev i _
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.lid_symm_apply]
      refine (pair_lid i _).symm.trans (?_ : pair (AlgHom.id k k) (ev i) _ = _)
      refine Eq.trans ?_ (pair_lid i _)
      rw [pair_map]
      change pair (ev (1 : G)) (ev i) (delta (k := k) f) = _
      simp)
    (by
      apply AlgHom.ext
      intro f
      apply (Algebra.TensorProduct.rid k k (G → k)).injective
      funext i
      change ev i _ = ev i _
      simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Algebra.TensorProduct.rid_symm_apply]
      refine (pair_rid i _).symm.trans (?_ : pair (ev i) (AlgHom.id k k) _ = _)
      refine Eq.trans ?_ (pair_rid i _)
      rw [pair_map]
      change pair (ev i) (ev (1 : G)) (delta (k := k) f) = _
      simp)

noncomputable instance (priority := 2000) functionsCoalgebraStruct : CoalgebraStruct k (G → k) :=
  functionsBialgebra.toCoalgebra.toCoalgebraStruct

noncomputable def invFun : (G → k) →ₐ[k] (G → k) :=
  AlgHom.pi (fun i : G => ev i⁻¹)

lemma ev_mul' {I : Type*} (i : I) (z : (I → k) ⊗[k] (I → k)) :
    ev i (LinearMap.mul' k (I → k) z) = pair (ev i) (ev i) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [LinearMap.mul'_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

lemma tensor_map_alg {A B C D : Type*} [Semiring A] [Semiring B] [Semiring C] [Semiring D]
    [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k D]
    (f : A →ₐ[k] C) (g : B →ₐ[k] D) (z : A ⊗[k] B) :
    TensorProduct.map f.toLinearMap g.toLinearMap z = Algebra.TensorProduct.map f g z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp
  | add x y hx hy => simp only [map_add, hx, hy]

noncomputable instance functionsHopf : HopfAlgebra k (G → k) := by
  refine HopfAlgebra.ofConvInverse invFun.toLinearMap ?_ ?_
  all_goals
    apply WithConv.ext
    apply LinearMap.ext
    intro f
    funext i
    change ev i _ = ev i _
    simp only [LinearMap.comp_apply, ev_mul']
  · change pair (ev i) (ev i)
      (TensorProduct.map invFun.toLinearMap (AlgHom.id k (G → k)).toLinearMap (delta (k := k) f)) = f 1
    rw [tensor_map_alg, pair_map]
    change pair (ev i⁻¹) (ev i) (delta (k := k) f) = f 1
    simp
  · change pair (ev i) (ev i)
      (TensorProduct.map (AlgHom.id k (G → k)).toLinearMap invFun.toLinearMap (delta (k := k) f)) = f 1
    rw [tensor_map_alg, pair_map]
    change pair (ev i) (ev i⁻¹) (delta (k := k) f) = f 1
    simp

noncomputable def pull {H : Type*} [Group H] [Finite H] (f : H →* G) :
    (G → k) →ₐc[k] (H → k) :=
  BialgHom.ofAlgHom (AlgHom.pi (fun i : H => ev (f i)))
    (by
      apply AlgHom.ext
      intro a
      change a (f 1) = a 1
      rw [map_one])
    (by
      apply AlgHom.ext
      intro a
      apply eval_sep
      intro i j
      change pair (ev i) (ev j) (Algebra.TensorProduct.map _ _ (delta (k := k) a)) =
        pair (ev i) (ev j) (delta (k := k) (fun h => a (f h)))
      rw [pair_map]
      change pair (ev (f i)) (ev (f j)) (delta (k := k) a) = _
      simp [map_mul])

universe u

abbrev C2 := ULift.{u} (Multiplicative (Fin 2))

def t : C2.{u} := ⟨Multiplicative.ofAdd 1⟩

lemma t_ne : t.{u} ≠ 1 := by
  intro h
  have he := congrArg (fun x : C2.{u} => Multiplicative.toAdd x.down) h
  exact (by decide : (1 : Fin 2) ≠ 0) he

lemma t_sq : t.{u} * t = 1 := rfl

lemma two_cases (i : C2.{u}) : i = 1 ∨ i = t := by
  have hi : Multiplicative.toAdd i.down = 0 ∨ Multiplicative.toAdd i.down = 1 := by
    generalize Multiplicative.toAdd i.down = j
    fin_cases j <;> decide
  rcases i with ⟨i⟩
  rcases hi with h | h
  · exact Or.inl (congrArg (fun x : Fin 2 => ULift.up (Multiplicative.ofAdd x)) h)
  · exact Or.inr (congrArg (fun x : Fin 2 => ULift.up (Multiplicative.ofAdd x)) h)

noncomputable def sign (a i : C2.{u}) : k :=
  if a = 1 then 1 else if i = 1 then 1 else -1

@[simp] lemma sign_one_left (i : C2.{u}) : sign (k := k) 1 i = 1 := by simp [sign]
@[simp] lemma sign_one_right (a : C2.{u}) : sign (k := k) a 1 = 1 := by simp [sign]
@[simp] lemma sign_tt : sign (k := k) t.{u} t = -1 := by simp [sign, t_ne]

lemma sign_mul_left (a b i : C2.{u}) :
    sign (k := k) (a * b) i = sign (k := k) a i * sign (k := k) b i := by
  rcases two_cases a with rfl | rfl <;> rcases two_cases b with rfl | rfl <;>
    rcases two_cases i with rfl | rfl <;> simp [t_sq]

lemma sign_swap (a b : C2.{u}) : sign (k := k) a b = sign (k := k) b a := by
  rcases two_cases a with rfl | rfl <;> rcases two_cases b with rfl | rfl <;> simp

lemma sign_mul_right (a i j : C2.{u}) :
    sign (k := k) a (i * j) = sign (k := k) a i * sign (k := k) a j := by
  rw [sign_swap a (i * j), sign_mul_left, sign_swap i a, sign_swap j a]

noncomputable def signHom : C2.{u} →* (C2.{u} → k) where
  toFun := sign
  map_one' := funext sign_one_left
  map_mul' a b := funext (sign_mul_left a b)

noncomputable def fourierAlg : MonoidAlgebra k C2.{u} →ₐ[k] (C2.{u} → k) :=
  MonoidAlgebra.lift k (C2.{u} → k) C2.{u} signHom

@[simp] lemma fourier_single (a i : C2.{u}) (r : k) :
    fourierAlg (k := k) (MonoidAlgebra.single a r) i = r * sign a i := by
  rw [fourierAlg, lift_single]
  rfl

lemma c2_expand (x : MonoidAlgebra k C2.{u}) :
    x = MonoidAlgebra.single 1 (x.coeff 1) + MonoidAlgebra.single t (x.coeff t) := by
  ext i
  rcases two_cases i with rfl | rfl <;>
    simp [t_ne, Ne.symm t_ne]

lemma fourier_bijective [CharZero k] : Function.Bijective (fourierAlg (k := k) : MonoidAlgebra k C2.{u} →ₐ[k] (C2.{u} → k)) := by
  constructor
  · intro x y h
    have h1 := congrFun h 1
    have ht := congrFun h t
    rw [c2_expand x, c2_expand y] at h1 ht ⊢
    simp [map_add, Pi.add_apply] at h1 ht
    have e1 : x.coeff 1 = y.coeff 1 := by linear_combination (h1 + ht) / 2
    have et : x.coeff t = y.coeff t := by linear_combination (h1 - ht) / 2
    rw [e1, et]
  · intro f
    refine ⟨MonoidAlgebra.single 1 ((f 1 + f t) / 2) +
      MonoidAlgebra.single t ((f 1 - f t) / 2), ?_⟩
    funext i
    rcases two_cases i with rfl | rfl <;> simp [map_add, Pi.add_apply] <;> ring

lemma comul_single_scalar {M : Type*} [Monoid M] (a : M) (r : k) :
    Coalgebra.comul (R := k) (MonoidAlgebra.single a r : MonoidAlgebra k M) =
      MonoidAlgebra.single a r ⊗ₜ[k] MonoidAlgebra.single a 1 := by
  rw [MonoidAlgebra.comul_single]
  change TensorProduct.map _ _ (Coalgebra.comul (R := k) r) = _
  have h : Coalgebra.comul (R := k) r = 1 ⊗ₜ[k] r := rfl
  rw [h, TensorProduct.map_tmul]
  change MonoidAlgebra.single a 1 ⊗ₜ[k] MonoidAlgebra.single a r = _
  have hr : MonoidAlgebra.single a r = r • (MonoidAlgebra.single a 1 : MonoidAlgebra k M) := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [hr, tmul_smul, smul_tmul']

noncomputable def fourier : MonoidAlgebra k C2.{u} →ₐc[k] (C2.{u} → k) :=
  BialgHom.ofAlgHom (fourierAlg (k := k) : MonoidAlgebra k C2.{u} →ₐ[k] (C2.{u} → k))
    (by
      apply AlgHom.ext
      intro x
      rw [c2_expand x]
      simp only [map_add]
      congr 1 <;>
        change fourierAlg (k := k) (MonoidAlgebra.single _ _) 1 = _ <;>
        simp)
    (by
      apply AlgHom.ext
      intro x
      rw [c2_expand x]
      simp only [map_add]
      congr 1 <;>
        apply eval_sep <;> intro i j <;>
        simp only [AlgHom.comp_apply] <;>
        rw [show ∀ z : MonoidAlgebra k C2.{u},
            Bialgebra.comulAlgHom k _ z = Coalgebra.comul (R := k) z from fun _ => rfl,
          comul_single_scalar, Algebra.TensorProduct.map_tmul, pair_tmul] <;>
        change _ = pair (ev i) (ev j) (delta (k := k) _) <;>
        simp [sign_mul_right, mul_assoc])

noncomputable def fourierEquiv [CharZero k] : MonoidAlgebra k C2.{u} ≃ₐc[k] (C2.{u} → k) :=
  BialgEquiv.ofBijective fourier fourier_bijective

lemma algebra_cross {M : Type*} [Group M] (p q : MonoidAlgebra k M →ₐ[k] k)
    (z : MonoidAlgebra k M) :
    pair p q (Coalgebra.comul (R := k) z) = pair q p (Coalgebra.comul (R := k) z) := by
  induction z using MonoidAlgebra.induction_on with
  | of a =>
    change pair p q (Coalgebra.comul (R := k) (MonoidAlgebra.single a 1)) =
      pair q p (Coalgebra.comul (R := k) (MonoidAlgebra.single a 1))
    rw [comul_single_scalar, pair_tmul, pair_tmul, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_smul, hx]

lemma lifted_comm {M : Type*} [Group M] (f : (G → k) →ₐc[k] MonoidAlgebra k M)
    (p q : MonoidAlgebra k M →ₐ[k] k) (a b : G)
    (hp : p.comp f.toAlgHom = ev a) (hq : q.comp f.toAlgHom = ev b) : a * b = b * a := by
  classical
  by_contra hn
  let x : G → k := fun i => if i = a * b then 1 else 0
  have hc : Algebra.TensorProduct.map f.toAlgHom f.toAlgHom (delta (k := k) x) =
      Coalgebra.comul (R := k) (f x) := by
    rw [← tensor_map_alg]
    exact LinearMap.congr_fun f.toCoalgHom.map_comp_comul x
  have hh : x (a * b) = x (b * a) := calc
    _ = pair (ev a) (ev b) (delta (k := k) x) := (pair_delta x a b).symm
    _ = pair p q (Algebra.TensorProduct.map f.toAlgHom f.toAlgHom (delta (k := k) x)) := by
      rw [pair_map, hp, hq]
    _ = pair q p (Algebra.TensorProduct.map f.toAlgHom f.toAlgHom (delta (k := k) x)) := by
      rw [hc, algebra_cross p q]
    _ = _ := by rw [pair_map, hp, hq, pair_delta]
  have hz : (1 : k) = 0 := by simpa only [x, if_pos rfl, if_neg (Ne.symm hn)] using hh
  exact one_ne_zero hz

abbrev S3 := Equiv.Perm (Fin 3)

def a : S3 := Equiv.swap 0 1
def b : S3 := Equiv.swap 1 2

lemma not_comm : a * b ≠ b * a := by
  intro h
  have h0 := congrArg (fun p : S3 => p 0) h
  exact (by decide : (a * b) 0 ≠ (b * a) 0) h0

def fromC2 (p : S3) (hp : p * p = 1) : C2.{u} →* S3 where
  toFun i := if i = 1 then 1 else p
  map_one' := if_pos rfl
  map_mul' i j := by
    rcases two_cases i with rfl | rfl <;> rcases two_cases j with rfl | rfl <;>
      simp [t_ne, t_sq, hp]

noncomputable def fa [CharZero k] (p : S3) (hp : p * p = 1) :
    (S3 → k) →ₐc[k] MonoidAlgebra k C2.{u} :=
  (fourierEquiv (k := k) : MonoidAlgebra k C2.{u} ≃ₐc[k] (C2.{u} → k)).symm.toBialgHom.comp
    (pull (fromC2 p hp))

noncomputable def testChar : MonoidAlgebra k C2.{u} →ₐ[k] k :=
  (ev t).comp fourierAlg

lemma test_fa [CharZero k] (p : S3) (hp : p * p = 1) (x : S3 → k) :
    testChar (k := k) (fa (k := k) p hp x : MonoidAlgebra k C2.{u}) = x p := by
  let e : MonoidAlgebra k C2.{u} ≃ₐc[k] (C2.{u} → k) := fourierEquiv
  change e (e.symm (pull (k := k) (fromC2 p hp) x)) t = _
  rw [e.apply_symm_apply]
  change x (if t.{u} = 1 then 1 else p) = x p
  simp [t_ne]

lemma no_right {k : Type u} [Field k] [CharZero k] : ¬ (groupHopfAlgebra k).IsRightAdjoint := by
  intro h
  let R := groupHopfAlgebra k
  let adj := Adjunction.ofIsRightAdjoint R
  let X := HopfAlgCat.of k (S3 → k)
  let Y := GrpCat.of C2.{u}
  let Z := GrpCat.of (C2.{u} × C2.{u})
  let p1 : Z ⟶ Y := GrpCat.ofHom (MonoidHom.fst _ _)
  let p2 : Z ⟶ Y := GrpCat.ofHom (MonoidHom.snd _ _)
  have ha : a * a = 1 := Equiv.swap_mul_self _ _
  have hb : b * b = 1 := Equiv.swap_mul_self _ _
  let f1 : X ⟶ R.obj Y := HopfAlgCat.ofHom (fa a ha)
  let f2 : X ⟶ R.obj Y := HopfAlgCat.ofHom (fa b hb)
  let g1 := (adj.homEquiv X Y).symm f1
  let g2 := (adj.homEquiv X Y).symm f2
  let g : R.leftAdjoint.obj X ⟶ Z := GrpCat.ofHom (g1.hom.prod g2.hom)
  let f := adj.homEquiv X Z g
  have hp1 : g ≫ p1 = g1 := rfl
  have hp2 : g ≫ p2 = g2 := rfl
  have hf1 : f ≫ R.map p1 = f1 := by
    rw [← adj.homEquiv_naturality_right g p1, hp1]
    exact (adj.homEquiv X Y).apply_symm_apply f1
  have hf2 : f ≫ R.map p2 = f2 := by
    rw [← adj.homEquiv_naturality_right g p2, hp2]
    exact (adj.homEquiv X Y).apply_symm_apply f2
  let P := testChar.comp (mapDomainBialgHom k (MonoidHom.fst C2.{u} C2.{u})).toAlgHom
  let Q := testChar.comp (mapDomainBialgHom k (MonoidHom.snd C2.{u} C2.{u})).toAlgHom
  apply not_comm
  apply lifted_comm f.toBialgHom P Q
  · apply AlgHom.ext
    intro x
    change testChar (k := k) ((f ≫ R.map p1).toBialgHom x) = x a
    rw [hf1]
    exact test_fa a ha x
  · apply AlgHom.ext
    intro x
    change testChar (k := k) ((f ≫ R.map p2).toBialgHom x) = x b
    rw [hf2]
    exact test_fa b hb x

end OMA.Mo365454

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365454.main) := by
  intro h
  let K := ULift ℚ
  have hk := h K
  let : CharZero K := ⟨by
    intro m n e
    exact Nat.cast_injective (R := ℚ) (congrArg ULift.down e)⟩
  exact OMA.Mo365454.no_right hk
