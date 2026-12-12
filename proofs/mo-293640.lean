import OMAStatements.S_mo_293640

/-!
# Testing a change of pairing by the regular coaction

Source: https://mathoverflow.net/questions/293640
Credit: @czm111111

The second counit law makes contraction on the regular comodule
faithful. It suffices to test the order of convolution on that one
object. For the obstruction we construct the function Hopf algebra
and verify its axioms using evaluations.
-/

noncomputable section
namespace OMA.DualSide

open OMA.S_mo_293640 Coalgebra
open scoped TensorProduct

universe u
section
variable {k H A : Type u} [Field k] [Ring H] [Algebra k H] [Ring A] [Algebra k A]

lemma pure_slice (f : H →ₗ[k] k) (x : H) (a : A) :
    slice f (x ⊗ₜ[k] a) = f x • a := by
  simp [slice]

lemma slice_assoc (f g : H →ₗ[k] k) (z : H ⊗[k] H) (a : A) :
    slice g (slice f (TensorProduct.assoc k H H A (z ⊗ₜ[k] a))) =
      g (slice f z) • a := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [TensorProduct.assoc_tmul, pure_slice, map_smul, pure_slice, pure_slice, map_smul,
      smul_assoc]
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy, add_smul]

lemma slice_left (d : H →ₗ[k] H ⊗[k] H) (f g : H →ₗ[k] k) (z : H ⊗[k] A) :
    slice g (slice f (TensorProduct.assoc k H H A (d.rTensor A z))) =
      slice (g.comp ((slice f).comp d)) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rw [LinearMap.rTensor_tmul, slice_assoc, pure_slice]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]

lemma slice_right (ρ : A →ₐ[k] H ⊗[k] A) (f g : H →ₗ[k] k) (z : H ⊗[k] A) :
    slice g (slice f (ρ.toLinearMap.lTensor H z)) = act ρ g (slice f z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rw [LinearMap.lTensor_tmul, pure_slice, map_smul, pure_slice, map_smul]; rfl
  | add x y hx hy => simp only [map_add, hx, hy]

lemma reverse_order [Coalgebra k H] (ρ : A →ₐ[k] H ⊗[k] A) (hr : Coacts ρ)
    (f g : H →ₗ[k] k) (a : A) :
    act ρ (conv f g) a = act ρ g (act ρ f a) := by
  change slice (g.comp ((slice f).comp (comul (R := k)))) (ρ a) =
    act ρ g (slice f (ρ a))
  rw [← slice_left, hr.2, slice_right]

lemma slice_product (T : H →ₐ[k] H) (f : H →ₗ[k] k) {n : ℕ} (g h : Fin n → H →ₗ[k] k)
    (he : ∀ x y, f (x * y) = ∑ i, g i x * h i y) (z w : H ⊗[k] A) :
    slice (f.comp T.toLinearMap) (z * w) =
      ∑ i, slice ((g i).comp T.toLinearMap) z * slice ((h i).comp T.toLinearMap) w := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [add_mul, map_add, hx, hy, Finset.sum_add_distrib]
  | tmul x a =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add y z hy hz => simp only [mul_add, map_add, hy, hz, Finset.sum_add_distrib]
    | tmul y b =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, pure_slice, LinearMap.comp_apply,
        AlgHom.toLinearMap_apply, map_mul, he, Finset.sum_smul, smul_mul_assoc,
        mul_smul_comm, smul_smul]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (g i (T x))]

lemma sufficient [Coalgebra k H] (T : H →ₐ[k] H) (h : Reverses T)
    (ρ : A →ₐ[k] H ⊗[k] A) (hr : Coacts ρ) : LeftLaws ρ T := by
  refine ⟨fun a => ?_, fun f g a => ?_, fun f => ?_, fun f n g h he a b => ?_⟩
  · rw [h.1, hr.1]
  · rw [h.2, reverse_order ρ hr]
  · change slice (f.comp T.toLinearMap) (ρ 1) = _
    rw [map_one, Algebra.TensorProduct.one_def, pure_slice, LinearMap.comp_apply,
      AlgHom.toLinearMap_apply, map_one]
  · change slice (f.comp T.toLinearMap) (ρ (a * b)) = _
    rw [map_mul]
    exact slice_product T f g h he (ρ a) (ρ b)

end

section
variable {k H A : Type u} [Field k] [Ring H] [Bialgebra k H] [Ring A] [Algebra k A]

lemma regular : Coacts (Bialgebra.comulAlgHom k H) := by
  refine ⟨?_, fun x => coassoc_apply x⟩
  intro a
  change TensorProduct.lid k H (counit.rTensor H (comul a)) = a
  rw [rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

lemma recover (f : H →ₗ[k] k) (x : H) :
    counit (act (Bialgebra.comulAlgHom k H) f x) = f x := by
  have h (z : H ⊗[k] H) : counit (R := k) (slice f z) =
      f (TensorProduct.rid k H (counit.lTensor H z)) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      rw [pure_slice, map_smul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul]
      exact mul_comm _ _
  change counit (R := k) (slice f (comul x)) = _
  rw [h, lTensor_counit_comul, TensorProduct.rid_tmul, one_smul]

lemma necessary (T : H →ₐ[k] H) (h : AlwaysLeft T) : Reverses T := by
  have hl := h H (Bialgebra.comulAlgHom k H) regular
  constructor
  · ext a
    rw [← recover ((counit (R := k)).comp T.toLinearMap) a, hl.1]
  · intro f g
    ext a
    rw [← recover ((conv f g).comp T.toLinearMap) a, hl.2.1,
      ← reverse_order _ regular, recover]

lemma criterion (T : H →ₐ[k] H) : AlwaysLeft T ↔ Reverses T :=
  ⟨necessary T, fun ht _ _ _ ρ => sufficient T ht ρ⟩

lemma original : AlwaysLeft (AlgHom.id k H) ↔
    ∀ f g : H →ₗ[k] k, conv f g = conv g f :=
  (criterion _).trans ⟨fun ht => ht.2, fun h => ⟨rfl, h⟩⟩

lemma trivial_pair :
    ∃ ρ : A →ₐ[k] H ⊗[k] A, Coacts ρ ∧ LeftLaws ρ (AlgHom.id k H) := by
  let ρ : A →ₐ[k] H ⊗[k] A := Algebra.TensorProduct.includeRight
  have he (f : H →ₗ[k] k) (a : A) : act ρ f a = f 1 • a := pure_slice _ _ _
  have h : Coacts ρ := by
    refine ⟨fun a => by rw [he, Bialgebra.counit_one, one_smul], fun a => ?_⟩
    change TensorProduct.assoc k H H A (comul.rTensor A (1 ⊗ₜ[k] a)) =
      ρ.toLinearMap.lTensor H (1 ⊗ₜ[k] a)
    rw [LinearMap.rTensor_tmul, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
      TensorProduct.assoc_tmul, LinearMap.lTensor_tmul]
    rfl
  refine ⟨ρ, h, h.1, ?_, fun f => he f 1, ?_⟩
  · intro f g a
    change act ρ (conv f g) a = act ρ f (act ρ g a)
    rw [reverse_order _ h, he, he, he, he, smul_comm]
  · intro f n g h' he' a b
    change slice (f.comp (AlgHom.id k H).toLinearMap) (ρ (a * b)) = _
    rw [map_mul]
    exact slice_product _ _ _ _ he' _ _

end

/- Construct the finite function Hopf algebra. -/
section
variable {P : Type} [Fintype P] [DecidableEq P]
  {B : Type} [Ring B] [Algebra ℚ B]

def ev (i : P) : (P → ℚ) →ₗ[ℚ] ℚ := LinearMap.proj i

def coords (P B : Type) [Fintype P] [DecidableEq P] [Ring B] [Algebra ℚ B] :
    (P → ℚ) ⊗[ℚ] B ≃ₐ[ℚ] (P → B) :=
  (Algebra.TensorProduct.comm ℚ _ _).trans (Algebra.TensorProduct.piScalarRight ℚ ℚ B P)

lemma read_first (z : (P → ℚ) ⊗[ℚ] B) (i : P) :
    slice (ev i) z = coords P B z i := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => rw [pure_slice]; rfl
  | add x y hx hy => rw [map_add, map_add, Pi.add_apply, hx, hy]

lemma detect {x y : (P → ℚ) ⊗[ℚ] B}
    (h : ∀ i, slice (ev i) x = slice (ev i) y) : x = y := by
  apply (coords P B).injective
  funext i
  rw [← read_first, ← read_first, h]

variable [Group P]

def delta : (P → ℚ) →ₐ[ℚ] (P → ℚ) ⊗[ℚ] (P → ℚ) :=
  (coords P (P → ℚ)).symm.toAlgHom.comp
    { toFun := fun a i j => a (i * j)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }

lemma eval_delta (x : P → ℚ) (i j : P) :
    slice (ev i) (delta x) j = x (i * j) := by
  rw [read_first]
  change coords P (P → ℚ) ((coords P (P → ℚ)).symm _) i j = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

lemma delta_assoc (x : P → ℚ) :
    TensorProduct.assoc ℚ _ _ _ ((delta.toLinearMap.rTensor (P → ℚ)) (delta x)) =
      delta.toLinearMap.lTensor (P → ℚ) (delta x) := by
  apply detect
  intro i
  apply detect
  intro j
  rw [slice_left, slice_right]
  have he : (ev j).comp ((slice (ev i)).comp delta.toLinearMap) = ev (i * j) := by
    apply LinearMap.ext
    intro a
    exact eval_delta a i j
  rw [he]
  funext t
  change slice (ev (i * j)) (delta x) t =
    slice (ev j) (delta (slice (ev i) (delta x))) t
  rw [eval_delta, eval_delta, eval_delta, mul_assoc]

lemma delta_counit_left (x : P → ℚ) :
    (ev (1 : P)).rTensor _ (delta x) = 1 ⊗ₜ[ℚ] x := by
  apply (TensorProduct.lid ℚ (P → ℚ)).injective
  rw [TensorProduct.lid_tmul, one_smul]
  funext i
  change slice (ev 1) (delta x) i = x i
  rw [eval_delta, one_mul]

lemma delta_counit_right (x : P → ℚ) :
    (ev (1 : P)).lTensor _ (delta x) = x ⊗ₜ[ℚ] 1 := by
  have ha (z : (P → ℚ) ⊗[ℚ] (P → ℚ)) (i : P) :
      TensorProduct.rid ℚ _ ((ev (1 : P)).lTensor _ z) i =
        slice (ev i) z 1 := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
    | tmul a b =>
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, pure_slice]
      exact mul_comm (b 1) (a i)
  apply (TensorProduct.rid ℚ (P → ℚ)).injective
  rw [TensorProduct.rid_tmul, one_smul]
  funext i
  rw [ha, eval_delta, mul_one]

abbrev funCoalgebra (P : Type) [Group P] [Fintype P] [DecidableEq P] :
    Coalgebra ℚ (P → ℚ) where
  comul := delta.toLinearMap
  counit := ev 1
  coassoc := LinearMap.ext delta_assoc
  rTensor_counit_comp_comul := LinearMap.ext delta_counit_left
  lTensor_counit_comp_comul := LinearMap.ext delta_counit_right

abbrev funBialgebra (P : Type) [Group P] [Fintype P] [DecidableEq P] :
    Bialgebra ℚ (P → ℚ) := by
  letI := funCoalgebra P
  exact Bialgebra.mk' ℚ (P → ℚ) rfl (fun {_ _} => rfl)
    (map_one (delta (P := P))) (fun {_ _} => map_mul (delta (P := P)) _ _)

end

section
variable {P : Type} [Group P]

def invArg : (P → ℚ) →ₗ[ℚ] (P → ℚ) where
  toFun a i := a i⁻¹
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma antipode_left (z : (P → ℚ) ⊗[ℚ] (P → ℚ)) (i : P) :
    LinearMap.mul' ℚ _ (invArg.rTensor _ z) i = slice (ev i⁻¹) z i := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul x y => rw [LinearMap.rTensor_tmul, pure_slice]; rfl

lemma antipode_right (z : (P → ℚ) ⊗[ℚ] (P → ℚ)) (i : P) :
    LinearMap.mul' ℚ _ (invArg.lTensor _ z) i = slice (ev i) z i⁻¹ := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, Pi.add_apply, hx, hy]
  | tmul x y => rw [LinearMap.lTensor_tmul, pure_slice]; rfl

variable [Fintype P] [DecidableEq P]

abbrev funHopf (P : Type) [Group P] [Fintype P] [DecidableEq P] :
    HopfAlgebra ℚ (P → ℚ) := by
  letI := funBialgebra P
  refine { antipode := invArg
           mul_antipode_rTensor_comul := ?_
           mul_antipode_lTensor_comul := ?_ }
  · apply LinearMap.ext
    intro x
    funext i
    change LinearMap.mul' ℚ _ (invArg.rTensor _ (delta x)) i = x 1
    rw [antipode_left, eval_delta, inv_mul_cancel]
  · apply LinearMap.ext
    intro x
    funext i
    change LinearMap.mul' ℚ _ (invArg.lTensor _ (delta x)) i = x 1
    rw [antipode_right, eval_delta, mul_inv_cancel]

set_option maxHeartbeats 800000 in
lemma counter (i j : P) (hne : i * j ≠ j * i) :
    letI := funCoalgebra P
    ∃ (ρ : (P → ℚ) →ₐ[ℚ] (P → ℚ) ⊗[ℚ] (P → ℚ)), Coacts ρ ∧
      ∃ (f g : (P → ℚ) →ₗ[ℚ] ℚ) (a : P → ℚ), act ρ (conv f g) a ≠ act ρ f (act ρ g a) := by
  let _ := funCoalgebra P
  let _ := funBialgebra P
  let ρ := Bialgebra.comulAlgHom ℚ (P → ℚ)
  have hr : Coacts ρ := regular (k := ℚ) (H := P → ℚ)
  let a : P → ℚ := fun t => if t = i * j then 1 else 0
  refine ⟨ρ, hr, ev i, ev j, a, ?_⟩
  rw [reverse_order ρ hr]
  intro he
  have h := congrFun he 1
  change slice (ev j) (delta (slice (ev i) (delta a))) 1 =
    slice (ev i) (delta (slice (ev j) (delta a))) 1 at h
  rw [eval_delta, eval_delta, eval_delta, eval_delta, mul_one, mul_one] at h
  simp [a, Ne.symm hne] at h

end

end OMA.DualSide

open OMA.S_mo_293640 OMA.DualSide

set_option maxHeartbeats 700000 in
theorem OMA.solution : type_of% @OMA.S_mo_293640.main := by
  constructor
  · intro k H _ _ _ _
    exact ⟨criterion, original, fun _ _ _ => ⟨reverse_order, trivial_pair⟩⟩
  · let i : G := Equiv.swap 0 1
    let j : G := Equiv.swap 1 2
    have h : i * j ≠ j * i := by
      intro h
      have hh := DFunLike.congr_fun h (0 : Fin 3)
      change i (j 0) = j (i 0) at hh
      revert hh
      decide
    refine ⟨funHopf G, ⟨ev, fun _ _ => rfl, ?_⟩, counter i j h⟩
    exact fun a x y => eval_delta a x y

end
