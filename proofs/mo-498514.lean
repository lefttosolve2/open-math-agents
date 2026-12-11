import OMAStatements.S_mo_498514

open OMA.S_mo_498514

namespace OMA.P_mo_498514

section TensorHomAdjunction

/-- View an element of `(rightModHom P V).obj X` as a `k`-linear map `P.obj X →ₗ[k] V`. -/
private abbrev asLin {k : Type 0} [Field k] {C : KLinCat k} {P : RightMod C}
    {V : Type 0} [AddCommGroup V] [Module k V] {X : C.Obj}
    (f : (rightModHom P V).obj X) : P.obj X →ₗ[k] V := f

/-- Evaluation of formal balanced-tensor expressions `BTExpr P Q` into `V` induced by a
morphism of left `C`-modules `φ : Q → Hom_k(P(-), V)`. -/
private def btEval {k : Type 0} [Field k] {C : KLinCat k}
    {P : RightMod C} {Q : LeftMod C}
    {V : Type 0} [AddCommGroup V] [Module k V]
    (φ : LeftModHom Q (rightModHom P V)) : BTExpr P Q → V
  | .zero => 0
  | .tmul X p q => asLin (φ.app X q) p
  | .add x y => btEval φ x + btEval φ y
  | .neg x => -btEval φ x
  | .smul a x => a • btEval φ x

/-- `btEval φ` respects the coend equivalence relation `BTRel P Q`. -/
private lemma btEval_respects_rel {k : Type 0} [Field k] {C : KLinCat k}
    {P : RightMod C} {Q : LeftMod C}
    {V : Type 0} [AddCommGroup V] [Module k V]
    (φ : LeftModHom Q (rightModHom P V)) {x y : BTExpr P Q}
    (h : BTRel P Q x y) : btEval φ x = btEval φ y := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_congr _ _ ih₁ ih₂ => exact congrArg₂ (· + ·) ih₁ ih₂
  | neg_congr _ ih => exact congrArg (- ·) ih
  | smul_congr a _ ih => exact congrArg (a • ·) ih
  | add_assoc a b c => exact add_assoc (btEval φ a) (btEval φ b) (btEval φ c)
  | zero_add a => exact zero_add (btEval φ a)
  | add_zero a => exact add_zero (btEval φ a)
  | neg_add_cancel a => exact neg_add_cancel (btEval φ a)
  | add_comm a b => exact add_comm (btEval φ a) (btEval φ b)
  | one_smul a => exact one_smul k (btEval φ a)
  | mul_smul a b c => exact mul_smul a b (btEval φ c)
  | smul_zero a => exact smul_zero a
  | smul_add a b c => exact smul_add a (btEval φ b) (btEval φ c)
  | add_smul a b c => exact add_smul a b (btEval φ c)
  | zero_smul a => exact zero_smul k (btEval φ a)
  | tmul_add_left X p₁ p₂ q => exact map_add (asLin (φ.app X q)) p₁ p₂
  | tmul_add_right X p q₁ q₂ =>
    change asLin (φ.app X (q₁ + q₂)) p = asLin (φ.app X q₁) p + asLin (φ.app X q₂) p
    rw [map_add]
    rfl
  | tmul_smul_left X a p q => exact map_smul (asLin (φ.app X q)) a p
  | tmul_smul_right X a p q =>
    change asLin (φ.app X (a • q)) p = a • asLin (φ.app X q) p
    rw [map_smul]
    rfl
  | bal f p q =>
    have hnat := φ.naturality f q
    exact (congrArg (fun (g : (rightModHom P V).obj _) => asLin g p) hnat).symm

/-- Inverse of `tensorHomMap P Q V`, constructed via the universal property of the coend
`BalancedTensor P Q`. -/
private def tensorHomInv {k : Type 0} [Field k] {C : KLinCat k}
    (P : RightMod C) (Q : LeftMod C)
    (V : Type 0) [AddCommGroup V] [Module k V]
    (φ : LeftModHom Q (rightModHom P V)) :
    BalancedTensor P Q →ₗ[k] V where
  toFun := Quot.lift (btEval φ) (fun _ _ h => btEval_respects_rel φ h)
  map_add' x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl
  map_smul' _ x := Quot.inductionOn x fun _ => rfl

private lemma tensorHomMap_bijective {k : Type 0} [Field k] {C : KLinCat k}
    (P : RightMod C) (Q : LeftMod C)
    (V : Type 0) [AddCommGroup V] [Module k V] :
    Function.Bijective (tensorHomMap P Q V) := by
  refine ⟨?_, ?_⟩
  · intro ψ₁ ψ₂ h
    apply LinearMap.ext
    intro t
    refine Quot.inductionOn t fun e => ?_
    induction e with
    | zero => exact (map_zero ψ₁).trans (map_zero ψ₂).symm
    | tmul X p q =>
      exact congrArg (fun (α : LeftModHom Q (rightModHom P V)) => asLin (α.app X q) p) h
    | add x y ihx ihy =>
      let qx : BalancedTensor P Q := Quot.mk _ x
      let qy : BalancedTensor P Q := Quot.mk _ y
      change ψ₁ (qx + qy) = ψ₂ (qx + qy)
      rw [map_add, map_add, ihx, ihy]
    | neg x ihx =>
      let qx : BalancedTensor P Q := Quot.mk _ x
      change ψ₁ (-qx) = ψ₂ (-qx)
      rw [map_neg, map_neg, ihx]
    | smul a x ihx =>
      let qx : BalancedTensor P Q := Quot.mk _ x
      change ψ₁ (a • qx) = ψ₂ (a • qx)
      rw [map_smul, map_smul, ihx]
  · intro φ
    refine ⟨tensorHomInv P Q V φ, ?_⟩
    cases φ with
    | mk app nat =>
      change LeftModHom.mk _ _ = LeftModHom.mk app nat
      congr 1

private lemma tensorHomMap_nat_Q {k : Type 0} [Field k] {C : KLinCat k}
    (P : RightMod C) (Q₁ Q₂ : LeftMod C)
    (V : Type 0) [AddCommGroup V] [Module k V]
    (α : LeftModHom Q₁ Q₂) (ψ : BalancedTensor P Q₂ →ₗ[k] V) :
    tensorHomMap P Q₁ V (ψ.comp (btMapRight P α)) =
      (tensorHomMap P Q₂ V ψ).comp α := by
  change LeftModHom.mk _ _ = LeftModHom.mk _ _
  congr 1

private lemma tensorHomMap_nat_V {k : Type 0} [Field k] {C : KLinCat k}
    (P : RightMod C) (Q : LeftMod C)
    (V W : Type 0) [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (u : V →ₗ[k] W) (ψ : BalancedTensor P Q →ₗ[k] V) :
    tensorHomMap P Q W (u.comp ψ) =
      (rightModHomPostcomp P u).comp (tensorHomMap P Q V ψ) := by
  change LeftModHom.mk _ _ = LeftModHom.mk _ _
  congr 1

end TensorHomAdjunction

section ArrowCategoryCounterexample

/-- Bilinear multiplication `k →ₗ[k] k →ₗ[k] k`. -/
private def kMul (k : Type 0) [Field k] : k →ₗ[k] k →ₗ[k] k where
  toFun a := {
    toFun := fun b => a * b
    map_add' := fun b₁ b₂ => mul_add a b₁ b₂
    map_smul' := fun c b => by
      simp only [smul_eq_mul, RingHom.id_apply]
      exact mul_left_comm a c b
  }
  map_add' a₁ a₂ := LinearMap.ext fun b => add_mul a₁ a₂ b
  map_smul' c a := LinearMap.ext fun b => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
      RingHom.id_apply]
    exact mul_assoc c a b

/-- Hom-spaces of the `k`-linear arrow category `0 → 1` (objects `false = 0`, `true = 1`):
`Hom(0, 0) = Hom(0, 1) = Hom(1, 1) = k`, while `Hom(1, 0) = 0` (`PUnit`). -/
private abbrev arrowHom (k : Type 0) : Bool → Bool → Type 0
  | false, false => k
  | false, true => k
  | true, false => PUnit
  | true, true => k

private instance arrowHomAdd (k : Type 0) [Field k] : ∀ a b : Bool, AddCommGroup (arrowHom k a b)
  | false, false => inferInstanceAs (AddCommGroup k)
  | false, true => inferInstanceAs (AddCommGroup k)
  | true, false => inferInstanceAs (AddCommGroup PUnit)
  | true, true => inferInstanceAs (AddCommGroup k)

private instance arrowHomMod (k : Type 0) [Field k] : ∀ a b : Bool, Module k (arrowHom k a b)
  | false, false => inferInstanceAs (Module k k)
  | false, true => inferInstanceAs (Module k k)
  | true, false => inferInstanceAs (Module k PUnit)
  | true, true => inferInstanceAs (Module k k)

private def arrowId (k : Type 0) [Field k] : ∀ a : Bool, arrowHom k a a
  | false => (1 : k)
  | true => (1 : k)

private def arrowComp (k : Type 0) [Field k] : ∀ {a b c : Bool},
    arrowHom k b c →ₗ[k] arrowHom k a b →ₗ[k] arrowHom k a c
  | false, false, false => kMul k
  | false, false, true => kMul k
  | false, true, true => kMul k
  | true, true, true => kMul k
  | false, true, false => 0
  | true, false, false => 0
  | true, false, true => 0
  | true, true, false => 0

/-- The `k`-linear path category of the quiver `0 → 1`. -/
private def arrowCat (k : Type 0) [Field k] : KLinCat k where
  Obj := Bool
  Hom := arrowHom k
  homAdd := arrowHomAdd k
  homMod := arrowHomMod k
  id := arrowId k
  comp := arrowComp k
  id_comp {a b} f := by
    cases a <;> cases b
    · exact one_mul f
    · exact one_mul f
    · exact rfl
    · exact one_mul f
  comp_id {a b} f := by
    cases a <;> cases b
    · exact mul_one f
    · exact mul_one f
    · exact rfl
    · exact mul_one f
  comp_assoc {a b c d} h g f := by
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp only [arrowComp, kMul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply,
        mul_zero, zero_mul, mul_assoc]

private lemma exists_variance_separation (k : Type 0) [Field k] :
    ∃ (X : KLinCat k) (x y : X.Obj),
      Subsingleton ((diagLeft X).obj (x, y)) ∧
      ¬ Subsingleton ((diagRight X).obj (x, y)) ∧
      ¬ Subsingleton ((dualBimod X).obj (x, y)) := by
  refine ⟨arrowCat k, false, true, ?_, ?_, ?_⟩
  · exact inferInstanceAs (Subsingleton PUnit)
  · intro hsub
    have h01 : (0 : k) = 1 := @Subsingleton.elim k hsub 0 1
    exact zero_ne_one h01
  · intro hsub
    have h01 : (0 : k →ₗ[k] k) = LinearMap.id :=
      @Subsingleton.elim (k →ₗ[k] k) hsub 0 LinearMap.id
    have hev : (0 : k) = 1 := congrArg (fun (f : k →ₗ[k] k) => f 1) h01
    exact zero_ne_one hev

end ArrowCategoryCounterexample

end OMA.P_mo_498514

theorem OMA.solution : type_of% @OMA.S_mo_498514.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k _ C P Q V _ _
    exact OMA.P_mo_498514.tensorHomMap_bijective P Q V
  · intro k _ C P Q₁ Q₂ V _ _ α ψ
    exact OMA.P_mo_498514.tensorHomMap_nat_Q P Q₁ Q₂ V α ψ
  · intro k _ C P Q V W _ _ _ _ u ψ
    exact OMA.P_mo_498514.tensorHomMap_nat_V P Q V W u ψ
  · intro k _ X
    exact OMA.P_mo_498514.tensorHomMap_bijective (diagRight X) (diagLeft X) k
  · intro k _
    exact OMA.P_mo_498514.exists_variance_separation k
