import OMAStatements.S_mo_498514

open OMA.S_mo_498514

namespace OMA.Mo498514

section

variable {k : Type} [Field k] {C : KLinCat k}
variable {P : RightMod C} {Q : LeftMod C}
variable {V : Type} [AddCommGroup V] [Module k V]

private theorem hom_ext {M N : LeftMod C} {s t : LeftModHom M N}
    (h : ∀ X, s.app X = t.app X) : s = t := by
  cases s
  cases t
  congr
  exact funext h

private def appAt (t : LeftModHom Q (rightModHom P V)) (X : C.Obj) :
    Q.obj X →ₗ[k] (P.obj X →ₗ[k] V) :=
  t.app X

private def eval (t : LeftModHom Q (rightModHom P V)) : BTExpr P Q → V
  | .zero => 0
  | .tmul X p q => (appAt t X q) p
  | .add x y => eval t x + eval t y
  | .neg x => -eval t x
  | .smul a x => a • eval t x

private theorem eval_rel (t : LeftModHom Q (rightModHom P V))
    {x y : BTExpr P Q} (h : BTRel P Q x y) : eval t x = eval t y := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | add_congr _ _ ih₁ ih₂ => exact congrArg₂ (· + ·) ih₁ ih₂
  | neg_congr _ ih => exact congrArg Neg.neg ih
  | smul_congr a _ ih => exact congrArg (a • ·) ih
  | add_assoc x y z => exact add_assoc (eval t x) (eval t y) (eval t z)
  | zero_add x => exact zero_add (eval t x)
  | add_zero x => exact add_zero (eval t x)
  | neg_add_cancel x => exact neg_add_cancel (eval t x)
  | add_comm x y => exact add_comm (eval t x) (eval t y)
  | one_smul x => exact one_smul k (eval t x)
  | mul_smul a b x => exact mul_smul a b (eval t x)
  | smul_zero a => exact smul_zero a
  | smul_add a x y => exact smul_add a (eval t x) (eval t y)
  | add_smul a b x => exact add_smul a b (eval t x)
  | zero_smul x => exact zero_smul k (eval t x)
  | tmul_add_left X p₁ p₂ q =>
      exact map_add (appAt t X q) p₁ p₂
  | tmul_add_right X p q₁ q₂ =>
      exact congrArg (fun g : P.obj X →ₗ[k] V => g p) (map_add (appAt t X) q₁ q₂)
  | tmul_smul_left X a p q =>
      exact map_smul (appAt t X q) a p
  | tmul_smul_right X a p q =>
      exact congrArg (fun g : P.obj X →ₗ[k] V => g p) (map_smul (appAt t X) a q)
  | bal f p q =>
      exact (congrArg (fun g : _ →ₗ[k] V => g p) (t.naturality f q)).symm

private def descend (t : LeftModHom Q (rightModHom P V)) :
    BalancedTensor P Q →ₗ[k] V where
  toFun := Quot.lift (eval t) (fun _ _ h => eval_rel t h)
  map_add' x y := Quot.inductionOn x fun _ => Quot.inductionOn y fun _ => rfl
  map_smul' _ x := Quot.inductionOn x fun _ => rfl

private theorem hom_bijective (P : RightMod C) (Q : LeftMod C)
    (V : Type) [AddCommGroup V] [Module k V] :
    Function.Bijective (tensorHomMap P Q V) := by
  constructor
  · intro l r h
    apply LinearMap.ext
    intro x
    refine Quot.inductionOn x ?_
    intro e
    induction e with
    | zero => exact (map_zero l).trans (map_zero r).symm
    | tmul X p q =>
        exact congrArg (fun t : LeftModHom Q (rightModHom P V) => (appAt t X q) p) h
    | add x y hx hy =>
        let a : BalancedTensor P Q := Quot.mk _ x
        let b : BalancedTensor P Q := Quot.mk _ y
        change l (a + b) = r (a + b)
        exact (map_add l a b).trans ((congrArg₂ (· + ·) hx hy).trans (map_add r a b).symm)
    | neg x hx =>
        let b : BalancedTensor P Q := Quot.mk _ x
        change l (-b) = r (-b)
        exact (map_neg l b).trans ((congrArg Neg.neg hx).trans (map_neg r b).symm)
    | smul a x hx =>
        let b : BalancedTensor P Q := Quot.mk _ x
        change l (a • b) = r (a • b)
        exact (map_smul l a b).trans ((congrArg (a • ·) hx).trans (map_smul r a b).symm)
  · intro t
    refine ⟨descend t, hom_ext ?_⟩
    intro X
    apply LinearMap.ext
    intro q
    apply LinearMap.ext
    intro p
    change descend t (btPure X p q) = _
    rfl

end

private def arrowHom (k : Type) [Field k] (a b : Bool) : Submodule k k :=
  if a && !b then ⊥ else ⊤

private def arrowId {k : Type} [Field k] (a : Bool) : arrowHom k a a :=
  ⟨1, by cases a <;> simp [arrowHom]⟩

private def arrowComp {k : Type} [Field k] {a b c : Bool}
    (g : arrowHom k b c) (f : arrowHom k a b) :
    arrowHom k a c :=
  ⟨(g : k) * (f : k), by
    cases a <;> cases b <;> cases c <;> try exact Submodule.mem_top
    · have hf : (f : k) = 0 := (Submodule.mem_bot (R := k)).1 f.property
      exact (Submodule.mem_bot (R := k)).2 (by rw [hf, mul_zero])
    · have hg : (g : k) = 0 := (Submodule.mem_bot (R := k)).1 g.property
      exact (Submodule.mem_bot (R := k)).2 (by rw [hg, zero_mul])⟩

private def arrowCat (k : Type) [Field k] : KLinCat k where
  Obj := Bool
  Hom a b := arrowHom k a b
  homAdd _ _ := inferInstance
  homMod _ _ := inferInstance
  id := arrowId
  comp := {
    toFun := fun g => {
      toFun := arrowComp g
      map_add' := fun f f' => Subtype.ext (mul_add (g : k) (f : k) (f' : k))
      map_smul' := fun a f => Subtype.ext (mul_left_comm (g : k) a (f : k))
    }
    map_add' := fun g g' => LinearMap.ext fun f => Subtype.ext (add_mul (g : k) (g' : k) (f : k))
    map_smul' := fun a g => LinearMap.ext fun f => Subtype.ext (mul_assoc a (g : k) (f : k))
  }
  id_comp f := Subtype.ext (one_mul (f : k))
  comp_id f := Subtype.ext (mul_one (f : k))
  comp_assoc h g f := Subtype.ext (mul_assoc (h : k) (g : k) (f : k))

private theorem arrow_example (k : Type) [Field k] :
    ∃ (X : KLinCat k) (x y : X.Obj),
      Subsingleton ((diagLeft X).obj (x, y)) ∧
      ¬ Subsingleton ((diagRight X).obj (x, y)) ∧
      ¬ Subsingleton ((dualBimod X).obj (x, y)) := by
  refine ⟨arrowCat k, false, true, ?_⟩
  change Subsingleton (arrowHom k true false) ∧
    ¬ Subsingleton (arrowHom k false true) ∧
    ¬ Subsingleton (arrowHom k false true →ₗ[k] k)
  let e : arrowHom k false true := ⟨1, by simp [arrowHom]⟩
  refine ⟨⟨fun a b => Subtype.ext ?_⟩, ?_, ?_⟩
  · exact ((Submodule.mem_bot (R := k)).1 a.property).trans
      ((Submodule.mem_bot (R := k)).1 b.property).symm
  · intro h
    exact one_ne_zero (congrArg (fun a : arrowHom k false true => (a : k)) (h.elim e 0))
  · intro h
    exact one_ne_zero (congrArg (fun f : arrowHom k false true →ₗ[k] k => f e)
      (h.elim (arrowHom k false true).subtype 0))

end OMA.Mo498514

theorem OMA.solution : type_of% @OMA.S_mo_498514.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k _ C P Q V _ _
    exact OMA.Mo498514.hom_bijective P Q V
  · intro k _ C P Q₁ Q₂ V _ _ α ψ
    exact OMA.Mo498514.hom_ext fun _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  · intro k _ C P Q V W _ _ _ _ u ψ
    exact OMA.Mo498514.hom_ext fun _ => LinearMap.ext fun _ => LinearMap.ext fun _ => rfl
  · intro k _ X
    exact OMA.Mo498514.hom_bijective (diagRight X) (diagLeft X) k
  · intro k _
    exact OMA.Mo498514.arrow_example k
