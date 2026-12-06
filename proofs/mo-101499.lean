import OMAStatements.S_mo_101499

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open ExactPairing HasRightDual OMA.S_mo_101499

namespace OMA.P_mo_101499

private lemma hcomp {C : Type} [Category C] {W X Y W' X' Y' : C}
    (hw : W = W') (hx : X = X') (hy : Y = Y')
    {f : W ⟶ X} {g : X ⟶ Y} {f' : W' ⟶ X'} {g' : X' ⟶ Y'}
    (hf : HEq f f') (hg : HEq g g') : HEq (f ≫ g) (f' ≫ g') := by
  subst W' X' Y'
  rw [eq_of_heq hf, eq_of_heq hg]

private lemma htensor {C : Type} [Category C] [MonoidalCategory C] {W X Y Z W' X' Y' Z' : C}
    (hw : W = W') (hx : X = X') (hy : Y = Y') (hz : Z = Z')
    {f : W ⟶ X} {g : Y ⟶ Z} {f' : W' ⟶ X'} {g' : Y' ⟶ Z'}
    (hf : HEq f f') (hg : HEq g g') : HEq (f ⊗ₘ g) (f' ⊗ₘ g') := by
  subst W' X' Y' Z'
  rw [eq_of_heq hf, eq_of_heq hg]

private lemma hid {C : Type} [Category C] {X Y : C} (h : X = Y) : HEq (𝟙 X) (𝟙 Y) := by
  subst Y
  rfl

private lemma hcap {C : Type} [Category C] [MonoidalCategory C] [RightRigidCategory C]
    {X Y : C} (h : X = Y) : HEq (ε_ X (rightDual X)) (ε_ Y (rightDual Y)) := by subst Y; rfl

private def trace (A : Pivotal) {X : A.obj} (f : X ⟶ X) : (𝟙_ A.obj) ⟶ (𝟙_ A.obj) :=
  η_ X (rightDual X) ≫ ((f ≫ (A.pivotal X).hom) ⊗ₘ 𝟙 (rightDual X)) ≫
    ε_ (rightDual X) (rightDual (rightDual X))

private lemma traceMap {A B : Pivotal} (K : PivotalMap A B) {X : A.obj} (f : X ⟶ X) :
    HEq (K.F.map (trace A f)) (trace B (K.F.map f)) := by
  have hdual := K.dualObj X
  have hdouble : K.F.obj (rightDual (rightDual X)) = rightDual (rightDual (K.F.obj X)) := by
    rw [K.dualObj (rightDual X), hdual]
  have h₁ : K.F.obj (X ⊗ rightDual X) = K.F.obj X ⊗ rightDual (K.F.obj X) := by
    rw [K.tensorObj, hdual]
  have h₂ : K.F.obj (rightDual (rightDual X) ⊗ rightDual X) =
      rightDual (rightDual (K.F.obj X)) ⊗ rightDual (K.F.obj X) := by
    rw [K.tensorObj, hdouble, hdual]
  have h₃ : HEq (K.F.map (f ≫ (A.pivotal X).hom))
      (K.F.map f ≫ (B.pivotal (K.F.obj X)).hom) := by
    rw [Functor.map_comp]
    exact hcomp rfl rfl hdouble (HEq.rfl) (K.pivotalMap X)
  have h₄ : HEq (K.F.map (𝟙 (rightDual X))) (𝟙 (rightDual (K.F.obj X))) := by
    exact (heq_of_eq (K.F.map_id _)).trans (hid hdual)
  have h₅ := (K.tensorMap (f ≫ (A.pivotal X).hom) (𝟙 (rightDual X))).trans
    (htensor rfl hdouble hdual hdual h₃ h₄)
  have h₆ := (K.capMap (rightDual X)).trans (hcap hdual)
  unfold trace
  simp only [Functor.map_comp]
  exact hcomp K.unitObj h₁ K.unitObj (K.cupMap X) (hcomp h₁ h₂ K.unitObj h₅ h₆)

private lemma trace_congr (A : Pivotal) {X Y : A.obj} (h : X = Y) {f : X ⟶ X} {g : Y ⟶ Y}
    (hf : HEq f g) : trace A f = trace A g := by
  subst Y
  rw [eq_of_heq hf]

private lemma scalar_comm {C : Type} [Category C] [MonoidalCategory C] (f g : (𝟙_ C) ⟶ (𝟙_ C)) :
    f ≫ g = g ≫ f := by
  have hunit : (λ_ (𝟙_ C)).hom = (ρ_ (𝟙_ C)).hom := by monoidal_coherence
  apply (cancel_epi (λ_ (𝟙_ C)).hom).mp
  calc
    (λ_ (𝟙_ C)).hom ≫ (f ≫ g) = (f ⊗ₘ g) ≫ (λ_ (𝟙_ C)).hom := by
      rw [MonoidalCategory.tensorHom_def, Category.assoc, leftUnitor_naturality, ← Category.assoc,
        hunit, rightUnitor_naturality_assoc, Category.assoc]
    _ = (λ_ (𝟙_ C)).hom ≫ (g ≫ f) := by
      rw [MonoidalCategory.tensorHom_def', Category.assoc, hunit, rightUnitor_naturality, ← hunit,
        ← Category.assoc, leftUnitor_naturality, Category.assoc]

private lemma castHEq {C : Type} [Quiver C] {W X Y Z : C} (f : W ⟶ X)
    (h₁ : W = Y) (h₂ : X = Z) : HEq f (Quiver.homOfEq f h₁ h₂) := by
  subst Y Z
  rfl

private lemma graph_ext {A B : Quiv.{0,0}} {F G : A ⟶ B} (hobj : ∀ X, F.obj X = G.obj X)
    (hmap : ∀ (X Y : A) (f : X ⟶ Y), HEq (F.map f) (G.map f)) : F = G := by
  refine Prefunctor.ext' hobj fun X Y f => ?_
  exact eq_of_heq ((hmap X Y f).trans (castHEq _ (hobj X).symm (hobj Y).symm))

private def sourceLimit : IsLimit sourceCone := by
  let lift (s : PullbackCone terminal terminal) : s.pt ⟶ loops (Bool × Bool) :=
    { obj := fun _ => Quiver.SingleObj.star (Bool × Bool)
      map := fun e => ((Prefunctor.ofQuivHom s.fst).map e, (Prefunctor.ofQuivHom s.snd).map e) }
  change IsLimit (PullbackCone.mk first second (by rfl))
  refine PullbackCone.IsLimit.mk _ lift (fun s => ?_) (fun s => ?_) (fun s m h₁ h₂ => ?_)
  · exact graph_ext (fun _ => Quiver.SingleObj.ext (α := Bool)) (fun _ _ _ => HEq.rfl)
  · exact graph_ext (fun _ => Quiver.SingleObj.ext (α := Bool)) (fun _ _ _ => HEq.rfl)
  · refine graph_ext (fun _ => Quiver.SingleObj.ext (α := Bool × Bool)) ?_
    intro _ _ e
    apply heq_of_eq
    apply Prod.ext
    · exact congrArg (fun k : s.pt ⟶ loops Bool => (k.map e : Bool)) h₁
    · exact congrArg (fun k : s.pt ⟶ loops Bool => (k.map e : Bool)) h₂

private instance natMono : MonoidalCategory (SingleObj ℕ) where
  tensorObj _ _ := SingleObj.star ℕ
  whiskerLeft := fun _ {_ _} f => f
  whiskerRight := fun {_ _} f _ => f
  tensorHom := fun {_ _ _ _} f g => Nat.mul f g
  tensorUnit := SingleObj.star ℕ
  associator _ _ _ := Iso.refl _
  leftUnitor _ := Iso.refl _
  rightUnitor _ := Iso.refl _
  tensorHom_def := by intros; exact Nat.mul_comm _ _
  tensorHom_comp_tensorHom := by
    intro _ _ _ _ _ _ f g h k
    change Nat.mul (Nat.mul h k) (Nat.mul f g) = Nat.mul (Nat.mul h f) (Nat.mul k g)
    exact mul_mul_mul_comm (show ℕ from h) (show ℕ from k) (show ℕ from f) (show ℕ from g)
  id_tensorHom_id := by intros; rfl
  associator_naturality := by
    intro _ _ _ _ _ _ f g h
    change Nat.mul 1 (Nat.mul (Nat.mul f g) h) = Nat.mul (Nat.mul f (Nat.mul g h)) 1
    exact (Nat.one_mul _).trans ((Nat.mul_assoc f g h).trans (Nat.mul_one _).symm)

private instance natRigid : RightRigidCategory (SingleObj ℕ) where
  rightDual := fun X =>
    { rightDual := X
      exact :=
        { coevaluation' := (1 : ℕ)
          evaluation' := (1 : ℕ)
          coevaluation_evaluation' := rfl
          evaluation_coevaluation' := rfl } }

private lemma nat_mate {X Y : SingleObj ℕ} (f : X ⟶ Y) : (chosenMate f : ℕ) = f := by
  change Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 1 1) 1) f) 1) 1 = f
  simp

private def natPivotal : Pivotal where
  obj := SingleObj ℕ
  pivotal X := Iso.refl X
  naturality := by
    intro X Y f
    change Nat.mul 1 f = Nat.mul (chosenMate (chosenMate f)) 1
    exact (Nat.one_mul _).trans (((nat_mate (chosenMate f)).trans (nat_mate f)).symm.trans
      (Nat.mul_one _).symm)
  unit := by rfl
  tensor := by intros; rfl

private lemma nat_trace {X : natPivotal.obj} (f : X ⟶ X) : (trace natPivotal f : ℕ) = f := by
  change Nat.mul (Nat.mul 1 (Nat.mul (Nat.mul 1 f) 1)) 1 = f
  simp
  exact Nat.one_mul (show ℕ from f)

private def witnessValue (p : Bool × Bool) : ℕ := if p.1 && p.2 then 2 else 1

private def loopImage {E : Type} {G : Quiv.{0,0}} (F : loops E ⟶ G) (p : E) :
    F.obj (Quiver.SingleObj.star E) ⟶ F.obj (Quiver.SingleObj.star E) := F.map p

private def edge {E : Type} (P : FreeOn (loops E)) (p : E) :
    P.gen.obj (Quiver.SingleObj.star E) ⟶ P.gen.obj (Quiver.SingleObj.star E) := P.gen.map p

private def scalar {E : Type} (P : FreeOn (loops E)) (p : E) : (𝟙_ P.value.obj) ⟶ (𝟙_ P.value.obj) :=
  trace P.value (edge P p)

private lemma edge_hmap {E D : Type} {P : FreeOn (loops E)} {Q : FreeOn (loops D)}
    (K : PivotalMap P.value Q.value) (p : E) (g : E → D)
    (h : P.gen ≫ K.graphMap = labelMap g ≫ Q.gen) :
    HEq (K.F.map (edge P p)) (edge Q (g p)) := by
  have hh (a b : loops E ⟶ Q.value.graph) (h : a = b) :
      HEq (loopImage a p) (loopImage b p) := by subst b; rfl
  exact hh _ _ h

private lemma scalar_hmap {E D : Type} {P : FreeOn (loops E)} {Q : FreeOn (loops D)}
    (K : PivotalMap P.value Q.value) (p : E) (g : E → D)
    (h : P.gen ≫ K.graphMap = labelMap g ≫ Q.gen) :
    HEq (K.F.map (scalar P p)) (scalar Q (g p)) := by
  have hx := congrArg (fun a : loops E ⟶ Q.value.graph => a.obj (Quiver.SingleObj.star E)) h
  exact (traceMap K (edge P p)).trans (heq_of_eq (trace_congr Q.value hx (edge_hmap K p g h)))

private lemma distinguishes (P : FreeOn (loops (Bool × Bool))) :
    scalar P (false, false) ≫ scalar P (true, true) ≠
      scalar P (false, true) ≫ scalar P (true, false) := by
  let interp : loops (Bool × Bool) ⟶ natPivotal.graph := loopMap (SingleObj.star ℕ) witnessValue
  obtain ⟨K, hK, _⟩ := P.lift_unique natPivotal interp
  have hm (p : Bool × Bool) : (K.F.map (scalar P p) : ℕ) = witnessValue p := by
    have hh (a b : loops (Bool × Bool) ⟶ natPivotal.graph) (e : a = b) :
        (loopImage a p : ℕ) = loopImage b p := by subst b; rfl
    have hr : (K.F.map (edge P p) : ℕ) = witnessValue p := hh _ _ hK
    exact (eq_of_heq (traceMap K (edge P p))).trans ((nat_trace _).trans hr)
  intro h
  have hh := congrArg K.F.map h
  rw [Functor.map_comp, Functor.map_comp] at hh
  change Nat.mul (K.F.map (scalar P (true, true))) (K.F.map (scalar P (false, false))) =
    Nat.mul (K.F.map (scalar P (true, false))) (K.F.map (scalar P (false, true))) at hh
  simp only [hm, witnessValue] at hh
  exact (by decide : (2 : ℕ) ≠ 1) hh

end OMA.P_mo_101499

open OMA.P_mo_101499

theorem OMA.solution : type_of% @OMA.S_mo_101499.main := by
  refine ⟨⟨sourceLimit⟩, ?_⟩
  intro P X Y
  obtain ⟨L, hL, _⟩ := P.lift_unique X.value (first ≫ X.gen)
  obtain ⟨R, hR, _⟩ := P.lift_unique Y.value (second ≫ Y.gen)
  let d := scalar P (false, false) ≫ scalar P (true, true)
  let c := scalar P (false, true) ≫ scalar P (true, false)
  refine ⟨L, R, hL, hR, loopMap (𝟙_ P.value.obj) (fun _ => d),
    loopMap (𝟙_ P.value.obj) (fun _ => c), ?_, ?_, ?_⟩
  · intro h
    have hh (a b : loops Unit ⟶ P.value.graph) (e : a = b) :
        HEq (loopImage a ()) (loopImage b ()) := by
      subst b
      rfl
    exact distinguishes P (eq_of_heq (hh _ _ h))
  · refine graph_ext ?_ ?_
    · intro _
      rfl
    intro _ _ _
    change HEq (L.F.map d) (L.F.map c)
    dsimp only [d, c]
    simp only [Functor.map_comp]
    let hf p := scalar_hmap L p Prod.fst hL
    exact (hcomp L.unitObj L.unitObj L.unitObj (hf (false, false)) (hf (true, true))).trans
      (hcomp L.unitObj L.unitObj L.unitObj (hf (false, true)) (hf (true, false))).symm
  · refine graph_ext ?_ ?_
    · intro _
      rfl
    intro _ _ _
    change HEq (R.F.map d) (R.F.map c)
    dsimp only [d, c]
    simp only [Functor.map_comp]
    let hf p := scalar_hmap R p Prod.snd hR
    exact (hcomp R.unitObj R.unitObj R.unitObj (hf (false, false)) (hf (true, true))).trans
      ((heq_of_eq (scalar_comm (scalar Y false) (scalar Y true))).trans
        (hcomp R.unitObj R.unitObj R.unitObj (hf (false, true)) (hf (true, false))).symm)
