import OMAStatements.S_mo_394527

open OMA.S_mo_394527

universe u v

variable {S : Shape.{u,v}}

theorem restrictedYonedaFullyFaithful : DenseInclusion.{u} := by
  intro X Y τ natural
  have hUnit : SmallSet PUnit.{u + 1} := fun a b _ => Or.inl (Subsingleton.elim a b)
  let k : X → Y := fun x => τ PUnit hUnit (fun _ => x) PUnit.unit
  refine ⟨k, ?_, ?_⟩
  · intro A hA f a
    exact (natural PUnit A hUnit hA (fun _ => a) f PUnit.unit).symm
  · intro k' hk'
    funext x
    exact (hk' PUnit hUnit (fun _ => x) PUnit.unit).symm

theorem liftMixedPair {W : Weight S} (h : UniformSquares W) (P Q : SetDiagram S)
    (x : WeightedColim W P) (y : WeightedColim W Q) :
    ∃ j : S.Obj, ∃ w : W.obj j, ∃ p : P.obj j, ∃ q : Q.obj j,
      tag j w p = x ∧ tag j w q = y := by
  induction x using Quot.inductionOn with
  | _ x =>
    induction y using Quot.inductionOn with
    | _ y =>
      let D := sums P Q
      let l : WeightedColim W D := tag x.1 x.2.1 (Sum.inl x.2.2)
      let r : WeightedColim W D := tag y.1 y.2.1 (Sum.inr y.2.2)
      obtain ⟨z, hz⟩ := (h D).2 (l, r)
      induction z using Quot.inductionOn with
      | _ z =>
        have hl := congrArg (leftView P Q ∘ Prod.fst) hz
        have hr := congrArg (rightView P Q ∘ Prod.snd) hz
        rcases z with ⟨j, w, a, b⟩
        cases a with
        | inr a => cases hl
        | inl a =>
          cases b with
          | inl b => cases hr
          | inr b => exact ⟨j, w, a, b, Option.some.inj hl, Option.some.inj hr⟩

theorem smallColimit {W : Weight S} (h : UniformSquares W) (P : SetDiagram S)
    (hP : ∀ j, SmallSet (P.obj j)) : SmallSet (WeightedColim W P) := by
  intro x y z
  obtain ⟨xy, hxy⟩ := (h P).2 (x, y)
  obtain ⟨j, w, p, q, hpq, hq⟩ := liftMixedPair h (products P P) P xy z
  have hp₁ : tag (W := W) (D := P) j w p.1 = x :=
    congrArg Prod.fst ((congrArg (compare P P) hpq).trans hxy)
  have hp₂ : tag (W := W) (D := P) j w p.2 = y :=
    congrArg Prod.snd ((congrArg (compare P P) hpq).trans hxy)
  rcases hP j p.1 p.2 q with eq | eq | eq
  · exact Or.inl (hp₁.symm.trans ((congrArg (tag j w) eq).trans hp₂))
  · exact Or.inr (Or.inl (hp₁.symm.trans ((congrArg (tag j w) eq).trans hq)))
  · exact Or.inr (Or.inr (hp₂.symm.trans ((congrArg (tag j w) eq).trans hq)))

theorem smallSetIsoClosed : IsoClosed (SmallSet.{u}) := by
  intro X Y f g _ sec small a b c
  rcases small (g a) (g b) (g c) with h | h | h
  · exact Or.inl ((sec a).symm.trans ((congrArg f h).trans (sec b)))
  · exact Or.inr (Or.inl ((sec a).symm.trans ((congrArg f h).trans (sec c))))
  · exact Or.inr (Or.inr ((sec b).symm.trans ((congrArg f h).trans (sec c))))

theorem threeOutsideClosure (Φ : WeightClass.{u, v})
    (uniform : ∀ (S : Shape.{u,v}) (W : Weight S), Φ S W → UniformSquares W) :
    ¬ InClosure Φ (ULift.{u} (Fin 3)) := by
  intro generated
  have closed : ClosedUnder Φ SmallSet := by
    intro S W D hw hd
    exact smallColimit (uniform S W hw) D hd
  have small := generated SmallSet (fun _ h => h) smallSetIsoClosed closed
  rcases small ⟨0⟩ ⟨1⟩ ⟨2⟩ with h | h | h
  · exact (by decide : (0 : Fin 3) ≠ 1) (congrArg ULift.down h)
  · exact (by decide : (0 : Fin 3) ≠ 2) (congrArg ULift.down h)
  · exact (by decide : (1 : Fin 3) ≠ 2) (congrArg ULift.down h)

theorem denseWithoutUniformPresentation : DenseInclusion.{u} ∧
    ∀ Φ : WeightClass.{u,v},
      (∀ S (W : Weight S), Φ S W → UniformAbsolute W) →
      ¬ (∀ X : Type u, InClosure Φ X) := by
  refine ⟨restrictedYonedaFullyFaithful, ?_⟩
  intro Φ h generates
  exact threeOutsideClosure Φ (fun S W hw => (h S W hw).1) (generates _)

theorem OMA.solution : type_of% @OMA.S_mo_394527.main :=
  denseWithoutUniformPresentation
