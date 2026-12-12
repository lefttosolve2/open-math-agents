import OMAStatements.S_mo_351366
import Mathlib

-- Problem: mo-351366
-- Upstream: https://mathoverflow.net/questions/351366
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_351366

namespace OMA.Aux_mo_351366

variable {R : RelCat}

lemma suffixDK (h : HasTwoOutOfThree R) (q : Nat)
    {A B Y : R.cat.Obj} {a : R.cat.Hom A B}
    {u : ZigZag R (List.replicate q .bwd) A Y}
    {v : ZigZag R (List.replicate q .bwd) B Y}
    (m : HammockMorFrom R a u v) : R.W a ∧ IsDKHammock m := by
  induction q generalizing A B with
  | zero =>
    cases m
    exact ⟨R.w_id _, trivial⟩
  | succ q ih =>
    cases m with
    | @consBwd _ _ _ _ _ _ _ b w hw w' hw' _ _ sq t =>
      have ht := ih t
      exact ⟨(h w _).1 hw (sq.symm ▸ R.w_comp ht.1 hw'), ht⟩

lemma outerDK (h : HasTwoOutOfThree R) (p q : Nat)
    {A B Y : R.cat.Obj} {a : R.cat.Hom A B}
    {u : ZigZag R (outerBwdShape p q) A Y}
    {v : ZigZag R (outerBwdShape p q) B Y}
    (ha : R.W a) (m : HammockMorFrom R a u v) : IsDKHammock m := by
  induction p generalizing A B with
  | zero =>
    cases m with
    | consFwd _ _ t => exact suffixDK h q t
  | succ p ih =>
    cases m with
    | @consBwd _ _ _ _ _ _ _ b w hw w' hw' _ _ sq t =>
      have hb := (h b w').2 hw' (sq ▸ R.w_comp hw ha)
      exact ⟨hb, ih hb t⟩

lemma natural {D : SmallCat} (F : LocalizingFunctor R D)
    {s : List Dir} {A B Y : R.cat.Obj} {a : R.cat.Hom A B}
    {u : ZigZag R s A Y} {v : ZigZag R s B Y}
    (m : HammockMorFrom R a u v) :
    evalZigZag F u = D.comp (evalZigZag F v) (F.map a) := by
  induction m with
  | nil => rw [F.map_id, D.comp_id]
  | consFwd b sq _ ih =>
    rw [evalZigZag, evalZigZag, ih, D.comp_assoc, ← F.map_comp, sq,
      F.map_comp, D.comp_assoc]
  | @consBwd _ _ _ _ _ _ a b w hw w' hw' _ _ sq _ ih =>
    have e : D.comp (F.map b) (F.invW hw).inv =
        D.comp (F.invW hw').inv (F.map a) := by
      conv =>
        lhs
        lhs
        rw [← D.id_comp (F.map b), ← (F.invW hw').left_inv, D.comp_assoc,
          ← F.map_comp, ← sq, F.map_comp]
      rw [D.comp_assoc, D.comp_assoc, (F.invW hw).right_inv, D.comp_id]
    rw [evalZigZag, evalZigZag, ih, D.comp_assoc, e, D.comp_assoc]

abbrev chain : SmallCat where
  Obj := Fin 4
  Hom i j := PLift (i ≤ j)
  id _ := ⟨le_rfl⟩
  comp g f := ⟨le_trans f.down g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

def weak (k : Bool) (i j : Fin 4) := i = j ∨ (k = true ∧ i ≤ 1 ∧ j = 3)

abbrev exampleCat (k : Bool) : RelCat where
  cat := chain
  W := fun {i j} _ => weak k i j
  w_id _ := Or.inl rfl
  w_comp := by
    have e : ∀ (b : Bool) (i j l : Fin 4), weak b i j → weak b j l → weak b i l := by
      unfold weak
      decide
    exact fun {i j l} {_ _} => e k i j l

def mid {s : List Dir} {A Y : R.cat.Obj} (z : ZigZag R s A Y) : R.cat.Obj :=
  match z with
  | .nil X => X
  | .consFwd (Y := M) _ _ => M
  | .consBwd (Y := M) _ _ _ => M

lemma midWeak {k : Bool} {s : List Dir} {X Y : (exampleCat k).cat.Obj}
    {u v : ZigZag (exampleCat k) s X Y} (m : DKHammockMor u v) :
    weak k (mid u) (mid v) := by
  obtain ⟨m, hm⟩ := m
  cases m with
  | nil => exact Or.inl rfl
  | consFwd => exact hm.1
  | consBwd => exact hm.1

lemma preserved {k : Bool} {s : List Dir} {X Y : (exampleCat k).cat.Obj}
    (bound : ∀ z : ZigZag (exampleCat k) s X Y, k = true → (mid z : Fin 4) ≠ 3)
    {u v : ZigZag (exampleCat k) s X Y} (c : DKConnected u v) :
    mid u = mid v := by
  induction c with
  | refl => rfl
  | step m =>
    rcases midWeak m with e | ⟨hk, _, e⟩
    · exact e
    · exact (bound _ hk e).elim
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j

lemma boundThree (z : ZigZag (exampleCat true) [.bwd, .fwd, .bwd] 3 2) :
    (mid z : Fin 4) ≠ 3 := by
  cases z with
  | consBwd _ _ r =>
    cases r with
    | @consFwd _ _ M _ f t =>
      cases t with
      | @consBwd _ _ _ _ _ hw a =>
        cases a
        change weak true 2 M at hw
        have h : (2 : Fin 4) = M := hw.resolve_right (fun h => by
          exact (by decide : ¬ (2 : Fin 4) ≤ 1) h.2.1)
        have le := f.down
        intro e
        have bad : (3 : Fin 4) ≤ 2 := e ▸ h.symm ▸ le
        exact (by decide : ¬ (3 : Fin 4) ≤ 2) bad

end OMA.Aux_mo_351366

open OMA.Aux_mo_351366

theorem OMA.solution : type_of% @OMA.S_mo_351366.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R h p q X Y u v
    have auto : ∀ {x y : ZigZag R (outerBwdShape p q) X Y}
        (m : RelaxedHammockMor x y), IsDKHammock m :=
      fun m => outerDK h p q (R.w_id X) m
    refine ⟨auto, ⟨Subtype.val_injective, fun m => ⟨⟨m, auto m⟩, rfl⟩⟩, ?_⟩
    constructor
    · intro c
      induction c with
      | refl => exact .refl _
      | step m => exact .step ⟨m, auto m⟩
      | symm _ i => exact .symm i
      | trans _ _ i j => exact .trans i j
    · intro c
      induction c with
      | refl => exact .refl _
      | step m => exact .step m.val
      | symm _ i => exact .symm i
      | trans _ _ i j => exact .trans i j
  · intro R s X Y u v c D F
    induction c with
    | refl => rfl
    | step m => exact (natural F m).trans (by rw [F.map_id, D.comp_id])
    | symm _ i => exact i.symm
    | trans _ _ i j => exact i.trans j
  · refine ⟨exampleCat false, ?_, 0, 1, ?_⟩
    · intro i j l f g
      change (weak false i j → weak false i l → weak false j l) ∧
        (weak false j l → weak false i l → weak false i j)
      simp only [weak, Bool.false_eq_true, false_and, or_false]
      exact ⟨fun a b => a.symm.trans b, fun a b => b.trans a.symm⟩
    refine ⟨.consFwd (R := exampleCat false) (Y := 0) ⟨le_rfl⟩ (.consBwd (R := exampleCat false) (Y := 0) ⟨le_rfl⟩ (Or.inl rfl)
        (.consFwd (R := exampleCat false) ⟨by decide⟩ (.nil (R := exampleCat false) 1))), ?_⟩
    refine ⟨.consFwd (R := exampleCat false) (Y := 1) ⟨by decide⟩ (.consBwd (R := exampleCat false) (Y := 1) ⟨le_rfl⟩ (Or.inl rfl)
        (.consFwd (R := exampleCat false) ⟨le_rfl⟩ (.nil (R := exampleCat false) 1))), ?_⟩
    refine ⟨.consFwd (R := exampleCat false) ⟨by decide⟩ rfl (.consBwd (R := exampleCat false) ⟨by decide⟩ rfl
        (.consFwd (R := exampleCat false) ⟨le_rfl⟩ rfl (.nil (R := exampleCat false) 1))), ?_, ?_⟩
    · intro h
      exact (by unfold weak; decide : ¬ weak false 0 1) h.1
    · intro c
      exact (by decide : (0 : Fin 4) ≠ 1) (preserved (fun _ h => by cases h) c)
  · refine ⟨exampleCat true, 3, 2, ?_⟩
    refine ⟨.consBwd (R := exampleCat true) (Y := 0) ⟨by decide⟩ (Or.inr ⟨rfl, by decide, rfl⟩)
        (.consFwd (R := exampleCat true) (Y := 2) ⟨by decide⟩ (.consBwd (R := exampleCat true) ⟨le_rfl⟩ (Or.inl rfl) (.nil (R := exampleCat true) 2))), ?_⟩
    refine ⟨.consBwd (R := exampleCat true) (Y := 1) ⟨by decide⟩ (Or.inr ⟨rfl, by decide, rfl⟩)
        (.consFwd (R := exampleCat true) (Y := 2) ⟨by decide⟩ (.consBwd (R := exampleCat true) ⟨le_rfl⟩ (Or.inl rfl) (.nil (R := exampleCat true) 2))), ?_⟩
    refine ⟨.consBwd (R := exampleCat true) ⟨by decide⟩ rfl (.consFwd (R := exampleCat true) ⟨le_rfl⟩ rfl
        (.consBwd (R := exampleCat true) ⟨le_rfl⟩ rfl (.nil (R := exampleCat true) 2))), ?_, ?_⟩
    · intro h
      exact (by unfold weak; decide : ¬ weak true 0 1) h.1
    · intro c
      exact (by decide : (0 : Fin 4) ≠ 1) (preserved (fun z _ => boundThree z) c)
