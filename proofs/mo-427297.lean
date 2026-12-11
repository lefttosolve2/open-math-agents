-- Upstream: statements/mo-427297.lean (declaration OMA.S_mo_427297.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_427297
import Mathlib

namespace OMA.S_mo_427297

theorem hom_ext_sigma {P Q : Poly} (f g : PolyHom P Q)
    (h : ∀ i, (⟨f.onPos i, f.onDir i⟩ : eval Q (P.Dir i)) = ⟨g.onPos i, g.onDir i⟩) : f = g := by
  cases f with
  | mk fp fd =>
    cases g with
    | mk gp gd =>
      have hp : fp = gp := funext fun i => congrArg Sigma.fst (h i)
      subst hp
      have hd : fd = gd := funext fun i => eq_of_heq (Sigma.mk.inj_iff.mp (h i)).2
      subst hd
      rfl

theorem const_ext {X : Poly} {A : Type} (f g : PolyHom X (constPoly A))
    (h : f.onPos = g.onPos) : f = g := by
  apply hom_ext_sigma
  intro i
  exact Sigma.ext (congrFun h i) (heq_of_eq (funext fun e => PEmpty.elim e))

theorem nat_ext {P Q : Poly} (a b : PolyNatTrans P Q) (h : a.app = b.app) : a = b := by
  cases a
  cases b
  subst h
  rfl

theorem part1b {P Q : Poly} (α : PolyNatTrans P Q) : polyHomToNat (natToPolyHom α) = α := by
  apply nat_ext
  funext X x
  obtain ⟨i, g⟩ := x
  have h := α.naturality g ⟨i, fun d => d⟩
  show (⟨(α.app (P.Dir i) ⟨i, fun d => d⟩).1, fun d => g ((α.app (P.Dir i) ⟨i, fun d => d⟩).2 d)⟩ :
    eval Q X) = α.app X ⟨i, g⟩
  rw [show (⟨i, g⟩ : eval P X) = evalMap P g ⟨i, fun d => d⟩ from rfl, h]
  generalize α.app (P.Dir i) ⟨i, fun d => d⟩ = y
  obtain ⟨j, k⟩ := y
  rfl

theorem part2 (P : Poly) : Function.Bijective (fun x : eval P PUnit => (x.1 : ev1 P)) := by
  refine ⟨?_, fun i => ⟨⟨i, fun _ => PUnit.unit⟩, rfl⟩⟩
  rintro ⟨i, g⟩ ⟨j, h⟩ (e : i = j)
  subst e
  exact Sigma.ext rfl (heq_of_eq (funext fun _ => rfl))

theorem part8 {A B : Type} {P Q : Poly} (h : B → A) (k : PolyHom P Q) (f : PolyHom (constPoly A) P) :
    adjConstEv0To (polyComp k (polyComp f (constPolyMap h))) =
      fun b => ev0Map k (adjConstEv0To f (h b)) := by
  funext b
  exact Sigma.ext rfl (heq_of_eq (funext fun d =>
    PEmpty.elim (f.onDir (h b) (k.onDir (f.onPos (h b)) d))))

def QSub (P : Poly) (X : Type) (x : eval P X) : Prop :=
  ∀ u v : P.Dir x.1, x.2 u = x.2 v

open Classical in
noncomputable def classify (P : Poly) (i : P.Pos) :
    eval (sumPoly (modS P) (nonConstPart P)) (P.Dir i) :=
  if h : Nonempty (P.Dir i) then ⟨Sum.inr ⟨i, h⟩, fun d => d⟩
  else ⟨Sum.inl ⟨i, fun d => (h ⟨d⟩).elim⟩, fun e => PEmpty.elim e⟩

theorem classify_pos (P : Poly) (i : P.Pos) (h : Nonempty (P.Dir i)) :
    classify P i = ⟨Sum.inr ⟨i, h⟩, fun d => d⟩ := dif_pos h

theorem classify_neg (P : Poly) (i : P.Pos) (h : ¬ Nonempty (P.Dir i)) :
    classify P i = ⟨Sum.inl ⟨i, fun d => (h ⟨d⟩).elim⟩, fun e => PEmpty.elim e⟩ := dif_neg h

def invPos (P : Poly) : ev0 P ⊕ {i : P.Pos // Nonempty (P.Dir i)} → P.Pos
  | Sum.inl x => x.1
  | Sum.inr y => y.1

def invDir (P : Poly) : ∀ s : ev0 P ⊕ {i : P.Pos // Nonempty (P.Dir i)},
    P.Dir (invPos P s) → (sumPoly (modS P) (nonConstPart P)).Dir s
  | Sum.inl x => fun d => x.2 d
  | Sum.inr _ => fun d => d

theorem part24 (P : Poly) :
    Nonempty (PolyIso P (sumPoly (modS P) (nonConstPart P))) ∧
      IsEmpty (ev0 (nonConstPart P)) := by
  refine ⟨⟨⟨⟨fun i => (classify P i).1, fun i => (classify P i).2⟩, ⟨invPos P, invDir P⟩, ?_, ?_⟩⟩,
    ⟨fun ⟨⟨_, hne⟩, g⟩ => hne.elim fun d => PEmpty.elim (g d)⟩⟩
  · apply hom_ext_sigma
    intro i
    show (⟨invPos P (classify P i).1, fun d => (classify P i).2 (invDir P (classify P i).1 d)⟩ :
      eval P (P.Dir i)) = ⟨i, fun d => d⟩
    by_cases h : Nonempty (P.Dir i)
    · rw [classify_pos P i h]
      rfl
    · rw [classify_neg P i h]
      exact Sigma.ext rfl (heq_of_eq (funext fun d => (h ⟨d⟩).elim))
  · apply hom_ext_sigma
    intro s
    show (⟨(classify P (invPos P s)).1, fun d => invDir P s ((classify P (invPos P s)).2 d)⟩ :
      eval (sumPoly (modS P) (nonConstPart P)) ((sumPoly (modS P) (nonConstPart P)).Dir s)) =
        ⟨s, fun d => d⟩
    rcases s with ⟨i, g⟩ | ⟨i, hne⟩
    · show (⟨(classify P i).1, fun d => invDir P (Sum.inl ⟨i, g⟩) ((classify P i).2 d)⟩ :
        eval (sumPoly (modS P) (nonConstPart P)) PEmpty) = ⟨Sum.inl ⟨i, g⟩, fun d => d⟩
      by_cases h : Nonempty (P.Dir i)
      · exfalso
        exact h.elim fun d => PEmpty.elim (g d)
      · rw [classify_neg P i h]
        refine Sigma.ext ?_ ?_
        · show Sum.inl _ = Sum.inl _
          congr 1
          exact Sigma.ext rfl (heq_of_eq (funext fun d => PEmpty.elim (g d)))
        · exact heq_of_eq (funext fun d => PEmpty.elim d)
    · show (⟨(classify P i).1, fun d => invDir P (Sum.inr ⟨i, hne⟩) ((classify P i).2 d)⟩ :
        eval (sumPoly (modS P) (nonConstPart P)) (P.Dir i)) = ⟨Sum.inr ⟨i, hne⟩, fun d => d⟩
      rw [classify_pos P i hne]
      rfl

theorem part23 (P : Poly) :
    (Nonempty (PolyIso (modL P) P) ↔ ∀ i : P.Pos, ∃ d₀ : P.Dir i, ∀ d : P.Dir i, d = d₀) ∧
      (Nonempty (PolyIso P (modR P)) ↔ ∀ i : P.Pos, IsEmpty (P.Dir i)) ∧
      (Nonempty (PolyIso (modS P) P) ↔ ∀ i : P.Pos, IsEmpty (P.Dir i)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨⟨t, s, _, h2⟩⟩ i
    have key : (⟨(polyComp t s).onPos i, (polyComp t s).onDir i⟩ : eval P (P.Dir i)) =
        ⟨(polyId P).onPos i, (polyId P).onDir i⟩ := by rw [h2]
    have hQ : QSub P (P.Dir i) ⟨(polyComp t s).onPos i, (polyComp t s).onDir i⟩ := by
      intro u v
      rfl
    rw [key] at hQ
    unfold QSub at hQ
    exact ⟨s.onDir i PUnit.unit, fun d => hQ d _⟩
  · intro h
    refine ⟨⟨⟨fun i => i, fun _ _ => PUnit.unit⟩, ⟨fun i => i, fun i _ => (h i).choose⟩, rfl, ?_⟩⟩
    apply hom_ext_sigma
    intro i
    exact Sigma.ext rfl (heq_of_eq (funext fun d => ((h i).choose_spec d).symm))
  · rintro ⟨⟨t, s, h1, _⟩⟩ i
    have e : s.onPos (t.onPos i) = i := congrFun (congrArg PolyHom.onPos h1) i
    exact ⟨fun d => PEmpty.elim (s.onDir (t.onPos i) (cast (congrArg P.Dir e.symm) d))⟩
  · intro h
    refine ⟨⟨⟨fun i => i, fun _ e => PEmpty.elim e⟩,
      ⟨fun i => i, fun i d => (@IsEmpty.false _ (h i) d).elim⟩, ?_, const_ext _ _ rfl⟩⟩
    apply hom_ext_sigma
    intro i
    exact Sigma.ext rfl (heq_of_eq (funext fun d => (@IsEmpty.false _ (h i) d).elim))
  · rintro ⟨⟨t, s, _, h2⟩⟩ i
    have e : t.onPos (s.onPos i) = i := congrFun (congrArg PolyHom.onPos h2) i
    exact ⟨fun d => PEmpty.elim (t.onDir (s.onPos i) (cast (congrArg P.Dir e.symm) d))⟩
  · intro h
    refine ⟨⟨⟨fun x => x.1, fun x d => x.2 d⟩,
      ⟨fun i => ⟨i, fun d => (@IsEmpty.false _ (h i) d).elim⟩, fun _ e => PEmpty.elim e⟩,
      const_ext _ _ (funext fun x => Sigma.ext rfl (heq_of_eq (funext fun d => PEmpty.elim (x.2 d)))),
      ?_⟩⟩
    apply hom_ext_sigma
    intro i
    exact Sigma.ext rfl (heq_of_eq (funext fun d => (@IsEmpty.false _ (h i) d).elim))

theorem part22 (P : Poly) :
    Nonempty (PolyIso (modL (modL P)) (modL P)) ∧
      Nonempty (PolyIso (modR (modR P)) (modR P)) ∧
      Nonempty (PolyIso (modS (modS P)) (modS P)) := by
  refine ⟨⟨⟨polyId (modL P), polyId (modL P), rfl, rfl⟩⟩,
    ⟨⟨polyId (modR P), polyId (modR P), rfl, rfl⟩⟩, ⟨⟨⟨fun x => x.1, fun _ e => PEmpty.elim e⟩,
      ⟨fun y => ⟨y, fun e => e⟩, fun _ e => PEmpty.elim e⟩, ?_, const_ext _ _ rfl⟩⟩⟩
  exact const_ext _ _ (funext fun x => Sigma.ext rfl (heq_of_eq (funext fun e => PEmpty.elim e)))

end OMA.S_mo_427297

open OMA.S_mo_427297 in
theorem OMA.solution : type_of% @OMA.S_mo_427297.main := by
  refine ⟨fun P Q => ⟨fun f => rfl, part1b⟩, part2, fun A P => ⟨fun f => rfl, fun g => rfl⟩,
    fun h k f => rfl, fun P A => ⟨fun f => const_ext _ _ rfl, fun g => rfl⟩, fun k h f => rfl,
    fun A P => ⟨fun f => rfl, fun g => rfl⟩, part8, ?_, ?_, ⟨fun ⟨i, _⟩ => PEmpty.elim i⟩, ?_,
    ⟨fun i => PEmpty.elim i⟩, fun P Q => ⟨rfl, rfl⟩, fun A => ⟨fun ⟨_, g⟩ => PEmpty.elim (g PUnit.unit)⟩,
    ?_, ?_, fun f x => rfl, ?_, ?_, ?_, part22, part23, part24⟩
  · intro A B
    exact ⟨fun f g h => congrArg PolyHom.onPos h, fun F => ⟨F.onPos, rfl⟩⟩
  · intro A B
    exact ⟨fun f g h => congrArg PolyHom.onPos h, fun F => ⟨F.onPos, const_ext _ _ rfl⟩⟩
  · intro P Q
    refine ⟨fun x => match x with
      | ⟨Sum.inl i, g⟩ => Sum.inl ⟨i, g⟩
      | ⟨Sum.inr j, g⟩ => Sum.inr ⟨j, g⟩,
      fun y => match y with
      | Sum.inl ⟨i, g⟩ => ⟨Sum.inl i, g⟩
      | Sum.inr ⟨j, g⟩ => ⟨Sum.inr j, g⟩, ?_, ?_⟩
    · rintro ⟨i | j, g⟩ <;> rfl
    · rintro (⟨i, g⟩ | ⟨j, g⟩) <;> rfl
  · intro A
    refine ⟨⟨?_, fun a => ⟨⟨a, fun d => d⟩, rfl⟩⟩, rfl, rfl⟩
    rintro ⟨a, g⟩ ⟨b, h⟩ (e : a = b)
    subst e
    exact Sigma.ext rfl (heq_of_eq (funext fun d => PEmpty.elim d))
  · intro P
    rintro ⟨i, g⟩ ⟨j, h⟩ (e : i = j)
    subst e
    exact Sigma.ext rfl (heq_of_eq (funext fun d => PEmpty.elim (g d)))
  · intro P
    constructor
    · rintro ⟨_, hs⟩ i
      obtain ⟨⟨j, g⟩, rfl⟩ := hs i
      exact ⟨fun d => PEmpty.elim (g d)⟩
    · intro h
      refine ⟨?_, fun i => ⟨⟨i, fun d => (@IsEmpty.false _ (h i) d).elim⟩, rfl⟩⟩
      rintro ⟨i, g⟩ ⟨j, k⟩ (e : i = j)
      subst e
      exact Sigma.ext rfl (heq_of_eq (funext fun d => PEmpty.elim (g d)))
  · intro P Q
    exact ⟨fun f => ⟨f.onPos, fun _ e => PEmpty.elim e⟩, fun g => ⟨g.onPos, fun _ _ => PUnit.unit⟩,
      fun f => rfl, fun g => const_ext _ _ rfl⟩
  · intro P Q
    exact ⟨fun f => ⟨fun i => ⟨f.onPos i, f.onDir i⟩, fun _ e => PEmpty.elim e⟩,
      fun g => ⟨fun i => (g.onPos i).1, fun i d => (g.onPos i).2 d⟩, fun f => rfl,
      fun g => const_ext _ _ rfl⟩
