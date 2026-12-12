import OMAStatements.S_mo_451072
import Mathlib

-- Problem: mo-451072
-- Upstream: https://mathoverflow.net/questions/451072
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_451072
open OMA.S_mo_451072

def Good (h : Nat) (f : ArithForm) :=
  IsFlatAtom f ∧ ∀ u v, AcrossEdge f u v → u = h ∨ v = h

lemma ac {h f} (hf : Good h f) : IsAcyclic f := by
  rintro lst ⟨hl, hn, he, hc⟩
  have a := hf.2 _ _ (he 0 (by omega))
  have b := hf.2 _ _ (he 1 (by omega))
  have d := hf.2 _ _ (hc (by omega) (by omega))
  have ne (i j : Nat) (hi : i < lst.length) (hj : j < lst.length) (hij : i ≠ j) :
      lst[i] ≠ lst[j] := by
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · exact List.pairwise_iff_getElem.mp hn i j hi hj hlt
    · exact Ne.symm (List.pairwise_iff_getElem.mp hn j i hj hi hlt)
  have := ne 0 1 (by omega) (by omega) (by omega)
  have := ne 0 2 (by omega) (by omega) (by omega)
  have := ne 1 (lst.length - 1) (by omega) (by omega) (by omega)
  simp only [Nat.reduceAdd] at a b
  grind

lemma bound (t : ArithTerm) : ∃ n, ∀ v, n ≤ v → ¬ TermHasVar t v := by
  induction t with
  | zero => exact ⟨0, by simp [TermHasVar]⟩
  | var i => exact ⟨i+1, by simp [TermHasVar]; omega⟩
  | succ t ih => simpa only [TermHasVar] using ih
  | add t s it is | mul t s it is =>
    obtain ⟨a,ha⟩ := it
    obtain ⟨b,hb⟩ := is
    exact ⟨max a b, fun v hv => by simp [TermHasVar, ha v (by omega), hb v (by omega)]⟩

lemma unchanged (M : ArithStruct) (ρ : Nat → M.Dom) (i : Nat) (d : M.Dom)
    (t : ArithTerm) (ht : ¬ TermHasVar t i) :
    evalTerm M (updateEnv ρ i d) t = evalTerm M ρ t := by
  induction t <;> simp_all [TermHasVar, evalTerm, updateEnv]

def Represents (h : Nat) (t : ArithTerm) :=
  ∀ z : Nat, z ≠ h → ∃ f, Good h f ∧
    (∀ v, FormHasFreeVar f v ↔ TermHasVar t v ∨ z = v) ∧
    ∀ M ρ, Sat M ρ f ↔ evalTerm M ρ t = ρ z

lemma pair {h : Nat} {t s : ArithTerm} (it : Represents h t) (is : Represents h s)
    (P : ∀ M : ArithStruct, M.Dom → M.Dom → (Nat → M.Dom) → Prop)
    (V : Nat → Prop)
    (build : ∀ x y : Nat, x ≠ h → y ≠ h → x ≠ y → ¬ V x → ¬ V y →
      ∃ f, Good h f ∧ (∀ v, FormHasFreeVar f v ↔ x = v ∨ y = v ∨ V v) ∧
      ∀ M ρ, Sat M ρ f ↔ P M (ρ x) (ρ y) ρ)
    (stable : ∀ M a b ρ i d, ¬ V i → P M a b (updateEnv ρ i d) = P M a b ρ)
    (fin : ∃ n, ∀ v, n ≤ v → ¬ V v) :
    ∃ f, Good h f ∧ (∀ v, FormHasFreeVar f v ↔ (TermHasVar t v ∨ TermHasVar s v) ∨ V v) ∧
      ∀ M ρ, Sat M ρ f ↔ P M (evalTerm M ρ t) (evalTerm M ρ s) ρ := by
  obtain ⟨a,ha⟩ := bound t
  obtain ⟨b,hb⟩ := bound s
  obtain ⟨lst,hc⟩ := fin
  let x := a+b+lst+h+1
  let y := x+1
  have xh : x ≠ h := by omega
  have yh : y ≠ h := by omega
  have xy : x ≠ y := by omega
  have vx := hc x (by omega)
  have vy := hc y (by omega)
  obtain ⟨f,⟨ff,ef⟩,vf,sf⟩ := it x xh
  obtain ⟨g,⟨fg,eg⟩,vg,sg⟩ := is y yh
  obtain ⟨k,⟨fk,ek⟩,vk,sk⟩ := build x y xh yh xy vx vy
  refine ⟨.ex x (.ex y (.and f (.and g k))), ⟨by simp [IsFlatAtom, ff, fg, fk], ?_⟩, ?_, ?_⟩
  · intro u v e
    simp only [AcrossEdge] at e
    exact e.elim (ef u v) (Or.rec (eg u v) (ek u v))
  · intro v
    have := ha x (by omega)
    have := ha y (by omega)
    have := hb x (by omega)
    have := hb y (by omega)
    simp only [FormHasFreeVar, vf, vg, vk]
    grind
  · intro M ρ
    simp only [Sat, sf, sg, sk, unchanged _ _ y _ t (ha y (by omega)),
      unchanged _ _ x _ t (ha x (by omega)), unchanged _ _ y _ s (hb y (by omega)),
      unchanged _ _ x _ s (hb x (by omega)), stable _ _ _ _ y _ vy, stable _ _ _ _ x _ vx]
    simp [updateEnv, xy]

lemma represent (h : Nat) (t : ArithTerm) (ht : ¬ TermHasVar t h) : Represents h t := by
  induction t with
  | zero =>
    intro z _
    exact ⟨.eq .zero (.var z), ⟨⟨True.intro, Or.inr ⟨z,rfl⟩⟩,
      by simp [AcrossEdge, TermHasVar]⟩, fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  | var i =>
    intro z zh
    change i ≠ h at ht
    refine ⟨.ex h (.and (.eq (.var i) (.var h)) (.eq (.var z) (.var h))), ?_, ?_, ?_⟩
    · simp [Good, IsFlatAtom, IsFlatTerm, AcrossEdge, TermHasVar]
      grind
    · intro v
      simp only [FormHasFreeVar, TermHasVar]
      grind
    · simp [Sat, evalTerm, updateEnv, ht, zh, eq_comm]
  | succ t it =>
    change ¬ TermHasVar t h at ht
    intro z zh
    simp only [TermHasVar, evalTerm]
    have dup (v : Nat) : TermHasVar t v ↔ TermHasVar t v ∨ TermHasVar t v := by simp
    conv => enter [1, f, 2, 1, v, 2, 1]; rw [dup]
    refine pair (it ht) (it ht) (fun M a _ ρ => M.succ a = ρ z)
      (fun v => z = v) ?_ (by intro M a b ρ i d hi; simp [updateEnv, hi]) ⟨z+1, by intros; omega⟩
    intro x y xh yh _ _ _
    refine ⟨.ex h (.and (.eq (.succ (.var x)) (.var h))
      (.and (.eq (.var z) (.var h)) (.eq (.var y) (.var y)))), ?_, ?_, ?_⟩
    · simp [Good, IsFlatAtom, IsFlatTerm, AcrossEdge, TermHasVar]
      grind
    · intro v
      simp only [FormHasFreeVar, TermHasVar]
      grind
    · simp [Sat, evalTerm, updateEnv, xh, zh, eq_comm]
  | add t s it is =>
    simp only [TermHasVar, not_or] at ht
    intro z zh
    simp only [TermHasVar, evalTerm] 
    refine pair (it ht.1) (is ht.2) (fun M a b ρ => M.add a b = ρ z)
      (fun v => z = v) ?_ (by intro M a b ρ i d hi; simp [updateEnv, hi]) ⟨z+1, by intros; omega⟩
    intro x y xh yh _ _ _
    refine ⟨.ex h (.and (.eq (.add (.var x) (.var y)) (.var h))
      (.eq (.var z) (.var h))), ?_, ?_, ?_⟩
    · simp [Good, IsFlatAtom, IsFlatTerm, AcrossEdge, TermHasVar]
      grind
    · intro v
      simp only [FormHasFreeVar, TermHasVar]
      grind
    · simp [Sat, evalTerm, updateEnv, xh, yh, zh, eq_comm]
  | mul t s it is =>
    simp only [TermHasVar, not_or] at ht
    intro z zh
    simp only [TermHasVar, evalTerm] 
    refine pair (it ht.1) (is ht.2) (fun M a b ρ => M.mul a b = ρ z)
      (fun v => z = v) ?_ (by intro M a b ρ i d hi; simp [updateEnv, hi]) ⟨z+1, by intros; omega⟩
    intro x y xh yh _ _ _
    refine ⟨.ex h (.and (.eq (.mul (.var x) (.var y)) (.var h))
      (.eq (.var z) (.var h))), ?_, ?_, ?_⟩
    · simp [Good, IsFlatAtom, IsFlatTerm, AcrossEdge, TermHasVar]
      grind
    · intro v
      simp only [FormHasFreeVar, TermHasVar]
      grind
    · simp [Sat, evalTerm, updateEnv, xh, yh, zh, eq_comm]

lemma reduceForm (f : ArithForm) : ∃ n : Nat, ∀ h, n ≤ h →
    ∃ g, Good h g ∧ (∀ v, FormHasFreeVar g v ↔ FormHasFreeVar f v) ∧
      ∀ M ρ, Sat M ρ g ↔ Sat M ρ f := by
  induction f with
  | bot => exact ⟨0, fun _ _ => ⟨.bot, ⟨True.intro, by simp [AcrossEdge]⟩,
      fun _ => Iff.rfl, fun _ _ => Iff.rfl⟩⟩
  | eq t s =>
    obtain ⟨a,ha⟩ := bound t
    obtain ⟨b,hb⟩ := bound s
    refine ⟨max a b, fun h hh => ?_⟩
    have r := pair (represent h t (ha h (by omega))) (represent h s (hb h (by omega)))
      (fun _ a b _ => a = b) (fun _ => False) (by
        intro x y xh yh _ _ _
        refine ⟨.ex h (.and (.eq (.var y) (.var h)) (.eq (.var x) (.var h))), ?_, ?_, ?_⟩
        · simp [Good, IsFlatAtom, IsFlatTerm, AcrossEdge, TermHasVar]
          grind
        · intro v
          simp only [FormHasFreeVar, TermHasVar]
          grind
        · simp [Sat, evalTerm, updateEnv, xh, yh]) (by intros; rfl) ⟨0, by simp⟩
    simpa only [or_false, FormHasFreeVar, Sat] using r
  | lt t s =>
    obtain ⟨a,ha⟩ := bound t
    obtain ⟨b,hb⟩ := bound s
    refine ⟨max a b, fun h hh => ?_⟩
    have r := pair (represent h t (ha h (by omega))) (represent h s (hb h (by omega)))
      (fun M a b _ => M.lt a b) (fun _ => False) (by
        intro x y xh yh _ _ _
        refine ⟨.ex h (.and (.eq (.var y) (.var h)) (.lt (.var x) (.var h))), ?_, ?_, ?_⟩
        · simp [Good, IsFlatAtom, IsFlatTerm, AcrossEdge, TermHasVar]
          grind
        · intro v
          simp only [FormHasFreeVar, TermHasVar]
          grind
        · simp [Sat, evalTerm, updateEnv, xh, yh]) (by intros; rfl) ⟨0, by simp⟩
    simpa only [or_false, FormHasFreeVar, Sat] using r
  | and f g it is =>
    obtain ⟨a,ha⟩ := it
    obtain ⟨b,hb⟩ := is
    refine ⟨max a b, fun h hh => ?_⟩
    obtain ⟨p,⟨fp,ep⟩,vp,sp⟩ := ha h (by omega)
    obtain ⟨q,⟨fq,eq⟩,vq,sq⟩ := hb h (by omega)
    exact ⟨.and p q, ⟨⟨fp,fq⟩, fun u v e => Or.elim e (ep u v) (eq u v)⟩,
      by simp [FormHasFreeVar, vp, vq], by simp [Sat, sp, sq]⟩
  | or f g it is =>
    obtain ⟨a,ha⟩ := it
    obtain ⟨b,hb⟩ := is
    refine ⟨max a b, fun h hh => ?_⟩
    obtain ⟨p,⟨fp,ep⟩,vp,sp⟩ := ha h (by omega)
    obtain ⟨q,⟨fq,eq⟩,vq,sq⟩ := hb h (by omega)
    exact ⟨.or p q, ⟨⟨fp,fq⟩, fun u v e => Or.elim e (ep u v) (eq u v)⟩,
      by simp [FormHasFreeVar, vp, vq], by simp [Sat, sp, sq]⟩
  | imp f g it is =>
    obtain ⟨a,ha⟩ := it
    obtain ⟨b,hb⟩ := is
    refine ⟨max a b, fun h hh => ?_⟩
    obtain ⟨p,⟨fp,ep⟩,vp,sp⟩ := ha h (by omega)
    obtain ⟨q,⟨fq,eq⟩,vq,sq⟩ := hb h (by omega)
    exact ⟨.imp p q, ⟨⟨fp,fq⟩, fun u v e => Or.elim e (ep u v) (eq u v)⟩,
      by simp [FormHasFreeVar, vp, vq], by simp [Sat, sp, sq]⟩
  | all i f it =>
    obtain ⟨a,ha⟩ := it
    refine ⟨a, fun h hh => ?_⟩
    obtain ⟨p,hp,vp,sp⟩ := ha h hh
    exact ⟨.all i p, hp, by simp [FormHasFreeVar, vp], by simp [Sat, sp]⟩
  | ex i f it =>
    obtain ⟨a,ha⟩ := it
    refine ⟨a, fun h hh => ?_⟩
    obtain ⟨p,hp,vp,sp⟩ := ha h hh
    exact ⟨.ex i p, hp, by simp [FormHasFreeVar, vp], by simp [Sat, sp]⟩

def standard : ArithStruct :=
  ⟨Nat, 0, Nat.succ, Nat.add, Nat.mul, Nat.lt⟩

def plus : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a+b)
  | _, _ => none

def times : Option Nat → Option Nat → Option Nat
  | some a, some b => some (a*b)
  | none, some 0 => some 0
  | _, _ => none

def less : Option Nat → Option Nat → Prop
  | _, none => True
  | none, some _ => False
  | some a, some b => a < b

def extended : ArithStruct :=
  ⟨Option Nat, some 0, Option.map Nat.succ, plus, times, less⟩

lemma standardQ : ModelsTheory standard robinsonQ := by
  intro f hf ρ
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Sat, negForm, evalTerm, updateEnv, standard]
  all_goals intros; first | omega | grind

lemma extendedQ : ModelsTheory extended robinsonQ := by
  intro f hf ρ
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Sat, negForm, evalTerm, updateEnv, extended]
  · rintro (_|a) (_|b) <;> simp
  · rintro (_|(_|a))
    · exact Or.inr ⟨none,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨some a,rfl⟩
  · rintro (_|a) <;> rfl
  · rintro (_|a) (_|b) <;> rfl
  · rintro (_|a) <;> rfl
  · rintro (_|a) (_|(_|b)) <;> rfl
  · rintro (_|a) <;> simp [less]
  · rintro (_|a) (_|b) <;> simp [less] <;> omega

lemma separate {T M N g} (hm : ModelsTheory M T) (hn : ModelsTheory N T)
    (hs : IsSentence g) (hf : IsFlatAtom g) (ha : IsAcyclic g)
    (p : ModelsSentence M g) (q : ModelsSentence N (negForm g)) :
    ¬ Entails T g ∧ ¬ Entails T (negForm g) ∧ ¬ IsAcyclicallyComplete T := by
  have a : ¬ Entails T g := fun e => q (fun _ => N.zero) (e N hn _)
  have b : ¬ Entails T (negForm g) := fun e => e M hm (fun _ => M.zero) (p _)
  exact ⟨a,b,fun e => (e g hs hf ha).elim a b⟩

end OMA.Aux_mo_451072

open OMA.S_mo_451072 OMA.Aux_mo_451072

theorem OMA.solution : type_of% @OMA.S_mo_451072.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro f
    obtain ⟨n,r⟩ := reduceForm f
    obtain ⟨g,hg,v,s⟩ := r n (Nat.le_refl n)
    exact ⟨g,hg.1,⟨n,hg.2⟩,ac hg,v,s⟩
  · intro T
    refine ⟨fun e f hs _ _ => e f hs, ?_⟩
    intro e f hs
    obtain ⟨n,r⟩ := reduceForm f
    obtain ⟨g,hg,v,s⟩ := r n (Nat.le_refl n)
    rcases e g (fun i hi => hs i ((v i).mp hi)) hg.1 (ac hg) with p|p
    · exact Or.inl fun M hm ρ => (s M ρ).mp (p M hm ρ)
    · exact Or.inr fun M hm ρ hf => p M hm ρ ((s M ρ).mpr hf)
  · intro T M N f hm hn hs p q
    obtain ⟨n,r⟩ := reduceForm f
    obtain ⟨g,hg,v,s⟩ := r n (Nat.le_refl n)
    have h : IsSentence g := fun i hi => hs i ((v i).mp hi)
    have a : ModelsSentence M g := fun ρ => (s M ρ).mpr (p ρ)
    have b : ModelsSentence N (negForm g) := fun ρ e => q ρ ((s N ρ).mp e)
    exact ⟨g,h,hg.1,ac hg,a,b,separate hm hn h hg.1 (ac hg) a b⟩
  · let g := ArithForm.ex 0 (.eq (.succ (.var 0)) (.var 0))
    have h : IsSentence g := by simp [IsSentence, g, FormHasFreeVar, TermHasVar]; grind
    have hg : Good 0 g := by
      simp [Good, g, IsFlatAtom, IsFlatTerm, AcrossEdge, TermHasVar]
      grind
    have p : ModelsSentence extended g := fun _ => ⟨none,rfl⟩
    have q : ModelsSentence standard (negForm g) := by
      simp [ModelsSentence, standard, negForm, g, Sat, evalTerm, updateEnv]
    exact ⟨extended,standard,g,extendedQ,standardQ,h,hg.1,ac hg,
      by simp [g, IsRectified, FormHasBoundVar],p,q,
      (separate extendedQ standardQ h hg.1 (ac hg) p q).2.2⟩
