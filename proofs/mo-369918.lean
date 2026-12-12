import OMAStatements.S_mo_369918
import Mathlib

/-!
For Conway comparison use the pair of birthdays in decreasing order as
a lexicographic measure. The three cyclic instances of transitivity follow
together by induction on three birthdays.

An ordinary merged game lies between its least and greatest constituents.
Indeed a Left option of any constituent cannot be at least the greatest,
while all Right options of the greatest are available in the merged game.
The opposite bound is dual.

Now induct on the largest birthday. Every superposed Left option is at
most its greatest constituent by induction. That constituent itself is an
ordinary Left option. The same argument with least constituents works for
Right. Conversely all singleton moves are allowed and their quantum values
agree with the ordinary ones by induction. This proves equivalence even
when the merged game is fuzzy, as happens for the pair of +1 and −1.
-/

open OMA.S_mo_369918 Ordinal

namespace Quantum

universe u
variable {α : Type u}

variable (G : Arena α)

noncomputable def ht (x : Pos α) : Ordinal.{u} := x.2.sup G.rank

theorem drops {b x y} (h : Move G b x y) : ht G y < ht G x := by
  obtain ⟨a, ha, he⟩ := y.2.exists_mem_eq_sup h.2.1 G.rank
  obtain ⟨c, hc, he'⟩ := h.2.2.2 a ha
  unfold ht
  rw [he]
  exact (G.drops he').trans_le (Finset.le_sup hc)

noncomputable def weight (p : Pos α × Pos α) : Ordinal.{u} ×ₗ Ordinal.{u} :=
  toLex (max (ht G p.1) (ht G p.2), min (ht G p.1) (ht G p.2))

theorem weight_lt {x a : Pos α} (h : ht G a < ht G x) (y : Pos α) :
    weight G (y, a) < weight G (x, y) := by
  unfold weight
  dsimp
  rw [max_comm (ht G y), min_comm (ht G y)]
  by_cases hxy : ht G y < ht G x
  · rw [max_eq_left hxy.le]
    exact Prod.Lex.left _ _ (max_lt h hxy)
  · have hxy' := le_of_not_gt hxy
    rw [max_eq_right hxy', max_eq_right (h.le.trans hxy'), min_eq_left hxy',
      min_eq_left (h.le.trans hxy')]
    exact Prod.Lex.right _ h

theorem weight_lt' {y a : Pos α} (h : ht G a < ht G y) (x : Pos α) :
    weight G (a, x) < weight G (x, y) := by
  simpa only [weight, max_comm (ht G x), min_comm (ht G x)] using weight_lt G h x

theorem order_exists : ∃! R, Conway G R := by
  let wf := InvImage.wf (weight G) wellFounded_lt
  let step := fun (p : Pos α × Pos α)
    (f : (q : Pos α × Pos α) → weight G q < weight G p → Prop) =>
      (∀ l, (h : Move G true p.1 l) → ¬ f (p.2, l) (weight_lt G (drops G h) p.2)) ∧
      (∀ r, (h : Move G false p.2 r) → ¬ f (r, p.1) (weight_lt' G (drops G h) p.1))
  let R := fun x y => wf.fix (C := fun _ => Prop) step (x,y)
  have hc : Conway G R := by
    intro x y
    exact iff_of_eq (wf.fix_eq (C := fun _ => Prop) step (x,y))
  refine ⟨R,hc,?_⟩
  intro S hs
  have uniq : ∀ p : Pos α × Pos α, S p.1 p.2 ↔ R p.1 p.2 := by
    intro p
    induction p using wf.induction with
    | h p ih =>
      rw [hs, hc]
      exact and_congr
        (forall_congr' fun l => forall_congr' fun h =>
          not_congr (ih (p.2,l) (weight_lt G (drops G h) p.2)))
        (forall_congr' fun r => forall_congr' fun h =>
          not_congr (ih (r,p.1) (weight_lt' G (drops G h) p.1)))
  funext x y
  exact propext (uniq (x,y))

variable {G} {R : Pos α → Pos α → Prop}

theorem self (h : Conway G R) : ∀ x, R x x := by
  intro x
  induction x using (InvImage.wf (ht G) wellFounded_lt).induction with
  | h x ih =>
    rw [h]
    exact ⟨fun l hl he => (h _ _).mp he |>.1 _ hl <| ih l (drops G hl),
      fun r hr he => (h _ _).mp he |>.2 _ hr <| ih r (drops G hr)⟩

def Tri (R : Pos α → Pos α → Prop) (x y z : Pos α) : Prop :=
  R x y → R y z → R x z

theorem tri_step (h : Conway G R) {x y z}
    (hl : ∀ l, Move G true x l → Tri R y z l)
    (hr : ∀ r, Move G false z r → Tri R r x y) : Tri R x y z := by
  intro hxy hyz
  exact (h _ _).mpr ⟨fun l hm he => ((h _ _).mp hxy).1 l hm (hl l hm hyz he),
    fun r hm he => ((h _ _).mp hyz).2 r hm (hr r hm he hxy)⟩

theorem chain (h : Conway G R) {x y z} : R x y → R y z → R x z := by
  let wt := fun p : Pos α × Pos α × Pos α =>
    toLex (ht G p.1, toLex (ht G p.2.1, ht G p.2.2))
  have all : ∀ p : Pos α × Pos α × Pos α,
      Tri R p.1 p.2.1 p.2.2 ∧ Tri R p.2.1 p.2.2 p.1 ∧ Tri R p.2.2 p.1 p.2.1 := by
    intro p
    induction p using (InvImage.wf wt wellFounded_lt).induction with
    | h p ih =>
      obtain ⟨a,b,c⟩ := p
      have ha := fun {d e} (he : Move G d a e) =>
        ih (e,b,c) (Prod.Lex.left _ _ (drops G he))
      have hb := fun {d e} (he : Move G d b e) =>
        ih (a,e,c) (Prod.Lex.right _ (Prod.Lex.left _ _ (drops G he)))
      have hc := fun {d e} (he : Move G d c e) =>
        ih (a,b,e) (Prod.Lex.right _ (Prod.Lex.right _ (drops G he)))
      exact ⟨tri_step h (fun _ he => (ha he).2.1) (fun _ he => (hc he).2.2),
        tri_step h (fun _ he => (hb he).2.2) (fun _ he => (ha he).1),
        tri_step h (fun _ he => (hc he).1) (fun _ he => (hb he).2.1)⟩
  exact (all (x,y,z)).1

theorem singleton_move {s : Finset α} {b : Bool} {c a : α} {t : Bool}
    (hc : c ∈ s) (he : G.edge b c a) : Move G b (t,s) (t,{a}) := by
  refine ⟨rfl,Finset.singleton_nonempty _,fun _ => Finset.card_singleton _,?_⟩
  intro d hd
  rw [Finset.mem_singleton.mp hd]
  exact ⟨c,hc,he⟩

theorem classical_move {s : Finset α} {b : Bool} {y}
    (h : Move G b (merged s) y) : ∃ a ∈ s, ∃ c, G.edge b a c ∧ y = basic c := by
  obtain ⟨c,hc⟩ := Finset.card_eq_one.mp (h.2.2.1 rfl)
  obtain ⟨a,ha,he⟩ := h.2.2.2 c (by rw [hc]; exact Finset.mem_singleton_self _)
  exact ⟨a,ha,c,he,Prod.ext h.1 hc⟩

theorem from_basic {a : α} {b : Bool} {y}
    (h : Move G b (basic a) y) : ∃ c, G.edge b a c ∧ y = basic c := by
  obtain ⟨d,hd,h'⟩ := classical_move h
  exact (Finset.mem_singleton.mp hd) ▸ h'

theorem by_edge {b : Bool} {a c} (he : G.edge b a c) :
    Move G b (basic a) (basic c) :=
  singleton_move (Finset.mem_singleton_self _) he

theorem inherited {a c : α} {b} (hn : Number G R a) (he : G.edge b a c) :
    Number G R c := by
  intro d hd
  exact hn d ((Relation.ReflTransGen.single ⟨b,he⟩).trans hd)

theorem sides (h : Conway G R) {a : α} (hn : Number G R a) :
    (∀ c, G.edge true a c → R (basic c) (basic a)) ∧
    (∀ c, G.edge false a c → R (basic a) (basic c)) := by
  induction a using (InvImage.wf G.rank wellFounded_lt).induction with
  | h a ih =>
    constructor
    · intro c he
      rw [h]
      constructor
      · intro l hl hal
        obtain ⟨d,hd,rfl⟩ := from_basic hl
        exact ((h _ _).mp (self h (basic a))).1 _ (by_edge he)
          (chain h hal ((ih c (G.drops he) (inherited hn he)).1 d hd))
      · intro r hr
        obtain ⟨d,hd,rfl⟩ := from_basic hr
        exact (hn a .refl c d he hd).2
    · intro c he
      rw [h]
      constructor
      · intro l hl
        obtain ⟨d,hd,rfl⟩ := from_basic hl
        exact (hn a .refl d c hd he).2
      · intro r hr hra
        obtain ⟨d,hd,rfl⟩ := from_basic hr
        exact ((h _ _).mp (self h (basic a))).2 _ (by_edge he)
          (chain h ((ih c (G.drops he) (inherited hn he)).2 d hd) hra)

theorem comparable (h : Conway G R) {a c : α} (ha : Number G R a) (hc : Number G R c) :
    R (basic a) (basic c) ∨ R (basic c) (basic a) := by
  by_cases hca : R (basic c) (basic a)
  · exact Or.inr hca
  left
  rw [h]
  constructor
  · intro l hl hcl
    obtain ⟨d,hd,rfl⟩ := from_basic hl
    exact hca (chain h hcl ((sides h ha).1 _ hd))
  · intro r hr hra
    obtain ⟨d,hd,rfl⟩ := from_basic hr
    exact hca (chain h ((sides h hc).2 _ hd) hra)

theorem extreme {s : Finset α} (hs : s.Nonempty) {P : α → α → Prop}
    (ht : ∀ {a b c}, P a b → P b c → P a c)
    (hc : ∀ a ∈ s, ∀ b ∈ s, P a b ∨ P b a) :
    ∃ c ∈ s, ∀ a ∈ s, P a c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hs
  | @insert a s ha ih =>
    have inc : s ⊆ insert a s := Finset.subset_insert _ _
    have haa := Finset.mem_insert_self a s
    have hrefl := (hc a haa a haa).elim id id
    by_cases hn : s.Nonempty
    · obtain ⟨b,hb,hh⟩ := ih hn (fun _ h₁ _ h₂ => hc _ (inc h₁) _ (inc h₂))
      rcases hc a haa b (inc hb) with hab|hba
      · refine ⟨b,inc hb,?_⟩
        intro d hd
        rcases Finset.mem_insert.mp hd with rfl|hd
        · exact hab
        · exact hh _ hd
      · refine ⟨a,haa,?_⟩
        intro d hd
        rcases Finset.mem_insert.mp hd with rfl|hd
        · exact hrefl
        · exact ht (hh _ hd) hba
    · refine ⟨a,haa,?_⟩
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl|hd
      · exact hrefl
      · exact (hn ⟨_,hd⟩).elim

theorem bounds (h : Conway G R) {s : Finset α} (hn : ∀ a ∈ s, Number G R a)
    (hs : s.Nonempty) : ∃ m ∈ s, ∃ M ∈ s,
      R (basic m) (merged s) ∧ R (merged s) (basic M) ∧
      ∀ a ∈ s, R (basic m) (basic a) ∧ R (basic a) (basic M) := by
  obtain ⟨M,hM,hmax⟩ := extreme hs (P := fun a c => R (basic a) (basic c))
    (fun h₁ h₂ => chain h h₁ h₂) (fun a ha c hc => comparable h (hn a ha) (hn c hc))
  obtain ⟨m,hm,hmin⟩ := extreme hs (P := fun a c => R (basic c) (basic a))
    (fun h₁ h₂ => chain h h₂ h₁) (fun a ha c hc => comparable h (hn c hc) (hn a ha))
  refine ⟨m,hm,M,hM,?_,?_,fun a ha => ⟨hmin a ha,hmax a ha⟩⟩
  · rw [h]
    constructor
    · intro l hl he
      obtain ⟨c,hc,rfl⟩ := from_basic hl
      exact ((h _ _).mp he).1 _ (singleton_move hm hc) (self h _)
    · intro r hr he
      obtain ⟨a,ha,c,hc,rfl⟩ := classical_move hr
      exact ((h _ _).mp (hmin a ha)).2 _ (by_edge hc) he
  · rw [h]
    constructor
    · intro l hl he
      obtain ⟨a,ha,c,hc,rfl⟩ := classical_move hl
      exact ((h _ _).mp (hmax a ha)).1 _ (by_edge hc) he
    · intro r hr he
      obtain ⟨c,hc,rfl⟩ := from_basic hr
      exact ((h _ _).mp he).2 _ (singleton_move hM hc) (self h _)

theorem collapse (h : Conway G R) {s : Finset α} (hn : ∀ a ∈ s, Number G R a) :
    R (superp s) (merged s) ∧ R (merged s) (superp s) := by
  induction s using (InvImage.wf (fun t => ht G (superp t)) wellFounded_lt).induction with
  | h s ih =>
    have pass {b : Bool} {t} (ht : Move G b (superp s) t) :
        R t (merged t.2) ∧ R (merged t.2) t := by
      have hnum : ∀ a ∈ t.2, Number G R a := by
        intro a ha
        obtain ⟨c,hc,he⟩ := ht.2.2.2 _ ha
        exact inherited (hn _ hc) he
      have teq : superp t.2 = t := Prod.ext ht.1.symm rfl
      have hd := drops G ht
      rw [← teq] at hd
      simpa only [teq] using ih t.2 hd hnum
    have limit {b : Bool} {t} (ht : Move G b (superp s) t) :
        ∃ m ∈ t.2, ∃ M ∈ t.2, R (basic m) t ∧ R t (basic M) := by
      have hnum : ∀ a ∈ t.2, Number G R a := by
        intro a ha
        obtain ⟨c,hc,he⟩ := ht.2.2.2 _ ha
        exact inherited (hn _ hc) he
      obtain ⟨m,hm,M,hM,hl,hr,_⟩ := bounds h hnum ht.2.1
      exact ⟨m,hm,M,hM,chain h hl (pass ht).2,chain h (pass ht).1 hr⟩
    constructor
    · rw [h]
      constructor
      · intro l hl he
        obtain ⟨_,_,c,hc,_,hmax⟩ := limit hl
        obtain ⟨a,ha,hc'⟩ := hl.2.2.2 c hc
        exact ((h _ _).mp (self h (merged s))).1 _ (singleton_move ha hc') (chain h he hmax)
      · intro r hr he
        obtain ⟨a,ha,c,hc,rfl⟩ := classical_move hr
        have hm : Move G false (superp s) (superp {c}) := singleton_move ha hc
        exact ((h _ _).mp he).2 _ hm (pass hm).1
    · rw [h]
      constructor
      · intro l hl he
        obtain ⟨a,ha,c,hc,rfl⟩ := classical_move hl
        have hm : Move G true (superp s) (superp {c}) := singleton_move ha hc
        exact ((h _ _).mp he).1 _ hm (pass hm).2
      · intro r hr he
        obtain ⟨c,hc,_,_,hmin,_⟩ := limit hr
        obtain ⟨a,ha,hc'⟩ := hr.2.2.2 c hc
        exact ((h _ _).mp (self h (merged s))).2 _ (singleton_move ha hc') (chain h hmin he)

theorem single (h : Conway G R) {a : α} (ha : Number G R a) :
    R (superp {a}) (basic a) ∧ R (basic a) (superp {a}) := by
  apply collapse h
  intro c hc
  exact (Finset.mem_singleton.mp hc).symm ▸ ha

theorem reflect (h : Conway G R) {a c : α} (ha : Number G R a) (hc : Number G R c) :
    R (superp {a}) (superp {c}) ↔ R (basic a) (basic c) := by
  have ha' := single h ha
  have hc' := single h hc
  exact ⟨fun hr => chain h (chain h ha'.2 hr) hc'.1,
    fun hr => chain h (chain h ha'.1 hr) hc'.2⟩
/-- Labels 0, 1, 2 represent zero, plus one and minus one.
The last two have one move each, to zero, by opposite players. -/
theorem fuzzy : ∃ G : Arena (Fin 3), ∀ R, Conway G R → Richer G R := by
  let G : Arena (Fin 3) := {
    edge := fun b x y => x = (if b then 1 else 2) ∧ y = 0
    rank := fun x => if x = 0 then 0 else 1
    drops := by
      rintro b x y ⟨rfl,rfl⟩
      cases b <;> simp }
  refine ⟨G, ?_⟩
  intro R h
  have num (a : Fin 3) : Number G R a := by
    intro c _ l r hl hr
    have hc : c = 1 := hl.1
    have hc' : c = 2 := hr.1
    exact absurd (hc.symm.trans hc') (by decide)
  let s : Finset (Fin 3) := {1,2}
  let zero : Pos (Fin 3) := superp {0}
  have still (b : Bool) (x y : Pos (Fin 3)) (hx : x.2 = {0}) : ¬ Move G b x y := by
    intro hm
    obtain ⟨a,ha⟩ := hm.2.1
    obtain ⟨c,hc,he⟩ := hm.2.2.2 a ha
    rw [hx, Finset.mem_singleton] at hc
    have : (0 : Fin 3) = if b then 1 else 2 := hc.symm.trans he.1
    cases b <;> simp at this
  have both (b : Bool) : Move G b (superp s) zero := by
    refine ⟨rfl, Finset.singleton_nonempty _, (by simp [superp]), ?_⟩
    intro a ha
    have ha' : a = 0 := Finset.mem_singleton.mp ha
    exact ⟨if b then 1 else 2, by cases b <;> simp [s,superp], rfl, ha'⟩
  refine ⟨0,s,num 0,⟨1,by simp [s]⟩,fun a _ => num a, ?_, ?_⟩
  · intro hs
    apply ((h _ _).mp hs).1 zero (both true)
    exact (h _ _).mpr ⟨fun _ hm => (still _ _ _ rfl hm).elim,
      fun _ hm => (still _ _ _ rfl hm).elim⟩
  · intro hs
    apply ((h _ _).mp hs).2 zero (both false)
    exact (h _ _).mpr ⟨fun _ hm => (still _ _ _ rfl hm).elim,
      fun _ hm => (still _ _ _ rfl hm).elim⟩

/-- Replacing zero with its equivalent form {-1 | 1} changes the
superposition with +1. Labels 0,1,2,3 denote 0,+1,-1,{-1 | 1}. -/
theorem sensitive : (∃ H : Arena (Fin 4), ∀ R, Conway H R →
        (∀ x, Number H R x) ∧
        R (basic 0) (basic 3) ∧ R (basic 3) (basic 0) ∧
        ¬ R (superp {0, 1}) (superp {3, 1})) := by
  let H : Arena (Fin 4) := {
    edge := fun b x y => (x = (if b then 1 else 2) ∧ y = 0) ∨
      (x = 3 ∧ y = (if b then 2 else 1))
    rank := fun x => (x.val : Ordinal)
    drops := by
      rintro b x y (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> cases b <;> norm_num }
  refine ⟨H, ?_⟩
  intro R h
  have negpos (i : Fin 4) (hi : i = 0 ∨ i = 1) : R (basic 2) (basic i) := by
    refine (h _ _).mpr ⟨?_,?_⟩
    · intro l hl
      obtain ⟨a,ha,_⟩ := from_basic hl
      simp [H] at ha
    · intro r hr
      obtain ⟨a,ha,_⟩ := from_basic hr
      rcases hi with rfl|rfl <;> simp [H] at ha
  have p : Move H true (basic 1) (basic 0) := by_edge (Or.inl ⟨rfl,rfl⟩)
  have n : Move H false (basic 2) (basic 0) := by_edge (Or.inl ⟨rfl,rfl⟩)
  have all (x : Fin 4) : Number H R x := by
    intro c _ l r hl hr
    simp [H] at hl hr
    rcases hl with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp at hr
    subst r
    exact ⟨negpos 1 (Or.inr rfl), fun hh =>
      ((h _ _).mp hh).1 _ p (negpos 0 (Or.inl rfl))⟩
  refine ⟨all, (h _ _).mpr ⟨?_,?_⟩, (h _ _).mpr ⟨?_,?_⟩, ?_⟩
  · intro l hl
    obtain ⟨a,ha,_⟩ := from_basic hl
    simp [H] at ha
  · intro r hr
    obtain ⟨a,ha,rfl⟩ := from_basic hr
    simp [H] at ha
    subst a
    exact fun hh => ((h _ _).mp hh).1 _ p (self h _)
  · intro l hl
    obtain ⟨a,ha,rfl⟩ := from_basic hl
    simp [H] at ha
    subst a
    exact fun hh => ((h _ _).mp hh).2 _ n (self h _)
  · intro r hr
    obtain ⟨a,ha,_⟩ := from_basic hr
    simp [H] at ha
  · intro hle
    have hh : R (merged {0,1}) (merged {3,1}) :=
      chain h (chain h (collapse h (s := {0,1}) (fun a _ => all a)).2 hle)
        (collapse h (s := {3,1}) (fun a _ => all a)).1
    have mr : Move H false (merged {3,1}) (basic 1) :=
      singleton_move (Finset.mem_insert_self _ _) (Or.inr ⟨rfl,rfl⟩)
    apply ((h _ _).mp hh).2 _ mr
    refine (h _ _).mpr ⟨?_,?_⟩
    · intro l hl
      obtain ⟨a,ha,rfl⟩ := from_basic hl
      simp [H] at ha
      subst a
      have ml : Move H true (merged {0,1}) (basic 0) :=
        singleton_move (c := 1) (by simp) (Or.inl ⟨rfl,rfl⟩)
      exact fun hx => ((h _ _).mp hx).1 _ ml (self h _)
    · intro r hr
      obtain ⟨a,ha,c,he,_⟩ := classical_move hr
      simp at ha
      rcases ha with rfl|rfl <;> simp [H] at he


end Quantum

open Quantum

theorem OMA.solution : type_of% @OMA.S_mo_369918.main := by
  intro A G
  refine ⟨order_exists G, ?_, fuzzy, sensitive⟩
  intro R h
  refine ⟨self h, fun _ _ _ => chain h, ?_, ?_⟩
  · intro a c ha hc
    exact ⟨comparable h ha hc, reflect h ha hc⟩
  · intro s hs hn
    obtain ⟨m,hm,M,hM,hl,hr,he⟩ := bounds h hn hs
    have hc := collapse h hn
    exact ⟨hc.1,hc.2,m,hm,M,hM,chain h hl hc.2,chain h hc.1 hr,he⟩
