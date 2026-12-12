import OMAReductions.R_oeis_a351413_R1_H2_R2

/-
Credit: @para1lel. We count the waiting-set chains of @alchemist2014 (#138337)
directly. Write d for the difference between the largest and smallest ranks.
The d nontrivial cuts form a nested chain of proper invariant sets. A Latin
rectangle argument excludes d ≥ 4. For d = 1 and d = 2 each position contributes
at most 14 and 18 chains respectively. For d = 3 a position contributes at most
6, or at most 18 when a 4-set is preserved by all three transitions. In that
case the neighboring positions contribute zero. Thus there are at most
8 + 7 * 14 + 6 * 18 + 3 * 18 = 268 chains.
-/

open Finset OMA.S_oeis_a351413
namespace LatinEight

abbrev X := Fin 8
abbrev Rank := X → X

structure Edge (f g : Rank) : Prop where
  left : Function.Injective f
  right : Function.Injective g
  diff : ∀ x, f x ≠ g x

def Match (f g : Rank) := ∀ x, ∃ y, f y = g x ∧ g y = f x

def blocks (f g : Rank) :=
  univ.filter fun U : Finset X => U.image f = U.image g ∧ U ≠ ∅ ∧ U ≠ univ

def fours (f g : Rank) := (blocks f g).filter fun U => U.card = 4
def little (f g : Rank) := (blocks f g).filter fun U => U.card < 4
def within (f g : Rank) (S : Finset X) := (blocks f g).filter fun U => U ⊆ S

variable {f g h j k : Rank} {U V W Z : Finset X} {x y : X}

lemma memB : U ∈ blocks f g ↔ U.image f = U.image g ∧ U ≠ ∅ ∧ U ≠ univ := by
  simp [blocks]
lemma memF : U ∈ fours f g ↔ U ∈ blocks f g ∧ U.card = 4 := mem_filter
lemma memL : U ∈ little f g ↔ U ∈ blocks f g ∧ U.card < 4 := mem_filter
lemma memW : U ∈ within f g V ↔ U ∈ blocks f g ∧ U ⊆ V := mem_filter
lemma flipB (b : U ∈ blocks f g) : U ∈ blocks g f :=
  memB.mpr ⟨(memB.mp b).1.symm,(memB.mp b).2⟩
lemma flipF (b : U ∈ fours f g) : U ∈ fours g f :=
  memF.mpr ⟨flipB (memF.mp b).1,(memF.mp b).2⟩
lemma Match.rev (m : Match f g) : Match g f := by
  intro x; obtain ⟨y,s,t⟩ := m x; exact ⟨y,t,s⟩
lemma compsz (U : Finset X) : Uᶜ.card = 8 - U.card := by rw [card_compl]; rfl
lemma full {f : Rank} (hf : Function.Injective f) : univ.image f = univ :=
  eq_univ_of_card _ (by rw [card_image_of_injective _ hf, card_univ])
lemma hit (b : U ∈ blocks f g) (hx : x ∈ U) : ∃ y ∈ U, f y = g x :=
  mem_image.mp ((memB.mp b).1.symm ▸ mem_image_of_mem g hx : g x ∈ U.image f)
lemma fromImage (hf : Function.Injective f) (h : f x ∈ U.image f) : x ∈ U := by
  obtain ⟨z,hz,e⟩ := mem_image.mp h
  exact hf e ▸ hz
lemma interEq (hf : Function.Injective f) (hg : Function.Injective g)
    (u : U.image f = U.image g) (v : V.image f = V.image g) :
    (U ∩ V).image f = (U ∩ V).image g := by rw [image_inter _ _ hf,image_inter _ _ hg,u,v]
lemma sumFib {α β : Type} [DecidableEq β] {S : Finset α} {T : Finset β} (r : α → β)
    (p : ∀ x ∈ S, r x ∈ T) : S.card = ∑ y ∈ T, (S.filter (fun x => r x = y)).card := by
  simpa using (sum_fiberwise_of_maps_to p (fun _ => (1:ℕ))).symm
lemma sumUpper {α : Type} {S : Finset α} {r : α → ℕ} {n : ℕ}
    (h : ∀ x ∈ S, r x ≤ n) : ∑ x ∈ S, r x ≤ S.card * n := by
  simpa using sum_le_sum h
lemma pack {S : Finset (Finset X)} (bound : ∀ U ∈ S, U ⊆ V)
    (lo : ∀ U ∈ S, 2 ≤ U.card) (ds : ∀ U ∈ S, ∀ W ∈ S, U ≠ W → Disjoint U W) :
    S.card * 2 ≤ V.card := by
  have d : (S : Set (Finset X)).PairwiseDisjoint id := fun _ a _ b n => ds _ a _ b n
  have sub : S.biUnion id ⊆ V := biUnion_subset.mpr bound
  have k := card_le_card sub
  rw [card_biUnion d] at k
  have q := sum_le_sum lo
  rw [sum_const,smul_eq_mul] at q
  exact q.trans k

namespace Edge
lemma rev (e : Edge f g) : Edge g f := ⟨e.right,e.left,fun x => (e.diff x).symm⟩
variable (e : Edge f g)
include e
lemma comp (u : U ∈ blocks f g) : Uᶜ ∈ blocks f g := by
  obtain ⟨eq,a,b⟩ := memB.mp u
  apply memB.mpr
  refine ⟨?_,by simpa,by simpa⟩
  rw [show Uᶜ = univ \ U from rfl, image_sdiff _ _ e.left, image_sdiff _ _ e.right,full e.left,full e.right,eq]
lemma comp4 (u : U ∈ fours f g) : Uᶜ ∈ fours f g := by
  obtain ⟨t,c⟩ := memF.mp u
  exact memF.mpr ⟨e.comp t,by rw [compsz,c]⟩
lemma two (eq : U.image f = U.image g) (nz : U ≠ ∅) : 2 ≤ U.card := by
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr nz
  obtain ⟨y,hy,xy⟩ := mem_image.mp (eq.symm ▸ mem_image_of_mem g hx : g x ∈ U.image f)
  exact one_lt_card.mpr ⟨y,hy,x,hx,fun z => e.diff x (z ▸ xy)⟩
lemma low (u : U ∈ blocks f g) : 2 ≤ U.card := e.two (memB.mp u).1 (memB.mp u).2.1
lemma high (u : U ∈ blocks f g) : U.card ≤ 6 := by
  have b := e.low (e.comp u); rw [compsz] at b; omega
lemma interLow (u : U ∈ blocks f g) (v : V ∈ blocks f g) (n : ¬ Disjoint U V) :
    2 ≤ (U ∩ V).card := e.two (interEq e.left e.right (memB.mp u).1 (memB.mp v).1)
      (mt disjoint_iff_inter_eq_empty.mpr n)
lemma minus (u : U ∈ blocks f g) (v : V ∈ blocks f g) (n : ¬ U ⊆ V) : 2 ≤ (U \ V).card := by
  refine e.two ?_ (mt sdiff_eq_empty_iff_subset.mp n)
  rw [image_sdiff _ _ e.left,image_sdiff _ _ e.right,(memB.mp u).1,(memB.mp v).1]
lemma atom (u : U ∈ little f g) (v : V ∈ blocks f g) (n : ¬ Disjoint U V) : U ⊆ V := by
  obtain ⟨ub,uc⟩ := memL.mp u
  by_contra no
  have a := e.interLow ub v n
  have b := e.minus ub v no
  have c := card_inter_add_card_sdiff U V
  omega
lemma little_disjoint (u : U ∈ little f g) (v : V ∈ little f g) (n : U ≠ V) : Disjoint U V := by
  by_contra d
  exact n (Subset.antisymm (e.atom u (memL.mp v).1 d)
    (e.atom v (memL.mp u).1 (fun x => d x.symm)))
lemma little_size : (little f g).card ≤ 4 := by
  have h := pack (V := univ) (S := little f g) (fun _ _ => subset_univ _)
    (fun _ h => e.low (memL.mp h).1) (fun _ h _ k => e.little_disjoint h k)
  rw [card_univ,Fintype.card_fin] at h; omega
lemma four_inter (u : U ∈ fours f g) (v : V ∈ fours f g) (n : U ≠ V) (d : ¬Disjoint U V) :
    (U ∩ V).card = 2 := by
  obtain ⟨ub,uc⟩ := memF.mp u
  obtain ⟨vb,vc⟩ := memF.mp v
  have a := e.interLow ub vb d
  have b := e.minus ub vb (fun l => n (eq_of_subset_of_card_le l (by omega)))
  have c := card_inter_add_card_sdiff U V
  omega

lemma four_size : (fours f g).card ≤ 6 := by
  let S := (fours f g).filter fun U => (0 : X) ∈ U
  let T := (fours f g).filter fun U => (0 : X) ∉ U
  have b : T.card ≤ S.card := by
    apply card_le_card_of_injOn (fun u : Finset X => uᶜ)
    · intro U hu
      obtain ⟨u,k⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨e.comp4 u,mem_compl.mpr k⟩
    · intro U _ V _ eq; simpa using congrArg (fun x : Finset X => xᶜ) eq
  have a : S.card ≤ 3 := by
    obtain ⟨y,hy⟩ := (Finite.surjective_of_injective e.left) (g 0)
    let D : Finset X := {0,y}
    have dc : D.card = 2 := by
      have d : (0 : X) ≠ y := fun l => e.diff 0 (l ▸ hy)
      simp [D,d]
    have sub : ∀ U ∈ S, D ⊆ U := by
      intro U hu
      obtain ⟨u,xu⟩ := mem_filter.mp hu
      have yu : y ∈ U := fromImage e.left (by rw [hy,(memB.mp (memF.mp u).1).1]; exact mem_image_of_mem _ xu)
      exact insert_subset xu (singleton_subset_iff.mpr yu)
    let R := S.image fun U => U \ D
    have bound : ∀ U ∈ R, U ⊆ Dᶜ := by
      intro U hu
      obtain ⟨V,_,rfl⟩ := mem_image.mp hu
      exact fun x h => mem_compl.mpr (mem_sdiff.mp h).2
    have lo : ∀ U ∈ R, 2 ≤ U.card := by
      intro U hu
      obtain ⟨V,v,rfl⟩ := mem_image.mp hu
      rw [card_sdiff_of_subset (sub _ v),dc,(memF.mp (mem_filter.mp v).1).2]
    have ds : ∀ U ∈ R, ∀ V ∈ R, U ≠ V → Disjoint U V := by
      intro U hu V hv n
      obtain ⟨A,a,rfl⟩ := mem_image.mp hu
      obtain ⟨B,b,rfl⟩ := mem_image.mp hv
      obtain ⟨a',xa⟩ := mem_filter.mp a
      obtain ⟨b',xb⟩ := mem_filter.mp b
      have c := e.four_inter a' b' (fun t => n (t ▸ rfl)) (fun d => disjoint_left.mp d xa xb)
      have k : D = A ∩ B := eq_of_subset_of_card_le (subset_inter (sub A a) (sub B b)) (by omega)
      rw [disjoint_left]
      intro x hx hy
      exact (mem_sdiff.mp hx).2 (k.symm ▸ mem_inter.mpr ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1⟩)
    have card : R.card = S.card := by
      apply card_image_of_injOn
      intro A a B b eq
      have s := congrArg (fun v => v ∪ D) eq
      simpa only [sdiff_union_of_subset (sub A a),sdiff_union_of_subset (sub B b)] using s
    have w := pack bound lo ds
    rw [card,compsz,dc] at w; omega
  have c : S.card + T.card = (fours f g).card := card_filter_add_card_filter_not ..
  omega

lemma size : (blocks f g).card ≤ 14 := by
  let B := (blocks f g).filter fun U => 4 < U.card
  have bound : B.card ≤ (little f g).card := by
    apply card_le_card_of_injOn (fun u : Finset X => uᶜ)
    · intro U hu
      obtain ⟨u,c⟩ := mem_filter.mp hu
      exact memL.mpr ⟨e.comp u,by rw [compsz]; omega⟩
    · intro U _ V _ eq; simpa using congrArg (fun x : Finset X => xᶜ) eq
  have sub : blocks f g ⊆ little f g ∪ fours f g ∪ B := by
    intro U u
    rcases lt_trichotomy U.card 4 with q|q|q
    · exact mem_union_left _ (mem_union_left _ (memL.mpr ⟨u,q⟩))
    · exact mem_union_left _ (mem_union_right _ (memF.mpr ⟨u,q⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨u,q⟩)
  have u := (card_le_card sub).trans (card_union_le ..)
  have v := card_union_le (little f g) (fours f g)
  have w := e.four_size
  have t := e.little_size
  omega

lemma one_restriction (c : U.card = 4) (n : U ∉ blocks f g) : (within f g U).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro A a B b
  obtain ⟨u,k⟩ := memW.mp a
  obtain ⟨v,l⟩ := memW.mp b
  have lo := e.low u
  have hi := e.low v
  have r : A.card < 4 := lt_of_not_ge fun h => n ((eq_of_subset_of_card_le k (by omega)) ▸ u)
  have s : B.card < 4 := lt_of_not_ge fun h => n ((eq_of_subset_of_card_le l (by omega)) ▸ v)
  by_contra ne
  have d := e.little_disjoint (memL.mpr ⟨u,r⟩) (memL.mpr ⟨v,s⟩) ne
  have eq := eq_of_subset_of_card_le (union_subset k l) (by rw [card_union_of_disjoint d]; omega)
  apply n
  rw [← eq,memB]
  refine ⟨by rw [image_union,image_union,(memB.mp u).1,(memB.mp v).1],?_,?_⟩
  · apply nonempty_iff_ne_empty.mp; rw [← card_pos,card_union_of_disjoint d]; omega
  · rw [eq]; intro w; rw [w,card_univ,Fintype.card_fin] at c; contradiction

lemma room (c : U.card ≤ 5) : (within f g U).card ≤ 3 := by
  let A := (within f g U).filter fun S => S.card < 4
  let B := (within f g U).filter fun S => ¬ S.card < 4
  have d : ∀ S ∈ A, S ∈ little f g := fun S s =>
    memL.mpr ⟨(memW.mp (mem_filter.mp s).1).1,(mem_filter.mp s).2⟩
  have z := pack (S := A) (V := U) (fun S s => (memW.mp (mem_filter.mp s).1).2)
    (fun S s => e.low (memL.mp (d S s)).1) (fun S s T t => e.little_disjoint (d S s) (d T t))
  have w : B.card ≤ 1 := by
    refine card_le_one.mpr ?_
    intro S s T t
    obtain ⟨a,b⟩ := mem_filter.mp s
    obtain ⟨j,k⟩ := mem_filter.mp t
    obtain ⟨sa,su⟩ := memW.mp a
    obtain ⟨ta,tu⟩ := memW.mp j
    have l := card_le_card (union_subset su tu)
    have m := card_union_add_card_inter S T
    apply Subset.antisymm
    · by_contra no
      have n := e.minus sa ta no
      have p := card_inter_add_card_sdiff S T
      omega
    · by_contra no
      have n := e.minus ta sa no
      have p := card_inter_add_card_sdiff T S
      rw [inter_comm] at p
      omega
  have q : A.card + B.card = (within f g U).card := card_filter_add_card_filter_not ..
  omega

end Edge

lemma nonemptyB (b : U ∈ blocks f g) : U.Nonempty := nonempty_iff_ne_empty.mpr (memB.mp b).2.1
lemma proper4 (a : U.card = 4) : U ≠ ∅ ∧ U ≠ univ := by
  constructor <;> intro h <;> simp [h,X] at a
lemma part4 (u : U.image f = U.image g) (a : U.card = 4) : U ∈ fours f g :=
  memF.mpr ⟨memB.mpr ⟨u,proper4 a⟩,a⟩
lemma eq4 (u : U.card = 4) (v : V.card = 4) (s : U ⊆ V) : U = V :=
  eq_of_subset_of_card_le s (by omega)
lemma disjoint4 (u : U.card = 4) (v : V.card = 4) (d : Disjoint U V) : V = Uᶜ :=
  eq4 v (by rw [compsz,u]) (fun x hx => mem_compl.mpr (fun h => disjoint_left.mp d h hx))

namespace Edge
variable (e : Edge f g)
include e
lemma pairIn (m : Match f g) (u : U ∈ blocks f g) :
    ∃ D ∈ blocks f g, D.card = 2 ∧ D ⊆ U := by
  obtain ⟨x,hx⟩ := nonemptyB u
  obtain ⟨y,a,b⟩ := m x
  have hy : y ∈ U := fromImage e.left (by rw [a,(memB.mp u).1]; exact mem_image_of_mem _ hx)
  have n : x ≠ y := fun l => e.diff x (l ▸ a)
  have c : ({x,y} : Finset X).card = 2 := by simp [n]
  refine ⟨{x,y},memB.mpr ⟨?_,by simp,?_⟩,c,insert_subset hx (singleton_subset_iff.mpr hy)⟩
  · simp [a,b,pair_comm]
  · intro r; rw [r,card_univ,Fintype.card_fin] at c; contradiction
lemma noThree (m : Match f g) (u : U ∈ blocks f g) : U.card ≠ 3 := by
  obtain ⟨D,d,c,s⟩ := e.pairIn m u
  intro a
  have b := e.minus u d (fun t => by have := card_le_card t; omega)
  rw [card_sdiff_of_subset s] at b; omega
lemma noFive (m : Match f g) (u : U ∈ blocks f g) : U.card ≠ 5 := by
  have k := e.noThree m (e.comp u)
  rw [compsz] at k; omega
end Edge

structure Triple (f g h : Rank) : Prop where
  fst : Edge f g
  snd : Edge g h
  gap : ∀ x, f x ≠ h x
  good : Match f g ∨ Match g h

namespace Triple
lemma rev (e : Triple f g h) : Triple h g f :=
  ⟨e.snd.rev,e.fst.rev,fun x => (e.gap x).symm,e.good.symm.imp Match.rev Match.rev⟩
variable (e : Triple f g h)
include e

-- Two rows exchanged at the second transition use four women at the
-- first two ranks together: their preceding values must avoid both.
lemma pairFour (u : U ∈ blocks f g) (v : V ∈ blocks g h) (s : V ⊆ U) (c : V.card = 2) :
    4 ≤ U.card := by
  have d : Disjoint (V.image f) (V.image g) := by
    rw [disjoint_left]
    intro w a b
    obtain ⟨x,hx,rfl⟩ := mem_image.mp a
    have t : ({g x,h x} : Finset X) = V.image g := by
      have k : ({g x,h x} : Finset X) ⊆ V.image g :=
        insert_subset (mem_image_of_mem _ hx) (singleton_subset_iff.mpr
          (by rw [(memB.mp v).1]; exact mem_image_of_mem _ hx))
      exact eq_of_subset_of_card_le k (by rw [card_image_of_injective _ e.snd.left,c]; simp [e.snd.diff x])
    rw [← t] at b
    rcases mem_insert.mp b with p|p
    · exact e.fst.diff x p
    · exact e.gap x (mem_singleton.mp p)
  have l : V.image f ∪ V.image g ⊆ U.image f := union_subset (image_mono _ s)
    (by rw [(memB.mp u).1]; exact image_mono _ s)
  have b := card_le_card l
  rw [card_union_of_disjoint d,card_image_of_injective _ e.fst.left,
    card_image_of_injective _ e.fst.right,card_image_of_injective _ e.fst.left,c] at b
  exact b

lemma up (u : U ∈ blocks f g) (v : V ∈ blocks g h) (s : V ⊆ U) : 4 ≤ U.card := by
  by_cases q : V.card = 2
  · exact e.pairFour u v s q
  have t := e.snd.low v
  have a := card_le_card s
  rcases e.good with m|m
  · have k := e.fst.noThree m u; omega
  · have k := e.snd.noThree m v; omega
lemma down (u : U ∈ blocks f g) (v : V ∈ blocks g h) (s : V ⊆ U) : V.card ≤ 4 := by
  have b := e.rev.up (flipB (e.snd.comp v)) (flipB (e.fst.comp u))
    (fun x hx => mem_compl.mpr fun k => mem_compl.mp hx (s k))
  rw [compsz] at b; omega
lemma separated (u : U ∈ blocks f g) (v : V ∈ blocks f g) (s : W ∈ blocks g h)
    (p : V ⊆ W) (q : W ∈ fours g h) (r : U ∈ fours g h) (a : U ≠ W) (d : ¬Disjoint U W) :
    Disjoint U V := by
  by_contra nd
  have t := e.snd.four_inter r q a d
  have c : U ∩ V = U ∩ W := eq_of_subset_of_card_le (inter_subset_inter (Subset.refl _) p)
    (by rw [t]; exact e.fst.interLow u v nd)
  have i : (U ∩ W).image f = (U ∩ W).image g := by
    rw [← c]; exact interEq e.fst.left e.fst.right (memB.mp u).1 (memB.mp v).1
  have j := interEq e.snd.left e.snd.right (memB.mp (memF.mp r).1).1 (memB.mp s).1
  have n : U ∩ W ≠ ∅ ∧ U ∩ W ≠ univ := by
    constructor <;> intro b <;> simp [b,X] at t
  have z := e.up (memB.mpr ⟨i,n⟩) (memB.mpr ⟨j,n⟩) (Subset.refl _)
  omega

-- Given a four-set common to two transitions, every four-set at the
-- second that contains a block of the first is this set or its complement.
lemma lock (u : U ∈ fours f g) (t : U ∈ fours g h) (w : W ∈ fours g h)
    (v : V ∈ blocks f g) (p : V ⊆ W) : W = U ∨ W = Uᶜ := by
  by_cases a : U = W
  · exact Or.inl a.symm
  by_cases d : Disjoint U W
  · exact Or.inr (disjoint4 (memF.mp t).2 (memF.mp w).2 d)
  have x := e.separated (memF.mp u).1 v (memF.mp w).1 p w t a d
  have y : ¬ Disjoint Uᶜ W := fun nd => a (eq4 (memF.mp w).2 (memF.mp u).2
    (fun z hz => by by_contra no; exact disjoint_left.mp nd (mem_compl.mpr no) hz)).symm
  by_cases b : Uᶜ = W
  · exact Or.inr b.symm
  have z := e.separated (memF.mp (e.fst.comp4 u)).1 v (memF.mp w).1 p w (e.snd.comp4 t) b y
  obtain ⟨o,ho⟩ := nonemptyB v
  exact (disjoint_left.mp z (mem_compl.mpr (fun k => disjoint_left.mp x k ho)) ho).elim

lemma lock' (u : U ∈ fours f g) (t : U ∈ fours g h) (w : W ∈ fours f g)
    (v : V ∈ blocks g h) (p : V ⊆ W) : W = U ∨ W = Uᶜ :=
  e.rev.lock (flipF t) (flipF u) (flipF w) (flipB v) p

end Triple

lemma Edge.six_room (e : Edge f g) (c : U.card = 6) (n : U ∉ blocks f g) :
    (within f g U).card ≤ 3 := by
  obtain ⟨x,hx,q⟩ : ∃ x ∈ U, f x ∉ U.image g := by
    by_contra! bad
    have l : U.image f ⊆ U.image g := by
      intro y hy; obtain ⟨z,hz,rfl⟩ := mem_image.mp hy; exact bad z hz
    have eq := eq_of_subset_of_card_le l (by rw [card_image_of_injective _ e.left,card_image_of_injective _ e.right])
    exact n (memB.mpr ⟨eq,by intro w; simp [w] at c, by intro w; simp [w,X] at c⟩)
  have sub : within f g U ⊆ within f g (U.erase x) := by
    intro V hv
    obtain ⟨v,s⟩ := memW.mp hv
    refine memW.mpr ⟨v,?_⟩
    intro y hy
    refine mem_erase.mpr ⟨?_,s hy⟩
    intro k; subst y
    exact q (image_mono _ s (show f x ∈ V.image g by rw [← (memB.mp v).1]; exact mem_image_of_mem _ hy))
  exact (card_le_card sub).trans (e.room (by rw [card_erase_of_mem hx,c]))

lemma Triple.one4 (e : Triple f g h) (u : U ∈ fours f g) (w : W ∈ fours f g)
    (v : V ∈ blocks g h) (p : V ⊆ U) (q : V ⊆ W) : U = W := by
  by_contra ne
  obtain ⟨x,hx⟩ := nonemptyB v
  have b := e.fst.four_inter u w ne (fun d => disjoint_left.mp d (p hx) (q hx))
  have r : U ∩ W ∈ blocks f g := by
    refine memB.mpr ⟨interEq e.fst.left e.fst.right (memB.mp (memF.mp u).1).1
      (memB.mp (memF.mp w).1).1,?_,?_⟩ <;> intro z <;> simp [z,X] at b
  have j := e.up r v (subset_inter p q)
  omega

lemma Triple.common (e : Triple f g h) : (fours f g ∩ fours g h).card ≤ 2 := by
  by_cases emp : fours f g ∩ fours g h = ∅
  · simp [emp]
  obtain ⟨U,hu⟩ := nonempty_iff_ne_empty.mpr emp
  obtain ⟨u,t⟩ := mem_inter.mp hu
  have sub : fours f g ∩ fours g h ⊆ {U,Uᶜ} := by
    intro V hv
    obtain ⟨v,w⟩ := mem_inter.mp hv
    simpa using e.lock u t w (memF.mp v).1 (Subset.refl _)
  exact (card_le_card sub).trans card_le_two

variable {α : Type} {S : Finset α} {p q : α → Finset X}
lemma Triple.pairs_left (e : Triple f g h) (m : Match f g)
    (l : ∀ x ∈ S, p x ∈ blocks f g) (r : ∀ x ∈ S, q x ∈ blocks g h)
    (sub : ∀ x ∈ S, q x ⊆ p x)
    (inj : ∀ x ∈ S, ∀ y ∈ S, p x = p y → q x = q y → x = y) : S.card ≤ 18 := by
  classical
  let A := S.filter fun x => (p x).card = 4 ∧ (q x).card < 4
  let B := S.filter fun x => (p x).card = 4 ∧ (q x).card = 4
  let C := S.filter fun x => (p x).card = 6
  have cov : S ⊆ A ∪ B ∪ C := by
    intro x hx
    have a := e.up (l x hx) (r x hx) (sub x hx)
    have b := e.down (l x hx) (r x hx) (sub x hx)
    have c := e.fst.high (l x hx)
    have d := e.fst.noFive m (l x hx)
    simp only [A,B,C,mem_union,mem_filter,hx,true_and]; omega
  have cardA : A.card ≤ 4 := by
    refine le_trans ?_ e.snd.little_size
    apply card_le_card_of_injOn q
    · intro x hx
      obtain ⟨s,_,k⟩ := mem_filter.mp hx
      exact memL.mpr ⟨r x s,k⟩
    · intro x hx y hy eq
      obtain ⟨s,a,_⟩ := mem_filter.mp hx
      obtain ⟨t,b,_⟩ := mem_filter.mp hy
      exact inj x s y t (e.one4 (memF.mpr ⟨l _ s,a⟩) (memF.mpr ⟨l _ t,b⟩)
        (r x s) (sub x s) (by rw [eq]; exact sub y t)) eq
  have cardB : B.card ≤ 2 := by
    have k (x) (hx : x ∈ B) : q x = p x := by
      obtain ⟨s,a,b⟩ := mem_filter.mp hx; exact eq4 b a (sub x s)
    refine le_trans ?_ e.common
    apply card_le_card_of_injOn p
    · intro x hx
      obtain ⟨s,a,b⟩ := mem_filter.mp hx
      exact mem_inter.mpr ⟨memF.mpr ⟨l x s,a⟩,by rw [← k x hx]; exact memF.mpr ⟨r x s,b⟩⟩
    · intro x hx y hy eq
      exact inj x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 eq ((k x hx).trans (eq.trans (k y hy).symm))
  have cardC : C.card ≤ 12 := by
    have v (x) (hx : x ∈ C) : (p x)ᶜ ∈ little f g := by
      obtain ⟨s,a⟩ := mem_filter.mp hx
      exact memL.mpr ⟨e.fst.comp (l _ s),by rw [compsz,a]; decide⟩
    rw [sumFib _ v]
    refine le_trans (sumUpper (n := 3) ?_) (by have := e.fst.little_size; omega)
    intro U hu
    let T := C.filter fun x => (p x)ᶜ = U
    by_cases emp : T = ∅
    · change T.card ≤ 3; simp [emp]
    have k (x) (hx : x ∈ T) : p x = Uᶜ := by rw [← (mem_filter.mp hx).2,compl_compl]
    obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr emp
    obtain ⟨zs,zc⟩ := mem_filter.mp (mem_filter.mp hz).1
    have n : Uᶜ ∉ blocks g h := by
      intro u
      have d := e.down (l z zs) u (by rw [k z hz])
      rw [← k z hz,zc] at d; contradiction
    refine le_trans ?_ (e.snd.six_room (by rw [← k z hz,zc]) n)
    apply card_le_card_of_injOn q
    · intro x hx
      have s := (mem_filter.mp (mem_filter.mp hx).1).1
      exact memW.mpr ⟨r x s,by rw [← k x hx]; exact sub x s⟩
    · intro x hx y hy eq
      exact inj x (mem_filter.mp (mem_filter.mp hx).1).1 y (mem_filter.mp (mem_filter.mp hy).1).1
        ((k x hx).trans (k y hy).symm) eq
  have z := (card_le_card cov).trans (card_union_le ..)
  have v := card_union_le A B
  omega

lemma Triple.pairs (e : Triple f g h) (l : ∀ x ∈ S, p x ∈ blocks f g) (r : ∀ x ∈ S, q x ∈ blocks g h)
    (sub : ∀ x ∈ S, q x ⊆ p x)
    (inj : ∀ x ∈ S, ∀ y ∈ S, p x = p y → q x = q y → x = y) : S.card ≤ 18 := by
  rcases e.good with m|m
  · exact e.pairs_left m l r sub inj
  · refine e.rev.pairs_left (p := fun x => (q x)ᶜ) (q := fun x => (p x)ᶜ) m.rev
      (fun x hx => flipB (e.snd.comp (r x hx))) (fun x hx => flipB (e.fst.comp (l x hx))) ?_ ?_
    · intro x hx y hy; exact mem_compl.mpr fun k => mem_compl.mp hy (sub x hx k)
    · intro x hx y hy a b
      exact inj x hx y hy (by simpa using congrArg (fun z : Finset X => zᶜ) b)
        (by simpa using congrArg (fun z : Finset X => zᶜ) a)

-- The two outer blocks may be chosen independently, given the middle one.
def Rigid (f g h j : Rank) : Prop := ∃ U ∈ fours f g, U ∈ fours g h ∧ U ∈ fours h j

structure Chains (S : Finset α) (f g h j : Rank) (p q r : α → Finset X) : Prop where
  first : Triple f g h
  last : Triple g h j
  left : ∀ x ∈ S, p x ∈ blocks f g
  mid : ∀ x ∈ S, q x ∈ blocks g h
  right : ∀ x ∈ S, r x ∈ blocks h j
  before : ∀ x ∈ S, q x ⊆ p x
  after : ∀ x ∈ S, r x ⊆ q x
  inj : ∀ x ∈ S, ∀ y ∈ S, p x = p y → q x = q y → r x = r y → x = y

namespace Chains
variable {r : α → Finset X} (a : Chains S f g h j p q r)
include a
lemma mid4 (x) (u : x ∈ S) : q x ∈ fours g h :=
  memF.mpr ⟨a.mid x u, le_antisymm
    (a.first.down (a.left x u) (a.mid x u) (a.before x u))
    (a.last.up (a.mid x u) (a.right x u) (a.after x u))⟩

lemma fiber {U : Finset X} :
    (S.filter fun x => q x = U).card ≤ (within f g Uᶜ).card * (within h j U).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun x => ((p x)ᶜ,r x))
  · intro x hx
    obtain ⟨s,k⟩ := mem_filter.mp hx
    subst U
    exact mem_product.mpr ⟨memW.mpr ⟨a.first.fst.comp (a.left x s),
      fun z hz => mem_compl.mpr fun t => mem_compl.mp hz (a.before x s t)⟩,
      memW.mpr ⟨a.right x s,a.after x s⟩⟩
  · intro x hx y hy eq
    obtain ⟨s,i⟩ := mem_filter.mp hx
    obtain ⟨t,l⟩ := mem_filter.mp hy
    obtain ⟨b,c⟩ := Prod.mk.inj eq
    exact a.inj x s y t (by simpa using congrArg (fun z : Finset X => zᶜ) b) (i.trans l.symm) c

lemma restricted (u : U ∈ fours g h) (w : ∀ x ∈ S, q x = U ∨ q x = Uᶜ) :
    S.card ≤ 18 ∧ (¬ Rigid f g h j → S.card ≤ 6) := by
  classical
  let T : Finset (Finset X) := {U,Uᶜ}
  have map : ∀ x ∈ S, q x ∈ T := fun x hx => by simpa [T] using w x hx
  have k (V) (v : V ∈ T) : V ∈ fours g h := by
    rcases mem_insert.mp v with rfl|x
    · exact u
    · rw [mem_singleton.mp x]; exact a.first.snd.comp4 u
  have bounds (V) (v : V ∈ T) :
      (S.filter fun x => q x = V).card ≤ 9 ∧
      (¬ Rigid f g h j → (S.filter fun x => q x = V).card ≤ 3) := by
    have z := a.fiber (U := V)
    have c := (memF.mp (k V v)).2
    have d : Vᶜ.card = 4 := by rw [compsz,c]
    have l := a.first.fst.room (U := Vᶜ) (by omega)
    have r' := a.last.snd.room (U := V) (by omega)
    refine ⟨z.trans (Nat.mul_le_mul l r'),?_⟩
    intro n
    by_cases p' : Vᶜ ∈ blocks f g
    · have nr : V ∉ blocks h j := fun x => n ⟨V,
        memF.mpr ⟨by simpa using a.first.fst.comp p',c⟩, k V v, memF.mpr ⟨x,c⟩⟩
      exact z.trans (Nat.mul_le_mul l (a.last.snd.one_restriction c nr))
    · exact z.trans (Nat.mul_le_mul (a.first.fst.one_restriction d p') r')
  have t : T.card ≤ 2 := card_le_two
  rw [sumFib _ map]
  exact ⟨(sumUpper fun V v => (bounds V v).1).trans (by omega),fun n =>
    (sumUpper fun V v => (bounds V v).2 n).trans (by omega)⟩

lemma count : S.card ≤ 18 ∧ (¬ Rigid f g h j → S.card ≤ 6) := by
  classical
  by_cases v : ∃ x ∈ S, q x ∈ blocks f g ∨ q x ∈ blocks h j
  · obtain ⟨x,hx,k⟩ := v
    have u := a.mid4 x hx
    apply a.restricted u
    intro y hy
    rcases k with l|r'
    · have w := a.first.lock (memF.mpr ⟨l,(memF.mp u).2⟩) u
        (a.first.snd.comp4 (a.mid4 y hy)) (a.first.fst.comp (a.left y hy))
        (fun z hz => mem_compl.mpr fun t => mem_compl.mp hz (a.before y hy t))
      rcases w with w|w
      · exact Or.inr (by rw [← w,compl_compl])
      · exact Or.inl (by simpa using congrArg (fun z : Finset X => zᶜ) w)
    · exact a.last.lock' u (memF.mpr ⟨r',(memF.mp u).2⟩) (a.mid4 y hy) (a.right y hy) (a.after y hy)
  have n : S.card ≤ 6 := by
    refine le_trans ?_ a.first.snd.four_size
    apply card_le_card_of_injOn q
    · exact fun x s => a.mid4 x s
    · intro x hx y hy eq
      have u := a.mid4 x hx
      have c := (memF.mp u).2
      have d : (q x)ᶜ.card = 4 := by rw [compsz,c]
      have l := a.first.fst.one_restriction d (fun t =>
        v ⟨x,hx,Or.inl (by simpa using a.first.fst.comp t)⟩)
      have r' := a.last.snd.one_restriction c (fun t => v ⟨x,hx,Or.inr t⟩)
      have b : (S.filter fun z => q z = q x).card ≤ 1 := (a.fiber (U := q x)).trans (Nat.mul_le_mul l r')
      exact card_le_one.mp b x (mem_filter.mpr ⟨hx,rfl⟩) y (mem_filter.mpr ⟨hy,eq.symm⟩)
  exact ⟨by omega,fun _ => n⟩
end Chains

structure Five (f g h j k : Rank) : Prop where
  front : Triple f g h
  mid : Triple g h j
  back : Triple h j k
  fj : ∀ x, f x ≠ j x
  fk : ∀ x, f x ≠ k x
  gk : ∀ x, g x ≠ k x
  good : Match f g ∨ Match j k

namespace Five
lemma rev (a : Five f g h j k) : Five k j h g f :=
  ⟨a.back.rev,a.mid.rev,a.front.rev,fun x => (a.gk x).symm,fun x => (a.fk x).symm,
    fun x => (a.fj x).symm,a.good.symm.imp Match.rev Match.rev⟩

-- With a block wholly outside U and a matching on the first cut,
-- there is a matched pair inside U as well.
lemma inner (e : Edge f g) (m : Match f g) (c : U.card = 4)
    (v : V ∈ blocks f g) (s : V ⊆ Uᶜ) : ∃ D ∈ blocks f g, D.card = 2 ∧ D ⊆ U := by
  obtain ⟨x,hx,y,hy,t⟩ : ∃ x ∈ U, ∃ y ∈ U, g y = f x := by
    by_contra! no
    have sub : U.image f ⊆ Uᶜ.image g := by
      intro w hw
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
      obtain ⟨y,k⟩ := Finite.surjective_of_injective e.right (f x)
      exact mem_image.mpr ⟨y,mem_compl.mpr (fun l => no x hx y l k),k⟩
    have eq := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ e.left,
      card_image_of_injective _ e.right,compsz,c])
    obtain ⟨z,hz⟩ := nonemptyB v
    have r : f z ∈ U.image f := by
      rw [eq]
      exact image_mono _ s (by rw [← (memB.mp v).1]; exact mem_image_of_mem f hz)
    exact mem_compl.mp (s hz) (fromImage e.left r)
  obtain ⟨z,hz,b⟩ := m x
  have r := e.right (b.trans t.symm)
  subst z
  have n : x ≠ y := fun l => e.diff x (l ▸ hz)
  have size : ({x,y} : Finset X).card = 2 := by simp [n]
  refine ⟨{x,y},memB.mpr ⟨by simp [hz,t,pair_comm],by simp,?_⟩,size,
    insert_subset hx (singleton_subset_iff.mpr hy)⟩
  intro w; simp [w,X] at size

lemma avoid (e : Edge f g) (v : V ∈ blocks f g) (c : V.card = 2) (hv : x ∈ V)
    (p : f x ≠ y) (q : g x ≠ y) : y ∉ V.image g := by
  have u : ({f x,g x} : Finset X) ⊆ V.image g := insert_subset
    (by rw [← (memB.mp v).1]; exact mem_image_of_mem f hv)
    (singleton_subset_iff.mpr (mem_image_of_mem g hv))
  have r := eq_of_subset_of_card_le u (by rw [card_image_of_injective _ e.right,c]; simp [e.diff x])
  rw [← r]; simp [Ne.symm p,Ne.symm q]

lemma remaining (e : Edge f g) (v : V ∈ blocks f g) (c : V.card = 2)
    (u : U.card = 4) (s : V ⊆ U) (hj : Function.Injective h)
    (b : U.image g = U.image h) (p : ∀ x, f x ≠ h x) (q : ∀ x, g x ≠ h x)
    (x) (hx : x ∈ U) (nx : x ∉ V) : h x ∈ V.image g := by
  have sub : V.image h ⊆ U.image g \ V.image g := by
    intro y hy
    obtain ⟨y,k,rfl⟩ := mem_image.mp hy
    exact mem_sdiff.mpr ⟨by rw [b]; exact mem_image_of_mem _ (s k),avoid e v c k (p y) (q y)⟩
  have eq := eq_of_subset_of_card_le sub (by rw [card_sdiff_of_subset (image_mono _ s),
    card_image_of_injective _ e.right,card_image_of_injective _ e.right,card_image_of_injective _ hj,u,c])
  by_contra no
  apply nx
  apply fromImage hj
  rw [eq]
  exact mem_sdiff.mpr ⟨by rw [b]; exact mem_image_of_mem _ hx,no⟩

variable (a : Five f g h j k)
include a
lemma left (m : Match f g) (u : U ∈ fours g h) (w : U ∈ fours h j)
    (v : V ∈ blocks f g) (s : V ⊆ Uᶜ) (z : Z ∈ blocks j k) (t : Z ⊆ U) : False := by
  have c := (memF.mp u).2
  have b := (memB.mp (memF.mp u).1).1
  have d := b.trans (memB.mp (memF.mp w).1).1
  obtain ⟨D,q,l,r⟩ := inner a.front.fst m c v s
  have outside (x) (hx : x ∈ Z) : x ∉ D := by
    intro xx
    have sub : ({f x,g x,h x,j x,k x} : Finset X) ⊆ U.image g := by
      refine insert_subset ?_ (insert_subset (mem_image_of_mem _ (t hx))
        (insert_subset ?_ (insert_subset ?_ (singleton_subset_iff.mpr ?_))))
      · exact image_mono _ r (by rw [← (memB.mp q).1]; exact mem_image_of_mem _ xx)
      · rw [b]; exact mem_image_of_mem _ (t hx)
      · rw [d]; exact mem_image_of_mem _ (t hx)
      · rw [d]; exact image_mono _ t (by rw [(memB.mp z).1]; exact mem_image_of_mem _ hx)
    have n := card_le_card sub
    rw [card_image_of_injective _ a.front.fst.right,c] at n
    simp [a.front.fst.diff x,a.front.snd.diff x,a.back.fst.diff x,a.back.snd.diff x,
      a.front.gap x,a.mid.gap x,a.back.gap x,a.fj x,a.fk x,a.gk x] at n
  have hy (x) (hx : x ∈ Z) : h x ∈ D.image g := remaining a.front.fst q l c r a.front.snd.right
    b a.front.gap a.front.snd.diff x (t hx) (outside x hx)
  have jy (x) (hx : x ∈ Z) : j x ∈ D.image g := remaining a.front.fst q l c r a.back.fst.right
    d a.fj a.mid.gap x (t hx) (outside x hx)
  obtain ⟨x,hx⟩ := nonemptyB z
  obtain ⟨y,hy',eq⟩ := hit z hx
  have sub : ({h x,j x,k x} : Finset X) ⊆ D.image g := insert_subset (hy x hx)
    (insert_subset (jy x hx) (singleton_subset_iff.mpr (eq ▸ jy y hy')))
  have n := card_le_card sub
  rw [card_image_of_injective _ a.front.fst.right,l] at n
  simp [a.back.fst.diff x,a.back.snd.diff x,a.back.gap x] at n

lemma exclude (u : U ∈ fours g h) (w : U ∈ fours h j)
    (v : V ∈ blocks f g) (s : V ⊆ Uᶜ) (z : Z ∈ blocks j k) (t : Z ⊆ U) : False := by
  rcases a.good with m|m
  · exact a.left m u w v s z t
  · exact a.rev.left m.rev (flipF (a.mid.snd.comp4 w)) (flipF (a.mid.fst.comp4 u))
      (flipB z) (by simpa) (flipB v) s

lemma no_four (v : V ∈ blocks f g) (u : U ∈ blocks g h) (b : W ∈ blocks h j) (z : Z ∈ blocks j k)
    (x : U ⊆ V) (y : W ⊆ U) (t : Z ⊆ W) : False := by
  have cu := le_antisymm (a.front.down v u x) (a.mid.up u b y)
  have cw := le_antisymm (a.mid.down u b y) (a.back.up b z t)
  have eq := eq4 cw cu y
  subst W
  exact a.exclude (memF.mpr ⟨u,cu⟩) (memF.mpr ⟨b,cu⟩) (a.front.fst.comp v)
    (fun _ h => mem_compl.mpr fun j => mem_compl.mp h (x j)) z t

lemma after_rigid (r : Rigid f g h j) (u : U ∈ blocks g h) (b : W ∈ blocks h j)
    (z : Z ∈ blocks j k) (y : W ⊆ U) (t : Z ⊆ W) : False := by
  obtain ⟨D,p,q,w⟩ := r
  have cw := le_antisymm (a.mid.down u b y) (a.back.up b z t)
  have or := a.mid.lock q w (a.mid.snd.comp4 (memF.mpr ⟨b,cw⟩)) (a.mid.fst.comp u)
    (fun _ h => mem_compl.mpr fun j => mem_compl.mp h (y j))
  have aux (m : Wᶜ ∈ fours f g) (s : Wᶜ ∈ fours g h) : False :=
    a.exclude (by simpa using a.mid.fst.comp4 s) (memF.mpr ⟨b,cw⟩) (memF.mp m).1 (Subset.refl _) z t
  rcases or with e|e
  · exact aux (by rw [e]; exact p) (by rw [e]; exact q)
  · exact aux (by rw [e]; exact a.front.fst.comp4 p) (by rw [e]; exact a.mid.fst.comp4 q)

lemma before_rigid (r : Rigid g h j k) (v : V ∈ blocks f g) (u : U ∈ blocks g h)
    (b : W ∈ blocks h j) (x : U ⊆ V) (y : W ⊆ U) : False := by
  obtain ⟨D,p,q,w⟩ := r
  exact a.rev.after_rigid ⟨D,flipF w,flipF q,flipF p⟩ (flipB (a.mid.snd.comp b))
    (flipB (a.mid.fst.comp u)) (flipB (a.front.fst.comp v))
    (fun _ h => mem_compl.mpr fun j => mem_compl.mp h (y j))
    (fun _ h => mem_compl.mpr fun j => mem_compl.mp h (x j))
end Five

-- Counting full chains by the minimum rank i and span d.
structure Table (F : ℕ → Rank) : Prop where
  inj : ∀ i, i < 8 → Function.Injective (F i)
  diff : ∀ i j, i < j → j < 8 → ∀ x, F i x ≠ F j x
  step : ∀ i j, i < j → j + 1 < 8 → Match (F i) (F (i+1)) ∨ Match (F j) (F (j+1))

def waitSet (i : ℕ) (v : Rank) := univ.filter fun x => i < (v x).val
def Valid (F : ℕ → Rank) (v : Rank) :=
  ∀ i, i + 1 < 8 → (waitSet i v).image (F i) = (waitSet i v).image (F (i+1))
def InRange (i d : ℕ) (v : Rank) :=
  (∀ x, i ≤ (v x).val ∧ (v x).val ≤ i + d) ∧ (∃ x, (v x).val = i) ∧ (∃ x, (v x).val = i+d)

variable {F : ℕ → Rank} {i d : ℕ} {v w : Rank}
lemma waitMem : x ∈ waitSet i v ↔ i < (v x).val := by simp [waitSet]
lemma waitSub (i : ℕ) (v : Rank) : waitSet (i+1) v ⊆ waitSet i v :=
  fun _ hx => waitMem.mpr (Nat.lt_trans (Nat.lt_succ_self _) (waitMem.mp hx))
lemma cut (h : Valid F v) (r : InRange i d v) {j : ℕ} (l : i ≤ j) (b : j < i + d) :
    waitSet j v ∈ blocks (F j) (F (j+1)) := by
  obtain ⟨x,hx⟩ := r.2.1
  obtain ⟨y,hy⟩ := r.2.2
  refine memB.mpr ⟨h j (by omega),nonempty_iff_ne_empty.mp ⟨y,waitMem.mpr (by omega)⟩,?_⟩
  intro t
  have a := waitMem.mp (show x ∈ waitSet j v by rw [t]; exact mem_univ x)
  omega
lemma determined (a : InRange i d v) (b : InRange i d w)
    (s : ∀ j, i ≤ j → j < i+d → waitSet j v = waitSet j w) : v = w := by
  funext x
  apply Fin.ext
  have p := a.1 x
  have q := b.1 x
  rcases lt_trichotomy (v x).val (w x).val with t|t|t
  · have k := waitMem.mpr t
    rw [← s (v x).val p.1 (by omega)] at k
    exact (lt_irrefl _ (waitMem.mp k)).elim
  · exact t
  · have k := waitMem.mpr t
    rw [s (w x).val q.1 (by omega)] at k
    exact (lt_irrefl _ (waitMem.mp k)).elim

namespace Table
variable (a : Table F)
include a
lemma edge (i : ℕ) (hi : i+1 < 8) : Edge (F i) (F (i+1)) :=
  ⟨a.inj i (by omega),a.inj _ hi,a.diff i _ (by omega) hi⟩
lemma triple (i : ℕ) (hi : i+2 < 8) : Triple (F i) (F (i+1)) (F (i+2)) :=
  ⟨a.edge i (by omega),a.edge _ hi,a.diff i _ (by omega) hi,a.step i (i+1) (by omega) hi⟩
lemma five (i : ℕ) (hi : i+4 < 8) : Five (F i) (F (i+1)) (F (i+2)) (F (i+3)) (F (i+4)) :=
  ⟨a.triple i (by omega),a.triple (i+1) (by omega),a.triple (i+2) hi,
   a.diff i _ (by omega) (by omega),a.diff i _ (by omega) hi,a.diff (i+1) _ (by omega) hi,
   a.step i (i+3) (by omega) hi⟩
lemma span (h : Valid F v) (r : InRange i d v) : d ≤ 3 := by
  by_contra! big
  obtain ⟨x,hx⟩ := r.2.2
  exact (a.five i (by omega)).no_four
    (cut h r le_rfl (by omega)) (cut h r (by omega) (by omega))
    (cut h r (by omega) (by omega)) (cut h r (by omega) (by omega))
    (waitSub i v) (waitSub (i+1) v) (waitSub (i+2) v)
end Table

noncomputable def groupAt (A : Finset Rank) (d i : ℕ) : Finset Rank := by
  classical
  exact A.filter (InRange i d)

variable {A : Finset Rank}
lemma groupMem : v ∈ groupAt A d i ↔ v ∈ A ∧ InRange i d v := by
  classical
  exact mem_filter
lemma groupZero : (groupAt A 0 i).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro v hv w hw
  exact determined (groupMem.mp hv).2 (groupMem.mp hw).2 (fun _ _ _ => by omega)

namespace Table
variable (a : Table F) (validA : ∀ v ∈ A, Valid F v)
include a validA
lemma groupOne (i : ℕ) (hi : i+1 < 8) : (groupAt A 1 i).card ≤ 14 := by
  refine le_trans ?_ (a.edge i hi).size
  apply card_le_card_of_injOn (waitSet i)
  · intro v hv
    obtain ⟨u,r⟩ := groupMem.mp hv
    exact cut (validA _ u) r le_rfl (by omega)
  · intro v hv w hw eq
    refine determined (groupMem.mp hv).2 (groupMem.mp hw).2 ?_
    intro j s t
    rw [show j = i by omega]; exact eq
lemma groupTwo (i : ℕ) (hi : i+2 < 8) : (groupAt A 2 i).card ≤ 18 := by
  refine (a.triple i hi).pairs (p := waitSet i) (q := waitSet (i+1)) ?_ ?_ (fun v _ => waitSub i v) ?_
  · intro v hv
    obtain ⟨u,r⟩ := groupMem.mp hv
    exact cut (validA _ u) r le_rfl (by omega)
  · intro v hv
    obtain ⟨u,r⟩ := groupMem.mp hv
    exact cut (validA _ u) r (by omega) (by omega)
  · intro v hv w hw e f
    refine determined (groupMem.mp hv).2 (groupMem.mp hw).2 ?_
    intro j s t
    rcases (show j = i ∨ j = i+1 by omega) with rfl|b
    · exact e
    · rw [b]; exact f
lemma groupThree (i : ℕ) (hi : i+3 < 8) :
    Chains (groupAt A 3 i) (F i) (F (i+1)) (F (i+2)) (F (i+3))
      (waitSet i) (waitSet (i+1)) (waitSet (i+2)) := by
  refine ⟨a.triple i (by omega),a.triple (i+1) hi,?_,?_,?_,fun v _ => waitSub i v,
    fun v _ => waitSub (i+1) v,?_⟩
  · intro v hv; obtain ⟨u,r⟩ := groupMem.mp hv
    exact cut (validA _ u) r le_rfl (by omega)
  · intro v hv; obtain ⟨u,r⟩ := groupMem.mp hv
    exact cut (validA _ u) r (by omega) (by omega)
  · intro v hv; obtain ⟨u,r⟩ := groupMem.mp hv
    exact cut (validA _ u) r (by omega) (by omega)
  · intro v hv w hw e f g
    refine determined (groupMem.mp hv).2 (groupMem.mp hw).2 ?_
    intro j s t
    rcases (show j = i ∨ j = i+1 ∨ j = i+2 by omega) with rfl|b|b
    · exact e
    · rw [b]; exact f
    · rw [b]; exact g
lemma adjacent (i : ℕ) (hi : i+4 < 8) :
    (groupAt A 3 i).card + (groupAt A 3 (i+1)).card ≤ 18 := by
  have b := a.five i hi
  have l := a.groupThree validA i (by omega)
  have r := a.groupThree validA (i+1) hi
  by_cases u : Rigid (F i) (F (i+1)) (F (i+2)) (F (i+3))
  · have emp : groupAt A 3 (i+1) = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      b.after_rigid u (r.left x hx) (r.mid x hx) (r.right x hx) (r.before x hx) (r.after x hx)
    rw [emp,card_empty,add_zero]; exact l.count.1
  by_cases v : Rigid (F (i+1)) (F (i+2)) (F (i+3)) (F (i+4))
  · have emp : groupAt A 3 i = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
      b.before_rigid v (l.left x hx) (l.mid x hx) (l.right x hx) (l.before x hx) (l.after x hx)
    rw [emp,card_empty,zero_add]; exact r.count.1
  exact le_trans (Nat.add_le_add (l.count.2 u) (r.count.2 v)) (by decide)

lemma total : A.card ≤ 268 := by
  let D (d : ℕ) := (range (8-d)).biUnion (groupAt A d)
  have cov : A ⊆ D 0 ∪ D 1 ∪ D 2 ∪ D 3 := by
    intro v hv
    obtain ⟨x,_,lo⟩ := exists_min_image univ (fun x => (v x).val) univ_nonempty
    obtain ⟨y,_,hi⟩ := exists_max_image univ (fun x => (v x).val) univ_nonempty
    let i := (v x).val
    let d := (v y).val - i
    have l : i ≤ (v y).val := lo y (mem_univ _)
    have e : (v y).val = i+d := by unfold d; omega
    have r : InRange i d v := ⟨fun t => ⟨lo t (mem_univ _),by rw [← e]; exact hi t (mem_univ _)⟩,
      ⟨x,rfl⟩,⟨y,e⟩⟩
    have p := a.span (validA v hv) r
    have q : v ∈ D d := mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),groupMem.mpr ⟨hv,r⟩⟩
    simp only [mem_union]
    interval_cases d <;> tauto
  have w0 : (D 0).card ≤ 8 := by
    refine card_biUnion_le.trans ?_
    exact (sumUpper (fun _ _ => groupZero)).trans (by simp)
  have w1 : (D 1).card ≤ 7 * 14 := by
    refine card_biUnion_le.trans ?_
    exact (sumUpper (fun i hi => a.groupOne validA i (by have := mem_range.mp hi; omega))).trans (by simp)
  have w2 : (D 2).card ≤ 6 * 18 := by
    refine card_biUnion_le.trans ?_
    exact (sumUpper (fun i hi => a.groupTwo validA i (by have := mem_range.mp hi; omega))).trans (by simp)
  have w3 : (D 3).card ≤ 3 * 18 := by
    refine card_biUnion_le.trans ?_
    change (∑ i ∈ range 5, (groupAt A 3 i).card) ≤ 3 * 18
    rw [sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_succ,sum_range_zero]
    have a0 := a.adjacent validA 0 (by decide)
    have a2 := a.adjacent validA 2 (by decide)
    have a4 := (a.groupThree validA 4 (by decide)).count.1
    norm_num at a0 a2 ⊢
    omega
  have c := (card_le_card cov).trans (card_union_le ..)
  have d := card_union_le (D 0 ∪ D 1) (D 2)
  have e := card_union_le (D 0) (D 1)
  omega
end Table

-- In a Latin preference table the women at each fixed rank are all
-- distinct, since they assign the complementary rank to those men.
def row (I : Instance 8) (i : ℕ) (x : X) := if h : i < 8 then (I.1 x).symm ⟨i,h⟩ else x
lemma rowFin (I : Instance 8) (i : X) : row I i.val = fun x => (I.1 x).symm i := by
  funext x; simp [row,i.isLt]

lemma table_of_latin {I : Instance 8} (hl : IsLatin I)
    (bad : Set.Subsingleton {i : Fin 7 | ¬ ∀ x : X, ∃ y : X,
      (I.1 y).symm i.castSucc = (I.1 x).symm i.succ ∧
      (I.1 y).symm i.succ = (I.1 x).symm i.castSucc}) : Table (row I) := by
  constructor
  · intro i hi x y e
    rw [show row I i = _ from rowFin I ⟨i,hi⟩] at e
    change (I.1 x).symm ⟨i,hi⟩ = (I.1 y).symm ⟨i,hi⟩ at e
    let w := (I.1 y).symm ⟨i,hi⟩
    have hx : I.1 x w = ⟨i,hi⟩ := by
      unfold w; rw [← e]; exact (I.1 x).apply_symm_apply _
    have hy : I.1 y w = ⟨i,hi⟩ := (I.1 y).apply_symm_apply _
    have l := hl x w
    have r := hl y w
    rw [hx] at l; rw [hy] at r
    apply (I.2 w).injective; apply Fin.ext; omega
  · intro i j lt hj x eq
    rw [show row I i = _ from rowFin I ⟨i,by omega⟩,show row I j = _ from rowFin I ⟨j,hj⟩] at eq
    have k := congrArg Fin.val ((I.1 x).symm.injective eq)
    exact lt.ne k
  · intro i j lt hj
    have t (i : Fin 7) (p : ∀ x : X, ∃ y : X,
        (I.1 y).symm i.castSucc = (I.1 x).symm i.succ ∧
        (I.1 y).symm i.succ = (I.1 x).symm i.castSucc) : Match (row I i.val) (row I (i.val+1)) := by
      change Match (row I i.castSucc.val) (row I i.succ.val)
      rw [rowFin,rowFin]; exact p
    by_contra! n
    have h : (⟨i,by omega⟩ : Fin 7) = ⟨j,by omega⟩ := bad (fun p => n.1 (t ⟨i,by omega⟩ p))
      (fun p => n.2 (t ⟨j,by omega⟩ p))
    exact lt.ne (congrArg Fin.val h)
end LatinEight

open LatinEight

theorem OMA.solution : OMA.R_oeis_a351413_R1_H2_R2.H1 := by
  classical
  intro I hl bad hb
  let good := fun v : Rank => ∀ i j : X, i.val + 1 = j.val →
    (univ.filter (fun x => j ≤ v x)).image (fun x => (I.1 x).symm i) =
    (univ.filter (fun x => j ≤ v x)).image (fun x => (I.1 x).symm j)
  let A := univ.filter good
  have val : ∀ v ∈ A, Valid (row I) v := by
    intro v hv i hi
    let l : X := ⟨i,by omega⟩
    let r : X := ⟨i+1,hi⟩
    change (waitSet i v).image (row I l.val) = (waitSet i v).image (row I r.val)
    rw [rowFin,rowFin]
    exact (mem_filter.mp hv).2 l r rfl
  have bound := (table_of_latin hl hb).total val
  change Nat.card {v : Rank // good v} ≤ 268
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact bound
