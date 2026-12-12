import OMAReductions.R_oeis_a351413_R1_H2_R2

/-
Credit: @para1lel. Extends our argument for H1, with the waiting-set
formulation of @alchemist2014 (#138337), also observed by @Asynonymous.
Count by span d of occupied ranks. The d proper cuts form a decreasing chain
of invariant blocks of fixed-point-free permutations. Consecutive 3-blocks
force saturation of a Latin 3×3 subsquare. Consecutive 4-blocks similarly
control chains of length 3, exclude length 5, and allow at most two chains
of length 4 per position. Each exceptional transition saves four in the
length-one count. Altogether at most
8 + (7 * 14 - 2 * 4) + 6 * 18 + 3 * 18 + 4 * 2 = 268 chains.
-/

open Finset OMA.S_oeis_a351413
namespace LatinTransitions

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
lemma eq4 (u : U.card = 4) (v : V.card = 4) (s : U ⊆ V) : U = V :=
  eq_of_subset_of_card_le s (by omega)
lemma disjoint4 (u : U.card = 4) (v : V.card = 4) (d : Disjoint U V) : V = Uᶜ :=
  eq4 v (by rw [compsz,u]) (fun x hx => mem_compl.mpr (fun h => disjoint_left.mp d h hx))

namespace Edge
variable (e : Edge f g)
include e
lemma pairSwap (u : U ∈ blocks f g) (c : U.card = 2) (hx : x ∈ U) :
    ∃ y, f y = g x ∧ g y = f x := by
  obtain ⟨y,hy,a⟩ := hit u hx
  obtain ⟨z,hz,b⟩ := hit (flipB u) hx
  have ny : y ≠ x := fun p => e.diff x (p ▸ a)
  have nz : z ≠ x := fun p => e.diff x (p ▸ b.symm)
  have d : (U.erase x).card ≤ 1 := by rw [card_erase_of_mem hx,c]
  have yz := card_le_one.mp d y (mem_erase.mpr ⟨ny,hy⟩) z (mem_erase.mpr ⟨nz,hz⟩)
  exact ⟨y,a,by rw [yz,b]⟩

lemma common2 (u : U ∈ fours f g) (v : V ∈ fours f g) (n : U ≠ V) (hx : x ∈ U) (hy : x ∈ V) :
    ∃ y, f y = g x ∧ g y = f x := by
  have d : ¬Disjoint U V := fun d => disjoint_left.mp d hx hy
  have c := e.four_inter u v n d
  have eq := interEq e.left e.right (memB.mp (memF.mp u).1).1 (memB.mp (memF.mp v).1).1
  refine e.pairSwap (memB.mpr ⟨eq,?_,?_⟩) c (mem_inter.mpr ⟨hx,hy⟩) <;>
    intro w <;> simp [w,X] at c

lemma bad_fours (n : ¬ Match f g) : (fours f g).card ≤ 2 := by
  by_cases emp : fours f g = ∅
  · simp [emp]
  obtain ⟨U,u⟩ := nonempty_iff_ne_empty.mpr emp
  have sub : fours f g ⊆ {U,Uᶜ} := by
    intro V v
    by_contra no
    simp only [mem_insert,mem_singleton,not_or] at no
    apply n
    intro x
    by_cases hx : x ∈ V <;> by_cases hy : x ∈ U
    · exact e.common2 v u no.1 hx hy
    · exact e.common2 v (e.comp4 u) no.2 hx (mem_compl.mpr hy)
    · exact e.common2 (e.comp4 v) u (fun b => no.2 (by rw [← b,compl_compl])) (mem_compl.mpr hx) hy
    · exact e.common2 (e.comp4 v) (e.comp4 u) (fun b => no.1
        (by simpa using congrArg (fun z : Finset X => zᶜ) b)) (mem_compl.mpr hx) (mem_compl.mpr hy)
  exact (card_le_card sub).trans card_le_two
lemma bad_size (n : ¬ Match f g) : (blocks f g).card ≤ 10 := by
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
  have w := e.bad_fours n
  have t := e.little_size
  omega

lemma three_small (u : U ∈ blocks f g) (c : U.card = 3) : (little f g).card ≤ 3 := by
  have k : U ∈ little f g := memL.mpr ⟨u,by omega⟩
  let D := (little f g).erase U
  have m (V) (v : V ∈ D) : V ∈ little f g := mem_of_mem_erase v
  have b : ∀ V ∈ D, V ⊆ Uᶜ := by
    intro V v x hx
    exact mem_compl.mpr (disjoint_left.mp (e.little_disjoint (m _ v) k (ne_of_mem_erase v)) hx)
  have q := pack b (fun _ v => e.low (memL.mp (m _ v)).1) (fun _ v _ w => e.little_disjoint (m _ v) (m _ w))
  unfold D at q
  rw [card_erase_of_mem k,compsz,c] at q
  omega

lemma three_no_four (u : U ∈ blocks f g) (c : U.card = 3) (v : V ∈ fours f g) : False := by
  have k : U ∈ little f g := memL.mpr ⟨u,by omega⟩
  have h (W) (w : W ∈ fours f g) : Disjoint U W := by
    by_contra no
    obtain ⟨a,b⟩ := memF.mp w
    have sub := e.atom k a no
    have r := e.minus a u (fun t => by have := card_le_card t; omega)
    rw [card_sdiff_of_subset sub] at r
    omega
  obtain ⟨x,hx⟩ := nonemptyB u
  exact disjoint_left.mp (h _ (e.comp4 v)) hx (mem_compl.mpr (disjoint_left.mp (h _ v) hx))

lemma threes : ((blocks f g).filter fun U => U.card = 3).card ≤ 2 := by
  let D := (blocks f g).filter fun U => U.card = 3
  have m (V) (v : V ∈ D) : V ∈ little f g := memL.mpr
    ⟨(mem_filter.mp v).1,by rw [(mem_filter.mp v).2]; decide⟩
  have d : (D : Set (Finset X)).PairwiseDisjoint id :=
    fun _ a _ b n => e.little_disjoint (m _ a) (m _ b) n
  have q := card_le_univ (D.biUnion id)
  have k (U) (u : U ∈ D) : (id U).card = 3 := (mem_filter.mp u).2
  rw [card_biUnion d,sum_congr rfl k,sum_const,smul_eq_mul,Fintype.card_fin] at q
  change D.card ≤ 2; omega
end Edge

structure Triple (f g h : Rank) : Prop where
  fst : Edge f g
  snd : Edge g h
  gap : ∀ x, f x ≠ h x

namespace Triple
lemma rev (e : Triple f g h) : Triple h g f :=
  ⟨e.snd.rev,e.fst.rev,fun x => (e.gap x).symm⟩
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

lemma up (u : U ∈ blocks f g) (v : V ∈ blocks g h) (s : V ⊆ U) :
    4 ≤ U.card ∨ U = V ∧ U.card = 3 := by
  by_cases q : V.card = 2
  · exact Or.inl (e.pairFour u v s q)
  have t := e.snd.low v
  have a := card_le_card s
  by_cases b : 4 ≤ U.card
  · exact Or.inl b
  exact Or.inr ⟨(eq_of_subset_of_card_le s (by omega)).symm,by omega⟩
lemma down (u : U ∈ blocks f g) (v : V ∈ blocks g h) (s : V ⊆ U) :
    V.card ≤ 4 ∨ U = V ∧ V.card = 5 := by
  have b := e.rev.up (flipB (e.snd.comp v)) (flipB (e.fst.comp u))
    (fun x hx => mem_compl.mpr fun k => mem_compl.mp hx (s k))
  rw [compsz] at b
  rcases b with c|⟨a,c⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨by simpa using congrArg (fun z : Finset X => zᶜ) a.symm,by omega⟩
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
  rcases e.up (memB.mpr ⟨i,n⟩) (memB.mpr ⟨j,n⟩) (Subset.refl _) with z|z <;> omega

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
  rcases e.up r v (subset_inter p q) with z|z <;> omega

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
lemma Triple.pairs (e : Triple f g h)
    (l : ∀ x ∈ S, p x ∈ blocks f g) (r : ∀ x ∈ S, q x ∈ blocks g h)
    (sub : ∀ x ∈ S, q x ⊆ p x)
    (inj : ∀ x ∈ S, ∀ y ∈ S, p x = p y → q x = q y → x = y) : S.card ≤ 18 := by
  classical
  let A := S.filter fun x => (p x).card = 4 ∧ (q x).card < 4
  let B := S.filter fun x => (p x).card = 4 ∧ (q x).card = 4
  let C := S.filter fun x => 4 < (p x).card
  let D := S.filter fun x => (p x).card = 3
  have cov : S ⊆ A ∪ B ∪ C ∪ D := by
    intro x hx
    have a := e.up (l x hx) (r x hx) (sub x hx)
    have b := e.down (l x hx) (r x hx) (sub x hx)
    have k := card_le_card (sub x hx)
    simp only [A,B,C,D,mem_union,mem_filter,hx,true_and]; omega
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
  have cardC : C.card ≤ (little f g).card * 3 := by
    have v (x) (hx : x ∈ C) : (p x)ᶜ ∈ little f g := by
      obtain ⟨s,a⟩ := mem_filter.mp hx
      exact memL.mpr ⟨e.fst.comp (l _ s),by rw [compsz]; omega⟩
    rw [sumFib _ v]
    refine sumUpper ?_
    intro U hu
    let T := C.filter fun x => (p x)ᶜ = U
    by_cases emp : T = ∅
    · change T.card ≤ 3; simp [emp]
    have k (x) (hx : x ∈ T) : p x = Uᶜ := by rw [← (mem_filter.mp hx).2,compl_compl]
    obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr emp
    obtain ⟨zs,zc⟩ := mem_filter.mp (mem_filter.mp hz).1
    have six : (within g h Uᶜ).card ≤ 3 := by
      rw [← k z hz]
      have up := e.fst.high (l z zs)
      by_cases c : (p z).card = 6
      · apply e.snd.six_room c
        intro n
        rcases e.down (l z zs) n (Subset.refl _) with b|b <;> omega
      · exact e.snd.room (by omega)
    refine le_trans ?_ six
    apply card_le_card_of_injOn q
    · intro x hx
      have s := (mem_filter.mp (mem_filter.mp hx).1).1
      exact memW.mpr ⟨r x s,by rw [← k x hx]; exact sub x s⟩
    · intro x hx y hy eq
      exact inj x (mem_filter.mp (mem_filter.mp hx).1).1 y (mem_filter.mp (mem_filter.mp hy).1).1
        ((k x hx).trans (k y hy).symm) eq
  have cd : C.card + D.card ≤ 12 := by
    by_cases emp : D = ∅
    · have x := e.fst.little_size
      rw [emp,card_empty]; omega
    obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr emp
    have small := e.fst.three_small (l _ (mem_filter.mp hz).1) (mem_filter.mp hz).2
    have cardD : D.card ≤ 2 := by
      have eq (x) (hx : x ∈ D) : p x = q x := by
        obtain ⟨s,b⟩ := mem_filter.mp hx
        exact ((e.up (l x s) (r x s) (sub x s)).resolve_left (by omega)).1
      refine le_trans ?_ e.fst.threes
      apply card_le_card_of_injOn p
      · intro x hx; exact mem_filter.mpr ⟨l _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
      · intro x hx y hy k
        exact inj x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 k
          ((eq x hx).symm.trans (k.trans (eq y hy)))
    omega
  have z := (card_le_card cov).trans (card_union_le ..)
  have v := card_union_le A B
  have w := card_union_le (A ∪ B) C
  omega

structure Four (f g h j : Rank) : Prop where
  front : Triple f g h
  back : Triple g h j
  gap : ∀ x, f x ≠ j x

namespace Four
lemma rev (a : Four f g h j) : Four j h g f :=
  ⟨a.back.rev,a.front.rev,fun x => (a.gap x).symm⟩
variable (a : Four f g h j)
include a

-- Three consecutive columns fitting in a 3-set use all its symbols.
-- At the preceding column all three entries are new, forcing an
-- enclosing six-set and determining it uniquely.
lemma latin3 (u : U ∈ blocks g h) (w : U ∈ blocks h j) (c : U.card = 3) :
    Disjoint (U.image f) (U.image g) := by
  rw [disjoint_left]
  intro y hy t
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  have b := (memB.mp u).1
  have d := (memB.mp w).1
  have s : ({g x,h x,j x} : Finset X) ⊆ U.image g := by
    refine insert_subset (mem_image_of_mem _ hx) (insert_subset ?_ (singleton_subset_iff.mpr ?_))
    · rw [b]; exact mem_image_of_mem _ hx
    · rw [b,d]; exact mem_image_of_mem _ hx
  have eq := eq_of_subset_of_card_le s (by
    rw [card_image_of_injective _ a.front.snd.left,c]
    simp [a.back.fst.diff x,a.back.snd.diff x,a.back.gap x])
  rw [← eq] at t
  simp [a.front.fst.diff x,a.front.gap x,a.gap x] at t

lemma force6 (v : V ∈ blocks f g) (u : U ∈ blocks g h) (w : W ∈ blocks h j)
    (s : U ⊆ V) (t : W ⊆ U) (c : U.card = 3) :
    W = U ∧ V.card = 6 ∧ U.image f ∪ U.image g = V.image g := by
  have x := ((a.back.up u w t).resolve_left (by omega)).1
  subst W
  have d := a.latin3 u w c
  have k : (U.image f ∪ U.image g).card = 6 := by
    rw [card_union_of_disjoint d,card_image_of_injective _ a.front.fst.left,
      card_image_of_injective _ a.front.fst.right,c]
  have sub : U.image f ∪ U.image g ⊆ V.image g := union_subset
    (by rw [← (memB.mp v).1]; exact image_mono _ s) (image_mono _ s)
  have b := a.front.fst.high v
  have eq := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ a.front.fst.right,k];omega)
  rw [eq,card_image_of_injective _ a.front.fst.right] at k
  exact ⟨rfl,k,eq⟩

lemma force2 (v : V ∈ blocks f g) (u : U ∈ blocks g h) (w : W ∈ blocks h j)
    (s : U ⊆ V) (t : W ⊆ U) (c : U.card = 5) : W.card = 2 := by
  have k := a.rev.force6 (flipB (a.back.snd.comp w)) (flipB (a.front.snd.comp u))
    (flipB (a.front.fst.comp v)) (fun _ h => mem_compl.mpr fun z => mem_compl.mp h (t z))
    (fun _ h => mem_compl.mpr fun z => mem_compl.mp h (s z)) (by rw [compsz,c])
  rw [compsz] at k; omega

lemma middle (v : V ∈ blocks f g) (u : U ∈ blocks g h) (w : W ∈ blocks h j)
    (s : U ⊆ V) (t : W ⊆ U) : 3 ≤ U.card ∧ U.card ≤ 5 := by
  have b := a.front.down v u s
  have d := a.back.up u w t
  omega
end Four

lemma image_unique (inj : Function.Injective f) (eq : U.image f = V.image f) : U = V := by
  ext x
  exact ⟨fun h => fromImage inj (by rw [← eq];exact mem_image_of_mem _ h),
         fun h => fromImage inj (by rw [eq];exact mem_image_of_mem _ h)⟩

-- The two outer blocks may be chosen independently, given the middle one.
def Rigid (f g h j : Rank) : Prop := ∃ U ∈ fours f g, U ∈ fours g h ∧ U ∈ fours h j

structure Chains (S : Finset α) (f g h j : Rank) (p q r : α → Finset X) : Prop where
  table : Four f g h j
  left : ∀ x ∈ S, p x ∈ blocks f g
  mid : ∀ x ∈ S, q x ∈ blocks g h
  right : ∀ x ∈ S, r x ∈ blocks h j
  before : ∀ x ∈ S, q x ⊆ p x
  after : ∀ x ∈ S, r x ⊆ q x
  inj : ∀ x ∈ S, ∀ y ∈ S, p x = p y → q x = q y → r x = r y → x = y

namespace Chains
variable {r : α → Finset X} (a : Chains S f g h j p q r)
include a
lemma midSize (x) (u : x ∈ S) : 3 ≤ (q x).card ∧ (q x).card ≤ 5 :=
  a.table.middle (a.left _ u) (a.mid _ u) (a.right _ u) (a.before _ u) (a.after _ u)

lemma rev : Chains S j h g f (fun x => (r x)ᶜ) (fun x => (q x)ᶜ) (fun x => (p x)ᶜ) := by
  refine ⟨a.table.rev,fun x hx => flipB (a.table.back.snd.comp (a.right _ hx)),
    fun x hx => flipB (a.table.front.snd.comp (a.mid _ hx)),
    fun x hx => flipB (a.table.front.fst.comp (a.left _ hx)),?_,?_,?_⟩
  · intro x hx y hy; exact mem_compl.mpr fun k => mem_compl.mp hy (a.after x hx k)
  · intro x hx y hy; exact mem_compl.mpr fun k => mem_compl.mp hy (a.before x hx k)
  · intro x hx y hy e b c
    exact a.inj x hx y hy (by simpa using congrArg (fun z : Finset X => zᶜ) c)
      (by simpa using congrArg (fun z : Finset X => zᶜ) b)
      (by simpa using congrArg (fun z : Finset X => zᶜ) e)
lemma tiny : (S.filter fun x => (q x).card = 3).card ≤ 2 := by
  refine le_trans ?_ a.table.front.snd.threes
  apply card_le_card_of_injOn q
  · intro x hx; exact mem_filter.mpr ⟨a.mid _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  · intro x hx y hy eq
    obtain ⟨s,c⟩ := mem_filter.mp hx
    obtain ⟨t,d⟩ := mem_filter.mp hy
    obtain ⟨u,_,l⟩ := a.table.force6 (a.left _ s) (a.mid _ s) (a.right _ s) (a.before _ s) (a.after _ s) c
    obtain ⟨v,_,m⟩ := a.table.force6 (a.left _ t) (a.mid _ t) (a.right _ t) (a.before _ t) (a.after _ t) d
    exact a.inj x s y t (image_unique a.table.front.fst.right (by rw [← l,← m,eq])) eq
      (u.trans (eq.trans v.symm))
lemma no4 (n : ∀ x ∈ S, q x ∉ fours g h) : S.card ≤ 4 := by
  classical
  have sub : S ⊆ (S.filter fun x => (q x).card = 3) ∪ (S.filter fun x => (q x)ᶜ.card = 3) := by
    intro x hx
    have t := a.midSize x hx
    have k : (q x).card ≠ 4 := fun b => n x hx (memF.mpr ⟨a.mid _ hx,b⟩)
    simp only [mem_union,mem_filter,hx,true_and,compsz]; omega
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add a.tiny a.rev.tiny))

lemma fiber {U : Finset X} :
    (S.filter fun x => q x = U).card ≤ (within f g Uᶜ).card * (within h j U).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun x => ((p x)ᶜ,r x))
  · intro x hx
    obtain ⟨s,k⟩ := mem_filter.mp hx
    subst U
    exact mem_product.mpr ⟨memW.mpr ⟨a.table.front.fst.comp (a.left x s),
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
    · rw [mem_singleton.mp x]; exact a.table.front.snd.comp4 u
  have bounds (V) (v : V ∈ T) :
      (S.filter fun x => q x = V).card ≤ 9 ∧
      (¬ Rigid f g h j → (S.filter fun x => q x = V).card ≤ 3) := by
    have z := a.fiber (U := V)
    have c := (memF.mp (k V v)).2
    have d : Vᶜ.card = 4 := by rw [compsz,c]
    have l := a.table.front.fst.room (U := Vᶜ) (by omega)
    have r' := a.table.back.snd.room (U := V) (by omega)
    refine ⟨z.trans (Nat.mul_le_mul l r'),?_⟩
    intro n
    by_cases p' : Vᶜ ∈ blocks f g
    · have nr : V ∉ blocks h j := fun x => n ⟨V,
        memF.mpr ⟨by simpa using a.table.front.fst.comp p',c⟩, k V v, memF.mpr ⟨x,c⟩⟩
      exact z.trans (Nat.mul_le_mul l (a.table.back.snd.one_restriction c nr))
    · exact z.trans (Nat.mul_le_mul (a.table.front.fst.one_restriction d p') r')
  have t : T.card ≤ 2 := card_le_two
  rw [sumFib _ map]
  exact ⟨(sumUpper fun V v => (bounds V v).1).trans (by omega),fun n =>
    (sumUpper fun V v => (bounds V v).2 n).trans (by omega)⟩

lemma count4 (mid4 : ∀ x ∈ S, q x ∈ fours g h) : S.card ≤ 18 ∧ (¬ Rigid f g h j → S.card ≤ 6) := by
  classical
  by_cases v : ∃ x ∈ S, q x ∈ blocks f g ∨ q x ∈ blocks h j
  · obtain ⟨x,hx,k⟩ := v
    have u := mid4 x hx
    apply a.restricted u
    intro y hy
    rcases k with l|r'
    · have w := a.table.front.lock (memF.mpr ⟨l,(memF.mp u).2⟩) u
        (a.table.front.snd.comp4 (mid4 y hy)) (a.table.front.fst.comp (a.left y hy))
        (fun z hz => mem_compl.mpr fun t => mem_compl.mp hz (a.before y hy t))
      rcases w with w|w
      · exact Or.inr (by rw [← w,compl_compl])
      · exact Or.inl (by simpa using congrArg (fun z : Finset X => zᶜ) w)
    · exact a.table.back.lock' u (memF.mpr ⟨r',(memF.mp u).2⟩) (mid4 y hy) (a.right y hy) (a.after y hy)
  have n : S.card ≤ 6 := by
    refine le_trans ?_ a.table.front.snd.four_size
    apply card_le_card_of_injOn q
    · exact fun x s => mid4 x s
    · intro x hx y hy eq
      have u := mid4 x hx
      have c := (memF.mp u).2
      have d : (q x)ᶜ.card = 4 := by rw [compsz,c]
      have l := a.table.front.fst.one_restriction d (fun t =>
        v ⟨x,hx,Or.inl (by simpa using a.table.front.fst.comp t)⟩)
      have r' := a.table.back.snd.one_restriction c (fun t => v ⟨x,hx,Or.inr t⟩)
      have b : (S.filter fun z => q z = q x).card ≤ 1 := (a.fiber (U := q x)).trans (Nat.mul_le_mul l r')
      exact card_le_one.mp b x (mem_filter.mpr ⟨hx,rfl⟩) y (mem_filter.mpr ⟨hy,eq.symm⟩)
  exact ⟨by omega,fun _ => n⟩
lemma count : S.card ≤ 18 ∧ (¬ Rigid f g h j → S.card ≤ 6) := by
  by_cases k : ∀ x ∈ S, q x ∈ fours g h
  · exact a.count4 k
  push Not at k
  obtain ⟨x,hx,w⟩ := k
  have b := a.midSize x hx
  have c : (q x).card ≠ 4 := fun t => w (memF.mpr ⟨a.mid _ hx,t⟩)
  have d : ∀ y ∈ S, q y ∉ fours g h := by
    intro y hy z
    rcases (show (q x).card = 3 ∨ (q x).card = 5 by omega) with l|l
    · exact a.table.front.snd.three_no_four (a.mid _ hx) l z
    · exact a.table.front.snd.three_no_four (a.table.front.snd.comp (a.mid _ hx)) (by rw [compsz,l]) z
  have r := a.no4 d
  exact ⟨by omega,fun _ => by omega⟩
end Chains

structure Five (f g h j k : Rank) : Prop where
  front : Triple f g h
  mid : Triple g h j
  back : Triple h j k
  fj : ∀ x, f x ≠ j x
  fk : ∀ x, f x ≠ k x
  gk : ∀ x, g x ≠ k x

namespace Five
lemma rev (a : Five f g h j k) : Five k j h g f :=
  ⟨a.back.rev,a.mid.rev,a.front.rev,fun x => (a.gk x).symm,fun x => (a.fk x).symm,
    fun x => (a.fj x).symm⟩

variable (a : Five f g h j k)
include a
lemma left : Four f g h j := ⟨a.front,a.mid,a.fj⟩
lemma right : Four g h j k := ⟨a.mid,a.back,a.gk⟩
lemma shape (v : V ∈ blocks f g) (u : U ∈ blocks g h) (b : W ∈ blocks h j) (z : Z ∈ blocks j k)
    (x : U ⊆ V) (y : W ⊆ U) (t : Z ⊆ W) : U ∈ fours g h ∧ W = U := by
  have m := a.left.middle v u b x y
  have n := a.right.middle u b z y t
  have l := card_le_card y
  have nu : U.card ≠ 5 := by
    intro c
    have e := a.left.force2 v u b x y c
    omega
  have nw : W.card ≠ 3 := by
    intro c
    have e := (a.right.force6 u b z y t c).2.1
    omega
  exact ⟨memF.mpr ⟨u,by omega⟩,eq_of_subset_of_card_le y (by omega)⟩

-- A block inside the common middle four-set forces two fresh symbols
-- in the first column. They determine all six symbols of the outer block.
lemma outer (v : V ∈ blocks f g) (u : U ∈ fours g h) (w : U ∈ fours h j)
    (z : Z ∈ blocks j k) (s : U ⊆ V) (t : Z ⊆ U) :
    V.card = 6 ∧ U.image f ∪ U.image g = V.image g := by
  have c := (memF.mp u).2
  have b := (memB.mp (memF.mp u).1).1
  have d := b.trans (memB.mp (memF.mp w).1).1
  have dj : Disjoint (Z.image f) (U.image g) := by
    rw [disjoint_left]
    intro y hy r
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have sub : ({f x,g x,h x,j x,k x} : Finset X) ⊆ U.image g := by
      refine insert_subset ?_ (insert_subset (mem_image_of_mem _ (t hx))
        (insert_subset ?_ (insert_subset ?_ (singleton_subset_iff.mpr ?_))))
      · exact r
      · rw [b]; exact mem_image_of_mem _ (t hx)
      · rw [d]; exact mem_image_of_mem _ (t hx)
      · rw [d]; exact image_mono _ t (by rw [(memB.mp z).1]; exact mem_image_of_mem _ hx)
    have n := card_le_card sub
    rw [card_image_of_injective _ a.front.fst.right,c] at n
    simp [a.front.fst.diff x,a.front.snd.diff x,a.back.fst.diff x,a.back.snd.diff x,
      a.front.gap x,a.mid.gap x,a.back.gap x,a.fj x,a.fk x,a.gk x] at n
  have sub : U.image f ∪ U.image g ⊆ V.image g := union_subset
    (by rw [← (memB.mp v).1]; exact image_mono _ s) (image_mono _ s)
  have q : Z.image f ∪ U.image g ⊆ U.image f ∪ U.image g :=
    union_subset_union (image_mono _ t) (Subset.refl _)
  have bound := card_le_card q
  rw [card_union_of_disjoint dj,card_image_of_injective _ a.front.fst.left,
    card_image_of_injective _ a.front.fst.right,c] at bound
  have lo := a.back.snd.low z
  have hi := a.front.fst.high v
  have eq := eq_of_subset_of_card_le sub (by rw [card_image_of_injective _ a.front.fst.right]; omega)
  rw [eq,card_image_of_injective _ a.front.fst.right] at bound
  exact ⟨by omega,eq⟩

lemma after_rigid (r : Rigid f g h j) (u : U ∈ blocks g h) (b : W ∈ blocks h j)
    (z : Z ∈ blocks j k) (y : W ⊆ U) (t : Z ⊆ W) : False := by
  obtain ⟨D,p,q,w⟩ := r
  have m := a.right.middle u b z y t
  have n : W.card ≠ 3 := fun e => a.mid.snd.three_no_four b e w
  have l : W.card ≠ 5 := fun e => a.mid.snd.three_no_four (a.mid.snd.comp b) (by rw [compsz,e]) w
  have cw : W ∈ fours h j := memF.mpr ⟨b,by omega⟩
  have or := a.mid.lock q w (a.mid.snd.comp4 cw) (a.mid.fst.comp u)
    (fun _ h => mem_compl.mpr fun j => mem_compl.mp h (y j))
  have aux (m : Wᶜ ∈ fours f g) (s : Wᶜ ∈ fours g h) : False := by
    have e : W ∈ fours f g := by simpa using a.front.fst.comp4 m
    have f : W ∈ fours g h := by simpa using a.mid.fst.comp4 s
    have c := (a.outer (memF.mp e).1 f cw z (Subset.refl _) t).1
    omega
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

-- For fixed common middle block, the reverse order and complementary
-- sets give the same determination at the other end of the chain.
structure Long (f g h j k : Rank) (V U W Z : Finset X) : Prop where
  v : V ∈ blocks f g
  u : U ∈ blocks g h
  w : W ∈ blocks h j
  z : Z ∈ blocks j k
  s : U ⊆ V
  r : W ⊆ U
  t : Z ⊆ W
namespace Long
variable (a : Five f g h j k) (c : Long f g h j k V U W Z)
include a c
lemma shape : U ∈ fours g h ∧ U ∈ fours h j ∧ W = U := by
  obtain ⟨u,e⟩ := a.shape c.v c.u c.w c.z c.s c.r c.t
  exact ⟨u,memF.mpr ⟨e ▸ c.w,(memF.mp u).2⟩,e⟩
lemma outer : V.card = 6 ∧ U.image f ∪ U.image g = V.image g := by
  obtain ⟨u,w,e⟩ := c.shape a
  exact a.outer c.v u w c.z c.s (e ▸ c.t)
lemma rev : Long k j h g f Zᶜ Wᶜ Uᶜ Vᶜ :=
  ⟨flipB (a.back.snd.comp c.z),flipB (a.back.fst.comp c.w),flipB (a.front.snd.comp c.u),
   flipB (a.front.fst.comp c.v),fun _ h => mem_compl.mpr fun j => mem_compl.mp h (c.t j),
   fun _ h => mem_compl.mpr fun j => mem_compl.mp h (c.r j),
   fun _ h => mem_compl.mpr fun j => mem_compl.mp h (c.s j)⟩
lemma unique {V' U' W' Z' : Finset X} (d : Long f g h j k V' U' W' Z') (e : U = U') :
    V = V' ∧ W = W' ∧ Z = Z' := by
  have h := (c.shape a).2.2.trans (e.trans (d.shape a).2.2.symm)
  have q : Zᶜ = Z'ᶜ := image_unique a.back.snd.left (by
    rw [← ((c.rev a).outer a.rev).2,← ((d.rev a).outer a.rev).2,h])
  exact ⟨image_unique a.front.fst.right (by rw [← (c.outer a).2,← (d.outer a).2,e]),h,
    by simpa using congrArg (fun z : Finset X => zᶜ) q⟩
end Long

-- Counting full chains by the minimum rank i and span d.
structure Table (F : ℕ → Rank) : Prop where
  inj : ∀ i, i < 8 → Function.Injective (F i)
  diff : ∀ i j, i < j → j < 8 → ∀ x, F i x ≠ F j x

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
  ⟨a.edge i (by omega),a.edge _ hi,a.diff i _ (by omega) hi⟩
lemma five (i : ℕ) (hi : i+4 < 8) : Five (F i) (F (i+1)) (F (i+2)) (F (i+3)) (F (i+4)) :=
  ⟨a.triple i (by omega),a.triple (i+1) (by omega),a.triple (i+2) hi,
   a.diff i _ (by omega) (by omega),a.diff i _ (by omega) hi,a.diff (i+1) _ (by omega) hi⟩
lemma four (i : ℕ) (hi : i+3 < 8) : Four (F i) (F (i+1)) (F (i+2)) (F (i+3)) :=
  ⟨a.triple i (by omega),a.triple (i+1) hi,a.diff i _ (by omega) hi⟩
omit a in
lemma long (h : Valid F v) (r : InRange i d v) (j : ℕ) (l : i ≤ j) (u : j+4 ≤ i+d) :
    Long (F j) (F (j+1)) (F (j+2)) (F (j+3)) (F (j+4))
      (waitSet j v) (waitSet (j+1) v) (waitSet (j+2) v) (waitSet (j+3) v) :=
  ⟨cut h r l (by omega),cut h r (by omega) (by omega),cut h r (by omega) (by omega),
   cut h r (by omega) (by omega),waitSub _ v,waitSub _ v,waitSub _ v⟩
lemma span (h : Valid F v) (r : InRange i d v) : d ≤ 4 := by
  by_contra! big
  obtain ⟨x,hx⟩ := r.2.2
  have l := (memF.mp (((long h r i le_rfl (by omega)).shape (a.five i (by omega))).1)).2
  have u := ((long h r (i+1) (by omega) (by omega)).outer (a.five (i+1) (by omega))).1
  omega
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
omit a in
lemma groupOne (i : ℕ) : (groupAt A 1 i).card ≤ (blocks (F i) (F (i+1))).card := by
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
  refine ⟨a.four i hi,?_,?_,?_,fun v _ => waitSub i v,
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

lemma groupFour (i : ℕ) (hi : i+4 < 8) : (groupAt A 4 i).card ≤ 2 := by
  let S := groupAt A 4 i
  have chains (v : Rank) (hv : v ∈ S) := long (validA v (groupMem.mp hv).1) (groupMem.mp hv).2 i
    le_rfl le_rfl
  by_cases emp : S = ∅
  · change S.card ≤ 2; rw [emp,card_empty]; omega
  obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr emp
  let U := waitSet (i+1) v
  have b := a.five i hi
  have u := (chains v hv).shape b
  refine le_trans (b := ({U,Uᶜ} : Finset (Finset X)).card) ?_ card_le_two
  apply card_le_card_of_injOn (waitSet (i+1))
  · intro x hx
    have w := (chains x hx).shape b
    rw [Finset.mem_coe,mem_insert,mem_singleton]
    exact b.mid.lock u.1 u.2.1 w.2.1 (memF.mp w.1).1 (Subset.refl _)
  · intro x hx y hy eq
    obtain ⟨p,q,r⟩ := (chains x hx).unique b (chains y hy) eq
    refine determined (groupMem.mp hx).2 (groupMem.mp hy).2 ?_
    intro j s t
    rcases (show j = i ∨ j = i+1 ∨ j = i+2 ∨ j = i+3 by omega) with rfl|d|d|d
    · exact p
    · rw [d]; exact eq
    · rw [d]; exact q
    · rw [d]; exact r

lemma savings {u v : ℕ} (hu : u < 7) (hv : v < 7) (ne : u ≠ v)
    (p : ¬ Match (F u) (F (u+1))) (q : ¬ Match (F v) (F (v+1))) :
    ∑ i ∈ range 7, (groupAt A 1 i).card ≤ 90 := by
  let T := (range 7).erase u
  have e : u ∈ range 7 := mem_range.mpr hu
  have f : v ∈ T := mem_erase.mpr ⟨ne.symm,mem_range.mpr hv⟩
  have b := (groupOne validA u).trans ((a.edge u (by omega)).bad_size p)
  have c := (groupOne validA v).trans ((a.edge v (by omega)).bad_size q)
  have d : ∑ i ∈ T.erase v, (groupAt A 1 i).card ≤ 5 * 14 := by
    refine le_trans (sumUpper (n := 14) ?_) ?_
    · intro i hi
      have t : i < 7 := mem_range.mp (mem_of_mem_erase (mem_of_mem_erase hi))
      exact (groupOne validA i).trans (a.edge i (by omega)).size
    · rw [card_erase_of_mem f,show T.card = 6 by unfold T;rw [card_erase_of_mem e,card_range]]
  rw [← add_sum_erase _ _ e]
  change (groupAt A 1 u).card + (∑ i ∈ T, (groupAt A 1 i).card) ≤ 90
  rw [← add_sum_erase _ _ f]
  omega

lemma total {u v : ℕ} (hu : u < 7) (hv : v < 7) (ne : u ≠ v)
    (p : ¬ Match (F u) (F (u+1))) (q : ¬ Match (F v) (F (v+1))) : A.card ≤ 268 := by
  let D (d : ℕ) := (range (8-d)).biUnion (groupAt A d)
  have cov : A ⊆ D 0 ∪ D 1 ∪ D 2 ∪ D 3 ∪ D 4 := by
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
  have w1 : (D 1).card ≤ 90 := card_biUnion_le.trans (a.savings validA hu hv ne p q)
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
  have w4 : (D 4).card ≤ 4 * 2 := by
    refine card_biUnion_le.trans ?_
    exact (sumUpper (fun i hi => a.groupFour validA i (by have := mem_range.mp hi; omega))).trans (by simp)
  have t := card_union_le (D 0 ∪ D 1 ∪ D 2) (D 3)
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

lemma table_of_latin {I : Instance 8} (hl : IsLatin I) : Table (row I) := by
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
end LatinTransitions

open LatinTransitions

theorem OMA.solution : OMA.R_oeis_a351413_R1_H2_R2.H2 := by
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
  have t (i : Fin 7) (p : i ∈ bad) : ¬ Match (row I i.val) (row I (i.val+1)) := by
    change ¬ Match (row I i.castSucc.val) (row I i.succ.val)
    rw [rowFin,rowFin]; exact p
  obtain ⟨u,p,v,q,ne⟩ := Set.not_subsingleton_iff.mp hb
  have bound := (table_of_latin hl).total val u.isLt v.isLt (fun h => ne (Fin.ext h)) (t u p) (t v q)
  change Nat.card {v : Rank // good v} ≤ 268
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  exact bound
