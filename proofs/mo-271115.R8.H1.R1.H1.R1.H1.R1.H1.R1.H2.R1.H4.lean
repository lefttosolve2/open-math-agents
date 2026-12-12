import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Lex
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Perm.Lattice
import Mathlib.Data.List.Permutation
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-! Side-48 row placement. Credit: @Katsurado -/

namespace ToroidalReservedPairs
open Finset
variable {K : Type*} [Fintype K] [DecidableEq K] [AddCommGroup K]

def shift (A : Finset K) (z : K) := A.map (Equiv.addRight z).toEmbedding
def edge (d z : K) : Finset K := {z,z+d}

omit [Fintype K] in
private theorem shape (a b x : K) : shift {a,b} (x-a) = edge (b-a) x := by
  have h1 : a + (x-a) = x := by abel
  have h2 : b + (x-a) = x+(b-a) := by abel
  simp [shift,edge,h1,h2]

theorem reserve (d : K) (m : ℕ) (bound : 3*m ≤ Fintype.card K) :
    ∃ Z : Finset K, Z.card=m ∧ ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge d z) (edge d w) := by
  classical
  induction m with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨Z,cz,sep⟩ := ih (by omega)
    let bad := Z.biUnion (fun z => {z,z+d,z-d})
    have bc : bad.card ≤ 3*m := by
      calc
        _ ≤ ∑ z∈Z, ({z,z+d,z-d} : Finset K).card := card_biUnion_le
        _ ≤ ∑ _∈Z, 3 := sum_le_sum (fun z _ => by
          have := card_insert_le z ({z+d,z-d}:Finset K)
          have := card_insert_le (z+d) ({z-d}:Finset K)
          simp only [card_singleton] at *; omega)
        _ = _ := by simp [cz,Nat.mul_comm]
    obtain ⟨x,_,free⟩ := exists_mem_notMem_of_card_lt_card
      (show bad.card < (univ : Finset K).card by rw [card_univ]; omega)
    have clean (z) (hz : z∈Z) : x≠z ∧ x≠z+d ∧ x≠z-d := by
      have h : x∉({z,z+d,z-d} : Finset K) := fun h => free (mem_biUnion.mpr ⟨z,hz,h⟩)
      simpa using h
    have dis (z) (hz : z∈Z) : Disjoint (edge d x) (edge d z) := by
      apply disjoint_left.mpr
      intro y hy h
      have ex := clean z hz
      simp only [edge,mem_insert,mem_singleton] at hy h
      rcases hy with rfl|rfl <;> rcases h with h|h
      · exact ex.1 h
      · exact ex.2.1 h
      · exact ex.2.2 (eq_sub_of_add_eq h)
      · exact ex.1 (add_right_cancel h)
    refine ⟨insert x Z,by rw [card_insert_of_notMem (fun hx => (clean x hx).1 rfl),cz],?_⟩
    intro a ha b hb ne
    rcases mem_insert.mp ha with ha'|ha'
    · subst a
      exact dis _ ((mem_insert.mp hb).resolve_left (Ne.symm ne))
    · rcases mem_insert.mp hb with hb'|hb'
      · subst b; exact (dis _ ha').symm
      · exact sep _ ha' _ hb' ne

private theorem safe_pair (F Z : Finset K) (d a b : K)
    (sep : ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge d z) (edge d w))
    (present : Z.Nonempty) (space : 2*F.card+2*Z.card < Fintype.card K) :
    ∃ x : K, ∃ z ∈ Z, Disjoint (edge (b-a) x) F ∧
      ∀ w∈Z.erase z, Disjoint (edge d w) (edge (b-a) x) := by
  classical
  let used := Z.biUnion (edge d)
  let free := (F∪used)ᶜ
  have uc : used.card ≤ 2*Z.card := by
    calc
      _ ≤ ∑ z∈Z, (edge d z).card := card_biUnion_le
      _ ≤ ∑ _∈Z, 2 := sum_le_sum (fun z _ => by simpa [edge] using card_insert_le z ({z+d}:Finset K))
      _ = _ := by simp [Nat.mul_comm]
  have fc : F.card < free.card := by
    have := card_union_le F used
    dsimp [free]; rw [card_compl]; omega
  have moved : F.card < (free.map (Equiv.addRight (b-a)).toEmbedding).card := by simpa
  obtain ⟨y,hy,yf⟩ := exists_mem_notMem_of_card_lt_card moved
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  have xclear : x∉F ∧ x∉used := by simpa [free] using hx
  have ok : Disjoint (edge (b-a) x) F := by
    apply disjoint_left.mpr
    intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact xclear.1
    · exact mem_singleton.mp h ▸ yf
  have rem (z) (w) (hw : w∈Z.erase z) (skip : x+(b-a)∉edge d w) :
      Disjoint (edge d w) (edge (b-a) x) := by
    apply disjoint_left.mpr; intro p hp h
    rcases mem_insert.mp h with rfl|h
    · exact xclear.2 (mem_biUnion.mpr ⟨w,(mem_erase.mp hw).2,hp⟩)
    · exact skip (mem_singleton.mp h ▸ hp)
  by_cases hit : ∃ z∈Z, x+(b-a)∈edge d z
  · obtain ⟨z,hz,h⟩ := hit
    exact ⟨x,z,hz,ok,fun w hw => rem _ _ hw (fun clash =>
      disjoint_left.mp (sep w (mem_erase.mp hw).2 z hz (mem_erase.mp hw).1) clash h)⟩
  · obtain ⟨z,hz⟩ := present
    exact ⟨x,z,hz,ok,fun w hw => rem _ _ hw (fun clash => hit ⟨w,(mem_erase.mp hw).2,clash⟩)⟩



theorem replace_pairs (R : K → Finset K) (a b : K) (old todo : Finset K)
    (split : Disjoint old todo) (same : ∀ i∈old, R i={a,b})
    (pairs : ∀ i∈todo, (R i).card=2)
    (F Z : Finset K) (count : Z.card=old.card+todo.card)
    (separated : ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge (b-a) z) (edge (b-a) w))
    (avoid : ∀ z∈Z, Disjoint (edge (b-a) z) F)
    (space : 2*F.card+2*Z.card+2*todo.card ≤ Fintype.card K) :
    ∃ h : K → K, (∀ i∈old∪todo, Disjoint (shift (R i) (h i)) F) ∧
      ∀ i∈old∪todo, ∀ j∈old∪todo, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  induction todo using Finset.induction_on generalizing F Z with
  | empty =>
    simp only [union_empty,card_empty,Nat.add_zero] at *
    let e : old ≃ Z := Finset.equivOfCardEq count.symm
    let h (i : K) := if hi : i∈old then (e ⟨i,hi⟩).val-a else 0
    have sh (i) (hi : i∈old) : shift (R i) (h i)=edge (b-a) (e ⟨i,hi⟩) := by
      rw [same i hi]; simpa [h,hi] using shape a b (e ⟨i,hi⟩)
    refine ⟨h,fun i hi => ?_,fun i hi j hj ne => ?_⟩
    · rw [sh _ hi]; exact avoid _ (e ⟨i,hi⟩).property
    · rw [sh _ hi,sh _ hj]
      exact separated _ (e ⟨i,hi⟩).property _ (e ⟨j,hj⟩).property (fun h =>
        ne (congrArg Subtype.val (e.injective (Subtype.ext h))))
  | @insert i t fresh ih =>
    have nold : i∉old := fun hi => disjoint_left.mp split hi (mem_insert_self _ _)
    have notin : i∉old∪t := by simp [nold,fresh]
    have ct := card_insert_of_notMem fresh
    rw [ct] at count space
    obtain ⟨u,w,_,shape_i⟩ := card_eq_two.mp (pairs i (mem_insert_self _ _))
    have positive : Z.Nonempty := card_pos.mp (by omega)
    obtain ⟨x,z,hz,allowed,cover⟩ := safe_pair F Z (b-a) u w separated positive (by omega)
    let P := edge (w-u) x
    have pc : P.card ≤ 2 := by simpa [P,edge] using card_insert_le x ({x+(w-u)}:Finset K)
    have remain : Disjoint old t := split.mono_right (subset_insert _ _)
    obtain ⟨v,hv,hsep⟩ := ih remain (fun j hj => pairs _ (mem_insert_of_mem hj))
      (F∪P) (Z.erase z) (by rw [card_erase_of_mem hz];omega)
      (fun z h w k ne => separated z (mem_of_mem_erase h) w (mem_of_mem_erase k) ne)
      (fun w hw => disjoint_union_right.mpr ⟨avoid w (mem_of_mem_erase hw), cover w hw⟩)
      (by have := card_union_le F P; rw [card_erase_of_mem hz]; omega)
    let h := Function.update v i (x-u)
    have thisShape : shift (R i) (h i) = P := by simpa [h,shape_i,P] using shape u w x
    have rest (j) (hj : j∈old∪t) : h j=v j :=
      Function.update_of_ne (fun (e : j=i) => notin (e ▸ hj)) _ _
    have eq : old∪insert i t = insert i (old∪t) := by ext; simp
    rw [eq]
    refine ⟨h,fun j hj => ?_,fun j hj l hl ne => ?_⟩
    · rcases mem_insert.mp hj with rfl|hr
      · rw [thisShape]; exact allowed
      · rw [rest _ hr]; exact (disjoint_union_right.mp (hv _ hr)).1
    · rcases mem_insert.mp hj with j'|j'
      · subst j
        have hl' := (mem_insert.mp hl).resolve_left (Ne.symm ne)
        rw [thisShape,rest _ hl']; exact (disjoint_union_right.mp (hv _ hl')).2.symm
      · rcases mem_insert.mp hl with l'|l'
        · subst l; rw [thisShape,rest _ j']; exact (disjoint_union_right.mp (hv _ j')).2
        · rw [rest _ j',rest _ l']; exact hsep _ j' _ l' ne
end ToroidalReservedPairs

namespace ToroidalThreeHorizontal
open Finset
variable {K : Type*} [Fintype K] [DecidableEq K] [AddCommGroup K]

def shift (A : Finset K) (z : K) := A.map (Equiv.addRight z).toEmbedding
end ToroidalThreeHorizontal

namespace ToroidalSide35Difference
open Finset
variable {K : Type*} [AddCommGroup K] [DecidableEq K]

/-- All possible differences of a point of P and a point of Q. -/
def diff (P Q : Finset K) := (P ×ˢ Q).image (fun p => p.1-p.2)
end ToroidalSide35Difference

namespace ToroidalSharedRows
open Finset ToroidalSide35Difference

/-- All common labels give the same forbidden offset, zero. -/
theorem overlap_saving {n : ℕ} [NeZero n] (A B : Finset (Fin n)) :
    (diff A B).card + (A ∩ B).card ≤ A.card*B.card+1 := by
  classical
  let P := A ×ˢ B
  let D := (A ∩ B).image (fun x => (x,x))
  have ds : D ⊆ P := by
    rintro p hp
    obtain ⟨x,h,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr (mem_inter.mp h)
  have cd : D.card = (A∩B).card := card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)
  let T := (P \ D).image (fun p => p.1-p.2)
  have inc : diff A B ⊆ insert 0 T := by
    intro x hx
    obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hx
    by_cases ab : a=b
    · subst b; simp
    · apply mem_insert_of_mem
      apply mem_image_of_mem _ (a:=(a,b))
      apply mem_sdiff.mpr
      refine ⟨h,?_⟩
      rintro hh
      obtain ⟨z,_,e⟩ := mem_image.mp hh
      exact ab ((congrArg Prod.fst e).symm.trans (congrArg Prod.snd e))
  have hi := (card_le_card inc).trans (card_insert_le _ _)
  have left : T.card ≤ (P \ D).card := card_image_le
  have card := card_sdiff_add_card_eq_card ds
  have cp : P.card=A.card*B.card := card_product _ _
  omega
end ToroidalSharedRows

namespace ToroidalLinkedPairs
open Finset ToroidalThreeHorizontal ToroidalSide35Difference
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
variable {I : Type*} [DecidableEq I]

def five (d : K) := Function.Injective (fun k : Fin 5 => k.val • d)
theorem diff_le (A B : Finset K) : (diff A B).card ≤ A.card*B.card := by
  simpa only [diff,card_product] using card_image_le (s:=A×ˢB) (f:=fun z => z.1-z.2)

theorem member {F A : Finset K} {d : K} : d∈diff F A ↔ ∃ f∈F, ∃ a∈A, f-a=d := by
  constructor
  · rintro h
    obtain ⟨⟨f,a⟩,mem,eq⟩ := mem_image.mp h
    exact ⟨f,(mem_product.mp mem).1,a,(mem_product.mp mem).2,eq⟩
  · rintro ⟨f,hf,a,ha,rfl⟩
    exact mem_image_of_mem _ (mem_product.mpr ⟨hf,ha⟩ : (f,a)∈F×ˢA)

theorem avoid {F A : Finset K} {u : K} (hu : u∉diff F A) : Disjoint F (shift A u) := by
  apply disjoint_left.mpr
  intro z hz hza
  obtain ⟨a,ha,eq⟩ := mem_map.mp hza
  change a+u=z at eq
  apply hu
  exact member.mpr ⟨z,hz,a,ha,by rw [←eq]; abel⟩

theorem any_shift (F A : Finset K) (bound : (diff F A).card < Fintype.card K) : ∃ u, Disjoint F (shift A u) := by
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card (by simpa using bound : (diff F A).card < (univ : Finset K).card)
  exact ⟨u,avoid hu⟩

def linked (F : Finset K) (d : K) := ∃ x∈F, x+d∈F

private theorem walk {S : Finset K} {d : K} (stable : ∀ x∈S, x+d∈S) {x : K}
    (hx : x∈S) (t : ℕ) : x+t • d∈S := by
  induction t with
  | zero => simpa using hx
  | succ t ih => simpa only [succ_nsmul,←add_assoc] using stable _ ih

theorem link_of_boundary {F A : Finset K} {d : K}
    (boundary : ∃ x∈diff F A, x+d∉diff F A) :
    ∃ u, Disjoint F (shift A u) ∧ ∃ x∈F, x+d∈shift A u := by
  obtain ⟨z,hz,free⟩ := boundary
  obtain ⟨x,hx,a,ha,eq⟩ := member.mp hz
  refine ⟨z+d,avoid free,x,hx,mem_map.mpr ⟨a,ha,?_⟩⟩
  change a+(z+d)=x+d
  rw [←eq]; abel

/-- The first two pairs use a relative shift that forces their union to contain
one prescribed difference having at least five distinct multiples. -/
theorem link_two (A B : Finset K) (a : A.card=2) (b : B.card=2) (d : K) (big : five d) :
    ∃ u, Disjoint A (shift B u) ∧ ∃ x∈A, x+d∈shift B u := by
  apply link_of_boundary
  by_contra! stable
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < B.card by omega)
  have st := walk stable (member.mpr ⟨x,hx,y,hy,rfl⟩)
  let f (k : Fin 5) : diff A B := ⟨x-y+k.val • d,st k.val⟩
  have fi : Function.Injective f := by
    intro u v eq
    exact big (add_left_cancel (congrArg Subtype.val eq))
  have bound := Fintype.card_le_of_injective f fi
  simp only [Fintype.card_fin,Fintype.card_coe] at bound
  have size := diff_le A B
  rw [a,b] at size
  omega

theorem diff_union (F T C : Finset K) : diff (F∪T) C=diff F C∪diff T C := by

  ext z
  simp only [member,mem_union]
  constructor
  · rintro ⟨x,fx,y,cy,h⟩
    rcases fx with f|t
    · exact Or.inl ⟨x,f,y,cy,h⟩
    · exact Or.inr ⟨x,t,y,cy,h⟩
  · rintro (⟨x,fx,y,cy,h⟩|⟨x,tx,y,cy,h⟩)
    · exact ⟨x,Or.inl fx,y,cy,h⟩
    · exact ⟨x,Or.inr tx,y,cy,h⟩

theorem add_forbidden (F T C : Finset K) : (diff (F∪T) C).card ≤ (diff F C).card + (diff T C).card := by
  rw [diff_union]; exact card_union_le _ _

theorem already_linked (F C : Finset K) (a b d : K) (ha : a∈C) (hb : b∈C) (ne : a≠b)
    (dist : b-a=d) (linkedF : linked F d) : (diff F C).card < F.card*C.card := by
  obtain ⟨x,hx,hd⟩ := linkedF
  let f (p : K×K) := p.1-p.2
  have no : ¬ Set.InjOn f (F×ˢC : Finset (K×K)) := by
    intro inj
    have eq : x-a=x+d-b := by rw [←dist]; abel
    have same := inj (x₁:=(x,a)) (x₂:=(x+d,b)) (mem_product.mpr ⟨hx,ha⟩) (mem_product.mpr ⟨hd,hb⟩) eq
    exact ne (congrArg Prod.snd same)
  have lt := lt_of_le_of_ne (card_image_le (s:=F×ˢC) (f:=f)) (fun eq => no (card_image_iff.mp eq))
  simpa [diff,f] using lt

theorem shift_twice (A : Finset K) (v w : K) : shift (shift A v) w=shift A (v+w) := by
  ext x
  simp only [shift,mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y,⟨a,ha,rfl⟩,rfl⟩; exact ⟨a,ha,(add_assoc ..).symm⟩
  · rintro ⟨a,ha,rfl⟩; exact ⟨a+v,⟨a,ha,rfl⟩,add_assoc ..⟩

def joint (R : I → Finset K) (s : Finset I) := ∃ h : I → K, ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))

theorem restore (R : I → Finset K) (s : Finset I) (v : I→K) (ok : joint (fun i => shift (R i) (v i)) s) : joint R s := by
  obtain ⟨h,sep⟩ := ok
  exact ⟨fun i => v i+h i,fun i hi j hj ne => by simpa only [shift_twice] using sep i hi j hj ne⟩

/-- Reserve parallel disjoint edges and discard at most one for each preoccupied cell. -/
theorem repeated (R : K → Finset K) (s : Finset K) (d : K) (old : Finset K) (sub : old⊆s)
    (same : ∀ i∈old, R i={0,d}) (pairs : ∀i∈s, (R i).card=2) (F : Finset K)
    (slots : 3*(s.card+F.card) ≤ Fintype.card K) (space : 2*F.card+2*s.card+2*(s.card-old.card) ≤ Fintype.card K) :
    ∃ h : K → K, (∀ i∈s, Disjoint (shift (R i) (h i)) F) ∧
      ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  let todo := s\old
  have tc : todo.card=s.card-old.card := card_sdiff_of_subset sub
  have eq : old∪todo=s := by ext i; simp [todo]; tauto
  have split : Disjoint old todo := disjoint_left.mpr (fun _ ho ht => (mem_sdiff.mp ht).2 ho)
  obtain ⟨Z,count,edges⟩ := ToroidalReservedPairs.reserve (d-0) (s.card+F.card) (by simpa using slots)
  let dirty := Z.filter (fun z => ¬Disjoint (ToroidalReservedPairs.edge (d-0) z) F)
  have witness (z : dirty) : ∃ x∈(ToroidalReservedPairs.edge (d-0) z), x∈F := not_disjoint_iff.mp (mem_filter.mp z.property).2
  choose x in_edge in_F using witness
  let f (z : dirty) : F := ⟨x z,in_F z⟩
  have inj : Function.Injective f := by
    intro z w samePoint
    by_contra ne
    have neq : z.val≠w.val := fun h => ne (Subtype.ext h)
    have pt : x z=x w := congrArg Subtype.val samePoint
    exact disjoint_left.mp (edges _ (mem_filter.mp z.property).1 _ (mem_filter.mp w.property).1 neq) (in_edge z) (pt ▸ in_edge w)
  have dc := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe] at dc
  have ds : dirty⊆Z := filter_subset _ _
  have left := card_sdiff_of_subset ds
  obtain ⟨T,tz,tcard⟩ := exists_subset_card_eq (by omega : s.card≤(Z\dirty).card)
  have avoid (z) (hz:z∈T) : Disjoint (ToroidalReservedPairs.edge (d-0) z) F := by
    have e := mem_sdiff.mp (tz hz)
    by_contra bad
    exact e.2 (mem_filter.mpr ⟨e.1,bad⟩)
  have sum : old.card+todo.card=s.card := by rw [tc]; have := card_le_card sub; omega
  obtain ⟨h,clear,sep⟩ := ToroidalReservedPairs.replace_pairs R 0 d old todo split same
    (fun i hi => pairs i (mem_sdiff.mp hi).1) F T (tcard.trans sum.symm)
    (fun z hz w hw ne => edges z (mem_sdiff.mp (tz hz)).1 w (mem_sdiff.mp (tz hw)).1 ne) avoid (by simpa [tcard,tc] using space)
  rw [eq] at clear sep
  exact ⟨h,clear,sep⟩

structure Pack (R : I → Finset K) where
  rows : Finset I
  occupied : Finset K
  move : I → K
  kept : ∀ i∈rows, shift (R i) (move i) ⊆ occupied
  apart : ∀ i∈rows, ∀ j∈rows, i≠j → Disjoint (shift (R i) (move i)) (shift (R j) (move j))

protected def Pack.empty (R : I → Finset K) : Pack R where
  rows := ∅
  occupied := ∅
  move := fun _ => 0
  kept := by simp
  apart := by simp

def Pack.put (p : Pack R) (i : I) (fresh : i∉p.rows) (u : K) (free : Disjoint p.occupied (shift (R i) u)) : Pack R where
  rows := insert i p.rows
  occupied := p.occupied∪shift (R i) u
  move := Function.update p.move i u
  kept := by
    intro j hj
    rcases mem_insert.mp hj with rfl|old
    · simpa using (subset_union_right : shift (R i) u ⊆ p.occupied∪shift (R i) u)
    · have ne : j≠i := fun h => fresh (h ▸ old)
      simpa [Function.update_of_ne ne] using (p.kept j old).trans (subset_union_left (s₂:=shift (R i) u))
  apart := by
    intro j hj k hk ne
    rcases mem_insert.mp hj with rfl|oldJ <;> rcases mem_insert.mp hk with rfl|oldK
    · exact (ne rfl).elim
    · simpa [Function.update_of_ne ne.symm] using free.symm.mono_right (p.kept k oldK)
    · simpa [Function.update_of_ne ne] using free.mono_left (p.kept j oldJ)
    · have ji : j≠i := fun h => fresh (h ▸ oldJ)
      have ki : k≠i := fun h => fresh (h ▸ oldK)
      simpa [Function.update_of_ne ji,Function.update_of_ne ki] using p.apart _ oldJ _ oldK ne

end ToroidalLinkedPairs

namespace ToroidalLinkedPairs
open Finset ToroidalThreeHorizontal ToroidalSide35Difference
variable {K I : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K] [DecidableEq I]
variable {R : I → Finset K}

private theorem two_new (p : Pack R) (pool : Finset I) (room : p.rows.card+2 ≤ pool.card) :
    ∃ i∈pool, i∉p.rows ∧ ∃j∈pool, j∉insert i p.rows := by
  obtain ⟨i,hi,fi⟩ := exists_mem_notMem_of_card_lt_card (by omega : p.rows.card < pool.card)
  have more : (insert i p.rows).card < pool.card := by rw [card_insert_of_notMem fi]; omega
  obtain ⟨j,hj,fj⟩ := exists_mem_notMem_of_card_lt_card more
  exact ⟨i,hi,fi,j,hj,fj⟩

/-- Place two fresh pairs as a four-point block. A link internal to the block
saves one forbidden translation of the final pair. -/
theorem linked_block (p : Pack R) (pool : Finset I) (sub : p.rows ⊆ pool)
    (pairs : ∀i∈pool, (R i).card=2) (room : p.rows.card+2 ≤ pool.card)
    (space : p.occupied.card*4 < Fintype.card K) (C : Finset K) (cc : C.card=2)
    (a b : K) (ha : a∈C) (hb : b∈C) (ne : a≠b) (large : five (b-a)) :
    ∃ q : Pack R, q.rows ⊆ pool ∧ q.rows.card=p.rows.card+2 ∧
      q.occupied.card=p.occupied.card+4 ∧ (diff q.occupied C).card ≤ (diff p.occupied C).card+7 := by
  classical
  obtain ⟨i,hi,fi,j,hj,fj⟩ := two_new p pool room
  obtain ⟨u,sep,x,hx,hxu⟩ := link_two (R i) (R j) (pairs i hi) (pairs j hj) (b-a) large
  let T := R i ∪ shift (R j) u
  have four : T.card=4 := by
    rw [show T=R i∪shift (R j) u from rfl,card_union_of_disjoint sep]
    simp [shift,pairs i hi,pairs j hj]
  obtain ⟨v,free⟩ := any_shift p.occupied T ((diff_le _ _).trans_lt (by simpa only [four] using space))
  have split : shift T v=shift (R i) v ∪ shift (R j) (u+v) := by
    rw [←shift_twice]; exact map_union _ _
  rw [split] at free
  obtain ⟨freeI,freeJ⟩ := disjoint_union_right.mp free
  have sep' : Disjoint (shift (R i) v) (shift (R j) (u+v)) := by
    rw [←shift_twice]; exact (disjoint_map _).mpr sep
  let mid := p.put i fi v freeI
  have placeJ : Disjoint mid.occupied (shift (R j) (u+v)) := disjoint_union_left.mpr ⟨freeJ,sep'⟩
  let q := mid.put j fj (u+v) placeJ
  have shiftedLink : linked (shift T v) (b-a) := by
    refine ⟨x+v,mem_map.mpr ⟨x,mem_union_left _ hx,rfl⟩,?_⟩
    refine mem_map.mpr ⟨x+(b-a),mem_union_right _ hxu,?_⟩
    change x+(b-a)+v=x+v+(b-a)
    abel
  have bill := already_linked (shift T v) C a b (b-a) ha hb ne rfl shiftedLink
  rw [show (shift T v).card=4 by simpa only [shift,card_map] using four,cc] at bill
  have occ : q.occupied=p.occupied∪shift T v := by rw [split,←Finset.union_assoc]; rfl
  have cost := add_forbidden p.occupied (shift T v) C
  refine ⟨q, insert_subset hj (insert_subset hi sub),?_,?_,?_⟩
  · change (insert j (insert i p.rows)).card=_
    rw [card_insert_of_notMem fj,card_insert_of_notMem fi]
  · rw [occ,card_union_of_disjoint (split.symm ▸ free)]; simp [shift,four]
  · rw [occ]; omega

theorem plain_pair (p : Pack R) (pool : Finset I) (sub : p.rows ⊆ pool)
    (pairs : ∀i∈pool, (R i).card=2) (room : p.rows.card < pool.card)
    (space : p.occupied.card*2 < Fintype.card K) (C : Finset K) (cc : C.card=2) :
    ∃ q : Pack R, q.rows ⊆ pool ∧ q.rows.card=p.rows.card+1 ∧
      q.occupied.card=p.occupied.card+2 ∧ (diff q.occupied C).card ≤ (diff p.occupied C).card+4 := by
  obtain ⟨i,hi,fresh⟩ := exists_mem_notMem_of_card_lt_card room
  obtain ⟨u,free⟩ := any_shift p.occupied (R i)
    ((diff_le _ _).trans_lt (by simpa only [pairs i hi] using space))
  let q := p.put i fresh u free
  have delta := diff_le (shift (R i) u) C
  rw [show (shift (R i) u).card=2 by simp [shift,pairs i hi],cc] at delta
  have est := add_forbidden p.occupied (shift (R i) u) C
  refine ⟨q, insert_subset hi sub, card_insert_of_notMem fresh,?_,?_⟩
  · change (p.occupied∪shift (R i) u).card=_
    rw [card_union_of_disjoint free]; simp [shift,pairs i hi]
  · change (diff (p.occupied∪shift (R i) u) C).card ≤ _
    omega

end ToroidalLinkedPairs

namespace ToroidalLinkedPairs
open Finset ToroidalThreeHorizontal ToroidalSide35Difference
variable {K I : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K] [DecidableEq I]

/-- Reserve a final pair, place b linked blocks of two rows apiece, and add
t further rows singly. Count the number of shifts forbidden to the final row. -/
theorem reserve_last (R : I → Finset K) (s : Finset I) (c : I) (hc : c∈s)
    (b t : ℕ) (count : s.card=2*b+t+1) (pairs : ∀i∈s, (R i).card=2)
    (largeBlocks : ∀j < b, 4*j*4 < Fintype.card K)
    (largeSingles : ∀j < t, (4*b+2*j)*2 < Fintype.card K)
    (lastRoom : 7*b+4*t < Fintype.card K) (x y : K) (hx : x∈R c) (hy : y∈R c)
    (ne : x≠y) (order : five (y-x)) : joint R s := by
  classical
  let pool := s.erase c
  have pc : pool.card=2*b+t := by simp [pool,card_erase_of_mem hc,count]
  have pair (i) (hi:i∈pool) := pairs i (mem_of_mem_erase hi)
  have blocks (j : ℕ) (limit : j ≤ b) : ∃ p : Pack R, p.rows ⊆ pool ∧
      p.rows.card=2*j ∧ p.occupied.card=4*j ∧ (diff p.occupied (R c)).card ≤ 7*j := by
    induction j with
    | zero =>
      refine ⟨Pack.empty R,by simp [Pack.empty],by simp [Pack.empty],by simp [Pack.empty],?_⟩
      simp [Pack.empty,diff]
    | succ j ih =>
      obtain ⟨p,sub,rows,used,charge⟩ := ih (by omega)
      obtain ⟨q,qs,qr,qo,qc⟩ := linked_block p pool sub pair (by omega)
        (by simpa only [used] using largeBlocks j (by omega)) (R c) (pairs c hc) x y hx hy ne order
      exact ⟨q,qs,by omega,by omega,by omega⟩
  have singles (j : ℕ) (limit : j ≤ t) : ∃ p : Pack R, p.rows ⊆ pool ∧
      p.rows.card=2*b+j ∧ p.occupied.card=4*b+2*j ∧ (diff p.occupied (R c)).card ≤ 7*b+4*j := by
    induction j with
    | zero => simpa using blocks b le_rfl
    | succ j ih =>
      obtain ⟨p,sub,rows,used,charge⟩ := ih (by omega)
      obtain ⟨q,qs,qr,qo,qc⟩ := plain_pair p pool sub pair (by omega)
        (by simpa only [used] using largeSingles j (by omega)) (R c) (pairs c hc)
      exact ⟨q,qs,by omega,by omega,by omega⟩
  obtain ⟨p,sub,rows,_,charge⟩ := singles t le_rfl
  have full := eq_of_subset_of_card_le sub (by omega)
  obtain ⟨v,free⟩ := any_shift p.occupied (R c) (charge.trans_lt lastRoom)
  have fresh : c∉p.rows := by rw [full]; exact notMem_erase c s
  let q := p.put c fresh v free
  have all : q.rows=s := by
    change insert c p.rows=s
    rw [full,insert_erase hc]
  exact ⟨q.move,fun i hi j hj ne => q.apart i (all.symm ▸ hi) j (all.symm ▸ hj) ne⟩

end ToroidalLinkedPairs

namespace ToroidalLinkedPairs
open Finset ToroidalThreeHorizontal Fin.NatCast

private theorem small_multiple {K : Type*} [AddCommGroup K] (d : K) (low : ¬five d) :
    ∃t : ℕ, 0 < t ∧ t ≤ 4 ∧ t • d=0 := by
  by_contra! none
  apply low
  have clash (i j : Fin 5) (lt : i.val < j.val) (eq : i.val • d=j.val • d) : False := by
    have bounds := j.isLt
    have sum : i.val+(j.val-i.val)=j.val := by omega
    have zero : (j.val-i.val) • d=0 := by
      apply add_left_cancel (a:=i.val • d)
      rw [←add_nsmul,sum,add_zero,eq]
    exact none (j.val-i.val) (by omega) (by omega) zero
  intro i j eq
  apply Fin.ext
  by_contra diff
  rcases lt_or_gt_of_ne diff with h|h
  · exact clash i j h eq
  · exact clash j i h eq.symm

/-- An unoriented pair of additive order at most four has one of three possible
positive distances around a cycle. -/
private theorem short_distances {n : ℕ} [NeZero n] (d : Fin n) (ne : d≠0)
    (short : d.val ≤ n/2) (low : ¬five d) :
    d.val=n/2 ∨ d.val=n/3 ∨ d.val=n/4 := by
  obtain ⟨t,pos,size,zero⟩ := small_multiple d low
  have scalar (a : ℕ) : (a • d).val=(a*d.val)%n := by
    induction a with
    | zero => simp
    | succ a ih => rw [succ_nsmul,Fin.val_add,ih,Nat.mod_add_mod,Nat.succ_mul]
  have z : (t*d.val)%n=0 := by rw [←scalar,zero]; rfl
  obtain ⟨q,eq⟩ := Nat.dvd_of_mod_eq_zero z
  have nd : 0 < d.val := Nat.pos_of_ne_zero (fun h => ne (Fin.ext h))
  have nn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have bound : t*d.val ≤ 4*d.val := Nat.mul_le_mul_right _ size
  have upper : q ≤ 2 := by
    by_contra! gt
    have more : n*3 ≤ n*q := Nat.mul_le_mul_left _ gt
    omega
  interval_cases q <;> interval_cases t <;> (try simp at eq) <;> omega

private theorem normalize_short {n : ℕ} [NeZero n] (A : Finset (Fin n)) (pair : A.card=2) :
    ∃d v : Fin n, d≠0 ∧ d.val ≤ n/2 ∧ shift A v={0,d} := by
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp pair
  have nz : y-x≠0 := sub_ne_zero.mpr ne.symm
  by_cases short : (y-x).val ≤ n/2
  · exact ⟨y-x,-x,nz,short,by simp [eq,shift,sub_eq_add_neg]⟩
  have dpos : 0<(y-x).val := Nat.pos_of_ne_zero (fun h => nz (Fin.ext h))
  have back : (x-y).val=n-(y-x).val := by
    rw [←neg_sub y x,Fin.val_neg',Nat.mod_eq_of_lt (by have := (y-x).isLt; omega)]
  exact ⟨x-y,-y,sub_ne_zero.mpr ne,by omega,by simp [eq,shift,sub_eq_add_neg,pair_comm]⟩

/-- If the final pair has at least five distinct multiples, use the linked
blocks. Otherwise a common distance occurs on enough rows to use disjoint
parallel edges. -/
theorem cyclic_inventory {n : ℕ} [NeZero n] (R : Fin n → Finset (Fin n)) (s : Finset (Fin n))
    (pairs : ∀i∈s,(R i).card=2) (b t copies : ℕ) (count : s.card=2*b+t+1)
    (blocks : ∀j < b,4*j*4 < n) (singles : ∀j < t,(4*b+2*j)*2 < n) (last : 7*b+4*t < n)
    (freq : 3*(copies-1) < s.card) (slots : 3*s.card ≤ n)
    (room : 2*s.card+2*(s.card-copies) ≤ n) : joint R s := by
  classical
  have each (i : Fin n) : ∃d v : Fin n,
      i∈s → d≠0 ∧ d.val ≤ n/2 ∧ shift (R i) v={0,d} := by
    by_cases hi : i∈s
    · obtain ⟨d,v,h⟩ := normalize_short _ (pairs i hi)
      exact ⟨d,v,fun _ => h⟩
    · exact ⟨0,0,fun h => (hi h).elim⟩
  choose d v hs using each
  let N (i : Fin n) := shift (R i) (v i)
  apply restore R s v
  have shapes (i) (hi : i∈s) : N i={0,d i} := (hs i hi).2.2
  have sizes (i) (hi : i∈s) : (N i).card=2 := by simp [N,shift,pairs i hi]
  by_cases high : ∃i∈s,five (d i)
  · obtain ⟨i,hi,order⟩ := high
    exact reserve_last N s i hi b t count sizes
      (by simpa using blocks) (by simpa using singles) (by simpa using last)
      0 (d i) (by simp [shapes i hi]) (by simp [shapes i hi]) (hs i hi).1.symm (by simpa using order)
  push Not at high
  let S (m : ℕ) := s.filter (fun i => (d i).val=m)
  have cover : s⊆S (n/2)∪S (n/3)∪S (n/4) := by
    intro i hi
    rcases short_distances (d i) (hs i hi).1 (hs i hi).2.1 (high i hi) with h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,h⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
  have bound := (card_le_card cover).trans (card_union_le _ _)
  have inner := card_union_le (S (n/2)) (S (n/3))
  have many : ∃m : ℕ, copies≤(S m).card := by
    by_cases h2 : copies≤(S (n/2)).card
    · exact ⟨_,h2⟩
    by_cases h3 : copies≤(S (n/3)).card
    · exact ⟨_,h3⟩
    exact ⟨n/4,by omega⟩
  obtain ⟨m,hm⟩ := many
  have ident (i : Fin n) (hi : i∈S m) : N i={0,(m : Fin n)} := by
    obtain ⟨ins,e⟩ := mem_filter.mp hi
    rw [shapes i ins,←e,Fin.cast_val_eq_self]
  obtain ⟨h,_,sep⟩ := repeated N s (m : Fin n) (S m) (filter_subset _ _) ident sizes ∅
    (by simpa using slots) (by simp only [card_empty,Fintype.card_fin,Nat.mul_zero,Nat.zero_add]; omega)
  exact ⟨h,sep⟩
end ToroidalLinkedPairs

namespace ToroidalSide48Layers

/-- Every actual row fits in the corresponding template row. A template may
have additional rows at the end. -/
def dominated : List ℕ → List ℕ → Bool
  | [],_ => true
  | _::_,[] => false
  | a::xs,b::ys => decide (a ≤ b) && dominated xs ys

end ToroidalSide48Layers

namespace ToroidalSide48Padding
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal ToroidalSide48Layers
abbrev K := Fin 48

private theorem longer (r t : List ℕ) (fit : dominated r t=true) : r.length ≤ t.length := by
  induction r generalizing t with
  | nil => simp
  | cons a r ih =>
    cases t with
    | nil => contradiction
    | cons b t => exact Nat.succ_le_succ (ih _ (Bool.and_eq_true_iff.mp fit).2)

private theorem zeros (t : List ℕ) : dominated (List.replicate t.length 0) t=true := by
  induction t with
  | nil => rfl
  | cons a t ih => simpa only [List.length_cons,List.replicate_succ,dominated,Nat.zero_le,decide_true,Bool.true_and] using ih

private theorem append_zeros (r t : List ℕ) (fit : dominated r t=true) :
    dominated (r++List.replicate (t.length-r.length) 0) t=true := by
  induction r generalizing t with
  | nil => simpa using zeros t
  | cons a r ih =>
    cases t with
    | nil => contradiction
    | cons b t =>
      obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp fit
      apply Bool.and_eq_true_iff.mpr
      exact ⟨first,by simpa using ih t rest⟩

private theorem enlarge (R : K→Finset K) (ids : List K) (t : List ℕ) (nd : ids.Nodup)
    (eq : ids.length=t.length) (fit : dominated (ids.map (fun i=>(R i).card)) t=true)
    (small : ∀k∈t,k ≤ 48) : ∃ A : K→Finset K,
    ids.map (fun i=>(A i).card)=t ∧ ∀i∈ids,R i⊆A i := by
  classical
  induction ids generalizing t with
  | nil =>
    have nil : t=[] := List.length_eq_zero_iff.mp eq.symm
    subst t
    exact ⟨R,rfl,by simp⟩
  | cons i ids ih =>
    cases t with
    | nil => simp at eq
    | cons k t =>
      obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp fit
      have need : (R i).card ≤ k := of_decide_eq_true one
      have avail : k≤(univ : Finset K).card := by
        simpa only [card_univ,Fintype.card_fin] using small k (List.mem_cons_self ..)
      obtain ⟨u,sub,_,size⟩ := exists_subsuperset_card_eq (subset_univ (R i)) need avail
      obtain ⟨fresh,ns⟩ := List.nodup_cons.mp nd
      obtain ⟨B,bs,inc⟩ := ih _ ns (by simpa using eq) rest (fun j hj=>small j (List.mem_cons_of_mem _ hj))
      let A := Function.update B i u
      have atI : A i=u := by simp [A]
      have atOld (j) (hj:j∈ids) : A j=B j := Function.update_of_ne (fun h : j=i=>fresh (h ▸ hj)) _ _
      refine ⟨A,?_,?_⟩
      · rw [List.map_cons,atI,size,←bs]
        exact congrArg (List.cons k) (List.map_congr_left (fun j hj=>congrArg Finset.card (atOld j hj)))
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|old
        · rwa [atI]
        · rw [atOld _ old]
          exact inc _ old

/-- Extend each row inside the board to its template size. Missing rows use
fresh physical labels. Restricting the resulting placement preserves disjointness. -/
theorem transfer (t : List ℕ) (width : t.length ≤ 48) (small : ∀ k∈t,k ≤ 48)
    (pack : ∀(A : K→Finset K) (ns : List K), ns.Nodup →
      ns.map (fun i=>(A i).card)=t → joint A ns.toFinset)
    (R : K→Finset K) (ids : List K) (nd : ids.Nodup) (r : List ℕ)
    (size : ids.map (fun i=>(R i).card)=r) (fit : dominated r t=true) : joint R ids.toFinset := by
  classical
  have rl : r.length=ids.length := by simp only [←size,List.length_map]
  have len := longer r t fit
  let used := ids.toFinset
  have card : used.card=ids.length := List.toFinset_card_of_nodup nd
  have cap : t.length-r.length ≤ usedᶜ.card := by
    rw [card_compl,Fintype.card_fin,card]; omega
  obtain ⟨T,free,tc⟩ := exists_subset_card_eq cap
  let extra := T.toList
  have extraLen : extra.length=t.length-r.length := by simpa [extra] using tc
  have apart (i) (hi:i∈extra) : i∉ids := by
    have hv : i∈T := mem_toList.mp hi
    intro old
    exact (mem_compl.mp (free hv)) (List.mem_toFinset.mpr old)
  have newNd : (ids++extra).Nodup := List.nodup_append.mpr
    ⟨nd,T.nodup_toList,fun x hx y hy eq=>apart y hy (eq ▸ hx)⟩
  let seed := fun i=>if i∈ids then R i else ∅
  have first : ids.map (fun i=>(seed i).card)=r := by
    rw [←size]
    exact List.map_congr_left (fun i hi=>by simp [seed,hi])
  have pad : extra.map (fun i=>(seed i).card)=List.replicate (t.length-r.length) 0 := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by simpa using extraLen,?_⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    simp [seed,apart i hi]
  have full : (ids++extra).length=t.length := by rw [List.length_append,extraLen]; omega
  obtain ⟨A,eq,incl⟩ := enlarge seed (ids++extra) t newNd full
    (by rw [List.map_append,first,pad]; exact append_zeros r t fit) small
  obtain ⟨h,all⟩ := pack A (ids++extra) newNd eq
  have orig (i) (hi:i∈ids.toFinset) : i∈(ids++extra).toFinset :=
    List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hi))
  have shifted (i) (hi:i∈ids.toFinset) : shift (R i) (h i)⊆shift (A i) (h i) := by
    have mem := List.mem_toFinset.mp hi
    have sub := incl i (List.mem_append_left _ mem)
    simp only [seed,if_pos mem] at sub
    exact Finset.map_subset_map.mpr sub
  exact ⟨h,fun i hi j hj ne=>(all i (orig i hi) j (orig j hj) ne).mono (shifted i hi) (shifted j hj)⟩

end ToroidalSide48Padding

namespace ToroidalSide48Layers
open Finset ToroidalThreeHorizontal
abbrev K := Fin 48
abbrev Move := List ℕ × ℕ

def layer (L : ℕ) (A : Finset K) (r : ℕ) := A.filter (fun x=>x.val%L=r)
def counts (L : ℕ) (A : Finset K) := (List.range L).map (fun r=>(layer L A r).card)
def canon (v : List ℕ) := (List.range v.length).foldl (fun best k=>min best (v.rotateLeft k)) v
def dot (v b : List ℕ) := (List.zipWith (·*·) v b).sum
def advance (e t : List ℕ) (k : ℕ) := List.zipWith (fun x y=>x+k*y) e t

def permitted (L : ℕ) (e t : List ℕ) (k : ℕ) : Bool :=
  decide (t.length=L ∧ 0 < k ∧
    (dot t e+(k-1)*dot t t < 48/L ∨
      (L=3 ∧ dot t e=0 ∧ ((t.Perm [2,0,0] ∧ k ≤ 5) ∨ (t.Perm [1,1,0] ∧ k ≤ 9)))))

def inventory (moves : List Move) := moves.flatMap (fun (t,k)=>List.replicate k (canon t))
def run (L : ℕ) (e : List ℕ) : List Move → Bool
  | [] => true
  | (t,k)::rest => permitted L e t k && run L (advance e t k) rest

/-- The cardinality of either layer after adding disjoint translated rows. -/
theorem layer_grow {I : Type*} [DecidableEq I] (L : ℕ) (old : Finset K) (s : Finset I)
    (A : I→Finset K) (away : ∀i∈s, Disjoint old (A i))
    (apart : ∀i∈s,∀j∈s,i≠j → Disjoint (A i) (A j)) (r : ℕ) :
    (layer L (old ∪ s.biUnion A) r).card=(layer L old r).card+∑i∈s,(layer L (A i) r).card := by
  classical
  have eq : layer L (old ∪ s.biUnion A) r = layer L old r ∪ s.biUnion (fun i=>layer L (A i) r) := by
    ext x
    simp only [layer,mem_filter,mem_union,mem_biUnion]
    constructor
    · rintro ⟨hx,pr⟩
      rcases hx with prev|⟨i,hi,here⟩
      · exact Or.inl ⟨prev,pr⟩
      · exact Or.inr ⟨i,hi,here,pr⟩
    · rintro (⟨prev,pr⟩|⟨i,hi,here,pr⟩)
      · exact ⟨Or.inl prev,pr⟩
      · exact ⟨Or.inr ⟨i,hi,here⟩,pr⟩
  have one : Disjoint (layer L old r) (s.biUnion (fun i=>layer L (A i) r)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (away i hi) (mem_filter.mp hx).1 (mem_filter.mp h).1
  have two : (s : Set I).PairwiseDisjoint (fun i=>layer L (A i) r) :=
    fun i hi j hj ne => (apart i hi j hj ne).mono (filter_subset _ _) (filter_subset _ _)
  rw [eq,card_union_of_disjoint one,card_biUnion two]

end ToroidalSide48Layers

namespace ToroidalSide48Layers
open Finset ToroidalThreeHorizontal

theorem counts_length (L : ℕ) (A : Finset K) : (counts L A).length=L := by simp [counts]

theorem counts_sum (L : ℕ) (hL : 0 < L) (A : Finset K) : (counts L A).sum=A.card := by
  unfold counts
  rw [←List.sum_toFinset _ List.nodup_range]
  have rangeEq : (List.range L).toFinset=Finset.range L := by ext i; simp
  rw [rangeEq]
  change (∑r∈Finset.range L,(A.filter (fun x=>x.val%L=r)).card)=A.card
  rw [sum_card_fiberwise_eq_card_filter A (Finset.range L) (fun x : K=>x.val%L)]
  simp [Nat.mod_lt _ hL]

/-- The occupied counts increase coordinate by coordinate by the batch size
times its common count vector. -/
theorem counts_grow {I : Type*} [DecidableEq I] (L : ℕ) (old : Finset K) (s : Finset I)
    (A : I→Finset K) (t : List ℕ) (len : t.length=L)
    (away : ∀i∈s,Disjoint old (A i))
    (apart : ∀i∈s,∀j∈s,i≠j→Disjoint (A i) (A j)) (shape : ∀i∈s,counts L (A i)=t) :
    counts L (old∪s.biUnion A)=advance (counts L old) t s.card := by
  apply List.ext_getElem
  · simp [advance,counts_length,len]
  · intro r hr ht
    have lo : r < L := by simpa only [counts_length] using hr
    have tr : r < t.length := by omega
    have atR (i) (hi:i∈s) : (layer L (A i) r).card=t[r] := calc
      _ = (counts L (A i))[r]'(by simpa only [counts_length] using lo) := by simp [counts]
      _ = t[r] := List.getElem_of_eq (shape i hi) _
    simp only [advance,List.getElem_zipWith,counts,List.getElem_map,List.getElem_range]
    rw [layer_grow L old s A away apart r,sum_congr rfl atR,sum_const,nsmul_eq_mul]
    simp

/-- Each permitted batch can be placed with the requested final orientation.
The executor handles the order and all occupied classes across batches. -/
def Batches (L : ℕ) (R : K→Finset K) := ∀(s : Finset K) (old : Finset K) (t : List ℕ),
  (∀i∈s,canon (counts L (R i))=canon t) →
  permitted L (counts L old) t s.card=true →
  ∃h : K→K, (∀i∈s,Disjoint old (shift (R i) (h i))) ∧
    (∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
    ∀i∈s,counts L (shift (R i) (h i))=t

private def clears (R : K→Finset K) (ids : Finset K) (old : Finset K) :=
  ∃h : K→K, (∀i∈ids,Disjoint old (shift (R i) (h i))) ∧
    ∀i∈ids,∀j∈ids,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))

private theorem glue (R : K→Finset K) (s t old : Finset K) (h : K→K)
    (sep : Disjoint s t)
    (away : ∀i∈s,Disjoint old (shift (R i) (h i)))
    (apart : ∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j)))
    (later : clears R t (old ∪ s.biUnion (fun i=>shift (R i) (h i)))) :
    clears R (s∪t) old := by
  classical
  obtain ⟨g,avoid,next⟩ := later
  let combined := fun i=>if i∈s then h i else g i
  have first (i) (hi:i∈s) : combined i=h i := if_pos hi
  have second (i) (hi:i∈t) : combined i=g i :=
    if_neg (fun hs=>disjoint_left.mp sep hs hi)
  have cross (i) (hi:i∈s) (j) (hj:j∈t) :
      Disjoint (shift (R i) (h i)) (shift (R j) (g j)) := by
    apply (avoid j hj).mono_left
    intro x hx
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hx⟩)
  refine ⟨combined,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with hs|ht
    · rw [first i hs]
      exact away i hs
    · rw [second i ht]
      exact (avoid i ht).mono_left subset_union_left
  · intro i hi j hj ne
    rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
    · rw [first i a,first j b]
      exact apart i a j b ne
    · rw [first i a,second j b]
      exact cross i a j b
    · rw [second i a,first j b]
      exact (cross j b i a).symm
    · rw [second i a,second j b]
      exact next i a j b ne

private theorem execute_from (L : ℕ) (R : K→Finset K) (place : Batches L R)
    (moves : List Move) (ids : List K) (old : Finset K) (nd : ids.Nodup)
    (shape : ids.map (fun i=>canon (counts L (R i)))=inventory moves)
    (ok : run L (counts L old) moves=true) : clears R ids.toFinset old := by
  classical
  induction moves generalizing ids old with
  | nil =>
    have e : ids=[] := List.map_eq_nil_iff.mp shape
    subst ids
    exact ⟨fun _=>0,by simp,by simp⟩
  | cons m moves ih =>
    obtain ⟨t,k⟩ := m
    change ids.map (fun i=>canon (counts L (R i)))=List.replicate k (canon t) ++ inventory moves at shape
    obtain ⟨pre,rest,rfl,ps,rs⟩ := List.map_eq_append_iff.mp shape
    obtain ⟨pn,rn,separate⟩ := List.nodup_append.mp nd
    let s := pre.toFinset
    have count : s.card=k := by
      rw [List.toFinset_card_of_nodup pn]
      simpa using congrArg List.length ps
    have asType (i) (hi:i∈s) : canon (counts L (R i))=canon t := by
      have entry := List.mem_map_of_mem (f:=fun j=>canon (counts L (R j))) (List.mem_toFinset.mp hi)
      rw [ps] at entry
      exact (List.mem_replicate.mp entry).2
    obtain ⟨step,tailOk⟩ := Bool.and_eq_true_iff.mp ok
    have permittedNow : permitted L (counts L old) t s.card=true := by simpa only [count] using step
    have len : t.length=L := (of_decide_eq_true permittedNow).1
    obtain ⟨h,away,apart,layers⟩ := place s old t asType permittedNow
    let newOcc := old ∪ s.biUnion (fun i=>shift (R i) (h i))
    have grow : counts L newOcc=advance (counts L old) t k := by
      simpa only [count] using counts_grow L old s _ t len away apart layers
    have later := ih rest newOcc rn rs (by rwa [grow])
    rw [List.toFinset_append]
    exact glue R s rest.toFinset old h
      (disjoint_left.mpr (fun _ hs ht=>separate _ (List.mem_toFinset.mp hs) _ (List.mem_toFinset.mp ht) rfl))
      away apart later

theorem execute_with (L : ℕ) (R : K→Finset K) (place : Batches L R)
    (ids : List K) (nd : ids.Nodup) (moves : List Move)
    (shapes : (inventory moves).Perm (ids.map (fun i=>canon (counts L (R i)))))
    (ok : run L (List.replicate L 0) moves=true) : ToroidalLinkedPairs.joint R ids.toFinset := by
  classical
  let tag := fun i=>canon (counts L (R i))
  have lift : Relation.Comp (fun ts labels=>ts=labels.map tag) List.Perm (inventory moves) ids := by
    rw [List.eq_map_comp_perm]
    exact shapes
  obtain ⟨order,eq,perm⟩ := lift
  have empty : counts L ∅=List.replicate L 0 := by simp [counts,layer]
  obtain ⟨h,_,apart⟩ := execute_from L R place moves order ∅ (perm.nodup_iff.mpr nd) eq.symm (by rwa [empty])
  rw [←List.toFinset_eq_of_perm _ _ perm]
  exact ⟨h,apart⟩

end ToroidalSide48Layers

namespace ToroidalSide48Layers
open Finset ToroidalThreeHorizontal

/-- Translate a filter through a bijective rotation using its residue formula. -/
theorem layer_card (L : ℕ) (A : Finset K) (h : K) (r q : ℕ)
    (formula : ∀x:K,(x+h).val%L=r ↔ x.val%L=q) :
    (layer L (shift A h) r).card=(layer L A q).card := by
  have eq : layer L (shift A h) r=shift (layer L A q) h := by
    ext z
    constructor
    · intro hz
      obtain ⟨hz,pr⟩:=mem_filter.mp hz
      obtain ⟨x,hx,e⟩:=mem_map.mp hz
      change x+h=z at e
      exact mem_map.mpr ⟨x,mem_filter.mpr ⟨hx,(formula x).mp (e.symm ▸ pr)⟩,e⟩
    · intro hz
      obtain ⟨x,hx,e⟩:=mem_map.mp hz
      change x+h=z at e
      exact mem_filter.mpr ⟨mem_map.mpr ⟨x,(mem_filter.mp hx).1,e⟩,e ▸ (formula x).mpr (mem_filter.mp hx).2⟩
  rw [eq]; exact card_map _

private theorem negative_coords (L : ℕ) (good : L=2 ∨ L=3) :
    ∀q r:Fin L, ∀x:K,(x+ -(Fin.ofNat 48 q.val)).val%L=r.val ↔ x.val%L=(r.val+q.val)%L := by
  rcases good with rfl|rfl <;> decide +kernel

theorem counts_rotate (L : ℕ) (good : L=2 ∨ L=3) (A : Finset K) (q : Fin L) :
    counts L (shift A (-(Fin.ofNat 48 q.val)))=(counts L A).rotate q.val := by
  apply List.ext_getElem
  · simp [counts]
  · intro i hi hj
    have lo : i < L := by simpa [counts] using hi
    rw [List.getElem_rotate]
    simpa [counts] using layer_card L A (-(Fin.ofNat 48 q.val)) i ((i+q.val)%L)
      (negative_coords L good q ⟨i,lo⟩)

private theorem canon_rotation (v : List ℕ) (len : 1 < v.length) : v.IsRotated (canon v) := by
  have rotate (k : ℕ) : v.rotateLeft k=v.rotate k := by
    simp only [List.rotateLeft,if_neg (not_le.mpr len),List.rotate_eq_drop_append_take_mod]
  have go (l : List ℕ) (b : List ℕ) (hb:v.IsRotated b) :
      v.IsRotated (l.foldl (fun best k=>min best (v.rotateLeft k)) b) := by
    induction l generalizing b with
    | nil => exact hb
    | cons k ks ih =>
      apply ih
      change v.IsRotated (min b (v.rotateLeft k))
      rcases min_choice b (v.rotateLeft k) with e|e
      · rwa [e]
      · rw [e,rotate]; exact ⟨k,rfl⟩
  exact go _ _ (.refl _)

/-- Matching canonical vectors determines an actual row rotation. -/
theorem orient_to (L : ℕ) (good : L=2 ∨ L=3) (A : Finset K) (t : List ℕ)
    (len : t.length=L) (eq : canon (counts L A)=canon t) :
    ∃h:K,counts L (shift A h)=t := by
  have high : 1 < L := by omega
  have length : (counts L A).length=L := by simp [counts]
  have a := canon_rotation (counts L A) (by omega)
  have b := canon_rotation t (by omega)
  rw [eq] at a
  obtain ⟨k,rot⟩ := a.trans b.symm
  let q : Fin L := ⟨k%L,Nat.mod_lt _ (by omega)⟩
  refine ⟨_,(counts_rotate L good A q).trans ?_⟩
  change (counts L A).rotate (k%L)=t
  have e := List.rotate_mod (counts L A) k
  rw [length] at e
  exact e.trans rot

def movesIn (L : ℕ) : Finset K := univ.filter (fun z=>z.val%L=0)
theorem moves_count (L : ℕ) (good : L=2 ∨ L=3) : (movesIn L).card=48/L := by
  rcases good with rfl|rfl <;> decide +kernel

private theorem fixed_coords (L : ℕ) (good : L=2 ∨ L=3) :
    ∀z x:K,z.val%L=0 → (x+z).val%L=x.val%L := by
  rcases good with rfl|rfl <;> decide +kernel

theorem counts_fixed (L : ℕ) (good : L=2 ∨ L=3) (A : Finset K) (z : K) (fix:z∈movesIn L) :
    counts L (shift A z)=counts L A := by
  unfold counts
  apply List.map_congr_left
  intro r _
  exact layer_card L A z r r (fun x=>by rw [fixed_coords L good z x (mem_filter.mp fix).2])

end ToroidalSide48Layers

namespace ToroidalSide48Layers
open Finset ToroidalThreeHorizontal ToroidalSide35Difference ToroidalLinkedPairs

def Realized {I : Type*} (L : ℕ) (R : I→Finset K) (s : Finset I) (occupied : Finset K) (t : List ℕ) :=
  ∃h : I→K, (∀i∈s,Disjoint occupied (shift (R i) (h i))) ∧
    (∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
    ∀i∈s,counts L (shift (R i) (h i))=t

private def conflict (L : ℕ) (A B : Finset K) :=
  (Finset.range L).biUnion (fun r=>diff (layer L A r) (layer L B r))

private theorem conflict_count (L : ℕ) (good : L=2 ∨ L=3) (A B : Finset K) :
    (conflict L A B).card ≤ dot (counts L B) (counts L A) := by
  have lim : (conflict L A B).card ≤ ∑r∈range L, (layer L B r).card*(layer L A r).card := by
    exact card_biUnion_le.trans (sum_le_sum (fun r _=>by simpa only [Nat.mul_comm] using diff_le (layer L A r) (layer L B r)))
  apply lim.trans_eq
  rcases good with rfl|rfl <;>
    simp [Finset.sum_range_succ,dot,counts,List.range_succ,List.zipWith,Nat.add_assoc]

private theorem equal_res (L : ℕ) (good : L=2 ∨ L=3) :
    ∀a b : K,(a-b).val%L=0 → a.val%L=b.val%L := by rcases good with rfl|rfl <;> decide +kernel

private theorem clear (L : ℕ) (good : L=2 ∨ L=3) (A B : Finset K) (z : K)
    (hz:z∈movesIn L) (free:z∉conflict L A B) : Disjoint A (shift B z) := by
  apply disjoint_left.mpr
  intro a ha hit
  obtain ⟨b,hb,ab⟩:=mem_map.mp hit
  change b+z=a at ab
  have ze : a-b=z := by rw [←ab]; abel
  have eq:=equal_res L good a b (ze.symm ▸ (mem_filter.mp hz).2)
  apply free
  refine mem_biUnion.mpr ⟨a.val%L,mem_range.mpr (Nat.mod_lt _ (by omega)),member.mpr
    ⟨a,mem_filter.mpr ⟨ha,rfl⟩,b,mem_filter.mpr ⟨hb,eq.symm⟩,ze⟩⟩

theorem clear_zero (L : ℕ) (good : L=2 ∨ L=3) (old A : Finset K) (z : K)
    (hz:z∈movesIn L) (none : dot (counts L A) (counts L old)=0) :
    Disjoint old (shift A z) := by
  have cnt := conflict_count L good old A
  have nil : conflict L old A=∅ := card_eq_zero.mp (by omega)
  exact clear L good old A z hz (by simp [nil])

/-- Sequential placement of rows with an identical oriented count vector. -/
theorem greedy {I : Type*} [DecidableEq I] (L : ℕ) (good : L=2 ∨ L=3)
    (R : I→Finset K) (s : Finset I) (occupied : Finset K) (t : List ℕ)
    (shape : ∀i∈s,counts L (R i)=t)
    (ok : dot t (counts L occupied)+(s.card-1)*dot t t<48/L) :
    Realized L R s occupied t := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _=>0,by simp⟩
  | @insert i s fresh ih =>
    have card := card_insert_of_notMem fresh
    have ci:=shape i (mem_insert_self ..)
    have each (j) (hj:j∈s):=shape j (mem_insert_of_mem hj)
    rw [card,Nat.add_sub_cancel] at ok
    have smaller := Nat.mul_le_mul_right (dot t t) (Nat.sub_le s.card 1)
    obtain ⟨h,away,pairs,sizes⟩ := ih each (by omega)
    let bad := conflict L occupied (R i) ∪ s.biUnion (fun j=>conflict L (shift (R j) (h j)) (R i))
    have old := conflict_count L good occupied (R i)
    rw [ci] at old
    have tail : (s.biUnion (fun j=>conflict L (shift (R j) (h j)) (R i))).card ≤ s.card*dot t t := by
      have cap (j) (hj:j∈s) := conflict_count L good (shift (R j) (h j)) (R i)
      refine card_biUnion_le.trans ?_
      calc (∑j∈s,(conflict L (shift (R j) (h j)) (R i)).card)≤∑_j∈s,dot t t := by
             exact sum_le_sum (fun j hj=>by simpa only [ci,sizes j hj] using cap j hj)
           _=_ := by simp
    have all : bad.card < (movesIn L).card := (card_union_le _ _).trans_lt (by rw [moves_count L good]; omega)
    obtain ⟨z,hz,free⟩ := exists_mem_notMem_of_card_lt_card all
    have freeOld := clear L good occupied (R i) z hz (fun h=>free (mem_union_left _ h))
    have last (j) (hj:j∈s) := clear L good (shift (R j) (h j)) (R i) z hz
      (fun q=>free (mem_union_right _ (mem_biUnion.mpr ⟨j,hj,q⟩)))
    let g:=Function.update h i z
    have gi : g i=z := by simp [g]
    have gj (j) (hj:j∈s) : g j=h j := Function.update_of_ne (fun (e:j=i)=>fresh (e ▸ hj)) ..
    refine ⟨g,?_,?_,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · simpa only [gi] using freeOld
      · simpa only [gj _ ha] using away a ha
    · intro a ha b hb ne
      rcases mem_insert.mp ha with ei|oa
      · subst a
        have ob := (mem_insert.mp hb).resolve_left ne.symm
        simpa only [gi,gj _ ob] using (last _ ob).symm
      · rcases mem_insert.mp hb with ej|ob
        · subst b
          simpa only [gi,gj _ oa] using last _ oa
        · simpa only [gj _ oa,gj _ ob] using pairs a oa b ob ne
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · rw [gi,counts_fixed L good _ z hz,ci]
      · simpa only [gj _ ha] using sizes a ha

end ToroidalSide48Layers

namespace ToroidalSide48Pairs
open ToroidalLinkedPairs Finset

/-- On a 16-cycle one linked block suffices for five pair rows in an empty layer. -/
theorem five (R : Fin 16 → Finset (Fin 16)) (s : Finset (Fin 16)) (size : s.card=5)
    (pair : ∀i∈s,(R i).card=2) : joint R s := by
  apply cyclic_inventory R s pair 1 2 2
  all_goals omega
end ToroidalSide48Pairs

namespace ToroidalSide48Pairs
open Finset ToroidalLinkedPairs

/-- Transfer the five-pair packing theorem to any set of at most five labels. -/
theorem five_indexed {I : Type*} [DecidableEq I] (R : I→Finset (Fin 16)) (s : Finset I)
    (few : s.card ≤ 5) (pairs : ∀i∈s,(R i).card=2) : joint R s := by
  classical
  let T : Finset (Fin 16) := univ.filter (fun i=>i.val<5)
  have fiveRows : T.card=5 := by decide +kernel
  obtain ⟨f,sub⟩ := Function.Embedding.exists_of_card_le_finset (α:=s) (s:=T)
    (by simpa only [Fintype.card_coe,fiveRows] using few)
  let P : Fin 16→Finset (Fin 16) := Function.extend f (fun i:s=>R i.val) (fun _=>{0,1})
  have take (i : s) : P (f i)=R i.val := f.injective.extend_apply .. 
  have card (j : Fin 16) : (P j).card=2 := by
    by_cases used : ∃i:s,f i=j
    · obtain ⟨i,rfl⟩:=used
      rw [take]; exact pairs i.val i.property
    · simp [P,used]
  obtain ⟨h,ok⟩ := five P T fiveRows (fun j _=>card j)
  let g (i : I) := if hi:i∈s then h (f ⟨i,hi⟩) else 0
  refine ⟨g,fun i hi j hj ne=>?_⟩
  let a:s:=⟨i,hi⟩
  let b:s:=⟨j,hj⟩
  have res:=ok (f a) (sub ⟨a,rfl⟩) (f b) (sub ⟨b,rfl⟩)
    (fun eq=>ne (congrArg Subtype.val (f.injective eq)))
  simpa [g,hi,hj,take,a,b] using res
end ToroidalSide48Pairs

namespace ToroidalSide48Cross
open Finset
abbrev G := Fin 16
variable {I : Type*} [DecidableEq I]

/-- The two coordinates are starts in the left layer and ends in the right layer. -/
def Valid (s : Finset I) (d x : I→G) := (s : Set I).InjOn x ∧ (s : Set I).InjOn (fun i=>x i+d i)

private def forbidden (s : Finset I) (d x : I→G) (c : G) :=
  s.image x ∪ s.image (fun i=>x i+d i-c)

omit [DecidableEq I] in
private theorem cost (s : Finset I) (d x : I→G) (c : G) : (forbidden s d x c).card ≤ 2*s.card := by
  have h := (card_union_le (s.image x) (s.image (fun i=>x i+d i-c))).trans (Nat.add_le_add card_image_le card_image_le)
  simpa [forbidden,two_mul] using h

private theorem put (s : Finset I) (d x : I→G) (i : I) (ok : Valid s d x) (u : G)
    (free : u∉forbidden s d x (d i)) : Valid (insert i s) d (Function.update x i u) := by
  classical
  let y := Function.update x i u
  have prev (j : I) (ne : j≠i) : y j=x j := Function.update_of_ne ne ..
  have first (j) (hj:j∈s) : u≠x j := fun e=>free (mem_union_left _ (mem_image.mpr ⟨j,hj,e.symm⟩))
  have second (j) (hj:j∈s) : u+d i≠x j+d j := fun e=>free (mem_union_right _
    (mem_image.mpr ⟨j,hj,(eq_sub_of_add_eq e).symm⟩))
  have atI : y i=u := by simp [y]
  constructor
  · intro a ha b hb eq
    change y a=y b at eq
    by_cases ea:a=i <;> by_cases eb:b=i
    · exact ea.trans eb.symm
    · rw [ea,atI,prev b eb] at eq
      exact (first b ((mem_insert.mp hb).resolve_left eb) eq).elim
    · rw [eb,atI,prev a ea] at eq
      exact (first a ((mem_insert.mp ha).resolve_left ea) eq.symm).elim
    · exact ok.1 ((mem_insert.mp ha).resolve_left ea) ((mem_insert.mp hb).resolve_left eb)
        (by rwa [prev a ea,prev b eb] at eq)
  · intro a ha b hb eq
    change y a+d a=y b+d b at eq
    by_cases ea:a=i <;> by_cases eb:b=i
    · exact ea.trans eb.symm
    · rw [ea,atI,prev b eb] at eq
      exact (second b ((mem_insert.mp hb).resolve_left eb) eq).elim
    · rw [eb,atI,prev a ea] at eq
      exact (second a ((mem_insert.mp ha).resolve_left ea) eq.symm).elim
    · exact ok.2 ((mem_insert.mp ha).resolve_left ea) ((mem_insert.mp hb).resolve_left eb)
        (by rwa [prev a ea,prev b eb] at eq)

private theorem extend (d x : I→G) (s t : Finset I) (sub:s⊆t) (small:t.card ≤ 8) (ok:Valid s d x) :
    ∃y:I→G, Valid t d y ∧ ∀i∈s,y i=x i := by
  classical
  induction t using Finset.strongInductionOn
  rename_i t ih
  ·
    by_cases eq : s=t
    · exact ⟨x,eq ▸ ok,fun _ _=>rfl⟩
    obtain ⟨i,hi,notIn⟩ := exists_mem_notMem_of_card_lt_card (card_lt_card (ssubset_of_subset_of_ne sub eq))
    let p:=t.erase i
    have inc : s⊆p := fun j hj=> mem_erase.mpr ⟨fun e=>notIn (e ▸ hj),sub hj⟩
    have less : p⊂t := erase_ssubset hi
    have size : p.card < t.card := card_lt_card less
    obtain ⟨y,valid,keep⟩ := ih p less inc (by omega)
    obtain ⟨u,_,free⟩ := exists_mem_notMem_of_card_lt_card
      (show (forbidden p d y (d i)).card < (univ : Finset G).card by
        have bound:=cost p d y (d i)
        simp only [card_univ,Fintype.card_fin]; omega)
    have v:=put p d y i valid u free
    rw [show insert i p=t from insert_erase hi] at v
    refine ⟨_,v,fun j hj=>?_⟩
    rw [Function.update_of_ne (show j≠i from fun e=>notIn (e ▸ hj)),keep j hj]

/-- Two initial edges can always create one repeated forbidden start for
a reserved difference c. There are only 16³ triples of differences. -/
private theorem seed : ∀a b c:G,∃v:G,v≠0 ∧ v+b≠a ∧
    (c=a ∨ c=v+b ∨ v+c=a ∨ v+c=v+b) := by decide +kernel

/-- Nine arbitrary prescribed differences between two empty 16-cycles. -/
theorem nine (s : Finset I) (d : I→G) (few : s.card ≤ 9) : ∃x:I→G,Valid s d x := by
  classical
  by_cases small : s.card ≤ 8
  · obtain ⟨x,ok,_⟩ := extend d (fun _=>0) ∅ s (empty_subset _) small (by simp [Valid])
    exact ⟨x,ok⟩
  have size : s.card=9 := by omega
  obtain ⟨c,hc⟩ := card_pos.mp (by omega : 0 < s.card)
  let t:=s.erase c
  have ct : t.card=8 := by simp [t,card_erase_of_mem hc,size]
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < t.card)
  obtain ⟨b,hb'⟩ := card_pos.mp (by rw [card_erase_of_mem ha,ct]; decide : 0<(t.erase a).card)
  obtain ⟨ba,hb⟩ := mem_erase.mp hb'
  obtain ⟨v,nz,other,linked⟩ := seed (d a) (d b) (d c)
  let head:Finset I:={a,b}
  let x (j : I) := if j=b then v else 0
  have xa : x a=0 := by simp [x,ba.symm]
  have xb : x b=v := by simp [x]
  have val : Valid head d x := by
    have ne : x a≠x b := by rw [xa,xb]; exact nz.symm
    have ne' : x a+d a≠x b+d b := by rw [xa,xb,zero_add]; exact other.symm
    constructor <;> intro i hi j hj eq <;>
      simp only [head,mem_coe,mem_insert,mem_singleton] at hi hj <;>
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> grind
  obtain ⟨y,valid,keep⟩ := extend d x head t (insert_subset ha (singleton_subset_iff.mpr hb)) ct.le val
  have ya : y a=0 := (keep a (by simp [head])).trans xa
  have yb : y b=v := (keep b (by simp [head])).trans xb
  have link : ∃i∈t,∃j∈t,y i+d c=y j+d j := by
    rcases linked with e|e|e|e
    · exact ⟨a,ha,a,ha,by rw [e]⟩
    · exact ⟨a,ha,b,hb,by simpa [ya,yb] using e⟩
    · exact ⟨b,hb,a,ha,by simpa [ya,yb] using e⟩
    · exact ⟨b,hb,b,hb,by simpa [yb] using e⟩
  obtain ⟨i,hi,j,hj,e⟩ := link
  let left:=t.image y
  let right:=t.image (fun j=>y j+d j-d c)
  have common : y i∈left∩right := mem_inter.mpr ⟨mem_image_of_mem _ hi,mem_image.mpr ⟨j,hj,(eq_sub_of_add_eq e).symm⟩⟩
  have pos := card_pos.mpr ⟨_,common⟩
  have sum := card_union_add_card_inter left right
  have l : left.card ≤ 8 := card_image_le.trans ct.le
  have r : right.card ≤ 8 := card_image_le.trans ct.le
  obtain ⟨u,_,free⟩ := exists_mem_notMem_of_card_lt_card
    (show (left∪right).card<(univ:Finset G).card by simp only [card_univ,Fintype.card_fin]; omega)
  have result := put t d y c valid u free
  exact ⟨_,(insert_erase hc) ▸ result⟩

end ToroidalSide48Cross

namespace ToroidalSide48Layers
open Finset ToroidalThreeHorizontal ToroidalLinkedPairs

private def residue (x : K) : Fin 3 := ⟨x.val%3,Nat.mod_lt _ (by decide)⟩
private def field (x : K) : Fin 16 := Fin.ofNat 16 x.val
private def lift (u : Fin 16) : K := Fin.ofNat 48 (33*u.val)

private theorem coordinates : ∀x:K,∀u:Fin 16, residue (x+lift u)=residue x ∧ field (x+lift u)=field x+u := by decide +kernel
private theorem inject : ∀x y:K,residue x=residue y → field x=field y → x=y := by decide +kernel
private theorem lift_allowed : ∀u:Fin 16,lift u∈movesIn 3 := by decide +kernel

private theorem three_counts (A : Finset K) : (counts 3 A).sum=A.card := by
  have h : (∑r:Fin 3,(layer 3 A r.val).card)=A.card := by
    have all := sum_card_fiberwise_eq_card_filter (s:=A) (t:=(univ:Finset (Fin 3))) (g:=residue)
    simpa [layer,Fin.ext_iff,residue] using all
  rw [Fin.sum_univ_three] at h
  simpa [counts,List.range_succ,Nat.add_assoc] using h

private theorem sizeAt (A : Finset K) (r : Fin 3) : (counts 3 A)[r.val]?=some (layer 3 A r.val).card := by
  simp [counts,r.isLt]

/-- In triples of empty layers only the within-layer coordinate of each rotated mark
needs comparison. A single lift acts by that same offset in every layer. -/
private theorem lift_moves {I : Type*} [DecidableEq I] (R : I→Finset K) (s : Finset I)
    (old : Finset K) (t : List ℕ) (sh : ∀i∈s,counts 3 (R i)=t)
    (none : dot t (counts 3 old)=0) (u : I→Fin 16)
    (apart : ∀i∈s,∀j∈s,i≠j → ∀a∈R i,∀b∈R j,residue a=residue b → field a+u i≠field b+u j) :
    Realized 3 R s old t := by
  let h (i : I) := lift (u i)
  have inW (i) : h i∈movesIn 3 := lift_allowed _
  refine ⟨h,fun i hi=>clear_zero 3 (Or.inr rfl) old (R i) (h i) (inW i) (sh i hi ▸ none),?_,?_⟩
  · intro i hi j hj ne
    apply disjoint_left.mpr
    intro z ai bj
    obtain ⟨a,ha,ea⟩:=mem_map.mp ai
    obtain ⟨b,hb,eb⟩:=mem_map.mp bj
    change a+lift (u i)=z at ea
    change b+lift (u j)=z at eb
    have e:=ea.trans eb.symm
    have same := congrArg residue e
    have coord := congrArg field e
    rw [(coordinates ..).1,(coordinates ..).1] at same
    rw [(coordinates ..).2,(coordinates ..).2] at coord
    exact apart i hi j hj ne a ha b hb same coord
  · exact fun i hi=>(counts_fixed 3 (Or.inr rfl) _ _ (inW i)).trans (sh i hi)

theorem internal {I : Type*} [DecidableEq I] (R : I→Finset K) (s : Finset I)
    (old : Finset K) (t : List ℕ) (sh : ∀i∈s,counts 3 (R i)=t)
    (none : dot t (counts 3 old)=0) (shape : t.Perm [2,0,0]) (few:s.card ≤ 5) :
    Realized 3 R s old t := by
  classical
  have len := shape.length_eq
  have total := shape.sum_eq
  simp at len total
  obtain ⟨r,hr,two⟩ := List.mem_iff_getElem.mp (shape.mem_iff.mpr (by simp : 2∈[2,0,0]))
  let n : Fin 3 := ⟨r,by omega⟩
  have full (i) (hi:i∈s) : layer 3 (R i) r=R i := by
    have pos := sizeAt (R i) n
    rw [sh i hi] at pos
    have atR : (layer 3 (R i) r).card=2 := Option.some.inj (pos.symm.trans ((List.getElem?_eq_getElem hr).trans (congrArg some two)))
    have all := three_counts (R i)
    rw [sh i hi,total] at all
    exact eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  let A (i:I):=(R i).image field
  have card (i) (hi:i∈s) : (A i).card=2 := by
    have hm : Set.InjOn field (R i : Set K) := by
      intro x hx y hy eq
      have same (z) (hz:z∈R i) : (residue z).val=r := by
        have m : z∈layer 3 (R i) r := (full i hi).symm ▸ hz
        exact (mem_filter.mp m).2
      exact inject x y (Fin.ext ((same x hx).trans (same y hy).symm)) eq
    have e:=three_counts (R i)
    rw [sh i hi,total] at e
    exact (card_image_of_injOn hm).trans e.symm
  obtain ⟨u,sep⟩:=ToroidalSide48Pairs.five_indexed A s few card
  refine lift_moves R s old t sh none u (fun i hi j hj ne a ha b hb _ eq=>?_ )
  exact disjoint_left.mp (sep i hi j hj ne)
    (mem_map.mpr ⟨field a,mem_image_of_mem field ha,rfl⟩)
    (mem_map.mpr ⟨field b,mem_image_of_mem field hb,eq.symm⟩)

private theorem two_colors (t : List ℕ) (perm : t.Perm [1,1,0]) :
    ∃r s:Fin 3,r≠s ∧ t[r.val]?=some 1 ∧ t[s.val]?=some 1 := by
  have members : ([1,1,0] : List ℕ).permutations'.all (fun x=>decide (x=[1,1,0] ∨ x=[1,0,1] ∨ x=[0,1,1]))=true := by decide +kernel
  rcases of_decide_eq_true (List.all_eq_true.mp members t (List.mem_permutations'.mpr perm)) with rfl|rfl|rfl
  · exact ⟨0,1,by decide,by decide,by decide⟩
  · exact ⟨0,2,by decide,by decide,by decide⟩
  · exact ⟨1,2,by decide,by decide,by decide⟩

theorem crossing {I : Type*} [DecidableEq I] (R : I→Finset K) (s : Finset I)
    (old : Finset K) (t : List ℕ) (sh : ∀i∈s,counts 3 (R i)=t)
    (none : dot t (counts 3 old)=0) (shape : t.Perm [1,1,0]) (few:s.card ≤ 9) :
    Realized 3 R s old t := by
  classical
  obtain ⟨r,b,ne,one,two⟩:=two_colors t shape
  have select (i:s) (q:Fin 3) (atQ:t[q.val]?=some 1) : ∃x∈R i.val,residue x=q := by
    have count := sizeAt (R i.val) q
    rw [sh i.val i.property,atQ] at count
    obtain ⟨x,hx⟩:=card_pos.mp (show 0<(layer 3 (R i.val) q.val).card by have eq:=Option.some.inj count; omega)
    exact ⟨x,(mem_filter.mp hx).1,Fin.ext (mem_filter.mp hx).2⟩
  choose x hx rx using fun i:s=>select i r one
  choose y hy ry using fun i:s=>select i b two
  have points (i:s) : R i.val={x i,y i} := by
    have diff:x i≠y i := fun eq=>ne ((rx i).symm.trans ((congrArg residue eq).trans (ry i)))
    have mass:=three_counts (R i.val)
    rw [sh i.val i.property,shape.sum_eq] at mass
    apply Eq.symm
    apply eq_of_subset_of_card_le (insert_subset (hx i) (singleton_subset_iff.mpr (hy i)))
    rw [card_pair diff,←mass]; decide
  let d (i:s):=field (y i)-field (x i)
  obtain ⟨start,ok⟩:=ToroidalSide48Cross.nine (univ : Finset s) d (by simpa using few)
  let u (i:I):=if hi:i∈s then start ⟨i,hi⟩-field (x ⟨i,hi⟩) else 0
  have red (i:s) : field (x i)+u i.val=start i := by
    simp only [u,dif_pos i.property]; abel
  have blue (i:s) : field (y i)+u i.val=start i+d i := by
    simp only [u,dif_pos i.property,d]; abel
  refine lift_moves R s old t sh none u ?_
  intro i hi j hj neq a ha z hz eq same
  let ii:s:=⟨i,hi⟩
  let jj:s:=⟨j,hj⟩
  have aIn : a∈({x ii,y ii}:Finset K) := points ii ▸ ha
  have zIn : z∈({x jj,y jj}:Finset K) := points jj ▸ hz
  have diff:ii≠jj := fun h=>neq (congrArg Subtype.val h)
  rcases mem_insert.mp aIn with ea|ea <;> rcases mem_insert.mp zIn with ez|ez
  · rw [ea,ez] at same
    exact diff (ok.1 (mem_univ ii) (mem_univ jj) ((red ii).symm.trans (same.trans (red jj))))
  · exact ne ((rx ii).symm.trans (((congrArg residue ea).symm.trans eq).trans ((congrArg residue (mem_singleton.mp ez)).trans (ry jj))))
  · exact ne.symm ((ry ii).symm.trans (((congrArg residue (mem_singleton.mp ea)).symm.trans eq).trans ((congrArg residue ez).trans (rx jj))))
  · rw [mem_singleton.mp ea,mem_singleton.mp ez] at same
    exact diff (ok.2 (mem_univ ii) (mem_univ jj) ((blue ii).symm.trans (same.trans (blue jj))))

end ToroidalSide48Layers

namespace ToroidalSide48Layers
open Finset ToroidalThreeHorizontal

/-- Add the next oriented batch of rows in its two or three residue layers. -/
theorem batch {I : Type*} [DecidableEq I] (L : ℕ) (good : L=2 ∨ L=3)
    (R : I→Finset K) (s : Finset I) (old : Finset K) (t : List ℕ)
    (shape : ∀i∈s,counts L (R i)=t)
    (ok : permitted L (counts L old) t s.card=true) : Realized L R s old t := by
  obtain ⟨_,_,ord|⟨rfl,empty,⟨same,small⟩|⟨span,small⟩⟩⟩ := of_decide_eq_true ok
  · exact greedy L good R s old t shape ord
  · exact internal R s old t shape empty same small
  · exact crossing R s old t shape empty span small

end ToroidalSide48Layers

namespace ToroidalSide48Layers
open Finset ToroidalThreeHorizontal ToroidalLinkedPairs

/-- Choose the requested orientation of each row before placing the batch. -/
private theorem aligned_batch (L : ℕ) (good : L=2 ∨ L=3) (R : K→Finset K) : Batches L R := by
  classical
  intro s old t same ok
  have len : t.length=L := (of_decide_eq_true ok).1
  let first (i : K) := if hi:i∈s then (orient_to L good (R i) t len (same i hi)).choose else 0
  let A := fun i=>shift (R i) (first i)
  have oriented (i) (hi:i∈s) : counts L (A i)=t := by
    simpa only [A,first,dif_pos hi] using (orient_to L good (R i) t len (same i hi)).choose_spec
  obtain ⟨h,away,separate,shape⟩ := batch L good A s old t oriented ok
  let z := fun i=>first i+h i
  have eq (i) : shift (R i) (z i)=shift (A i) (h i) := (shift_twice (R i) (first i) (h i)).symm
  exact ⟨z,fun i hi=>(eq i).symm ▸ away i hi,
    fun i hi j hj ne=>by rw [eq i,eq j]; exact separate i hi j hj ne,
    fun i hi=>by rw [eq i]; exact shape i hi⟩

/-- A certified schedule gives simultaneous disjoint physical row shifts. -/
theorem execute (L : ℕ) (good : L=2 ∨ L=3) (R : K→Finset K)
    (ids : List K) (nd : ids.Nodup) (moves : List Move)
    (shapes : (inventory moves).Perm (ids.map (fun i=>canon (counts L (R i)))))
    (ok : run L (List.replicate L 0) moves=true) : joint R ids.toFinset :=
  execute_with L R (aligned_batch L good R) ids nd moves shapes ok

end ToroidalSide48Layers

namespace ToroidalSide48Layers

/-- All ordered vectors of a prescribed length and mass. -/
def compositions : ℕ → ℕ → List (List ℕ)
  | 0,s => if s=0 then [[]] else []
  | d+1,s => (List.range (s+1)).flatMap fun a=>(compositions d (s-a)).map (a::·)

private theorem contains (v : List ℕ) : v∈compositions v.length v.sum := by
  induction v with
  | nil => decide
  | cons a l ih =>
    simp only [List.length_cons,List.sum_cons,compositions,List.mem_flatMap]
    refine ⟨a,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨l,?_,rfl⟩⟩
    simpa using ih

def norm (vs : List (List ℕ)) := vs.insertionSort (fun a b=>a ≤ b)

def distributions (L : ℕ) : List ℕ → List (List (List ℕ))
  | [] => [[]]
  | k::ks =>
    let types := ((compositions L k).map canon).dedup
    (types.flatMap (fun t=>(distributions L ks).map (fun s=>norm (t::s)))).dedup

private theorem cover (L : ℕ) (raw : List (List ℕ)) (dim : ∀v∈raw,v.length=L) :
    ∃s∈distributions L (raw.map List.sum),s.Perm (raw.map canon) := by
  induction raw with
  | nil => exact ⟨[],by simp [distributions],.nil⟩
  | cons v l ih =>
    obtain ⟨s,hs,perm⟩ := ih (fun u hu=>dim u (List.mem_cons_of_mem _ hu))
    have len := dim v (List.mem_cons_self ..)
    have mem := contains v
    rw [len] at mem
    refine ⟨norm (canon v::s),?_,(List.perm_insertionSort _ _).trans (perm.cons _)⟩
    exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨canon v,List.mem_dedup.mpr
      (List.mem_map.mpr ⟨v,mem,rfl⟩),List.mem_map.mpr ⟨s,hs,rfl⟩⟩)

def key (vs : List (List ℕ)) :=
  (vs.map (fun v=>(v.foldl (fun n a=>6*n+a) 1+11)^4)).sum

def check (L : ℕ) (witness : List (List ℕ)→List Move) (vs : List (List ℕ)) :=
  let ms := witness vs
  decide (norm (inventory ms)=vs) && run L (List.replicate L 0) ms

theorem of_test (L : ℕ) (sizes : List ℕ) (witness : List (List ℕ)→List Move)
    (tested : (distributions L sizes).all (check L witness)=true)
    (raw : List (List ℕ)) (dim : ∀v∈raw,v.length=L) (sameSizes : raw.map List.sum=sizes) :
    ∃ms : List Move,(inventory ms).Perm (raw.map canon) ∧ run L (List.replicate L 0) ms=true := by
  obtain ⟨s,mem,perm⟩ := cover L raw dim
  obtain ⟨eq,ok⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp tested s (sameSizes ▸ mem))
  have sorted := of_decide_eq_true eq
  rw [← sorted] at perm
  exact ⟨witness s,(List.perm_insertionSort _ _).symm.trans perm,ok⟩

end ToroidalSide48Layers

namespace ToroidalSide48Layers.Template1
open ToroidalSide48Layers
private def block0 : List (ℕ × List Move) := [
  (33146391131,[([0,0,2],5),([0,2,0],5),([4,0,0],1),([3,0,0],1)]),
  (33394552186,[([0,0,2],5),([0,2,0],4),([4,0,0],1),([3,0,0],1),([1,1,0],1)]),
  (33397781756,[([0,0,2],5),([0,2,0],5),([2,0,1],1),([4,0,0],1)]),
  (33401039226,[([0,0,2],5),([0,2,0],5),([3,0,1],1),([3,0,0],1)]),
  (33642713241,[([0,0,2],5),([0,2,0],3),([4,0,0],1),([3,0,0],1),([1,1,0],2)]),
  (33645942811,[([0,0,2],5),([0,2,0],4),([2,0,1],1),([4,0,0],1),([1,1,0],1)]),
  (33649200281,[([0,0,2],5),([0,2,0],4),([3,0,1],1),([3,0,0],1),([1,1,0],1)]),
  (33652429851,[([0,0,2],5),([2,0,0],4),([1,3,0],1),([1,2,0],1),([0,2,0],1)]),
  (33665741131,[([0,0,2],5),([0,2,0],5),([2,1,0],1),([4,0,0],1)]),
  (33672397371,[([0,0,2],5),([0,2,0],3),([2,2,0],1),([3,0,0],1),([2,0,0],2)]),
  (33890874296,[([0,0,2],5),([1,1,0],3),([0,4,0],1),([3,0,0],1),([2,0,0],1),([0,2,0],1)]),
  (33894103866,[([0,0,2],5),([0,2,0],3),([1,0,1],2),([1,2,0],1),([4,0,0],1)]),
  (33897361336,[([0,0,2],5),([0,2,0],3),([3,0,1],1),([1,1,0],2),([3,0,0],1)]),
  (33900590906,[([0,0,2],5),([2,0,0],4),([1,3,0],1),([1,2,0],1),([0,1,1],1)]),
  (33913902186,[([0,0,2],5),([0,2,0],4),([2,1,0],1),([4,0,0],1),([1,1,0],1)]),
  (33920389226,[([0,0,2],5),([0,2,0],4),([3,0,1],1),([2,1,0],1),([2,0,0],1)]),
  (33920558426,[([0,0,2],5),([0,2,0],3),([2,2,0],1),([3,0,0],1),([2,0,0],1),([1,1,0],1)]),
  (33923787996,[([0,0,2],5),([0,2,0],3),([2,2,0],1),([2,0,1],1),([2,0,0],2)]),
  (33961181066,[([0,0,2],5),([0,2,0],5),([3,1,0],1),([3,0,0],1)]),
  (34139035351,[([0,0,2],5),([1,1,0],3),([0,4,0],1),([3,0,0],1),([2,0,0],1),([1,1,0],1)]),
  (34142264921,[([0,0,2],5),([1,1,0],3),([4,0,0],1),([1,2,0],1),([0,2,0],2)]),
  (34145522391,[([0,0,2],5),([1,1,0],3),([1,3,0],1),([3,0,0],1),([0,2,0],1),([2,0,0],1)]),
  (34148751961,[([0,0,2],5),([0,2,0],3),([3,0,1],1),([1,2,0],1),([1,1,0],2)]),
  (34162063241,[([0,0,2],5),([0,2,0],3),([4,0,0],1),([2,1,0],1),([1,1,0],2)]),
  (34168550281,[([0,0,2],5),([0,2,0],4),([3,0,1],1),([2,1,0],1),([1,1,0],1)]),
  (34168719481,[([0,0,2],5),([0,2,0],3),([2,2,0],1),([1,1,0],2),([3,0,0],1)]),
  (34171949051,[([0,0,2],5),([0,2,0],3),([2,2,0],1),([2,0,1],1),([2,0,0],1),([1,1,0],1)]),
  (34191747371,[([0,0,2],5),([0,2,0],3),([2,2,0],1),([2,1,0],1),([2,0,0],2)]),
  (34209342121,[([0,0,2],5),([0,2,0],4),([3,1,0],1),([3,0,0],1),([1,1,0],1)]),
  (34212571691,[([0,0,2],5),([0,2,0],4),([2,0,1],1),([3,1,0],1),([2,0,0],1)]),
  (34387196406,[([0,1,1],5),([0,0,2],2),([0,2,0],2),([4,0,0],1),([3,0,0],1),([2,0,0],1)]),
  (34390425976,[([0,0,2],5),([1,1,0],3),([4,0,0],1),([1,2,0],1),([0,2,0],1),([1,1,0],1)])]
private def block1 : List (ℕ × List Move) := [
  (34393683446,[([0,0,2],5),([1,1,0],3),([1,3,0],1),([3,0,0],1),([0,2,0],1),([1,1,0],1)]),
  (34396913016,[([0,0,2],5),([0,1,1],3),([1,3,0],1),([1,2,0],1),([2,0,0],2)]),
  (34410224296,[([0,0,2],5),([1,1,0],3),([0,4,0],1),([2,1,0],1),([2,0,0],2)]),
  (34416711336,[([0,0,2],5),([0,2,0],3),([3,0,1],1),([2,1,0],1),([1,1,0],2)]),
  (34416880536,[([0,0,2],5),([1,1,0],3),([2,2,0],1),([0,2,0],2),([3,0,0],1)]),
  (34420110106,[([0,0,2],5),([0,2,0],3),([2,2,0],1),([2,0,1],1),([1,1,0],2)]),
  (34439908426,[([0,0,2],5),([0,2,0],3),([2,2,0],1),([2,1,0],1),([2,0,0],1),([1,1,0],1)]),
  (34457503176,[([0,0,2],5),([0,2,0],3),([1,1,0],2),([3,1,0],1),([3,0,0],1)]),
  (34460732746,[([0,0,2],5),([0,2,0],4),([2,0,1],1),([3,1,0],1),([1,1,0],1)]),
  (34480531066,[([0,0,2],5),([0,2,0],4),([3,1,0],1),([2,1,0],1),([2,0,0],1)]),
  (34635357461,[([0,1,1],5),([0,0,2],2),([0,2,0],2),([4,0,0],1),([1,0,1],1),([3,0,0],1)]),
  (34638587031,[([0,1,1],5),([0,0,2],2),([0,2,0],2),([2,0,1],1),([4,0,0],1),([2,0,0],1)]),
  (34641844501,[([0,1,1],5),([0,0,2],2),([0,2,0],2),([3,0,1],1),([3,0,0],1),([2,0,0],1)]),
  (34645074071,[([0,0,2],5),([0,1,1],3),([1,3,0],1),([1,2,0],1),([2,0,0],1),([1,1,0],1)]),
  (34658385351,[([0,0,2],5),([1,1,0],3),([0,4,0],1),([2,1,0],1),([2,0,0],1),([1,1,0],1)]),
  (34664872391,[([0,0,2],5),([1,1,0],3),([1,3,0],1),([2,1,0],1),([2,0,0],1),([0,2,0],1)]),
  (34665041591,[([0,0,2],5),([1,1,0],3),([2,2,0],1),([0,3,0],1),([2,0,0],1),([1,1,0],1)]),
  (34668271161,[([0,0,2],5),([1,1,0],3),([2,2,0],1),([1,2,0],1),([2,0,0],1),([0,2,0],1)]),
  (34688069481,[([0,0,2],5),([0,2,0],3),([2,2,0],1),([2,1,0],1),([1,1,0],2)]),
  (34705664231,[([0,0,2],5),([1,1,0],3),([3,1,0],1),([0,3,0],1),([2,0,0],1),([0,2,0],1)]),
  (34708893801,[([0,0,2],5),([0,2,0],3),([2,0,1],1),([3,1,0],1),([1,1,0],2)]),
  (34728692121,[([0,0,2],5),([0,2,0],4),([3,1,0],1),([2,1,0],1),([1,0,1],1)]),
  (34883518516,[([0,1,1],7),([4,0,0],1),([3,0,0],1),([0,0,2],1),([0,2,0],1),([2,0,0],1)]),
  (34886748086,[([0,1,1],5),([0,0,2],2),([0,2,0],2),([2,0,1],1),([4,0,0],1),([1,1,0],1)]),
  (34890005556,[([0,1,1],5),([0,0,2],2),([0,2,0],2),([3,0,1],1),([3,0,0],1),([1,1,0],1)]),
  (34893235126,[([0,1,1],5),([0,0,2],2),([3,0,1],1),([1,2,0],1),([2,0,0],2),([0,2,0],1)]),
  (34906546406,[([0,1,1],5),([0,0,2],2),([0,2,0],2),([2,1,0],1),([4,0,0],1),([2,0,0],1)]),
  (34913033446,[([0,0,2],5),([1,1,0],3),([1,3,0],1),([2,1,0],1),([2,0,0],1),([1,1,0],1)]),
  (34913202646,[([0,1,1],5),([0,0,2],2),([2,2,0],1),([3,0,0],1),([2,0,0],2),([0,2,0],1)]),
  (34916432216,[([0,0,2],5),([1,1,0],3),([2,2,0],1),([1,2,0],1),([2,0,0],1),([1,1,0],1)]),
  (34936230536,[([0,0,2],5),([1,1,0],3),([2,2,0],1),([2,1,0],1),([0,2,0],1),([2,0,0],1)]),
  (34953825286,[([0,0,2],5),([1,1,0],3),([3,1,0],1),([0,3,0],1),([2,0,0],1),([1,1,0],1)])]
private def block2 : List (ℕ × List Move) := [
  (34957054856,[([0,0,2],5),([1,1,0],3),([3,1,0],1),([1,2,0],1),([0,2,0],1),([2,0,0],1)]),
  (34976853176,[([0,0,2],5),([0,2,0],3),([3,1,0],1),([2,1,0],1),([1,1,0],2)]),
  (35131679571,[([0,1,1],7),([4,0,0],1),([0,0,2],1),([1,0,1],1),([3,0,0],1),([0,2,0],1)]),
  (35134909141,[([0,1,1],7),([1,2,0],1),([4,0,0],1),([2,0,0],2),([0,0,2],1)]),
  (35138166611,[([0,1,1],7),([2,0,0],1),([0,0,2],1),([3,0,1],1),([3,0,0],1),([0,2,0],1)]),
  (35141396181,[([0,1,1],6),([3,0,1],1),([0,2,0],1),([0,0,2],1),([2,0,1],1),([2,0,0],2)]),
  (35154707461,[([0,1,1],5),([0,0,2],2),([0,2,0],2),([2,1,0],1),([4,0,0],1),([1,0,1],1)]),
  (35161194501,[([0,1,1],5),([0,0,2],2),([0,2,0],2),([3,0,1],1),([2,1,0],1),([2,0,0],1)]),
  (35161363701,[([0,1,1],5),([0,0,2],2),([2,2,0],1),([3,0,0],1),([1,0,1],1),([2,0,0],1),([0,2,0],1)]),
  (35164593271,[([0,1,1],5),([0,0,2],2),([2,2,0],1),([2,0,1],1),([2,0,0],2),([0,2,0],1)]),
  (35184391591,[([0,0,2],5),([1,1,0],3),([2,2,0],1),([2,1,0],1),([0,2,0],1),([1,1,0],1)]),
  (35201986341,[([0,1,1],5),([0,0,2],2),([0,2,0],2),([3,1,0],1),([3,0,0],1),([2,0,0],1)]),
  (35205215911,[([0,0,2],5),([1,1,0],3),([3,1,0],1),([1,2,0],1),([0,2,0],1),([1,1,0],1)]),
  (35225014231,[([0,0,2],5),([0,1,1],3),([0,2,0],2),([3,1,0],1),([2,1,0],1)]),
  (35379840626,[([0,1,1],9),([4,0,0],1),([3,0,0],1),([2,0,0],1)]),
  (35383070196,[([0,1,1],7),([4,0,0],1),([2,0,1],1),([1,0,1],1),([0,2,0],1),([2,0,0],1)]),
  (35386327666,[([0,1,1],7),([3,0,1],1),([3,0,0],1),([1,0,1],1),([0,2,0],1),([2,0,0],1)]),
  (35389557236,[([0,1,1],7),([3,0,1],1),([2,0,1],1),([2,0,0],2),([0,2,0],1)]),
  (35402868516,[([0,1,1],7),([1,0,2],1),([4,0,0],1),([2,0,0],2),([0,2,0],1)]),
  (35409355556,[([0,1,1],6),([3,0,1],1),([2,1,0],1),([2,0,0],2),([0,0,2],1),([0,2,0],1)]),
  (35409524756,[([0,1,1],7),([2,0,2],1),([3,0,0],1),([2,0,0],2),([0,2,0],1)]),
  (35412754326,[([0,1,1],5),([0,0,2],2),([2,2,0],1),([2,0,1],1),([2,0,0],2),([1,1,0],1)]),
  (35432552646,[([0,1,1],5),([0,0,2],2),([2,2,0],1),([0,2,0],1),([2,1,0],1),([2,0,0],2)]),
  (35450147396,[([0,1,1],5),([0,0,2],2),([0,2,0],2),([3,1,0],1),([3,0,0],1),([1,0,1],1)]),
  (35453376966,[([0,1,1],5),([0,0,2],2),([0,2,0],2),([3,1,0],1),([2,0,1],1),([2,0,0],1)]),
  (35473175286,[([0,0,2],5),([0,1,1],3),([3,1,0],1),([2,1,0],1),([1,1,0],1),([0,2,0],1)]),
  (35628001681,[([0,1,1],9),([4,0,0],1),([1,0,1],1),([3,0,0],1)]),
  (35631231251,[([0,1,1],9),([2,0,1],1),([4,0,0],1),([2,0,0],1)]),
  (35634488721,[([0,1,1],9),([3,0,1],1),([3,0,0],1),([2,0,0],1)]),
  (35637718291,[([0,1,1],8),([3,0,1],1),([2,0,1],1),([2,0,0],2)]),
  (35651029571,[([0,1,1],7),([4,0,0],1),([2,1,0],1),([1,1,0],1),([0,0,2],1),([2,0,0],1)]),
  (35657516611,[([0,1,1],7),([3,0,1],1),([0,2,0],1),([2,1,0],1),([2,0,0],2)])]
private def block3 : List (ℕ × List Move) := [
  (35657685811,[([0,1,1],7),([2,0,2],1),([3,0,0],1),([1,0,1],1),([2,0,0],1),([0,2,0],1)]),
  (35660915381,[([0,1,1],7),([2,0,2],1),([2,0,1],1),([2,0,0],2),([0,2,0],1)]),
  (35662391131,[([0,0,2],5),([0,2,0],2),([1,1,1],1),([0,2,0],2),([4,0,0],1),([2,0,0],1)]),
  (35680713701,[([0,1,1],5),([0,0,2],2),([2,2,0],1),([2,1,0],1),([2,0,0],1),([1,1,0],1),([2,0,0],1)]),
  (35692575291,[([0,0,2],5),([0,2,0],2),([2,1,1],1),([2,0,0],3),([0,3,0],1)]),
  (35698308451,[([0,1,1],7),([2,0,0],1),([0,0,2],1),([0,2,0],1),([3,1,0],1),([3,0,0],1)]),
  (35701538021,[([0,1,1],6),([3,1,0],1),([2,0,1],1),([2,0,0],2),([0,0,2],1),([0,2,0],1)]),
  (35721336341,[([0,1,1],5),([0,0,2],2),([3,1,0],1),([2,1,0],1),([2,0,0],2),([0,2,0],1)]),
  (35879392306,[([0,1,1],9),([2,0,1],1),([4,0,0],1),([1,1,0],1)]),
  (35882649776,[([0,1,1],9),([3,0,1],1),([3,0,0],1),([1,1,0],1)]),
  (35885879346,[([0,1,1],8),([3,0,1],1),([2,0,1],1),([2,0,0],1),([1,1,0],1)]),
  (35899190626,[([0,1,1],9),([2,1,0],1),([4,0,0],1),([2,0,0],1)]),
  (35905677666,[([0,1,1],8),([3,0,1],1),([2,1,0],1),([2,0,0],2)]),
  (35905846866,[([0,1,1],7),([2,0,2],1),([1,1,0],2),([3,0,0],1),([2,0,0],1)]),
  (35909076436,[([0,1,1],7),([2,0,2],1),([2,0,1],1),([2,0,0],2),([1,1,0],1)]),
  (35910552186,[([0,0,2],5),([0,2,0],2),([1,1,1],1),([0,2,0],2),([4,0,0],1),([1,1,0],1)]),
  (35917039226,[([0,0,2],5),([0,2,0],2),([1,1,1],1),([0,2,0],2),([3,0,1],1),([2,0,0],1)]),
  (35928874756,[([0,1,1],7),([2,0,2],1),([0,2,0],1),([2,1,0],1),([2,0,0],2)]),
  (35940736346,[([0,0,2],5),([0,2,0],2),([2,1,1],1),([2,0,0],2),([0,3,0],1),([1,1,0],1)]),
  (35943965916,[([0,0,2],5),([0,2,0],2),([2,1,1],1),([0,2,0],2),([2,0,1],1),([2,0,0],1)]),
  (35946469506,[([0,1,1],7),([3,1,0],1),([3,0,0],1),([1,1,0],1),([0,0,2],1),([2,0,0],1)]),
  (35949699076,[([0,1,1],7),([3,1,0],1),([0,0,2],1),([2,0,1],1),([2,0,0],2)]),
  (35969497396,[([0,1,1],6),([3,1,0],1),([0,0,2],1),([0,2,0],1),([2,1,0],1),([2,0,0],2)]),
  (36134040401,[([0,1,1],8),([3,0,1],1),([2,0,1],1),([1,1,0],2)]),
  (36147351681,[([0,1,1],9),([2,1,0],1),([4,0,0],1),([1,0,1],1)]),
  (36153838721,[([0,1,1],9),([3,0,1],1),([2,1,0],1),([2,0,0],1)]),
  (36154007921,[([0,1,1],7),([2,0,2],1),([1,1,0],3),([3,0,0],1)]),
  (36157237491,[([0,1,1],7),([2,0,2],1),([2,0,1],1),([1,1,0],2),([2,0,0],1)]),
  (36158713241,[([0,0,2],5),([1,1,0],2),([1,1,1],1),([0,2,0],3),([4,0,0],1)]),
  (36165200281,[([0,0,2],5),([0,2,0],2),([1,1,1],1),([0,2,0],2),([3,0,1],1),([1,1,0],1)]),
  (36177035811,[([0,1,1],7),([2,0,2],1),([2,1,0],1),([2,0,0],1),([1,1,0],1),([2,0,0],1)]),
  (36188397371,[([0,0,2],5),([0,2,0],2),([1,1,1],1),([2,2,0],1),([2,0,0],3)])]
private def block4 : List (ℕ × List Move) := [
  (36188897401,[([0,0,2],5),([0,2,0],2),([2,1,1],1),([1,1,0],2),([3,0,0],1),([0,2,0],1)]),
  (36192126971,[([0,0,2],5),([0,2,0],2),([2,1,1],1),([0,2,0],2),([2,0,1],1),([1,1,0],1)]),
  (36194630561,[([0,1,1],9),([3,1,0],1),([3,0,0],1),([2,0,0],1)]),
  (36197860131,[([0,1,1],8),([3,1,0],1),([2,0,1],1),([2,0,0],2)]),
  (36211925291,[([0,0,2],5),([0,2,0],2),([2,1,1],1),([0,2,0],2),([2,1,0],1),([2,0,0],1)]),
  (36217658451,[([0,1,1],7),([3,1,0],1),([2,1,0],1),([2,0,0],2),([0,0,2],1)]),
  (36401999776,[([0,1,1],9),([3,0,1],1),([2,1,0],1),([1,0,1],1)]),
  (36405398546,[([0,1,1],7),([2,0,2],1),([2,0,1],1),([1,1,0],3)]),
  (36406874296,[([0,0,2],5),([1,1,0],2),([1,1,1],1),([0,2,0],2),([4,0,0],1),([1,1,0],1)]),
  (36413361336,[([0,0,2],5),([1,1,0],2),([1,1,1],1),([1,3,0],1),([2,0,0],2),([0,2,0],1)]),
  (36425196866,[([0,1,1],7),([2,0,2],1),([1,0,1],2),([2,1,0],1),([2,0,0],1)]),
  (36436558426,[([0,0,2],5),([0,2,0],2),([1,1,1],1),([2,2,0],1),([2,0,0],2),([1,1,0],1)]),
  (36437058456,[([0,0,2],5),([0,2,0],2),([2,1,1],1),([1,1,0],3),([3,0,0],1)]),
  (36440288026,[([0,0,2],5),([0,2,0],2),([2,1,1],1),([1,0,1],2),([1,2,0],1),([2,0,0],1)]),
  (36442791616,[([0,1,1],9),([3,1,0],1),([3,0,0],1),([1,0,1],1)]),
  (36446021186,[([0,1,1],9),([3,1,0],1),([2,0,1],1),([2,0,0],1)]),
  (36460086346,[([0,0,2],5),([0,2,0],2),([2,1,1],1),([0,2,0],2),([2,1,0],1),([1,1,0],1)]),
  (36465819506,[([0,1,1],8),([3,1,0],1),([2,1,0],1),([2,0,0],2)]),
  (36477181066,[([0,0,2],5),([0,2,0],2),([1,1,1],1),([0,2,0],2),([3,1,0],1),([2,0,0],1)]),
  (36655035351,[([0,0,2],5),([1,1,0],2),([1,1,1],1),([0,4,0],1),([1,1,0],2),([2,0,0],1)]),
  (36661522391,[([0,0,2],5),([1,1,0],2),([1,1,1],1),([1,3,0],1),([2,0,0],2),([1,1,0],1)]),
  (36673357921,[([0,1,1],7),([2,0,2],1),([1,0,1],2),([2,1,0],1),([1,1,0],1)]),
  (36684719481,[([0,0,2],5),([1,1,0],2),([1,1,1],1),([2,2,0],1),([0,2,0],2),([2,0,0],1)]),
  (36685219511,[([0,0,2],5),([0,1,1],2),([2,1,1],1),([1,1,0],2),([3,0,0],1),([0,2,0],1)]),
  (36688449081,[([0,0,2],5),([0,2,0],2),([2,1,1],1),([1,0,1],2),([1,2,0],1),([1,1,0],1)]),
  (36694182241,[([0,1,1],9),([3,1,0],1),([2,0,1],1),([1,0,1],1)]),
  (36708247401,[([0,0,2],5),([0,2,0],2),([2,1,1],1),([1,1,0],2),([2,1,0],1),([2,0,0],1)]),
  (36713980561,[([0,1,1],8),([3,1,0],1),([2,1,0],1),([2,0,0],1),([1,0,1],1)]),
  (36725342121,[([0,0,2],5),([0,2,0],2),([1,1,1],1),([0,2,0],2),([3,1,0],1),([1,1,0],1)]),
  (36903196406,[([0,1,1],5),([0,0,2],2),([1,1,1],1),([4,0,0],1),([2,0,0],2),([0,2,0],1)]),
  (36909683446,[([0,0,2],5),([1,1,0],2),([1,1,1],1),([1,3,0],1),([1,1,0],2),([2,0,0],1)]),
  (36932880536,[([0,0,2],5),([1,1,0],2),([1,1,1],1),([2,2,0],1),([0,2,0],2),([1,1,0],1)])]
private def block5 : List (ℕ × List Move) := [
  (36933380566,[([0,1,1],5),([0,0,2],2),([2,1,1],1),([3,0,0],1),([2,0,0],2),([0,2,0],1)]),
  (36936610136,[([0,0,2],5),([0,1,1],2),([2,1,1],1),([1,1,0],2),([1,2,0],1),([2,0,0],1)]),
  (36956408456,[([0,0,2],5),([0,2,0],2),([2,1,1],1),([1,1,0],2),([2,1,0],1),([1,1,0],1)]),
  (36962141616,[([0,1,1],8),([3,1,0],1),([2,1,0],1),([1,0,1],2)]),
  (36973503176,[([0,0,2],5),([1,1,0],2),([1,1,1],1),([3,1,0],1),([0,2,0],2),([2,0,0],1)]),
  (37151357461,[([0,1,1],6),([1,1,1],1),([4,0,0],1),([2,0,0],2),([0,0,2],1),([0,2,0],1)]),
  (37157844501,[([0,1,1],5),([0,0,2],2),([1,1,1],1),([3,0,1],1),([2,0,0],2),([0,2,0],1)]),
  (37181041591,[([0,0,2],5),([1,1,0],2),([1,1,1],1),([2,2,0],1),([1,1,0],2),([0,2,0],1)]),
  (37181541621,[([0,1,1],6),([2,1,1],1),([3,0,0],1),([2,0,0],2),([0,0,2],1),([0,2,0],1)]),
  (37184771191,[([0,1,1],5),([0,0,2],2),([2,1,1],1),([1,2,0],1),([2,0,0],3)]),
  (37204569511,[([0,0,2],5),([0,1,1],2),([2,1,1],1),([1,1,0],2),([2,1,0],1),([0,2,0],1)]),
  (37221664231,[([0,0,2],5),([1,1,0],2),([1,1,1],1),([3,1,0],1),([0,2,0],2),([1,1,0],1)]),
  (37399518516,[([0,1,1],6),([1,1,1],1),([4,0,0],1),([0,0,2],1),([1,0,1],1),([2,0,0],1),([0,2,0],1)]),
  (37406005556,[([0,1,1],6),([1,1,1],1),([0,0,2],1),([3,0,1],1),([2,0,0],2),([0,2,0],1)]),
  (37429202646,[([0,1,1],5),([0,0,2],2),([1,1,1],1),([2,2,0],1),([2,0,0],3)]),
  (37429702676,[([0,1,1],6),([2,1,1],1),([3,0,0],1),([0,0,2],1),([1,0,1],1),([2,0,0],1),([0,2,0],1)]),
  (37432932246,[([0,1,1],6),([2,1,1],1),([0,0,2],1),([2,0,1],1),([2,0,0],2),([0,2,0],1)]),
  (37452730566,[([0,1,1],5),([0,0,2],2),([2,1,1],1),([2,1,0],1),([2,0,0],2),([0,2,0],1)]),
  (37469825286,[([0,0,2],5),([1,1,0],2),([1,1,1],1),([3,1,0],1),([1,1,0],2),([0,2,0],1)]),
  (37647679571,[([0,1,1],6),([1,1,1],1),([1,0,1],2),([4,0,0],1),([0,2,0],1),([2,0,0],1)]),
  (37654166611,[([0,1,1],6),([1,1,1],1),([3,0,1],1),([2,0,0],1),([1,0,1],1),([0,2,0],1),([2,0,0],1)]),
  (37677363701,[([0,1,1],5),([0,0,2],2),([1,1,1],1),([2,2,0],1),([2,0,0],2),([1,1,0],1)]),
  (37677863731,[([0,1,1],6),([2,1,1],1),([1,0,1],2),([3,0,0],1),([0,2,0],1),([2,0,0],1)]),
  (37681093301,[([0,1,1],6),([2,1,1],1),([2,0,1],1),([2,0,0],1),([1,0,1],1),([0,2,0],1),([2,0,0],1)]),
  (37700891621,[([0,1,1],6),([2,1,1],1),([0,0,2],1),([0,2,0],1),([2,1,0],1),([2,0,0],2)]),
  (37717986341,[([0,1,1],5),([0,0,2],2),([1,1,1],1),([3,1,0],1),([2,0,0],2),([0,2,0],1)]),
  (37895840626,[([0,1,1],7),([1,1,1],1),([1,0,1],2),([4,0,0],1),([2,0,0],1)]),
  (37902327666,[([0,1,1],7),([1,1,1],1),([3,0,1],1),([2,0,0],1),([1,1,0],1),([2,0,0],1)]),
  (37925524756,[([0,1,1],5),([0,0,2],2),([1,1,1],1),([2,2,0],1),([1,1,0],2),([2,0,0],1)]),
  (37926024786,[([0,1,1],7),([2,1,1],1),([1,0,1],2),([3,0,0],1),([2,0,0],1)]),
  (37929254356,[([0,1,1],7),([2,1,1],1),([2,0,1],1),([2,0,0],1),([1,1,0],1),([2,0,0],1)]),
  (37949052676,[([0,1,1],6),([2,1,1],1),([2,1,0],1),([2,0,0],1),([1,1,0],1),([0,0,2],1),([2,0,0],1)])]
private def block6 : List (ℕ × List Move) := [
  (37966147396,[([0,1,1],6),([1,1,1],1),([0,0,2],1),([0,2,0],1),([3,1,0],1),([2,0,0],2)]),
  (38144001681,[([0,1,1],7),([1,1,1],1),([1,0,1],2),([4,0,0],1),([1,1,0],1)]),
  (38150488721,[([0,1,1],7),([1,1,1],1),([3,0,1],1),([1,1,0],2),([2,0,0],1)]),
  (38173685811,[([0,1,1],5),([0,0,2],2),([1,1,1],1),([2,2,0],1),([1,1,0],3)]),
  (38174185841,[([0,1,1],7),([2,1,1],1),([1,0,1],3),([3,0,0],1)]),
  (38177415411,[([0,1,1],7),([2,1,1],1),([2,0,1],1),([1,1,0],2),([2,0,0],1)]),
  (38197213731,[([0,1,1],7),([2,1,1],1),([2,1,0],1),([2,0,0],1),([1,0,1],1),([2,0,0],1)]),
  (38208575291,[([0,0,2],5),([1,2,1],1),([1,1,1],1),([2,0,0],3),([0,2,0],2)]),
  (38214308451,[([0,1,1],6),([1,1,1],1),([3,1,0],1),([2,0,0],1),([1,1,0],1),([0,0,2],1),([2,0,0],1)]),
  (38398649776,[([0,1,1],7),([1,1,1],1),([3,0,1],1),([1,1,0],2),([1,0,1],1)]),
  (38421846866,[([0,1,1],5),([2,0,2],1),([1,1,1],1),([1,1,0],4),([2,0,0],1)]),
  (38425576466,[([0,1,1],7),([2,1,1],1),([2,0,1],1),([1,1,0],2),([1,0,1],1)]),
  (38445374786,[([0,1,1],7),([2,1,1],1),([2,1,0],1),([1,0,1],2),([2,0,0],1)]),
  (38456736346,[([0,0,2],5),([1,2,1],1),([1,1,1],1),([2,0,0],3),([0,2,0],1),([1,1,0],1)]),
  (38462469506,[([0,1,1],7),([1,1,1],1),([3,1,0],1),([2,0,0],1),([1,0,1],1),([2,0,0],1)]),
  (38670007921,[([0,1,1],5),([2,0,2],1),([1,1,1],1),([1,1,0],4),([1,0,1],1)]),
  (38693535841,[([0,1,1],7),([2,1,1],1),([2,1,0],1),([1,0,1],2),([1,1,0],1)]),
  (38704897401,[([0,0,2],5),([1,2,1],1),([1,1,1],1),([2,0,0],3),([1,1,0],2)]),
  (38710630561,[([0,1,1],7),([1,1,1],1),([3,1,0],1),([1,0,1],2),([2,0,0],1)]),
  (38953058456,[([0,0,2],5),([1,2,1],1),([1,1,1],1),([1,1,0],3),([2,0,0],2)]),
  (38958791616,[([0,1,1],7),([1,1,1],1),([3,1,0],1),([1,0,1],2),([1,1,0],1)]),
  (39201219511,[([0,0,2],5),([1,2,1],1),([1,1,1],1),([1,1,0],4),([2,0,0],1)]),
  (39449380566,[([0,1,1],5),([2,1,1],1),([1,1,1],1),([2,0,0],3),([0,0,2],1),([0,2,0],1)]),
  (39697541621,[([0,1,1],5),([2,1,1],1),([1,1,1],1),([2,0,0],1),([0,0,2],1),([1,0,1],1),([2,0,0],1),([0,2,0],1)]),
  (39945702676,[([0,1,1],5),([2,1,1],1),([1,1,1],1),([1,0,1],2),([2,0,0],2),([0,2,0],1)]),
  (40193863731,[([0,1,1],5),([2,1,1],1),([1,1,1],1),([1,0,1],3),([2,0,0],1),([0,2,0],1)]),
  (40442024786,[([0,1,1],5),([2,1,1],1),([1,1,1],1),([1,0,1],3),([2,0,0],1),([1,1,0],1)]),
  (40690185841,[([0,1,1],5),([2,1,1],1),([1,1,1],1),([1,0,1],3),([1,1,0],2)])]
private def witness (vs : List (List ℕ)) :=
  let k := key vs
  (if k ≤ 34390425976 then block0 else if k ≤ 34953825286 then block1 else if k ≤ 35657516611 then block2 else if k ≤ 36188397371 then block3 else if k ≤ 36932880536 then block4 else if k ≤ 37949052676 then block5 else block6).lookup k |>.getD []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tested :
    (distributions 3 [4,3,2,2,2,2,2,2,2,2,2,2]).all (check 3 witness)=true := by decide +kernel

theorem schedule (raw : List (List ℕ)) (dim : ∀v∈raw,v.length=3)
    (sizes : raw.map List.sum=[4,3,2,2,2,2,2,2,2,2,2,2]) : ∃ moves : List Move,
    (inventory moves).Perm (raw.map canon) ∧ run 3 (List.replicate 3 0) moves=true :=
  of_test 3 [4,3,2,2,2,2,2,2,2,2,2,2] witness tested raw dim sizes
end ToroidalSide48Layers.Template1

namespace ToroidalSide48Layers

/-- Audit separately the inventories beginning with each single row type. -/
theorem test_cons (L k : ℕ) (ks : List ℕ) (test : List (List ℕ)→Bool)
    (children : ∀t∈((compositions L k).map canon).dedup,
      (distributions L ks).all (fun s=>test (norm (t::s)))=true) :
    (distributions L (k::ks)).all test=true := by
  apply List.all_eq_true.mpr
  intro v hv
  obtain ⟨t,ht,tail⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hv)
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp tail
  exact List.all_eq_true.mp (children t ht) s hs

end ToroidalSide48Layers

namespace ToroidalSide48Layers.Template3
open ToroidalSide48Layers
private def block0 : List (ℕ × List Move) := [
  (30444049367,[([0,0,2],5),([0,3,0],2),([3,0,0],2),([0,2,0],1),([2,0,0],1)]),
  (30692210422,[([0,0,2],5),([0,3,0],2),([3,0,0],2),([1,1,0],1),([0,2,0],1)]),
  (30695439992,[([0,0,2],5),([0,3,0],2),([3,0,0],1),([1,2,0],1),([2,0,0],2)]),
  (30940371477,[([0,0,2],5),([0,3,0],2),([3,0,0],2),([1,1,0],2)]),
  (30943601047,[([0,0,2],5),([0,3,0],2),([3,0,0],1),([1,2,0],1),([2,0,0],1),([1,1,0],1)]),
  (30946830617,[([0,0,2],5),([1,2,0],2),([3,0,0],2),([0,2,0],2)]),
  (30963399367,[([0,0,2],5),([0,3,0],2),([3,0,0],1),([2,1,0],1),([2,0,0],2)]),
  (31188532532,[([0,0,2],4),([0,3,0],2),([3,0,0],2),([1,1,0],1),([0,1,1],1),([1,1,0],1)]),
  (31191762102,[([0,0,2],5),([0,3,0],2),([1,1,0],2),([2,0,1],1),([3,0,0],1)]),
  (31194991672,[([0,0,2],5),([1,2,0],2),([3,0,0],2),([0,2,0],1),([1,1,0],1)]),
  (31198221242,[([0,0,2],5),([1,2,0],3),([3,0,0],1),([0,2,0],1),([2,0,0],1)]),
  (31211560422,[([0,0,2],5),([0,3,0],2),([3,0,0],1),([2,1,0],1),([2,0,0],1),([1,1,0],1)]),
  (31214789992,[([0,0,2],5),([0,3,0],2),([2,1,0],1),([2,0,1],1),([2,0,0],2)]),
  (31436693587,[([0,1,1],4),([3,0,0],2),([0,0,3],1),([0,3,0],1),([2,0,0],1),([0,0,2],1),([0,2,0],1)]),
  (31439923157,[([0,0,2],4),([0,1,1],3),([3,0,0],2),([1,2,0],1),([0,3,0],1)]),
  (31443152727,[([0,0,2],5),([1,2,0],2),([3,0,0],2),([1,1,0],2)]),
  (31446382297,[([0,0,2],5),([1,2,0],3),([3,0,0],1),([1,1,0],1),([0,2,0],1)]),
  (31449611867,[([0,0,2],5),([1,2,0],4),([2,0,0],2)]),
  (31459721477,[([0,0,2],5),([0,3,0],2),([1,1,0],2),([2,1,0],1),([3,0,0],1)]),
  (31462951047,[([0,0,2],5),([0,3,0],2),([2,1,0],1),([2,0,1],1),([2,0,0],1),([1,1,0],1)]),
  (31466180617,[([0,0,2],5),([1,2,0],2),([0,2,0],2),([2,1,0],1),([3,0,0],1)]),
  (31482749367,[([0,0,2],5),([2,1,0],2),([0,3,0],2),([2,0,0],2)]),
  (31684854642,[([0,1,1],4),([3,0,0],2),([0,0,3],1),([0,3,0],1),([2,0,0],1),([0,0,2],1),([1,1,0],1)]),
  (31688084212,[([0,1,1],4),([3,0,0],2),([0,0,3],1),([1,2,0],1),([0,2,0],1),([0,0,2],1),([2,0,0],1)]),
  (31691313782,[([0,0,2],4),([1,1,0],3),([2,0,1],1),([3,0,0],1),([1,2,0],1),([0,3,0],1)]),
  (31694543352,[([0,0,2],5),([1,2,0],3),([1,1,0],2),([3,0,0],1)]),
  (31697772922,[([0,0,2],5),([1,2,0],4),([2,0,0],1),([1,1,0],1)]),
  (31707882532,[([0,0,2],4),([0,1,1],3),([3,0,0],2),([2,1,0],1),([0,3,0],1)]),
  (31711112102,[([0,0,2],5),([0,3,0],2),([1,0,1],2),([1,2,0],1),([2,1,0],1)]),
  (31714341672,[([0,0,2],5),([1,2,0],2),([3,0,0],1),([2,1,0],1),([0,2,0],1),([1,1,0],1)]),
  (31717571242,[([0,0,2],5),([1,2,0],3),([2,1,0],1),([2,0,0],2)]),
  (31730910422,[([0,0,2],5),([2,1,0],2),([0,3,0],2),([2,0,0],1),([1,1,0],1)])]
private def block1 : List (ℕ × List Move) := [
  (31734139992,[([0,0,2],5),([2,1,0],2),([2,0,0],2),([1,2,0],1),([0,3,0],1)]),
  (31933015697,[([0,1,1],5),([3,0,0],2),([0,0,3],1),([0,3,0],1),([1,0,1],1),([2,0,0],1)]),
  (31936245267,[([0,1,1],5),([0,0,2],2),([3,0,0],1),([2,0,1],1),([0,3,0],1),([3,0,0],1)]),
  (31939474837,[([0,1,1],4),([3,0,0],2),([1,2,0],1),([0,1,2],1),([0,0,2],1),([0,2,0],1),([2,0,0],1)]),
  (31942704407,[([0,0,2],4),([1,2,0],3),([1,0,1],2),([3,0,0],1),([1,1,0],1)]),
  (31945933977,[([0,0,2],5),([1,2,0],4),([1,1,0],2)]),
  (31956043587,[([0,1,1],4),([3,0,0],2),([0,3,0],1),([1,0,2],1),([0,0,2],1),([0,2,0],1),([2,0,0],1)]),
  (31959273157,[([0,0,2],4),([1,1,0],3),([2,0,1],1),([0,2,1],1),([0,3,0],1),([3,0,0],1)]),
  (31962502727,[([0,0,2],5),([1,2,0],2),([1,0,1],2),([2,1,0],1),([0,3,0],1)]),
  (31965732297,[([0,0,2],5),([1,2,0],3),([2,1,0],1),([2,0,0],1),([1,1,0],1)]),
  (31979071477,[([0,0,2],5),([2,1,0],2),([0,3,0],2),([1,1,0],2)]),
  (31982301047,[([0,0,2],5),([2,1,0],2),([0,3,0],1),([1,2,0],1),([2,0,0],1),([1,1,0],1)]),
  (31985530617,[([0,0,2],5),([1,2,0],2),([2,1,0],2),([0,2,0],1),([2,0,0],1)]),
  (32002099367,[([0,0,2],5),([2,1,0],3),([0,3,0],1),([0,2,0],1),([2,0,0],1)]),
  (32181176752,[([0,1,1],5),([3,0,0],2),([0,0,3],1),([0,3,0],1),([1,0,1],1),([1,1,0],1)]),
  (32184406322,[([0,1,1],5),([3,0,0],1),([2,0,1],1),([0,3,0],1),([3,0,0],1),([0,1,1],1),([0,0,2],1)]),
  (32187635892,[([0,1,1],5),([2,0,1],2),([3,0,0],1),([0,3,0],1),([0,0,2],1),([2,0,0],1)]),
  (32190865462,[([0,1,1],4),([2,0,1],3),([0,3,0],1),([2,0,0],1),([0,0,2],1),([0,2,0],1)]),
  (32194095032,[([0,1,2],4),([2,0,0],4),([0,1,1],2),([1,1,0],1)]),
  (32204204642,[([0,1,1],5),([0,0,2],2),([3,0,0],1),([0,3,0],1),([2,1,0],1),([3,0,0],1)]),
  (32207434212,[([0,1,1],4),([0,0,2],2),([3,0,0],1),([2,0,1],1),([2,1,0],1),([0,3,0],1),([2,0,0],1)]),
  (32210663782,[([0,0,2],4),([0,1,1],3),([1,2,0],2),([2,1,0],1),([3,0,0],1)]),
  (32213893352,[([0,0,2],5),([1,2,0],3),([2,1,0],1),([1,1,0],2)]),
  (32227232532,[([0,0,2],4),([1,1,0],3),([0,2,1],1),([0,3,0],1),([2,1,0],1),([3,0,0],1)]),
  (32230462102,[([0,0,2],5),([2,1,0],2),([0,1,1],2),([1,2,0],1),([3,0,0],1)]),
  (32233691672,[([0,0,2],5),([1,2,0],2),([2,1,0],2),([1,1,0],1),([0,2,0],1)]),
  (32250260422,[([0,0,2],5),([2,1,0],3),([0,3,0],1),([1,1,0],1),([0,2,0],1)]),
  (32253489992,[([0,0,2],5),([2,1,0],3),([1,2,0],1),([0,2,0],2)]),
  (32432567377,[([0,1,1],5),([3,0,0],1),([2,0,1],1),([0,3,0],1),([3,0,0],1),([0,1,1],1),([1,0,1],1)]),
  (32435796947,[([0,1,1],5),([2,0,1],2),([3,0,0],1),([0,3,0],1),([0,0,2],1),([1,1,0],1)]),
  (32439026517,[([0,1,1],5),([2,0,1],2),([1,2,0],1),([3,0,0],1),([0,0,2],1),([0,2,0],1)]),
  (32442256087,[([0,1,2],4),([1,0,1],4),([0,2,0],2),([2,0,0],1)])]
private def block2 : List (ℕ × List Move) := [
  (32452365697,[([0,1,1],5),([3,0,0],1),([2,1,0],1),([0,0,3],1),([3,0,0],1),([0,1,1],1),([0,2,0],1)]),
  (32455595267,[([0,1,1],5),([0,0,2],2),([2,0,1],1),([0,3,0],1),([2,1,0],1),([3,0,0],1)]),
  (32458824837,[([0,1,1],4),([2,0,1],2),([3,0,0],1),([0,2,1],1),([0,2,0],1),([0,0,2],1),([2,0,0],1)]),
  (32462054407,[([0,0,2],4),([1,2,0],3),([2,1,0],1),([1,1,0],2),([1,0,1],1)]),
  (32475393587,[([0,1,1],4),([3,0,0],2),([1,0,2],1),([0,2,1],1),([0,2,0],1),([0,0,2],1),([2,0,0],1)]),
  (32478623157,[([0,0,2],4),([0,1,1],3),([2,1,0],2),([1,2,0],1),([3,0,0],1)]),
  (32481852727,[([0,0,2],5),([1,2,0],2),([2,1,0],2),([1,1,0],2)]),
  (32498421477,[([0,0,2],5),([2,1,0],3),([1,1,0],2),([0,3,0],1)]),
  (32501651047,[([0,0,2],5),([2,1,0],3),([1,2,0],1),([0,2,0],1),([1,1,0],1)]),
  (32521449367,[([0,0,2],5),([2,1,0],4),([0,2,0],2)]),
  (32683958002,[([0,1,1],5),([2,0,1],2),([3,0,0],1),([0,3,0],1),([0,1,1],1),([1,0,1],1)]),
  (32687187572,[([0,1,1],6),([2,0,1],1),([1,2,0],1),([0,0,2],1),([2,0,1],1),([3,0,0],1)]),
  (32690417142,[([0,1,1],5),([1,2,0],2),([2,0,1],2),([2,0,0],1),([0,0,2],1)]),
  (32700526752,[([0,1,1],5),([3,0,0],1),([2,1,0],1),([0,0,3],1),([3,0,0],1),([0,1,1],1),([1,1,0],1)]),
  (32703756322,[([0,1,1],5),([3,0,0],1),([1,2,0],1),([1,0,2],1),([3,0,0],1),([0,0,2],1),([1,1,0],1)]),
  (32706985892,[([0,1,1],5),([1,2,0],2),([0,0,2],2),([2,1,0],1),([3,0,0],1)]),
  (32710215462,[([0,1,1],4),([1,2,0],2),([2,0,1],1),([1,0,2],1),([2,0,0],2),([0,0,2],1)]),
  (32723554642,[([0,1,1],5),([2,1,0],2),([3,0,0],1),([0,0,3],1),([0,2,0],1),([2,0,0],1)]),
  (32726784212,[([0,1,1],4),([2,1,0],2),([3,0,0],1),([0,1,2],1),([0,0,2],1),([0,2,0],1),([2,0,0],1)]),
  (32730013782,[([0,0,2],4),([1,2,0],2),([2,1,0],2),([1,1,0],1),([0,1,1],1),([1,1,0],1)]),
  (32746582532,[([0,0,2],4),([2,1,0],3),([0,1,1],2),([0,3,0],1),([1,1,0],1)]),
  (32749812102,[([0,0,2],5),([2,1,0],3),([1,2,0],1),([1,1,0],2)]),
  (32769610422,[([0,0,2],5),([2,1,0],4),([0,2,0],1),([1,1,0],1)]),
  (32935348627,[([0,1,1],7),([1,2,0],1),([2,0,1],2),([3,0,0],1)]),
  (32938578197,[([0,1,1],5),([1,2,0],2),([2,0,1],2),([2,0,0],1),([1,0,1],1)]),
  (32951917377,[([0,1,1],7),([1,2,0],1),([1,0,2],1),([3,0,0],2)]),
  (32955146947,[([0,1,1],6),([2,0,1],1),([1,2,0],1),([2,1,0],1),([3,0,0],1),([0,0,2],1)]),
  (32958376517,[([0,1,1],5),([1,2,0],2),([1,0,2],1),([2,0,1],1),([2,0,0],2)]),
  (32960049367,[([0,0,2],5),([0,2,0],2),([1,1,1],1),([3,0,0],2),([0,3,0],1)]),
  (32971715697,[([0,1,1],5),([2,1,0],2),([3,0,0],1),([0,0,3],1),([0,2,0],1),([1,0,1],1)]),
  (32974945267,[([0,1,1],5),([1,0,2],2),([0,2,0],2),([2,0,1],1),([3,0,0],1)]),
  (32978174837,[([0,1,1],4),([2,0,1],2),([0,2,1],1),([2,1,0],1),([2,0,0],1),([0,0,2],1),([0,2,0],1)])]
private def block3 : List (ℕ × List Move) := [
  (32994743587,[([0,1,1],4),([2,1,0],3),([0,0,3],1),([2,0,0],1),([0,0,2],1),([0,2,0],1)]),
  (32997973157,[([0,0,2],4),([2,1,0],3),([1,2,0],1),([1,1,0],2),([0,1,1],1)]),
  (33017771477,[([0,0,2],5),([2,1,0],4),([1,1,0],2)]),
  (33186739252,[([0,1,1],5),([1,2,0],2),([2,0,1],2),([1,0,1],2)]),
  (33203308002,[([0,1,1],7),([1,2,0],1),([2,0,1],1),([2,1,0],1),([3,0,0],1)]),
  (33206537572,[([0,1,1],5),([1,2,0],2),([1,0,2],1),([2,0,1],1),([2,0,0],1),([1,0,1],1)]),
  (33208210422,[([0,0,2],5),([0,3,0],1),([1,1,1],1),([3,0,0],2),([0,2,0],1),([1,1,0],1)]),
  (33211439992,[([0,0,2],5),([0,2,0],2),([1,1,1],1),([3,0,0],1),([1,2,0],1),([3,0,0],1)]),
  (33219876752,[([0,1,1],5),([2,1,0],2),([3,0,0],1),([0,0,3],1),([0,1,1],1),([1,1,0],1)]),
  (33223106322,[([0,1,1],6),([2,1,0],1),([1,0,2],1),([2,0,1],1),([3,0,0],1),([0,2,0],1)]),
  (33226335892,[([0,1,1],5),([1,2,0],2),([1,0,2],1),([2,1,0],1),([2,0,0],2)]),
  (33242904642,[([0,1,1],5),([2,1,0],2),([1,0,2],1),([3,0,0],1),([0,0,2],1),([0,2,0],1)]),
  (33246134212,[([0,1,1],4),([1,0,2],2),([2,1,0],1),([1,2,0],1),([2,0,0],2),([0,2,0],1)]),
  (33265932532,[([0,2,1],4),([2,0,0],4),([0,1,1],2),([1,0,1],1)]),
  (33454698627,[([0,1,1],5),([1,2,0],2),([1,0,2],1),([2,0,1],1),([1,0,1],2)]),
  (33456371477,[([0,0,2],5),([0,1,1],2),([1,1,1],1),([3,0,0],2),([0,3,0],1)]),
  (33459601047,[([0,0,2],5),([1,2,0],1),([1,1,1],1),([3,0,0],2),([0,2,0],1),([1,1,0],1)]),
  (33462830617,[([0,0,2],5),([0,2,0],2),([1,1,1],1),([1,2,0],1),([2,0,1],1),([3,0,0],1)]),
  (33471267377,[([0,1,1],7),([1,2,0],1),([1,0,2],1),([2,1,0],1),([3,0,0],1)]),
  (33474496947,[([0,1,1],5),([1,2,0],2),([1,0,2],1),([2,1,0],1),([2,0,0],1),([1,0,1],1)]),
  (33479399367,[([0,0,2],5),([0,2,0],2),([1,1,1],1),([0,3,0],1),([2,1,0],1),([3,0,0],1)]),
  (33491065697,[([0,1,1],6),([2,1,0],1),([1,0,2],1),([0,2,0],1),([2,1,0],1),([3,0,0],1)]),
  (33494295267,[([0,1,1],5),([1,0,2],2),([1,2,0],1),([2,1,0],1),([2,0,0],2)]),
  (33514093587,[([0,2,1],4),([1,1,0],4),([0,0,2],2),([2,0,0],1)]),
  (33704532532,[([0,0,2],4),([0,1,1],3),([1,1,1],1),([3,0,0],2),([0,3,0],1)]),
  (33707762102,[([0,0,2],5),([1,1,0],2),([1,1,1],1),([1,2,0],1),([3,0,0],1),([0,3,0],1)]),
  (33710991672,[([0,0,2],5),([1,2,0],1),([1,1,1],1),([3,0,0],1),([1,2,0],1),([0,2,0],1),([1,1,0],1)]),
  (33714221242,[([0,0,2],5),([1,2,0],1),([1,1,1],1),([1,2,0],2),([2,0,0],2)]),
  (33722658002,[([0,1,1],5),([1,2,0],2),([1,0,2],1),([2,1,0],1),([1,0,1],2)]),
  (33727560422,[([0,0,2],5),([2,1,0],1),([1,1,1],1),([0,3,0],2),([2,0,0],1),([1,1,0],1)]),
  (33730789992,[([0,0,2],5),([0,2,0],2),([1,1,1],1),([2,1,0],1),([1,2,0],1),([3,0,0],1)]),
  (33739226752,[([0,1,1],7),([1,0,2],1),([2,1,0],2),([3,0,0],1)])]
private def block4 : List (ℕ × List Move) := [
  (33742456322,[([0,1,1],5),([1,0,2],2),([1,2,0],1),([2,1,0],1),([2,0,0],1),([1,1,0],1)]),
  (33762254642,[([0,1,1],5),([1,0,2],2),([2,1,0],2),([2,0,0],1),([0,2,0],1)]),
  (33952693587,[([0,1,1],4),([3,0,0],2),([1,1,1],1),([0,0,2],2),([0,3,0],1),([2,0,0],1)]),
  (33955923157,[([0,0,2],4),([0,1,1],3),([1,1,1],1),([3,0,0],2),([1,2,0],1)]),
  (33959152727,[([0,0,2],5),([1,1,0],2),([1,1,1],1),([1,2,0],2),([3,0,0],1)]),
  (33962382297,[([0,0,2],5),([1,2,0],1),([1,1,1],1),([1,2,0],2),([2,0,0],1),([1,1,0],1)]),
  (33975721477,[([0,0,2],5),([1,1,0],2),([1,1,1],1),([2,1,0],1),([0,3,0],1),([3,0,0],1)]),
  (33978951047,[([0,0,2],5),([1,2,0],1),([1,1,1],1),([2,1,0],1),([0,3,0],1),([2,0,0],1),([1,1,0],1)]),
  (33982180617,[([0,0,2],5),([0,2,0],2),([1,1,1],1),([1,2,0],1),([2,0,1],1),([2,1,0],1)]),
  (33990617377,[([0,1,1],5),([1,0,2],2),([1,2,0],1),([2,1,0],1),([1,1,0],2)]),
  (33998749367,[([0,0,2],5),([0,2,0],2),([1,1,1],1),([2,1,0],2),([3,0,0],1)]),
  (34010415697,[([0,1,1],5),([1,0,2],2),([2,1,0],2),([2,0,0],1),([1,1,0],1)]),
  (34200854642,[([0,1,1],5),([0,0,3],1),([1,1,1],1),([3,0,0],2),([0,2,0],1),([2,0,0],1)]),
  (34204084212,[([0,1,1],4),([3,0,0],2),([1,1,1],1),([0,1,2],1),([0,2,0],1),([0,0,2],1),([2,0,0],1)]),
  (34207313782,[([0,0,2],4),([0,1,1],3),([1,1,1],1),([1,2,0],2),([3,0,0],1)]),
  (34210543352,[([0,0,2],5),([0,1,1],2),([1,1,1],1),([2,0,1],1),([1,2,0],2)]),
  (34223882532,[([0,0,2],4),([0,1,1],3),([1,1,1],1),([3,0,0],1),([2,1,0],1),([0,3,0],1)]),
  (34227112102,[([0,0,2],5),([0,1,1],2),([1,1,1],1),([3,0,0],1),([1,2,0],1),([2,1,0],1)]),
  (34230341672,[([0,0,2],5),([1,2,0],1),([1,1,1],1),([2,1,0],1),([1,2,0],1),([2,0,0],1),([1,1,0],1)]),
  (34246910422,[([0,0,2],5),([2,1,0],1),([1,1,1],1),([0,3,0],1),([2,1,0],1),([2,0,0],1),([1,1,0],1)]),
  (34250139992,[([0,0,2],5),([2,0,0],2),([1,1,1],1),([2,1,0],1),([0,2,1],1),([1,2,0],1)]),
  (34258576752,[([0,1,1],5),([1,0,2],2),([2,1,0],2),([1,1,0],2)]),
  (34449015697,[([0,1,1],5),([0,0,3],1),([1,1,1],1),([3,0,0],2),([0,2,0],1),([1,1,0],1)]),
  (34452245267,[([0,1,1],5),([0,0,2],2),([1,1,1],1),([1,2,0],1),([3,0,0],2)]),
  (34455474837,[([0,1,1],4),([2,0,1],2),([1,1,1],1),([0,2,0],2),([3,0,0],1),([0,0,2],1)]),
  (34458704407,[([0,0,2],4),([1,2,0],2),([1,1,1],1),([1,0,1],2),([1,2,0],1),([1,1,0],1)]),
  (34472043587,[([0,1,1],4),([3,0,0],2),([1,1,1],1),([0,2,1],1),([0,0,2],1),([0,2,0],1),([2,0,0],1)]),
  (34475273157,[([0,0,2],4),([0,1,1],3),([1,1,1],1),([2,1,0],1),([1,2,0],1),([3,0,0],1)]),
  (34478502727,[([0,0,2],5),([0,1,1],2),([1,1,1],1),([1,2,0],2),([2,1,0],1)]),
  (34495071477,[([0,0,2],5),([1,1,0],2),([1,1,1],1),([2,1,0],2),([0,3,0],1)]),
  (34498301047,[([0,0,2],5),([1,2,0],1),([1,1,1],1),([2,1,0],2),([0,2,0],1),([1,1,0],1)]),
  (34518099367,[([0,0,2],5),([2,1,0],1),([1,1,1],1),([2,1,0],2),([0,2,0],2)])]
private def block5 : List (ℕ × List Move) := [
  (34697176752,[([0,1,1],5),([0,0,3],1),([1,1,1],1),([3,0,0],2),([1,1,0],2)]),
  (34700406322,[([0,1,1],6),([1,1,1],1),([1,2,0],1),([3,0,0],2),([0,0,2],1)]),
  (34703635892,[([0,1,1],5),([0,0,2],2),([1,1,1],1),([2,0,1],1),([1,2,0],1),([3,0,0],1)]),
  (34706865462,[([0,1,1],4),([2,0,1],2),([1,1,1],1),([1,2,0],1),([2,0,0],1),([0,0,2],1),([0,2,0],1)]),
  (34720204642,[([0,1,1],5),([0,2,0],2),([1,1,1],1),([1,0,2],1),([3,0,0],2)]),
  (34723434212,[([0,1,1],4),([0,0,2],2),([2,1,0],1),([1,1,1],1),([1,2,0],1),([3,0,0],1),([2,0,0],1)]),
  (34726663782,[([0,0,2],4),([0,1,1],3),([1,1,1],1),([1,2,0],2),([2,1,0],1)]),
  (34743232532,[([0,0,2],4),([0,1,1],3),([1,1,1],1),([2,1,0],2),([3,0,0],1)]),
  (34746462102,[([0,0,2],5),([0,1,1],2),([1,1,1],1),([2,1,0],2),([1,2,0],1)]),
  (34766260422,[([0,0,2],5),([2,1,0],1),([1,1,1],1),([2,1,0],2),([0,2,0],1),([1,1,0],1)]),
  (34948567377,[([0,1,1],6),([1,1,1],1),([1,2,0],1),([3,0,0],2),([1,0,1],1)]),
  (34951796947,[([0,1,1],6),([2,0,1],1),([1,1,1],1),([2,0,1],1),([3,0,0],1),([0,2,0],1)]),
  (34955026517,[([0,1,1],5),([1,2,0],1),([0,2,0],1),([1,1,1],1),([2,0,1],2),([2,0,0],1)]),
  (34968365697,[([0,1,1],6),([1,1,1],1),([1,0,2],1),([3,0,0],2),([0,2,0],1)]),
  (34971595267,[([0,1,1],5),([0,0,2],2),([1,1,1],1),([2,0,1],1),([2,1,0],1),([3,0,0],1)]),
  (34974824837,[([0,1,1],4),([2,0,1],2),([1,1,1],1),([2,1,0],1),([0,2,0],1),([0,0,2],1),([2,0,0],1)]),
  (34991393587,[([0,1,1],4),([2,1,0],2),([1,1,1],1),([0,0,2],2),([3,0,0],1),([0,2,0],1)]),
  (34994623157,[([0,0,2],4),([0,1,1],3),([1,1,1],1),([2,1,0],1),([1,2,0],1),([2,1,0],1)]),
  (35014421477,[([0,0,2],5),([0,1,1],2),([1,1,1],1),([2,1,0],3)]),
  (35199958002,[([0,1,1],7),([1,1,1],1),([2,0,1],2),([3,0,0],1)]),
  (35203187572,[([0,1,1],5),([2,0,1],1),([1,1,1],1),([1,2,0],1),([2,0,1],1),([1,0,1],1),([2,0,0],1)]),
  (35216526752,[([0,1,1],6),([1,1,1],1),([1,0,2],1),([3,0,0],2),([1,1,0],1)]),
  (35219756322,[([0,1,1],6),([2,0,1],1),([1,1,1],1),([0,2,0],1),([2,1,0],1),([3,0,0],1)]),
  (35222985892,[([0,1,1],5),([1,1,1],1),([1,2,0],1),([2,1,0],1),([2,0,1],1),([2,0,0],1),([0,0,2],1)]),
  (35239554642,[([0,1,1],5),([0,0,2],2),([1,1,1],1),([2,1,0],2),([3,0,0],1)]),
  (35242784212,[([0,1,1],4),([2,1,0],2),([1,1,1],1),([2,0,1],1),([0,0,2],1),([0,2,0],1),([2,0,0],1)]),
  (35262582532,[([0,0,2],4),([2,1,0],2),([1,1,1],1),([0,1,1],2),([2,1,0],1),([1,1,0],1)]),
  (35451348627,[([0,1,1],5),([2,0,1],1),([1,1,1],1),([1,2,0],1),([2,0,1],1),([1,0,1],1),([1,1,0],1)]),
  (35467917377,[([0,1,1],7),([1,1,1],1),([2,0,1],1),([2,1,0],1),([3,0,0],1)]),
  (35471146947,[([0,1,1],6),([1,1,1],1),([1,2,0],1),([2,1,0],1),([2,0,1],1),([2,0,0],1)]),
  (35476049367,[([0,0,2],5),([1,1,1],2),([0,3,0],2),([2,0,0],2)]),
  (35487715697,[([0,1,1],6),([2,1,0],1),([1,1,1],1),([2,1,0],1),([3,0,0],1),([0,0,2],1)])]
private def block6 : List (ℕ × List Move) := [
  (35490945267,[([0,1,1],5),([1,1,1],1),([1,2,0],1),([1,0,2],1),([2,1,0],1),([2,0,0],2)]),
  (35510743587,[([0,1,1],4),([2,1,0],2),([1,1,1],1),([1,0,2],1),([2,0,0],1),([0,0,2],1),([0,2,0],1)]),
  (35719308002,[([0,1,1],6),([1,1,1],1),([1,2,0],1),([2,1,0],1),([2,0,1],1),([1,0,1],1)]),
  (35724210422,[([0,0,2],5),([1,1,1],2),([0,3,0],2),([2,0,0],1),([1,1,0],1)]),
  (35727439992,[([0,0,2],5),([1,1,1],2),([0,2,0],2),([1,2,0],1),([3,0,0],1)]),
  (35735876752,[([0,1,1],7),([1,1,1],1),([2,1,0],2),([3,0,0],1)]),
  (35739106322,[([0,1,1],6),([1,1,1],1),([1,0,2],1),([2,0,1],1),([2,1,0],1),([2,0,0],1)]),
  (35758904642,[([0,1,1],5),([1,0,2],1),([0,0,2],1),([1,1,1],1),([2,1,0],2),([2,0,0],1)]),
  (35972371477,[([0,0,2],5),([1,1,1],2),([0,3,0],2),([1,1,0],2)]),
  (35975601047,[([0,0,2],5),([1,1,1],2),([1,2,0],1),([3,0,0],1),([0,2,0],1),([1,1,0],1)]),
  (35978830617,[([0,0,2],5),([1,1,1],2),([1,2,0],2),([2,0,0],2)]),
  (35987267377,[([0,1,1],6),([1,1,1],1),([1,0,2],1),([2,0,1],1),([2,1,0],1),([1,1,0],1)]),
  (35995399367,[([0,0,2],5),([1,1,1],2),([0,2,0],2),([2,1,0],1),([3,0,0],1)]),
  (36007065697,[([0,1,1],5),([2,1,0],1),([1,1,1],1),([1,0,2],1),([2,1,0],1),([1,0,1],1),([2,0,0],1)]),
  (36220532532,[([0,0,2],4),([1,1,1],2),([1,1,0],3),([0,3,0],1),([3,0,0],1)]),
  (36223762102,[([0,0,2],5),([1,1,1],2),([1,1,0],2),([1,2,0],1),([3,0,0],1)]),
  (36226991672,[([0,0,2],5),([1,1,1],2),([1,2,0],2),([2,0,0],1),([1,1,0],1)]),
  (36243560422,[([0,0,2],5),([1,1,1],2),([2,1,0],1),([0,3,0],1),([2,0,0],1),([1,1,0],1)]),
  (36246789992,[([0,0,2],5),([1,1,1],2),([0,2,0],2),([1,2,0],1),([2,1,0],1)]),
  (36255226752,[([0,1,1],5),([2,1,0],1),([1,1,1],1),([1,0,2],1),([2,1,0],1),([1,0,1],1),([1,1,0],1)]),
  (36468693587,[([0,1,1],4),([0,0,2],2),([1,1,1],2),([3,0,0],2),([0,2,0],1)]),
  (36471923157,[([0,0,2],4),([1,1,1],2),([1,1,0],2),([1,2,0],1),([3,0,0],1),([1,1,0],1)]),
  (36475152727,[([0,0,2],5),([1,1,1],2),([1,2,0],2),([1,1,0],2)]),
  (36491721477,[([0,0,2],5),([1,1,1],2),([1,1,0],2),([2,1,0],1),([0,3,0],1)]),
  (36494951047,[([0,0,2],5),([1,1,1],2),([1,2,0],1),([2,1,0],1),([1,1,0],1),([0,2,0],1)]),
  (36514749367,[([0,0,2],5),([1,1,1],2),([2,1,0],2),([0,2,0],2)]),
  (36716854642,[([0,1,1],5),([1,1,1],2),([3,0,0],2),([0,0,2],1),([0,2,0],1)]),
  (36720084212,[([0,1,1],4),([1,1,1],2),([2,0,1],1),([3,0,0],1),([0,2,0],1),([0,0,2],1),([2,0,0],1)]),
  (36723313782,[([0,0,2],4),([1,1,1],2),([1,2,0],2),([1,1,0],3)]),
  (36739882532,[([0,0,2],4),([1,1,1],2),([1,1,0],2),([2,1,0],1),([0,3,0],1),([1,1,0],1)]),
  (36743112102,[([0,0,2],5),([1,1,1],2),([1,2,0],1),([2,1,0],1),([1,1,0],2)]),
  (36762910422,[([0,0,2],5),([1,1,1],2),([2,1,0],2),([0,2,0],1),([1,1,0],1)])]
private def block7 : List (ℕ × List Move) := [
  (36965015697,[([0,1,1],5),([1,1,1],2),([3,0,0],2),([0,0,2],1),([1,1,0],1)]),
  (36968245267,[([0,1,1],5),([1,1,1],2),([2,0,1],1),([3,0,0],1),([0,2,0],1),([2,0,0],1)]),
  (36971474837,[([0,1,1],4),([1,1,1],2),([1,2,0],1),([2,0,1],1),([2,0,0],2),([0,0,2],1)]),
  (36988043587,[([0,1,1],4),([1,1,1],2),([2,1,0],1),([3,0,0],1),([0,0,2],1),([0,2,0],1),([2,0,0],1)]),
  (36991273157,[([0,0,2],4),([1,1,1],2),([0,1,1],2),([2,1,0],1),([1,2,0],1),([1,1,0],1)]),
  (37011071477,[([0,0,2],5),([1,1,1],2),([2,1,0],2),([1,1,0],2)]),
  (37213176752,[([0,1,1],5),([1,1,1],2),([3,0,0],2),([1,0,1],1),([0,1,1],1)]),
  (37216406322,[([0,1,1],6),([1,1,1],2),([2,0,1],1),([3,0,0],1),([2,0,0],1)]),
  (37219635892,[([0,1,1],4),([1,1,1],2),([2,0,1],2),([1,1,0],1),([0,2,0],1),([2,0,0],1)]),
  (37236204642,[([0,1,1],5),([1,1,1],2),([2,1,0],1),([3,0,0],1),([0,0,2],1),([2,0,0],1)]),
  (37239434212,[([0,1,1],4),([1,1,1],2),([2,0,1],1),([2,1,0],1),([2,0,0],1),([0,0,2],1),([0,2,0],1)]),
  (37259232532,[([0,0,2],4),([1,1,1],2),([2,1,0],2),([1,1,0],3)]),
  (37464567377,[([0,1,1],6),([1,1,1],2),([2,0,1],1),([3,0,0],1),([1,1,0],1)]),
  (37467796947,[([0,1,1],4),([1,1,1],2),([2,0,1],2),([1,1,0],1),([0,2,0],1),([1,0,1],1)]),
  (37484365697,[([0,1,1],6),([1,1,1],2),([2,1,0],1),([3,0,0],1),([2,0,0],1)]),
  (37487595267,[([0,1,1],5),([1,1,1],2),([0,0,2],1),([2,0,1],1),([2,1,0],1),([2,0,0],1)]),
  (37507393587,[([0,1,1],4),([1,1,1],2),([1,0,2],1),([2,1,0],1),([2,0,0],2),([0,2,0],1)]),
  (37715958002,[([0,1,1],4),([1,1,1],2),([2,0,1],2),([1,1,0],1),([0,1,1],1),([1,1,0],1)]),
  (37732526752,[([0,1,1],6),([1,1,1],2),([2,1,0],1),([3,0,0],1),([1,0,1],1)]),
  (37735756322,[([0,1,1],5),([1,1,1],2),([2,0,1],1),([2,1,0],1),([1,0,1],1),([2,0,0],1)]),
  (37755554642,[([0,1,1],4),([1,1,1],2),([2,1,0],2),([1,0,1],1),([0,0,2],1),([2,0,0],1)]),
  (37983917377,[([0,1,1],5),([1,1,1],2),([2,0,1],1),([2,1,0],1),([1,0,1],1),([1,1,0],1)]),
  (37992049367,[([0,0,2],4),([1,1,1],3),([0,2,0],3),([3,0,0],1)]),
  (38003715697,[([0,1,1],4),([1,1,1],2),([2,1,0],2),([1,0,1],1),([0,0,2],1),([1,1,0],1)]),
  (38240210422,[([0,0,2],4),([1,1,1],3),([0,2,0],2),([3,0,0],1),([1,1,0],1)]),
  (38243439992,[([0,0,2],4),([1,1,1],3),([2,0,0],3),([1,2,0],1)]),
  (38251876752,[([0,1,1],4),([1,1,1],2),([2,1,0],2),([1,0,1],1),([0,1,1],1),([1,0,1],1)]),
  (38488371477,[([0,0,2],4),([1,1,1],3),([1,1,0],2),([0,3,0],1),([2,0,0],1)]),
  (38491601047,[([0,0,2],4),([1,1,1],3),([2,0,0],2),([1,2,0],1),([1,1,0],1)]),
  (38511399367,[([0,0,2],4),([1,1,1],3),([0,2,0],3),([2,1,0],1)]),
  (38736532532,[([0,0,2],4),([1,1,1],3),([1,1,0],2),([0,3,0],1),([1,1,0],1)]),
  (38739762102,[([0,0,2],4),([1,1,1],3),([1,1,0],2),([1,2,0],1),([2,0,0],1)])]
private def block8 : List (ℕ × List Move) := [
  (38759560422,[([0,0,2],4),([1,1,1],3),([0,2,0],2),([2,1,0],1),([1,1,0],1)]),
  (38984693587,[([0,1,1],4),([1,1,1],3),([3,0,0],1),([2,0,0],1),([0,0,2],1),([0,2,0],1)]),
  (38987923157,[([0,0,2],4),([1,1,1],3),([1,1,0],2),([1,2,0],1),([1,1,0],1)]),
  (39007721477,[([0,0,2],4),([1,1,1],3),([1,1,0],2),([2,1,0],1),([0,2,0],1)]),
  (39232854642,[([0,1,1],4),([1,1,1],3),([3,0,0],1),([2,0,0],1),([0,0,2],1),([1,1,0],1)]),
  (39236084212,[([0,1,1],4),([1,1,1],3),([2,0,1],1),([2,0,0],2),([0,2,0],1)]),
  (39255882532,[([0,0,2],4),([1,1,1],3),([1,1,0],2),([2,1,0],1),([1,1,0],1)]),
  (39481015697,[([0,1,1],4),([1,1,1],3),([1,0,1],2),([3,0,0],1),([0,2,0],1)]),
  (39484245267,[([0,1,1],4),([1,1,1],3),([2,0,1],1),([2,0,0],2),([0,1,1],1)]),
  (39504043587,[([0,1,1],4),([1,1,1],3),([2,1,0],1),([2,0,0],2),([0,0,2],1)]),
  (39729176752,[([0,1,1],4),([1,1,1],3),([1,0,1],2),([3,0,0],1),([1,1,0],1)]),
  (39732406322,[([0,1,1],4),([1,1,1],3),([2,0,1],1),([1,1,0],2),([2,0,0],1)]),
  (39752204642,[([0,1,1],4),([1,1,1],3),([2,1,0],1),([2,0,0],2),([0,1,1],1)]),
  (39980567377,[([0,1,1],4),([1,1,1],3),([2,0,1],1),([1,1,0],2),([1,0,1],1)]),
  (40000365697,[([0,1,1],4),([1,1,1],3),([2,1,0],1),([1,0,1],2),([2,0,0],1)]),
  (40248526752,[([0,1,1],4),([1,1,1],3),([2,1,0],1),([1,0,1],2),([1,1,0],1)]),
  (40508049367,[([1,1,1],3),([0,0,2],3),([1,1,1],1),([0,2,0],2),([2,0,0],2)]),
  (40756210422,[([1,1,1],4),([0,0,2],2),([0,2,0],2),([2,0,0],1),([1,0,1],1),([2,0,0],1)]),
  (41004371477,[([1,1,1],4),([0,0,2],2),([0,2,0],2),([1,0,1],2),([2,0,0],1)]),
  (41252532532,[([1,1,1],4),([0,1,1],3),([2,0,0],2),([0,0,2],1),([0,2,0],1)]),
  (41500693587,[([1,1,1],4),([0,1,1],3),([2,0,0],2),([0,0,2],1),([1,1,0],1)]),
  (41748854642,[([1,1,1],4),([0,1,1],4),([2,0,0],1),([1,0,1],1),([2,0,0],1)]),
  (41997015697,[([1,1,1],4),([0,1,1],4),([1,0,1],2),([2,0,0],1)]),
  (42245176752,[([1,1,1],4),([0,1,1],4),([1,0,1],2),([1,1,0],1)])]
private def witness (vs : List (List ℕ)) :=
  let k := key vs
  (if k ≤ 31730910422 then block0 else if k ≤ 32442256087 then block1 else if k ≤ 32978174837 then block2 else if k ≤ 33739226752 then block3 else if k ≤ 34518099367 then block4 else if k ≤ 35487715697 then block5 else if k ≤ 36762910422 then block6 else if k ≤ 38739762102 then block7 else block8).lookup k |>.getD []
private theorem rowTypes3 (t : List ℕ) (mem : t∈((compositions 3 3).map canon).dedup) :
    t∈[[0,0,3],[0,1,2],[0,2,1],[1,1,1]] := by
  have all : ((compositions 3 3).map canon).dedup.all (fun q=>decide (q∈[[0,0,3],[0,1,2],[0,2,1],[1,1,1]]))=true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp all t mem)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tested_003_003 : (distributions 3 [3,3,2,2,2,2,2,2,2]).all (fun s=>check 3 witness (norm ([0,0,3]::(norm ([0,0,3]::s)))))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tested_003_012 : (distributions 3 [3,3,2,2,2,2,2,2,2]).all (fun s=>check 3 witness (norm ([0,0,3]::(norm ([0,1,2]::s)))))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tested_003_021 : (distributions 3 [3,3,2,2,2,2,2,2,2]).all (fun s=>check 3 witness (norm ([0,0,3]::(norm ([0,2,1]::s)))))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tested_003_111 : (distributions 3 [3,3,2,2,2,2,2,2,2]).all (fun s=>check 3 witness (norm ([0,0,3]::(norm ([1,1,1]::s)))))=true := by
  decide +kernel

private theorem tested_003 : (distributions 3 [3,3,3,2,2,2,2,2,2,2]).all (fun s=>check 3 witness (norm ([0,0,3]::s)))=true := by
  apply test_cons
  intro t ht
  have known := rowTypes3 t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl|rfl|rfl|rfl
  · exact tested_003_003
  · exact tested_003_012
  · exact tested_003_021
  · exact tested_003_111

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tested_012_003 : (distributions 3 [3,3,2,2,2,2,2,2,2]).all (fun s=>check 3 witness (norm ([0,1,2]::(norm ([0,0,3]::s)))))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tested_012_012 : (distributions 3 [3,3,2,2,2,2,2,2,2]).all (fun s=>check 3 witness (norm ([0,1,2]::(norm ([0,1,2]::s)))))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tested_012_021 : (distributions 3 [3,3,2,2,2,2,2,2,2]).all (fun s=>check 3 witness (norm ([0,1,2]::(norm ([0,2,1]::s)))))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tested_012_111 : (distributions 3 [3,3,2,2,2,2,2,2,2]).all (fun s=>check 3 witness (norm ([0,1,2]::(norm ([1,1,1]::s)))))=true := by
  decide +kernel

private theorem tested_012 : (distributions 3 [3,3,3,2,2,2,2,2,2,2]).all (fun s=>check 3 witness (norm ([0,1,2]::s)))=true := by
  apply test_cons
  intro t ht
  have known := rowTypes3 t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl|rfl|rfl|rfl
  · exact tested_012_003
  · exact tested_012_012
  · exact tested_012_021
  · exact tested_012_111

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tested_021_003 : (distributions 3 [3,3,2,2,2,2,2,2,2]).all (fun s=>check 3 witness (norm ([0,2,1]::(norm ([0,0,3]::s)))))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tested_021_012 : (distributions 3 [3,3,2,2,2,2,2,2,2]).all (fun s=>check 3 witness (norm ([0,2,1]::(norm ([0,1,2]::s)))))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tested_021_021 : (distributions 3 [3,3,2,2,2,2,2,2,2]).all (fun s=>check 3 witness (norm ([0,2,1]::(norm ([0,2,1]::s)))))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tested_021_111 : (distributions 3 [3,3,2,2,2,2,2,2,2]).all (fun s=>check 3 witness (norm ([0,2,1]::(norm ([1,1,1]::s)))))=true := by
  decide +kernel

private theorem tested_021 : (distributions 3 [3,3,3,2,2,2,2,2,2,2]).all (fun s=>check 3 witness (norm ([0,2,1]::s)))=true := by
  apply test_cons
  intro t ht
  have known := rowTypes3 t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl|rfl|rfl|rfl
  · exact tested_021_003
  · exact tested_021_012
  · exact tested_021_021
  · exact tested_021_111

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tested_111_003 : (distributions 3 [3,3,2,2,2,2,2,2,2]).all (fun s=>check 3 witness (norm ([1,1,1]::(norm ([0,0,3]::s)))))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tested_111_012 : (distributions 3 [3,3,2,2,2,2,2,2,2]).all (fun s=>check 3 witness (norm ([1,1,1]::(norm ([0,1,2]::s)))))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tested_111_021 : (distributions 3 [3,3,2,2,2,2,2,2,2]).all (fun s=>check 3 witness (norm ([1,1,1]::(norm ([0,2,1]::s)))))=true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tested_111_111 : (distributions 3 [3,3,2,2,2,2,2,2,2]).all (fun s=>check 3 witness (norm ([1,1,1]::(norm ([1,1,1]::s)))))=true := by
  decide +kernel

private theorem tested_111 : (distributions 3 [3,3,3,2,2,2,2,2,2,2]).all (fun s=>check 3 witness (norm ([1,1,1]::s)))=true := by
  apply test_cons
  intro t ht
  have known := rowTypes3 t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl|rfl|rfl|rfl
  · exact tested_111_003
  · exact tested_111_012
  · exact tested_111_021
  · exact tested_111_111

private theorem tested : (distributions 3 [3,3,3,3,2,2,2,2,2,2,2]).all (check 3 witness)=true := by
  apply test_cons
  intro t ht
  have known := rowTypes3 t ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl|rfl|rfl|rfl
  · exact tested_003
  · exact tested_012
  · exact tested_021
  · exact tested_111

theorem schedule (raw : List (List ℕ)) (dim : ∀v∈raw,v.length=3)
    (sizes : raw.map List.sum=[3,3,3,3,2,2,2,2,2,2,2]) : ∃ moves : List Move,
    (inventory moves).Perm (raw.map canon) ∧ run 3 (List.replicate 3 0) moves=true :=
  of_test 3 [3,3,3,3,2,2,2,2,2,2,2] witness tested raw dim sizes
end ToroidalSide48Layers.Template3

namespace ToroidalSide48Layers.Template4
open ToroidalSide48Layers
private def block0 : List (ℕ × List Move) := [
  (38549170253,[([0,0,2],5),([0,2,0],5),([2,0,0],2),([3,0,0],1),([2,0,0],1)]),
  (38797331308,[([0,0,2],5),([0,2,0],5),([2,0,0],2),([1,0,1],1),([3,0,0],1)]),
  (38800560878,[([0,0,2],5),([0,2,0],5),([2,0,1],1),([2,0,0],3)]),
  (39045492363,[([0,0,2],5),([0,2,0],5),([1,0,1],2),([3,0,0],1),([2,0,0],1)]),
  (39048721933,[([0,0,2],5),([0,2,0],5),([2,0,1],1),([2,0,0],1),([1,1,0],1),([2,0,0],1)]),
  (39068520253,[([0,0,2],5),([0,2,0],5),([2,1,0],1),([2,0,0],3)]),
  (39293653418,[([0,0,2],5),([0,2,0],5),([1,0,1],3),([3,0,0],1)]),
  (39296882988,[([0,0,2],5),([0,2,0],5),([1,1,0],2),([2,0,1],1),([2,0,0],1)]),
  (39316681308,[([0,0,2],5),([0,2,0],5),([2,1,0],1),([2,0,0],1),([1,0,1],1),([2,0,0],1)]),
  (39541814473,[([0,0,2],5),([0,2,0],4),([1,1,0],4),([3,0,0],1)]),
  (39545044043,[([0,0,2],5),([0,2,0],5),([1,1,0],2),([2,0,1],1),([1,0,1],1)]),
  (39564842363,[([0,0,2],5),([0,2,0],5),([1,0,1],2),([2,1,0],1),([2,0,0],1)]),
  (39789975528,[([0,0,2],5),([1,1,0],4),([0,3,0],1),([2,0,0],1),([0,2,0],1),([1,1,0],1),([2,0,0],1)]),
  (39793205098,[([0,0,2],5),([0,2,0],4),([1,1,0],2),([2,0,1],1),([1,0,1],1),([1,1,0],1)]),
  (39813003418,[([0,0,2],5),([0,2,0],5),([1,0,1],2),([2,1,0],1),([1,1,0],1)]),
  (40038136583,[([0,0,2],5),([1,1,0],4),([0,3,0],1),([1,0,1],1),([0,2,0],1),([1,1,0],1),([2,0,0],1)]),
  (40041366153,[([0,0,2],5),([1,1,0],4),([1,2,0],1),([2,0,0],2),([1,1,0],1),([0,2,0],1)]),
  (40061164473,[([0,0,2],5),([0,2,0],4),([1,0,1],3),([2,1,0],1),([1,1,0],1)]),
  (40286297638,[([0,1,1],5),([2,0,0],5),([0,0,3],1),([0,1,1],2),([0,2,0],1)]),
  (40289527208,[([0,1,1],5),([2,0,0],5),([0,1,2],1),([0,0,2],1),([0,1,1],1),([0,2,0],1)]),
  (40309325528,[([0,0,2],5),([1,1,0],4),([2,1,0],1),([0,2,0],2),([1,1,0],1),([2,0,0],1)]),
  (40534458693,[([0,1,1],6),([2,0,0],2),([3,0,0],1),([2,0,0],1),([1,0,1],1),([0,0,2],1),([0,1,1],1),([0,2,0],1)]),
  (40537688263,[([0,1,1],5),([2,0,0],3),([0,1,2],1),([0,0,2],1),([0,1,1],1),([0,2,0],1),([1,1,0],1),([2,0,0],1)]),
  (40557486583,[([0,1,1],5),([2,0,0],5),([0,2,1],1),([0,2,0],1),([0,1,1],1),([0,0,2],1)]),
  (40782619748,[([0,1,1],7),([3,0,0],1),([2,0,0],1),([0,0,2],1),([1,0,1],1),([0,2,0],1),([1,1,0],1),([2,0,0],1)]),
  (40785849318,[([0,1,1],7),([2,0,0],1),([0,0,2],1),([2,0,1],1),([2,0,0],1),([0,2,0],1),([1,1,0],1),([2,0,0],1)]),
  (40805647638,[([0,1,1],5),([2,0,0],3),([0,2,1],1),([0,2,0],1),([0,1,1],1),([0,0,2],1),([1,0,1],1),([2,0,0],1)]),
  (41030780803,[([0,1,1],7),([3,0,0],1),([0,0,2],1),([1,0,1],2),([0,2,0],1),([1,1,0],1),([2,0,0],1)]),
  (41034010373,[([0,1,1],7),([1,2,0],1),([2,0,0],2),([1,1,0],1),([0,0,2],1),([1,0,1],1),([2,0,0],1)]),
  (41053808693,[([0,1,1],7),([2,0,0],1),([0,0,2],1),([1,0,1],1),([0,2,0],1),([2,1,0],1),([2,0,0],2)]),
  (41065170253,[([0,0,2],5),([0,2,0],2),([1,1,1],1),([2,0,0],4),([0,2,0],2)]),
  (41278941858,[([0,1,1],9),([1,0,1],2),([3,0,0],1),([2,0,0],2)])]
private def block1 : List (ℕ × List Move) := [
  (41282171428,[([0,1,1],9),([2,0,1],1),([2,0,0],2),([1,1,0],1),([2,0,0],1)]),
  (41301969748,[([0,1,1],7),([1,0,2],1),([2,0,0],2),([1,0,1],1),([0,2,0],1),([1,1,0],1),([2,0,0],1)]),
  (41313331308,[([0,0,2],5),([0,2,0],2),([1,1,1],1),([2,0,0],4),([1,1,0],1),([0,2,0],1)]),
  (41527102913,[([0,1,1],9),([1,0,1],3),([3,0,0],1),([2,0,0],1)]),
  (41530332483,[([0,1,1],9),([1,0,1],2),([2,0,1],1),([2,0,0],2)]),
  (41550130803,[([0,1,1],9),([2,1,0],1),([2,0,0],2),([1,0,1],1),([2,0,0],1)]),
  (41561492363,[([0,0,2],5),([1,1,0],2),([1,1,1],1),([0,2,0],3),([2,0,0],3)]),
  (41775263968,[([0,1,1],9),([1,0,1],4),([3,0,0],1)]),
  (41778493538,[([0,1,1],9),([1,1,0],3),([2,0,1],1),([2,0,0],1)]),
  (41798291858,[([0,1,1],9),([1,0,1],2),([2,1,0],1),([2,0,0],2)]),
  (41809653418,[([0,0,2],5),([1,1,0],2),([1,1,1],1),([0,2,0],3),([2,0,0],1),([1,1,0],1),([2,0,0],1)]),
  (42026654593,[([0,1,1],9),([1,1,0],3),([2,0,1],1),([1,0,1],1)]),
  (42046452913,[([0,1,1],9),([1,0,1],3),([2,1,0],1),([2,0,0],1)]),
  (42057814473,[([0,0,2],5),([1,1,0],2),([1,1,1],1),([0,2,0],3),([1,1,0],2),([2,0,0],1)]),
  (42294613968,[([0,1,1],9),([1,0,1],3),([2,1,0],1),([1,1,0],1)]),
  (42305975528,[([0,0,2],5),([1,1,0],2),([1,1,1],1),([0,2,0],3),([1,1,0],1),([1,0,1],1),([1,1,0],1)]),
  (42554136583,[([0,1,1],5),([0,0,2],2),([1,1,1],1),([2,0,0],4),([1,1,0],1),([0,2,0],1)]),
  (42802297638,[([0,1,1],5),([2,0,0],2),([1,1,1],1),([2,0,0],2),([1,0,1],1),([0,0,2],1),([0,1,1],1),([0,2,0],1)]),
  (43050458693,[([0,1,1],6),([1,1,1],1),([2,0,0],2),([0,0,2],1),([1,0,1],1),([0,2,0],1),([1,1,0],1),([2,0,0],1)]),
  (43298619748,[([0,1,1],6),([1,1,1],1),([2,0,0],1),([0,0,2],1),([1,0,1],2),([0,2,0],1),([1,1,0],1),([2,0,0],1)]),
  (43546780803,[([0,1,1],6),([1,1,1],1),([1,0,1],4),([2,0,0],2),([0,2,0],1)]),
  (43794941858,[([0,1,1],7),([1,1,1],1),([1,0,1],4),([2,0,0],2)]),
  (44043102913,[([0,1,1],7),([1,1,1],1),([1,0,1],4),([2,0,0],1),([1,1,0],1)]),
  (44291263968,[([0,1,1],7),([1,1,1],1),([1,0,1],4),([1,1,0],2)])]
private def witness (vs : List (List ℕ)) :=
  let k := key vs
  (if k ≤ 41278941858 then block0 else block1).lookup k |>.getD []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tested :
    (distributions 3 [3,2,2,2,2,2,2,2,2,2,2,2,2,2]).all (check 3 witness)=true := by decide +kernel

theorem schedule (raw : List (List ℕ)) (dim : ∀v∈raw,v.length=3)
    (sizes : raw.map List.sum=[3,2,2,2,2,2,2,2,2,2,2,2,2,2]) : ∃ moves : List Move,
    (inventory moves).Perm (raw.map canon) ∧ run 3 (List.replicate 3 0) moves=true :=
  of_test 3 [3,2,2,2,2,2,2,2,2,2,2,2,2,2] witness tested raw dim sizes
end ToroidalSide48Layers.Template4

namespace ToroidalSide48Layers.Template10
open ToroidalSide48Layers
private def block0 : List (ℕ × List Move) := [
  (49544803,[([0,3],3),([0,2],2),([4,0],1),([3,0],2)]),
  (52283058,[([0,3],3),([4,0],1),([3,0],2),([0,2],1),([1,1],1)]),
  (52445428,[([0,3],3),([0,2],2),([4,0],1),([2,1],1),([3,0],1)]),
  (52614098,[([0,3],3),([0,2],2),([3,1],1),([3,0],2)]),
  (55021313,[([0,3],3),([4,0],1),([3,0],2),([1,1],2)]),
  (55183683,[([0,3],3),([4,0],1),([3,0],1),([2,1],1),([2,0],1),([1,1],1)]),
  (55346053,[([0,3],3),([2,1],2),([4,0],1),([2,0],2)]),
  (55352353,[([0,3],3),([3,1],1),([3,0],2),([2,0],1),([1,1],1)]),
  (55514723,[([0,3],3),([0,2],2),([3,1],1),([2,1],1),([3,0],1)]),
  (56625443,[([0,3],3),([2,2],1),([3,0],2),([2,0],2)]),
  (57921938,[([0,3],3),([4,0],1),([3,0],1),([2,1],1),([1,1],2)]),
  (58084308,[([0,3],3),([2,1],2),([4,0],1),([2,0],1),([1,1],1)]),
  (58090608,[([0,3],3),([3,1],1),([3,0],2),([1,1],2)]),
  (58246678,[([1,2],3),([4,0],1),([0,3],1),([0,2],2),([3,0],1)]),
  (58252978,[([0,3],3),([3,1],1),([3,0],1),([2,1],1),([2,0],1),([1,1],1)]),
  (58415348,[([0,3],3),([2,1],2),([3,1],1),([2,0],2)]),
  (59363698,[([0,3],3),([2,2],1),([3,0],2),([2,0],1),([1,1],1)]),
  (59526068,[([0,3],3),([2,2],1),([3,0],1),([2,1],1),([2,0],2)]),
  (60822563,[([0,3],3),([2,1],2),([4,0],1),([1,1],2)]),
  (60984933,[([1,2],3),([4,0],1),([0,3],1),([3,0],1),([0,2],1),([1,1],1)]),
  (60991233,[([0,3],3),([1,1],2),([3,1],1),([2,1],1),([3,0],1)]),
  (61147303,[([1,2],3),([4,0],1),([0,3],1),([2,1],1),([2,0],2)]),
  (61153603,[([0,3],3),([2,1],2),([3,1],1),([2,0],1),([1,1],1)]),
  (61315973,[([1,2],3),([3,1],1),([3,0],1),([2,0],2),([0,3],1)]),
  (62101953,[([0,3],3),([2,2],1),([3,0],2),([1,1],2)]),
  (62264323,[([0,3],3),([2,2],1),([3,0],1),([2,1],1),([2,0],1),([1,1],1)]),
  (62426693,[([0,3],3),([2,2],1),([2,1],2),([2,0],2)]),
  (63723188,[([1,2],3),([4,0],1),([0,3],1),([3,0],1),([1,1],2)]),
  (63885558,[([1,2],3),([4,0],1),([0,3],1),([2,1],1),([2,0],1),([1,1],1)]),
  (63891858,[([0,3],3),([2,1],2),([3,1],1),([1,1],2)]),
  (64047928,[([1,2],5),([4,0],1),([2,0],2)]),
  (64054228,[([1,2],3),([3,1],1),([3,0],1),([0,3],1),([2,0],1),([1,1],1)])]
private def block1 : List (ℕ × List Move) := [
  (64216598,[([1,2],4),([3,1],1),([0,2],2),([3,0],1)]),
  (65002578,[([0,3],3),([2,2],1),([1,1],2),([2,1],1),([3,0],1)]),
  (65164948,[([0,3],3),([2,2],1),([2,1],2),([2,0],1),([1,1],1)]),
  (65327318,[([1,2],2),([2,2],1),([3,0],2),([1,2],1),([0,2],2)]),
  (66623813,[([1,2],3),([4,0],1),([0,3],1),([2,1],1),([1,1],2)]),
  (66786183,[([1,2],5),([4,0],1),([2,0],1),([1,1],1)]),
  (66792483,[([1,2],3),([3,1],1),([3,0],1),([0,3],1),([1,1],2)]),
  (66954853,[([1,2],4),([3,1],1),([3,0],1),([0,2],1),([1,1],1)]),
  (67117223,[([1,2],4),([3,1],1),([2,1],1),([2,0],2)]),
  (67903203,[([0,3],3),([2,2],1),([2,1],2),([1,1],2)]),
  (68065573,[([1,2],2),([2,2],1),([3,0],2),([1,2],1),([0,2],1),([1,1],1)]),
  (68227943,[([1,2],3),([2,2],1),([0,2],2),([2,1],1),([3,0],1)]),
  (69524438,[([1,2],5),([4,0],1),([1,1],2)]),
  (69693108,[([1,2],4),([3,1],1),([3,0],1),([1,1],2)]),
  (69855478,[([1,2],4),([3,1],1),([2,1],1),([2,0],1),([1,1],1)]),
  (70803828,[([1,2],2),([2,2],1),([3,0],2),([1,2],1),([1,1],2)]),
  (70966198,[([1,2],3),([2,2],1),([2,1],1),([3,0],1),([0,2],1),([1,1],1)]),
  (71128568,[([1,2],3),([2,2],1),([2,1],2),([2,0],2)]),
  (72593733,[([1,2],4),([3,1],1),([2,1],1),([1,1],2)]),
  (73704453,[([1,2],3),([2,2],1),([2,1],1),([3,0],1),([1,1],2)]),
  (73866823,[([1,2],3),([2,2],1),([2,1],2),([2,0],1),([1,1],1)]),
  (76605078,[([1,2],3),([2,2],1),([2,1],2),([1,1],2)])]
private def witness (vs : List (List ℕ)) :=
  let k := key vs
  (if k ≤ 64054228 then block0 else block1).lookup k |>.getD []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tested :
    (distributions 2 [4,3,3,3,3,3,2,2]).all (check 2 witness)=true := by decide +kernel

theorem schedule (raw : List (List ℕ)) (dim : ∀v∈raw,v.length=2)
    (sizes : raw.map List.sum=[4,3,3,3,3,3,2,2]) : ∃ moves : List Move,
    (inventory moves).Perm (raw.map canon) ∧ run 2 (List.replicate 2 0) moves=true :=
  of_test 2 [4,3,3,3,3,3,2,2] witness tested raw dim sizes
end ToroidalSide48Layers.Template10


namespace ToroidalSide48Layers

theorem dominated_iff_forall₂ (r t : List ℕ) :
    dominated r t=true ↔ List.Forall₂ (·≤·) r (t.take r.length) := by
  induction r generalizing t with
  | nil => simp [dominated]
  | cons a l ih =>
    cases t with
    | nil => simp [dominated]
    | cons b bs => simp [dominated,ih]

end ToroidalSide48Layers

namespace ToroidalSide48Histogram.Chosen
open ToroidalSide48Layers ToroidalLinkedPairs

/-- Use the counts of the actual indexed row family as the inventory for a
finite schedule table. -/
private theorem use_table (L : ℕ) (good : L=2 ∨ L=3) (t : List ℕ)
    (table : ∀ raw : List (List ℕ), (∀v∈raw,v.length=L) → raw.map List.sum=t →
      ∃ moves : List Move, (inventory moves).Perm (raw.map canon) ∧ run L (List.replicate L 0) moves=true)
    (R : K→Finset K) (ids : List K) (nd : ids.Nodup)
    (eq : ids.map (fun i=>(R i).card)=t) : joint R ids.toFinset := by
  let raw := ids.map (fun i=>counts L (R i))
  have dim (v) (hv:v∈raw) : v.length=L := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact counts_length L (R i)
  have sum : raw.map List.sum=t := by
    simpa only [raw,List.map_map,Function.comp_def,counts_sum L (by omega : 0 < L)] using eq
  obtain ⟨moves,perm,ok⟩ := table raw dim sum
  apply execute L good R ids nd moves _ ok
  simpa only [raw,List.map_map,Function.comp_def] using perm


private theorem group_exact (R : K→Finset K) (ids : List K) (nd : ids.Nodup) (t : List ℕ)
    (eq : ids.map (fun i=>(R i).card)=t) (known : t∈([[4,3,2,2,2,2,2,2,2,2,2,2],[3,3,3,3,2,2,2,2,2,2,2],[3,2,2,2,2,2,2,2,2,2,2,2,2,2],[4,3,3,3,3,3,2,2]] : List (List ℕ))) : joint R ids.toFinset := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at known
  rcases known with rfl|rfl|rfl|rfl
  · exact use_table 3 (by decide) _ Template1.schedule R ids nd eq
  · exact use_table 3 (by decide) _ Template3.schedule R ids nd eq
  · exact use_table 3 (by decide) _ Template4.schedule R ids nd eq
  · exact use_table 2 (by decide) _ Template10.schedule R ids nd eq
end ToroidalSide48Histogram.Chosen

open ToroidalSide48Layers ToroidalLinkedPairs
theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro R ids nd t known small
  have audit : (([[4,3,2,2,2,2,2,2,2,2,2,2],[3,3,3,3,2,2,2,2,2,2,2],[3,2,2,2,2,2,2,2,2,2,2,2,2,2],[4,3,3,3,3,3,2,2]] : List (List ℕ)).all (fun q=>decide (q.length ≤ 48) && q.all (fun a=>decide (a ≤ 48))))=true := by decide
  obtain ⟨width,room⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp audit t known)
  exact ToroidalSide48Padding.transfer t (of_decide_eq_true width)
    (fun k hk=>of_decide_eq_true (List.all_eq_true.mp room k hk))
    (fun B ns hn h=>ToroidalSide48Histogram.Chosen.group_exact B ns hn t h known)
    R ids nd _ rfl ((dominated_iff_forall₂ _ _).mpr (by simpa only [List.length_map] using small))
