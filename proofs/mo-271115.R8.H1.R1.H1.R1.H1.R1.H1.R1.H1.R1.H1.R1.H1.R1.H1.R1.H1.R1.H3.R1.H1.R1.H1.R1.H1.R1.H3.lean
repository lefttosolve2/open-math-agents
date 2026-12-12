import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Place any family of rows by following its schedule in the nine residue classes.
Credit: @Katsurado
-/

/-! Horizontal placement for three large columns on a cyclic board.
The pair replacement and singleton completion arguments are adapted from the H3 proof. -/
namespace ToroidalThreeHorizontal
open Finset
variable {K : Type*} [Fintype K] [DecidableEq K] [AddCommGroup K]

def shift (A : Finset K) (z : K) := A.map (Equiv.addRight z).toEmbedding
end ToroidalThreeHorizontal


namespace ToroidalSide54NineLayers
open Finset
abbrev K := Fin 54
abbrev L := Fin 9
abbrev F := Fin 6
def lane (x:K) : L := ⟨x.val%9,Nat.mod_lt _ (by decide)⟩
def site (x:K) : F := ⟨x.val/9,by have:=x.isLt;omega⟩
def make (r:L) (v:F) : K := ⟨r.val+9*v.val,by have:=r.isLt;have:=v.isLt;omega⟩
def spin (v:F) : K := make 0 v

theorem make_lane_site : ∀x:K,make (lane x) (site x)=x := by decide +kernel
theorem lane_make : ∀(r:L)(x:F),lane (make r x)=r := by decide +kernel
theorem site_make : ∀(r:L)(x:F),site (make r x)=x := by decide +kernel
theorem lane_spin : ∀(x:K)(t:F),lane (x+spin t)=lane x := by decide +kernel
theorem site_spin : ∀(x:K)(t:F),site (x+spin t)=site x+t := by decide +kernel
theorem make_spin : ∀(r:L)(x t:F),make r x+spin t=make r (x+t) := by decide +kernel
theorem lane_add : ∀x y:K,lane (x+y)=lane x+lane y := by decide +kernel
theorem same {x y:K} (r:lane x=lane y) (v:site x=site y) : x=y := by
  rw [←make_lane_site x,←make_lane_site y,r,v]

def slice (O:Finset K) (r:L) : Finset F := (O.filter (fun x=> lane x=r)).image site
theorem mem_slice {O:Finset K} {r:L} {v:F} : v∈slice O r ↔ make r v∈O := by
  constructor
  · intro h
    obtain ⟨x,hx,e⟩:=mem_image.mp h
    obtain ⟨ho,eq⟩:=mem_filter.mp hx
    simpa [←eq,←e,make_lane_site] using ho
  · intro h
    exact mem_image.mpr ⟨make r v,mem_filter.mpr ⟨h,lane_make ..⟩,site_make ..⟩

theorem slice_card (O:Finset K) (r:L) : (slice O r).card=(O.filter (fun x=> lane x=r)).card := by
  apply card_image_of_injOn
  intro x hx y hy h
  exact same ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) h

theorem member_slice {O:Finset K} {x:K} (mem:x∈O) : site x∈slice O (lane x) := by
  rw [mem_slice,make_lane_site];exact mem

open ToroidalThreeHorizontal
def occ9 (O:Finset K) (r:L) := (slice O r).card

theorem translated (A:Finset K) (t:K) (r:L) : occ9 (shift A t) r=occ9 A (r-lane t) := by
  let B:=A.filter (fun x=> lane x=r-lane t)
  have eq : (shift A t).filter (fun x=> lane x=r)=shift B t := by
    ext x
    constructor
    · intro hx
      obtain ⟨src,e⟩:=mem_filter.mp hx
      obtain ⟨z,hz,eq⟩:=mem_map.mp src
      change z+t=x at eq
      apply mem_map.mpr
      refine ⟨z,mem_filter.mpr ⟨hz,?_⟩,eq⟩
      apply eq_sub_iff_add_eq.mpr
      simpa only [←lane_add,eq] using e
    · intro hx
      obtain ⟨z,hz,eq⟩:=mem_map.mp hx
      obtain ⟨mem,e⟩:=mem_filter.mp hz
      change z+t=x at eq
      exact mem_filter.mpr ⟨mem_map.mpr ⟨z,mem,eq⟩,by rw [←eq,lane_add,e,sub_add_cancel]⟩
  simp only [occ9,slice_card]
  rw [eq]
  exact card_map _

theorem sum_occ9 (A B:Finset K) (sep:Disjoint A B) (r:L) :
    occ9 (A∪B) r=occ9 A r+occ9 B r := by
  simp only [occ9,slice_card,filter_union]
  exact card_union_of_disjoint (sep.mono (filter_subset ..) (filter_subset ..))


end ToroidalSide54NineLayers

namespace ToroidalSide54NineLayers
structure Step where
  j : Fin 24
  r : Fin 9
  k : ℕ

def base (j : Fin 24) : Fin 9 → ℕ :=
  ![
    ![2,0,0,0,0,0,0,0,0],
    ![1,1,0,0,0,0,0,0,0],
    ![1,0,1,0,0,0,0,0,0],
    ![1,0,0,1,0,0,0,0,0],
    ![1,0,0,0,1,0,0,0,0],
    ![0,0,0,0,0,0,0,0,3],
    ![0,0,0,0,0,1,0,0,2],
    ![0,0,0,0,0,2,0,0,1],
    ![0,0,1,0,0,1,0,0,1],
    ![0,0,0,0,0,0,0,2,1],
    ![0,0,0,0,0,0,1,0,2],
    ![0,0,0,0,0,1,1,0,1],
    ![0,0,0,0,1,0,0,1,1],
    ![0,0,0,0,2,0,0,0,1],
    ![0,0,0,1,0,1,0,0,1],
    ![0,0,0,0,0,0,0,1,2],
    ![0,0,0,0,0,0,2,0,1],
    ![0,0,0,0,0,1,0,1,1],
    ![0,0,0,0,1,0,0,0,2],
    ![0,0,0,0,1,1,0,0,1],
    ![0,0,0,1,0,0,1,0,1],
    ![0,0,0,0,0,0,1,1,1],
    ![0,0,0,0,1,0,1,0,1],
    ![0,0,0,1,0,0,0,1,1]] j

def rotate9 (j : Fin 24) (t r : Fin 9) := base j (r-t)

def advance9 (old : Fin 9→ℕ) (s : Step) (r : Fin 9) := old r+s.k*rotate9 s.j s.r r

def consume9 (h : Fin 24→ℕ) (s : Step) (j : Fin 24) := if j=s.j then h j-s.k else h j

def fits9 (k a b : ℕ) : Prop := k=0 ∨ (a=0 ∧ k+b<6) ∨ (b=0 ∧ k+a<6) ∨
    (a ≤ 1 ∧ b ≤ 1 ∧ k ≤ 4) ∨ a+b+2*(k-1)<6
instance (k a b : ℕ) : Decidable (fits9 k a b) := by unfold fits9; infer_instance

def allowed9 (o : Fin 9→ℕ) (s : Step) : Bool :=
  if s.j.val<5 then
    if s.j=0 then decide (2*(o s.r+2*(s.k-1))<6)
    else decide (fits9 s.k (o s.r) (o (s.r+Fin.ofNat 9 s.j.val)))
  else decide (s.k=1 ∧ (∑u, o u*rotate9 s.j s.r u)<6)

def run9 (hist : Fin 24→ℕ) (occ : Fin 9→ℕ) : List Step→Bool
  | [] => decide (∀j,hist j=0)
  | s::rest => decide (0 < s.k ∧ s.k ≤ hist s.j) && allowed9 occ s &&
      run9 (consume9 hist s) (advance9 occ s) rest

theorem pair_base : ∀(j:Fin 24),j.val<5→∀r:Fin 9,base j r =
    (if r=0 then 1 else 0)+(if r=Fin.ofNat 9 j.val then 1 else 0) := by decide +kernel

end ToroidalSide54NineLayers

namespace N54Physical
open Finset ToroidalThreeHorizontal
def baseCode : Fin 24→Fin 9→ℕ := fun (j:Fin 24) (r:Fin 9) => (![2,5,17,65,257,196608,132096,67584,66576,98304,135168,70656,82176,66048,66624,147456,73728,82944,131328,66816,69696,86016,69888,81984] j:ℕ)/4^r.val%4
def normal := fun (R:Fin 54→Finset (Fin 54)) (U:Finset (Fin 54)) (c:Fin 54→Fin 24) =>
    ∀i∈U,∃v:Fin 54,∀r:Fin 9,
      (((R i).map (Equiv.addRight v).toEmbedding).filter (fun x=> Fin.ofNat 9 x.val=r)).card=baseCode (c i) r
private theorem decoded : ∀j r,baseCode j r=ToroidalSide54NineLayers.base j r := by decide +kernel
theorem normal_iff (R:Fin 54→Finset (Fin 54)) (U:Finset (Fin 54)) (c:Fin 54→Fin 24) :
    normal R U c ↔ ∀i∈U,∃v,ToroidalSide54NineLayers.occ9 (shift (R i) v)=ToroidalSide54NineLayers.base (c i) := by
  constructor
  · intro ok i hi
    obtain ⟨v,atv⟩:=ok i hi
    refine ⟨v,funext (fun r=>?_)⟩
    rw [ToroidalSide54NineLayers.occ9,ToroidalSide54NineLayers.slice_card]
    exact (atv r).trans (decoded _ _)
  · intro provided i hi
    obtain ⟨v,atv⟩:=provided i hi
    refine ⟨v,fun r=>?_⟩
    have e:=congrFun atv r
    rw [ToroidalSide54NineLayers.occ9,ToroidalSide54NineLayers.slice_card] at e
    exact e.trans (decoded _ _).symm
end N54Physical

namespace N54Numeric
open Finset ToroidalSide54NineLayers

def baseCode : Fin 24→Fin 9→ℕ := fun (j:Fin 24) (r:Fin 9) => (![2,5,17,65,257,196608,132096,67584,66576,98304,135168,70656,82176,66048,66624,147456,73728,82944,131328,66816,69696,86016,69888,81984] j:ℕ)/4^r.val%4
private theorem base_eq : baseCode=base := by
  funext j r
  exact (by decide +kernel : ∀j r,baseCode j r=base j r) j r
def move := fun (s:Fin 24×Fin 9×ℕ) (next:(Fin 24→ℕ)→(Fin 9→ℕ)→Bool) (h:Fin 24→ℕ) (o:Fin 9→ℕ) =>
    let j:=s.1
    let r:=s.2.1
    let k:=s.2.2
    let a:=o r
    let b:=o (r+Fin.ofNat 9 j.val)
    let v:=fun u:Fin 9 => baseCode j (u-r)
    let fits:=k=0 ∨ (a=0 ∧ k+b<6) ∨ (b=0 ∧ k+a<6) ∨ (a ≤ 1 ∧ b ≤ 1 ∧ k ≤ 4) ∨ a+b+2*(k-1)<6
    decide (0 < k ∧ k ≤ h j) && (if j.val<5 then
      if j=0 then decide (2*(a+2*(k-1))<6) else decide fits
      else decide (k=1 ∧ (∑u,o u*v u)<6)) &&
      next (fun i => if i=j then h i-k else h i) (fun u => o u+k*v u)
def accept (h:Fin 24→ℕ) : Prop :=
  ∃ss:List (Fin 24×Fin 9×ℕ), ss.foldr move (fun (h:Fin 24→ℕ) (_:Fin 9→ℕ) => decide (∀j,h j=0)) h 0=true

def step (s:Fin 24×Fin 9×ℕ) : Step := ⟨s.1,s.2.1,s.2.2⟩
def triple (s:Step) : Fin 24×Fin 9×ℕ := (s.j,s.r,s.k)
private theorem folded (ss:List (Fin 24×Fin 9×ℕ)) (h:Fin 24→ℕ) (o:Fin 9→ℕ) :
    ss.foldr move (fun (h:Fin 24→ℕ) (_:Fin 9→ℕ) => decide (∀j,h j=0)) h o = run9 h o (ss.map step) := by
  induction ss generalizing h o with
  | nil => rfl
  | cons s ss ih =>
    rcases s with ⟨j,r,k⟩
    simp only [List.foldr_cons,List.map_cons,move,base_eq,step,run9,allowed9,fits9,rotate9,
      ih] <;> first | rfl | simp only [advance9,consume9,rotate9]
private theorem map_back (ss:List Step) : (ss.map triple).map step=ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    cases s
    exact congrArg (List.cons _) ih
theorem accept_iff (h:Fin 24→ℕ) : accept h ↔ ∃ss,run9 h 0 ss=true := by
  unfold accept
  constructor
  · rintro ⟨ss,ok⟩
    exact ⟨_,(folded ss h 0).symm.trans ok⟩
  · rintro ⟨ss,ok⟩
    refine ⟨ss.map triple,(folded _ h 0).trans ?_⟩
    rwa [map_back]
end N54Numeric

namespace ToroidalSide35Difference
open Finset
variable {K : Type*} [AddCommGroup K] [DecidableEq K]

/-- All possible differences of a point of P and a point of Q. -/
def diff (P Q : Finset K) := (P ×ˢ Q).image (fun p => p.1-p.2)

private theorem mem_diff {P Q : Finset K} {d : K} : d∈diff P Q ↔ ∃ a∈P, ∃ b∈Q, a-b=d := by
  constructor
  · rintro h
    obtain ⟨⟨a,b⟩,hp,eq⟩ := mem_image.mp h
    exact ⟨a,(mem_product.mp hp).1,b,(mem_product.mp hp).2,eq⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact mem_image_of_mem _ (mem_product.mpr ⟨ha,hb⟩ : (a,b)∈P ×ˢ Q)
end ToroidalSide35Difference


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

private theorem link_of_boundary {F A : Finset K} {d : K}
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


end ToroidalLinkedPairs


namespace ToroidalSide54NineLayers
open Finset ToroidalThreeHorizontal ToroidalLinkedPairs ToroidalSide35Difference

/-- Count forbidden shifts of one fixed residue by the two rows' lane
occupancies. The fine coordinate has exactly six choices. -/
theorem place_dot (A B:Finset K) (e:L) (room:(∑r:L,occ9 A r*occ9 B (r-e))<6) :
    ∃t:K,Disjoint A (shift B t) ∧ occ9 (A∪shift B t)=(fun r=> occ9 A r+occ9 B (r-e)) := by
  classical
  let piece (U:Finset K) (r:L) := U.filter (fun x=> lane x=r)
  let bad (r:L) := diff (piece A r) (piece B (r-e))
  let forbidden := univ.biUnion bad
  have cap:forbidden.card<6 := by
    apply card_biUnion_le.trans_lt
    apply lt_of_le_of_lt (sum_le_sum (fun r _=> diff_le (piece A r) (piece B (r-e)))) _
    simpa only [piece,←slice_card,occ9] using room
  let cand:Finset K:=(univ:Finset F).image (make e)
  have cnt:cand.card=6 := by
    rw [card_image_of_injOn];rfl
    intro x hx y hy eq
    simpa only [site_make] using congrArg site eq
  obtain ⟨t,ht,safe⟩:=exists_mem_notMem_of_card_lt_card (by omega : forbidden.card < cand.card)
  obtain ⟨v,_,eqv⟩:=mem_image.mp ht
  have rot:lane t=e:=by rw [←eqv,lane_make]
  have clear : Disjoint A (shift B t) := by
    apply disjoint_left.mpr
    intro z hz memberZ
    obtain ⟨b,hb,eb⟩:=mem_map.mp memberZ
    change b+t=z at eb
    have siteB:lane b=lane z-e := by rw [←eb,lane_add,rot,add_sub_cancel_right]
    apply safe
    exact mem_biUnion.mpr ⟨lane z,mem_univ _,member.mpr ⟨z,mem_filter.mpr ⟨hz,rfl⟩,
      b,mem_filter.mpr ⟨hb,siteB⟩,by rw [←eb];abel⟩⟩
  exact ⟨t,clear,funext (fun r=> by rw [sum_occ9 _ _ clear,ToroidalSide54NineLayers.translated,rot])⟩
end ToroidalSide54NineLayers

namespace ToroidalSide54Lane
open Finset
abbrev K := Fin 54
abbrev L := Fin 3
abbrev F := Fin 18
def lane (x:K) : L := ⟨x.val%3,Nat.mod_lt _ (by decide)⟩
def site (x:K) : F := ⟨x.val/3,by have:=x.isLt;omega⟩
def make (r:L) (v:F) : K := ⟨r.val+3*v.val,by have:=r.isLt;have:=v.isLt;omega⟩
def spin (v:F) : K := make 0 v

theorem make_lane_site : ∀x:K,make (lane x) (site x)=x := by decide +kernel
theorem lane_make : ∀(r:L)(x:F),lane (make r x)=r := by decide +kernel
theorem site_make : ∀(r:L)(x:F),site (make r x)=x := by decide +kernel
theorem lane_spin : ∀(x:K)(t:F),lane (x+spin t)=lane x := by decide +kernel
theorem site_spin : ∀(x:K)(t:F),site (x+spin t)=site x+t := by decide +kernel
theorem make_spin : ∀(r:L)(x t:F),make r x+spin t=make r (x+t) := by decide +kernel
theorem lane_add : ∀x y:K,lane (x+y)=lane x+lane y := by decide +kernel
theorem same {x y:K} (r:lane x=lane y) (v:site x=site y) : x=y := by
  rw [←make_lane_site x,←make_lane_site y,r,v]

def slice (O:Finset K) (r:L) : Finset F := (O.filter (fun x=> lane x=r)).image site
theorem mem_slice {O:Finset K} {r:L} {v:F} : v∈slice O r ↔ make r v∈O := by
  constructor
  · intro h
    obtain ⟨x,hx,e⟩:=mem_image.mp h
    obtain ⟨ho,eq⟩:=mem_filter.mp hx
    simpa [←eq,←e,make_lane_site] using ho
  · intro h
    exact mem_image.mpr ⟨make r v,mem_filter.mpr ⟨h,lane_make ..⟩,site_make ..⟩

theorem slice_card (O:Finset K) (r:L) : (slice O r).card=(O.filter (fun x=> lane x=r)).card := by
  apply card_image_of_injOn
  intro x hx y hy h
  exact same ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) h

theorem member_slice {O:Finset K} {x:K} (mem:x∈O) : site x∈slice O (lane x) := by
  rw [mem_slice,make_lane_site];exact mem
end ToroidalSide54Lane

namespace Toroidal54Execute
open Finset ToroidalSide54Lane ToroidalThreeHorizontal
variable {I:Type*} [DecidableEq I]

def Clear (R:I→Finset K) (s:Finset I) (old:Finset K) : Prop :=
  ∃h:I→K,(∀i∈s,Disjoint old (shift (R i) (h i))) ∧
    ∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))

theorem glue (R : I→Finset K) (s t : Finset I) (old : Finset K) (h : I→K)
    (sep : Disjoint s t)
    (away : ∀i∈s,Disjoint old (shift (R i) (h i)))
    (apart : ∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j)))
    (later : Clear R t (old ∪ s.biUnion (fun i=> shift (R i) (h i)))) :
    Clear R (s∪t) old := by
  classical
  obtain ⟨g,avoid,next⟩ := later
  let combined := fun i=> if i∈s then h i else g i
  have first (i) (hi:i∈s) : combined i=h i := if_pos hi
  have second (i) (hi:i∈t) : combined i=g i :=
    if_neg (fun hs=> disjoint_left.mp sep hs hi)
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

end Toroidal54Execute

namespace ToroidalSide54NineLayers
open Finset ToroidalThreeHorizontal
variable {I : Type*} [DecidableEq I]

def Placed (R:I→Finset K) (s:Finset I) (O:Finset K) (v:L→ℕ) :=
  ∃h:I→K,(∀i∈s,Disjoint O (shift (R i) (h i))) ∧
    (∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
    ∀i∈s,occ9 (shift (R i) (h i))=v

theorem occupancy_grow (O : Finset K) (s:Finset I) (E:I→Finset K) (v:L→ℕ)
    (away:∀i∈s,Disjoint O (E i))
    (apart:∀i∈s,∀j∈s,i≠j→Disjoint (E i) (E j))
    (count:∀i∈s,occ9 (E i)=v) (r:L) :
    occ9 (O∪s.biUnion E) r = occ9 O r+s.card*v r := by
  classical
  let keep (B:Finset K):=B.filter (fun x=> lane x=r)
  have filtered : keep (O∪s.biUnion E)=keep O ∪ s.biUnion (fun i=> keep (E i)) := by
    ext x
    simp only [keep,mem_filter,mem_union,mem_biUnion]
    grind
  have one : Disjoint (keep O) (s.biUnion (fun i=> keep (E i))) := by
    apply disjoint_left.mpr
    intro x old fresh
    obtain ⟨i,hi,inside⟩:=mem_biUnion.mp fresh
    exact disjoint_left.mp (away i hi) (mem_filter.mp old).1 (mem_filter.mp inside).1
  have two : (s:Set I).PairwiseDisjoint (fun i=> keep (E i)) :=
    fun i hi j hj ne => (apart i hi j hj ne).mono (filter_subset _ _) (filter_subset _ _)
  have per (i) (hi:i∈s): (keep (E i)).card=v r :=
    (slice_card (E i) r).symm.trans (congrFun (count i hi) r)
  simp only [occ9,slice_card]
  change (keep (O∪s.biUnion E)).card = (keep O).card+_
  rw [filtered,card_union_of_disjoint one,card_biUnion two,sum_congr rfl per,sum_const,nsmul_eq_mul]
  simp

theorem base_rotate (A:Finset K) (j:Fin 24) (t:L) (ori:∃u,occ9 (shift A u)=base j) :
    ∃u,occ9 (shift A u)=rotate9 j t := by
  obtain ⟨u,eq⟩:=ori
  refine ⟨u+make t 0,?_⟩
  funext r
  rw [←ToroidalLinkedPairs.shift_twice,translated,lane_make,eq]
  rfl

theorem greedy_shapes (R:I→Finset K) (s:Finset I) (O:Finset K) (v:L→ℕ)
    (orients:∀i∈s,∃u,occ9 (shift (R i) u)=v)
    (room:∀m < s.card,(∑u,(occ9 O u+m*v u)*v u)<6) : Placed R s O v := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp,by simp,by simp⟩
  | @insert i s ne ih =>
    have lt : s.card<(insert i s).card := by simp [ne]
    obtain ⟨h,away,apart,layers⟩:=ih (fun j hj=> orients j (mem_insert_of_mem hj))
      (fun m hm=> room m (hm.trans lt))
    let O':=O∪s.biUnion (fun j=> shift (R j) (h j))
    have grow (r:L):occ9 O' r=occ9 O r+s.card*v r:=occupancy_grow O s _ v away apart layers r
    obtain ⟨q,shape⟩:=orients i (mem_insert_self ..)
    obtain ⟨w,clear,total⟩:=place_dot O' (shift (R i) q) 0 (by
      simp only [sub_zero,shape,grow];exact room _ lt)
    have newLayers : occ9 (shift (R i) (q+w))=v := by
      rw [←ToroidalLinkedPairs.shift_twice]
      funext r
      have c:=congrFun total r
      rw [sum_occ9 _ _ clear,sub_zero,shape] at c
      exact Nat.add_left_cancel c
    rw [ToroidalLinkedPairs.shift_twice] at clear
    let f:=Function.update h i (q+w)
    have eqOld (j) (hj:j∈s):f j=h j:=by
      have diff:j≠i:=fun e=> ne (e ▸ hj)
      simp [f,diff]
    have newAway : Disjoint O (shift (R i) (q+w)):=clear.mono_left subset_union_left
    have newApart (j) (hj:j∈s):Disjoint (shift (R j) (h j)) (shift (R i) (q+w)):=
      clear.mono_left ((subset_biUnion_of_mem (fun j=> shift (R j) (h j)) hj).trans subset_union_right)
    refine ⟨f,?_,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simpa [f] using newAway
      · rw [eqOld j hj];exact away j hj
    · intro j hj l hl neq
      by_cases ji:j=i
      · subst j
        have hi':l∈s:=(mem_insert.mp hl).resolve_left (Ne.symm neq)
        rw [eqOld l hi'];simpa [f] using (newApart l hi').symm
      · have jo:j∈s:=(mem_insert.mp hj).resolve_left ji
        by_cases li:l=i
        · subst l
          rw [eqOld j jo];simpa [f] using newApart j jo
        · have lo:l∈s:=(mem_insert.mp hl).resolve_left li
          rw [eqOld j jo,eqOld l lo];exact apart j jo l lo neq
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simpa [f] using newLayers
      · rw [eqOld j hj];exact layers j hj

end ToroidalSide54NineLayers

namespace ToroidalCrossLayer
open Finset
variable {I G : Type*} [DecidableEq I] [AddCommGroup G]

omit [DecidableEq I] [AddCommGroup G] in
/-- Within a union of components, exchange the two injective endpoints. -/
private theorem flip_injective (s : Finset I) (a b : I→G) (C : Set G) [DecidablePred (·∈C)]
    (ai : Set.InjOn a (s : Set I)) (bi : Set.InjOn b (s : Set I))
    (same : ∀j∈s, (a j∈C ↔ b j∈C)) :
    Set.InjOn (fun j => if a j∈C then b j else a j) (s : Set I) := by
  intro i hi j hj eq
  by_cases li : a i∈C <;> by_cases lj : a j∈C
  · exact bi hi hj (by simpa [li,lj] using eq)
  · have hit : b i=a j := by simpa [li,lj] using eq
    exact (lj (hit ▸ (same i hi).mp li)).elim
  · have hit : a i=b j := by simpa [li,lj] using eq
    exact (li (hit.symm ▸ (same j hj).mp lj)).elim
  · exact ai hi hj (by simpa [li,lj] using eq)

omit [AddCommGroup G] in
private theorem insert_injective (s : Finset I) (i : I) (a : I→G) (v : G)
    (ai : Set.InjOn a (s : Set I)) (apart : ∀j∈s, a j≠v) :
    Set.InjOn (Function.update a i v) ((insert i s : Finset I) : Set I) := by
  classical
  intro j hj k hk eq
  by_cases h:j=i <;> by_cases h':k=i
  · exact h.trans h'.symm
  · subst j
    exact (apart k ((mem_insert.mp hk).resolve_left h')
      (by simpa [Function.update_of_ne h'] using eq.symm)).elim
  · subst k
    exact (apart j ((mem_insert.mp hj).resolve_left h)
      (by simpa [Function.update_of_ne h] using eq)).elim
  · exact ai ((mem_insert.mp hj).resolve_left h) ((mem_insert.mp hk).resolve_left h')
      (by simpa [Function.update_of_ne h,Function.update_of_ne h'] using eq)

/-- Two unused permitted target positions suffice for one augmentation. -/
private theorem augment (s : Finset I) (i : I) (d x : I→G) (L : Set G)
    (xi : Set.InjOn x (s : Set I)) (yi : Set.InjOn (fun j => x j+d j) (s : Set I))
    (legal : ∀j∈s, x j+d j∈L)
    (u v : G) (ne : u≠v) (lu : u∈L) (lv : v∈L)
    (hu : ∀j∈s, x j+d j≠u) (hv : ∀j∈s, x j+d j≠v) :
    ∃X : I→G, Set.InjOn X ((insert i s : Finset I) : Set I) ∧
      Set.InjOn (fun j => X j+d j) ((insert i s : Finset I) : Set I) ∧
      ∀j∈insert i s, X j+d j∈L := by
  classical
  let h:=u+v-d i
  let q:=h-v
  let w:=h-u
  let b (j : I) := h-(x j+d j)
  let E (z t : G) := ∃j∈s, x j=z ∧ b j=t
  let C : Set G := {z | Relation.ReflTransGen E q z}
  have bi : Set.InjOn b (s : Set I) := by
    intro j hj k hk eq
    exact yi hj hk (sub_right_inj.mp eq)
  have nq (j : I) (hj:j∈s) : b j≠q := fun e => hv j hj (sub_right_inj.mp e)
  have nw (j : I) (hj:j∈s) : b j≠w := fun e => hu j hj (sub_right_inj.mp e)
  have root : q∈C := Relation.ReflTransGen.refl
  have origin (z : G) (hz:z∈C) : z=q ∨ ∃j∈s, b j=z ∧ x j∈C := by
    rcases Relation.ReflTransGen.cases_tail hz with e|⟨y,reach,j,hj,ax,bz⟩
    · exact Or.inl e
    · exact Or.inr ⟨j,hj,bz,ax.symm ▸ reach⟩
  have outside : w∉C := by
    intro mem
    rcases origin w mem with e|⟨j,hj,e,_⟩
    · exact ne (sub_right_inj.mp e)
    · exact nw j hj e
  have component (j : I) (hj:j∈s) : x j∈C ↔ b j∈C := by
    constructor
    · intro reach
      exact Relation.ReflTransGen.tail reach ⟨j,hj,rfl,rfl⟩
    · intro reach
      rcases origin _ reach with e|⟨k,hk,eq,hit⟩
      · exact (nq j hj e).elim
      · exact bi hk hj eq ▸ hit
  let a' (j : I) := if x j∈C then b j else x j
  let b' (j : I) := if x j∈C then x j else b j
  have ai' : Set.InjOn a' (s : Set I) := flip_injective s x b C xi bi component
  have bi' : Set.InjOn b' (s : Set I) := by
    apply (flip_injective s b x C bi xi (fun j hj => (component j hj).symm)).congr
    intro j hj
    change (if b j∈C then x j else b j)=(if x j∈C then x j else b j)
    simp only [← component j hj]
  have aq (j : I) (hj:j∈s) : a' j≠q := by
    by_cases member : x j∈C
    · simpa [a',member] using nq j hj
    · simpa [a',member] using (fun e : x j=q => member (e ▸ root))
  have bw (j : I) (hj:j∈s) : b' j≠w := by
    by_cases member : x j∈C
    · simpa [b',member] using (fun e : x j=w => outside (e ▸ member))
    · simpa [b',member] using nw j hj
  have bLegal (j : I) (hj:j∈s) : h-b' j∈L := by
    by_cases member : x j∈C
    · simp only [b',if_pos member]
      rcases origin _ member with e|⟨k,hk,e,_⟩
      · simpa [e,q] using lv
      · simpa [←e,b] using legal k hk
    · simpa [b',member,b] using legal j hj
  let X := Function.update a' i q
  let B := Function.update b' i w
  have opposite (j : I) : h-(X j+d j)=B j := by
    by_cases eq:j=i
    · subst j
      simp only [X,B,Function.update_self]
      dsimp [q,w,h]
      abel
    · simp only [X,B,Function.update_of_ne eq,a',b']
      split_ifs <;> dsimp [b] <;> abel
  refine ⟨X,insert_injective s i a' q ai' aq,?_,?_⟩
  · intro j hj k hk eq
    apply insert_injective s i b' w bi' bw hj hk
    exact (opposite j).symm.trans ((congrArg (fun z : G => h-z) eq).trans (opposite k))
  · intro j hj
    have out : X j+d j=h-B j := by rw [←opposite,sub_sub_cancel]
    rw [out]
    by_cases eq:j=i
    · subst j
      simpa [B,w] using lu
    · simpa [B,Function.update_of_ne eq] using bLegal j ((mem_insert.mp hj).resolve_left eq)

/-- Any k prescribed differences between two copies of an abelian group are
realizable by disjoint edges when the right side permits at least k+1 sites.
The left side is unrestricted. -/
theorem prescribed_in [DecidableEq G] (s : Finset I) (d : I→G) (L : Finset G)
    (room : s.card < L.card) : ∃x : I→G, Set.InjOn x (s : Set I) ∧
      Set.InjOn (fun i=> x i+d i) (s : Set I) ∧ ∀i∈s, x i+d i∈L := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _=>0,by simp,by simp,by simp⟩
  | @insert i s fresh ih =>
    have size : s.card+1 < L.card := by simpa [fresh] using room
    obtain ⟨x,xi,yi,legal⟩ := ih (by omega)
    let Y:=s.image (fun j=> x j+d j)
    have yl : Y⊆L := by
      intro z hz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      exact legal j hj
    have two : 1<(L\Y).card := by
      rw [card_sdiff_of_subset yl]
      have gap : Y.card ≤ s.card := card_image_le
      omega
    obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp two
    have outside (z) (hz:z∈L\Y) (j) (hj:j∈s) : x j+d j≠z :=
      fun eq => (mem_sdiff.mp hz).2 (eq ▸ mem_image_of_mem _ hj)
    exact augment s i d x (L : Set G) xi yi legal u v ne
      (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1 (outside u hu) (outside v hv)

/-- The partial prescribed-differences theorem on two empty layers. -/
theorem prescribed [Fintype G] [DecidableEq G] (s : Finset I) (d : I→G)
    (room : s.card < Fintype.card G) :
    ∃x : I→G, Set.InjOn x (s : Set I) ∧ Set.InjOn (fun i=> x i+d i) (s : Set I) := by
  obtain ⟨x,l,r,_⟩ := prescribed_in s d univ (by simpa using room)
  exact ⟨x,l,r⟩

end ToroidalCrossLayer

namespace ToroidalCrossLayer
open Finset

/-- A dummy pair reserves one prescribed start and one prescribed end. -/
theorem avoid_two {G I : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    [DecidableEq I] (s : Finset I) (d : I → G) (a b : G)
    (room : s.card+1 < Fintype.card G) :
    ∃x : I → G, Set.InjOn x (s : Set I) ∧ Set.InjOn (fun i=> x i+d i) (s : Set I) ∧
      ∀i∈s, x i≠a ∧ x i+d i≠b := by
  classical
  let D : Option I → G := fun j=> j.elim (b-a) d
  obtain ⟨y,li,ri⟩ := prescribed (insertNone s) D (by simpa using room)
  let shift := a-y none
  let x (j : I) := y (some j)+shift
  have right (j : I) : x j+d j=(y (some j)+D (some j))+shift := by
    change (y (some j)+shift)+d j=(y (some j)+d j)+shift
    abel
  have lfix : y none+shift=a := by dsimp [shift]; abel
  have rfix : (y none+D none)+shift=b := by change (y none+(b-a))+(a-y none)=b; abel
  refine ⟨x,?_,?_,?_⟩
  · intro j hj k hk eq
    apply Option.some.inj
    exact li (some_mem_insertNone.mpr hj) (some_mem_insertNone.mpr hk) (add_right_cancel eq)
  · intro j hj k hk eq
    change x j+d j=x k+d k at eq
    rw [right,right] at eq
    apply Option.some.inj
    exact ri (some_mem_insertNone.mpr hj) (some_mem_insertNone.mpr hk) (add_right_cancel eq)
  · intro j hj
    constructor
    · intro eq
      have clash := li (some_mem_insertNone.mpr hj) none_mem_insertNone
        (add_right_cancel (eq.trans lfix.symm))
      cases clash
    · intro eq
      rw [right] at eq
      have clash := ri (some_mem_insertNone.mpr hj) none_mem_insertNone
        (add_right_cancel (eq.trans rfix.symm))
      cases clash

end ToroidalCrossLayer

namespace ToroidalSide54NineLayers
open Finset ToroidalThreeHorizontal
variable {I:Type*} [DecidableEq I]

def Fits (n a b:ℕ) : Prop := n=0 ∨ (a=0 ∧ n+b<6) ∨ (b=0 ∧ n+a<6) ∨
  (a ≤ 1 ∧ b ≤ 1 ∧ n ≤ 4) ∨ a+b+2*(n-1)<6

def Good (s:Finset I) (d:I→F) (A B:Finset F) (x:I→F) : Prop :=
  Set.InjOn x (s:Set I) ∧ Set.InjOn (fun i=> x i+d i) (s:Set I) ∧
    ∀i∈s,x i∉A ∧ x i+d i∉B

private theorem greedy (s:Finset I) (d:I→F) (A B:Finset F)
    (room:A.card+B.card+2*(s.card-1)<6) : ∃x:I→F,Good s d A B x := by
  classical
  induction s using Finset.induction_on with
  | empty=> exact ⟨0,by simp [Good]⟩
  | @insert i s fresh ih=>
    rw [card_insert_of_notMem fresh,Nat.add_sub_cancel] at room
    obtain ⟨x,lr,rr,safe⟩:=ih (by omega)
    let U:=A∪s.image x
    let V:=B∪s.image (fun j=> x j+d j)
    let ban:=U∪V.image (fun v=> v-d i)
    have cu : U.card ≤ A.card+s.card:=(card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
    have cv : V.card ≤ B.card+s.card:=(card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
    have total : ban.card<(univ:Finset F).card := by
      have card : ban.card ≤ U.card+V.card:=(card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
      rw [card_univ,Fintype.card_fin];omega
    obtain ⟨y,_,no⟩:=exists_mem_notMem_of_card_lt_card total
    have u : y∉U := fun h=> no (mem_union_left _ h)
    have v : y+d i∉V := fun h=> no (mem_union_right _ (mem_image.mpr ⟨_,h,add_sub_cancel_right ..⟩))
    let f:=Function.update x i y
    have lx : ∀j∈s,y≠x j:=fun j hj eq=> u (mem_union_right _ (eq ▸ mem_image_of_mem _ hj))
    have rx : ∀j∈s,y+d i≠x j+d j:=fun j hj eq=> v (mem_union_right _ (eq ▸ mem_image_of_mem _ hj))
    refine ⟨f,?_,?_,?_⟩
    · intro j hj l hl eq
      by_cases ji:j=i <;> by_cases li:l=i
      · exact ji.trans li.symm
      · exact False.elim (lx l ((mem_insert.mp hl).resolve_left li) (by simpa [f,ji,li] using eq))
      · exact False.elim (lx j ((mem_insert.mp hj).resolve_left ji) (by simpa [f,ji,li] using eq.symm))
      · exact lr ((mem_insert.mp hj).resolve_left ji) ((mem_insert.mp hl).resolve_left li) (by simpa [f,ji,li] using eq)
    · intro j hj l hl eq
      by_cases ji:j=i <;> by_cases li:l=i
      · exact ji.trans li.symm
      · exact False.elim (rx l ((mem_insert.mp hl).resolve_left li) (by simpa [f,ji,li] using eq))
      · exact False.elim (rx j ((mem_insert.mp hj).resolve_left ji) (by simpa [f,ji,li] using eq.symm))
      · exact rr ((mem_insert.mp hj).resolve_left ji) ((mem_insert.mp hl).resolve_left li) (by simpa [f,ji,li] using eq)
    · intro j hj;by_cases ji:j=i
      · subst j
        simpa [f] using And.intro (fun h : y∈A=> u (mem_union_left _ h)) (fun h : y+d i∈B=> v (mem_union_left _ h))
      · simpa [f,ji] using safe j ((mem_insert.mp hj).resolve_left ji)

theorem choose (s:Finset I) (d:I→F) (A B:Finset F) (room:Fits s.card A.card B.card) :
    ∃x:I→F,Good s d A B x := by
  classical
  rcases room with nil|⟨a,cap⟩|⟨b,cap⟩|⟨la,lb,cap⟩|rough
  · have e:=card_eq_zero.mp nil;subst s;exact ⟨0,by simp [Good]⟩
  · have e:=card_eq_zero.mp a;subst A
    obtain ⟨x,xi,yi,free⟩:=ToroidalCrossLayer.prescribed_in s d Bᶜ (by rw [card_compl,Fintype.card_fin];omega)
    exact ⟨x,xi,yi,fun i hi=>⟨by simp,mem_compl.mp (free i hi)⟩⟩
  · have e:=card_eq_zero.mp b;subst B
    obtain ⟨y,yi,xi,free⟩:=ToroidalCrossLayer.prescribed_in s (fun j=> - d j) Aᶜ (by rw [card_compl,Fintype.card_fin];omega)
    refine ⟨fun j=> y j+ -d j,xi,by simpa using yi,fun i hi=>⟨mem_compl.mp (free i hi),by simp⟩⟩
  · obtain ⟨a,ha⟩:=Finset.card_le_one_iff_subset_singleton.mp la
    obtain ⟨b,hb⟩:=Finset.card_le_one_iff_subset_singleton.mp lb
    obtain ⟨x,xi,yi,free⟩:=ToroidalCrossLayer.avoid_two s d a b (by rw [Fintype.card_fin];omega)
    exact ⟨x,xi,yi,fun i hi=>⟨fun mem=>(free i hi).1 (mem_singleton.mp (ha mem)),fun mem=>(free i hi).2 (mem_singleton.mp (hb mem))⟩⟩
  · exact greedy s d A B rough

end ToroidalSide54NineLayers

namespace ToroidalSide54NineLayers
open Finset ToroidalThreeHorizontal
variable {I:Type*} [DecidableEq I]

def pairAt (a b r:L) : ℕ := (if r=a then 1 else 0)+(if r=b then 1 else 0)

private theorem lane_sum (A:Finset K) : (∑r,occ9 A r)=A.card := by
  simp only [occ9,slice_card]
  simpa using sum_card_fiberwise_eq_card_filter A (univ:Finset L) lane

private theorem two_points {a b:L} (different:a≠b) (A:Finset K) (sh:occ9 A=pairAt a b) :
    ∃ x y:F,A={make a x,make b y} := by
  have one (r:L) (h:r=a ∨ r=b) : (slice A r).card=1 := by
    change occ9 A r=1
    rcases h with rfl|rfl <;> simp [sh,pairAt,different,different.symm]
  obtain ⟨x,hx⟩:=card_eq_one.mp (one a (Or.inl rfl))
  obtain ⟨y,hy⟩:=card_eq_one.mp (one b (Or.inr rfl))
  have ax : make a x∈A:=mem_slice.mp (hx ▸ mem_singleton_self _)
  have byy : make b y∈A:=mem_slice.mp (hy ▸ mem_singleton_self _)
  have ne : make a x≠make b y:=fun e=> different (by simpa only [lane_make] using congrArg lane e)
  have mass : A.card=2:=by rw [←lane_sum,sh];simp [pairAt,Finset.sum_add_distrib]
  refine ⟨x,y,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · exact insert_subset ax (singleton_subset_iff.mpr byy)
  · simp [ne,mass]

theorem cross_realize (R:I→Finset K) (s:Finset I) (O:Finset K) (a b:L) (different:a≠b)
    (orients:∀i∈s,∃u,occ9 (shift (R i) u)=pairAt a b)
    (fits:fits9 s.card (occ9 O a) (occ9 O b)) : Placed R s O (pairAt a b) := by
  classical
  have form (i:I) : ∃(q:K)(x y:F),i∈s→shift (R i) q={make a x,make b y} ∧
      occ9 (shift (R i) q)=pairAt a b := by
    by_cases hi:i∈s
    · obtain ⟨q,eq⟩:=orients i hi
      obtain ⟨x,y,h⟩:=two_points different _ eq
      exact ⟨q,x,y,fun _=>⟨h,eq⟩⟩
    · exact ⟨0,0,0,fun e=> False.elim (hi e)⟩
  choose q l r rep using form
  let D:=fun i=> r i-l i
  obtain ⟨x,xi,yi,safe⟩:=choose s D (slice O a) (slice O b) fits
  let h:=fun i=> q i+spin (x i-l i)
  have placed (i) (hi:i∈s) : shift (R i) (h i)={make a (x i),make b (x i+D i)} := by
    rw [show h i=q i+spin (x i-l i) from rfl,←ToroidalLinkedPairs.shift_twice,(rep i hi).1]
    simp only [shift,map_insert,map_singleton,Equiv.toEmbedding_apply,Equiv.coe_addRight,make_spin]
    rw [show l i+(x i-l i)=x i by abel, show r i+(x i-l i)=x i+D i by dsimp [D]; abel]
  have split (u v:F):make a u≠make b v := by
    intro e
    exact different (by simpa only [lane_make] using congrArg lane e)
  refine ⟨h,?_,?_,?_⟩
  · intro i hi;rw [placed i hi];apply disjoint_left.mpr;intro z hz mem
    rcases mem_insert.mp mem with eq|eq
    · exact (safe i hi).1 (mem_slice.mpr (eq ▸ hz))
    · exact (safe i hi).2 (mem_slice.mpr ((mem_singleton.mp eq) ▸ hz))
  · intro i hi j hj ne;rw [placed i hi,placed j hj]
    apply disjoint_left.mpr;intro z hz hz'
    simp only [mem_insert,mem_singleton] at hz hz'
    rcases hz with hz|hz <;> rcases hz' with hz'|hz'
    · exact ne (xi hi hj (by simpa only [site_make] using congrArg site (hz.symm.trans hz')))
    · exact split _ _ (hz.symm.trans hz')
    · exact split _ _ (hz'.symm.trans hz)
    · exact ne (yi hi hj (by simpa only [site_make] using congrArg site (hz.symm.trans hz')))
  · intro i hi
    funext t
    rw [show h i=q i+spin (x i-l i) from rfl,←ToroidalLinkedPairs.shift_twice,translated,spin,
        lane_make,sub_zero,(rep i hi).2]
end ToroidalSide54NineLayers

namespace ToroidalSide54NineLayers
open Finset ToroidalThreeHorizontal
variable {I:Type*} [DecidableEq I]

private theorem pure_shape : ∀a r:L,rotate9 0 a r=(if r=a then 2 else 0) := by decide +kernel
private theorem cross_shape : ∀j:Fin 24, j.val<5→∀a r:L,
    rotate9 j a r=pairAt a (a+Fin.ofNat 9 j.val) r := by decide +kernel
private theorem cross_ne : ∀j:Fin 24,j.val<5→j≠0→∀a:L,a≠a+Fin.ofNat 9 j.val := by decide +kernel

theorem batch (R:I→Finset K) (s:Finset I) (O:Finset K) (step:Step) (sz:s.card=step.k)
    (orients:∀i∈s,∃u,occ9 (shift (R i) u)=base step.j)
    (ok:allowed9 (occ9 O) step=true) : Placed R s O (rotate9 step.j step.r) := by
  classical
  have atTarget (i) (hi:i∈s):=base_rotate (R i) step.j step.r (orients i hi)
  by_cases pair:step.j.val<5
  · by_cases pure:step.j=0
    · have cap:2*(occ9 O step.r+2*(step.k-1))<6:=by
        simpa only [allowed9,if_pos pair,if_pos pure,decide_eq_true_eq] using ok
      apply greedy_shapes R s O _ atTarget
      intro m hm
      have top:m ≤ step.k-1:=by omega
      rw [pure]
      have atSite (r:L): (occ9 O r+m*rotate9 0 step.r r)*rotate9 0 step.r r=
          if r=step.r then (occ9 O step.r+2*m)*2 else 0 := by
        rw [pure_shape];by_cases e:r=step.r <;> simp [e,Nat.mul_comm]
      rw [sum_congr rfl (fun r _=> atSite r)]
      simp
      omega
    · have form:rotate9 step.j step.r=pairAt step.r (step.r+Fin.ofNat 9 step.j.val):=
        funext (cross_shape _ pair _)
      rw [form] at atTarget ⊢
      apply cross_realize R s O _ _ (cross_ne _ pair pure _) atTarget
      rw [sz]
      simpa only [allowed9,if_pos pair,if_neg pure,decide_eq_true_eq] using ok
  · obtain ⟨one,room⟩:step.k=1 ∧ (∑u,occ9 O u*rotate9 step.j step.r u)<6:=by
      simpa only [allowed9,if_neg pair,decide_eq_true_eq] using ok
    apply greedy_shapes R s O _ atTarget
    intro m hm
    have e:m=0:=by omega
    simpa only [e,zero_mul,add_zero] using room
end ToroidalSide54NineLayers

namespace ToroidalSide54NineLayers
open Finset ToroidalThreeHorizontal
variable {I:Type*} [DecidableEq I]

def hist9 (S:Finset I) (kind:I→Fin 24) (j:Fin 24) := (S.filter (fun i=> kind i=j)).card

private theorem remaining (X B:Finset I) (kind:I→Fin 24) (s:Step)
    (sub:B⊆X.filter (fun i=> kind i=s.j)) (sz:B.card=s.k) :
    hist9 (X\B) kind=consume9 (hist9 X kind) s := by
  funext j
  by_cases e:j=s.j
  · subst j
    have eq:(X\B).filter (fun i=> kind i=s.j)=(X.filter (fun i=> kind i=s.j))\B := by
      ext i; simp only [mem_filter,mem_sdiff]; tauto
    simp only [hist9,consume9,ite_true,eq_self,eq,card_sdiff_of_subset sub,sz]
  · have eq:(X\B).filter (fun i=> kind i=j)=X.filter (fun i=> kind i=j) := by
      ext i
      simp only [mem_filter,mem_sdiff]
      constructor
      · exact fun h=>⟨h.1.1,h.2⟩
      · rintro ⟨hi,tag⟩
        exact ⟨⟨hi,fun b=> e (tag.symm.trans (mem_filter.mp (sub b)).2)⟩,tag⟩
    simp only [hist9,consume9,if_neg e,eq]

private theorem execute_from (R : I→Finset K) (kind:I→Fin 24) (moves:List Step)
    (ids:Finset I) (O:Finset K) (ori:∀i∈ids,∃v,occ9 (shift (R i) v)=base (kind i))
    (ok:run9 (hist9 ids kind) (occ9 O) moves=true) : Toroidal54Execute.Clear R ids O := by
  classical
  induction moves generalizing ids O with
  | nil =>
    have none : ∀j,hist9 ids kind j=0:=of_decide_eq_true ok
    have empty:ids=∅:=by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have eq:=card_eq_zero.mp (none (kind i))
      have mem:i∈ids.filter (fun j=> kind j=kind i):=mem_filter.mpr ⟨hi,rfl⟩
      rw [eq] at mem
      exact notMem_empty _ mem
    subst ids;exact ⟨0,by simp,by simp⟩
  | cons step rest ih =>
    obtain ⟨⟨⟨_,cap⟩,permit⟩,tail⟩:=show
      ((0 < step.k ∧ step.k ≤ hist9 ids kind step.j) ∧ allowed9 (occ9 O) step=true) ∧
      run9 (consume9 (hist9 ids kind) step) (advance9 (occ9 O) step) rest=true
      by simpa only [run9,Bool.and_eq_true,decide_eq_true_eq] using ok
    obtain ⟨B,sub,sz⟩:=exists_subset_card_eq cap
    have inside:B⊆ids:=fun i hi=>(mem_filter.mp (sub hi)).1
    obtain ⟨h,away,apart,count⟩:=batch R B O step sz (fun i hi=> by
      simpa only [(mem_filter.mp (sub hi)).2] using ori i (inside hi)) permit
    let next:=O∪ B.biUnion (fun i=> shift (R i) (h i))
    have grow:occ9 next=advance9 (occ9 O) step:=funext fun r=> by
      rw [occupancy_grow O B _ _ away apart count r,sz];rfl
    have rem:=remaining ids B kind step sub sz
    have tailOK:run9 (hist9 (ids\B) kind) (occ9 next) rest=true:=by rwa [rem,grow]
    have fin:=ih (ids\B) next (fun i hi=> ori i (mem_sdiff.mp hi).1) tailOK
    have glue:=Toroidal54Execute.glue R B (ids\B) O h
      (disjoint_left.mpr (fun i hb hr=>(mem_sdiff.mp hr).2 hb)) away apart fin
    rwa [union_sdiff_of_subset inside] at glue

theorem execute (R : I→Finset K) (ids:Finset I) (kind:I→Fin 24)
    (orient:∀i∈ids,∃v,occ9 (shift (R i) v)=base (kind i)) (moves:List Step)
    (ok:run9 (fun j=>(ids.filter (fun i=> kind i=j)).card) 0 moves=true) :
    ToroidalLinkedPairs.joint R ids := by
  have zero:occ9 ∅=0:=by funext r;simp [occ9,slice]
  obtain ⟨h,_,apart⟩:=execute_from R kind moves ids ∅ orient (by rw [zero];exact ok)
  exact ⟨h,apart⟩
end ToroidalSide54NineLayers

namespace N54Physical
open Finset
theorem execute_native :
  let base:Fin 24→Fin 9→ℕ := fun (j:Fin 24) (r:Fin 9) => (![2,5,17,65,257,196608,132096,67584,66576,98304,135168,70656,82176,66048,66624,147456,73728,82944,131328,66816,69696,86016,69888,81984] j:ℕ)/4^r.val%4
  let norm := fun (R:Fin 54→Finset (Fin 54)) (U:Finset (Fin 54)) (c:Fin 54→Fin 24) =>
    ∀i∈U,∃v:Fin 54,∀r:Fin 9,
      (((R i).map (Equiv.addRight v).toEmbedding).filter (fun x=> Fin.ofNat 9 x.val=r)).card=base (c i) r
  let move := fun (s:Fin 24×Fin 9×ℕ) (next:(Fin 24→ℕ)→(Fin 9→ℕ)→Bool) (h:Fin 24→ℕ) (o:Fin 9→ℕ) =>
    let j:=s.1
    let r:=s.2.1
    let k:=s.2.2
    let a:=o r
    let b:=o (r+Fin.ofNat 9 j.val)
    let v:=fun u:Fin 9 => base j (u-r)
    let fits:=k=0 ∨ (a=0 ∧ k+b<6) ∨ (b=0 ∧ k+a<6) ∨ (a ≤ 1 ∧ b ≤ 1 ∧ k ≤ 4) ∨ a+b+2*(k-1)<6
    decide (0 < k ∧ k ≤ h j) && (if j.val<5 then
      if j=0 then decide (2*(a+2*(k-1))<6) else decide fits
      else decide (k=1 ∧ (∑u,o u*v u)<6)) &&
      next (fun i => if i=j then h i-k else h i) (fun u => o u+k*v u)
  ∀(R:Fin 54→Finset (Fin 54)) (U:Finset (Fin 54)) (c:Fin 54→Fin 24),
  norm R U c →
  (∃ss:List (Fin 24×Fin 9×ℕ),ss.foldr move (fun (h:Fin 24→ℕ) (_:Fin 9→ℕ) => decide (∀j,h j=0)) (fun j:Fin 24=>(U.filter (fun i=> c i=j)).card) 0=true) →
  ∃w:Fin 54→Fin 54,∀i∈U,∀j∈U,i≠j→Disjoint
    ((R i).map (Equiv.addRight (w i)).toEmbedding) ((R j).map (Equiv.addRight (w j)).toEmbedding) := by
  dsimp only
  intro R U c ori permits
  have got:= (normal_iff R U c).mp ori
  obtain ⟨ss,valid⟩:=(N54Numeric.accept_iff (fun j=>(U.filter (fun i=> c i=j)).card)).mp permits
  exact ToroidalSide54NineLayers.execute R U c got ss valid
end N54Physical

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := N54Physical.execute_native
