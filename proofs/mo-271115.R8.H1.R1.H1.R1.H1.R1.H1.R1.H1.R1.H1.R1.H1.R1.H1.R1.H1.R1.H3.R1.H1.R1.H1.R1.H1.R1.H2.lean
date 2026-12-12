import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Place the four specified row families outside the 34 exceptional counts.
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

namespace ToroidalSide54OneSchedule
structure Step where
  a : Fin 3
  b : Fin 3
  k : ℕ

def pattern (t r : Fin 3) : ℕ :=
  if t=0 then (if r=0 then 3 else 0)
  else if t=1 then (if r=0 then 2 else if r=1 then 1 else 0)
  else 1

def pure_room (k b : ℕ) : Prop :=
  (b ≤ 1 ∧ k ≤ 7) ∨ (b=2 ∧ k ≤ 5) ∨ (b=3 ∧ k ≤ 4) ∨ 2*(b+2*(k-1)) < 18

def cross_room (k a b : ℕ) : Prop :=
  (a=0 ∧ k+b < 18) ∨ (b=0 ∧ k+a < 18) ∨ (a ≤ 1 ∧ b ≤ 1 ∧ k ≤ 16) ∨
    a+b+2*(k-1) < 18

instance (k b : ℕ) : Decidable (pure_room k b) := by unfold pure_room; infer_instance
instance (k a b : ℕ) : Decidable (cross_room k a b) := by unfold cross_room; infer_instance

def advance (o : Fin 3 → ℕ) (s : Step) (r : Fin 3) : ℕ :=
  o r + (if r=s.a then s.k else 0) + (if r=s.b then s.k else 0)

def run (occ : Fin 3 → ℕ) (p c : ℕ) : List Step → Bool
  | [] => decide (p=0 ∧ c=0)
  | s::rest =>
    if s.a=s.b then
      decide (0 < s.k ∧ s.k ≤ p ∧ pure_room s.k (occ s.a)) &&
        run (advance occ s) (p-s.k) c rest
    else
      decide (s.a < s.b ∧ 0 < s.k ∧ s.k ≤ c ∧ cross_room s.k (occ s.a) (occ s.b)) &&
        run (advance occ s) p (c-s.k) rest
end ToroidalSide54OneSchedule


namespace Toroidal54Inter
open ToroidalSide54OneSchedule
abbrev J := Fin 6
abbrev L := Fin 3
structure Action where
  kind : J
  rot : L
  k : ℕ

def shape (j:J) : L→ℕ :=
  match j.val with
  | 0 => ![2,0,0]
  | 1 => ![1,1,0]
  | 2 => ![3,0,0]
  | 3 => ![2,1,0]
  | 4 => ![2,0,1]
  | _ => ![1,1,1]

def shifted (a:Action) (u:L) : ℕ := shape a.kind (u-a.rot)
def advance3 (o:L→ℕ) (a:Action) (u:L) : ℕ := o u+a.k*shifted a u
def remove3 (q:J→ℕ) (a:Action) (j:J) : ℕ :=
  if j=a.kind then q j-a.k else q j
def allowed (o:L→ℕ) (a:Action) : Prop :=
  if a.kind=0 then pure_room a.k (o a.rot)
  else if a.kind=1 then cross_room a.k (o a.rot) (o (a.rot+1))
  else a.k=1 ∧ (∑u:L,o u*shifted a u)<18

instance (o:L→ℕ) (a:Action) : Decidable (allowed o a) := by
  unfold allowed
  split <;> first | infer_instance | split <;> infer_instance

def run3 (o:L→ℕ) (q:J→ℕ) : List Action→Bool
  | [] => decide (∀j,q j=0)
  | a::rest => decide (0 < a.k ∧ a.k ≤ q a.kind ∧ allowed o a) &&
      run3 (advance3 o a) (remove3 q a) rest
end Toroidal54Inter

namespace Toroidal54CoarseCover
open Toroidal54Inter

def exceptions : List (List ℕ) := [
  [4,9,0,0,0,3],
  [3,10,0,0,0,3],
  [2,11,0,0,0,3],
  [1,12,0,0,0,3],
  [0,13,0,0,0,3],
  [1,12,0,0,1,2],
  [0,13,0,0,1,2],
  [0,13,0,0,2,1],
  [1,12,0,1,0,2],
  [0,13,0,1,0,2],
  [0,13,0,1,1,1],
  [0,13,0,2,0,1],
  [0,13,1,0,0,2],
  [11,0,0,0,0,4],
  [10,1,0,0,0,4],
  [3,8,0,0,0,4],
  [2,9,0,0,0,4],
  [1,10,0,0,0,4],
  [0,11,0,0,0,4],
  [0,11,0,0,1,3],
  [0,11,0,0,2,2],
  [0,11,0,0,3,1],
  [0,11,0,1,0,3],
  [0,11,0,1,1,2],
  [0,11,0,1,2,1],
  [0,11,0,2,0,2],
  [0,11,0,2,1,1],
  [0,11,0,3,0,1],
  [0,11,1,0,0,3],
  [0,11,1,0,1,2],
  [0,11,1,1,0,2],
  [0,11,1,1,1,1],
  [0,11,2,0,0,2],
  [9,0,0,0,0,5],
  [8,1,0,0,0,5],
  [7,2,0,0,0,5],
  [6,3,0,0,0,5],
  [2,7,0,0,0,5],
  [1,8,0,0,0,5],
  [0,9,0,0,0,5],
  [9,0,0,0,1,4],
  [0,9,0,0,1,4],
  [0,9,0,0,2,3],
  [9,0,0,1,0,4],
  [0,9,0,1,0,4],
  [0,9,0,1,1,3],
  [0,9,0,1,2,2],
  [0,9,0,2,0,3],
  [0,9,0,2,1,2],
  [9,0,1,0,0,4],
  [0,9,1,0,0,4],
  [0,9,1,0,1,3],
  [0,9,1,1,0,3],
  [9,0,5,0,0,0],
  [8,1,5,0,0,0],
  [7,0,0,0,0,6],
  [6,1,0,0,0,6],
  [2,5,0,0,0,6],
  [1,6,0,0,0,6],
  [0,7,0,0,0,6],
  [7,0,0,0,1,5],
  [6,1,0,0,1,5],
  [0,7,0,0,1,5],
  [0,7,0,0,2,4],
  [7,0,0,1,0,5],
  [6,1,0,1,0,5],
  [0,7,0,1,0,5],
  [7,0,0,1,1,4],
  [0,7,0,1,1,4],
  [0,7,0,2,0,4],
  [7,0,1,0,0,5],
  [6,1,1,0,0,5],
  [0,7,1,0,0,5],
  [7,0,5,0,0,1],
  [7,0,6,0,0,0],
  [6,1,6,0,0,0],
  [1,6,6,0,0,0],
  [0,7,6,0,0,0]]
def Exceptional (h:Fin 6→ℕ) : Prop := List.ofFn h∈exceptions
instance (h:Fin 6→ℕ) : Decidable (Exceptional h) := by unfold Exceptional;infer_instance
def Fits (h:Fin 6→ℕ) : Prop := (∃steps,run3 (fun _=>0) h steps=true) ∨ Exceptional h

def decode : ℕ→ℕ→List Action
  | 0,_ => []
  | fuel+1,w => if w=0 then [] else
    ⟨Fin.ofNat 6 ((w%512)%8),Fin.ofNat 3 ((w>>>3)%4),(w>>>5)%16⟩ :: decode fuel (w>>>9)
def atRow (n c t0 t1 t2 t3:ℕ) : Fin 6→ℕ := ![n-c,c,t0,t1,t2,t3]
def Row (n t0 t1 t2 t3:ℕ) : Prop := ∀c:ℕ,c ≤ n → Fits (atRow n c t0 t1 t2 t3)
def check (h:Fin 6→ℕ) (w:ℕ) : Bool :=
  if w=0 then decide (List.ofFn h∈exceptions) else run3 (fun _=>0) h (decode 20 w)
theorem row_ok {n t0 t1 t2 t3:ℕ} (words:List ℕ)
    (pass:(List.range (n+1)).all (fun c=> check (atRow n c t0 t1 t2 t3) (words[c]?.getD 0))=true) :
    Row n t0 t1 t2 t3 := by
  intro c hc
  have ok:=List.all_eq_true.mp pass c (List.mem_range.mpr (by omega))
  unfold check at ok
  split at ok
  · exact Or.inr (of_decide_eq_true ok)
  · exact Or.inl ⟨_,ok⟩
end Toroidal54CoarseCover

namespace Toroidal54CoarseCover
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row30003 : Row 13 0 0 0 3 := by
  apply row_ok [0x12088128944aa0,0x280a46088128944aa0,0x1409288128944aa0,0x30148c45288128944aa0,0x30248c45268128944aa0,0x30348c45248128944aa0,0x6029141a44229128944aa0,0x6069188a05241128944a80,0x602914124a261300944a25,0x0,0x0,0x0,0x0,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row30012 : Row 13 0 0 1 2 := by
  apply row_ok [0x6034540944ae0,0x5234540944ae0,0x9234440944ae0,0xc090691a0944ae0,0xc050891a0944ae0,0x50a91a0944ae0,0xc91a0944ae0,0x2a46831108944ac0,0x6029140a4685112894c081,0x30148a06871129004aa1,0x6051101a44228128b04a81,0x30389a44228128b04a81,0x0,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row30021 : Row 13 0 0 2 1 := by
  apply row_ok [0xa0344409468e0,0xc052344409468e0,0xc092681a09468e0,0xc090691a09468e0,0x140a460691a09468e0,0x50a91a09468e0,0x152341089468e0,0x15234288b04ac0,0x50148d050511290058a1,0xc062201812468211409458a1,0x30148a068711288048c1,0x303892468211409458a1,0x30389a44229128b05881,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row30030 : Row 13 0 0 3 0 := by
  apply row_ok [0xa0881a0d068e0,0xc052881a0d068e0,0xc092681a0d068e0,0x28148c050491a0d068e0,0x1412460491a0d068e0,0x50a91a0d068e0,0x15234188b068e0,0x92341a0d142c0,0xa0291a0d050311090058a1,0xa0291a0a0a221100b048a1,0x6029140c0e221120b048a1,0x6029140d0a2211889048c1,0x181a4e221120b048a1,0x1a6844824]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row30102 : Row 13 0 1 0 2 := by
  apply row_ok [0x502b580944ae0,0x522b580944ae0,0x922b480944ae0,0xa0a069158944ae0,0xa06089158944ae0,0x60a9158944ae0,0xc9158944ae0,0x2a45631108944ac0,0x30248a0a22b12894c081,0x30188806669129204aa1,0x6049141c442201288c4a81,0x30349c442201288c4a81,0x0,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row30111 : Row 13 0 1 1 1 := by
  apply row_ok [0xa0344409456e0,0xc052344409456e0,0xa468314409456e0,0x180a490491a09456e0,0xc050891a09456e0,0x22468311409456e0,0x152341889456e0,0x15234208cc4ac0,0x6031100c092341292046a1,0x30148a068511989480c1,0x6029140c0e2211209446a1,0x30248a0e2211209446a1,0x181a4e2211209446a1,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row30120 : Row 13 0 1 2 0 := by
  apply row_ok [0xa0341a0cd10e0,0xc052341a0cd10e0,0xc092681a0d056e0,0x180a490491a0d056e0,0x140a460691a0d056e0,0xa11234188d056e0,0x112341a14456e0,0x9234158d142c0,0x502888068341092046a1,0x6031100cc5234108d090c1,0x6029140d0a2211988048c1,0x30349446621100b048a1,0x1812468712089046a1,0xd88b05823]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row30201 : Row 13 0 2 0 1 := by
  apply row_ok [0x902b4809456e0,0xa0522b4809456e0,0xa092701589456e0,0xa0a0691589456e0,0x180a450691589456e0,0x60a91589456e0,0x1522b1889456e0,0x1522b208cc4ac0,0x50188cc40491292046a1,0xc052281814466211009446a1,0x30188806669128a056c1,0x303494466211009446a1,0x30349c442311288c4681,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row30210 : Row 13 0 2 1 0 := by
  apply row_ok [0xa034198ad10e0,0xc05234198ad10e0,0xa09270158d056e0,0x140a4a049158d056e0,0x180a45069158d056e0,0xc1122b108d056e0,0x15234108cc56e0,0x9234158ad42c0,0xa0311988052341092046a1,0x6029140d06233108cc80c1,0x6031100cc92211a0a056c1,0x303892468211408c56a1,0x181a4a2332089046a1,0xd488c5823]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row30300 : Row 13 0 3 0 0 := by
  apply row_ok [0x9090158ac56e0,0xa05290158ac56e0,0xa09270158ac56e0,0x30148a06049158ac56e0,0x181245049158ac56e0,0x60a9158ac56e0,0x1522b108cc56e0,0x922b158cd42c0,0xa029198cc40291092046a1,0xa0311988092211408c56a1,0x6031100c0d2211588c56a1,0x6031100cc9221148ac56c1,0x181c4d2211588c56a1,0x15ec44623]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row31002 : Row 13 1 0 0 2 := by
  apply row_ok [0x6032540944ae0,0x5232540944ae0,0x9232440944ae0,0xd270150944ae0,0xa089150944ae0,0x60a9150944ae0,0xc9150944ae0,0x2a4622a108944ac0,0x602918120e225100884a81,0x28148c06471129004aa1,0x6029140c0e2211289444a1,0x30248a0e2211289444a1,0x181a4e2211289444a1,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row31011 : Row 13 1 0 1 1 := by
  apply row_ok [0x60325409468e0,0x64295409468e0,0x64494409468e0,0xa0a0691509468e0,0x180a450691509468e0,0x60a91509468e0,0x152211909468e0,0x22468511089454c0,0xa0291a0a0a225100a044a1,0x20188c064491a09490c1,0x28148c064711288048c1,0x6029140d0a2212889444a1,0x1812468712089444a1,0x190d34225]
  decide +kernel
end Toroidal54CoarseCover

namespace Toroidal54CoarseCover
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row31020 : Row 13 1 0 2 0 := by
  apply row_ok [0x321a0d190e0,0x64291a0d150e0,0x5449160d120e0,0x140a4a0491a0a868e0,0x180a450691a0a868e0,0x50a9190d068e0,0x11234208c868e0,0x92341a0c942c0,0x14052341a0a06221100a044a1,0x4031180c85234108d090c1,0xc052281a14442311008868a1,0x5029180c8a2211889048c1,0x30190d06981,0x32188d06981]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row31101 : Row 13 1 1 0 1 := by
  apply row_ok [0x502a5809456e0,0x54295809456e0,0x54494809456e0,0xc090691909456e0,0x140a460691909456e0,0x50a91909456e0,0x152311509456e0,0x22456511089454c0,0xc05228181446625100a044a1,0x28148c064511989480c1,0x20188c06469128a056c1,0x30248a0a2332089444a1,0x181a4a2332089444a1,0x190cf4225]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row31110 : Row 13 1 1 1 0 := by
  apply row_ok [0x321a0cd90e0,0x64291a0cd50e0,0xa46434188cd10e0,0x30148a06049150d056e0,0x181245049150d056e0,0x60a9150d056e0,0x11234288a856e0,0x922b1a0c942c0,0x1405234140c46621100a044a1,0xa0291a0a0a2211008856a1,0x4031180c892211a0a056c1,0x30248a0e2211208856a1,0x30190d06781,0x190d067a1]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row31200 : Row 13 1 2 0 0 := by
  apply row_ok [0x2a158ada0e0,0x5429158ad60e0,0x6449198ad10e0,0x180a49049158c856e0,0x140a46069158c856e0,0x60a9150ac56e0,0x1122b288a856e0,0x9232158ad42c0,0xa049140cc6621100a044a1,0x5029180c86233108cc80c1,0xc06220199244229140a866a1,0x4031180c89221148ac56c1,0x30190cc6781,0x32148cc6781]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row32001 : Row 13 2 0 0 1 := by
  apply row_ok [0x2a6809454e0,0x54295809454e0,0xc092681909454e0,0x180a490491909454e0,0xc050324489454e0,0x60a91509454e0,0x22462291509454e0,0x224a22a1089454c0,0x1a46451151844aa0,0xa05230191444225100c044a1,0x5029180c8e225100a444a1,0x5029180c8a2212889444a1,0x30190cb0225,0x190cb4225]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row32010 : Row 13 2 0 1 0 := by
  apply row_ok [0x32190d190e0,0xa0522a150d120e0,0xc09268190a868e0,0x180a49049190a868e0,0x140a46069190a868e0,0x60a9150a868e0,0x11241190c868e0,0x9234190c942c0,0x52321a0c9c2a0,0x50148d05071100a844a1,0x6029140d0a2411008864a1,0x18124502a4889044a1,0x30190c86981,0x190c869a1]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row32100 : Row 13 2 1 0 0 := by
  apply row_ok [0x32190cd90e0,0xc05232190ad10e0,0xa09270150c856e0,0x140a4a049150c856e0,0x180a45069150c856e0,0x50a9190c856e0,0x11251150a856e0,0x922b190c942c0,0x5232158c9c2a0,0x6029140c0e233100a844a1,0x6031100cc9241140a864a1,0x28148c06471208cc44a1,0x30190c86781,0x190c867a1]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row33000 : Row 13 3 0 0 0 := by
  apply row_ok [0xa0321922054e0,0xc052321922054e0,0x64491922054e0,0x30148a06049150c854e0,0x181245049150c854e0,0x60a9150c854e0,0xd232388a854e0,0x922a190c942c0,0xa46432288a942a0,0xd232193050022,0x5029180c8a2411008864a1,0x50190cac222,0x30190cb0222,0x190cb4222]
  decide +kernel
end Toroidal54CoarseCover

namespace Toroidal54CoarseCover
theorem tally3 (a b c d:ℕ) (mass:a+b+c+d=3) : Row 13 a b c d := by
  have ha:a ≤ 3:=by omega
  interval_cases a
  · have hb:b ≤ 3:=by omega
    interval_cases b
    · have hc:c ≤ 3:=by omega
      interval_cases c
      · have hd:d=3:=by omega
        subst d
        exact row30003
      · have hd:d=2:=by omega
        subst d
        exact row30012
      · have hd:d=1:=by omega
        subst d
        exact row30021
      · have hd:d=0:=by omega
        subst d
        exact row30030
    · have hc:c ≤ 2:=by omega
      interval_cases c
      · have hd:d=2:=by omega
        subst d
        exact row30102
      · have hd:d=1:=by omega
        subst d
        exact row30111
      · have hd:d=0:=by omega
        subst d
        exact row30120
    · have hc:c ≤ 1:=by omega
      interval_cases c
      · have hd:d=1:=by omega
        subst d
        exact row30201
      · have hd:d=0:=by omega
        subst d
        exact row30210
    · have hc:c ≤ 0:=by omega
      interval_cases c
      · have hd:d=0:=by omega
        subst d
        exact row30300
  · have hb:b ≤ 2:=by omega
    interval_cases b
    · have hc:c ≤ 2:=by omega
      interval_cases c
      · have hd:d=2:=by omega
        subst d
        exact row31002
      · have hd:d=1:=by omega
        subst d
        exact row31011
      · have hd:d=0:=by omega
        subst d
        exact row31020
    · have hc:c ≤ 1:=by omega
      interval_cases c
      · have hd:d=1:=by omega
        subst d
        exact row31101
      · have hd:d=0:=by omega
        subst d
        exact row31110
    · have hc:c ≤ 0:=by omega
      interval_cases c
      · have hd:d=0:=by omega
        subst d
        exact row31200
  · have hb:b ≤ 1:=by omega
    interval_cases b
    · have hc:c ≤ 1:=by omega
      interval_cases c
      · have hd:d=1:=by omega
        subst d
        exact row32001
      · have hd:d=0:=by omega
        subst d
        exact row32010
    · have hc:c ≤ 0:=by omega
      interval_cases c
      · have hd:d=0:=by omega
        subst d
        exact row32100
  · have hb:b ≤ 0:=by omega
    interval_cases b
    · have hc:c ≤ 0:=by omega
      interval_cases c
      · have hd:d=0:=by omega
        subst d
        exact row33000
end Toroidal54CoarseCover

namespace Toroidal54CoarseCover
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row40004 : Row 11 0 0 0 4 := by
  apply row_ok [0x0,0x0,0x28124d025128944a80,0x6029188a4d025128944a80,0x6049188a49025128944a80,0xc05228248845225128944a80,0xc09231140a48260128944a25,0x181246228108c48041128944a25,0x0,0x0,0x0,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row40013 : Row 11 0 0 1 3 := by
  apply row_ok [0x1406888128944aa0,0x180a46888128944aa0,0x18124d034128944aa0,0x30149209234128944aa0,0x28148c0d234128944aa0,0x28348d06229128944aa0,0x448d06221128944aa0,0x548846225128944880,0x181246228108c44061120944a25,0x30249c44025128b04a81,0x30289a44225128b04a81,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row40022 : Row 11 0 0 2 2 := by
  apply row_ok [0xc0d0341a0944ae0,0xa4d0341a0944ae0,0x12490341a0944ae0,0xa0d2341a0944ae0,0x112341a0944ae0,0x22468211a0944ac0,0x2246851160944aa0,0x4031281246828128b04a81,0x30288a46824129204aa1,0xc09231140846225120904a81,0x302892468211289458a1,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row40031 : Row 11 0 0 3 1 := by
  apply row_ok [0xc0d0341a09468e0,0xa4d0341a09468e0,0x12490341a09468e0,0xa0d2341a09468e0,0x112341a09468e0,0x22468311609468c0,0x50188d068281290058a1,0x4031280a468341409458a1,0x6051148d068281009458a1,0xc052281a0c442311289048a1,0x30288a468342089458a1,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row40040 : Row 11 0 0 4 0 := by
  apply row_ok [0xc0d0341a0d068e0,0x28148c050341a0d068e0,0x12092341a0d068e0,0xa0d2341a0d068e0,0x1a468211a0d068e0,0x1a46834288b068c0,0x348d0a221160b068a0,0xa0311a0d05021100b048a1,0xa0291a0a06221120b048a1,0x6051148d04821140b068a1,0x30249446821120b048a1,0x34b08904824]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row40103 : Row 11 0 1 0 3 := by
  apply row_ok [0x1205690128944aa0,0x140a45690128944aa0,0x14124e02b128944aa0,0x2814940922b128944aa0,0x30148a0d22b128944aa0,0x30348ac4229128944aa0,0x448ac6221128944aa0,0x548c44225128944680,0x141244230188844071118944a25,0x30289a450251288c4a81,0x30249c442251288c4a81,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row40112 : Row 11 0 1 1 2 := by
  apply row_ok [0x1409034158944ae0,0x148c09034158944ae0,0x180a09234158944ae0,0xa0d234158944ae0,0x11234158944ae0,0x2246831158944ac0,0x2246841198944aa0,0x6029140d06233129004aa1,0xc0a229100846828158944a81,0x302892468281289446a1,0x303494442251208c4a81,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row40121 : Row 11 0 1 2 1 := by
  apply row_ok [0x14090341a09456e0,0x148c090341a09456e0,0x180a092341a09456e0,0xa0d2341a09456e0,0x112341a09456e0,0x1a468342889456c0,0x50148d050331290058a1,0xa0311a0d050211009446a1,0x6029140d062331288048c1,0x30288a46824128a056c1,0x302494456211289048a1,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row40130 : Row 11 0 1 3 0 := by
  apply row_ok [0x12056501a0d068e0,0x180a490341a0d056e0,0x28148c052341a0d056e0,0xa0d2341a0d056e0,0x1a46834108d056e0,0x56341a0b162c0,0xa45634160d162a0,0xa0291a0a06621100b048a1,0xc06220198a44234140b068a1,0x6029140d062211989048c1,0x30289246821158b048a1,0x224c291120904823]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row40202 : Row 11 0 2 0 2 := by
  apply row_ok [0xa0e02b158944ae0,0xa4e02b158944ae0,0x124a02b158944ae0,0xc0d22b158944ae0,0x1122b158944ae0,0x2245631158944ac0,0x2245641198944aa0,0x50292814466201288c4a81,0x30248c4662b129004aa1,0xc0a229100845225158ac4a81,0x302494466211289446a1,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row40211 : Row 11 0 2 1 1 := by
  apply row_ok [0x120a02b1a09456e0,0x148a0a02b1a09456e0,0x140c0922b1a09456e0,0xc0d22b1a09456e0,0x1122b1a09456e0,0x22468211989456c0,0x50188cc40341292046a1,0xa0291a0a066211009446a1,0x6031100cc5234128a056c1,0x30248c4662b1288048c1,0x30289244821128ac56a1,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row40220 : Row 11 0 2 2 0 := by
  apply row_ok [0x1409034158d056e0,0x180a49034158d056e0,0x180a09234158d056e0,0x248d05631140d056e0,0x1a45634108d056e0,0xa4682b158d102c0,0x1246834198ad02a0,0x4031280a468341408c56a1,0x6051148d068281008c56a1,0x302892468281208c56a1,0x30288a46824108ac56c1,0x1691608c5823]
  decide +kernel
end Toroidal54CoarseCover

namespace Toroidal54CoarseCover
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row40301 : Row 11 0 3 0 1 := by
  apply row_ok [0xa0e02b1589456e0,0xa4e02b1589456e0,0x124a02b1589456e0,0xc0d22b1589456e0,0x1122b1589456e0,0x22456211989456c0,0x50148cc66201292046a1,0x5029280c466331009446a1,0x6049188cc66201409446a1,0xc06220198a44229128ac56a1,0x30248c466332089446a1,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row40310 : Row 11 0 3 1 0 := by
  apply row_ok [0x1406848158ac56e0,0x140a4a02b158d056e0,0x30148a0522b158d056e0,0xc0d22b158d056e0,0x1a4562b108d056e0,0x682b158cd42c0,0xa4682b198ad42a0,0xa0311988068211408c56a1,0xc052281a0c442331008c66a1,0x6031100cc52211a0ac56c1,0x302494466211208c56a1,0x224e2811188c4823]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row40400 : Row 11 0 4 0 0 := by
  apply row_ok [0xa0e02b158ac56e0,0x30148a0602b158ac56e0,0x140922b158ac56e0,0xc0d22b158ac56e0,0x1a45631158ac56e0,0x1a4562b208cc56c0,0x348ac8231198cc56a0,0xa029198cc40211408c56a1,0xa0311988052211588c56a1,0x6049188cc56211008c66a1,0x302892466211588c56a1,0x2bb888c4623]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row41003 : Row 11 1 0 0 3 := by
  apply row_ok [0x1406488128944aa0,0x180a46488128944aa0,0xc89288128944aa0,0x6029140c0922a128944aa0,0x30248a0922a128944aa0,0xc1522a128944aa0,0x448c45421128944aa0,0x30389248268110944a25,0x2814940e225128884a81,0x6029140a4e225128884a81,0x30349444225128884a81,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row41012 : Row 11 1 0 1 2 := by
  apply row_ok [0x6434440944ae0,0xa4e02a1a0944ae0,0x124a02a1a0944ae0,0xc0d22a1a0944ae0,0x1122a1a0944ae0,0x22442321a0944ac0,0x348d0a2211289454a0,0x4031180c85234129204aa1,0xa0291a0a062211289444a1,0x30148a068711289444a1,0x302494468211289444a1,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row41021 : Row 11 1 0 2 1 := by
  apply row_ok [0x64344409468e0,0x148a0a0341509468e0,0x140c092341509468e0,0xc0d2341509468e0,0x112341509468e0,0x1a468411909468c0,0xa0311a0d05025100a044a1,0x30190d050511290058a1,0x4031180c892341409458a1,0xa05230190c442311289048a1,0x30289246821128a848a1,0x224c291110904825]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row41030 : Row 11 1 0 3 0 := by
  apply row_ok [0x14090341a0a868e0,0x180a490341a0a868e0,0x180a092341a0a868e0,0x248d06831140a868e0,0x1a46834188a868e0,0x54341a0b162c0,0xa45434160d162a0,0x4031280a46834140a848a1,0x806230190a44234140b068a1,0x302892468281509048a1,0x30288a46834208a848a1,0x161120906424]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row41102 : Row 11 1 1 0 2 := by
  apply row_ok [0x542b480944ae0,0xa4d032158944ae0,0x1249032158944ae0,0xa0d232158944ae0,0x11232158944ae0,0x224622a158944ac0,0x348aca2211289454a0,0x5029180c86233129004aa1,0x2814940a2331289444a1,0x6029140a4a2331289444a1,0x18124e22b1289444a1,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row41111 : Row 11 1 1 1 1 := by
  apply row_ok [0x64344409456e0,0xa4e02a1a09456e0,0x124a02a1a09456e0,0xc0d22a1a09456e0,0x1122a1a09456e0,0x1a468511509456c0,0xa0291a0a06625100a044a1,0x30100c892341292046a1,0x4031180c85234128a056c1,0x302892468281288856a1,0x30248c466342089444a1,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row41120 : Row 11 1 1 2 0 := by
  apply row_ok [0x64341a0ad10e0,0x140a4a02a1a0d056e0,0x30148a0522a1a0d056e0,0xc0d22a1a0d056e0,0x1a46831150d056e0,0x6434158d142c0,0x6434158d182a0,0xa0311a0d050211008856a1,0xc052281a0c442331008868a1,0x5029180c862211989048c1,0x302494468211208856a1,0x224e281110b04823]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row41201 : Row 11 1 2 0 1 := by
  apply row_ok [0x542b4809456e0,0x148c0902b1909456e0,0x180a0922b1909456e0,0xa0d22b1909456e0,0x1122b1909456e0,0x1a456511509456c0,0xa029198cc40251408054a1,0x30190cc40491292046a1,0x5029180c8a2331009446a1,0x806230190a44229128ac56a1,0x302494466211288856a1,0x224e2811108c4625]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row41210 : Row 11 1 2 1 0 := by
  apply row_ok [0x6434198ad10e0,0x180a49032158d056e0,0x28148c05232158d056e0,0xa0d232158d056e0,0x1a45631150d056e0,0x6434158ad42c0,0x6434158ad82a0,0xa0291a0a066211008856a1,0xc06220198a44234140a866a1,0x4031180c852211a0ac56c1,0x30289246821110ac56a1,0x2a158b2e223]
  decide +kernel
end Toroidal54CoarseCover

namespace Toroidal54CoarseCover
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row41300 : Row 11 1 3 0 0 := by
  apply row_ok [0x140902b158c856e0,0x180a4902b158c856e0,0x180a0922b158c856e0,0x248ac5621180c856e0,0x1a4562b108c856e0,0x642b158cd42c0,0xa4642b198ad42a0,0x5029280c466331008856a1,0xa05230190c442331008c66a1,0x30249446620110ac56a1,0x30248c466332088856a1,0x1691188c5423]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row42002 : Row 11 2 0 0 2 := by
  apply row_ok [0x6432440944ae0,0x148c09032150944ae0,0x180a09232150944ae0,0xa0d232150944ae0,0x11232150944ae0,0x348c4522a150944ac0,0x348c8a2211289454a0,0xa05250188846425100884a81,0xc09231140846425100884a81,0x28148c064711289444a1,0x181451225150884a81,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row42011 : Row 11 2 0 1 1 := by
  apply row_ok [0x542a4809468e0,0x148c090321509468e0,0x180a092321509468e0,0xa0d2321509468e0,0x112321509468e0,0x1a454411909468c0,0x248c8622a3089468a0,0x60321a0a0a225100a044a1,0x5029280c442321289044a1,0x30190d050512089444a1,0x1412464711289044a1,0x204d291190c84825]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row42020 : Row 11 2 0 2 0 := by
  apply row_ok [0xa0e02a1a0a868e0,0x180a49034190a868e0,0x28148c05234190a868e0,0xa0d234190a868e0,0x248d06229150a868e0,0x64341a0a942c0,0x542a1a0d1a2a0,0xa0311a0d05031100a844a1,0x4031180c89234140a848a1,0x30191c44821140a848a1,0x18124e2341509044a1,0x244d281150b05424]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row42101 : Row 11 2 1 0 1 := by
  apply row_ok [0x64324409456e0,0x148a0a02a1909456e0,0x140c0922a1909456e0,0xc0d22a1909456e0,0x1122a1909456e0,0x1a464511509456c0,0x248a842323889456a0,0x6028191446625100a044a1,0xa05230190c46625100a444a1,0xa05230190c44231128cc44a1,0x180c8d22b2089444a1,0x244d281150a84625]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row42110 : Row 11 2 1 1 0 := by
  apply row_ok [0x1409032150d056e0,0x180a49032150d056e0,0x180a09232150d056e0,0x248c86228150d056e0,0x1a46431150d056e0,0x6434158a942c0,0xa46434150cd42a0,0xa0291a0a06233100a844a1,0x806230190a44234140a866a1,0x28148c064711208856a1,0x181a4a22a1989044a1,0x1a46471508884823]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row42200 : Row 11 2 2 0 0 := by
  apply row_ok [0xc0d032158c856e0,0x140a4a02b150c856e0,0x30148a0522b150c856e0,0xc0d22b150c856e0,0x248ac4229190c856e0,0x6432158ad42c0,0x6432158ad82a0,0xc05228180c46633100a844a1,0x5029180c8a2331008856a1,0x30191a456211008856a1,0x30249446621150cc44a1,0x204d291190cc6423]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row43001 : Row 11 3 0 0 1 := by
  apply row_ok [0xa0e02a1909454e0,0xa4e02a1909454e0,0x124a02a1909454e0,0xc0d22a1909454e0,0x1122a1909454e0,0x1a464511509454c0,0x49190c454212889454a0,0x181246228108c48041190a84425,0xa05230190c442321288044a1,0x5049108c052b1110a84425,0x180c55281110a84425,0x1a46471508884425]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row43010 : Row 11 3 0 1 0 := by
  apply row_ok [0xc0d032190a868e0,0x140a4a02a190a868e0,0x30148a0522a190a868e0,0xc0d22a190a868e0,0x248c86229150a868e0,0x6434150c942c0,0xa46434150c942a0,0x148c96221150b05480,0x30190d05071100a844a1,0x180a0642a4889044a1,0x14124c2b1110c85424,0x224e281110885424]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row43100 : Row 11 3 1 0 0 := by
  apply row_ok [0xa0e02a150c856e0,0x180a49032150c856e0,0x28148c05232150c856e0,0xa0d232150c856e0,0x248a84229190c856e0,0x6432158a942c0,0xa4642a190cd42a0,0x148a94231190cc6480,0x30140c8e233100a844a1,0x180806489158a844a1,0x18124e2a1110a86423,0x224c291110886423]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row44000 : Row 11 4 0 0 0 := by
  apply row_ok [0x1409032150c854e0,0x180a49032150c854e0,0x180a09232150c854e0,0x248c86228150c854e0,0x1a46431150c854e0,0x248c8622a208c854c0,0x148c05432192850022,0x1245432192850022,0x6029140c0a2a1110c85422,0x30248a0a2a1110c85422,0x181a4a2a1110c85422,0x2ab88885422]
  decide +kernel
end Toroidal54CoarseCover

namespace Toroidal54CoarseCover
theorem tally4 (a b c d:ℕ) (mass:a+b+c+d=4) : Row 11 a b c d := by
  have ha:a ≤ 4:=by omega
  interval_cases a
  · have hb:b ≤ 4:=by omega
    interval_cases b
    · have hc:c ≤ 4:=by omega
      interval_cases c
      · have hd:d=4:=by omega
        subst d
        exact row40004
      · have hd:d=3:=by omega
        subst d
        exact row40013
      · have hd:d=2:=by omega
        subst d
        exact row40022
      · have hd:d=1:=by omega
        subst d
        exact row40031
      · have hd:d=0:=by omega
        subst d
        exact row40040
    · have hc:c ≤ 3:=by omega
      interval_cases c
      · have hd:d=3:=by omega
        subst d
        exact row40103
      · have hd:d=2:=by omega
        subst d
        exact row40112
      · have hd:d=1:=by omega
        subst d
        exact row40121
      · have hd:d=0:=by omega
        subst d
        exact row40130
    · have hc:c ≤ 2:=by omega
      interval_cases c
      · have hd:d=2:=by omega
        subst d
        exact row40202
      · have hd:d=1:=by omega
        subst d
        exact row40211
      · have hd:d=0:=by omega
        subst d
        exact row40220
    · have hc:c ≤ 1:=by omega
      interval_cases c
      · have hd:d=1:=by omega
        subst d
        exact row40301
      · have hd:d=0:=by omega
        subst d
        exact row40310
    · have hc:c ≤ 0:=by omega
      interval_cases c
      · have hd:d=0:=by omega
        subst d
        exact row40400
  · have hb:b ≤ 3:=by omega
    interval_cases b
    · have hc:c ≤ 3:=by omega
      interval_cases c
      · have hd:d=3:=by omega
        subst d
        exact row41003
      · have hd:d=2:=by omega
        subst d
        exact row41012
      · have hd:d=1:=by omega
        subst d
        exact row41021
      · have hd:d=0:=by omega
        subst d
        exact row41030
    · have hc:c ≤ 2:=by omega
      interval_cases c
      · have hd:d=2:=by omega
        subst d
        exact row41102
      · have hd:d=1:=by omega
        subst d
        exact row41111
      · have hd:d=0:=by omega
        subst d
        exact row41120
    · have hc:c ≤ 1:=by omega
      interval_cases c
      · have hd:d=1:=by omega
        subst d
        exact row41201
      · have hd:d=0:=by omega
        subst d
        exact row41210
    · have hc:c ≤ 0:=by omega
      interval_cases c
      · have hd:d=0:=by omega
        subst d
        exact row41300
  · have hb:b ≤ 2:=by omega
    interval_cases b
    · have hc:c ≤ 2:=by omega
      interval_cases c
      · have hd:d=2:=by omega
        subst d
        exact row42002
      · have hd:d=1:=by omega
        subst d
        exact row42011
      · have hd:d=0:=by omega
        subst d
        exact row42020
    · have hc:c ≤ 1:=by omega
      interval_cases c
      · have hd:d=1:=by omega
        subst d
        exact row42101
      · have hd:d=0:=by omega
        subst d
        exact row42110
    · have hc:c ≤ 0:=by omega
      interval_cases c
      · have hd:d=0:=by omega
        subst d
        exact row42200
  · have hb:b ≤ 1:=by omega
    interval_cases b
    · have hc:c ≤ 1:=by omega
      interval_cases c
      · have hd:d=1:=by omega
        subst d
        exact row43001
      · have hd:d=0:=by omega
        subst d
        exact row43010
    · have hc:c ≤ 0:=by omega
      interval_cases c
      · have hd:d=0:=by omega
        subst d
        exact row43100
  · have hb:b ≤ 0:=by omega
    interval_cases b
    · have hc:c ≤ 0:=by omega
      interval_cases c
      · have hd:d=0:=by omega
        subst d
        exact row44000
end Toroidal54CoarseCover

namespace Toroidal54CoarseCover
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row50005 : Row 9 0 0 0 5 := by
  apply row_ok [0x0,0x0,0x0,0x0,0xa05250189048025128944a25,0x180a46228149048025128944a25,0xc0522828880c225128944a25,0x0,0x0,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row50014 : Row 9 0 0 1 4 := by
  apply row_ok [0x0,0x5029141406825128944a80,0x30249206825128944a80,0x5029181246825128944a80,0x50491a0c45225128944a80,0x691a0c44225128944a80,0x100846228148c0d224128944a25,0x6029141450224128944a25,0x28109a52224128944a25,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row50023 : Row 9 0 0 2 3 := by
  apply row_ok [0x281a06825128944880,0x30149206834128944aa0,0x5029180a46834128944aa0,0x141a46834128944aa0,0x348d04234128944aa0,0x348d0a22c128944a80,0x100c44230148a0d22c120944a25,0x6031101246825128b04a81,0xc06229188d04225128b04a81,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row50032 : Row 9 0 0 3 2 := by
  apply row_ok [0x12068341a0944ae0,0x148a068341a0944ae0,0x12468341a0944ae0,0x1a468341a0944ac0,0x348d06234160944aa0,0x491a0c46841160944a80,0x20281246825128b05881,0xc06229100846825160946881,0x6031248d04225160904a81,0x34984e224120904a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row50041 : Row 9 0 0 4 1 := by
  apply row_ok [0x12068341a0b04ae0,0x148a068341a0b04ae0,0x12468341a0b04ae0,0x1a468341609468c0,0x248d06834208b04aa0,0x491a1444225160b06880,0xc06229100906828160946881,0xc052311a0d04220160904a81,0xc05231148d04225160904881,0x349045891120904825]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row50050 : Row 9 0 0 5 0 := by
  apply row_ok [0x12068341a0b068e0,0x148a068341a0b068e0,0x12468341a0b068e0,0x1a468341a0b058c0,0x491a0c46821160b068a0,0xc062301a0d05020120b05881,0xa0291a0a06224120b05881,0x60311012448341a0b05881,0x6029188d06821120b048a1,0x248d0a2a1120905824]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row50104 : Row 9 0 1 0 4 := by
  apply row_ok [0x0,0x6029181205625128944a80,0x28249405625128944a80,0x6029141245625128944a80,0x6049158845225128944a80,0x69158c44225128944a80,0x100c44230148a0d223128944a25,0x5029181052223128944a25,0x30189a50223128944a25,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row50113 : Row 9 0 1 1 3 := by
  apply row_ok [0x28120682b128944aa0,0x3014920682b128944aa0,0x3014124682b128944aa0,0x491a0c4502b128944aa0,0x348d0622b128944aa0,0x348d08233128944a80,0xc0522828880c234118944a25,0xc0622910084682b128944a81,0x6031248d042251288c4a81,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row50122 : Row 9 0 1 2 2 := by
  apply row_ok [0x1206834158944ae0,0x148a06834158944ae0,0x1246834158944ae0,0x1a46834158944ac0,0x248d056411289468a0,0x491a1444225160945680,0xc06229100906828158944a81,0x6029188d066201289458a1,0x6031148cc68211289458a1,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row50131 : Row 9 0 1 3 1 := by
  apply row_ok [0x12068341a09456e0,0x148a068341a09456e0,0x12468341a09456e0,0x248ac42341a09468c0,0x491a0c468211609456a0,0xc06220180d04825140b05681,0x6031100cc68341409458a1,0x6029140d042331289048a1,0x6029188d056211289048a1,0x491a14442251208c4881]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row50140 : Row 9 0 1 4 0 := by
  apply row_ok [0x12056341a0d068e0,0x148a056341a0d068e0,0x12456341a0d068e0,0x248d06834108b056c0,0x248d0a22b160b068a0,0x4031280906834140b05681,0xc06220188906834140b05681,0x6029188a06833120b048a1,0x3018924682b120b048a1,0x34984e224120906823]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row50203 : Row 9 0 2 0 3 := by
  apply row_ok [0x241c05625128944680,0x2814940562b128944aa0,0x6029140a4562b128944aa0,0x181a4562b128944aa0,0x348ac622b128944aa0,0x348ac8233128944a80,0x140a4423018880e22b118944a25,0x60291414466251288c4a81,0xc05231148cc42251288c4a81,0x0]
  decide +kernel
end Toroidal54CoarseCover

namespace Toroidal54CoarseCover
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row50212 : Row 9 0 2 1 2 := by
  apply row_ok [0x1405634158944ae0,0x148c05634158944ae0,0x1245634158944ae0,0x1a45634158944ac0,0x248ac68511289456a0,0x69158c44225128905680,0xc06220198846828158944a81,0x6031148cc68281289446a1,0x6029188d066211289446a1,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row50221 : Row 9 0 2 2 1 := by
  apply row_ok [0x180a0682b1a09456e0,0x140a4682b1a09456e0,0x124682b1a09456e0,0x248d056211a09456c0,0x248d0a22b1609456a0,0x6031100cc68342408c4a81,0x6031148cc68481208c4a81,0x6031148804834128ac56a1,0x3018924682b1209446a1,0x248d0e2251208c4681]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row50230 : Row 9 0 2 3 0 := by
  apply row_ok [0x180a056341a0d056e0,0x148a056341a0d056e0,0x12456341a0d056e0,0x1a46834160cc56c0,0x248d06833208b056a0,0xc06220198d06828100b05681,0x6029140d06633100b048a1,0x6029188d06620158b048a1,0x6031148cc6821158b048a1,0x491a0c466411208c4881]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row50302 : Row 9 0 3 0 2 := by
  apply row_ok [0x140562b158944ae0,0x148c0562b158944ae0,0x124562b158944ae0,0x1a4562b158944ac0,0x348ac422b198944aa0,0x49158845651198944a80,0x282814466251288c4681,0xc05231140846625118946681,0x6031248cc4225118ac4a81,0x349c4c2231188c4a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row50311 : Row 9 0 3 1 1 := by
  apply row_ok [0x140562b1a09456e0,0x148c0562b1a09456e0,0x124562b1a09456e0,0x248d0622b1589456c0,0x248d05641128cc56a0,0x6031200cc6825140ac5681,0x6029140d066331009446a1,0x6031100cc4234128ac56a1,0x6031148cc4821128ac56a1,0x51199244225158b05681]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row50320 : Row 9 0 3 2 0 := by
  apply row_ok [0x140c0682b158d056e0,0x148c0682b158d056e0,0x124682b158d056e0,0x248ac42341a0cc56c0,0x248ac6851160cc56a0,0xc052281a0cc66201408c4881,0x6031100cc68341408c56a1,0x6031148cc68281208c56a1,0x6029188d066211208c56a1,0x51198a46841158b05681]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row50401 : Row 9 0 4 0 1 := by
  apply row_ok [0x140562b158cc4ae0,0x148c0562b158cc4ae0,0x124562b158cc4ae0,0x1a4562b1989456c0,0x248ac562b288cc4aa0,0x49159046225198cc5680,0xc05231140ac6620118946681,0xc06229198cc4228118ac4a81,0xc06229188cc4225118ac5681,0x3494466811188c4625]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row50410 : Row 9 0 4 1 0 := by
  apply row_ok [0x140682b158ac56e0,0x148c0682b158ac56e0,0x124682b158ac56e0,0x248d05621198ac56c0,0x248ac8234198cc56a0,0x6029140d066332008c5681,0x6029188d06640118ac5681,0x60311488066341588c56a1,0x301892466241588c56a1,0x349c4c2231188c6823]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row50500 : Row 9 0 5 0 0 := by
  apply row_ok [0x140562b158cc56e0,0x148c0562b158cc56e0,0x124562b158cc56e0,0x1a4562b158cc66c0,0x49158845631198cc56a0,0xc05228180cc66201588c4681,0xa02919880522b1588c4681,0x60291414456331988c4681,0x6031148cc66211588c56a1,0x34a4482231188c5623]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row51004 : Row 9 1 0 0 4 := by
  apply row_ok [0x0,0x28149c05425128944a80,0xc05228148c05425128944a80,0x6049140a45425128944a80,0x182245425128944a80,0x69188a84225128944a80,0x28281450222128944a25,0x6029141450222128944a25,0x6029189250222128944a25,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row51013 : Row 9 1 0 1 3 := by
  apply row_ok [0xc86888128944aa0,0x28149405434128944aa0,0x6029140a45434128944aa0,0x181a45434128944aa0,0x348846434128944aa0,0x491a1444225128945480,0xa0291a0a04225128884a81,0x6029141446825128884a81,0xc05231148d04225128884a81,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row51022 : Row 9 1 0 2 2 := by
  apply row_ok [0x140682a1a0944ae0,0x148c0682a1a0944ae0,0x124682a1a0944ae0,0x1a4682a1a0944ac0,0x248d054411289468a0,0x50148d09025120884a81,0x806230190a46828128b04a81,0x6031101244825128a86881,0x6029188d068211289444a1,0x491a1444225120884a81]
  decide +kernel
end Toroidal54CoarseCover

namespace Toroidal54CoarseCover
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row51031 : Row 9 1 0 3 1 := by
  apply row_ok [0x180a068341509468e0,0x140a468341509468e0,0x12468341509468e0,0x248a842341a09468c0,0x248d0a22a128b068a0,0x30190d068281290058a1,0x4031180c868341409458a1,0x6031190d048211409458a1,0x30248d068211289044a1,0x248d0e225120885881]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row51040 : Row 9 1 0 4 0 := by
  apply row_ok [0x180a054341a0d068e0,0x148a054341a0d068e0,0x12454341a0d068e0,0x248d0622a160d068c0,0x248d0a22a160b068a0,0x4031180c86834240b04881,0x60321a0d05021100b048a1,0x60321a0a06221120b048a1,0xc05231148d04234120885881,0x389246881160b05424]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row51103 : Row 9 1 1 0 3 := by
  apply row_ok [0xa85690128944aa0,0x3014920642b128944aa0,0x5029180a4642b128944aa0,0x141a4642b128944aa0,0x348c4542b128944aa0,0x49159046225128946480,0x5029280c46625128884a81,0xc05231140a46625128884a81,0x30189a45625128884a81,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row51112 : Row 9 1 1 1 2 := by
  apply row_ok [0x1405434158944ae0,0x148c05434158944ae0,0x1245434158944ae0,0x1a45434158944ac0,0x248d0a22a1289456a0,0x6029181206625120884a81,0x806221180c86828158944a81,0x6029188a068331289444a1,0x3018924682b1289444a1,0x349c4c2221608c4a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row51121 : Row 9 1 1 2 1 := by
  apply row_ok [0x14054341a09456e0,0x148c054341a09456e0,0x12454341a09456e0,0x248d0622a1a09456c0,0x248d0a22a1609456a0,0x30190d050331290058a1,0x60321a0d050211009446a1,0x5029108c064331289048a1,0x6031148cc6821128a848a1,0x491a0c466211289044a1]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row51130 : Row 9 1 1 3 0 := by
  apply row_ok [0x140c0682a1a0d056e0,0x148c0682a1a0d056e0,0x124682a1a0d056e0,0x248d0622a1a0b056c0,0x491a0c46621150b068a0,0xc062301a0d05020110b05681,0x6031100cc6834140a848a1,0x6031148cc68281509048a1,0x6029188d068211208856a1,0x491a1444233120885881]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row51202 : Row 9 1 2 0 2 := by
  apply row_ok [0x1205632158944ae0,0x148a05632158944ae0,0x1245632158944ae0,0x1a45632158944ac0,0x248ac64511289456a0,0xc05228180cc5625100884a81,0xa05230190c466201288c4a81,0x6029141445625128886681,0x6029188a4662b1289444a1,0x51199244225158a84a81]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row51211 : Row 9 1 2 1 1 := by
  apply row_ok [0x120642b1a09456e0,0x148a0642b1a09456e0,0x124642b1a09456e0,0x248ac42321a09456c0,0x491a0c46621128a856a0,0x30190cc40341292046a1,0x60321a0a066211009446a1,0x4031108c06434128ac56a1,0x6029188d066211288856a1,0x51198a46821128ac54a1]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row51220 : Row 9 1 2 2 0 := by
  apply row_ok [0x140682a158d056e0,0x148c0682a158d056e0,0x124682a158d056e0,0x248d05621160c856c0,0x248d0a22a160cc56a0,0x6031100cc6834240885681,0x4031180c868341408c56a1,0x6029188a068331208856a1,0x3018924682b1208856a1,0x31191244841158b05681]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row51301 : Row 9 1 3 0 1 := by
  apply row_ok [0x180a0562b1909456e0,0x140a4562b1909456e0,0x124562b1909456e0,0x248c8622b1589456c0,0x248ac8232128cc56a0,0x30190cc66201292046a1,0x5029180c866331009446a1,0x6029190cc56211009446a1,0x30288cc6621128ac54a1,0x288ccd225158a84681]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row51310 : Row 9 1 3 1 0 := by
  apply row_ok [0x180a05632158d056e0,0x148a05632158d056e0,0x1245632158d056e0,0x248d06233150ac56c0,0x49158845831190cc56a0,0x60321a0a066212008c5681,0x6029140d066331008856a1,0x6029188d06620110ac56a1,0x6031148cc6821110ac56a1,0x51199244234158a84681]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row51400 : Row 9 1 4 0 0 := by
  apply row_ok [0x140c0642b158ac56e0,0x148c0642b158ac56e0,0x124642b158ac56e0,0x248ac4232198ac56c0,0x248ac8232198cc56a0,0x5029180c866332008c5681,0x6032198cc40211408c56a1,0x60321988052211588c56a1,0xc06229188cc4233158a84681,0x309245691198cc6423]
  decide +kernel
end Toroidal54CoarseCover

namespace Toroidal54CoarseCover
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row52003 : Row 9 2 0 0 3 := by
  apply row_ok [0x28120642a128944aa0,0x3014920642a128944aa0,0x3014124642a128944aa0,0x5232188a0522a128944aa0,0x49190c4522a128944aa0,0x49191444225128945480,0x30188a44021140c4922a110944a25,0xc05231140846425128884a81,0x30289a4c22a110944a25,0x44944c225110884a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row52012 : Row 9 2 0 1 2 := by
  apply row_ok [0x120642a1a0944ae0,0x148a0642a1a0944ae0,0x124642a1a0944ae0,0x1a4642a1a0944ac0,0x248a882321289468a0,0x6032148d09025100884a81,0x6029189206425120884a81,0x60321a0a062211289444a1,0x30149c46825150884a81,0x49191444225120884a81]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row52021 : Row 9 2 0 2 1 := by
  apply row_ok [0x12068321509468e0,0x148a068321509468e0,0x12468321509468e0,0x248d0622a1509468c0,0x49150845831128c868a0,0x60321a0d05025100a044a1,0x30190a468481289044a1,0x30190d068282089444a1,0x6031148c46834128a844a1,0x248c8e225120885881]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row52030 : Row 9 2 0 3 0 := by
  apply row_ok [0x140682a1a0a868e0,0x148c0682a1a0a868e0,0x124682a1a0a868e0,0x248a8422c190d068c0,0x2915084682c288c868a0,0x60321a0d05021200a84881,0x4031180c86834140a848a1,0x6031190d04821140a848a1,0x301892468341509044a1,0x309c4d2341a0c85424]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row52102 : Row 9 2 1 0 2 := by
  apply row_ok [0x1405432158944ae0,0x148c05432158944ae0,0x1245432158944ae0,0x1a45432158944ac0,0x248c8a22a1289456a0,0x6029240c86625100884a81,0xc05231140ac6425100884a81,0x5029180c862331289444a1,0x30189a46625150884a81,0x51191244225158a84a81]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row52111 : Row 9 2 1 1 1 := by
  apply row_ok [0x180a0642a1a09456e0,0x140a4642a1a09456e0,0x124642a1a09456e0,0x248c8622a1a09456c0,0x248c8a22a1609456a0,0x60321a0a06625100a044a1,0x301492064331289044a1,0x30190d050332089444a1,0x30190a4682b2089444a1,0x291914456211289044a1]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row52120 : Row 9 2 1 2 0 := by
  apply row_ok [0x180a0642a1a0d056e0,0x148a0642a1a0d056e0,0x124642a1a0d056e0,0x148c8682a208d056c0,0xc86834158a902a0,0x4031180c86834240885681,0x60321a0d050211008856a1,0x60321a0a062211208856a1,0x6029188a4682a1989044a1,0x31190a44834208ac54a1]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row52201 : Row 9 2 2 0 1 := by
  apply row_ok [0x140562a1909456e0,0x148c0562a1909456e0,0x124562a1909456e0,0x248ac42321909456c0,0x29191445621128a856a0,0x6032198cc40251408054a1,0x6029190cc5625100a044a1,0x5029108c06433128cc44a1,0x30148c8662b2089444a1,0x288c8d225158a84681]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row52210 : Row 9 2 2 1 0 := by
  apply row_ok [0x140c05432158d056e0,0x148c05432158d056e0,0x1245432158d056e0,0x148a85632288d056c0,0xc86833158a902a0,0x6032198806821240885681,0x60321a0a066211008856a1,0x5029180c862331208856a1,0x6029188d06621150cc44a1,0x29190c456332089044a1]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row52300 : Row 9 2 3 0 0 := by
  apply row_ok [0x1205632158c856e0,0x148a05632158c856e0,0x1245632158c856e0,0x148c8a22b150ac56c0,0x29190c45633208a856a0,0x6032198cc4021240885681,0x5029180c866331008856a1,0x6029190cc56211008856a1,0x30189246633158a844a1,0x38984d22b158a86423]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row53002 : Row 9 3 0 0 2 := by
  apply row_ok [0x1405432150944ae0,0x148c05432150944ae0,0x1245432150944ae0,0x1a45432150944ac0,0x248c8a22a1289454a0,0x180a46228149048032150884a25,0xa05221180c86425100884a81,0x5029181252222150884a25,0x3018a24c222150884a25,0x349c4c222150884a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row53011 : Row 9 3 0 1 1 := by
  apply row_ok [0x14054321509468e0,0x148c054321509468e0,0x12454321509468e0,0x29190c4522a1509468c0,0x29190d054212889454a0,0x248c8e225120a85480,0xc06229100886425140a86881,0x5029108c064321289044a1,0x28109a52222190a84825,0x2888882a9150a84825]
  decide +kernel
end Toroidal54CoarseCover

namespace Toroidal54CoarseCover
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row53020 : Row 9 3 0 2 0 := by
  apply row_ok [0x140c0682a190a868e0,0x148c0682a190a868e0,0x124682a190a868e0,0x29190d05421188a868c0,0x148c8e234150b054a0,0x248c8e22a160905480,0x60321a0d05031100a844a1,0x30190d050511509044a1,0x5029108a458b1110c85424,0x208b092b1190c85424]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row53101 : Row 9 3 1 0 1 := by
  apply row_ok [0x120642a1909456e0,0x148a0642a1909456e0,0x124642a1909456e0,0x291508452321909456c0,0x248c8a22a128cc54a0,0x248a8c225118c86480,0xc05231140a86425100886681,0x4031108c06432128ac54a1,0x30189a50222150c84625,0x20888a2a9190c84625]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row53110 : Row 9 3 1 1 0 := by
  apply row_ok [0x140682a150c856e0,0x148c0682a150c856e0,0x124682a150c856e0,0x248a8422c190c856c0,0x248c8a22a160cc54a0,0x49191444233120a85480,0x60321a0a06233100a844a1,0x6029188a054321989044a1,0x3018924642b1509044a1,0x349c4c222150886823]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row53200 : Row 9 3 2 0 0 := by
  apply row_ok [0x180a05632150c856e0,0x148a05632150c856e0,0x1245632150c856e0,0x29150ac6431108c856c0,0x29191445621150cc54a0,0x248a8c2321988c6480,0x6029140c86633100a844a1,0x30190cc4049158a844a1,0x6029188a466a1110a86423,0x288cc92a1150a86423]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row54001 : Row 9 4 0 0 1 := by
  apply row_ok [0x180a0642a1909454e0,0x140a4642a1909454e0,0x124642a1909454e0,0x248c8622a1909454c0,0xc0622018924d022190a84425,0xc0622928884d022190a84425,0x28281450222190a84425,0x6029141450222190a84425,0x6029189250222190a84425,0x248c8e281110a84425]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row54010 : Row 9 4 0 1 0 := by
  apply row_ok [0x180a0642a190a868e0,0x148a0642a190a868e0,0x124642a190a868e0,0x148c8682a208c854c0,0x248a88232190a94024,0x28888c232192205424,0x140a4423018880e22a110c85424,0x403118105122a110c85424,0x30149c5022a110c85424,0x208a892b1190c85424]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row54100 : Row 9 4 1 0 0 := by
  apply row_ok [0x140c05432150c856e0,0x148c05432150c856e0,0x1245432150c856e0,0x148a85632288c854c0,0x248c8a22a150c94023,0x20888e22a152406423,0x180a4622810880c232110a86423,0x4021141451232110a86423,0x28149852232110a86423,0x288c892a1150a86423]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row55000 : Row 9 5 0 0 0 := by
  apply row_ok [0x0,0x0,0x602918920642a190a90022,0xc0522814884642a190a90022,0x28248c8a22a190a90022,0x4919144422a190a90022,0x30188a44021140c4922a110c85422,0x6029188a064a1110c85422,0x30289a4c22a110c85422,0x188c95261150885422]
  decide +kernel
end Toroidal54CoarseCover

namespace Toroidal54CoarseCover
theorem tally5 (a b c d:ℕ) (mass:a+b+c+d=5) : Row 9 a b c d := by
  have ha:a ≤ 5:=by omega
  interval_cases a
  · have hb:b ≤ 5:=by omega
    interval_cases b
    · have hc:c ≤ 5:=by omega
      interval_cases c
      · have hd:d=5:=by omega
        subst d
        exact row50005
      · have hd:d=4:=by omega
        subst d
        exact row50014
      · have hd:d=3:=by omega
        subst d
        exact row50023
      · have hd:d=2:=by omega
        subst d
        exact row50032
      · have hd:d=1:=by omega
        subst d
        exact row50041
      · have hd:d=0:=by omega
        subst d
        exact row50050
    · have hc:c ≤ 4:=by omega
      interval_cases c
      · have hd:d=4:=by omega
        subst d
        exact row50104
      · have hd:d=3:=by omega
        subst d
        exact row50113
      · have hd:d=2:=by omega
        subst d
        exact row50122
      · have hd:d=1:=by omega
        subst d
        exact row50131
      · have hd:d=0:=by omega
        subst d
        exact row50140
    · have hc:c ≤ 3:=by omega
      interval_cases c
      · have hd:d=3:=by omega
        subst d
        exact row50203
      · have hd:d=2:=by omega
        subst d
        exact row50212
      · have hd:d=1:=by omega
        subst d
        exact row50221
      · have hd:d=0:=by omega
        subst d
        exact row50230
    · have hc:c ≤ 2:=by omega
      interval_cases c
      · have hd:d=2:=by omega
        subst d
        exact row50302
      · have hd:d=1:=by omega
        subst d
        exact row50311
      · have hd:d=0:=by omega
        subst d
        exact row50320
    · have hc:c ≤ 1:=by omega
      interval_cases c
      · have hd:d=1:=by omega
        subst d
        exact row50401
      · have hd:d=0:=by omega
        subst d
        exact row50410
    · have hc:c ≤ 0:=by omega
      interval_cases c
      · have hd:d=0:=by omega
        subst d
        exact row50500
  · have hb:b ≤ 4:=by omega
    interval_cases b
    · have hc:c ≤ 4:=by omega
      interval_cases c
      · have hd:d=4:=by omega
        subst d
        exact row51004
      · have hd:d=3:=by omega
        subst d
        exact row51013
      · have hd:d=2:=by omega
        subst d
        exact row51022
      · have hd:d=1:=by omega
        subst d
        exact row51031
      · have hd:d=0:=by omega
        subst d
        exact row51040
    · have hc:c ≤ 3:=by omega
      interval_cases c
      · have hd:d=3:=by omega
        subst d
        exact row51103
      · have hd:d=2:=by omega
        subst d
        exact row51112
      · have hd:d=1:=by omega
        subst d
        exact row51121
      · have hd:d=0:=by omega
        subst d
        exact row51130
    · have hc:c ≤ 2:=by omega
      interval_cases c
      · have hd:d=2:=by omega
        subst d
        exact row51202
      · have hd:d=1:=by omega
        subst d
        exact row51211
      · have hd:d=0:=by omega
        subst d
        exact row51220
    · have hc:c ≤ 1:=by omega
      interval_cases c
      · have hd:d=1:=by omega
        subst d
        exact row51301
      · have hd:d=0:=by omega
        subst d
        exact row51310
    · have hc:c ≤ 0:=by omega
      interval_cases c
      · have hd:d=0:=by omega
        subst d
        exact row51400
  · have hb:b ≤ 3:=by omega
    interval_cases b
    · have hc:c ≤ 3:=by omega
      interval_cases c
      · have hd:d=3:=by omega
        subst d
        exact row52003
      · have hd:d=2:=by omega
        subst d
        exact row52012
      · have hd:d=1:=by omega
        subst d
        exact row52021
      · have hd:d=0:=by omega
        subst d
        exact row52030
    · have hc:c ≤ 2:=by omega
      interval_cases c
      · have hd:d=2:=by omega
        subst d
        exact row52102
      · have hd:d=1:=by omega
        subst d
        exact row52111
      · have hd:d=0:=by omega
        subst d
        exact row52120
    · have hc:c ≤ 1:=by omega
      interval_cases c
      · have hd:d=1:=by omega
        subst d
        exact row52201
      · have hd:d=0:=by omega
        subst d
        exact row52210
    · have hc:c ≤ 0:=by omega
      interval_cases c
      · have hd:d=0:=by omega
        subst d
        exact row52300
  · have hb:b ≤ 2:=by omega
    interval_cases b
    · have hc:c ≤ 2:=by omega
      interval_cases c
      · have hd:d=2:=by omega
        subst d
        exact row53002
      · have hd:d=1:=by omega
        subst d
        exact row53011
      · have hd:d=0:=by omega
        subst d
        exact row53020
    · have hc:c ≤ 1:=by omega
      interval_cases c
      · have hd:d=1:=by omega
        subst d
        exact row53101
      · have hd:d=0:=by omega
        subst d
        exact row53110
    · have hc:c ≤ 0:=by omega
      interval_cases c
      · have hd:d=0:=by omega
        subst d
        exact row53200
  · have hb:b ≤ 1:=by omega
    interval_cases b
    · have hc:c ≤ 1:=by omega
      interval_cases c
      · have hd:d=1:=by omega
        subst d
        exact row54001
      · have hd:d=0:=by omega
        subst d
        exact row54010
    · have hc:c ≤ 0:=by omega
      interval_cases c
      · have hd:d=0:=by omega
        subst d
        exact row54100
  · have hb:b ≤ 0:=by omega
    interval_cases b
    · have hc:c ≤ 0:=by omega
      interval_cases c
      · have hd:d=0:=by omega
        subst d
        exact row55000
end Toroidal54CoarseCover

namespace Toroidal54CoarseCover
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60006 : Row 7 0 0 0 6 := by
  apply row_ok [0x0,0x0,0xc06229241004a25128944a25,0x180a45021149004a25128944a25,0x180a45031101044a25128944a25,0x0,0x0,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60015 : Row 7 0 0 1 5 := by
  apply row_ok [0x0,0x0,0x100845029141404825128944a25,0x806230249204825128944a25,0x100845029181244825128944a25,0xc05228189844825128944a25,0x5021249c44825128944a25,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60024 : Row 7 0 0 2 4 := by
  apply row_ok [0x30240d06825128944a80,0x5029180d06825128944a80,0x28248d06825128944a80,0x804228249405824128944a25,0x180c44021141245824128944a25,0xa05230109c45824128944a25,0x6031249845824128944a25,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60033 : Row 7 0 0 3 3 := by
  apply row_ok [0x30240d06825128944880,0x6028148d0682c128944a80,0x52301a0d0422c128944a80,0x491a0d0422c128944a80,0x180a4503110104682c120944a25,0xc0522818984482c120944a25,0x6031148d1022c120944a25,0xd221189044a24120904a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60042 : Row 7 0 0 4 2 := by
  apply row_ok [0x28280d06825160b04a80,0x6029140d06825160b04a80,0x30248d06825160b04a80,0x491a0c46825160b04a80,0x100845029181244834160904a25,0xc05228189844834160904a25,0x5021249c44834160904a25,0x69189845824120904a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60051 : Row 7 0 0 5 1 := by
  apply row_ok [0x28180d06834128b058a0,0x29180d06834128b058a0,0x248d06834128b058a0,0x348d06825160b04880,0x180c440211412458241a0b04825,0xa05230109c458241a0b04825,0x60312498458241a0b04825,0x69109c4482c120b04825]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60060 : Row 7 0 0 6 0 := by
  apply row_ok [0x30140d06834160b14024,0x6028148d0682c160d04880,0x52301a0d0422c160d04880,0x491a0d0422c160d04880,0x180a4503110104682c120d05824,0xc0522818984482c120d05824,0x6031148d06824120b05881,0xd231109445824160905824]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60105 : Row 7 0 1 0 5 := by
  apply row_ok [0x0,0x0,0x180c44021181204625128944a25,0x804228249404625128944a25,0x180c44021141244625128944a25,0xa05230109c44625128944a25,0x6031249844625128944a25,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60114 : Row 7 0 1 1 4 := by
  apply row_ok [0x0,0x6028148d05625128944a80,0x52301a0ac4225128944a80,0x491a0ac4225128944a80,0x180a45031101046823128944a25,0xc05228189844823128944a25,0x6031148d10223128944a25,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60123 : Row 7 0 1 2 3 := by
  apply row_ok [0x30140ac6834128944aa0,0x29140ac6834128944aa0,0x248ac6834128944aa0,0x491a0c4562c128944a80,0x100845029181244834118944a25,0xc05228189844834118944a25,0x5021249c44834118944a25,0x69189844624120944a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60132 : Row 7 0 1 3 2 := by
  apply row_ok [0x240d0682c198944aa0,0x29140d0682c198944aa0,0x248d0682c198944aa0,0x49188d05625160b04a80,0x180c440211412458241a08c4a25,0xa05230109c458241a08c4a25,0x30288cc6825128b05881,0x69109c4482c1208c4a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60141 : Row 7 0 1 4 1 := by
  apply row_ok [0x280d05634128b058a0,0x29180d05634128b058a0,0x248d05634128b058a0,0x491a0d0422c128905680,0x50198906825140b05881,0x6029140d06625160904881,0x6031148d05625160904881,0x51148d04825158b05881]
  decide +kernel
end Toroidal54CoarseCover

namespace Toroidal54CoarseCover
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60150 : Row 7 0 1 5 0 := by
  apply row_ok [0x28280d06834160b04680,0x6029140d06834160b04680,0x30248d06834160b04680,0x491a0c46834160b04680,0x20280906834158b05881,0x6031100906834158b05881,0x30248d06624120b05881,0x69189845824120906823]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60204 : Row 7 0 2 0 4 := by
  apply row_ok [0x28280ac5625128944a80,0x6029140ac5625128944a80,0x30248ac5625128944a80,0xa04220289405623128944a25,0x180a45021101445623128944a25,0x806230109a45623128944a25,0x6029289845623128944a25,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60213 : Row 7 0 2 1 3 := by
  apply row_ok [0x28180d0562b128944aa0,0x29180d0562b128944aa0,0x248d0562b128944aa0,0x49158846833128944a80,0x180c44021141244634118944a25,0xa05230109c44634118944a25,0x6031249844634118944a25,0x69109c44823118944a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60222 : Row 7 0 2 2 2 := by
  apply row_ok [0x240ac6834198944aa0,0x29140ac6834198944aa0,0x248ac6834198944aa0,0x491a0ac4225128905680,0x180a450311010468231a08c4a25,0x6029140d066251208c4a81,0x6031148d056251208c4a81,0xd2311094458231208c4a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60231 : Row 7 0 2 3 1 := by
  apply row_ok [0xac68341a0cc4ae0,0x148ac68341a0cc4ac0,0x248ac682c1989468a0,0x491a0c46625160b05680,0x20280906825158b05681,0x6031100906825158b05681,0x30288906825158b05681,0x51198a46825158b05881]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60240 : Row 7 0 2 4 0 := by
  apply row_ok [0x180d0562b1a0b058c0,0x148d0562b1a0b058c0,0x248d05633160b068a0,0x49188d05634160b04680,0x180c440211412458241a08c6823,0x6020188cc6834158b05881,0x30288cc682b120b05881,0x69109c4482c1208c6823]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60303 : Row 7 0 3 0 3 := by
  apply row_ok [0x28280ac5625128944680,0x6028148ac5633128944a80,0x5228158ac6233128944a80,0x49158ac6233128944a80,0x180a4503110104662b118944a25,0x403118224462b118944a25,0x6031148cd022b118944a25,0xd231109444a231188c4a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60312 : Row 7 0 3 1 2 := by
  apply row_ok [0x30140ac682b198944aa0,0x29140ac682b198944aa0,0x248ac682b198944aa0,0x49108ac6825198cc4a80,0x180a450211014456231a08c4a25,0x806230109a456231a08c4a25,0x30248d066251288c4681,0x5134904462c1588c4a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60321 : Row 7 0 3 2 1 := by
  apply row_ok [0xd0562b158b04ae0,0x148d0562b160cc4ac0,0x248d056331609456a0,0x49188cc5625160b05680,0x28280ac66251208c4881,0x6020188cc6825158b05681,0x30288cc4825158b05681,0x491a0c466251208c4681]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60330 : Row 7 0 3 3 0 := by
  apply row_ok [0x140ac682c1a0cc66c0,0x148ac682c1a0cc66c0,0x248ac6834198b066a0,0x491a0ac422c198905680,0x180a450311010468231a08c6823,0x6031100cc6824158b05681,0x6031148cc4824158b05681,0xd2311094458231208c6823]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60402 : Row 7 0 4 0 2 := by
  apply row_ok [0x30240ac5625198cc4a80,0x5029180ac5625198cc4a80,0x28248ac5625198cc4a80,0x49158845625198cc4a80,0x180c440211412446331588c4a25,0xa05230109c446331588c4a25,0x60312498446331588c4a25,0x493890456231188c4a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60411 : Row 7 0 4 1 1 := by
  apply row_ok [0x240ac682b128cc66a0,0x29140ac682b128cc66a0,0x248ac682b128cc66a0,0x49158ac6233128905680,0x501a0ac66251008c4681,0x6031100cc6825118ac5681,0x6031148cc4825118ac5681,0x49188cc56251208c4681]
  decide +kernel
end Toroidal54CoarseCover

namespace Toroidal54CoarseCover
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60420 : Row 7 0 4 2 0 := by
  apply row_ok [0x140ac6834158cc66c0,0x148ac6834158cc66c0,0x248ac682c198cc56a0,0x491a0c4562c198ac4680,0x180a450211014456231a08c6823,0x6028148d066331208c4681,0x30248d066241588c4681,0x5134904462c1588c6823]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60501 : Row 7 0 5 0 1 := by
  apply row_ok [0x30140ac562b128cc66a0,0x29140ac562b128cc66a0,0x248ac562b128cc66a0,0x348ac5625198cc4680,0x180a45021101445623198ac4625,0x806230109a45623198ac4625,0x6029289845623198ac4625,0x5134904462b118ac4625]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60510 : Row 7 0 5 1 0 := by
  apply row_ok [0x30240d05633198ac4680,0x6029140d0662b158ac4680,0x6031148d0562b158ac4680,0x49158846833198ac4680,0x28280ac66331208c4681,0x6029140ac66331208c4681,0x30288cc682b1588c4681,0x493890456231188c6823]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row60600 : Row 7 0 6 0 0 := by
  apply row_ok [0x30140ac562b198cd4023,0x6028148ac5633198ac4680,0x5228158ac6233198ac4680,0x49158ac6233198ac4680,0x180a4503110104662b118cc5623,0x403118224462b118cc5623,0x6031148cc662b1588c4681,0xe2291092456231588c5623]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row61005 : Row 7 1 0 0 5 := by
  apply row_ok [0x0,0x0,0x30148a04220180a04425128944a25,0xc06220249204425128944a25,0xc05228181844425128944a25,0xc05228189844425128944a25,0x30349844425128944a25,0x0]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row61014 : Row 7 1 0 1 4 := by
  apply row_ok [0x28280a86825128944a80,0x6029140a86825128944a80,0x30248a86825128944a80,0x491a0c45425128944a80,0x180a45021101445424128944a25,0x806230109a45424128944a25,0x6029289845424128944a25,0x69189844a22120944a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row61023 : Row 7 1 0 2 3 := by
  apply row_ok [0x28180d05434128944aa0,0x29180d05434128944aa0,0x248d05434128944aa0,0x49188d0542c128944a80,0x180c4402114124482a120944a25,0xa05230109c4482a120944a25,0x603124984482a120944a25,0x41349444832120944a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row61032 : Row 7 1 0 3 2 := by
  apply row_ok [0xa868341a0944ae0,0x148a868341a0944ac0,0x248d05434160944aa0,0x491a0d04225128905480,0x180a45031101046824150904a25,0x6029140d06825120884a81,0x6031148d06825128885881,0xd231109445822160904a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row61041 : Row 7 1 0 4 1 := by
  apply row_ok [0x30140c86834128b058a0,0x29140c86834128b058a0,0x248c86834128b058a0,0x491a0c46825160905480,0x100845029181244834120a84825,0x60321a0a04225160904881,0x30248d06825120885881,0x5134904482c160a84825]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row61050 : Row 7 1 0 5 0 := by
  apply row_ok [0x180d0682a1a0b058c0,0x148d0682a1a0b058c0,0x6031148d0682a160b06880,0x49188d0542c160d04880,0x60321a0d05020120b05881,0x60321a0a06224120b05881,0x30190d06824208b05881,0x69109c4482c120905424]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row61104 : Row 7 1 1 0 4 := by
  apply row_ok [0x30240c85625128944a80,0x5029180c85625128944a80,0x28248c85625128944a80,0x49158846425128944a80,0x180a45021101046423128944a25,0x804228189a46423128944a25,0x5029209c46423128944a25,0x69109c44a22118944a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row61113 : Row 7 1 1 1 3 := by
  apply row_ok [0x280d0542b128944aa0,0x29180d0542b128944aa0,0x248d0542b128944aa0,0x49150846833128944a80,0xc05228181844434118944a25,0x6029140d06625128884a81,0x6031148d05625128884a81,0xd231109445822118944a25]
  decide +kernel
end Toroidal54CoarseCover

namespace Toroidal54CoarseCover
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row61122 : Row 7 1 1 2 2 := by
  apply row_ok [0xac68321a0944ae0,0x148ac68321a0944ac0,0x248ac682c1289464a0,0x491a0c45425128905680,0x20280906825158a84a81,0x60321a0a042251208c4a81,0x30248d05625120884a81,0x5134904542c1208c4a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row61131 : Row 7 1 1 3 1 := by
  apply row_ok [0xa868341a0cc4ae0,0x148d0562a1609468c0,0x291508468341989468a0,0x49188d0542c128905680,0x6020190d04825140b05681,0x5029180c86625160904881,0x30248d06625120885881,0x491a0c46625120885881]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row61140 : Row 7 1 1 4 0 := by
  apply row_ok [0xa86834160d066e0,0x148a86834198b068c0,0x248d05433160b068a0,0x491a0d0422c198905480,0x60321a0a06620120b05881,0x60321a0d05021120b04681,0x6031148d06824110b05681,0x6232148904234158b05881]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row61203 : Row 7 1 2 0 3 := by
  apply row_ok [0x30140ac642b128944aa0,0x29140ac642b128944aa0,0x248ac642b128944aa0,0x49108ac6433128944a80,0x100845029181244632118944a25,0xc05228189844632118944a25,0x5021249c44632118944a25,0x5134904462a118944a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row61212 : Row 7 1 2 1 2 := by
  apply row_ok [0xd0562a158944ae0,0x148d0562a158944ac0,0x248d056331289454a0,0x5232188ac4225160945680,0x28280ac6625120884a81,0x5029180c866251208c4a81,0x30248ac6625120884a81,0x413494448331908c4a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row61221 : Row 7 1 2 2 1 := by
  apply row_ok [0xa86834158cc4ae0,0x148a868341989456c0,0x248d054331609456a0,0x49190c46625160b05680,0x30200c86825158b05681,0x6029140d06625160886681,0x6031148d05625160886681,0x6232148904225158b05681]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row61230 : Row 7 1 2 3 0 := by
  apply row_ok [0xa856341a0d066e0,0x148ac6832198b068c0,0x29190c4562b160b068a0,0x522a108d06234198905680,0x20280906834158a84681,0x4031180c86824158b05681,0x30248d06624110b05681,0x5134904542c1208c6823]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row61302 : Row 7 1 3 0 2 := by
  apply row_ok [0xc8562b158944ae0,0x148c8562b158944ac0,0x248ac642b198944aa0,0x49158ac62251288c6480,0x180a450311010456231908c4a25,0x6031100cc6625158a84a81,0x6031148cc6625128a84681,0xe22910924462a1588c4a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row61311 : Row 7 1 3 1 1 := by
  apply row_ok [0xac6832158cc4ae0,0x148ac68321989456c0,0x29190c4562b1609456a0,0x522a108d06225198cc5680,0x30190cc8025158b05681,0x4031180c86825118ac5681,0x30288cc6825158a84681,0x51198a46825158a84681]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row61320 : Row 7 1 3 2 0 := by
  apply row_ok [0xd0562a158b066e0,0x148d0562a160cc56c0,0x29150846834198cc56a0,0x5232188ac4233160b05680,0x60321a0d050201588c4681,0x6032198804224158b05681,0x30288cc682b110b05681,0x413494448331908c6823]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row61401 : Row 7 1 4 0 1 := by
  apply row_ok [0x28180a8562b128cc66a0,0x29180a8562b128cc66a0,0x248a8562b128cc66a0,0x491588456251988c6480,0x180c4402114124462b118c84625,0x6032198804225118ac5681,0x30288cc6625158a84681,0x41349444633198c84625]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row61410 : Row 7 1 4 1 0 := by
  apply row_ok [0xc8562b158b066e0,0x148c8562b160cc56c0,0x248ac642c198cc56a0,0x49158ac6233198905480,0x60321a0a066201588c4681,0x6032198cc4021158b04681,0x6031148cc662b110b05681,0x5232188ac42331208c4681]
  decide +kernel
end Toroidal54CoarseCover

namespace Toroidal54CoarseCover
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row61500 : Row 7 1 5 0 0 := by
  apply row_ok [0x140ac5632158cc66c0,0x148ac5632158cc66c0,0x5029108ac5632198cc5680,0x49108ac6433198ac4680,0x6028190cc66201588c4681,0x603219880522b1588c4681,0x30190cc662b2088c4681,0x691898446331188c6423]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row62004 : Row 7 2 0 0 4 := by
  apply row_ok [0x70340944a20110884a25,0x6028148c85425128944a80,0x5232188a05425128944a80,0x49190c45425128944a80,0x30148a06220188a45422128944a25,0x6029140c90222128944a25,0x6031349045422128944a25,0xd231149044a25110884a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row62013 : Row 7 2 0 1 3 := by
  apply row_ok [0x30140c85434128944aa0,0x29140c85434128944aa0,0x248c85434128944aa0,0x522a108d06225128946480,0x180c4402114104642a120944a25,0x60321a0a04225128884a81,0x4031209a4642a120944a25,0x49309444432120944a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row62022 : Row 7 2 0 2 2 := by
  apply row_ok [0xa868321a0944ae0,0x148a868321a0944ac0,0x291508468321289468a0,0x49188d05425128905480,0x30190d09025120884a81,0x5029180c86825120884a81,0x5029209c44832150904a25,0x69109c44822150904a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row62031 : Row 7 2 0 3 1 := by
  apply row_ok [0xa868341609464e0,0x148a8682c1909468c0,0x29190d05421128b068a0,0x49190c46825160905480,0x60321a0a05425100904881,0x60321a0d05021128885881,0x6031148d06824150884a81,0xd231109445822120a84825]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row62040 : Row 7 2 0 4 0 := by
  apply row_ok [0x180c8682a1a0b058c0,0x148c8682a1a0b058c0,0x29190c4682a160b068a0,0x522a108d0622c190d04880,0x30190d06848120885881,0x60321a0a04234120885881,0x5021249c4482c120c85424,0x61149c448341a0c85424]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row62103 : Row 7 2 1 0 3 := by
  apply row_ok [0x28180a8642b128944aa0,0x29180a8642b128944aa0,0x248a8642b128944aa0,0x5232188ac4225128945480,0x100845029181445432118944a25,0x5029180c86625128884a81,0x4021289a45432118944a25,0x4938904442a118944a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row62112 : Row 7 2 1 1 2 := by
  apply row_ok [0xc85434158944ae0,0x148c85434158944ac0,0x29190d054211289456a0,0x49190c45425128905680,0x30240c86625120884a81,0x6029140c85625120884a81,0x6031148d06625150884a81,0x5232188ac4225120884a81]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row62121 : Row 7 2 1 2 1 := by
  apply row_ok [0xa856321a09468e0,0x148a856321a09468c0,0x29190c4682a1609456a0,0x522a108d06225190905680,0x6028190cc5425100904881,0x30190d0502b1289044a1,0x30190d056211289044a1,0x49190c46625120885881]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row62130 : Row 7 2 1 3 0 := by
  apply row_ok [0xa85634190d068e0,0x148c8682a1a0b056c0,0x29150846832198b068a0,0x52321a0a84231160905680,0x60321a0d05020110b05681,0x60321a0a06224110b05681,0x30190d06824208a84681,0x69109c44822150906823]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row62202 : Row 7 2 2 0 2 := by
  apply row_ok [0xc8562a158944ae0,0x148c8562a158944ac0,0x29190c4562a1289456a0,0x49108ac64251288c6480,0x6028190cc5625100884a81,0x4031180c86625158a84a81,0x602928984462a1908c4a25,0x691898446221908c4a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row62211 : Row 7 2 2 1 1 := by
  apply row_ok [0xc8682a1589456e0,0x148c8682a1589456c0,0x29150846832128cc56a0,0x5232188ac4225120a85680,0x6020190d04425140ac5681,0x30140c8662b1289044a1,0x30190cc4821128ac54a1,0x51190a46825158a84681]
  decide +kernel
end Toroidal54CoarseCover

namespace Toroidal54CoarseCover
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row62220 : Row 7 2 2 2 0 := by
  apply row_ok [0xa85634190d066e0,0x148a8682c190cc56c0,0x29190d05421160cc56a0,0x49150845832198905680,0x60321a0a06620110b05681,0x6031100c8682b110b05681,0x20288c86834158a84681,0x6232148904234158a84681]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row62301 : Row 7 2 3 0 1 := by
  apply row_ok [0xc8562b1989454e0,0x148c856331509456c0,0x29150ac6431128cc56a0,0x491508456251988c6480,0x6032198804425140ac5681,0x6032198cc4021128a84681,0x6031148cc662b150884a81,0xd221189046622118c84625]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row62310 : Row 7 2 3 1 0 := by
  apply row_ok [0xc8682b150ac56e0,0x148a856321a0cc56c0,0x29190c4562a160cc56a0,0x522a158c86221198905680,0x6028190cc6620110b05681,0x603219880522b110b05681,0x6032198904229158a84681,0x691898446221908c6823]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row62400 : Row 7 2 4 0 0 := by
  apply row_ok [0x140a85632158cc66c0,0x148a85632158cc66c0,0x29150845632198cc56a0,0x5232188ac4233150ac4680,0x30190cc6640158a84681,0x6032198804233158a84681,0x6031249844633118a86423,0x7114984462b158a86423]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row63003 : Row 7 3 0 0 3 := by
  apply row_ok [0x48480944022150884a25,0x5021480944022150884a25,0xc0622924100642a110944a25,0x180a4502114900642a110944a25,0x180a4503110104642a110944a25,0x1246431108c4802a110944a25,0xc06249109244a22150884a25,0xd231109444a22150884a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row63012 : Row 7 3 0 1 2 := by
  apply row_ok [0xc8682a150944ae0,0x148c8682a150944ac0,0x29190c4682a1289454a0,0x29191445425128905480,0x100845029181244432150904a25,0xc05228189844432150904a25,0x5021249c44432150904a25,0x51349045422150904a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row63021 : Row 7 3 0 2 1 := by
  apply row_ok [0xc8682a1509468e0,0x148c8682a1509468c0,0x29150846832128b064a0,0x52321a0a84231128905480,0x6020190d04425140a86881,0x60321a0a06224150884a81,0x6031249845822190a84825,0x7114984582a190a84825]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row63030 : Row 7 3 0 3 0 := by
  apply row_ok [0xc86834150a858e0,0x148a85834190c868c0,0x29190d05421160b064a0,0x2919144682a160905480,0x180a4503110104682c110c85424,0x30190d068281509044a1,0x6031148d1022c110c85424,0xc229189244832120c85424]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row63102 : Row 7 3 1 0 2 := by
  apply row_ok [0xa85632190944ae0,0x148a85632190944ac0,0x248a864331289454a0,0x291510464251288c6480,0x180c4402114124442a1908c4a25,0xa05230109c4442a1908c4a25,0x603124984442a1908c4a25,0x413494464221908c4a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row63111 : Row 7 3 1 1 1 := by
  apply row_ok [0xc8682b1509454e0,0x148c8682b1509454c0,0x29190d05421128cc54a0,0x49190c46625120a85480,0x60321a0a05425100886681,0x6031100c8682b150884a81,0x6031349045422160c84625,0xe22114904682a150c84625]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row63120 : Row 7 3 1 2 0 := by
  apply row_ok [0xc86834150a856e0,0x148a85632160c868c0,0x29190c4682a160cc54a0,0x3119124682b150b05480,0x100845029181244432150906823,0x30190d0502a1989044a1,0x30188c8682b1509044a1,0x51349045422150906823]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row63201 : Row 7 3 2 0 1 := by
  apply row_ok [0xa856321909456e0,0x148a856321909456c0,0x29190c4562a128cc54a0,0x522a158c862211288c6480,0x6028190cc5425100886681,0x603219880522b150884a81,0x6029289845622150c84625,0x41389245632150c84625]
  decide +kernel
end Toroidal54CoarseCover

namespace Toroidal54CoarseCover
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row63210 : Row 7 3 2 1 0 := by
  apply row_ok [0xa85634190c856e0,0x148c8682a198a856c0,0x29150846832198cc54a0,0x5232188ac4233120a85480,0x180c4402114124442a1908c6823,0x30140c8662a1989044a1,0x30148c8662b1509044a1,0x413494464221908c6823]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row63300 : Row 7 3 3 0 0 := by
  apply row_ok [0xa8562b190c866e0,0x148c8662b150a856c0,0x29150ac6431198cc54a0,0x291510456321988c6480,0x180a4503110104662b110a86423,0x30190cc6620158a844a1,0x6031148cd022b110a86423,0xe22910924462a118a86423]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row64002 : Row 7 4 0 0 2 := by
  apply row_ok [0xc85432150944ae0,0x148c85432150944ac0,0x30148a04220180a04432150884a25,0xc06220249204432150884a25,0xc05228181844432150884a25,0xc05228189844432150884a25,0x30349844432150884a25,0xa269108a45422150884a25]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row64011 : Row 7 4 0 1 1 := by
  apply row_ok [0xa854341909464e0,0x148a854341909464c0,0x180a45021181005422190a84825,0xa04220289405422190a84825,0x180a45021101445422190a84825,0x806230109a45422190a84825,0x6029289845422190a84825,0x4138924642a190a84825]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row64020 : Row 7 4 0 2 0 := by
  apply row_ok [0xa85434190c868e0,0x148c8682a150b064c0,0x5029150a86831190c84880,0x6222120c85221192205424,0x180c4402114124482a110c85424,0xa05230109c4482a110c85424,0x603124984482a110c85424,0x41349444832110c85424]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row64101 : Row 7 4 1 0 1 := by
  apply row_ok [0xc8642b1509454e0,0x148c8642b1509454c0,0x180a45021141006422150c84625,0xc06220209206422150c84625,0x180a45021101046422150c84625,0x804228189a46422150c84625,0x5029209c46422150c84625,0x51309245432150c84625]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row64110 : Row 7 4 1 1 0 := by
  apply row_ok [0xc8542a160c866e0,0x148c8542a160c866c0,0x30190c8562a208905480,0xc06220249204432150886823,0xc05228181844432150886823,0xc05228189844432150886823,0x30349844432150886823,0xa269108a45422150886823]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row64200 : Row 7 4 2 0 0 := by
  apply row_ok [0xc8642b150a856e0,0x148a85632190cc54c0,0x6029190c85621150a84680,0x4222118a85231152406423,0x100845029181244632110a86423,0xc05228189844632110a86423,0x5021249c44632110a86423,0x5134904462a110a86423]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row65001 : Row 7 5 0 0 1 := by
  apply row_ok [0x0,0x6028148c85425190a90022,0x804228149c05422190a84425,0x30188804228148c05422190a84425,0x30148a06220188a45422190a84425,0x6029140c90222190a84425,0x6031349045422190a84425,0x3119224822a110a84425]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row65010 : Row 7 5 0 1 0 := by
  apply row_ok [0x30190d0902a190a90022,0x6031100886422192205424,0x180c4402110120642a110c85424,0xc0522820900642a110c85424,0x180c4402114104642a110c85424,0xa04220149c4642a110c85424,0x4031209a4642a110c85424,0x49309444432110c85424]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row65100 : Row 7 5 1 0 0 := by
  apply row_ok [0x30240c8662a190a90022,0x5021100885422152406423,0x100845029101405432110a86423,0xa05230289005432110a86423,0x100845029181445432110a86423,0xc06220149845432110a86423,0x4021289a45432110a86423,0x4938904442a110a86423]
  decide +kernel
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem row66000 : Row 7 6 0 0 0 := by
  apply row_ok [0x0,0x0,0xc0622924100642a110c85422,0x180a4502114900642a110c85422,0x180a4503110104642a110c85422,0x1246431108c4802a110c85422,0x0,0x0]
  decide +kernel
end Toroidal54CoarseCover

namespace Toroidal54CoarseCover
theorem tally6 (a b c d:ℕ) (mass:a+b+c+d=6) : Row 7 a b c d := by
  have ha:a ≤ 6:=by omega
  interval_cases a
  · have hb:b ≤ 6:=by omega
    interval_cases b
    · have hc:c ≤ 6:=by omega
      interval_cases c
      · have hd:d=6:=by omega
        subst d
        exact row60006
      · have hd:d=5:=by omega
        subst d
        exact row60015
      · have hd:d=4:=by omega
        subst d
        exact row60024
      · have hd:d=3:=by omega
        subst d
        exact row60033
      · have hd:d=2:=by omega
        subst d
        exact row60042
      · have hd:d=1:=by omega
        subst d
        exact row60051
      · have hd:d=0:=by omega
        subst d
        exact row60060
    · have hc:c ≤ 5:=by omega
      interval_cases c
      · have hd:d=5:=by omega
        subst d
        exact row60105
      · have hd:d=4:=by omega
        subst d
        exact row60114
      · have hd:d=3:=by omega
        subst d
        exact row60123
      · have hd:d=2:=by omega
        subst d
        exact row60132
      · have hd:d=1:=by omega
        subst d
        exact row60141
      · have hd:d=0:=by omega
        subst d
        exact row60150
    · have hc:c ≤ 4:=by omega
      interval_cases c
      · have hd:d=4:=by omega
        subst d
        exact row60204
      · have hd:d=3:=by omega
        subst d
        exact row60213
      · have hd:d=2:=by omega
        subst d
        exact row60222
      · have hd:d=1:=by omega
        subst d
        exact row60231
      · have hd:d=0:=by omega
        subst d
        exact row60240
    · have hc:c ≤ 3:=by omega
      interval_cases c
      · have hd:d=3:=by omega
        subst d
        exact row60303
      · have hd:d=2:=by omega
        subst d
        exact row60312
      · have hd:d=1:=by omega
        subst d
        exact row60321
      · have hd:d=0:=by omega
        subst d
        exact row60330
    · have hc:c ≤ 2:=by omega
      interval_cases c
      · have hd:d=2:=by omega
        subst d
        exact row60402
      · have hd:d=1:=by omega
        subst d
        exact row60411
      · have hd:d=0:=by omega
        subst d
        exact row60420
    · have hc:c ≤ 1:=by omega
      interval_cases c
      · have hd:d=1:=by omega
        subst d
        exact row60501
      · have hd:d=0:=by omega
        subst d
        exact row60510
    · have hc:c ≤ 0:=by omega
      interval_cases c
      · have hd:d=0:=by omega
        subst d
        exact row60600
  · have hb:b ≤ 5:=by omega
    interval_cases b
    · have hc:c ≤ 5:=by omega
      interval_cases c
      · have hd:d=5:=by omega
        subst d
        exact row61005
      · have hd:d=4:=by omega
        subst d
        exact row61014
      · have hd:d=3:=by omega
        subst d
        exact row61023
      · have hd:d=2:=by omega
        subst d
        exact row61032
      · have hd:d=1:=by omega
        subst d
        exact row61041
      · have hd:d=0:=by omega
        subst d
        exact row61050
    · have hc:c ≤ 4:=by omega
      interval_cases c
      · have hd:d=4:=by omega
        subst d
        exact row61104
      · have hd:d=3:=by omega
        subst d
        exact row61113
      · have hd:d=2:=by omega
        subst d
        exact row61122
      · have hd:d=1:=by omega
        subst d
        exact row61131
      · have hd:d=0:=by omega
        subst d
        exact row61140
    · have hc:c ≤ 3:=by omega
      interval_cases c
      · have hd:d=3:=by omega
        subst d
        exact row61203
      · have hd:d=2:=by omega
        subst d
        exact row61212
      · have hd:d=1:=by omega
        subst d
        exact row61221
      · have hd:d=0:=by omega
        subst d
        exact row61230
    · have hc:c ≤ 2:=by omega
      interval_cases c
      · have hd:d=2:=by omega
        subst d
        exact row61302
      · have hd:d=1:=by omega
        subst d
        exact row61311
      · have hd:d=0:=by omega
        subst d
        exact row61320
    · have hc:c ≤ 1:=by omega
      interval_cases c
      · have hd:d=1:=by omega
        subst d
        exact row61401
      · have hd:d=0:=by omega
        subst d
        exact row61410
    · have hc:c ≤ 0:=by omega
      interval_cases c
      · have hd:d=0:=by omega
        subst d
        exact row61500
  · have hb:b ≤ 4:=by omega
    interval_cases b
    · have hc:c ≤ 4:=by omega
      interval_cases c
      · have hd:d=4:=by omega
        subst d
        exact row62004
      · have hd:d=3:=by omega
        subst d
        exact row62013
      · have hd:d=2:=by omega
        subst d
        exact row62022
      · have hd:d=1:=by omega
        subst d
        exact row62031
      · have hd:d=0:=by omega
        subst d
        exact row62040
    · have hc:c ≤ 3:=by omega
      interval_cases c
      · have hd:d=3:=by omega
        subst d
        exact row62103
      · have hd:d=2:=by omega
        subst d
        exact row62112
      · have hd:d=1:=by omega
        subst d
        exact row62121
      · have hd:d=0:=by omega
        subst d
        exact row62130
    · have hc:c ≤ 2:=by omega
      interval_cases c
      · have hd:d=2:=by omega
        subst d
        exact row62202
      · have hd:d=1:=by omega
        subst d
        exact row62211
      · have hd:d=0:=by omega
        subst d
        exact row62220
    · have hc:c ≤ 1:=by omega
      interval_cases c
      · have hd:d=1:=by omega
        subst d
        exact row62301
      · have hd:d=0:=by omega
        subst d
        exact row62310
    · have hc:c ≤ 0:=by omega
      interval_cases c
      · have hd:d=0:=by omega
        subst d
        exact row62400
  · have hb:b ≤ 3:=by omega
    interval_cases b
    · have hc:c ≤ 3:=by omega
      interval_cases c
      · have hd:d=3:=by omega
        subst d
        exact row63003
      · have hd:d=2:=by omega
        subst d
        exact row63012
      · have hd:d=1:=by omega
        subst d
        exact row63021
      · have hd:d=0:=by omega
        subst d
        exact row63030
    · have hc:c ≤ 2:=by omega
      interval_cases c
      · have hd:d=2:=by omega
        subst d
        exact row63102
      · have hd:d=1:=by omega
        subst d
        exact row63111
      · have hd:d=0:=by omega
        subst d
        exact row63120
    · have hc:c ≤ 1:=by omega
      interval_cases c
      · have hd:d=1:=by omega
        subst d
        exact row63201
      · have hd:d=0:=by omega
        subst d
        exact row63210
    · have hc:c ≤ 0:=by omega
      interval_cases c
      · have hd:d=0:=by omega
        subst d
        exact row63300
  · have hb:b ≤ 2:=by omega
    interval_cases b
    · have hc:c ≤ 2:=by omega
      interval_cases c
      · have hd:d=2:=by omega
        subst d
        exact row64002
      · have hd:d=1:=by omega
        subst d
        exact row64011
      · have hd:d=0:=by omega
        subst d
        exact row64020
    · have hc:c ≤ 1:=by omega
      interval_cases c
      · have hd:d=1:=by omega
        subst d
        exact row64101
      · have hd:d=0:=by omega
        subst d
        exact row64110
    · have hc:c ≤ 0:=by omega
      interval_cases c
      · have hd:d=0:=by omega
        subst d
        exact row64200
  · have hb:b ≤ 1:=by omega
    interval_cases b
    · have hc:c ≤ 1:=by omega
      interval_cases c
      · have hd:d=1:=by omega
        subst d
        exact row65001
      · have hd:d=0:=by omega
        subst d
        exact row65010
    · have hc:c ≤ 0:=by omega
      interval_cases c
      · have hd:d=0:=by omega
        subst d
        exact row65100
  · have hb:b ≤ 0:=by omega
    interval_cases b
    · have hc:c ≤ 0:=by omega
      interval_cases c
      · have hd:d=0:=by omega
        subst d
        exact row66000
end Toroidal54CoarseCover

namespace Toroidal54CoarseCover
open Toroidal54Inter

theorem cover (h:Fin 6→ℕ) (t:ℕ) (lo:3 ≤ t) (hi:t ≤ 6)
    (pairs:h 0+h 1=19-2*t) (triples:h 2+h 3+h 4+h 5=t) :
    (∃steps,run3 (fun _=>0) h steps=true) ∨ Exceptional h := by
  have row:Row (19-2*t) (h 2) (h 3) (h 4) (h 5) := by
    interval_cases t
    · exact tally3 _ _ _ _ triples
    · exact tally4 _ _ _ _ triples
    · exact tally5 _ _ _ _ triples
    · exact tally6 _ _ _ _ triples
  have value:=row (h 1) (by omega)
  have eq:atRow (19-2*t) (h 1) (h 2) (h 3) (h 4) (h 5)=h := by
    funext j;fin_cases j <;> simp [atRow] <;> omega
  exact eq ▸ value
end Toroidal54CoarseCover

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
open Finset ToroidalSide54Lane ToroidalSide54OneSchedule ToroidalThreeHorizontal
variable {I:Type*} [DecidableEq I]

def occ (O:Finset K) (r:L) := (slice O r).card
def increment (a b r:L) : ℕ := (if r=a then 1 else 0)+(if r=b then 1 else 0)

theorem grow (O:Finset K) (s:Finset I) (E:I→Finset K) (t:Step)
    (size:s.card=t.k) (away:∀i∈s,Disjoint O (E i))
    (apart:∀i∈s,∀j∈s,i≠j→Disjoint (E i) (E j))
    (count:∀i∈s,∀r,occ (E i) r=increment t.a t.b r) :
    occ (O∪s.biUnion E)=advance (occ O) t := by
  classical
  funext r
  let keep (B:Finset K):=B.filter (fun x=> lane x=r)
  have filtered : keep (O∪s.biUnion E)=keep O ∪ s.biUnion (fun i=> keep (E i)) := by
    ext x
    simp only [keep,mem_filter,mem_union,mem_biUnion]
    grind
  have one : Disjoint (keep O) (s.biUnion (fun i=> keep (E i))) := by
    refine disjoint_left.mpr ?_
    intro x old fresh
    obtain ⟨i,hi,inside⟩:=mem_biUnion.mp fresh
    exact disjoint_left.mp (away i hi) (mem_filter.mp old).1 (mem_filter.mp inside).1
  have two : (s:Set I).PairwiseDisjoint (fun i=> keep (E i)) :=
    fun i hi j hj ne => (apart i hi j hj ne).mono (filter_subset _ _) (filter_subset _ _)
  have per (i) (hi:i∈s): (keep (E i)).card=increment t.a t.b r :=
    (slice_card (E i) r).symm.trans (count i hi r)
  change (slice (O∪s.biUnion E) r).card=_
  rw [slice_card]
  change (keep (O∪s.biUnion E)).card=_
  rw [filtered,card_union_of_disjoint one,card_biUnion two,sum_congr rfl per,sum_const,nsmul_eq_mul,size]
  have old : (keep O).card=occ O r := (slice_card O r).symm
  rw [old]
  simp only [Nat.cast_id]
  unfold increment advance
  by_cases a:r=t.a <;> by_cases b:r=t.b
  · simp only [if_pos a,if_pos b,Nat.mul_add,Nat.mul_one] <;> omega
  · simp only [if_pos a,if_neg b,Nat.mul_add,Nat.mul_one,Nat.mul_zero] <;> omega
  · simp only [if_neg a,if_pos b,Nat.mul_add,Nat.mul_one,Nat.mul_zero] <;> omega
  · simp only [if_neg a,if_neg b,Nat.mul_add,Nat.mul_zero] <;> omega

theorem mono_occ (E:Finset K) (a r:L) (size:E.card=2) (mono:∀x∈E,lane x=a) :
    occ E r=increment a a r := by
  unfold occ
  rw [slice_card]
  by_cases eq:r=a
  · subst r
    rw [filter_eq_self.mpr mono,size]
    simp [increment]
  · have empty : E.filter (fun x=> lane x=r)=∅ := by
      apply filter_eq_empty_iff.mpr
      intro x hx e
      exact eq (e.symm.trans (mono x hx))
    rw [empty];simp [increment,eq]

theorem cross_occ (a b r:L) (u v:F) (ne:a≠b) :
    occ {make a u,make b v} r=increment a b r := by
  have diff : make a u ≠ make b v := fun h=> ne (by simpa only [lane_make] using congrArg lane h)
  unfold occ
  rw [slice_card]
  by_cases e:r=a <;> by_cases f:r=b
  · exact False.elim (ne (e.symm.trans f))
  · simp [filter_insert,filter_singleton,lane_make,increment,e,f,ne,ne.symm]
  · simp [filter_insert,filter_singleton,lane_make,increment,e,f,ne,ne.symm]
  · simp [filter_insert,filter_singleton,lane_make,increment,e,f,Ne.symm e,Ne.symm f]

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


namespace ToroidalSide54TwoGeometry
open Finset ToroidalSide54Lane Toroidal54Execute ToroidalThreeHorizontal ToroidalLinkedPairs

theorem lane_sum (A:Finset K) : (∑r,occ A r)=A.card := by
  simp only [occ,slice_card]
  simpa using sum_card_fiberwise_eq_card_filter A (univ:Finset L) lane

theorem mono_pair (A:Finset K) (size:A.card=2) (bad:¬Set.InjOn lane (A:Set K)) :
    ∃r:L,∀x∈A,lane x=r := by
  have small:(A.image lane).card ≤ 1 := by
    have h: (A.image lane).card < A.card := by
      apply lt_of_le_of_ne card_image_le
      intro e
      exact bad (card_image_iff.mp e)
    omega
  obtain ⟨r,sub⟩:=card_le_one_iff_subset_singleton.mp small
  exact ⟨r,fun x hx=> mem_singleton.mp (sub (mem_image_of_mem lane hx))⟩

theorem rainbow_occ (A:Finset K) (one:occ A=fun _=>1) : Set.InjOn lane (A:Set K) := by
  intro x hx y hy e
  have cnt:(A.filter (fun z=> lane z=lane x)).card ≤ 1:=by
    rw [←slice_card];exact (congrFun one (lane x)).le
  exact card_le_one.mp cnt x (mem_filter.mpr ⟨hx,rfl⟩) y (mem_filter.mpr ⟨hy,e.symm⟩)

private theorem translated (A:Finset K) (t:K) (r:L) : occ (shift A t) r=occ A (r-lane t) := by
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
  simp only [occ,slice_card]
  rw [eq]
  exact card_map _

theorem sum_occ (A B:Finset K) (sep:Disjoint A B) (r:L) :
    occ (A∪B) r=occ A r+occ B r := by
  simp only [occ,slice_card,filter_union]
  exact card_union_of_disjoint (sep.mono (filter_subset ..) (filter_subset ..))

/-- Prescribing the relative lane rotation rules out at most nine of eighteen translations. -/
theorem place (A B:Finset K) (ha:A.card=3) (hb:B.card=3) (e:L) :
    ∃t:K,Disjoint A (shift B t) ∧ occ (A∪shift B t)=(fun r=> occ A r+occ B (r-e)) := by
  let cand:Finset K:=(univ:Finset F).image (make e)
  have cnt:cand.card=18 := by
    rw [card_image_of_injOn];rfl
    intro x hx y hy eq
    simpa only [site_make] using congrArg site eq
  have ban:=diff_le A B
  rw [ha,hb] at ban
  obtain ⟨t,ht,free⟩:=exists_mem_notMem_of_card_lt_card
    (show (ToroidalSide35Difference.diff A B).card < cand.card by omega)
  have apart:=avoid free
  obtain ⟨x,_,eq⟩:=mem_image.mp ht
  have rot:lane t=e:=by rw [←eq,lane_make]
  exact ⟨t,apart,funext (fun r=> by rw [sum_occ _ _ apart,translated,rot])⟩
end ToroidalSide54TwoGeometry

namespace Toroidal54Class
open Finset ToroidalThreeHorizontal
abbrev K := Fin 54
abbrev Q := Fin 24
abbrev Nine := Fin 9
abbrev Three := Fin 3
def coarse : Q→Fin 6 := ![0,1,1,0,1,2,2,2,2,3,3,3,3,3,3,4,4,4,4,4,4,5,5,5]
private def turn : Q→Three := ![0,0,1,0,0,1,1,1,1,2,1,1,2,2,1,1,0,1,1,1,0,0,0,0]
private def pairTag : Nine→Q×Nine := ![(0,0),(1,0),(2,0),(3,0),(4,0),(4,4),(3,3),(2,2),(1,1)]
private def tripleTag (a b:Nine) : Q×Nine := (![![(5,8),(9,7),(16,6),(7,5),(13,4),(18,8),(6,8),(10,8),(15,8)],![(9,7),(15,7),(21,6),(11,5),(19,4),(23,7),(12,7),(17,7),(21,7)],![(16,6),(21,6),(10,6),(17,5),(22,4),(14,3),(20,6),(22,6),(11,6)],![(7,5),(11,5),(17,5),(6,5),(12,4),(20,3),(8,2),(14,5),(19,5)],![(13,4),(19,4),(22,4),(12,4),(18,4),(23,3),(14,8),(20,8),(23,8)],![(18,8),(23,7),(14,3),(20,3),(23,3),(13,8),(19,8),(22,8),(12,8)],![(6,8),(12,7),(20,6),(8,2),(14,8),(19,8),(7,8),(11,8),(17,8)],![(10,8),(17,7),(22,6),(14,5),(20,8),(22,8),(11,8),(16,8),(21,8)],![(15,8),(21,7),(11,6),(19,5),(23,8),(12,8),(17,8),(21,8),(9,8)]] a) b
private def bit (a b:Nine) : ℕ := if a=b then 1 else 0
private theorem pair_table : ∀a:Nine, (pairTag a).1.val<5 ∧ ∀r:Nine,
    bit 0 (r-(pairTag a).2)+bit a (r-(pairTag a).2)=ToroidalSide54NineLayers.base (pairTag a).1 r := by decide +kernel
private theorem triple_table : ∀a b:Nine, 5≤(tripleTag a b).1.val ∧ ∀r:Nine,
    bit 0 (r-(tripleTag a b).2)+bit a (r-(tripleTag a b).2)+bit b (r-(tripleTag a b).2)
      =ToroidalSide54NineLayers.base (tripleTag a b).1 r := by decide +kernel

private theorem insert_count (a:K) (A:Finset K) (fresh:a∉A) (r:Nine) :
    ToroidalSide54NineLayers.occ9 (insert a A) r =
    bit (ToroidalSide54NineLayers.lane a) r+ToroidalSide54NineLayers.occ9 A r := by
  simp only [ToroidalSide54NineLayers.occ9,ToroidalSide54NineLayers.slice_card,filter_insert]
  by_cases e:ToroidalSide54NineLayers.lane a=r
  · have hm:a∉A.filter (fun x=> ToroidalSide54NineLayers.lane x=r):=fun h=> fresh (mem_filter.mp h).1
    simp [e,bit,card_insert_of_notMem hm,Nat.add_comm]
  · simp [e,bit]
private theorem singleton_count (a:K) (r:Nine) :
    ToroidalSide54NineLayers.occ9 {a} r=bit (ToroidalSide54NineLayers.lane a) r := by
  simp only [ToroidalSide54NineLayers.occ9,ToroidalSide54NineLayers.slice_card,filter_singleton]
  by_cases e:ToroidalSide54NineLayers.lane a=r <;> simp [bit,e]
private theorem bit_cancel (x a r s:Nine) : bit x (r-(s-a))=bit (x-a) (r-s) := by
  have e : x=r-(s-a) ↔ x-a=r-s := by
    constructor
    · intro h;rw [h];abel
    · intro h;calc
        x=x-a+a := by abel
        _=_ := by rw [h];abel
  simp only [bit,e]

def down (i:Nine) : Three := Fin.ofNat 3 i.val
def collect (v:Nine→ℕ) (r:Three) : ℕ := ∑i∈univ.filter (fun i=> down i=r),v i
private theorem coarse_table : ∀(q:Q)(r:Three),
    collect (ToroidalSide54NineLayers.base q) (r-turn q)=Toroidal54Inter.shape (coarse q) r := by
  decide +kernel

theorem physical_collect (A:Finset K) (r:Three) :
    collect (ToroidalSide54NineLayers.occ9 A) r=Toroidal54Execute.occ A r := by
  have e : ∀x:K,down (ToroidalSide54NineLayers.lane x)=ToroidalSide54Lane.lane x := by decide +kernel
  simpa only [collect,ToroidalSide54NineLayers.occ9,Toroidal54Execute.occ,
    ToroidalSide54NineLayers.slice_card,ToroidalSide54Lane.slice_card,mem_filter,mem_univ,true_and,e]
    using sum_card_fiberwise_eq_card_filter A (univ.filter (fun i=> down i=r)) ToroidalSide54NineLayers.lane

private theorem after_fine (A:Finset K) (q:Q) (v:K)
    (fine:ToroidalSide54NineLayers.occ9 (shift A v)=ToroidalSide54NineLayers.base q) :
    ∃w:K,Toroidal54Execute.occ (shift A w)=Toroidal54Inter.shape (coarse q) := by
  let t:=ToroidalSide54Lane.make (turn q) 0
  refine ⟨v+t,funext (fun r=>?_)⟩
  rw [←ToroidalLinkedPairs.shift_twice,ToroidalSide54TwoGeometry.translated,
    show ToroidalSide54Lane.lane t=turn q from ToroidalSide54Lane.lane_make ..,
    ←physical_collect,fine,coarse_table]

theorem classify (A:Finset K) (size:A.card=2 ∨ A.card=3) :
    ∃q:Q,(q.val<5 ↔ A.card=2) ∧
      (∃v:K,ToroidalSide54NineLayers.occ9 (shift A v)=ToroidalSide54NineLayers.base q) ∧
      ∃w:K,Toroidal54Execute.occ (shift A w)=Toroidal54Inter.shape (coarse q) := by
  classical
  let l:=ToroidalSide54NineLayers.lane
  rcases size with h|h
  · obtain ⟨a,b,ne,eq⟩:=card_eq_two.mp h
    let i:=l b-l a
    let tag:=pairTag i
    let v:=ToroidalSide54NineLayers.make (tag.2-l a) 0
    have pos:ToroidalSide54NineLayers.lane v=tag.2-l a:=ToroidalSide54NineLayers.lane_make ..
    have fine:ToroidalSide54NineLayers.occ9 (shift A v)=ToroidalSide54NineLayers.base tag.1 := by
      funext r
      rw [ToroidalSide54NineLayers.translated,pos,eq,insert_count a _ (by simpa using ne),singleton_count]
      change bit (l a) (r-(tag.2-l a))+bit (l b) (r-(tag.2-l a))=_
      rw [bit_cancel,bit_cancel,sub_self]
      exact (pair_table i).2 r
    exact ⟨tag.1,iff_of_true (pair_table i).1 h,⟨v,fine⟩,after_fine A _ v fine⟩
  · obtain ⟨a,b,c,ab,ac,bc,eq⟩:=card_eq_three.mp h
    let i:=l b-l a
    let j:=l c-l a
    let tag:=tripleTag i j
    let v:=ToroidalSide54NineLayers.make (tag.2-l a) 0
    have pos:ToroidalSide54NineLayers.lane v=tag.2-l a:=ToroidalSide54NineLayers.lane_make ..
    have fine:ToroidalSide54NineLayers.occ9 (shift A v)=ToroidalSide54NineLayers.base tag.1 := by
      funext r
      rw [ToroidalSide54NineLayers.translated,pos,eq,insert_count a _ (by simp [ab,ac]),
        insert_count b _ (by simpa using bc),singleton_count]
      rw [←Nat.add_assoc]
      change bit (l a) (r-(tag.2-l a))+bit (l b) (r-(tag.2-l a))+bit (l c) (r-(tag.2-l a))=_
      rw [bit_cancel,bit_cancel,bit_cancel,sub_self]
      exact (triple_table i j).2 r
    exact ⟨tag.1,iff_of_false (Nat.not_lt.mpr (triple_table i j).1) (by omega),⟨v,fine⟩,after_fine A _ v fine⟩
end Toroidal54Class

namespace Toroidal54Class
open Finset ToroidalThreeHorizontal
variable {I:Type*} [DecidableEq I]

def hist {J:Type*} [DecidableEq J] (S:Finset I) (kind:I→J) (j:J) : ℕ :=
  (S.filter (fun i=> kind i=j)).card
def fold3 (h:Q→ℕ) (j:Fin 6) : ℕ := ∑q∈univ.filter (fun q=> coarse q=j),h q

theorem hist_coarse (S:Finset I) (kind:I→Q) :
    fold3 (hist S kind)=hist S (fun i=> coarse (kind i)) := by
  funext j
  simpa only [fold3,hist,mem_filter,mem_univ,true_and] using
    sum_card_fiberwise_eq_card_filter S (univ.filter (fun q=> coarse q=j)) kind

theorem family (R:I→Finset K) (P T:Finset I)
    (two:∀i∈P,(R i).card=2) (three:∀i∈T,(R i).card=3) :
    ∃(kind:I→Q)(v w:I→K), ∀i∈P∪T,
      ((kind i).val<5 ↔ i∈P) ∧
      ToroidalSide54NineLayers.occ9 (shift (R i) (v i))=ToroidalSide54NineLayers.base (kind i) ∧
      Toroidal54Execute.occ (shift (R i) (w i))=Toroidal54Inter.shape (coarse (kind i)) := by
  classical
  have chooseOne (i:I) : ∃(j:Q)(a b:K),i∈P∪T →
      (j.val<5 ↔ i∈P) ∧
      ToroidalSide54NineLayers.occ9 (shift (R i) a)=ToroidalSide54NineLayers.base j ∧
      Toroidal54Execute.occ (shift (R i) b)=Toroidal54Inter.shape (coarse j) := by
    by_cases hi:i∈P∪T
    · obtain ⟨j,iff1,⟨a,ea⟩,b,eb⟩:=classify (R i) ((mem_union.mp hi).imp (two i) (three i))
      have iff2 : (R i).card=2 ↔ i∈P := by
        constructor
        · intro h; exact (mem_union.mp hi).resolve_right (fun ht=> by have:=three i ht;omega)
        · exact two i
      exact ⟨j,a,b,fun _=>⟨iff1.trans iff2,ea,eb⟩⟩
    · exact ⟨0,0,0,fun h=>(hi h).elim⟩
  choose kind v w good using chooseOne
  exact ⟨kind,v,w,good⟩

theorem hist_pair (P T:Finset I) (kind:I→Q)
    (types:∀i∈P∪T,(kind i).val<5 ↔ i∈P) :
    (∑q∈univ.filter (fun q:Q=> q.val<5),hist (P∪T) kind q)=P.card := by
  have eq : (P∪T).filter (fun i=>(kind i).val<5)=P := by
    ext a
    simp only [mem_filter]
    exact ⟨fun h=>(types _ h.1).mp h.2,fun h=>⟨mem_union_left _ h,(types _ (mem_union_left _ h)).mpr h⟩⟩
  simpa only [hist,mem_filter,mem_univ,true_and,eq] using
    sum_card_fiberwise_eq_card_filter (P∪T) (univ.filter (fun q:Q=> q.val<5)) kind

theorem hist_triple (P T:Finset I) (kind:I→Q) (dis:Disjoint P T)
    (types:∀i∈P∪T,(kind i).val<5 ↔ i∈P) :
    (∑q∈univ.filter (fun q:Q=>5 ≤ q.val),hist (P∪T) kind q)=T.card := by
  have eq : (P∪T).filter (fun i=>5≤(kind i).val)=T := by
    ext a
    simp only [mem_filter]
    constructor
    · rintro ⟨h,ge⟩
      exact (mem_union.mp h).resolve_left (fun e=> Nat.not_lt_of_ge ge ((types _ h).mpr e))
    · intro h
      have hu:=mem_union_right P h
      exact ⟨hu,Nat.le_of_not_gt (fun lt=> disjoint_left.mp dis ((types _ hu).mp lt) h)⟩
  simpa only [hist,mem_filter,mem_univ,true_and,eq] using
    sum_card_fiberwise_eq_card_filter (P∪T) (univ.filter (fun q:Q=>5 ≤ q.val)) kind

end Toroidal54Class

namespace Toroidal54CoarseCover
open Finset Toroidal54Class
variable {I:Type*} [DecidableEq I]

theorem row_masses (P T:Finset I) (dis:Disjoint P T) (kind:I→Q)
    (rank:∀i∈P∪T,(kind i).val<5 ↔ i∈P) :
    let h:=fold3 (hist (P∪T) kind)
    h 0+h 1=P.card ∧ h 2+h 3+h 4+h 5=T.card := by
  classical
  dsimp only
  rw [hist_coarse]
  let f:=fun i=> coarse (kind i)
  let A:Finset (Fin 6):={0,1}
  let B:Finset (Fin 6):={2,3,4,5}
  have two : ∀q:Q,coarse q∈A ↔ q.val<5 := by decide +kernel
  have three : ∀q:Q,coarse q∈B ↔ 5 ≤ q.val := by decide +kernel
  have ep : (P∪T).filter (fun i=> f i∈A)=P := by
    ext i;rw [mem_filter]
    constructor
    · rintro ⟨h,m⟩;exact (rank i h).mp ((two _).mp m)
    · intro ip
      have h:=mem_union_left T ip
      exact ⟨h,(two _).mpr ((rank i h).mpr ip)⟩
  have et : (P∪T).filter (fun i=> f i∈B)=T := by
    ext i;rw [mem_filter]
    constructor
    · rintro ⟨h,m⟩
      exact (mem_union.mp h).resolve_left (fun ip=> Nat.not_lt_of_ge ((three _).mp m) ((rank i h).mpr ip))
    · intro it
      have h:=mem_union_right P it
      exact ⟨h,(three _).mpr (Nat.le_of_not_gt (fun low=> disjoint_left.mp dis ((rank i h).mp low) it))⟩
  have small:=sum_card_fiberwise_eq_card_filter (P∪T) A f
  have large:=sum_card_fiberwise_eq_card_filter (P∪T) B f
  rw [ep] at small
  rw [et] at large
  constructor
  · simpa [A,hist,f,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using small
  · simpa [B,hist,f,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using large

theorem cover_rows (P T:Finset I) (dis:Disjoint P T) (kind:I→Q)
    (rank:∀i∈P∪T,(kind i).val<5 ↔ i∈P) (lo:3 ≤ T.card) (hi:T.card ≤ 6)
    (size:P.card=19-2*T.card) :
    Fits (fold3 (hist (P∪T) kind)) := by
  have m:=row_masses P T dis kind rank
  exact cover _ T.card lo hi (m.1.trans size) m.2

end Toroidal54CoarseCover


namespace ToroidalSide54TwoGeometry
open Finset ToroidalSide54Lane Toroidal54Execute ToroidalThreeHorizontal ToroidalLinkedPairs ToroidalSide35Difference

/-- Count forbidden shifts of one fixed residue by the two rows' lane
occupancies. The fine coordinate has exactly eighteen choices. -/
theorem place_dot (A B:Finset K) (e:L) (room:(∑r:L,occ A r*occ B (r-e))<18) :
    ∃t:K,Disjoint A (shift B t) ∧ occ (A∪shift B t)=(fun r=> occ A r+occ B (r-e)) := by
  classical
  let piece (U:Finset K) (r:L) := U.filter (fun x=> lane x=r)
  let bad (r:L) := diff (piece A r) (piece B (r-e))
  let forbidden := univ.biUnion bad
  have cap:forbidden.card<18 := by
    apply card_biUnion_le.trans_lt
    apply lt_of_le_of_lt (sum_le_sum (fun r _=> diff_le (piece A r) (piece B (r-e)))) _
    simpa only [piece,←slice_card,occ] using room
  let cand:Finset K:=(univ:Finset F).image (make e)
  have cnt:cand.card=18 := by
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
  exact ⟨t,clear,funext (fun r=> by rw [sum_occ _ _ clear,ToroidalSide54TwoGeometry.translated,rot])⟩
end ToroidalSide54TwoGeometry

namespace ShufflePrime.Difference

variable {V K : Type*} [AddCommMonoid V] [CommRing K]
def delta (h : V) (f : V → K) (x : V) : K := f (x+h) - f x

/-- All mixed forward differences of the specified order vanish. -/
def vanishes : Nat → (V → K) → Prop
  | 0, f => ∀ x, f x=0
  | n+1, f => ∀ h, vanishes n (delta h f)

theorem zero (n : Nat) : vanishes n (fun _ : V => (0 : K)) := by
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro h; change vanishes n (fun _ : V => (0:K)-0); simpa using ih

private theorem plus {n : Nat} {f g : V → K} (hf : vanishes n f) (hg : vanishes n g) :
    vanishes n (fun x => f x+g x) := by
  induction n generalizing f g with
  | zero => intro x; change f x+g x=0; rw [hf x,hg x,add_zero]
  | succ n ih =>
    intro h
    have e : delta h (fun x => f x+g x) = fun x => delta h f x+delta h g x := by
      funext x; unfold delta; ring
    rw [e]
    exact ih (hf h) (hg h)

private theorem scale (b : K) {n : Nat} {f : V → K} (hf : vanishes n f) :
    vanishes n (fun x => b*f x) := by
  induction n generalizing f with
  | zero => intro x; change b*f x=0; rw [hf x,mul_zero]
  | succ n ih =>
    intro h
    have e : delta h (fun x => b*f x) = fun x => b*delta h f x := by
      funext x; unfold delta; ring
    rw [e]
    exact ih (hf h)

private theorem affine (l : V →+ K) (a : K) {n : Nat} {f : V → K} (hf : vanishes n f) :
    vanishes (n+1) (fun x => (l x+a)*f x) := by
  induction n generalizing a f with
  | zero =>
    intro h x
    simp [delta,hf x,hf (x+h)]
  | succ n ih =>
    intro h
    have e : delta h (fun x => (l x+a)*f x) =
        fun x => (l x+(a+l h))*delta h f x + l h*f x := by
      funext x; simp only [delta,map_add]; ring
    rw [e]
    exact plus (ih (a:=a+l h) (hf h)) (scale (l h) hf)

/-- A common list of linear parts with two choices of constant term. -/
structure Factor (V K : Type*) [AddCommMonoid V] [CommRing K] where
  linear : V →+ K
  a : K
  b : K

def product (right : Bool) : List (Factor V K) → V → K
  | [], _ => 1
  | q::qs, x => (q.linear x + (if right then q.b else q.a)) * product right qs x

theorem above (side : Bool) (fs : List (Factor V K)) :
    vanishes (fs.length+1) (product side fs) := by
  induction fs with
  | nil => intro h x; exact sub_self _
  | cons q fs ih => exact affine q.linear _ ih

theorem transfer (fs : List (Factor V K)) :
    vanishes fs.length (fun x => product false fs x - product true fs x) := by
  induction fs with
  | nil => intro x; exact sub_self _
  | cons q fs ih =>
    have e : (fun x => product false (q::fs) x-product true (q::fs) x) =
        fun x => (q.linear x+q.a)*(product false fs x-product true fs x) +
          (q.a-q.b)*product true fs x := by
      funext x; simp only [product, Bool.false_eq_true,if_false,if_true]; ring
    rw [e]
    exact plus (affine q.linear q.a ih) (scale (q.a-q.b) (above true fs))

end ShufflePrime.Difference

namespace ShufflePrime.Difference
variable {V K : Type*} [AddCommMonoid V] [Field K]

structure Axis (V : Type*) where
  dir : V
  degree : Nat
  special : Nat
  within : special ≤ degree

def order : List (Axis V) → Nat
  | [] => 0
  | a::rest => a.degree + order rest

def test : List (Axis V) → (V → K) → V → K
  | [], f => f
  | a::rest, f => (fwdDiff a.dir)^[a.degree] (test rest f)

/-- On the integer grid there is at most one nonzero value, of amplitude c. -/
def spike : List (Axis V) → (V → K) → V → K → Prop
  | [], f, x, c => f x=c
  | a::rest, f, x, c => ∀ k ≤ a.degree, spike rest f (x+k • a.dir) (if k=a.special then c else 0)

private theorem consume (v : V) (m d : Nat) (f : V → K) (hf : vanishes (m+d) f) :
    vanishes m ((fwdDiff v)^[d] f) := by
  induction d generalizing f with
  | zero => exact hf
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    exact ih (fwdDiff v f) (hf v)

private theorem consumes (axes : List (Axis V)) (m : Nat) (f : V → K)
    (hf : vanishes (m+order axes) f) : vanishes m (test axes f) := by
  induction axes generalizing m with
  | nil => exact hf
  | cons a rest ih =>
    apply consume a.dir m a.degree
    apply ih
    simpa only [order,Nat.add_assoc] using hf

def factor (a : Axis V) (K : Type*) [Field K] : K :=
  ((-1 : K)^(a.degree-a.special)) * (a.degree.choose a.special : K)

def amplitude (K : Type*) [Field K] : List (Axis V) → K
  | [] => 1
  | a::rest => factor a K * amplitude K rest

theorem test_spike (axes : List (Axis V)) (f : V → K) (x : V) (c : K) (h : spike axes f x c) :
    test axes f x = amplitude K axes * c := by
  induction axes generalizing x c with
  | nil => simpa only [test,amplitude,one_mul,spike] using h
  | cons a rest ih =>
    change ((fwdDiff a.dir)^[a.degree] (test rest f)) x = _
    rw [fwdDiff_iter_eq_sum_shift]
    rw [Finset.sum_eq_single a.special]
    · rw [ih _ _ (h a.special a.within)]
      simp [factor,amplitude,zsmul_eq_mul,mul_assoc]
    · intro k hk hn
      rw [ih _ _ (h k (by simpa using hk))]
      simp [hn]
    · intro no
      exact False.elim (no (Finset.mem_range.mpr (by have := a.within; omega)))

theorem special_zero (axes : List (Axis V)) (f : V → K) (x : V) (c : K)
    (onlyOne : spike axes f x c) (hf : vanishes (order axes) f)
    (units : amplitude K axes ≠ 0) : c=0 := by
  have hz := consumes axes 0 f (by simpa only [Nat.zero_add] using hf)
  have e := (test_spike axes f x c onlyOne).symm.trans (hz x)
  exact (mul_eq_zero.mp e).resolve_left units

theorem prime_factors {p : Nat} [Fact p.Prime] (axes : List (Axis V))
    (bound : ∀ a ∈ axes, a.degree < p) : amplitude (ZMod p) axes ≠ 0 := by
  induction axes with
  | nil => exact one_ne_zero
  | cons a rest ih =>
    change factor a (ZMod p) * amplitude (ZMod p) rest ≠ 0
    apply mul_ne_zero _ (ih (fun b hb => bound b (List.mem_cons_of_mem a hb)))
    apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    have hp : p.Prime := Fact.out
    have cop := hp.coprime_choose_of_lt (bound a (List.mem_cons_self)) a.within
    exact fun h => (hp.coprime_iff_not_dvd.mp cop) ((ZMod.natCast_eq_zero_iff _ _).mp h)
end ShufflePrime.Difference

namespace ShufflePrime.Difference
variable {I K : Type*} [DecidableEq I] [Field K]

def direction (i : I) : I → Nat := fun j => if j=i then 1 else 0

def axesOf (ids : List I) (d u : I → Nat) (hu : ∀ i, u i ≤ d i) : List (Axis (I→Nat)) :=
  ids.map (fun i => ⟨direction i,d i,u i,hu i⟩)

theorem box_order (ids : List I) (d u : I → Nat) (hu : ∀ i, u i ≤ d i) :
    order (axesOf ids d u hu) = (ids.map d).sum := by
  induction ids with
  | nil => rfl
  | cons i l ih => exact congrArg (d i+·) ih

def agreesOn (ids : List I) (x u : I → Nat) := ∀ i ∈ ids, x i = u i

theorem box_spike (ids : List I) (nd : ids.Nodup) (d u : I → Nat) (hu : ∀ i, u i ≤ d i)
    (f : (I → Nat) → K) (origin : I → Nat) (c : K) (fresh : ∀ i ∈ ids, origin i=0)
    (values : ∀ t, (∀ i ∈ ids, t i ≤ d i) → (∀ i ∉ ids, t i=origin i) →
      f t = (@ite _ (agreesOn ids t u) (Classical.propDecidable _) c 0)) :
    spike (axesOf ids d u hu) f origin c := by
  classical
  induction ids generalizing origin c with
  | nil =>
    have eq := values origin (by simp) (by simp)
    simpa [spike,axesOf,agreesOn] using eq
  | cons i rest ih =>
    obtain ⟨away,nd'⟩ := List.nodup_cons.mp nd
    intro k hk
    let next := origin + k • direction i
    have same (j : I) (hj : j ≠ i) : next j=origin j := by simp [next, direction, hj]
    have selected : next i=k := by simp [next,direction, fresh i List.mem_cons_self]
    apply ih nd' next (if k=u i then c else 0)
    · intro j hj
      rw [same j (by intro e; exact away (e ▸ hj))]
      exact fresh j (List.mem_cons_of_mem i hj)
    · intro t small outside
      have index : t i=k := (outside i away).trans selected
      have within : ∀ j ∈ i::rest, t j ≤ d j := by
        intro j h
        rcases List.mem_cons.mp h with rfl|later
        · exact index ▸ hk
        · exact small j later
      have agree : ∀ j ∉ i::rest, t j=origin j := by
        intro j hj
        have ne : j ≠ i := fun e => hj (List.mem_cons.mpr (Or.inl e))
        have hr : j ∉ rest := fun m => hj (List.mem_cons_of_mem i m)
        exact (outside j hr).trans (same j ne)
      rw [values t within agree]
      by_cases ek : k=u i <;> by_cases tail : agreesOn rest t u
      all_goals simp_all [agreesOn]

theorem box_nonzero {p : Nat} [Fact p.Prime] (ids : List I) (nd : ids.Nodup)
    (full : ∀ i, i∈ids) (d u : I → Nat) (hu : ∀ i, u i ≤ d i) (bound : ∀ i, d i < p)
    (f : (I→Nat) → ZMod p) (c : ZMod p)
    (values : ∀ t, (∀ i, t i ≤ d i) → f t=(@ite _ (t=u) (Classical.propDecidable _) c 0))
    (kill : vanishes (ids.map d).sum f) : c=0 := by
  classical
  let axes := axesOf ids d u hu
  apply special_zero axes f 0 c
  · apply box_spike ids nd d u hu f 0 c (by simp)
    intro t within _
    have eq : agreesOn ids t u ↔ t=u := ⟨fun h => funext (fun i => h i (full i)),by rintro rfl; simp [agreesOn]⟩
    simpa only [eq] using values t (fun i => within i (full i))
  · simpa only [axes,box_order] using kill
  · apply prime_factors
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact bound i

end ShufflePrime.Difference

namespace ShufflePrime.Tiles

structure Tile where
  start : Nat
  width : Nat

def separated (a b : Tile) : Prop := a.start+a.width ≤ b.start ∨ b.start+b.width < a.start

def volume (ts : List Tile) : Nat := (ts.map Tile.width).sum

def covers : List Tile → Finset Nat
  | [] => ∅
  | a::ts => Finset.Ico a.start (a.start+a.width) ∪ covers ts

theorem mem_covers (ts : List Tile) (k : Nat) :
    k ∈ covers ts ↔ ∃ a ∈ ts, a.start ≤ k ∧ k < a.start+a.width := by
  induction ts with
  | nil => simp [covers]
  | cons a ts ih =>
    simp only [covers,Finset.mem_union,Finset.mem_Ico,ih,List.mem_cons]
    constructor
    · rintro (h|⟨b,hb,eq⟩)
      · exact ⟨a,Or.inl rfl,h⟩
      · exact ⟨b,Or.inr hb,eq⟩
    · rintro ⟨b,rfl|hb,eq⟩
      · exact Or.inl eq
      · exact Or.inr ⟨b,hb,eq⟩

private theorem card (ts : List Tile) (h : ts.Pairwise separated) : (covers ts).card = volume ts := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    have hh := List.pairwise_cons.mp h
    have ds : Disjoint (Finset.Ico a.start (a.start+a.width)) (covers ts) := by
      apply Finset.disjoint_left.mpr
      intro k hk hrest
      obtain ⟨l,r⟩ := Finset.mem_Ico.mp hk
      obtain ⟨b,hb,lo,hi⟩ := (mem_covers ts k).mp hrest
      rcases hh.1 b hb with h|h <;> omega
    rw [covers,Finset.card_union_of_disjoint ds,ih hh.2,Nat.card_Ico]
    simp [volume]

def aligned : Nat → List Tile → Prop
  | _, [] => True
  | lo, a::ts => a.start=lo ∧ aligned (lo+a.width) ts

theorem unique (ts : List Tile) (lo : Nat) (h : ts.Pairwise separated)
    (pos : ∀ a ∈ ts, 0 < a.width)
    (fits : ∀ a ∈ ts, lo ≤ a.start ∧ a.start+a.width ≤ lo+volume ts) : aligned lo ts := by
  induction ts generalizing lo with
  | nil => trivial
  | cons a ts ih =>
    have hh := List.pairwise_cons.mp h
    have cover : covers (a::ts) = Finset.Ico lo (lo+volume (a::ts)) := by
      apply Finset.eq_of_subset_of_card_le
      · intro k hk
        obtain ⟨b,hb,l,r⟩ := (mem_covers _ _).mp hk
        have := fits b hb
        exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
      · rw [card _ h,Nat.card_Ico]; omega
    have headFit := fits a List.mem_cons_self
    have start : a.start=lo := by
      by_contra ne
      have e : a.start-1 ∈ covers (a::ts) := by
        rw [cover]; exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
      obtain ⟨b,hb,l,r⟩ := (mem_covers _ _).mp e
      rcases List.mem_cons.mp hb with eq|later
      · subst b; omega
      · rcases hh.1 b later with z|z <;> omega
    refine ⟨start,ih (lo+a.width) hh.2 (fun b hb => pos b (List.mem_cons_of_mem a hb)) ?_⟩
    intro b hb
    have input := fits b (List.mem_cons_of_mem a hb)
    have width : volume (a::ts) = a.width+volume ts := rfl
    rcases hh.1 b hb with first|second
    · constructor <;> omega
    · omega

end ShufflePrime.Tiles

namespace ShufflePrime.Layout
variable {I : Type*} [DecidableEq I]

def total (w : I→Nat) (ids : List I) := (ids.map w).sum

def before (w : I→Nat) : List I → I → Nat
  | [], _ => 0
  | i::ids, j => if j=i then 0 else w i+before w ids j

def tiles (w t : I→Nat) (ids : List I) : List Tiles.Tile :=
  ids.map fun i => ⟨t i,w i⟩

theorem bound (w : I→Nat) (ids : List I) (i : I) (hi : i∈ids) :
    before w ids i + w i ≤ total w ids := by
  induction ids with
  | nil => simp at hi
  | cons j ids ih =>
    rcases List.mem_cons.mp hi with eq|later
    · subst i; simp [before,total]
    · by_cases eq : i=j
      · subst i; simp [before,total]
      · rw [before,if_neg eq]
        have z := ih later
        change _ ≤ w j+total w ids
        omega

theorem aligned_iff (w t : I→Nat) (ids : List I) (nd : ids.Nodup) (lo : Nat) :
    Tiles.aligned lo (tiles w t ids) ↔ ∀ i ∈ ids, t i=lo+before w ids i := by
  induction ids generalizing lo with
  | nil => simp [tiles,Tiles.aligned]
  | cons i ids ih =>
    obtain ⟨ni,nd'⟩ := List.nodup_cons.mp nd
    change (t i=lo ∧ Tiles.aligned (lo+w i) (tiles w t ids)) ↔ _
    rw [ih nd' (lo+w i)]
    simp only [List.forall_mem_cons, before,if_pos rfl,Nat.add_zero]
    constructor
    · rintro ⟨head,tail⟩
      refine ⟨head,?_⟩
      intro j hj
      have ne : j≠i := by intro e; exact ni (e ▸ hj)
      simpa [ne,Nat.add_assoc] using tail j hj
    · rintro ⟨head,tail⟩
      refine ⟨head,?_⟩
      intro j hj
      have ne : j≠i := by intro e; exact ni (e ▸ hj)
      simpa [ne,Nat.add_assoc] using tail j hj

theorem aligned_sep (ts : List Tiles.Tile) (lo : Nat) (h : Tiles.aligned lo ts) :
    ts.Pairwise Tiles.separated ∧ ∀ a∈ts, lo ≤ a.start := by
  induction ts generalizing lo with
  | nil => simp
  | cons a ts ih =>
    obtain ⟨eq,tail⟩ := h
    obtain ⟨pairs,lower⟩ := ih _ tail
    refine ⟨List.pairwise_cons.mpr ⟨?_,pairs⟩,?_⟩
    · intro b hb; exact Or.inl (eq ▸ lower b hb)
    · intro b hb; rcases List.mem_cons.mp hb with rfl|later
      · omega
      · have := lower b later; omega

theorem numbered (w t : I→Nat) (ids : List I) (nd : ids.Nodup)
    (pos : ∀ i ∈ ids, 0 < w i) (fit : ∀ i ∈ ids, t i+w i ≤ total w ids) :
    (tiles w t ids).Pairwise Tiles.separated ↔ ∀ i∈ids, t i=before w ids i := by
  have aligned := aligned_iff w t ids nd 0
  simp only [Nat.zero_add] at aligned
  constructor
  · intro pairs
    apply aligned.mp
    apply Tiles.unique _ _ pairs
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact pos i hi
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      refine ⟨Nat.zero_le _,?_⟩
      simpa [Tiles.volume,tiles,total,Function.comp_def] using fit i hi
  · intro h
    exact (aligned_sep _ _ (aligned.mpr h)).1

end ShufflePrime.Layout

namespace ShufflePrime.Packing
open Difference Layout
variable {I : Type*} [DecidableEq I] {p : Nat} [Fact p.Prime]

def form (i j : I) : (I → Nat) →+ ZMod p where
  toFun x := (x j : ZMod p) - (x i : ZMod p)
  map_zero' := by simp
  map_add' x y := by simp; ring

def block (w : I → Nat) (bad : I → I → List (ZMod p)) (i j : I) :
    List (Factor (I→Nat) (ZMod p)) :=
  (List.range (w i + w j)).map (fun (k : Nat) => ⟨form i j, -((bad i j)[k]?.getD 0), (w j : ZMod p)-k⟩)

def factors (w : I → Nat) (bad : I → I → List (ZMod p)) : List I → List (Factor (I→Nat) (ZMod p))
  | [] => []
  | i::ids => (ids.flatMap (block w bad i)) ++ factors w bad ids

private theorem length_first (w : I→Nat) (bad : I → I → List (ZMod p)) (i : I) (ids : List I) :
    (ids.flatMap (block w bad i)).length = ids.length*w i + total w ids := by
  induction ids with
  | nil => simp [total]
  | cons j ids ih =>
    simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,block,List.length_map,List.length_range]
    change _ = (ids.length+1)*w i + (w j+total w ids)
    ring

private theorem length_factors (w : I→Nat) (bad : I → I → List (ZMod p)) (ids : List I) :
    (factors w bad ids).length + total w ids = ids.length * total w ids := by
  induction ids with
  | nil => simp [factors,total]
  | cons i ids ih =>
    rw [factors,List.length_append,length_first]
    change ids.length*w i+total w ids + (factors w bad ids).length + (w i+total w ids) =
      (ids.length+1)*(w i+total w ids)
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,← ih]
    omega

private theorem degree_sum (w : I→Nat) (ids : List I) (S : Nat) (hs : ∀ i∈ids, w i ≤ S) :
    (ids.map (fun i => S - w i)).sum + total w ids = ids.length * S := by
  induction ids with
  | nil => simp [factors,total]
  | cons i ids ih =>
    specialize ih (fun j hj => hs j (List.mem_cons_of_mem i hj))
    have hi := hs i List.mem_cons_self
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    change _ + (w i + total w ids) = _
    omega

theorem number_of_factors (w : I→Nat) (bad : I → I → List (ZMod p)) (ids : List I) :
    (factors w bad ids).length = (ids.map (fun i => total w ids - w i)).sum := by
  apply Nat.add_right_cancel (m:=total w ids)
  rw [length_factors, degree_sum]
  intro i hi; have h := bound w ids i hi; omega

def evalFactor (right : Bool) (x : I→Nat) (q : Factor (I→Nat) (ZMod p)) :=
  q.linear x + if right then q.b else q.a

private theorem nonzero_product (right : Bool) (x : I→Nat) (fs : List (Factor (I→Nat) (ZMod p))) :
    product right fs x ≠ 0 ↔ ∀ q∈fs, evalFactor right x q≠0 := by
  induction fs with
  | nil => simp [product]
  | cons q fs ih =>
    simp only [product,mul_ne_zero_iff,ih,List.forall_mem_cons,evalFactor]

theorem blocks_iff (right : Bool) (x : I→Nat) (w : I→Nat) (bad : I → I → List (ZMod p)) (ids : List I) :
    product right (factors w bad ids) x ≠ 0 ↔ ids.Pairwise
      (fun i j => ∀ k < w i+w j, (form (p:=p) i j x +
        (if right then (w j : ZMod p)-k else -((bad i j)[k]?.getD 0)))≠0) := by
  rw [nonzero_product]
  induction ids with
  | nil => simp [factors]
  | cons i ids ih =>
    simp only [factors,List.forall_mem_append,List.pairwise_cons]
    rw [← ih]
    apply and_congr_left
    intro _
    constructor
    · intro h j hj k hk
      apply h ⟨form i j, -((bad i j)[k]?.getD 0), (w j : ZMod p)-(k : ZMod p)⟩
      exact List.mem_flatMap.mpr ⟨j,hj,List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩⟩
    · intro h q hq
      obtain ⟨j,hj,hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hq
      exact h j hj k (List.mem_range.mp hk)

private theorem residue_ok (tj ti wj k S wi : Nat) (hb : tj+wj ≤ S) (ha : ti+wi ≤ S)
    (hk : k < wi+wj) (hs : S < p) :
    ((tj : ZMod p) - ti + ((wj : ZMod p) - k) = 0) ↔ tj+wj=ti+k := by
  let z : Int := (tj : Int) - ti + (wj-k)
  have equiv : ((tj : ZMod p) - ti + ((wj : ZMod p)-k)=0) ↔ (z : ZMod p)=0 := by simp [z]
  rw [equiv,ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro div
    have small : |z| < (p : Int) := by rw [abs_lt]; dsimp [z]; omega
    have := Int.eq_zero_of_abs_lt_dvd div small
    dsimp [z] at this; omega
  · intro eq
    have ez : z=0 := by dsimp [z]; omega
    simp [ez]

theorem auxiliary_iff (x : I→Nat) (w : I→Nat) (bad : I → I → List (ZMod p)) (ids : List I)
    (hs : total w ids < p) (fit : ∀ i ∈ ids, x i+w i ≤ total w ids) :
    product true (factors w bad ids) x ≠ 0 ↔ (tiles w x ids).Pairwise Tiles.separated := by
  rw [blocks_iff,tiles,List.pairwise_map]
  apply List.Pairwise.iff_of_mem
  intro i j hi hj
  change (∀ k < w i + w j, (form (p:=p) i j x + ((w j : ZMod p)-(k:ZMod p)))≠0) ↔
    x i+w i ≤ x j ∨ x j+w j < x i
  constructor
  · intro all
    by_contra! neither
    let k := x j+w j-x i
    have hk : k < w i+w j := by dsimp [k]; omega
    apply all k hk
    apply (residue_ok _ _ _ _ _ _ (fit j hj) (fit i hi) hk hs).mpr
    dsimp [k]; omega
  · intro sep k hk hz
    have eq := (residue_ok _ _ _ _ _ _ (fit j hj) (fit i hi) hk hs).mp hz
    omega

end ShufflePrime.Packing

namespace ShufflePrime.Packing
open Difference Layout
variable {I : Type*} [DecidableEq I] {p : Nat} [Fact p.Prime]

theorem exists_eval (ids : List I) (nd : ids.Nodup) (full : ∀ i, i ∈ ids)
    (w : I→Nat) (pos : ∀ i, 0 < w i) (hs : total w ids < p) (bad : I→I→List (ZMod p)) :
    ∃ t : I→Nat, product false (factors w bad ids) t ≠ 0 := by
  classical
  let S := total w ids
  let d := fun i => S-w i
  let u := before w ids
  let F := factors w bad ids
  have hfit (i : I) : u i+w i ≤ S := bound w ids i (full i)
  have hu (i : I) : u i ≤ d i := by have := hfit i; dsimp [d]; omega
  have hb (i : I) : d i < p := (Nat.sub_le _ _).trans_lt hs
  have unique (t : I→Nat) (small : ∀ i, t i ≤ d i) : product true F t≠0 ↔ t=u := by
    have fits (i : I) (_ : i∈ids) : t i+w i ≤ total w ids := by
      have h := small i; have := hfit i; change t i ≤ total w ids-w i at h
      change u i+w i ≤ total w ids at this; omega
    rw [show F=factors w bad ids by rfl,auxiliary_iff t w bad ids hs fits,
      numbered w t ids nd (fun i _ => pos i) fits]
    exact ⟨fun h => funext (fun i => h i (full i)), by rintro rfl; intro i _; rfl⟩
  have anchor := (unique u hu).mpr rfl
  by_contra! allzero
  have grade : vanishes (ids.map d).sum (fun x => product false F x-product true F x) := by
    rw [show (ids.map d).sum=F.length from (number_of_factors w bad ids).symm]
    exact transfer F
  have out := box_nonzero ids nd full d u hu hb
    (fun x => product false F x-product true F x) (-product true F u) (by
      intro t small
      rw [show product false F t=0 from allzero t,zero_sub]
      by_cases e : t=u
      · simp [e]
      · have off : product true F t=0 := by
          by_contra hn; exact e ((unique t small).mp hn)
        simp [e,off]) grade
  exact anchor (neg_eq_zero.mp out)

noncomputable def differences (R : I → Finset (ZMod p)) (i j : I) :=
  (R i).toList.flatMap fun a => (R j).toList.map (fun b => a-b)

private theorem length_diffs (R : I → Finset (ZMod p)) (i j : I) :
    (differences R i j).length = (R i).card * (R j).card := by
  simp [differences,List.length_flatMap]

private theorem has_diff (R : I → Finset (ZMod p)) {i j : I} {a b : ZMod p}
    (ha : a∈R i) (hb : b∈R j) : a-b∈differences R i j := by
  exact List.mem_flatMap.mpr ⟨a,Finset.mem_toList.mpr ha,List.mem_map.mpr ⟨b,Finset.mem_toList.mpr hb,rfl⟩⟩

theorem pack (ids : List I) (nd : ids.Nodup) (full : ∀ i, i∈ids)
    (R : I → Finset (ZMod p)) (w : I→Nat) (pos : ∀ i, 0 < w i)
    (hs : total w ids < p) (enough : ∀ i j, i≠j → (R i).card * (R j).card ≤ w i + w j) :
    ∃ t : I → ZMod p, ∀ i j, i≠j → ∀ a∈R i, ∀ b∈R j, a+t i ≠ b+t j := by
  obtain ⟨x,hx⟩ := exists_eval ids nd full w pos hs (differences R)
  let t : I → ZMod p := fun i => x i
  let clean := fun i j => ∀ a∈R i, ∀ b∈R j, a+t i ≠ b+t j
  have pairs : ids.Pairwise clean := by
    have h := (blocks_iff false x w (differences R) ids).mp hx
    apply List.Pairwise.imp₂ _ h nd
    intro i j all ne a ha b hb clash
    obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp (has_diff R ha hb)
    have le : k < w i+w j := hk.trans_le ((length_diffs R i j) ▸ enough i j ne)
    have hit := all k le
    simp only [Bool.false_eq_true,if_false,List.getElem?_eq_getElem hk,Option.getD_some] at hit
    apply hit
    change (t j-t i) + -(differences R i j)[k] = 0
    rw [e]
    have eq : t j-t i = a-b := by
      apply (sub_eq_sub_iff_add_eq_add).2
      calc
        t j + b = b+t j := add_comm _ _
        _ = a+t i := clash.symm
    rw [eq,add_neg_cancel]
  refine ⟨t,?_⟩
  intro i j ne
  letI : Std.Symm clean := ⟨fun _ _ h b hb a ha => (h a ha b hb).symm⟩
  exact pairs.forall (full i) (full j) ne

end ShufflePrime.Packing

namespace ShufflePrime.Packing
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

/-- Unrestricted offsets with positive weights and arbitrary forbidden differences. -/
private theorem free_pos (w : I→ℕ) (pos : ∀i,0 < w i) (room : (∑i,w i) < p)
    (D : I→I→Finset (ZMod p)) (cost : ∀i j,i≠j → (D i j).card ≤ w i+w j)
    (rev : ∀i j x,x∈D i j → -x∈D j i) :
    ∃t : I→ZMod p, ∀i j,i≠j → t j-t i∉D i j := by
  classical
  let ids := (univ : Finset I).toList
  let bad (i j : I) := (D i j).toList
  have nd : ids.Nodup := nodup_toList _
  have full (i : I) : i∈ids := by simp [ids]
  have total : Layout.total w ids = ∑i,w i := by
    rw [Layout.total,←List.sum_toFinset _ nd]; simp [ids]
  obtain ⟨x,hx⟩ := exists_eval ids nd full w pos (total ▸ room) bad
  let t (i : I) : ZMod p := x i
  let clean (i j : I) := t j-t i∉D i j
  have pairs : ids.Pairwise clean := by
    apply List.Pairwise.imp₂ _ ((blocks_iff false x w bad ids).mp hx) nd
    intro i j all ne hit
    obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp (show t j-t i∈bad i j from mem_toList.mpr hit)
    have cap : (bad i j).length ≤ w i+w j := by simpa [bad] using cost i j ne
    have avoid := all k (hk.trans_le cap)
    simp only [Bool.false_eq_true,if_false,List.getElem?_eq_getElem hk,Option.getD_some] at avoid
    apply avoid
    change (t j-t i) + -(bad i j)[k] = 0
    rw [e,add_neg_cancel]
  refine ⟨t,?_⟩
  let _ : Std.Symm clean := ⟨fun i j ok clash=> ok (by simpa using rev j i _ clash)⟩
  exact fun i j ne=> pairs.forall (full i) (full j) ne

/-- Zero-weight vertices do not constrain each other. Each excludes at most
the total positive weight when it is added after the positive vertices. -/
private theorem free (w : I→ℕ) (room : (∑i,w i) < p)
    (D : I→I→Finset (ZMod p)) (cost : ∀i j,i≠j → (D i j).card ≤ w i+w j)
    (rev : ∀i j x,x∈D i j → -x∈D j i) :
    ∃t : I→ZMod p, ∀i j,i≠j → t j-t i∉D i j := by
  classical
  let P := {i : I // 0 < w i}
  have mass : (∑j:P,w j.val)≤∑i,w i := by
    have eq := Fintype.sum_subtype_add_sum_subtype (fun i : I=>0 < w i) w
    dsimp only [P]
    rw [←eq]
    exact Nat.le_add_right _ _
  obtain ⟨t,ok⟩ := free_pos (fun j:P=> w j.val) (fun j=> j.property) (mass.trans_lt room)
    (fun a b:P=> D a.val b.val) (fun i j ne=> cost _ _ (fun eq=> ne (Subtype.ext eq)))
    (fun i j=> rev i.val j.val)
  let ban (i : I) := (univ : Finset P).biUnion (fun j=>(D j.val i).image (fun d=> t j+d))
  have fresh (i : I) (z:w i=0) : ∃x : ZMod p,x∉ban i := by
    have cnt : (ban i).card ≤ ∑j:P,w j.val := by
      refine (card_biUnion_le).trans (sum_le_sum (fun j _=>?_))
      have ne : j.val≠i := fun eq=> by have := j.property; rw [eq,z] at this; omega
      exact card_image_le.trans (by simpa [z] using cost _ _ ne)
    obtain ⟨x,_,no⟩ := exists_mem_notMem_of_card_lt_card
      (show (ban i).card < (univ : Finset (ZMod p)).card by simpa only [card_univ,ZMod.card] using cnt.trans_lt (mass.trans_lt room))
    exact ⟨x,no⟩
  let u (i : I) : ZMod p := if hp:0 < w i then t ⟨i,hp⟩ else (fresh i (by omega)).choose
  have atP (i : I) (hp : 0 < w i) : u i=t ⟨i,hp⟩ := by simp [u,hp]
  have atZ (i : I) (hp : ¬0 < w i) : u i∉ban i := by
    simpa [u,hp] using (fresh i (by omega)).choose_spec
  have cross (i j : I) (hi : 0 < w i) (hj : ¬0 < w j) : u j-u i∉D i j := by
    intro hit
    apply atZ j hj
    apply mem_biUnion.mpr
    refine ⟨⟨i,hi⟩,mem_univ _,mem_image.mpr ⟨u j-u i,hit,?_⟩⟩
    rw [←atP i hi]; abel
  refine ⟨u,fun i j ne=>?_⟩
  by_cases hi : 0 < w i <;> by_cases hj : 0 < w j
  · rw [atP i hi,atP j hj]
    exact ok _ _ (fun eq=> ne (congrArg Subtype.val eq))
  · exact cross i j hi hj
  · exact fun hit=> cross j i hj hi (by simpa using rev i j _ hit)
  · have lim := cost i j ne
    have zero : D i j=∅ := card_eq_zero.mp (by omega)
    simp [zero]

/-- A forbidden set for an individual offset is a difference constraint with
one extra vertex. Give that vertex all spare weight and then place it at zero. -/
private theorem lists_symm (w : I→ℕ) (B : I→Finset (ZMod p))
    (D : I→I→Finset (ZMod p)) (room : (∑i,w i) < p)
    (one : ∀i,(B i).card+((∑j,w j)-w i) < p)
    (two : ∀i j,i≠j→(D i j).card ≤ w i+w j)
    (rev : ∀i j x,x∈D i j → -x∈D j i) :
    ∃t : I→ZMod p,(∀i,t i∉B i) ∧ ∀i j,i≠j → t j-t i∉D i j := by
  classical
  let m := p-1-(∑i,w i)
  let W : Option I→ℕ := fun i => i.elim m w
  let F : Option I→Option I→Finset (ZMod p)
    | none, none => ∅
    | none, some i => B i
    | some i, none => (B i).image Neg.neg
    | some i, some j => D i j
  have budget : (∑i,W i) < p := by
    rw [Fintype.sum_option]
    change m+(∑i,w i) < p
    dsimp [m]; omega
  have unary (i : I) : (B i).card ≤ m+w i := by
    have hi : w i≤∑j,w j := single_le_sum (f:=w) (fun _ _=> Nat.zero_le _) (mem_univ i)
    have := one i; dsimp [m]; omega
  have cap (i j : Option I) (ne:i≠j) : (F i j).card ≤ W i+W j := by
    cases i with
    | none =>
      cases j with
      | none => exact (ne rfl).elim
      | some j => exact unary j
    | some i =>
      cases j with
      | none =>
        change ((B i).image Neg.neg).card ≤ w i+m
        exact card_image_le.trans (by simpa only [Nat.add_comm] using unary i)
      | some j => exact two i j (fun eq=> ne (congrArg some eq))
  have swap (i j : Option I) (x : ZMod p) (hx:x∈F i j) : -x∈F j i := by
    cases i with
    | none =>
      cases j with
      | none => exact (notMem_empty _ hx).elim
      | some j => exact mem_image_of_mem _ hx
    | some i =>
      cases j with
      | none =>
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        simpa [F] using hy
      | some j => exact rev i j _ hx
  obtain ⟨t,ok⟩ := free W budget F cap swap
  refine ⟨fun i=> t (some i)-t none,fun i=> ok none (some i) (by simp),fun i j ne=>?_⟩
  simpa only [sub_sub_sub_cancel_right] using ok (some i) (some j) (fun eq=> ne (Option.some.inj eq))

/-- Prime packing with arbitrary allowed lists and pairwise forbidden differences.
Only the listed orientation i < j is constrained. Zero weights and empty families are allowed. -/
theorem forbidden_lists [LinearOrder I] (w : I→ℕ) (L : I→Finset (ZMod p))
    (D : I→I→Finset (ZMod p)) (room : (∑i,w i) < p)
    (lists : ∀i,(∑j,w j)-w i<(L i).card)
    (pairs : ∀i j,i < j→(D i j).card ≤ w i+w j) :
    ∃t : I→ZMod p,(∀i,t i∈L i) ∧ ∀i j,i < j → t j-t i∉D i j := by
  classical
  let F (i j : I) := if i < j then D i j else if j < i then (D j i).image Neg.neg else ∅
  have bound (i j : I) (ne:i≠j) : (F i j).card ≤ w i+w j := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · simpa [F,lt] using pairs i j lt
    · simp only [F,if_neg gt.not_gt,if_pos gt]
      exact card_image_le.trans (by simpa only [Nat.add_comm] using pairs j i gt)
  have rev (i j : I) (x : ZMod p) (hx : x∈F i j) : -x∈F j i := by
    rcases lt_trichotomy i j with lt|rfl|gt
    · simp only [F,if_pos lt,if_neg lt.not_gt] at hx ⊢
      exact mem_image_of_mem _ hx
    · simp [F] at hx
    · simp only [F,if_pos gt,if_neg gt.not_gt] at hx ⊢
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      simpa using hy
  have one (i : I) : ((L i)ᶜ).card+((∑j,w j)-w i) < p := by
    rw [card_compl,ZMod.card]
    have h := lists i
    have cap := card_le_univ (L i)
    rw [ZMod.card] at cap
    omega
  obtain ⟨t,allowed,pair⟩ := lists_symm w (fun i=>(L i)ᶜ) F room one bound rev
  exact ⟨t,fun i=> by simpa using allowed i,fun i j lt=> by simpa [F,lt] using pair i j lt.ne⟩
end ShufflePrime.Packing

namespace ToroidalPrimeFibers
open Finset ToroidalThreeHorizontal

variable (L p : ℕ) [NeZero L] [Fact (Nat.Prime p)]
abbrev Board (L p : ℕ) := Fin (L*p)

def residue (x : Board L p) : Fin L := ⟨x.val%L,Nat.mod_lt _ (NeZero.pos L)⟩
def field (x : Board L p) : ZMod p := (x.val/L : ℕ)
def lift (t : ZMod p) : Board L p := ⟨L*t.val,Nat.mul_lt_mul_of_pos_left (ZMod.val_lt t) (NeZero.pos L)⟩
def layer (A : Finset (Board L p)) (r : Fin L) := A.filter (fun x=> residue L p x=r)
def counts (A : Finset (Board L p)) (r : Fin L) := (layer L p A r).card
def dot (a b : Fin L→ℕ) := ∑r,a r*b r

theorem lift_coords (x : Board L p) (t : ZMod p) :
    residue L p (x+lift L p t)=residue L p x ∧ field L p (x+lift L p t)=field L p x+t := by
  constructor
  · apply Fin.ext
    change ((x.val+L*t.val)%(L*p))%L=x.val%L
    rw [Nat.mod_mul_right_mod,Nat.add_mul_mod_self_left]
  · change (((x.val+L*t.val)%(L*p)/L : ℕ) : ZMod p)=(x.val/L : ℕ)+t
    rw [Nat.mod_mul_right_div_self,Nat.add_mul_div_left _ _ (NeZero.pos L),ZMod.natCast_mod,
      Nat.cast_add,ZMod.natCast_zmod_val]

theorem counts_fixed (A : Finset (Board L p)) (t : ZMod p) :
    counts L p (shift A (lift L p t))=counts L p A := by
  funext r
  have eq : layer L p (shift A (lift L p t)) r=shift (layer L p A r) (lift L p t) := by
    ext z
    constructor
    · intro hz
      obtain ⟨az,rz⟩ := mem_filter.mp hz
      obtain ⟨x,hx,e⟩ := mem_map.mp az
      change x+lift L p t=z at e
      refine mem_map.mpr ⟨x,mem_filter.mpr ⟨hx,?_⟩,e⟩
      exact (lift_coords L p x t).1.symm.trans (e.symm ▸ rz)
    · intro hz
      obtain ⟨x,hx,e⟩ := mem_map.mp hz
      change x+lift L p t=z at e
      refine mem_filter.mpr ⟨mem_map.mpr ⟨x,(mem_filter.mp hx).1,e⟩,?_⟩
      exact e ▸ (lift_coords L p x t).1.trans (mem_filter.mp hx).2
  unfold counts
  rw [eq]
  exact card_map _

private def bad (A B : Fin L→Finset (ZMod p)) :=
  univ.biUnion (fun r=>(A r ×ˢ B r).image (fun z=> z.1-z.2))

omit [NeZero L] in
private theorem cost (A B : Fin L→Finset (ZMod p)) :
    (bad L p A B).card≤∑r,(A r).card*(B r).card := by
  exact card_biUnion_le.trans (sum_le_sum (fun r _=> card_image_le.trans_eq (card_product ..)))

omit [NeZero L] in
private theorem clash {A B : Fin L→Finset (ZMod p)} (r : Fin L) {a b : ZMod p}
    (ha:a∈A r) (hb:b∈B r) : a-b∈bad L p A B :=
  mem_biUnion.mpr ⟨r,mem_univ _,mem_image_of_mem (fun z:ZMod p×ZMod p=> z.1-z.2)
    (mem_product.mpr ⟨ha,hb⟩ : (a,b)∈A r ×ˢ B r)⟩

/-- Independently weighted rows on prime fibers. The allowed shifts are all
multiples of L, so each row keeps all its residue counts. -/
theorem weighted_batch {I : Type*} [LinearOrder I] (R : I→Finset (Board L p)) (ids : Finset I)
    (occupied : Finset (Board L p)) (w : I→ℕ)
    (room : (∑i∈ids,w i) < p)
    (available : ∀i∈ids,dot L (counts L p occupied) (counts L p (R i)) +
      ((∑j∈ids,w j)-w i) < p)
    (pair : ∀i∈ids,∀j∈ids,i < j → dot L (counts L p (R i)) (counts L p (R j)) ≤ w i+w j) :
    ∃h:I→Board L p, (∀i∈ids,Disjoint occupied (shift (R i) (h i))) ∧
      (∀i∈ids,∀j∈ids,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      ∀i∈ids,counts L p (shift (R i) (h i))=counts L p (R i) := by
  classical
  let S (A : Finset (Board L p)) (r : Fin L) := (layer L p A r).image (field L p)
  have charge (A B : Finset (Board L p)) :
      (bad L p (S A) (S B)).card ≤ dot L (counts L p A) (counts L p B) :=
    (cost L p _ _).trans (sum_le_sum (fun r _=> Nat.mul_le_mul card_image_le card_image_le))
  let allowed (i : ids) := (bad L p (S occupied) (S (R i.val)))ᶜ
  have total : (∑i:ids,w i.val)=∑i∈ids,w i := Finset.sum_coe_sort ids w
  have enough (i : ids) : (∑j:ids,w j.val)-w i.val<(allowed i).card := by
    rw [total,show (allowed i).card=p-(bad L p (S occupied) (S (R i.val))).card by
      simp [allowed,card_compl,ZMod.card]]
    have := charge occupied (R i.val)
    have := available i.val i.property
    omega
  have rel (i j : ids) (lt : i < j) : (bad L p (S (R i.val)) (S (R j.val))).card ≤ w i.val+w j.val :=
    (charge _ _).trans (pair i.val i.property j.val j.property lt)
  obtain ⟨t,on,apart⟩ := ShufflePrime.Packing.forbidden_lists (p:=p) (fun i:ids=> w i.val) allowed
    (fun i j=> bad L p (S (R i.val)) (S (R j.val))) (total ▸ room) enough rel
  let h (i : I) := if hi:i∈ids then lift L p (t ⟨i,hi⟩) else 0
  have mv (i : ids) : h i.val=lift L p (t i) := by simp [h,i.property]
  have seen (i : ids) (z : Board L p) (hz:z∈shift (R i.val) (h i.val)) :
      field L p z-t i∈S (R i.val) (residue L p z) := by
    obtain ⟨x,hx,e⟩ := mem_map.mp hz
    change x+h i.val=z at e
    rw [←e,mv,(lift_coords L p x (t i)).1,(lift_coords L p x (t i)).2,add_sub_cancel_right]
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,rfl⟩)
  have sep (i j : ids) (lt:i < j) : Disjoint (shift (R i.val) (h i.val)) (shift (R j.val) (h j.val)) := by
    refine disjoint_left.mpr (fun z hi hj=>?_)
    have hit := clash L p (residue L p z) (seen i z hi) (seen j z hj)
    apply apart i j lt
    convert hit using 1; abel
  refine ⟨h,?_,?_,?_⟩
  · intro i hi
    let a : ids := ⟨i,hi⟩
    apply disjoint_left.mpr
    intro z old here
    have hit := clash L p (A:=S occupied) (residue L p z)
      (mem_image_of_mem (field L p) (mem_filter.mpr ⟨old,rfl⟩)) (seen a z here)
    apply mem_compl.mp (on a)
    convert hit using 1; abel
  · intro i hi j hj ne
    let a : ids := ⟨i,hi⟩
    let b : ids := ⟨j,hj⟩
    rcases lt_or_gt_of_ne (show a≠b from fun e=> ne (congrArg Subtype.val e)) with lt|gt
    · exact sep a b lt
    · exact (sep b a gt).symm
  · intro i hi
    rw [mv ⟨i,hi⟩,counts_fixed]

/-- Equal oriented counts give the constant-weight batch test. For a singleton,
the pair bound is vacuous and the row can be assigned weight zero. -/
theorem batch {I : Type*} [LinearOrder I] (R : I→Finset (Board L p)) (ids : Finset I)
    (occupied : Finset (Board L p)) (t : Fin L→ℕ) (w : ℕ)
    (shape : ∀i∈ids,counts L p (R i)=t)
    (factor : ids.card ≤ 1 ∨ dot L t t ≤ 2*w)
    (room : ids.card*w < p)
    (available : dot L t (counts L p occupied)+(ids.card-1)*w < p) :
    ∃h:I→Board L p,(∀i∈ids,Disjoint occupied (shift (R i) (h i))) ∧
      (∀i∈ids,∀j∈ids,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      ∀i∈ids,counts L p (shift (R i) (h i))=t := by
  have fee : dot L (counts L p occupied) t=dot L t (counts L p occupied) := by
    unfold dot
    apply sum_congr rfl
    intro r _
    exact Nat.mul_comm _ _
  have total : (∑_j∈ids,w)=ids.card*w := by simp
  have avail (i) (hi:i∈ids) : dot L (counts L p occupied) (counts L p (R i))+
      ((∑_j∈ids,w)-w) < p := by
    rw [shape i hi,fee,total]
    simpa only [Nat.sub_mul,Nat.one_mul] using available
  have pair (i) (hi:i∈ids) (j) (hj:j∈ids) (lt:i < j) :
      dot L (counts L p (R i)) (counts L p (R j)) ≤ w+w := by
    have two := card_le_card (show {i,j}⊆ids from insert_subset hi (singleton_subset_iff.mpr hj))
    rw [card_pair lt.ne] at two
    rw [shape i hi,shape j hj,←two_mul]
    exact factor.resolve_left (by omega)
  obtain ⟨h,away,apart,size⟩ := weighted_batch L p R ids occupied (fun _=> w)
    (by simpa only [total] using room) avail pair
  exact ⟨h,away,apart,fun i hi=>(size i hi).trans (shape i hi)⟩

private theorem double_shift (A : Finset (Board L p)) (x y : Board L p) :
    shift (shift A x) y=shift A (x+y) := by
  ext z
  simp only [shift,mem_map,Equiv.coe_toEmbedding,Equiv.coe_addRight]
  constructor
  · rintro ⟨v,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨u,hu,(add_assoc ..).symm⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨u+x,⟨u,hu,rfl⟩,add_assoc ..⟩

/-- An independent preliminary translation can orient each row before the
equal-vector prime-fiber bound is applied. -/
theorem oriented_batch {I : Type*} [LinearOrder I] (R : I→Finset (Board L p)) (ids : Finset I)
    (o : I→Board L p) (occupied : Finset (Board L p)) (t : Fin L→ℕ) (w : ℕ)
    (shape : ∀i∈ids,counts L p (shift (R i) (o i))=t)
    (factor : ids.card ≤ 1 ∨ dot L t t ≤ 2*w) (room : ids.card*w < p)
    (available : dot L t (counts L p occupied)+(ids.card-1)*w < p) :
    ∃h:I→Board L p,(∀i∈ids,Disjoint occupied (shift (R i) (h i))) ∧
      (∀i∈ids,∀j∈ids,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      ∀i∈ids,counts L p (shift (R i) (h i))=t := by
  obtain ⟨h,away,apart,size⟩ := batch L p (fun i=> shift (R i) (o i)) ids occupied t w shape factor room available
  refine ⟨fun i=> o i+h i,?_,?_,?_⟩
  · simpa only [double_shift] using away
  · simpa only [double_shift] using apart
  · simpa only [double_shift] using size

end ToroidalPrimeFibers

namespace ToroidalSparseSupport
open Finset ToroidalPrimeFibers ToroidalThreeHorizontal
variable {I V : Type*} [DecidableEq I] [DecidableEq V]

def localCost (S : I→Finset V) (rest : Finset I) (i : I) :=
  ∑q∈S i,(rest.filter (fun j=> q∈S j)).card

def peelable (S : I→Finset V) (s : Finset I) : Prop :=
  ∀u⊆s,u.Nonempty→∃i∈u,localCost S (u.erase i) i ≤ 2

/-- A row with at most two remaining overlap constraints can always choose
one of three colors. The constraints may depend on the site of the overlap. -/
theorem labels (S : I→Finset V) (f : I→V→ZMod 3) (s : Finset I) (peel : peelable S s) :
    ∃k:I→ZMod 3,∀i∈s,∀j∈s,i≠j→∀q∈S i,q∈S j→f i q+k i≠f j q+k j := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases empty:s=∅
    · subst s; exact ⟨0,by simp⟩
    obtain ⟨i,hi,small⟩:=peel s (Subset.rfl) (nonempty_iff_ne_empty.mpr empty)
    let u:=s.erase i
    have sub:u⊆s:=erase_subset ..
    obtain ⟨k,ok⟩:=ih u (erase_ssubset hi) (fun t ts=> peel t (ts.trans sub))
    let bad := fun q=>(u.filter (fun j=> q∈S j)).image (fun j=> f j q+k j-f i q)
    have lim : ((S i).biUnion bad).card < (univ : Finset (ZMod 3)).card := by
      rw [card_univ,ZMod.card]
      apply card_biUnion_le.trans_lt
      apply lt_of_le_of_lt (sum_le_sum (fun q _=> show (bad q).card≤(u.filter (fun j=> q∈S j)).card from card_image_le))
      exact lt_of_le_of_lt small (by decide)
    obtain ⟨v,_,free⟩:=exists_mem_notMem_of_card_lt_card lim
    have safe (j) (hj:j∈u) (q) (qi:q∈S i) (qj:q∈S j) : f i q+v≠f j q+k j := by
      intro eq
      apply free
      apply mem_biUnion.mpr
      exact ⟨q,qi,mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,qj⟩,by rw [←eq];abel⟩⟩
    refine ⟨Function.update k i v,?_⟩
    intro j hj l hl jl q qj ql
    by_cases ji:j=i
    · subst j;have li:=Ne.symm jl
      simpa [li] using safe l (mem_erase.mpr ⟨li,hl⟩) q qj ql
    by_cases li:l=i
    · subst l;simpa [ji] using (safe j (mem_erase.mpr ⟨ji,hj⟩) q ql qj).symm
    simpa [ji,li] using ok j (mem_erase.mpr ⟨ji,hj⟩) l (mem_erase.mpr ⟨li,hl⟩) jl q qj ql

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {m : ℕ} [NeZero m]
abbrev K (m : ℕ) := Fin (m*3)
def support (R : Finset (K m)) := R.image (residue m 3)

theorem physical (R : I→Finset (K m)) (s : Finset I)
    (thin : ∀i∈s,Set.InjOn (residue m 3) (R i:Set (K m)))
    (peel : peelable (fun i=> support (R i)) s) :
    ∃k:I→ZMod 3,∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (lift m 3 (k i))) (shift (R j) (lift m 3 (k j))) := by
  classical
  let chooseMark := fun i q=> if e:∃z∈R i,residue m 3 z=q then e.choose else 0
  let f := fun i q=> field m 3 (chooseMark i q)
  have atMark (i) (hi:i∈s) (z) (hz:z∈R i) : f i (residue m 3 z)=field m 3 z := by
    have e : ∃w∈R i,residue m 3 w=residue m 3 z := ⟨z,hz,rfl⟩
    have h := thin i hi e.choose_spec.1 hz e.choose_spec.2
    simp [f,chooseMark,e,h]
  obtain ⟨k,ok⟩:=labels (fun i=> support (R i)) f s peel
  refine ⟨k,?_⟩
  intro i hi j hj ij
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨a,ha,e⟩:=mem_map.mp hz
  obtain ⟨b,hb,e'⟩:=mem_map.mp hz'
  change a+lift m 3 (k i)=z at e
  change b+lift m 3 (k j)=z at e'
  have same:=congrArg (residue m 3) (e.trans e'.symm)
  have eq:=congrArg (field m 3) (e.trans e'.symm)
  rw [(lift_coords m 3 ..).1,(lift_coords m 3 ..).1] at same
  rw [(lift_coords m 3 ..).2,(lift_coords m 3 ..).2] at eq
  have no:=ok i hi j hj ij (residue m 3 a) (mem_image_of_mem _ ha) (same.symm ▸ mem_image_of_mem _ hb)
  rw [atMark i hi a ha,same,atMark j hj b hb] at no
  exact no eq
end ToroidalSparseSupport

namespace ToroidalPairDegree
open Finset
variable {I V : Type*} [DecidableEq V]

def deg (s : Finset I) (a b : I→V) (r : V) : ℕ :=
  (s.filter (fun i=> a i=r ∨ b i=r)).card

theorem deg_mono {s t : Finset I} (st:s⊆t) (a b : I→V) (r : V) :
    deg s a b r ≤ deg t a b r := card_le_card (filter_subset_filter _ st)

theorem deg_erase [DecidableEq I] (s : Finset I) (a b : I→V) (r : V) (i : I) :
    deg (s.erase i) a b r=deg s a b r-(if i∈s ∧ (a i=r ∨ b i=r) then 1 else 0) := by
  classical
  have h : (s.erase i).filter (fun j=> a j=r ∨ b j=r)=(s.filter (fun j=> a j=r ∨ b j=r)).erase i := by
    ext j
    simp only [mem_filter,mem_erase];tauto
  unfold deg
  rw [h]
  by_cases mem : i∈s ∧ (a i=r ∨ b i=r)
  · rw [card_erase_of_mem (mem_filter.mpr mem),if_pos mem]
  · rw [erase_eq_of_notMem (fun hi=> mem (mem_filter.mp hi)),if_neg mem,Nat.sub_zero]

/-- In a loop-free multigraph with all degrees at most two except one vertex
of degree at most three, some edge has endpoint-degree sum at most four. -/
theorem exists_light (s : Finset I) (a b : I→V) (q : V)
    (loopFree : ∀i∈s,a i≠b i) (hub : deg s a b q ≤ 3)
    (low : ∀r,r≠q→deg s a b r ≤ 2) (nonempty : s.Nonempty) :
    ∃i∈s,deg s a b (a i)+deg s a b (b i) ≤ 4 := by
  classical
  by_contra! high
  have touches (i : I) (hi:i∈s) : a i=q ∨ b i=q := by
    by_contra! away
    have da:=low _ away.1
    have db:=low _ away.2
    have sum:=high i hi
    omega
  have hcard : deg s a b q=s.card := by
    rw [deg,filter_eq_self.mpr touches]
  let other (i : I) := if a i=q then b i else a i
  have endpoints (i : I) (hi:i∈s) :
      (a i=q ∧ b i=other i) ∨ (b i=q ∧ a i=other i) := by
    by_cases eq:a i=q
    · exact Or.inl ⟨eq,by simp [other,eq]⟩
    · exact Or.inr ⟨(touches i hi).resolve_left eq,by simp [other,eq]⟩
  have diff (i : I) (hi:i∈s) : other i≠q := by
    obtain ⟨al,br⟩|⟨bl,ar⟩:=endpoints i hi
    · exact fun h=> loopFree i hi (al.trans (br.trans h).symm)
    · exact fun h=> loopFree i hi ((ar.trans h).trans bl.symm)
  have sums (i : I) (hi:i∈s) : 4 < deg s a b q+deg s a b (other i) := by
    have span:=high i hi
    rcases endpoints i hi with ⟨al,br⟩|⟨bl,ar⟩
    · simpa only [al,br] using span
    · simpa only [bl,ar,Nat.add_comm] using span
  have twice (i : I) (hi:i∈s) : deg s a b (other i)=2 := by
    have bound:=low _ (diff i hi)
    have sum:=sums i hi
    omega
  have fiber (r : V) (hr:r∈s.image other) :
      (s.filter (fun i=> other i=r)).card=2 := by
    obtain ⟨j,hj,rfl⟩:=mem_image.mp hr
    rw [←twice j hj]
    unfold deg
    apply congrArg Finset.card
    ext i
    simp only [mem_filter]
    constructor
    · rintro ⟨hi,eq⟩
      exact ⟨hi,(endpoints i hi).elim (fun h=> Or.inr (h.2.trans eq)) (fun h=> Or.inl (h.2.trans eq))⟩
    · rintro ⟨hi,hit⟩
      refine ⟨hi,?_⟩
      have outside:=diff j hj
      rcases endpoints i hi with ⟨al,br⟩|⟨bl,ar⟩
      · rcases hit with eq|eq
        · exact (outside (eq.symm.trans al)).elim
        · exact br.symm.trans eq
      · rcases hit with eq|eq
        · exact ar.symm.trans eq
        · exact (outside (eq.symm.trans bl)).elim
  have count := card_eq_sum_card_fiberwise (s:=s) (t:=s.image other) (f:=other)
    (fun i hi=> mem_image_of_mem other hi)
  rw [sum_congr rfl fiber] at count
  simp only [sum_const,nsmul_eq_mul] at count
  obtain ⟨j,hj⟩:=nonempty
  have large:=sums j hj
  have dj:=twice j hj
  omega

end ToroidalPairDegree

namespace ToroidalPairKernel
open Finset ToroidalPrimeFibers ToroidalPairDegree
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {m : ℕ} [NeZero m] {I : Type*} [DecidableEq I]
abbrev K (m : ℕ) := Fin (m*3)

def Separate (s : Finset I) (A B : I→K m) (k : I→ZMod 3) : Prop :=
  ∀i∈s,∀j∈s,i≠j→∀x∈({A i,B i}:Finset _),∀y∈({A j,B j}:Finset _),
    residue m 3 x=residue m 3 y → field m 3 x+k i≠field m 3 y+k j

private theorem extend_shift (s : Finset I) (A B : I→K m) (i : I) (k : I→ZMod 3)
    (different : ∀j∈s,residue m 3 (A j)≠residue m 3 (B j))
    (small : deg s (fun j=> residue m 3 (A j)) (fun j=> residue m 3 (B j)) (residue m 3 (A i))+
      deg s (fun j=> residue m 3 (A j)) (fun j=> residue m 3 (B j)) (residue m 3 (B i)) ≤ 2) :
    ∃t:ZMod 3,∀j∈s,∀x∈({A i,B i}:Finset _),∀y∈({A j,B j}:Finset _),
      residue m 3 x=residue m 3 y → field m 3 x+t≠field m 3 y+k j := by
  classical
  let a := fun j=> residue m 3 (A j)
  let b := fun j=> residue m 3 (B j)
  let val := fun (r:Fin m) j=> if a j=r then field m 3 (A j) else field m 3 (B j)
  let bad := fun x=>(s.filter (fun j=> a j=residue m 3 x ∨ b j=residue m 3 x)).image
    (fun j=> val (residue m 3 x) j+k j-field m 3 x)
  change deg s a b (residue m 3 (A i))+deg s a b (residue m 3 (B i)) ≤ 2 at small
  have bound (x:K m) : (bad x).card ≤ deg s a b (residue m 3 x) := card_image_le
  have lim : (bad (A i) ∪ bad (B i)).card < (univ : Finset (ZMod 3)).card := by
    rw [card_univ,ZMod.card]
    exact (card_union_le ..).trans_lt (lt_of_le_of_lt (Nat.add_le_add (bound _) (bound _)) (by omega))
  obtain ⟨t,_,free⟩:=exists_mem_notMem_of_card_lt_card lim
  refine ⟨t,fun j hj x hx y hy hit cl=>?_⟩
  have valy : val (residue m 3 x) j=field m 3 y := by
    rcases mem_insert.mp hy with e|e
    · subst y
      simp [val,a,hit]
    · have e' := mem_singleton.mp e
      subst y
      have ne : a j≠residue m 3 x := by simpa [a,hit] using different j hj
      simp [val,ne]
  have mem : t∈bad x := by
    apply mem_image.mpr
    refine ⟨j,mem_filter.mpr ⟨hj,?_⟩,?_⟩
    · rcases mem_insert.mp hy with e|e
      · exact Or.inl (hit.trans (congrArg (residue m 3) e)).symm
      · exact Or.inr (hit.trans (congrArg (residue m 3) (mem_singleton.mp e))).symm
    · rw [valy,←cl]
      abel
  rcases mem_insert.mp hx with e|e
  · exact free (mem_union_left _ (e ▸ mem))
  · exact free (mem_union_right _ ((mem_singleton.mp e) ▸ mem))

/-- The projected graph has at most one vertex of degree three. Each row can
then choose one of the three translations preserving its two residues. -/
theorem pack (s : Finset I) (A B : I→K m) (q : Fin m)
    (different : ∀i∈s,residue m 3 (A i)≠residue m 3 (B i))
    (hub : deg s (fun i=> residue m 3 (A i)) (fun i=> residue m 3 (B i)) q ≤ 3)
    (other : ∀r,r≠q→deg s (fun i=> residue m 3 (A i)) (fun i=> residue m 3 (B i)) r ≤ 2) :
    ∃k:I→ZMod 3,Separate s A B k := by
  classical
  let a := fun i=> residue m 3 (A i)
  let b := fun i=> residue m 3 (B i)
  change deg s a b q ≤ 3 at hub
  change ∀r,r≠q→deg s a b r ≤ 2 at other
  change ∀i∈s,a i≠b i at different
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases empty:s=∅
    · subst s
      exact ⟨0,by simp [Separate]⟩
    obtain ⟨i,hi,light⟩:=exists_light s a b q different hub other (nonempty_iff_ne_empty.mpr empty)
    let u:=s.erase i
    have sub:u⊆s:=erase_subset ..
    have mono (r:Fin m) : deg u a b r ≤ deg s a b r := card_le_card (filter_subset_filter _ sub)
    obtain ⟨old,apart⟩:=ih u (erase_ssubset hi) ((mono q).trans hub) (fun r hr=>(mono r).trans (other r hr))
      (fun j hj=> different j (sub hj))
    have count (r:Fin m) (touch:a i=r ∨ b i=r) : deg s a b r=deg u a b r+1 := by
      have h : insert i u=s := insert_erase hi
      calc
        _ = deg (insert i u) a b r := congrArg (fun z=> deg z a b r) h.symm
        _ = _ := by simp [deg,touch,u,Finset.filter_insert]
    rw [count _ (Or.inl rfl),count _ (Or.inr rfl)] at light
    obtain ⟨t,free⟩:=extend_shift u A B i old (fun j hj=> different j (sub hj)) (by change deg u a b (a i)+deg u a b (b i) ≤ 2;omega)
    let k:=Function.update old i t
    refine ⟨k,?_⟩
    intro j hj l hl ne x hx y hy eq
    by_cases ji:j=i
    · subst j
      have li:l≠i:=Ne.symm ne
      simpa [k,li] using free l (mem_erase.mpr ⟨li,hl⟩) x hx y hy eq
    by_cases li:l=i
    · subst l
      simpa [k,ji] using (free j (mem_erase.mpr ⟨ji,hj⟩) y hy x hx eq.symm).symm
    simpa [k,ji,li] using apart j (mem_erase.mpr ⟨ji,hj⟩) l (mem_erase.mpr ⟨li,hl⟩) ne x hx y hy eq
end ToroidalPairKernel

namespace ToroidalFourPrime
open Finset ToroidalPrimeFibers ToroidalThreeHorizontal

/-- Rotate a row with distinct residues so one specified residue is empty. -/
theorem orient_when_missing {L p : ℕ} [NeZero L] [Fact p.Prime]
    (R : Finset (Fin (L*p))) (cap : R.card < L)
    (cross : Set.InjOn (fun x:Fin (L*p)=> x.val%L) (R:Set (Fin (L*p)))) (m : Fin L) :
    ∃o:Fin (L*p),∀r:Fin L,counts L p (shift R o) r ≤ if r=m then 0 else 1 := by
  classical
  have gap : (R.image (residue L p)).card<(univ:Finset (Fin L)).card := by
    rw [card_univ,Fintype.card_fin]
    exact lt_of_le_of_lt card_image_le cap
  obtain ⟨s,_,absent⟩:=exists_mem_notMem_of_card_lt_card gap
  let u:=m-s
  let o:Fin (L*p):=⟨u.val,u.isLt.trans_le (Nat.le_mul_of_pos_right L (Fact.out : p.Prime).pos)⟩
  have shift_res (x : Fin (L*p)) : residue L p (x+o)=residue L p x+u := by
    apply Fin.ext
    change ((x.val+u.val)%(L*p))%L=(x.val%L+u.val)%L
    rw [Nat.mod_mul_right_mod,Nat.mod_add_mod]
  have pre (r : Fin L) (z : Fin (L*p)) (hz : z∈layer L p (shift R o) r) :
      ∃x∈R,x+o=z ∧ residue L p x+u=r := by
    obtain ⟨hz,er⟩:=mem_filter.mp hz
    obtain ⟨x,hx,eq⟩:=mem_map.mp hz
    change x+o=z at eq
    exact ⟨x,hx,eq,(shift_res x).symm.trans (eq.symm ▸ er)⟩
  refine ⟨o,fun r=>?_⟩
  by_cases hit : r=m
  · subst r
    rw [if_pos rfl]
    apply Nat.le_zero.mpr
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨x,hx,_,er⟩:=pre m z hz
    have su : s+u=m := by dsimp [u];abel
    exact absent (mem_image.mpr ⟨x,hx,add_right_cancel (er.trans su.symm)⟩)
  · rw [if_neg hit]
    apply card_le_one.mpr
    intro z hz w hw
    obtain ⟨x,hx,ez,er⟩:=pre r z hz
    obtain ⟨y,hy,ew,es⟩:=pre r w hw
    have eq : residue L p x=residue L p y := add_right_cancel (er.trans es.symm)
    have xy : x=y := cross hx hy (congrArg Fin.val eq)
    rw [←ez,←ew,xy]

theorem orient_missing {p : ℕ} [Fact p.Prime] (R : Finset (Fin (4*p))) (cap : R.card ≤ 3)
    (cross : Set.InjOn (fun x:Fin (4*p)=> x.val%4) (R:Set (Fin (4*p)))) (m : Fin 4) :
    ∃o:Fin (4*p),∀r:Fin 4,counts 4 p (shift R o) r ≤ if r=m then 0 else 1 :=
  orient_when_missing R (by omega) cross m
end ToroidalFourPrime

namespace ToroidalFourPrime
open Finset ToroidalThreeHorizontal ToroidalPrimeFibers

/-- Translation by one changes the sum of a three-point set by three.
The field is not needed: the additive order of 3 in Z/L is L/gcd(L,3). -/
theorem triple_orbit {L : ℕ} [NeZero L] (S : Finset (Fin L)) (sz : S.card=3) :
    L/Nat.gcd L 3≤(univ.image (fun u:Fin L=> shift S u)).card := by
  classical
  let e:=ZMod.finEquiv L
  let v (j : ℕ) := e.symm (j:ZMod L)
  let sumOf (A : Finset (Fin L)) := ∑x∈A,e x
  have moment (j : ℕ) : sumOf (shift S (v j))=sumOf S+j•(3:ZMod L) := by
    unfold sumOf shift
    rw [sum_map]
    change (∑x∈S,e (x+v j))=(∑x∈S,e x)+j•(3:ZMod L)
    simp only [map_add,sum_add_distrib,sum_const,sz,v,e.apply_symm_apply,nsmul_eq_mul]
    ring
  have order : addOrderOf (3:ZMod L)=L/Nat.gcd L 3 := ZMod.addOrderOf_coe 3 (NeZero.ne L)
  apply le_card_of_inj_on_range (fun j=> shift S (v j))
  · intro j _
    exact mem_image.mpr ⟨v j,mem_univ _,rfl⟩
  · intro i hi j hj eq
    have same:=congrArg sumOf eq
    rw [moment,moment] at same
    apply nsmul_injOn_Iio_addOrderOf (x:=(3:ZMod L)) _ _ (add_left_cancel same)
    · change i < addOrderOf (3:ZMod L)
      rwa [order]
    · change j < addOrderOf (3:ZMod L)
      rwa [order]

/-- At each stage fewer rotations are occupied than are available for the new triple. -/
theorem distinct_triple_rotations {I : Type*} [DecidableEq I] {L : ℕ} [NeZero L]
    (A : I→Finset (Fin L)) (C : Finset I) (sz : ∀i∈C,(A i).card=3)
    (cap : C.card ≤ L/Nat.gcd L 3) :
    ∃u:I→Fin L,Set.InjOn (fun i=> shift (A i) (u i)) (C:Set I) := by
  classical
  induction C using Finset.induction_on with
  | empty => exact ⟨fun _=>0,by simp⟩
  | @insert i C fresh ih =>
    have small : C.card < L/Nat.gcd L 3 := by rw [card_insert_of_notMem fresh] at cap;omega
    obtain ⟨v,inj⟩:=ih (fun j hj=> sz j (mem_insert_of_mem hj)) small.le
    let used:=C.image (fun j=> shift (A j) (v j))
    have space : used.card<(univ.image (fun z:Fin L=> shift (A i) z)).card :=
      (lt_of_le_of_lt card_image_le small).trans_le (triple_orbit (A i) (sz i (mem_insert_self _ _)))
    obtain ⟨B,avail,free⟩:=exists_mem_notMem_of_card_lt_card space
    obtain ⟨b,_,eb⟩:=mem_image.mp avail
    let u:=Function.update v i b
    have other (j:I) (hj:j∈C) : u j=v j := by
      have ne : j≠i := fun eq=> fresh (eq ▸ hj)
      exact Function.update_of_ne ne _ _
    refine ⟨u,?_⟩
    rw [coe_insert,Set.injOn_insert (by simpa using fresh)]
    refine ⟨?_,?_⟩
    · intro j hj k hk eq
      apply inj hj hk
      change shift (A j) (u j)=shift (A k) (u k) at eq
      simpa only [other j hj,other k hk] using eq
    · rintro ⟨j,hj,eq⟩
      apply free
      refine mem_image.mpr ⟨j,hj,?_⟩
      change shift (A j) (u j)=shift (A i) (u i) at eq
      rw [other j hj,show u i=b from Function.update_self ..,eb] at eq
      exact eq

theorem rotation_residue {L p : ℕ} [NeZero L] [Fact p.Prime] (x o : Fin (L*p)) :
    residue L p (x+o)=residue L p x+residue L p o := by
  apply Fin.ext
  change ((x.val+o.val)%(L*p))%L=(x.val%L+o.val%L)%L
  rw [Nat.mod_mul_right_mod,Nat.mod_add_mod,Nat.add_mod_mod]

theorem shifted_image {L p : ℕ} [NeZero L] [Fact p.Prime] (A : Finset (Fin (L*p))) (o : Fin (L*p)) :
    (shift A o).image (residue L p)=shift (A.image (residue L p)) (residue L p o) := by
  ext r
  constructor
  · intro hr
    obtain ⟨z,hz,rfl⟩:=mem_image.mp hr
    obtain ⟨x,hx,eq⟩:=mem_map.mp hz
    change x+o=z at eq
    subst z
    exact mem_map.mpr ⟨_,mem_image.mpr ⟨x,hx,rfl⟩,(rotation_residue x o).symm⟩
  · intro hr
    obtain ⟨k,hk,eq⟩:=mem_map.mp hr
    obtain ⟨x,hx,rfl⟩:=mem_image.mp hk
    change residue L p x+residue L p o=r at eq
    exact mem_image.mpr ⟨x+o,mem_map.mpr ⟨x,hx,rfl⟩,(rotation_residue x o).trans eq⟩

theorem rotated_thin {L p : ℕ} [NeZero L] [Fact p.Prime] (A : Finset (Fin (L*p)))
    (cross : Set.InjOn (fun x:Fin (L*p)=> x.val%L) (A:Set (Fin (L*p)))) (o : Fin (L*p)) (r : Fin L) :
    counts L p (shift A o) r ≤ 1 := by
  apply card_le_one.mpr
  intro z hz w hw
  obtain ⟨hz,hzr⟩:=mem_filter.mp hz
  obtain ⟨hw,hwr⟩:=mem_filter.mp hw
  obtain ⟨x,hx,ex⟩:=mem_map.mp hz
  obtain ⟨y,hy,ey⟩:=mem_map.mp hw
  change x+o=z at ex
  change y+o=w at ey
  have same : residue L p (x+o)=residue L p (y+o) := by rw [ex,ey,hzr,hwr]
  rw [rotation_residue,rotation_residue] at same
  have eq : x=y := cross hx hy (congrArg Fin.val (add_right_cancel same))
  rw [←ex,←ey,eq]

theorem physical_triple_rotations {I : Type*} [DecidableEq I] {L p : ℕ} [NeZero L] [Fact p.Prime]
    (R : I→Finset (Fin (L*p))) (C : Finset I) (cap : C.card ≤ L/Nat.gcd L 3)
    (cross : ∀i∈C,Set.InjOn (fun x:Fin (L*p)=> x.val%L) (R i : Set (Fin (L*p)))) :
    ∃o:I→Fin (L*p),∀i∈C,∀j∈C,i≠j→(R i).card=3→(R j).card=3→
      (shift (R i) (o i)).image (residue L p)≠(shift (R j) (o j)).image (residue L p) := by
  classical
  let D:=C.filter (fun i=>(R i).card=3)
  let A (i:I) := (R i).image (residue L p)
  have sz (i:I) (hi:i∈D) : (A i).card=3 := by
    obtain ⟨inC,three⟩:=mem_filter.mp hi
    have inj : Set.InjOn (residue L p) (R i : Set (Fin (L*p))) :=
      fun _ hx _ hy eq=> cross i inC hx hy (congrArg Fin.val eq)
    exact (card_image_of_injOn inj).trans three
  obtain ⟨u,separate⟩:=distinct_triple_rotations A D sz ((card_filter_le ..).trans cap)
  let o (i:I) : Fin (L*p):=⟨(u i).val,(u i).isLt.trans_le (Nat.le_mul_of_pos_right L (Fact.out : p.Prime).pos)⟩
  have lift (i:I) : residue L p (o i)=u i := Fin.ext (Nat.mod_eq_of_lt (u i).isLt)
  refine ⟨o,?_⟩
  intro i hi j hj ne si sj eq
  rw [shifted_image,shifted_image,lift,lift] at eq
  exact ne (separate (show i∈D from mem_filter.mpr ⟨hi,si⟩) (show j∈D from mem_filter.mpr ⟨hj,sj⟩) eq)
end ToroidalFourPrime

namespace ToroidalTripleCycle
open Finset ToroidalThreeHorizontal ToroidalPrimeFibers ToroidalPairDegree
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {m : ℕ} [NeZero m] {I : Type*} [DecidableEq I]
abbrev K (m : ℕ) := Fin (m*3)

def repr (x : Fin m) : K m := ⟨x.val,by have := x.isLt;omega⟩
theorem res_repr (x : Fin m) : residue m 3 (repr x)=x := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt x.isLt

/-- Realize an orientation of the two endpoints modulo m by translating the
physical pairs, then separate their positions in each class of three. -/
theorem physical (s : Finset I) (A B : I→K m)
    (distinct : ∀i∈s,residue m 3 (A i)≠residue m 3 (B i))
    (x : I→Fin m) (q : Fin m)
    (hub : deg s x (fun i=> x i+(residue m 3 (B i)-residue m 3 (A i))) q ≤ 3)
    (low : ∀r,r≠q→deg s x (fun i=> x i+(residue m 3 (B i)-residue m 3 (A i))) r ≤ 2) :
    ToroidalLinkedPairs.joint (fun i=>({A i,B i}:Finset _)) s := by
  classical
  let v := fun i=> repr (x i-residue m 3 (A i))
  let L := fun i=> A i+v i
  let R := fun i=> B i+v i
  have la : (fun i=> residue m 3 (L i))=x := by
    funext i
    change residue m 3 (A i+repr (x i-residue m 3 (A i)))=x i
    rw [ToroidalFourPrime.rotation_residue,res_repr]; abel
  have rb : (fun i=> residue m 3 (R i))=(fun i=> x i+(residue m 3 (B i)-residue m 3 (A i))) := by
    funext i
    change residue m 3 (B i+repr (x i-residue m 3 (A i)))=_
    rw [ToroidalFourPrime.rotation_residue,res_repr]; abel
  have thin (i) (hi:i∈s) : residue m 3 (L i)≠residue m 3 (R i) := by
    change residue m 3 (A i+v i)≠residue m 3 (B i+v i)
    rw [ToroidalFourPrime.rotation_residue,ToroidalFourPrime.rotation_residue,ne_eq,add_left_inj]
    exact distinct i hi
  obtain ⟨k,ok⟩:=ToroidalPairKernel.pack s L R q thin (by rwa [la,rb]) (by rwa [la,rb])
  let shiftBy := fun i=> v i+lift m 3 (k i)
  refine ⟨shiftBy,?_⟩
  intro i hi j hj ne
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨u,hu,eu⟩:=mem_map.mp hz
  obtain ⟨w,hw,ew⟩:=mem_map.mp hz'
  change u+shiftBy i=z at eu
  change w+shiftBy j=z at ew
  have fl (i:I) (y:K m) (hy:y∈({A i,B i}:Finset _)) : y+v i∈({L i,R i}:Finset _) := by
    rcases mem_insert.mp hy with e|e
    · exact mem_insert.mpr (Or.inl (congrArg (·+v i) e))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (congrArg (·+v i) (mem_singleton.mp e))))
  have eq : (u+v i)+lift m 3 (k i)=(w+v j)+lift m 3 (k j) := by simpa [shiftBy,add_assoc] using eu.trans ew.symm
  have same:=congrArg (residue m 3) eq
  have fields:=congrArg (field m 3) eq
  rw [(lift_coords m 3 ..).1,(lift_coords m 3 ..).1] at same
  rw [(lift_coords m 3 ..).2,(lift_coords m 3 ..).2] at fields
  exact ok i hi j hj ne _ (fl i u hu) _ (fl j w hw) same fields

end ToroidalTripleCycle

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

namespace ToroidalTriplePairOrient
open Finset

private theorem unique_involution {m : ℕ} [NeZero m] {x y : Fin m}
    (xn : x≠0) (yn : y≠0) (xi : x=-x) (yi : y=-y) : x=y := by
  have hx := congrArg Fin.val xi
  have hy := congrArg Fin.val yi
  rw [Fin.val_neg,if_neg xn] at hx
  rw [Fin.val_neg,if_neg yn] at hy
  apply Fin.ext
  have := x.isLt
  have := y.isLt
  omega

/-- Among the two closing edges of an oriented triple, there is a gap
that is different from its negative. -/
theorem closing_gap {m : ℕ} [NeZero m] (a b c : Fin m) (ab:a≠b) (bc:b≠c) (ca:c≠a) :
    c-b≠ -(c-b) ∨ a-c≠ -(a-c) := by
  by_contra! h
  have eq := unique_involution (sub_ne_zero.mpr bc.symm) (sub_ne_zero.mpr ca.symm) h.1 h.2
  apply ab
  have z : a-c=b-c := calc
    a-c = c-b := eq.symm
    _ = -(c-b) := h.1
    _ = b-c := neg_sub .. 
  exact sub_left_inj.mp z

/-- Reserve a directed edge a→b and the third residue c. Translate the
prescribed pairs with distinct starts and distinct ends, keeping a available
as a start and b as an end. The placements omit at least one of b→c and c→a. -/
theorem orient {m : ℕ} [NeZero m] {I : Type*} [DecidableEq I]
    (s : Finset I) (A B : I→Fin m) (a b c : Fin m) (ab:a≠b) (bc:b≠c) (ca:c≠a)
    (room : s.card+2 ≤ m) :
    ∃u X Y : I→Fin m,
      (∀i∈s,(X i=A i+u i ∧ Y i=B i+u i) ∨ (X i=B i+u i ∧ Y i=A i+u i)) ∧
      Set.InjOn X (s:Set I) ∧ Set.InjOn Y (s:Set I) ∧ (∀i∈s,X i≠a ∧ Y i≠b) ∧
      ((∀i∈s,X i=b → Y i≠c) ∨ (∀i∈s,X i=c → Y i≠a)) := by
  classical
  obtain ⟨g,choice,avoidNeg⟩ : ∃g:Fin m,(g=c-b ∨ g=a-c) ∧ g≠ -g := by
    rcases closing_gap a b c ab bc ca with left|right
    · exact ⟨_,Or.inl rfl,left⟩
    · exact ⟨_,Or.inr rfl,right⟩
  let U (i : I) := if B i-A i=g then B i else A i
  let V (i : I) := if B i-A i=g then A i else B i
  have noGap (i : I) : V i-U i≠g := by
    by_cases eq:B i-A i=g
    · simp only [U,V,if_pos eq]
      intro rev
      apply avoidNeg
      calc
        g = A i-B i := rev.symm
        _ = -(B i-A i) := (neg_sub ..).symm
        _ = -g := by rw [eq]
    · simpa [U,V,eq] using eq
  let d : Option I→Fin m
    | none => b-a
    | some i => V i-U i
  have cap : s.insertNone.card < Fintype.card (Fin m) := by
    rw [card_insertNone,Fintype.card_fin]
    omega
  obtain ⟨pos,start,finish⟩:=ToroidalCrossLayer.prescribed s.insertNone d cap
  let t:=a-pos none
  let X (i : I) := pos (some i)+t
  let Y (i : I) := pos (some i)+d (some i)+t
  let u (i : I) := X i-U i
  have atA : pos none+t=a := by dsimp [t]; abel
  have atB : pos none+d none+t=b := by dsimp [t,d]; abel
  have xval (i:I) : X i=U i+u i := by dsimp [u]; abel
  have yval (i:I) : Y i=V i+u i := by dsimp [Y,u,X,d]; abel
  have span (i:I) : Y i-X i≠g := by
    rw [xval,yval,add_sub_add_right_eq_sub]
    exact noGap i
  refine ⟨u,X,Y,?_,?_,?_,?_,?_⟩
  · intro i _
    by_cases eq:B i-A i=g
    · exact Or.inr ⟨by simpa [U,eq] using xval i,by simpa [V,eq] using yval i⟩
    · exact Or.inl ⟨by simpa [U,eq] using xval i,by simpa [V,eq] using yval i⟩
  · intro i hi j hj eq
    exact Option.some.inj (start (some_mem_insertNone.mpr hi) (some_mem_insertNone.mpr hj) (add_right_cancel eq))
  · intro i hi j hj eq
    exact Option.some.inj (finish (some_mem_insertNone.mpr hi) (some_mem_insertNone.mpr hj) (add_right_cancel eq))
  · intro i hi
    constructor
    · intro eq
      exact Option.some_ne_none i (start (some_mem_insertNone.mpr hi) none_mem_insertNone
        (add_right_cancel (eq.trans atA.symm)))
    · intro eq
      exact Option.some_ne_none i (finish (some_mem_insertNone.mpr hi) none_mem_insertNone
        (add_right_cancel (eq.trans atB.symm)))
  · rcases choice with rfl|rfl
    · exact Or.inl (fun i _ hi hj=> span i (by rw [hi,hj]))
    · exact Or.inr (fun i _ hi hj=> span i (by rw [hi,hj]))

end ToroidalTriplePairOrient

namespace ToroidalOneTriple
open Finset ToroidalPrimeFibers ToroidalThreeHorizontal ToroidalSparseSupport
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {m : ℕ} [NeZero m] {I : Type*} [DecidableEq I]
abbrev K (m:ℕ):=Fin (m*3)

theorem peel_congr {J V : Type*} [DecidableEq J] [DecidableEq V] {s : Finset J} {S T : J→Finset V}
    (eq : ∀i∈s,S i=T i) (h : peelable S s) : peelable T s := by
  classical
  intro u us hu
  obtain ⟨i,hi,less⟩:=h u us hu
  refine ⟨i,hi,?_⟩
  have fil (q:V) : (u.erase i).filter (fun j=> q∈T j)=(u.erase i).filter (fun j=> q∈S j) := by
    apply filter_congr
    intro j hj
    rw [eq j (us (mem_erase.mp hj).2)]
  simpa only [localCost,←eq i (us hi),fil] using less

def masks {V:Type*} [DecidableEq V] (a b c:V) (X Y:I→V) : Option I→Finset V
  | none=>{a,b,c}
  | some i=>{X i,Y i}

/-- Lift an oriented quotient and a peelable incidence pattern to simultaneous
shifts of a fixed triple and nonloop pairs on the original cycle. -/
theorem lift (P : Finset I) (A B : I→K m) (a b c : K m)
    (ab : residue m 3 a≠residue m 3 b) (bc : residue m 3 b≠residue m 3 c)
    (ca : residue m 3 c≠residue m 3 a)
    (dif : ∀i∈P,residue m 3 (A i)≠residue m 3 (B i))
    (u X Y : I→Fin m)
    (orient : ∀i∈P,(X i=residue m 3 (A i)+u i ∧ Y i=residue m 3 (B i)+u i)∨
      (X i=residue m 3 (B i)+u i ∧ Y i=residue m 3 (A i)+u i))
    (peel : peelable (masks (residue m 3 a) (residue m 3 b) (residue m 3 c) X Y) P.insertNone) :
    ∃t:K m,∃h:I→K m,(∀i∈P,Disjoint (shift ({a,b,c}:Finset _) t) (shift {A i,B i} (h i)))∧
      ∀i∈P,∀j∈P,i≠j→Disjoint (shift ({A i,B i}:Finset _) (h i)) (shift {A j,B j} (h j)) := by
  classical
  let v := fun i=> ToroidalTripleCycle.repr (u i)
  let F : Option I→Finset (K m) := fun o=> match o with
    | none=>{a,b,c}
    | some i=>{A i+v i,B i+v i}
  have ra (i) (z:K m) : residue m 3 (z+v i)=residue m 3 z+u i := by
    rw [ToroidalFourPrime.rotation_residue,ToroidalTripleCycle.res_repr]
  have same (o) (ho:o∈P.insertNone) : masks (residue m 3 a) (residue m 3 b) (residue m 3 c) X Y o=
      support (F o) := by
    cases o with
    | none=> simp [F,masks,support]
    | some i=>
      have hi:i∈P:=by simpa using ho
      rcases orient i hi with ⟨x,y⟩|⟨x,y⟩
      · simp [F,masks,support,x,y,ra]
      · simp [F,masks,support,x,y,ra,Finset.pair_comm]
  have inj (o) (ho:o∈P.insertNone) : Set.InjOn (residue m 3) (F o : Set (K m)) := by
    intro z hz w hw eq
    cases o with
    | none=>
      change z∈({a,b,c}:Finset _) at hz
      change w∈({a,b,c}:Finset _) at hw
      simp only [mem_insert,mem_singleton] at hz hw
      rcases hz with rfl|rfl|rfl <;> rcases hw with rfl|rfl|rfl <;> first | rfl | contradiction | exact False.elim (ab eq.symm) | exact False.elim (bc eq.symm) | exact False.elim (ca eq.symm)
    | some i=>
      have neq : residue m 3 (A i+v i)≠residue m 3 (B i+v i) := by
        rw [ra,ra,ne_eq,add_left_inj];exact dif i (by simpa using ho)
      change z∈({A i+v i,B i+v i}:Finset _) at hz
      change w∈({A i+v i,B i+v i}:Finset _) at hw
      simp only [mem_insert,mem_singleton] at hz hw
      rcases hz with rfl|rfl <;> rcases hw with rfl|rfl <;> first | rfl | contradiction | exact False.elim (neq eq.symm)
  obtain ⟨k,apart⟩:=ToroidalSparseSupport.physical F P.insertNone inj (peel_congr same peel)
  let t := ToroidalPrimeFibers.lift m 3 (k none)
  let h := fun i=> v i+ToroidalPrimeFibers.lift m 3 (k (some i))
  have moved (i) : shift (F (some i)) (ToroidalPrimeFibers.lift m 3 (k (some i)))=shift {A i,B i} (h i) := by
    change shift {A i+v i,B i+v i} _=_
    rw [show ({A i+v i,B i+v i}:Finset _)=shift {A i,B i} (v i) by simp [shift],ToroidalLinkedPairs.shift_twice]
  refine ⟨t,h,?_,?_⟩
  · intro i hi
    have r:=apart none (by simp) (some i) (by simpa using hi) (by simp)
    rw [moved] at r;exact r
  · intro i hi j hj ne
    have r:=apart (some i) (by simpa using hi) (some j) (by simpa using hj) (by simpa using ne)
    rwa [moved,moved] at r
end ToroidalOneTriple

namespace ToroidalTriplePairPeel
open Finset ToroidalSparseSupport
variable {I V : Type*} [DecidableEq I] [DecidableEq V]

def mask (a b c : V) (X Y : I→V) : Option I→Finset V
  | none => {a,b,c}
  | some i => {X i,Y i}

private def atEnd (a : V) (X : I→V) : Option I→V
  | none => a
  | some i => X i

private theorem end_inj (s : Finset I) (X : I→V) (a : V)
    (xi : Set.InjOn X (s:Set I)) (clear : ∀i∈s,X i≠a) :
    Set.InjOn (atEnd a X) (s.insertNone:Set (Option I)) := by
  rintro (_|i) mi (_|j) mj eq
  · rfl
  · exact (clear j (some_mem_insertNone.mp mj) eq.symm).elim
  · exact (clear i (some_mem_insertNone.mp mi) eq).elim
  · exact congrArg some (xi (some_mem_insertNone.mp mi) (some_mem_insertNone.mp mj) eq)

private theorem endpoint_count (u : Finset (Option I)) (S : Option I→Finset V)
    (A B : Option I→V) (r : V) (as : Set.InjOn A (u:Set _)) (bs : Set.InjOn B (u:Set _))
    (cover : ∀j∈u,r∈S j → A j=r ∨ B j=r) :
    (u.filter (fun j=> r∈S j)).card ≤ 2 := by
  have single (f:Option I→V) (inj:Set.InjOn f (u:Set _)) :
      (u.filter (fun j=> f j=r)).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact inj (mem_filter.mp hi).1 (mem_filter.mp hj).1 ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have sub : u.filter (fun j=> r∈S j) ⊆ u.filter (fun j=> A j=r) ∪ u.filter (fun j=> B j=r) := by
    intro j hj
    obtain ⟨mem,h⟩:=mem_filter.mp hj
    rcases cover j mem h with z|z
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,z⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,z⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add (single A as) (single B bs)))

private theorem remaining_one (S : Option I→Finset V) (u:Finset (Option I)) (i:Option I)
    (hi:i∈u) (r:V) (hit:r∈S i) (cap:(u.filter (fun j=> r∈S j)).card ≤ 2) :
    ((u.erase i).filter (fun j=> r∈S j)).card ≤ 1 := by
  have eq : (u.erase i).filter (fun j=> r∈S j)=(u.filter (fun j=> r∈S j)).erase i := by
    ext j
    simp [and_assoc]
  rw [eq,card_erase_of_mem (mem_filter.mpr ⟨hi,hit⟩)]
  omega

private theorem pair_cost (a b c : V) (X Y:I→V) (u:Finset (Option I)) (i:I)
    (small : ∀r∈({X i,Y i}:Finset V),
      (u.filter (fun j=> r∈mask a b c X Y j)).card ≤ 1) :
    localCost (mask a b c X Y) u (some i) ≤ 2 := calc
  _ ≤ ∑_r∈({X i,Y i}:Finset V), 1 := sum_le_sum small
  _ ≤ 2 := by simp only [sum_const,nsmul_eq_mul,mul_one]; exact (card_insert_le ..).trans (by simp)

private theorem one_contact (S : Option I→Finset V) (rest : Finset (Option I)) (i:Option I)
    (c:V) (hc:c∈S i) (few:rest.card ≤ 2)
    (outside:∀q∈S i,q≠c → ∀k∈rest,q∉S k) : localCost S rest i ≤ 2 := by
  unfold localCost
  rw [sum_eq_single c]
  · exact (card_filter_le ..).trans few
  · intro q hq ne
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro k hk
    exact outside q hq ne k (mem_filter.mp hk).1 (mem_filter.mp hk).2
  · exact fun h=>(h hc).elim

private theorem small_star (a b c : V) (X Y:I→V) (i j:I) (ij:i≠j)
    (ab:a≠b) (bc:b≠c) (ca:c≠a)
    (ic : X i=c) (jc:Y j=c) (di : Y i≠c) (ej:X j≠c)
    (db : Y i≠b) (ea:X j≠a) (avoid : X j≠b ∨ Y i≠a) :
    let u:Finset (Option I):={none,some i,some j}
    ∃k∈u,localCost (mask a b c X Y) (u.erase k) k ≤ 2 := by
  dsimp only
  have erj : ({none,some i,some j}:Finset (Option I)).erase (some j)={none,some i} := by
    ext z
    cases z <;> simp [ij,Ne.symm ij] <;> grind
  have eri : ({none,some i,some j}:Finset (Option I)).erase (some i)={none,some j} := by
    ext z
    cases z <;> simp [ij,Ne.symm ij] <;> grind
  by_cases de : Y i=X j
  · have da:Y i≠a := de ▸ ea
    have eb:X j≠b := de ▸ db
    refine ⟨none,by simp,?_⟩
    simp [localCost,mask,Finset.filter_insert,Finset.filter_singleton,ic,jc,ij,ij.symm,ab,bc,ca,ab.symm,bc.symm,ca.symm,
      db,db.symm,ea,ea.symm,da,da.symm,eb,eb.symm,di,di.symm,ej,ej.symm]
  · rcases avoid with eb|da
    · refine ⟨some j,by simp,?_⟩
      rw [erj]
      apply one_contact _ _ _ c (by simp [mask,jc]) (by simp)
      intro q hq ne k hk occupied
      have eq:q=X j := by simpa [mask,jc,ne] using hq
      subst q
      rcases mem_insert.mp hk with rfl|e
      · simpa [mask,ea,eb,ej] using occupied
      · rw [mem_singleton.mp e] at occupied
        simpa [mask,ic,ej,Ne.symm de] using occupied
    · refine ⟨some i,by simp,?_⟩
      rw [eri]
      apply one_contact _ _ _ c (by simp [mask,ic]) (by simp)
      intro q hq ne k hk occupied
      have eq:q=Y i := by simpa [mask,ic,ne] using hq
      subst q
      rcases mem_insert.mp hk with rfl|e
      · simpa [mask,da,db,di] using occupied
      · rw [mem_singleton.mp e] at occupied
        simpa [mask,jc,di,de] using occupied

/-- Every nonempty subfamily has a row meeting the remaining rows at
at most two residue incidences. -/
theorem peel (P:Finset I) (X Y:I→V) (a b c:V) (ab:a≠b) (bc:b≠c) (ca:c≠a)
    (dif:∀i∈P,X i≠Y i) (xi:Set.InjOn X (P:Set I)) (yi:Set.InjOn Y (P:Set I))
    (clear:∀i∈P,X i≠a ∧ Y i≠b)
    (nobad:(∀i∈P,X i=b→Y i≠c) ∨ (∀i∈P,X i=c→Y i≠a)) :
    peelable (mask a b c X Y) P.insertNone := by
  classical
  let S:=mask a b c X Y
  have as:=end_inj P X a xi (fun i hi=>(clear i hi).1)
  have bs:=end_inj P Y b yi (fun i hi=>(clear i hi).2)
  intro u sub non
  have count (v:Finset (Option I)) (vu:v⊆u) (r:V) (ok:none∉v ∨ r≠c) :
      (v.filter (fun j=> r∈S j)).card ≤ 2 := by
    apply endpoint_count v S (atEnd a X) (atEnd b Y) r (as.mono (vu.trans sub)) (bs.mono (vu.trans sub))
    rintro (_|j) hj h
    · have nc:r≠c:=ok.resolve_left (fun e=> e hj)
      simpa [S,mask,atEnd,nc,eq_comm] using h
    · simpa [S,mask,atEnd,eq_comm] using h
  by_cases easy:∃i:I,some i∈u ∧ (none∉u ∨ c∉S (some i))
  · obtain ⟨i,hi,ok⟩:=easy
    refine ⟨some i,hi,pair_cost a b c X Y _ i ?_⟩
    intro r hr
    apply remaining_one S u (some i) hi r hr
    exact count u (Subset.rfl) r (ok.imp_right (fun miss e=> miss (e ▸ hr)))
  have hn : none∈u := by
    by_contra no
    obtain ⟨k,hk⟩:=non
    cases k with
    | none => exact no hk
    | some i => exact easy ⟨i,hk,Or.inl no⟩
  let v := u.erase none
  have star (k:Option I) (hk:k∈v) : c∈S k := by
    cases k with
    | none => exact ((mem_erase.mp hk).1 rfl).elim
    | some i => by_contra h; exact easy ⟨i,(mem_erase.mp hk).2,Or.inr h⟩
  have few : v.card ≤ 2 := by
    have bound:=count v (erase_subset ..) c (Or.inl (notMem_erase none u))
    rwa [filter_true_of_mem star] at bound
  have split : insert none v=u := insert_erase hn
  by_cases two:v.card=2
  · obtain ⟨l,r,ne,shape⟩:=card_eq_two.mp two
    have lv:l∈v := shape ▸ mem_insert_self ..
    have rv:r∈v := shape ▸ mem_insert_of_mem (mem_singleton_self _)
    cases l with
    | none => exact ((mem_erase.mp lv).1 rfl).elim
    | some i =>
      cases r with
      | none => exact ((mem_erase.mp rv).1 rfl).elim
      | some j =>
        have hi:=some_mem_insertNone.mp (sub (mem_erase.mp lv).2)
        have hj:=some_mem_insertNone.mp (sub (mem_erase.mp rv).2)
        have ij:i≠j:=fun eq=> ne (congrArg some eq)
        have one (i j : I) (hi:i∈P) (hj:j∈P) (ij:i≠j) (ic:X i=c) (jc:Y j=c) :
            ∃k∈({none,some i,some j}:Finset _),localCost S (({none,some i,some j}:Finset _).erase k) k ≤ 2 := by
          apply small_star a b c X Y i j ij ab bc ca ic jc
          · exact fun h=> dif i hi (ic.trans h.symm)
          · exact fun h=> dif j hj (h.trans jc.symm)
          · exact (clear i hi).2
          · exact (clear j hj).1
          · rcases nobad with z|z
            · exact Or.inl (fun e=> z j hj e jc)
            · exact Or.inr (z i hi ic)
        have si : X i=c ∨ Y i=c := by simpa [S,mask,eq_comm] using star _ lv
        have sj : X j=c ∨ Y j=c := by simpa [S,mask,eq_comm] using star _ rv
        rw [←split,shape]
        rcases si with ic|ic <;> rcases sj with jc|jc
        · exact (ij (xi hi hj (ic.trans jc.symm))).elim
        · exact one i j hi hj ij ic jc
        · simpa only [Finset.pair_comm (some j) (some i)] using one j i hj hi ij.symm jc ic
        · exact (ij (yi hi hj (ic.trans jc.symm))).elim
  · by_cases empty:v=∅
    · rw [←split,empty]
      exact ⟨none,by simp,by simp [localCost]⟩
    · have sz:v.card=1 := by have:=card_pos.mpr (nonempty_iff_ne_empty.mpr empty); omega
      obtain ⟨k,hk⟩:=card_eq_one.mp sz
      have kv:k∈v:=hk ▸ mem_singleton_self _
      cases k with
      | none => exact ((mem_erase.mp kv).1 rfl).elim
      | some i =>
        refine ⟨some i,(mem_erase.mp kv).2,pair_cost a b c X Y _ i ?_⟩
        intro r _
        have small : (u.erase (some i)).card=1 := by
          rw [←split,hk]
          simp
        exact (card_filter_le ..).trans small.le

end ToroidalTriplePairPeel

namespace ToroidalPairLoops
open Finset ToroidalPrimeFibers ToroidalThreeHorizontal
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {m r : ℕ} [NeZero m] {I : Type*} [LinearOrder I]

private theorem light_layers (O : Finset (Fin (m*3))) (occ : O.card ≤ 2*r) :
    m-r≤(univ.filter (fun a:Fin m=> counts m 3 O a ≤ 1)).card := by
  classical
  let B := univ.filter (fun a:Fin m=>1 < counts m 3 O a)
  have total : (∑ a:Fin m,counts m 3 O a)=O.card := by
    simpa [counts,layer] using sum_card_fiberwise_eq_card_filter O
      (univ : Finset (Fin m)) (residue m 3)
  have twice : 2*B.card ≤ O.card := calc
    _ = ∑a∈B,2 := by simp [Nat.mul_comm]
    _ ≤ ∑a∈B,counts m 3 O a := sum_le_sum (fun a ha=> (mem_filter.mp ha).2)
    _ ≤ ∑a:Fin m,counts m 3 O a := sum_le_univ_sum_of_nonneg (fun _=> Nat.zero_le _)
    _ = _ := total
  have comp : (univ.filter (fun a:Fin m=> counts m 3 O a ≤ 1))=Bᶜ := by
    ext a
    simp [B]
  rw [comp,card_compl,Fintype.card_fin]
  omega

private theorem residue_add (x u : Fin (m*3)) :
    residue m 3 (x+u)=residue m 3 x+residue m 3 u := by
  apply Fin.ext
  change ((x.val+u.val)%(m*3))%m=(x.val%m+u.val%m)%m
  rw [Nat.mod_mul_right_mod,Nat.mod_add_mod,Nat.add_mod_mod]

/-- Place up to one same-residue pair in each layer of a cyclic 3m-board
having at most one occupied site. -/
theorem place (R : I→Finset (Fin (m*3))) (s : Finset I) (O : Finset (Fin (m*3)))
    (occ : O.card ≤ 2*r) (room : r+s.card ≤ m) (size : ∀i∈s,(R i).card ≤ 2)
    (mono : ∀i∈s,∃q:Fin m,∀x∈R i,residue m 3 x=q) :
    ∃h:I→Fin (m*3),(∀i∈s,Disjoint O (shift (R i) (h i))) ∧
      ∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  let light := univ.filter (fun a:Fin m=> counts m 3 O a ≤ 1)
  have card_light : Fintype.card s ≤ light.card := by
    rw [Fintype.card_coe]
    exact (by omega : s.card ≤ m-r).trans (light_layers O occ)
  obtain ⟨f,range_f⟩ := Function.Embedding.exists_of_card_le_finset (α:=s) (s:=light) card_light
  let t (i : I) : Fin m := if hi:i∈s then f ⟨i,hi⟩ else 0
  have usable (i : I) (hi:i∈s) : counts m 3 O (t i) ≤ 1 := by
    dsimp only [t]
    rw [dif_pos hi]
    exact (mem_filter.mp (range_f ⟨⟨i,hi⟩,rfl⟩)).2
  have ti (i j : I) (hi:i∈s) (hj:j∈s) (ne:i≠j) : t i≠t j := by
    simp only [t,dif_pos hi,dif_pos hj]
    exact fun e=> ne (congrArg Subtype.val (f.injective e))
  have initial (i : I) : ∃q:Fin m, i∈s → ∀x∈R i,residue m 3 x=q := by
    by_cases hi:i∈s
    · obtain ⟨q,hq⟩:=mono i hi
      exact ⟨q,fun _=> hq⟩
    · exact ⟨0,fun hh=>(hi hh).elim⟩
  choose q hq using initial
  let lo (a : Fin m) : Fin (m*3) := ⟨a.val,by have:=a.isLt; omega⟩
  have lo_res (a : Fin m) : residue m 3 (lo a)=a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  let o (i : I) := lo (t i-q i)
  let A (i : I) := shift (R i) (o i)
  have assigned (i : I) (hi:i∈s) (x : Fin (m*3)) (hx:x∈A i) : residue m 3 x=t i := by
    obtain ⟨a,ha,e⟩:=mem_map.mp hx
    change a+o i=x at e
    rw [←e,residue_add,hq i hi a ha,show residue m 3 (o i)=t i-q i from lo_res _]
    abel
  have off (i : I) (hi:i∈s) (b : Fin m) (nb : b≠t i) : counts m 3 (A i) b=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hx,eb⟩:=mem_filter.mp hx
    exact nb (eb.symm.trans (assigned i hi x hx))
  have avail (i : I) (hi:i∈s) : dot m (counts m 3 O) (counts m 3 (A i))<3 := by
    unfold dot
    rw [sum_eq_single (t i)]
    · have cap : counts m 3 (A i) (t i) ≤ 2 := calc
        _ ≤ (A i).card := card_filter_le ..
        _ = (R i).card := card_map _
        _ ≤ 2 := size i hi
      have bound := Nat.mul_le_mul (usable i hi) cap
      omega
    · intro b _ nb
      rw [off i hi b nb,mul_zero]
    · simp
  have zero (i j : I) (hi:i∈s) (hj:j∈s) (ne:i≠j) :
      dot m (counts m 3 (A i)) (counts m 3 (A j))=0 := by
    apply sum_eq_zero
    intro b _
    by_cases eq:b=t i
    · rw [off j hj b (eq ▸ ti i j hi hj ne),mul_zero]
    · rw [off i hi b eq,zero_mul]
  obtain ⟨h,away,apart,_⟩ := weighted_batch m 3 A s O (fun _=>0) (by simp)
    (fun i hi=> by simpa using avail i hi)
    (fun i hi j hj lt=> by simp [zero i j hi hj lt.ne])
  refine ⟨fun i=> o i+h i,?_,?_⟩
  · simpa only [A,ToroidalLinkedPairs.shift_twice] using away
  · simpa only [A,ToroidalLinkedPairs.shift_twice] using apart

end ToroidalPairLoops

namespace ToroidalMixedRepeated
open Finset ToroidalThreeHorizontal ToroidalPrimeFibers
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {m : ℕ} [NeZero m] {I : Type*} [LinearOrder I]
abbrev Site (m : ℕ) := Fin (m*3)

/-- Add all same-residue pairs after a triple and the other pairs have been placed. -/
theorem finish_loops (R : I → Finset (Site m)) (P L : Finset I) (T : Finset (Site m))
    (inc : L⊆P) (size : ∀i∈P,(R i).card ≤ 2) (ts : T.card ≤ 3)
    (room : P.card+2 ≤ m)
    (mono : ∀i∈L,∃a,∀z∈R i,residue m 3 z=a)
    (t : Site m) (h : I → Site m)
    (away : ∀i∈P\L,Disjoint (shift T t) (shift (R i) (h i)))
    (apart : ∀i∈P\L,∀j∈P\L,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))) :
    ∃f : I → Site m, (∀i∈P,Disjoint (shift T t) (shift (R i) (f i))) ∧
      ∀i∈P,∀j∈P,i≠j → Disjoint (shift (R i) (f i)) (shift (R j) (f j)) := by
  classical
  let C:=P\L
  let O:=shift T t ∪ C.biUnion (fun i=> shift (R i) (h i))
  have total : (C.biUnion (fun i=> shift (R i) (h i))).card ≤ 2*C.card := by
    calc
      _ ≤ ∑i∈C,(shift (R i) (h i)).card := card_biUnion_le
      _ ≤ ∑_i∈C,2 := sum_le_sum (fun i hi=> by simpa only [shift,card_map] using size i (mem_sdiff.mp hi).1)
      _ = _ := by simp [Nat.mul_comm]
  have budget : O.card ≤ 2*(C.card+2) := by
    have bound:=card_union_le (shift T t) (C.biUnion (fun i=> shift (R i) (h i)))
    have tr : (shift T t).card=T.card := card_map _
    dsimp only [O]
    omega
  have sum : C.card+L.card=P.card := card_sdiff_add_card_eq_card inc
  obtain ⟨g,safe,separate⟩:=ToroidalPairLoops.place (r:=C.card+2) R L O budget (by omega)
    (fun i hi=> size i (inc hi)) mono
  have upper (i : I) (hi:i∈C) : shift (R i) (h i)⊆O := by
    intro z hz
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hz⟩)
  let f (i : I):=if i∈L then g i else h i
  refine ⟨f,?_,?_⟩
  · intro i hi
    by_cases li:i∈L
    · simpa only [f,if_pos li] using (safe i li).mono_left (subset_union_left (s₂:=C.biUnion (fun j=> shift (R j) (h j))))
    · simpa only [f,if_neg li] using away i (mem_sdiff.mpr ⟨hi,li⟩)
  · intro i hi j hj ne
    by_cases li:i∈L <;> by_cases lj:j∈L
    · simpa [f,li,lj] using separate i li j lj ne
    · simpa [f,li,lj] using ((safe i li).mono_left (upper j (mem_sdiff.mpr ⟨hj,lj⟩))).symm
    · simpa [f,li,lj] using (safe j lj).mono_left (upper i (mem_sdiff.mpr ⟨hi,li⟩))
    · simpa [f,li,lj] using apart i (mem_sdiff.mpr ⟨hi,li⟩) j (mem_sdiff.mpr ⟨hj,lj⟩) ne

end ToroidalMixedRepeated

namespace ToroidalOneTriple
open Finset ToroidalThreeHorizontal ToroidalPrimeFibers
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {m : ℕ} [NeZero m] {I : Type*} [LinearOrder I]

/-- A triple whose residues are distinct can be placed with m-2 arbitrary
pairs, with no restriction on their residues. -/
theorem distinct (R : I→Finset (K m)) (P : Finset I) (T : Finset (K m))
    (size : ∀i∈P,(R i).card=2) (ts : T.card=3) (room : P.card+2≤ m)
    (thin : Set.InjOn (residue m 3) (T:Set (K m))) :
    ∃t:K m,∃h:I→K m,(∀i∈P,Disjoint (shift T t) (shift (R i) (h i)))∧
      ∀i∈P,∀j∈P,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩:=card_eq_three.mp ts
  let π:=residue m 3
  have dab : π a≠π b := fun e=> ab (thin (by simp) (by simp) e)
  have dbc : π b≠π c := fun e=> bc (thin (by simp) (by simp) e)
  have dca : π c≠π a := fun e=> ac (thin (by simp) (by simp) e.symm)
  have choice (i:I) : ∃a b:K m,i∈P→R i={a,b} := by
    by_cases hi:i∈P
    · obtain ⟨x,y,_,e⟩:=card_eq_two.mp (size i hi)
      exact ⟨x,y,fun _=> e⟩
    · exact ⟨0,0,fun h=> False.elim (hi h)⟩
  choose A B rep using choice
  let L:=P.filter (fun i=>π (A i)=π (B i))
  let U:=P\L
  have sub:U⊆P:=sdiff_subset
  have dif (i) (hi:i∈U) : π (A i)≠π (B i) := fun e=>(mem_sdiff.mp hi).2 (mem_filter.mpr ⟨sub hi,e⟩)
  obtain ⟨u,X,Y,orient,xi,yi,clear,noBad⟩:=ToroidalTriplePairOrient.orient U
    (fun i=>π (A i)) (fun i=>π (B i)) (π a) (π b) (π c) dab dbc dca (by have:=card_le_card sub;omega)
  have diffXY (i) (hi:i∈U) : X i≠Y i := by
    rcases orient i hi with ⟨x,y⟩|⟨x,y⟩
    · rw [x,y,ne_eq,add_left_inj];exact dif i hi
    · rw [x,y,ne_eq,add_left_inj];exact Ne.symm (dif i hi)
  have peel:=ToroidalTriplePairPeel.peel U X Y (π a) (π b) (π c) dab dbc dca diffXY xi yi clear noBad
  obtain ⟨t,f,away,apart⟩:=ToroidalOneTriple.lift U A B a b c dab dbc dca dif u X Y orient peel
  have mono (i) (hi:i∈L) : ∃q:Fin m,∀z∈R i,π z=q := by
    obtain ⟨mem,eq⟩:=mem_filter.mp hi
    refine ⟨π (A i),?_⟩
    rw [rep i mem]
    intro z hz
    rcases mem_insert.mp hz with e|e
    · exact e ▸ rfl
    · exact (mem_singleton.mp e) ▸ eq.symm
  refine ⟨t,ToroidalMixedRepeated.finish_loops R P L {a,b,c} (filter_subset ..)
    (fun i hi=>(size i hi).le) (by simpa [ab,ac,bc]) room mono t f ?_ ?_⟩
  · intro i hi
    rw [rep i (sub hi)]
    exact away i hi
  · intro i hi j hj ne
    rw [rep i (sub hi),rep j (sub hj)]
    exact apart i hi j hj ne
end ToroidalOneTriple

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

namespace ToroidalMixedRepeated
open Finset ToroidalThreeHorizontal ToroidalPrimeFibers ToroidalPairDegree ToroidalTripleCycle
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {m : ℕ} [NeZero m] {I : Type*} [DecidableEq I]
/-- Realize an orientation of the two endpoints modulo m by translating the
physical pairs, then separate their positions in each class of three. -/
theorem physical_at (s : Finset I) (A B : I→K m)
    (distinct : ∀i∈s,residue m 3 (A i)≠residue m 3 (B i))
    (x : I→Fin m) (q : Fin m)
    (hub : deg s x (fun i=> x i+(residue m 3 (B i)-residue m 3 (A i))) q ≤ 3)
    (low : ∀r,r≠q→deg s x (fun i=> x i+(residue m 3 (B i)-residue m 3 (A i))) r ≤ 2) :
    ∃o:I → K m, (∀i∈s,∀j∈s,i≠j → Disjoint (shift ({A i,B i}:Finset _) (o i)) (shift ({A j,B j}:Finset _) (o j))) ∧
      ∀i, residue m 3 (A i+o i)=x i ∧ residue m 3 (B i+o i)=x i+(residue m 3 (B i)-residue m 3 (A i)) := by
  classical
  let v := fun i=> ToroidalTripleCycle.repr (x i-residue m 3 (A i))
  let L := fun i=> A i+v i
  let R := fun i=> B i+v i
  have la : (fun i=> residue m 3 (L i))=x := by
    funext i
    change residue m 3 (A i+ToroidalTripleCycle.repr (x i-residue m 3 (A i)))=x i
    rw [ToroidalFourPrime.rotation_residue,res_repr]; abel
  have rb : (fun i=> residue m 3 (R i))=(fun i=> x i+(residue m 3 (B i)-residue m 3 (A i))) := by
    funext i
    change residue m 3 (B i+ToroidalTripleCycle.repr (x i-residue m 3 (A i)))=_
    rw [ToroidalFourPrime.rotation_residue,res_repr]; abel
  have thin (i) (hi:i∈s) : residue m 3 (L i)≠residue m 3 (R i) := by
    change residue m 3 (A i+v i)≠residue m 3 (B i+v i)
    rw [ToroidalFourPrime.rotation_residue,ToroidalFourPrime.rotation_residue,ne_eq,add_left_inj]
    exact distinct i hi
  obtain ⟨k,ok⟩:=ToroidalPairKernel.pack s L R q thin (by rwa [la,rb]) (by rwa [la,rb])
  let shiftBy := fun i=> v i+lift m 3 (k i)
  refine ⟨shiftBy,?_,?_⟩
  swap
  · intro i
    have ar:=congrFun la i
    have br:=congrFun rb i
    constructor
    · change residue m 3 (A i+(v i+lift m 3 (k i)))=x i
      rw [←add_assoc,(lift_coords m 3 ..).1]; exact ar
    · change residue m 3 (B i+(v i+lift m 3 (k i)))=_
      rw [←add_assoc,(lift_coords m 3 ..).1]; exact br
  intro i hi j hj ne
  apply disjoint_left.mpr
  intro z hz hz'
  obtain ⟨u,hu,eu⟩:=mem_map.mp hz
  obtain ⟨w,hw,ew⟩:=mem_map.mp hz'
  change u+shiftBy i=z at eu
  change w+shiftBy j=z at ew
  have fl (i:I) (y:K m) (hy:y∈({A i,B i}:Finset _)) : y+v i∈({L i,R i}:Finset _) := by
    rcases mem_insert.mp hy with e|e
    · exact mem_insert.mpr (Or.inl (congrArg (·+v i) e))
    · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (congrArg (·+v i) (mem_singleton.mp e))))
  have eq : (u+v i)+lift m 3 (k i)=(w+v j)+lift m 3 (k j) := by simpa [shiftBy,add_assoc] using eu.trans ew.symm
  have same:=congrArg (residue m 3) eq
  have fields:=congrArg (field m 3) eq
  rw [(lift_coords m 3 ..).1,(lift_coords m 3 ..).1] at same
  rw [(lift_coords m 3 ..).2,(lift_coords m 3 ..).2] at fields
  exact ok i hi j hj ne _ (fl i u hu) _ (fl j w hw) same fields

end ToroidalMixedRepeated

namespace ToroidalMixedRepeated
open Finset ToroidalThreeHorizontal ToroidalPrimeFibers ToroidalPairDegree ToroidalTripleCycle
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {m : ℕ} [NeZero m] {I : Type*} [DecidableEq I]

private theorem fiber_one {V : Type*} [DecidableEq V] (s : Finset I) (f : I → V)
    (one : Set.InjOn f (s : Set I)) (r : V) :
    (s.filter (fun i=> f i=r)).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨sa,ea⟩:=mem_filter.mp ha
  obtain ⟨sb,eb⟩:=mem_filter.mp hb
  exact one sa sb (ea.trans eb.symm)

private theorem layer_image_le (s : Finset I) (A : I → K m)
    (one : Set.InjOn (fun i=> residue m 3 (A i)) (s : Set I)) (r : Fin m) :
    (layer m 3 (s.image A) r).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨⟨i,hi,rfl⟩,eq⟩ := (show (∃i∈s,A i=a) ∧ residue m 3 a=r from
    ⟨mem_image.mp (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩)
  obtain ⟨⟨j,hj,rfl⟩,eq'⟩ := (show (∃j∈s,A j=b) ∧ residue m 3 b=r from
    ⟨mem_image.mp (mem_filter.mp hb).1,(mem_filter.mp hb).2⟩)
  exact congrArg A (one hi hj (eq.trans eq'.symm))

/-- Pack quotient-crossing pairs away from a triple in which the first two
marks share a quotient class. The third mark may lie in any class. -/
theorem nonloops (s : Finset I) (A B : I → K m) (u v w : K m)
    (repEq : residue m 3 u=residue m 3 v)
    (different : ∀i∈s,residue m 3 (A i)≠residue m 3 (B i))
    (room : s.card+2 ≤ m) :
    ∃t : K m, ∃h : I → K m,
      (∀i∈s,Disjoint (shift ({u,v,w}:Finset _) t) (shift ({A i,B i}:Finset _) (h i))) ∧
      ∀i∈s,∀j∈s,i≠j → Disjoint (shift ({A i,B i}:Finset _) (h i)) (shift ({A j,B j}:Finset _) (h j)) := by
  classical
  let r:=residue m 3 u
  let d (i : I):=residue m 3 (B i)-residue m 3 (A i)
  obtain ⟨x,xi,yi,free⟩:=ToroidalCrossLayer.avoid_two s d r r (by rw [Fintype.card_fin];omega)
  have low (p : Fin m) : deg s x (fun i=> x i+d i) p ≤ 2 := by
    unfold deg
    rw [filter_or]
    exact (card_union_le ..).trans ((Nat.add_le_add (fiber_one s x xi p) (fiber_one s _ yi p)).trans (by decide))
  obtain ⟨h,apart,coords⟩:=physical_at s A B different x r ((low r).trans (by decide)) (fun j _=> low j)
  let a (i : I):=A i+h i
  let b (i : I):=B i+h i
  let O:=s.image a ∪ s.image b
  have atA (i : I) : residue m 3 (a i)=x i := (coords i).1
  have atB (i : I) : residue m 3 (b i)=x i+d i := (coords i).2
  have zero (z : K m) (hz : z∈O) : residue m 3 z≠r := by
    rcases mem_union.mp hz with za|zb
    · obtain ⟨i,hi,rfl⟩:=mem_image.mp za
      simpa only [atA] using (free i hi).1
    · obtain ⟨i,hi,rfl⟩:=mem_image.mp zb
      simpa only [atB] using (free i hi).2
  let p:=residue m 3 w
  have oneA : (layer m 3 (s.image a) p).card ≤ 1 := by
    apply layer_image_le
    simpa only [atA] using xi
  have oneB : (layer m 3 (s.image b) p).card ≤ 1 := by
    apply layer_image_le
    simpa only [atB] using yi
  have two : (layer m 3 O p).card ≤ 2 := by
    change ((s.image a ∪ s.image b).filter _).card ≤ 2
    rw [filter_union]
    exact (card_union_le ..).trans (Nat.add_le_add oneA oneB)
  let bad := (layer m 3 O p).image (fun z=> field m 3 z-field m 3 w)
  have small : bad.card < (univ : Finset (ZMod 3)).card := by
    rw [card_univ,ZMod.card]
    exact card_image_le.trans_lt (lt_of_le_of_lt two (by decide))
  obtain ⟨k,_,good⟩:=exists_mem_notMem_of_card_lt_card small
  have triple : Disjoint (shift ({u,v,w}:Finset _) (lift m 3 k)) O := by
    apply disjoint_left.mpr
    intro z hz inO
    obtain ⟨z',isin,eq⟩:=mem_map.mp hz
    change z'+lift m 3 k=z at eq
    subst z
    have avoid := zero _ inO
    rw [(lift_coords m 3 ..).1] at avoid
    rcases mem_insert.mp isin with eq|isin'
    · exact avoid (eq ▸ rfl)
    rcases mem_insert.mp isin' with eq|isin''
    · exact avoid (eq ▸ repEq.symm)
    have eq:=mem_singleton.mp isin''
    subst z'
    apply good
    have isw : w+lift m 3 k∈layer m 3 O p :=
      mem_filter.mpr ⟨inO,(lift_coords m 3 ..).1⟩
    apply mem_image.mpr ⟨_,isw,?_⟩
    rw [(lift_coords m 3 ..).2]
    abel
  refine ⟨lift m 3 k,h,fun i hi=> triple.mono_right ?_,apart⟩
  intro z hz
  obtain ⟨y,hy,eq⟩:=mem_map.mp hz
  change y+h i=z at eq
  subst z
  rcases mem_insert.mp hy with e|e
  · subst y; exact mem_union_left _ (mem_image_of_mem a hi)
  · have e':=mem_singleton.mp e
    subst y; exact mem_union_right _ (mem_image_of_mem b hi)

end ToroidalMixedRepeated

namespace ToroidalMixedRepeated
open Finset ToroidalThreeHorizontal ToroidalPrimeFibers
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {m : ℕ} [NeZero m] {I : Type*} [LinearOrder I]

/-- On a cycle of side 3m, place a triple and at most m−2 arbitrary pairs
if two of the triple's sites have the same residue modulo m. -/
theorem pack (R : I → Finset (Site m)) (P : Finset I) (T : Finset (Site m))
    (pairs : ∀i∈P,(R i).card=2) (size : T.card=3) (room : P.card+2 ≤ m)
    (twice : ∃u∈T,∃v∈T,u≠v ∧ residue m 3 u=residue m 3 v) :
    ∃t : Site m, ∃h : I → Site m, (∀i∈P,Disjoint (shift T t) (shift (R i) (h i))) ∧
      ∀i∈P,∀j∈P,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  obtain ⟨u,hu,v,hv,uv,res⟩:=twice
  have vrem : v∈T.erase u := mem_erase.mpr ⟨uv.symm,hv⟩
  have one : ((T.erase u).erase v).card=1 := by
    rw [card_erase_of_mem vrem,card_erase_of_mem hu,size]
  obtain ⟨w,rem⟩:=card_eq_one.mp one
  have Tshape : T={u,v,w} := calc
    T = insert u (T.erase u) := (insert_erase hu).symm
    _ = insert u (insert v ((T.erase u).erase v)) := congrArg (insert u) (insert_erase vrem).symm
    _ = _ := by rw [rem]
  have defn (i : I) : ∃a b : Site m, i∈P → R i={a,b} := by
    by_cases h:i∈P
    · obtain ⟨a,b,_,e⟩ := card_eq_two.mp (pairs i h)
      exact ⟨a,b,fun _=> e⟩
    · exact ⟨0,0,fun c=>(h c).elim⟩
  choose A B shapes using defn
  let L:=P.filter (fun i=> residue m 3 (A i)=residue m 3 (B i))
  have inc : L⊆P := filter_subset .. 
  have mono (i : I) (hi:i∈L) : ∃r,∀x∈R i,residue m 3 x=r := by
    obtain ⟨hp,e⟩:=mem_filter.mp hi
    refine ⟨residue m 3 (A i),?_⟩
    intro x hx
    rw [shapes i hp] at hx
    rcases mem_insert.mp hx with xA|xB
    · exact congrArg (residue m 3) xA
    · exact (congrArg (residue m 3) (mem_singleton.mp xB)).trans e.symm
  let N:=P\L
  have sub : N⊆P := sdiff_subset
  have diff (i : I) (hi:i∈N) : residue m 3 (A i)≠residue m 3 (B i) :=
    fun e=>(mem_sdiff.mp hi).2 (mem_filter.mpr ⟨sub hi,e⟩)
  have nroom := Nat.add_le_add_right (card_le_card sub) 2
  obtain ⟨t,h,clear,sep⟩:=nonloops N A B u v w res diff (nroom.trans room)
  have away (i : I) (hi:i∈N) : Disjoint (shift T t) (shift (R i) (h i)) := by
    simpa only [Tshape,shapes i (sub hi)] using clear i hi
  have apart (i : I) (hi:i∈N) (j : I) (hj:j∈N) (ne:i≠j) :
      Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
    simpa only [shapes i (sub hi),shapes j (sub hj)] using sep i hi j hj ne
  exact ⟨t,finish_loops R P L T inc (fun i hi=>(pairs i hi).le) size.le room mono t h away apart⟩

end ToroidalMixedRepeated

namespace ToroidalOneTriple
open Finset ToroidalThreeHorizontal ToroidalPrimeFibers
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
/-- Place an arbitrary three-point set and at most m-2 arbitrary two-point
sets on the cycle of length 3m. -/
theorem one {m : ℕ} [NeZero m] {I : Type*} [LinearOrder I]
    (R : I→Finset (K m)) (P : Finset I) (T : Finset (K m))
    (sizes : ∀i∈P,(R i).card=2) (triple : T.card=3) (room : P.card+2≤ m) :
    ∃t:K m,∃h:I→K m,(∀i∈P,Disjoint (shift T t) (shift (R i) (h i)))∧
      ∀i∈P,∀j∈P,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  by_cases thin : Set.InjOn (residue m 3) (T:Set (K m))
  · exact distinct R P T sizes triple room thin
  · have twice : ∃u∈T,∃v∈T,u≠v ∧ residue m 3 u=residue m 3 v := by
      by_contra! all
      apply thin
      intro x hx y hy eq
      by_contra ne
      exact all x hx y hy ne eq
    exact ToroidalMixedRepeated.pack R P T sizes triple room twice
end ToroidalOneTriple

namespace ToroidalPairDegree
open Finset

private theorem fiber_one {I V : Type*} [DecidableEq V]
    (s : Finset I) (x : I → V) (one : Set.InjOn x (s : Set I)) (r : V) :
    (s.filter (fun i=> x i=r)).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨sa,ea⟩:=mem_filter.mp ha
  obtain ⟨sb,eb⟩:=mem_filter.mp hb
  exact one sa sb (ea.trans eb.symm)

private theorem deg_bound {I V : Type*} [DecidableEq I] [DecidableEq V]
    (s : Finset I) (x y : I → V) (r : V) :
    deg s x y r ≤ (s.filter (fun i=> x i=r)).card+(s.filter (fun i=> y i=r)).card := by
  apply le_trans (card_le_card (t:=(s.filter (fun i=> x i=r)) ∪ (s.filter (fun i=> y i=r))) ?_) (card_union_le _ _)
  intro j hj
  obtain ⟨js,lo|hi⟩:=mem_filter.mp hj
  · exact mem_union_left _ (mem_filter.mpr ⟨js,lo⟩)
  · exact mem_union_right _ (mem_filter.mpr ⟨js,hi⟩)

/-- Place at most m prescribed differences on the quotient cycle of size m.
All vertices have degree at most two, apart from a single possible degree-three
vertex. A loop contributes one to its vertex degree. -/
theorem orient {m : ℕ} [NeZero m] {I : Type*} [DecidableEq I]
    (s : Finset I) (d : I → Fin m) (size : s.card ≤ m) :
    ∃x : I → Fin m, ∃q : Fin m, deg s x (fun i=> x i+d i) q ≤ 3 ∧
      ∀r,r≠q → deg s x (fun i=> x i+d i) r ≤ 2 := by
  classical
  rcases s.eq_empty_or_nonempty with rfl|⟨i,hi⟩
  · exact ⟨fun _=>0,0,by simp [deg],by simp [deg]⟩
  let t:=s.erase i
  have lt : t.card < m := lt_of_lt_of_le (card_lt_card (erase_ssubset hi)) size
  obtain ⟨x,xi,yi⟩ := ToroidalCrossLayer.prescribed t d (by simpa using lt)
  have room : (t.image x).card < (univ : Finset (Fin m)).card := by
    simpa only [card_univ,Fintype.card_fin] using card_image_le.trans_lt lt
  obtain ⟨v,_,free⟩:=exists_mem_notMem_of_card_lt_card room
  let X:=Function.update x i v
  let Y (j : I) := X j+d j
  let q:=Y i
  have unchanged (j : I) (away:j≠i) : X j=x j := Function.update_of_ne away ..
  have apart (j : I) (hs:j∈s) (away:j≠i) : X j≠v := by
    rw [unchanged j away]
    exact fun e=> free (e ▸ mem_image_of_mem x (mem_erase.mpr ⟨away,hs⟩))
  have xi' : Set.InjOn X (s : Set I) := by
    intro a sa b sb eq
    by_cases ea:a=i  <;> by_cases eb:b=i
    · exact ea.trans eb.symm
    · subst a; exact (apart b sb eb (by simpa [X] using eq.symm)).elim
    · subst b; exact (apart a sa ea (by simpa [X] using eq)).elim
    · exact xi (mem_erase.mpr ⟨ea,sa⟩) (mem_erase.mpr ⟨eb,sb⟩)
        (by simpa only [unchanged a ea,unchanged b eb] using eq)
  let F (r : Fin m) := t.filter (fun j=> x j+d j=r)
  have one (r : Fin m) : (F r).card ≤ 1 := fiber_one t (fun j=> x j+d j) yi r
  have old {j : I} {r : Fin m} (hj : j∈s.filter (fun j=> Y j=r)) (ne:j≠i) : j∈F r := by
    obtain ⟨hs,eq⟩:=mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨ne,hs⟩,by simpa only [Y,unchanged j ne] using eq⟩
  refine ⟨X,q,?_,?_⟩
  · have sub : s.filter (fun j=> Y j=q) ⊆ insert i (F q) := by
      intro j hj
      by_cases eq:j=i
      · exact mem_insert.mpr (Or.inl eq)
      · exact mem_insert_of_mem (old hj eq)
    have head := (card_le_card sub).trans (card_insert_le _ _)
    have f := one q
    have tail := fiber_one s X xi' q
    have both := deg_bound s X Y q
    change deg s X Y q ≤ 3
    omega
  · intro r notHub
    have sub : s.filter (fun j=> Y j=r) ⊆ F r := by
      intro j hj
      apply old hj
      intro eq
      subst j
      exact notHub (mem_filter.mp hj).2.symm
    have head := (card_le_card sub).trans (one r)
    have tail := fiber_one s X xi' r
    exact (deg_bound s X Y r).trans (by omega)

end ToroidalPairDegree

namespace ToroidalTripleCycle
open Finset ToroidalThreeHorizontal ToroidalPrimeFibers
private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
variable {m : ℕ} [NeZero m] {I : Type*} [LinearOrder I]

/-- On a cycle of length 3m, any family of at most m two-point sets admits
pairwise disjoint translates. Repeated shapes are allowed. -/
theorem pairs (R : I→Finset (K m)) (s : Finset I) (small : s.card≤ m)
    (size : ∀i∈s,(R i).card=2) : ToroidalLinkedPairs.joint R s := by
  classical
  have choosePair (i:I) : ∃a b : K m, i∈s → R i={a,b} := by
    by_cases mem:i∈s
    · obtain ⟨a,b,_,rep⟩:=card_eq_two.mp (size i mem)
      exact ⟨a,b,fun _=> rep⟩
    · exact ⟨0,0,fun h=> False.elim (mem h)⟩
  choose A B rep using choosePair
  let a := fun i=> residue m 3 (A i)
  let b := fun i=> residue m 3 (B i)
  let u:=s.filter (fun i=> a i≠b i)
  let loops:=s \ u
  have sub:u⊆s:=filter_subset .. 
  have usmall:= (card_le_card sub).trans small
  obtain ⟨x,q,hub,low⟩:=ToroidalPairDegree.orient u (fun i=> b i-a i) usmall
  obtain ⟨v,away⟩:=physical u A B (fun i hi=>(mem_filter.mp hi).2) x q hub low
  let old:=u.biUnion (fun i=> shift (R i) (v i))
  have each (i) (hi:i∈u) : shift (R i) (v i)⊆old := fun _ hy=> mem_biUnion.mpr ⟨i,hi,hy⟩
  have occ : old.card ≤ 2*u.card := calc
    _ ≤ ∑i∈u,(shift (R i) (v i)).card := card_biUnion_le
    _ = _ := by simp [shift,Finset.sum_congr rfl (fun j hj=> size j (sub hj)),Nat.mul_comm]
  have sum : u.card+loops.card≤ m := by
    rw [Nat.add_comm,show loops.card+u.card=s.card from card_sdiff_add_card_eq_card sub];exact small
  have mono (i) (hi:i∈loops) : ∃q:Fin m,∀z∈R i,residue m 3 z=q := by
    obtain ⟨mem,notin⟩:=mem_sdiff.mp hi
    have eq : a i=b i := by
      by_contra no
      exact notin (mem_filter.mpr ⟨mem,no⟩)
    refine ⟨a i,?_⟩
    rw [rep i mem]
    intro z hz
    rcases mem_insert.mp hz with e|e
    · exact e ▸ rfl
    · exact (mem_singleton.mp e) ▸ eq.symm
  obtain ⟨h,avoid,apart⟩:=ToroidalPairLoops.place R loops old occ sum
    (fun i hi=>(size i (mem_sdiff.mp hi).1).le) mono
  refine ⟨fun i=> if i∈u then v i else h i,?_⟩
  intro i hi j hj ne
  by_cases ii:i∈u <;> by_cases jj:j∈u
  · simpa [ii,jj,rep i hi,rep j hj] using away i ii j jj ne
  · simpa [ii,jj] using (avoid j (mem_sdiff.mpr ⟨hj,jj⟩)).mono_left (each i ii)
  · simpa [ii,jj] using ((avoid i (mem_sdiff.mpr ⟨hi,ii⟩)).mono_left (each j jj)).symm
  · simpa [ii,jj] using apart i (mem_sdiff.mpr ⟨hi,ii⟩) j (mem_sdiff.mpr ⟨hj,jj⟩) ne

end ToroidalTripleCycle

namespace Toroidal54Mono
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal
abbrev F := Fin 18
variable {I : Type*} [LinearOrder I]

def Fits (k b : ℕ) : Prop :=
  (k ≤ 7 ∧ b ≤ 1) ∨ (k ≤ 6 ∧ b ≤ 1) ∨ (k ≤ 5 ∧ b ≤ 2) ∨ (k ≤ 4 ∧ b ≤ 3) ∨ 2*(b+2*(k-1))<18

def Seven (I : Type*) [LinearOrder I] : Prop :=
  ∀(s:Finset I) (R:I→Finset F),s.card ≤ 7 → (∀i∈s,(R i).card=2) →
  (∀i∈s,∀a∈R i,∀b∈R i,a≠b → (a-b).val≠6 ∧ (a-b).val≠12) → joint R s

def Free (R:I→Finset F) (s:Finset I) (O:Finset F) : Prop :=
  ∃h:I→F,(∀i∈s,Disjoint O (shift (R i) (h i))) ∧
  ∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))

private theorem mass (R:I→Finset F) (s:Finset I) (h:I→F) (pair:∀i∈s,(R i).card=2) :
    (s.biUnion (fun i=> shift (R i) (h i))).card ≤ 2*s.card := calc
  _ ≤ ∑i∈s,(shift (R i) (h i)).card := card_biUnion_le
  _ = ∑_i∈s,2 := sum_congr rfl (fun i hi=>(card_map _).trans (pair i hi))
  _ = _ := by simp [Nat.mul_comm]

private theorem translate_apart {A B:Finset F} (z:F) (ok:Disjoint A B) :
    Disjoint (shift A z) (shift B z) := (disjoint_map _).mpr ok

private theorem undo (R:I→Finset F) (s:Finset I) (O:Finset F) (t:F) (h:I→F)
    (away:∀i∈s,Disjoint (shift O t) (shift (R i) (h i)))
    (apart:∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))) : Free R s O := by
  refine ⟨fun i=> h i+ -t,?_,?_⟩
  · intro i hi
    have := translate_apart (-t) (away i hi)
    rw [shift_twice,add_neg_cancel,shift_twice] at this
    have zero : shift O 0=O := by
      ext z
      constructor
      · intro hz
        obtain ⟨a,ha,eq⟩:=mem_map.mp hz
        change a+0=z at eq
        rw [add_zero] at eq
        exact eq ▸ ha
      · intro hz
        exact mem_map.mpr ⟨z,hz,show z+0=z from add_zero z⟩
    rwa [zero] at this
  · intro i hi j hj ne
    simpa only [shift_twice] using translate_apart (-t) (apart i hi j hj ne)

private theorem one_blocker (R:I→Finset F) (s:Finset I) (O:Finset F) (k:s.card ≤ 7)
    (b:O.card ≤ 1) (pairs:∀i∈s,(R i).card=2) (packed:joint R s) : Free R s O := by
  obtain ⟨h,apart⟩:=packed
  let U:=s.biUnion (fun i=> shift (R i) (h i))
  have bound: (ToroidalSide35Difference.diff O U).card<18 := calc
    _ ≤ O.card*U.card := diff_le _ _
    _ ≤ 1*(2*s.card) := Nat.mul_le_mul b (mass R s h pairs)
    _ < _ := by omega
  obtain ⟨t,free⟩:=any_shift O U (by simpa using bound)
  refine ⟨fun i=> h i+t,?_,?_⟩
  · intro i hi
    rw [←shift_twice]
    exact free.mono_right (Finset.map_subset_map.mpr (subset_biUnion_of_mem (fun j=> shift (R j) (h j)) hi))
  · intro i hi j hj ne
    simpa only [shift_twice] using translate_apart t (apart i hi j hj ne)

private theorem greedy (R:I→Finset F) (s:Finset I) (O:Finset F)
    (bound:2*(O.card+2*(s.card-1))<18) (pairs:∀i∈s,(R i).card=2) : Free R s O := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _=>0,by simp,by simp⟩
  | @insert i s fresh ih =>
    rw [card_insert_of_notMem fresh] at bound
    have ps (j) (hj:j∈s):=(pairs j (mem_insert_of_mem hj))
    obtain ⟨h,away,apart⟩:=ih (by omega) ps
    let U:=s.biUnion (fun j=> shift (R j) (h j))
    have size: (O∪U).card ≤ O.card+2*s.card := (card_union_le ..).trans (Nat.add_le_add_left (mass R s h ps) _)
    have diff := diff_le (O∪U) (R i)
    rw [pairs i (mem_insert_self ..),Nat.mul_comm] at diff
    obtain ⟨t,free⟩:=any_shift (O∪U) (R i) (by rw [Fintype.card_fin];omega)
    let g:=Function.update h i t
    have keep j (hj:j∈s):shift (R j) (h j)⊆O∪U := (subset_biUnion_of_mem (fun j=> shift (R j) (h j)) hj).trans (subset_union_right (s₁:=O))
    refine ⟨g,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|mem
      · simpa [g] using free.mono_left (show O⊆O∪U from subset_union_left)
      · have ne:j≠i:=fun e=> fresh (e ▸ mem)
        simpa [g,ne] using away j mem
    · intro j hj l hl ne
      rcases mem_insert.mp hj with rfl|jm <;> rcases mem_insert.mp hl with rfl|lm
      · exact (ne rfl).elim
      · simpa [g,ne.symm] using (free.mono_left (keep l lm)).symm
      · simpa [g,ne] using free.mono_left (keep j jm)
      · have ji:j≠i:=fun e=> fresh (e ▸ jm)
        have li:l≠i:=fun e=> fresh (e ▸ lm)
        simpa [g,ji,li] using apart j jm l lm ne

theorem blocked (seven:Seven I) (R:I→Finset F) (s:Finset I) (O:Finset F)
    (pairs:∀i∈s,(R i).card=2) (fits:Fits s.card O.card)
    (good:6 < s.card → ∀i∈s,∀a∈R i,∀b∈R i,a≠b → (a-b).val≠6 ∧ (a-b).val≠12) : Free R s O := by
  classical
  rcases fits with ⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|⟨k,b⟩|room
  · apply one_blocker R s O k b pairs
    by_cases le:s.card ≤ 6
    · exact ToroidalTripleCycle.pairs (m:=6) R s le pairs
    · exact seven s R k pairs (good (by omega))
  · exact one_blocker R s O (by omega) b pairs (ToroidalTripleCycle.pairs (m:=6) R s k pairs)
  · obtain ⟨D,sub,_,sz⟩:=exists_subsuperset_card_eq (subset_univ O) b (by decide : 2≤(univ:Finset F).card)
    letI : LinearOrder (Option I) := inferInstanceAs (LinearOrder (WithBot I))
    let Q : Option I→Finset F:=fun i=> i.elim D R
    have pair : ∀i∈s.insertNone,(Q i).card=2 := by
      rintro (_|i) hi
      · exact sz
      · exact pairs i (some_mem_insertNone.mp hi)
    obtain ⟨h,all⟩:=ToroidalTripleCycle.pairs (m:=6) Q s.insertNone (by rw [card_insertNone];omega) pair
    apply undo R s O (h none) (fun i=> h (some i))
    · intro i hi
      exact (all none none_mem_insertNone (some i) (some_mem_insertNone.mpr hi) (by simp)).mono_left (Finset.map_subset_map.mpr sub)
    · intro i hi j hj ne
      exact all _ (some_mem_insertNone.mpr hi) _ (some_mem_insertNone.mpr hj) (fun e=> ne (Option.some.inj e))
  · obtain ⟨D,sub,_,sz⟩:=exists_subsuperset_card_eq (subset_univ O) b (by decide : 3≤(univ:Finset F).card)
    obtain ⟨t,h,away,apart⟩:=ToroidalOneTriple.one (m:=6) R s D pairs sz (by omega)
    exact undo R s O t h (fun i hi=>(away i hi).mono_left (Finset.map_subset_map.mpr sub)) apart
  · exact greedy R s O room pairs

end Toroidal54Mono

namespace Toroidal54Mono
open Finset ToroidalThreeHorizontal ToroidalSide54Lane
variable {I:Type*} [LinearOrder I]

private theorem same_lane_gap : ∀x y:K,lane x=lane y → x.val%18≠y.val%18 →
    (site x-site y).val≠6 ∧ (site x-site y).val≠12 := by decide +kernel

/-- Move within a quotient layer and then change the target residue.
The digit correction is independent of the within-layer position. -/
private theorem physical_shift (b r:L) (x u:F) :
    make b x+(make r u-make b 0)=make r (x+u) := by
  have bx : make b x=make b 0+spin x := by simpa only [zero_add] using (make_spin b 0 x).symm
  have ru : make r u=make r 0+spin u := by simpa only [zero_add] using (make_spin r 0 u).symm
  rw [bx,ru,←make_spin r x u]
  rw [show make r x=make r 0+spin x by simpa only [zero_add] using (make_spin r 0 x).symm]
  abel

/-- Place same-layer pairs in any chosen layer of the 54-cycle.
Each pair may begin in a different layer. -/
theorem batch (seven:Seven I) (R:I→Finset K) (s:Finset I) (O:Finset K) (r:L)
    (sizes:∀i∈s,(R i).card=2) (mono:∀i∈s,∃b:L,∀x∈R i,lane x=b)
    (fits:Fits s.card (slice O r).card)
    (good:6 < s.card → ∀i∈s,Set.InjOn (fun x:K=> x.val%18) (R i:Set K)) :
    ∃h:I→K,(∀i∈s,Disjoint O (shift (R i) (h i))) ∧
      (∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      ∀i∈s,∀z∈shift (R i) (h i),lane z=r := by
  classical
  have src(i:I):∃b:L,i∈s → ∀x∈R i,lane x=b := by
    by_cases hi:i∈s
    · obtain ⟨b,all⟩:=mono i hi
      exact ⟨b,fun _=> all⟩
    · exact ⟨0,fun mem=>(hi mem).elim⟩
  choose b atB using src
  let E(i:I):=(R i).image site
  have card (i:I) (hi:i∈s) : (E i).card=2 := by
    apply Eq.trans (card_image_of_injOn _) (sizes i hi)
    intro x hx y hy eq
    exact same ((atB i hi x hx).trans (atB i hi y hy).symm) eq
  have dist (big:6 < s.card) (i:I) (hi:i∈s) (x:F) (hx:x∈E i) (y:F) (hy:y∈E i) (ne:x≠y) :
      (x-y).val≠6 ∧ (x-y).val≠12 := by
    obtain ⟨a,ha,rfl⟩:=mem_image.mp hx
    obtain ⟨b',hb,rfl⟩:=mem_image.mp hy
    apply same_lane_gap a b' ((atB i hi a ha).trans (atB i hi b' hb).symm)
    exact fun eq=> ne (congrArg site (good big i hi ha hb eq))
  obtain ⟨u,avoid,apart⟩:=blocked seven E s (slice O r) card fits dist
  let h (i:I):=make r (u i)-make (b i) 0
  have pos (i:I) (hi:i∈s) (z:K) (hz:z∈shift (R i) (h i)) :
      lane z=r ∧ site z∈shift (E i) (u i) := by
    obtain ⟨x,hx,ex⟩:=mem_map.mp hz
    change x+h i=z at ex
    have digit : make (b i) (site x)=x := by rw [←atB i hi x hx,make_lane_site]
    have point : z=make r (site x+u i) := by
      rw [←ex,←physical_shift (b i) r (site x) (u i),digit]
    rw [point,lane_make,site_make]
    exact ⟨rfl,mem_map.mpr ⟨site x,mem_image_of_mem site hx,rfl⟩⟩
  refine ⟨h,?_,?_,fun i hi z hz=>(pos i hi z hz).1⟩
  · intro i hi
    apply disjoint_left.mpr
    intro z old hz
    obtain ⟨rz,inside⟩:=pos i hi z hz
    exact disjoint_left.mp (avoid i hi) (rz ▸ member_slice old) inside
  · intro i hi j hj ne
    exact disjoint_left.mpr (fun z a b'=> disjoint_left.mp (apart i hi j hj ne)
      (pos i hi z a).2 (pos j hj z b').2)
end Toroidal54Mono

namespace ToroidalSide54Lane
open Finset
def pair (d:F) : Finset K := {make 0 0,make 1 d}

theorem cross_of_mod (A:Finset K) (h:Set.InjOn (fun x:K=> x.val%3) (A:Set K)) :
    Set.InjOn lane (A:Set K) := by
  intro x hx y hy eq
  exact h hx hy (congrArg Fin.val eq)

theorem make_inj (r s:L) (a b:F) : make r a=make s b ↔ r=s ∧ a=b := by
  constructor
  · intro h
    exact ⟨by simpa only [lane_make] using congrArg lane h,
      by simpa only [site_make] using congrArg site h⟩
  · rintro ⟨rfl,rfl⟩;rfl

private theorem plus_one_way : ∀x y:K,lane x≠lane y → lane (y-x)=1 ∨ lane (x-y)=1 := by
  decide +kernel

private theorem directed (x y:K) (h:lane (y-x)=1) :
    ({x,y}:Finset K)=(pair (site (y-x))).map (Equiv.addRight x).toEmbedding := by
  have dif : make 1 (site (y-x))=y-x := by rw [←h,make_lane_site]
  have zero : make 0 0=0 := by decide
  simp [pair,zero,dif,sub_add_cancel,Equiv.coe_addRight]

theorem cross_pair (A:Finset K) (card:A.card=2) (cross:Set.InjOn lane (A:Set K)) :
    ∃(d:F)(v:K),A=(pair d).map (Equiv.addRight v).toEmbedding := by
  classical
  obtain ⟨x,y,ne,rfl⟩:=card_eq_two.mp card
  have split:lane x≠lane y := fun e=> ne (cross (by simp) (by simp) e)
  rcases plus_one_way x y split with h|h
  · exact ⟨_,_,directed x y h⟩
  · exact ⟨_,_,(Finset.pair_comm x y).trans (directed y x h)⟩
end ToroidalSide54Lane

namespace Toroidal54Cross
open Finset ToroidalSide54Lane ToroidalThreeHorizontal
variable {I:Type*} [DecidableEq I]

def Fits (n a b:ℕ) : Prop := n=0 ∨ (a=0 ∧ n+b<18) ∨ (b=0 ∧ n+a<18) ∨
  (a ≤ 1 ∧ b ≤ 1 ∧ n ≤ 16) ∨ a+b+2*(n-1)<18

private def Good (s:Finset I) (d:I→F) (A B:Finset F) (x:I→F) : Prop :=
  Set.InjOn x (s:Set I) ∧ Set.InjOn (fun i=> x i+d i) (s:Set I) ∧
    ∀i∈s,x i∉A ∧ x i+d i∉B

private theorem greedy (s:Finset I) (d:I→F) (A B:Finset F)
    (room:A.card+B.card+2*(s.card-1)<18) : ∃x:I→F,Good s d A B x := by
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

private theorem choose (s:Finset I) (d:I→F) (A B:Finset F) (room:Fits s.card A.card B.card) :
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

def carry (r:L) : F := if r=2 then 1 else 0

private theorem model : ∀(r:L)(x d:F), make 1 d+make r x=make (r+1) (x+(d+carry r)) := by
  decide +kernel
private theorem zero_make : make 0 0=0 := rfl
private theorem next_ne : ∀r:L,r≠r+1 := by decide +kernel

/-- Move every two-class pair to lanes r and r+1, avoiding the old sites
and occupying exactly one site per row in each selected lane. -/
theorem batch (R:I→Finset K) (s:Finset I) (O:Finset K) (r:L) (sizes:∀i∈s,(R i).card=2)
    (cross:∀i∈s,Set.InjOn lane (R i:Set K)) (fits:Fits s.card (slice O r).card (slice O (r+1)).card) :
    ∃h:I→K,(∀i∈s,Disjoint O (shift (R i) (h i)))∧
      (∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j)))∧
      ∀i∈s,∃a b:F,shift (R i) (h i)={make r a,make (r+1) b} := by
  classical
  have form (i:I) : ∃(d:F)(v:K),i∈s→R i=shift (pair d) v := by
    by_cases mem:i∈s
    · obtain ⟨d,v,e⟩:=cross_pair (R i) (sizes i mem) (cross i mem)
      exact ⟨d,v,fun _=> e⟩
    · exact ⟨0,0,fun h=> False.elim (mem h)⟩
  choose d v rep using form
  let D:=fun i=> d i+carry r
  obtain ⟨x,xi,yi,safe⟩:=choose s D (slice O r) (slice O (r+1)) fits
  let h:=fun i=> make r (x i)-v i
  have placed (i) (hi:i∈s) : shift (R i) (h i)={make r (x i),make (r+1) (x i+D i)} := by
    rw [rep i hi,ToroidalLinkedPairs.shift_twice,show v i+h i=make r (x i) by dsimp [h];abel]
    simp [shift,pair,zero_make,model,D]
  have split (a b:F):make r a≠make (r+1) b := by
    intro e
    exact next_ne r (by simpa [lane_make] using congrArg lane e)
  refine ⟨h,?_,?_,fun i hi=>⟨_,_,placed i hi⟩⟩
  · intro i hi;rw [placed i hi];apply disjoint_left.mpr;intro z hz mem
    rcases mem_insert.mp mem with eq|eq
    · exact (safe i hi).1 (mem_slice.mpr (eq ▸ hz))
    · exact (safe i hi).2 (mem_slice.mpr ((mem_singleton.mp eq) ▸ hz))
  · intro i hi j hj ne;rw [placed i hi,placed j hj]
    apply disjoint_left.mpr;intro z hz hz'
    simp only [mem_insert,mem_singleton] at hz hz'
    rcases hz with hz|hz <;> rcases hz' with hz'|hz'
    · exact ne (xi hi hj (by simpa [site_make] using congrArg site (hz.symm.trans hz')))
    · exact split _ _ (hz.symm.trans hz')
    · exact split _ _ (hz'.symm.trans hz)
    · exact ne (yi hi hj (by simpa [site_make] using congrArg site (hz.symm.trans hz')))
end Toroidal54Cross

namespace Toroidal54Execute
open Finset ToroidalSide54Lane ToroidalSide54OneSchedule ToroidalThreeHorizontal
variable {I:Type*} [LinearOrder I]

private theorem cyclic : ∀a b:L,a≠b → a+1=b ∨ b+1=a := by decide +kernel

private theorem cross_step (R:I→Finset K) (s:Finset I) (O:Finset K) (a b:L) (ne:a≠b)
    (sizes:∀i∈s,(R i).card=2) (cross:∀i∈s,Set.InjOn lane (R i:Set K))
    (room:cross_room s.card (occ O a) (occ O b)) :
    ∃h:I→K,(∀i∈s,Disjoint O (shift (R i) (h i))) ∧
     (∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
     ∀i∈s,∀r,occ (shift (R i) (h i)) r=increment a b r := by
  have use (l r:L) (adj:l+1=r) (lr:l≠r) (fits:cross_room s.card (occ O l) (occ O r)) :
      ∃h:I→K,(∀i∈s,Disjoint O (shift (R i) (h i))) ∧
       (∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
       ∀i∈s,∀q,occ (shift (R i) (h i)) q=increment l r q := by
    have f : Toroidal54Cross.Fits s.card (slice O l).card (slice O (l+1)).card := by
      rw [adj]
      exact Or.inr fits
    obtain ⟨h,away,apart,shape⟩:=Toroidal54Cross.batch R s O l sizes cross f
    refine ⟨h,away,apart,?_⟩
    intro i hi q
    obtain ⟨u,v,eq⟩:=shape i hi
    rw [eq,adj]
    exact cross_occ l r q u v lr
  rcases cyclic a b ne with fwd|back
  · exact use a b fwd ne room
  · have rev : cross_room s.card (occ O b) (occ O a) := by unfold cross_room at *;omega
    obtain ⟨h,away,apart,cnt⟩:=use b a back ne.symm rev
    exact ⟨h,away,apart,fun i hi r=> by simpa only [increment,Nat.add_comm] using cnt i hi r⟩

/-- Execute a certified list of placements while avoiding all previously occupied sites. -/
theorem execute (seven:Toroidal54Mono.Seven I) (R:I→Finset K) (P C:Finset I) (O:Finset K)
    (steps:List Step) (sep:Disjoint P C) (pairs:∀i∈P∪C,(R i).card=2)
    (mono:∀i∈P,∃b:L,∀x∈R i,lane x=b) (cross:∀i∈C,Set.InjOn lane (R i:Set K))
    (good:∀i∈P,Set.InjOn (fun x:K=> x.val%18) (R i:Set K))
    (ok:run (occ O) P.card C.card steps=true) : Clear R (P∪C) O := by
  classical
  induction steps generalizing P C O with
  | nil =>
    obtain ⟨p,c⟩ : P.card=0 ∧ C.card=0 := of_decide_eq_true ok
    rw [card_eq_zero.mp p,card_eq_zero.mp c,empty_union]
    exact ⟨0,by simp,by simp⟩
  | cons t rest ih =>
    have finish (s P' C':Finset I) (subP:P'⊆P) (subC:C'⊆C) (split:s∪(P'∪C')=P∪C)
        (dis:Disjoint s (P'∪C')) (h:I→K)
        (away:∀i∈s,Disjoint O (shift (R i) (h i)))
        (apart:∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j)))
        (fill:∀i∈s,∀r,occ (shift (R i) (h i)) r=increment t.a t.b r)
        (sz:s.card=t.k) (tail:run (advance (occ O) t) P'.card C'.card rest=true) :
        Clear R (P∪C) O := by
      let newO:=O∪s.biUnion (fun i=> shift (R i) (h i))
      have eq:occ newO=advance (occ O) t := grow O s _ t sz away apart fill
      have later:=ih P' C' newO (sep.mono subP subC)
        (fun i hi=> pairs i (union_subset_union subP subC hi))
        (fun i hi=> mono i (subP hi)) (fun i hi=> cross i (subC hi)) (fun i hi=> good i (subP hi))
        (by rwa [eq])
      rw [←split]
      exact glue R s (P'∪C') O h dis away apart later
    by_cases eq:t.a=t.b
    · simp only [run,if_pos eq,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨_,bound,room⟩,tail⟩:=ok
      obtain ⟨s,sub,sz⟩:=exists_subset_card_eq bound
      have sizes (i) (hi:i∈s) := pairs i (mem_union_left _ (sub hi))
      have fits : Toroidal54Mono.Fits s.card (slice O t.a).card := by
        unfold pure_room at room
        unfold Toroidal54Mono.Fits
        unfold occ at room
        omega
      obtain ⟨h,away,apart,here⟩:=Toroidal54Mono.batch seven R s O t.a sizes
        (fun i hi=> mono i (sub hi)) fits (fun _ i hi=> good i (sub hi))
      apply finish s (P\s) C sdiff_subset Subset.rfl _ _ h away apart _ sz _
      · ext i;simp only [mem_union,mem_sdiff];by_cases m:i∈s <;> grind
      · exact disjoint_left.mpr (fun i hi hj=> by rcases mem_union.mp hj with a|b;exact (mem_sdiff.mp a).2 hi;exact disjoint_left.mp sep (sub hi) b)
      · intro i hi r
        rw [←eq]
        exact mono_occ _ t.a r ((card_map _).trans (sizes i hi)) (here i hi)
      · simpa only [card_sdiff_of_subset sub,sz] using tail
    · simp only [run,if_neg eq,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨⟨_,_,bound,room⟩,tail⟩:=ok
      obtain ⟨s,sub,sz⟩:=exists_subset_card_eq bound
      have sizes (i) (hi:i∈s) := pairs i (mem_union_right _ (sub hi))
      obtain ⟨h,away,apart,fill⟩:=cross_step R s O t.a t.b eq sizes (fun i hi=> cross i (sub hi))
        (by rwa [sz])
      apply finish s P (C\s) Subset.rfl sdiff_subset _ _ h away apart fill sz _
      · ext i;simp only [mem_union,mem_sdiff];by_cases m:i∈s <;> grind
      · exact disjoint_left.mpr (fun i hi hj=> by rcases mem_union.mp hj with a|b;exact disjoint_left.mp sep a (sub hi);exact (mem_sdiff.mp b).2 hi)
      · simpa only [card_sdiff_of_subset sub,sz] using tail
end Toroidal54Execute

namespace Toroidal54Inter
open Finset ToroidalSide54Lane Toroidal54Execute ToroidalThreeHorizontal ToroidalSide54OneSchedule
variable {I:Type*} [LinearOrder I]

private theorem pure_shape : ∀(r u:L),shape 0 (u-r)=increment r r u := by decide +kernel
private theorem cross_shape : ∀(r u:L),shape 1 (u-r)=increment r (r+1) u := by decide +kernel
private theorem next_ne : ∀r:L,r≠r+1 := by decide +kernel
private theorem cross_small : ∀u:L,shape 1 u ≤ 1 := by decide +kernel

private theorem as_mono (E:Finset K) (rows:occ E=shape 0) :
    E.card=2 ∧ ∀x∈E,lane x=0 := by
  have sz:E.card=2:=by rw [←ToroidalSide54TwoGeometry.lane_sum,rows];decide
  have f:(E.filter (fun z=> lane z=0)).card=2 := (slice_card E 0).symm.trans (congrFun rows 0)
  have all:E.filter (fun z=> lane z=0)=E:=eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  exact ⟨sz,filter_eq_self.mp all⟩

private theorem as_cross (E:Finset K) (rows:occ E=shape 1) :
    E.card=2 ∧ Set.InjOn lane (E:Set K) := by
  refine ⟨by rw [←ToroidalSide54TwoGeometry.lane_sum,rows];decide,?_⟩
  intro x hx y hy e
  have f:(E.filter (fun z=> lane z=lane x)).card ≤ 1:=by
    rw [←slice_card]
    exact (congrFun rows (lane x)).le.trans (cross_small _)
  exact card_le_one.mp f x (mem_filter.mpr ⟨hx,rfl⟩) y (mem_filter.mpr ⟨hy,e.symm⟩)

private theorem advance_pair (o:L→ℕ) (r v:L) (k:ℕ) (a:Action) (rot:a.rot=r) (sz:a.k=k)
    (sh:∀u,shifted a u=increment r v u) :
    advance o ⟨r,v,k⟩=advance3 o a := by
  funext u
  simp only [advance,advance3,sh,increment,sz]
  by_cases h:u=r <;> by_cases l:u=v
  · simp only [if_pos h,if_pos l,Nat.mul_add,Nat.mul_one] <;> omega
  · simp only [if_pos h,if_neg l,Nat.mul_add,Nat.mul_one,Nat.mul_zero] <;> omega
  · simp only [if_neg h,if_pos l,Nat.mul_add,Nat.mul_one,Nat.mul_zero] <;> omega
  · simp only [if_neg h,if_neg l,Nat.mul_add,Nat.mul_zero] <;> omega

/-- Physically execute one permitted operation, with its exact occupancy update. -/
theorem batch (seven:Toroidal54Mono.Seven I) (R:I→Finset K) (s:Finset I) (O:Finset K) (a:Action)
    (sz:s.card=a.k) (rows:∀i∈s,occ (R i)=shape a.kind)
    (good:a.kind=0→∀i∈s,Set.InjOn (fun x:K=> x.val%18) (R i:Set K))
    (permit:allowed (occ O) a) :
    ∃h:I→K,(∀i∈s,Disjoint O (shift (R i) (h i))) ∧
      (∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      occ (O ∪ s.biUnion (fun i=> shift (R i) (h i)))=advance3 (occ O) a := by
  classical
  by_cases j0:a.kind=0
  · have data (i) (hi:i∈s):=(as_mono _ (by simpa only [j0] using rows i hi))
    have room : Toroidal54Mono.Fits s.card (slice O a.rot).card := by
      have bounds:ToroidalSide54OneSchedule.pure_room a.k ((slice O a.rot).card):=by
        simpa only [allowed,if_pos j0,occ] using permit
      unfold Toroidal54Mono.Fits
      unfold pure_room at bounds
      omega
    obtain ⟨h,away,apart,here⟩:=Toroidal54Mono.batch seven R s O a.rot
      (fun i hi=>(data i hi).1) (fun i hi=>⟨0,(data i hi).2⟩) room (fun _=> good j0)
    refine ⟨h,away,apart,?_⟩
    apply (grow O s _ ⟨a.rot,a.rot,a.k⟩ sz away apart (fun i hi r=> mono_occ _ a.rot r
      ((card_map _).trans (data i hi).1) (here i hi))).trans
    exact advance_pair _ _ _ _ a rfl rfl (fun u=> by simp only [shifted,j0,pure_shape])
  by_cases j1:a.kind=1
  · have data (i) (hi:i∈s):=(as_cross _ (by simpa only [j1] using rows i hi))
    have room:Toroidal54Cross.Fits s.card (slice O a.rot).card (slice O (a.rot+1)).card := by
      rw [sz];exact Or.inr (by simpa only [allowed,if_neg j0,if_pos j1,occ,cross_room] using permit)
    obtain ⟨h,away,apart,here⟩:=Toroidal54Cross.batch R s O a.rot
      (fun i hi=>(data i hi).1) (fun i hi=>(data i hi).2) room
    refine ⟨h,away,apart,?_⟩
    apply (grow O s _ ⟨a.rot,a.rot+1,a.k⟩ sz away apart ?_).trans
    · exact advance_pair _ _ _ _ a rfl rfl (fun u=> by simp only [shifted,j1,cross_shape])
    · intro i hi r
      obtain ⟨x,y,e⟩:=here i hi
      rw [e]
      exact cross_occ _ _ r x y (next_ne _)
  obtain ⟨onek,room⟩:a.k=1 ∧ (∑u:L,occ O u*shifted a u)<18 := by
    simpa only [allowed,if_neg j0,if_neg j1] using permit
  obtain ⟨i,rfl⟩:=card_eq_one.mp (sz.trans onek)
  have row:=rows i (mem_singleton_self _)
  obtain ⟨v,away,extra⟩:=ToroidalSide54TwoGeometry.place_dot O (R i) a.rot
    (by simpa only [row,shifted] using room)
  refine ⟨fun _=> v,?_,?_,?_⟩
  · intro j hj;simpa only [mem_singleton.mp hj] using away
  · intro j hj l hl ne
    exact (ne ((mem_singleton.mp hj).trans (mem_singleton.mp hl).symm)).elim
  · rw [singleton_biUnion]
    funext u
    simpa only [advance3,onek,one_mul,row,shifted] using congrFun extra u
end Toroidal54Inter


namespace Toroidal54Cross
open Finset ToroidalSide54Lane ToroidalThreeHorizontal
variable {I:Type*} [DecidableEq I]

private theorem cycle : ∀x t:F,x≠x+t→(x+t)+t=x→t=9 := by decide +kernel
private theorem triple_diff : ∀x y z:F,x-y≠9 ∨ x-z≠9 ∨ y-z≠9 := by decide +kernel

private theorem two_choices (X Y:Finset F) (cx:2 ≤ X.card) (cy:2 ≤ Y.card) (p q:F) (d:p-q≠9) :
    ∃x∈X,∃y∈Y,x≠y ∧ x+p≠y+q := by
  classical
  by_contra! fail
  have forced (x) (hx:x∈X):Y={x,x+(p-q)} := by
    apply eq_of_subset_of_card_le
    · intro y hy
      by_cases eq:x=y
      · rw [←eq];exact mem_insert_self _ _
      · have e:=fail x hx y hy eq
        have yEq:y=x+(p-q):=by calc
          y=(y+q)-q := by abel
          _=(x+p)-q := by rw [e]
          _=_ := by abel
        exact mem_insert_of_mem (mem_singleton.mpr yEq)
    · exact (card_insert_le ..).trans (by simpa only [card_singleton] using cy)
  obtain ⟨x,hx,u,hu,ne⟩:=one_lt_card.mp cx
  have xY:x∈Y:=by rw [forced x hx];exact mem_insert_self .. 
  have uY:u∈Y:=by rw [forced u hu];exact mem_insert_self ..
  rw [forced u hu] at xY
  rw [forced x hx] at uY
  have a:x=u+(p-q):=mem_singleton.mp ((mem_insert.mp xY).resolve_left ne)
  have b:u=x+(p-q):=mem_singleton.mp ((mem_insert.mp uY).resolve_left ne.symm)
  exact d (cycle x (p-q) (by rwa [←b]) (by rw [←b,←a]))

private def candidates (A B:Finset F) (p:F):Finset F := (A∪B.image (fun b=> b-p))ᶜ

private theorem cand_two (A B:Finset F) (p:F) (cap:A.card+B.card ≤ 16):
    2≤(candidates A B p).card := by
  have bound:(A∪B.image (fun b=> b-p)).card ≤ A.card+B.card :=
    (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
  rw [candidates,card_compl,Fintype.card_fin];omega

private theorem cand_safe {A B:Finset F} {p x:F} (h:x∈candidates A B p) :
    x∉A ∧ x+p∉B := by
  have avoid:=mem_compl.mp h
  exact ⟨fun z=> avoid (mem_union_left _ z),
    fun z=> avoid (mem_union_right _ (mem_image.mpr ⟨_,z,add_sub_cancel_right ..⟩))⟩

private theorem two_rows (s:Finset I) (d:I→F) (many:3 ≤ s.card) :
    ∃i∈s,∃j∈s,i≠j ∧ d i-d j≠9 := by
  obtain ⟨t,sub,cnt⟩:=exists_subset_card_eq many
  obtain ⟨i,j,k,ij,ik,jk,eq⟩:=card_eq_three.mp cnt
  have hi:i∈s:=sub (eq ▸ mem_insert_self ..)
  have hj:j∈s:=sub (eq ▸ mem_insert_of_mem (mem_insert_self ..))
  have hk:k∈s:=sub (eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  rcases triple_diff (d i) (d j) (d k) with a|b|c
  · exact ⟨i,hi,j,hj,ij,a⟩
  · exact ⟨i,hi,k,hk,ik,b⟩
  · exact ⟨j,hj,k,hk,jk,c⟩

private theorem inj_fill (s T:Finset I) (i j:I) (f:I→F)
    (cover:∀u∈s,u=i ∨ u=j ∨ u∈T) (sep:f i≠f j)
    (left:∀u∈T,f i≠f u) (right:∀u∈T,f j≠f u) (inj:Set.InjOn f (T:Set I)) :
    Set.InjOn f (s:Set I) := by
  intro u hu v hv e
  rcases cover u hu with rfl|rfl|ut <;> rcases cover v hv with rfl|rfl|vt
  · rfl
  · exact (sep e).elim
  · exact (left _ vt e).elim
  · exact (sep e.symm).elim
  · rfl
  · exact (right _ vt e).elim
  · exact (left _ ut e.symm).elim
  · exact (right _ ut e.symm).elim
  · exact inj ut vt e

private theorem equal_choose (s:Finset I) (d:I→F) (A B:Finset F) (many:3 ≤ s.card)
    (room:A.card+B.card+2*(s.card-1) ≤ 18) : ∃x:I→F,Toroidal54Cross.Good s d A B x := by
  classical
  obtain ⟨i,hi,j,hj,ij,sep⟩:=two_rows s d many
  let T:=s\{i,j}
  have sub:({i,j}:Finset I)⊆s := by
    intro u hu
    rcases mem_insert.mp hu with rfl|last
    · exact hi
    · exact mem_singleton.mp last ▸ hj
  have card:T.card=s.card-2:=by rw [card_sdiff_of_subset sub];simp [ij]
  obtain ⟨f,fi,fy,old⟩:=Toroidal54Cross.greedy T d A B (by omega)
  let U:=A∪T.image f
  let V:=B∪T.image (fun x=> f x+d x)
  have m0:U.card ≤ A.card+T.card:=(card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
  have m1:V.card ≤ B.card+T.card:=(card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
  have cap:U.card+V.card ≤ 16:=by omega
  obtain ⟨x,hx,y,hy,xy,ends⟩:=two_choices (candidates U V (d i)) (candidates U V (d j))
    (cand_two _ _ _ cap) (cand_two _ _ _ cap) _ _ sep
  obtain ⟨x0,x1⟩:=cand_safe hx
  obtain ⟨y0,y1⟩:=cand_safe hy
  let g(u:I):=if u=i then x else if u=j then y else f u
  have gi:g i=x:=by simp [g]
  have gj:g j=y:=by simp [g,ij.symm]
  have gt (u) (ut:u∈T):g u=f u:=by
    have n:= (mem_sdiff.mp ut).2
    have ni:u≠i:=fun e=> n (mem_insert.mpr (Or.inl e))
    have nj:u≠j:=fun e=> n (mem_insert_of_mem (mem_singleton.mpr e))
    simp [g,ni,nj]
  have cover (u) (h:u∈s):u=i ∨ u=j ∨ u∈T:=by
    by_cases a:u=i
    · exact Or.inl a
    by_cases b:u=j
    · exact Or.inr (Or.inl b)
    exact Or.inr (Or.inr (mem_sdiff.mpr ⟨h,by simp [a,b]⟩))
  refine ⟨g,?_,?_,?_⟩
  · apply inj_fill s T i j g cover (by simpa only [gi,gj] using xy)
    · intro u ut e
      exact x0 (mem_union_right _ (mem_image.mpr ⟨u,ut,by simpa only [gi,gt u ut] using e.symm⟩))
    · intro u ut e
      exact y0 (mem_union_right _ (mem_image.mpr ⟨u,ut,by simpa only [gj,gt u ut] using e.symm⟩))
    · intro u hu v hv e
      exact fi hu hv (by simpa only [gt u hu,gt v hv] using e)
  · apply inj_fill s T i j (fun u=> g u+d u) cover (by simpa only [gi,gj] using ends)
    · intro u ut e
      exact x1 (mem_union_right _ (mem_image.mpr ⟨u,ut,by simpa only [gi,gt u ut] using e.symm⟩))
    · intro u ut e
      exact y1 (mem_union_right _ (mem_image.mpr ⟨u,ut,by simpa only [gj,gt u ut] using e.symm⟩))
    · intro u hu v hv e
      exact fy hu hv (by simpa only [gt u hu,gt v hv] using e)
  · intro u hu
    rcases cover u hu with rfl|rfl|ut
    · rw [gi]
      exact ⟨fun m=> x0 (mem_union_left _ m),fun m=> x1 (mem_union_left _ m)⟩
    · rw [gj]
      exact ⟨fun m=> y0 (mem_union_left _ m),fun m=> y1 (mem_union_left _ m)⟩
    · rw [gt u ut]
      exact old u ut

/-- At the counting boundary, reserve two rows whose gap difference is not nine. -/
theorem batch_equal (R:I→Finset K) (s:Finset I) (O:Finset K) (r:L) (sizes:∀i∈s,(R i).card=2)
    (cross:∀i∈s,Set.InjOn lane (R i:Set K)) (many:3 ≤ s.card) (room:(slice O r).card+(slice O (r+1)).card+2*(s.card-1) ≤ 18) :
    ∃h:I→K,(∀i∈s,Disjoint O (shift (R i) (h i)))∧
      (∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j)))∧
      ∀i∈s,∃a b:F,shift (R i) (h i)={make r a,make (r+1) b} := by
  classical
  have form (i:I) : ∃(d:F)(v:K),i∈s→R i=shift (pair d) v := by
    by_cases mem:i∈s
    · obtain ⟨d,v,e⟩:=cross_pair (R i) (sizes i mem) (cross i mem)
      exact ⟨d,v,fun _=> e⟩
    · exact ⟨0,0,fun h=> False.elim (mem h)⟩
  choose d v rep using form
  let D:=fun i=> d i+carry r
  obtain ⟨x,xi,yi,safe⟩:=equal_choose s D (slice O r) (slice O (r+1)) many room
  let h:=fun i=> make r (x i)-v i
  have placed (i) (hi:i∈s) : shift (R i) (h i)={make r (x i),make (r+1) (x i+D i)} := by
    rw [rep i hi,ToroidalLinkedPairs.shift_twice,show v i+h i=make r (x i) by dsimp [h];abel]
    simp [shift,pair,Toroidal54Cross.zero_make,Toroidal54Cross.model,D]
  have split (a b:F):make r a≠make (r+1) b := by
    intro e
    exact Toroidal54Cross.next_ne r (by simpa [lane_make] using congrArg lane e)
  refine ⟨h,?_,?_,fun i hi=>⟨_,_,placed i hi⟩⟩
  · intro i hi;rw [placed i hi];apply disjoint_left.mpr;intro z hz mem
    rcases mem_insert.mp mem with eq|eq
    · exact (safe i hi).1 (mem_slice.mpr (eq ▸ hz))
    · exact (safe i hi).2 (mem_slice.mpr ((mem_singleton.mp eq) ▸ hz))
  · intro i hi j hj ne;rw [placed i hi,placed j hj]
    apply disjoint_left.mpr;intro z hz hz'
    simp only [mem_insert,mem_singleton] at hz hz'
    rcases hz with hz|hz <;> rcases hz' with hz'|hz'
    · exact ne (xi hi hj (by simpa [site_make] using congrArg site (hz.symm.trans hz')))
    · exact split _ _ (hz.symm.trans hz')
    · exact split _ _ (hz'.symm.trans hz)
    · exact ne (yi hi hj (by simpa [site_make] using congrArg site (hz.symm.trans hz')))
end Toroidal54Cross

namespace Toroidal54Plus
open Toroidal54Inter
def allowedPlus (o:L→ℕ) (a:Action) : Prop :=
  allowed o a ∨ (a.kind=1 ∧ 3 ≤ a.k ∧ o a.rot+o (a.rot+1)+2*(a.k-1) ≤ 18)
instance (o:L→ℕ) (a:Action) : Decidable (allowedPlus o a) := by unfold allowedPlus;infer_instance
def runPlus (o:L→ℕ) (h:J→ℕ) : List Action→Bool
  | [] => decide (∀j,h j=0)
  | a::rest => decide (0 < a.k ∧ a.k ≤ h a.kind ∧ allowedPlus o a) &&
      runPlus (advance3 o a) (remove3 h a) rest
end Toroidal54Plus


namespace Toroidal54Plus
open Finset Toroidal54Inter ToroidalSide54Lane Toroidal54Execute ToroidalThreeHorizontal ToroidalSide54OneSchedule
variable {I:Type*} [LinearOrder I]

theorem batchPlus (seven:Toroidal54Mono.Seven I) (R:I→Finset K) (s:Finset I) (O:Finset K) (a:Action)
    (sz:s.card=a.k) (rows:∀i∈s,occ (R i)=shape a.kind)
    (good:a.kind=0→∀i∈s,Set.InjOn (fun x:K=> x.val%18) (R i:Set K))
    (permit:allowedPlus (occ O) a) :
    ∃h:I→K,(∀i∈s,Disjoint O (shift (R i) (h i))) ∧
      (∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      occ (O ∪ s.biUnion (fun i=> shift (R i) (h i)))=advance3 (occ O) a := by
  classical
  rcases permit with normal|⟨j1,many,room⟩
  · exact Toroidal54Inter.batch seven R s O a sz rows good normal
  have data (i) (hi:i∈s):=Toroidal54Inter.as_cross _ (by simpa only [j1] using rows i hi)
  obtain ⟨h,away,apart,here⟩:=Toroidal54Cross.batch_equal R s O a.rot
    (fun i hi=>(data i hi).1) (fun i hi=>(data i hi).2)
    (by simpa only [sz] using many) (by simpa only [sz,occ] using room)
  refine ⟨h,away,apart,?_⟩
  apply (grow O s _ ⟨a.rot,a.rot+1,a.k⟩ sz away apart ?_).trans
  · exact Toroidal54Inter.advance_pair _ _ _ _ a rfl rfl
      (fun u=> by simp only [shifted,j1,Toroidal54Inter.cross_shape])
  · intro i hi r
    obtain ⟨x,y,e⟩:=here i hi
    rw [e]
    exact cross_occ _ _ r x y (Toroidal54Inter.next_ne _)
end Toroidal54Plus

namespace Toroidal54Inter
open Finset ToroidalSide54Lane Toroidal54Execute ToroidalThreeHorizontal ToroidalLinkedPairs
variable {I:Type*} [LinearOrder I]

def tally (kind:I→J) (U:Finset I) (j:J) := (U.filter (fun i=> kind i=j)).card

private theorem left (kind:I→J) (U s:Finset I) (a:Action)
    (sub:s⊆U.filter (fun i=> kind i=a.kind)) (sz:s.card=a.k) :
    tally kind (U\s)=remove3 (tally kind U) a := by
  classical
  funext j
  by_cases eq:j=a.kind
  · subst j
    have same:(U\s).filter (fun i=> kind i=a.kind)=(U.filter (fun i=> kind i=a.kind))\s := by
      ext i;simp only [mem_filter,mem_sdiff];tauto
    simp only [tally,remove3,ite_true,eq_self,same,card_sdiff_of_subset sub,sz]
  · have same:(U\s).filter (fun i=> kind i=j)=U.filter (fun i=> kind i=j) := by
      ext i
      simp only [mem_filter,mem_sdiff]
      constructor
      · rintro ⟨⟨hi,_⟩,tag⟩;exact ⟨hi,tag⟩
      · rintro ⟨hi,tag⟩
        exact ⟨⟨hi,fun hs=> eq (tag.symm.trans (mem_filter.mp (sub hs)).2)⟩,tag⟩
    simp only [tally,remove3,if_neg eq,same]

/-- Each operation is carried out in the common occupied set. -/
theorem execute_from (seven:Toroidal54Mono.Seven I) (R:I→Finset K) (kind:I→J) (U:Finset I)
    (O:Finset K) (steps:List Action) (rows:∀i∈U,occ (R i)=shape (kind i))
    (good:∀i∈U,kind i=0→Set.InjOn (fun x:K=> x.val%18) (R i:Set K))
    (ok:run3 (occ O) (tally kind U) steps=true) : Clear R U O := by
  classical
  induction steps generalizing U O with
  | nil =>
    have empty:U=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have z:∀j,tally kind U j=0:=of_decide_eq_true ok
      have non:(U.filter (fun j=> kind j=kind i)).Nonempty:=⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
      have neg:=z (kind i)
      exact (Nat.ne_of_gt (card_pos.mpr non)) neg
    rw [empty];exact ⟨0,by simp,by simp⟩
  | cons a steps ih =>
    obtain ⟨pre,tail⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨positive,cap,permit⟩: 0 < a.k ∧ a.k ≤ tally kind U a.kind ∧ allowed (occ O) a :=
      of_decide_eq_true pre
    obtain ⟨s,sub,sz⟩:=exists_subset_card_eq cap
    have stay:s⊆U:=sub.trans (filter_subset _ _)
    have tag (i) (hi:i∈s):kind i=a.kind:=(mem_filter.mp (sub hi)).2
    obtain ⟨h,away,apart,grow⟩:=batch seven R s O a sz
      (fun i hi=>(rows i (stay hi)).trans (congrArg shape (tag i hi)))
      (fun eq i hi=> good i (stay hi) ((tag i hi).trans eq)) permit
    let next:=O∪s.biUnion (fun i=> shift (R i) (h i))
    have count:=left kind U s a sub sz
    have later:=ih (U\s) next (fun i hi=> rows i (mem_sdiff.mp hi).1)
      (fun i hi=> good i (mem_sdiff.mp hi).1) (by simpa only [next,grow,count] using tail)
    have union:s∪(U\s)=U:=by rw [union_comm,sdiff_union_of_subset stay]
    rw [←union]
    exact glue R s (U\s) O h (disjoint_left.mpr (fun i hs hm=>(mem_sdiff.mp hm).2 hs)) away apart later

private def low (x:K):Fin 18:=⟨x.val%18,Nat.mod_lt _ (by decide)⟩
private theorem low_add : ∀x t:K,low (x+t)=low x+low t := by decide +kernel

/-- An accepted interleaved schedule packs the original physical rows. -/
theorem execute (seven:Toroidal54Mono.Seven I) (R:I→Finset K) (kind:I→J) (U:Finset I)
    (steps:List Action) (normal:∀i∈U,∃v:K,occ (shift (R i) v)=shape (kind i))
    (good:∀i∈U,kind i=0→Set.InjOn (fun x:K=> x.val%18) (R i:Set K))
    (ok:run3 (fun _=>0) (tally kind U) steps=true) : joint R U := by
  classical
  have choices (i:I):∃v:K,i∈U → occ (shift (R i) v)=shape (kind i) := by
    by_cases hi:i∈U
    · obtain ⟨v,eq⟩:=normal i hi;exact ⟨v,fun _=> eq⟩
    · exact ⟨0,fun h=>(hi h).elim⟩
  choose v form using choices
  let B (i:I):=shift (R i) (v i)
  have preserve (i) (hi:i∈U) (kind0:kind i=0):
      Set.InjOn (fun x:K=> x.val%18) (B i:Set K) := by
    intro x hx y hy eq
    obtain ⟨a,ha,ex⟩:=mem_map.mp hx
    obtain ⟨b,hb,ey⟩:=mem_map.mp hy
    change a+v i=x at ex
    change b+v i=y at ey
    have e:low (a+v i)=low (b+v i):=by rw [ex,ey];exact Fin.ext eq
    rw [low_add,low_add] at e
    have ab:=good i hi kind0 ha hb (congrArg Fin.val (add_right_cancel e))
    rw [←ex,←ey,ab]
  have no_marks:occ ∅=fun _=>0:=by funext r;simp [occ,slice_card]
  obtain ⟨h,_,apart⟩:=execute_from seven B kind U ∅ steps (fun i hi=> form i hi) preserve (by rwa [no_marks])
  exact ⟨fun i=> v i+h i,fun i hi j hj ne=> by simpa only [B,shift_twice] using apart i hi j hj ne⟩

end Toroidal54Inter

namespace Toroidal54Plus
open Finset Toroidal54Inter ToroidalSide54Lane Toroidal54Execute ToroidalThreeHorizontal ToroidalLinkedPairs
variable {I:Type*} [LinearOrder I]

/-- Each operation is carried out in the common occupied set. -/
theorem execute_from_plus (seven:Toroidal54Mono.Seven I) (R:I→Finset K) (kind:I→J) (U:Finset I)
    (O:Finset K) (steps:List Action) (rows:∀i∈U,occ (R i)=shape (kind i))
    (good:∀i∈U,kind i=0→Set.InjOn (fun x:K=> x.val%18) (R i:Set K))
    (ok:runPlus (occ O) (tally kind U) steps=true) : Clear R U O := by
  classical
  induction steps generalizing U O with
  | nil =>
    have empty:U=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have z:∀j,tally kind U j=0:=of_decide_eq_true ok
      have non:(U.filter (fun j=> kind j=kind i)).Nonempty:=⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
      have neg:=z (kind i)
      exact (Nat.ne_of_gt (card_pos.mpr non)) neg
    rw [empty];exact ⟨0,by simp,by simp⟩
  | cons a steps ih =>
    obtain ⟨pre,tail⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨positive,cap,permit⟩: 0 < a.k ∧ a.k ≤ tally kind U a.kind ∧ allowedPlus (occ O) a :=
      of_decide_eq_true pre
    obtain ⟨s,sub,sz⟩:=exists_subset_card_eq cap
    have stay:s⊆U:=sub.trans (filter_subset _ _)
    have tag (i) (hi:i∈s):kind i=a.kind:=(mem_filter.mp (sub hi)).2
    obtain ⟨h,away,apart,grow⟩:=batchPlus seven R s O a sz
      (fun i hi=>(rows i (stay hi)).trans (congrArg shape (tag i hi)))
      (fun eq i hi=> good i (stay hi) ((tag i hi).trans eq)) permit
    let next:=O∪s.biUnion (fun i=> shift (R i) (h i))
    have count:=Toroidal54Inter.left kind U s a sub sz
    have later:=ih (U\s) next (fun i hi=> rows i (mem_sdiff.mp hi).1)
      (fun i hi=> good i (mem_sdiff.mp hi).1) (by simpa only [next,grow,count] using tail)
    have union:s∪(U\s)=U:=by rw [union_comm,sdiff_union_of_subset stay]
    rw [←union]
    exact glue R s (U\s) O h (disjoint_left.mpr (fun i hs hm=>(mem_sdiff.mp hm).2 hs)) away apart later

private def lowResidue18 (x:K):Fin 18:=⟨x.val%18,Nat.mod_lt _ (by decide)⟩
private theorem low_add : ∀x t:K,lowResidue18 (x+t)=lowResidue18 x+lowResidue18 t := by decide +kernel

/-- An accepted interleaved schedule packs the original physical rows. -/
theorem execute_plus (seven:Toroidal54Mono.Seven I) (R:I→Finset K) (kind:I→J) (U:Finset I)
    (steps:List Action) (normal:∀i∈U,∃v:K,occ (shift (R i) v)=shape (kind i))
    (good:∀i∈U,kind i=0→Set.InjOn (fun x:K=> x.val%18) (R i:Set K))
    (ok:runPlus (fun _=>0) (tally kind U) steps=true) : joint R U := by
  classical
  have choices (i:I):∃v:K,i∈U → occ (shift (R i) v)=shape (kind i) := by
    by_cases hi:i∈U
    · obtain ⟨v,eq⟩:=normal i hi;exact ⟨v,fun _=> eq⟩
    · exact ⟨0,fun h=>(hi h).elim⟩
  choose v form using choices
  let B (i:I):=shift (R i) (v i)
  have preserve (i) (hi:i∈U) (kind0:kind i=0):
      Set.InjOn (fun x:K=> x.val%18) (B i:Set K) := by
    intro x hx y hy eq
    obtain ⟨a,ha,ex⟩:=mem_map.mp hx
    obtain ⟨b,hb,ey⟩:=mem_map.mp hy
    change a+v i=x at ex
    change b+v i=y at ey
    have e:lowResidue18 (a+v i)=lowResidue18 (b+v i):=by rw [ex,ey];exact Fin.ext eq
    rw [low_add,low_add] at e
    have ab:=good i hi kind0 ha hb (congrArg Fin.val (add_right_cancel e))
    rw [←ex,←ey,ab]
  have no_marks:occ ∅=fun _=>0:=by funext r;simp [occ,slice_card]
  obtain ⟨h,_,apart⟩:=execute_from_plus seven B kind U ∅ steps (fun i hi=> form i hi) preserve (by rwa [no_marks])
  exact ⟨fun i=> v i+h i,fun i hi j hj ne=> by simpa only [B,shift_twice] using apart i hi j hj ne⟩

end Toroidal54Plus

namespace Toroidal54Plus
open Toroidal54Inter Toroidal54CoarseCover

def exceptPlus : List (List ℕ) := [
  [1,12,0,0,0,3],
  [0,13,0,0,0,3],
  [0,13,0,0,1,2],
  [0,13,0,1,0,2],
  [0,13,0,1,1,1],
  [0,13,1,0,0,2],
  [11,0,0,0,0,4],
  [10,1,0,0,0,4],
  [0,11,0,0,0,4],
  [0,11,0,0,1,3],
  [0,11,0,1,0,3],
  [9,0,0,0,0,5],
  [8,1,0,0,0,5],
  [7,2,0,0,0,5],
  [6,3,0,0,0,5],
  [0,9,0,0,0,5],
  [9,0,0,0,1,4],
  [0,9,0,0,1,4],
  [9,0,0,1,0,4],
  [0,9,0,1,0,4],
  [9,0,1,0,0,4],
  [9,0,5,0,0,0],
  [8,1,5,0,0,0],
  [7,0,0,0,0,6],
  [6,1,0,0,0,6],
  [0,7,0,0,0,6],
  [7,0,0,0,1,5],
  [6,1,0,0,1,5],
  [0,7,0,0,1,5],
  [7,0,0,1,0,5],
  [6,1,0,1,0,5],
  [0,7,0,1,0,5],
  [7,0,0,1,1,4],
  [7,0,1,0,0,5],
  [6,1,1,0,0,5],
  [7,0,5,0,0,1],
  [7,0,6,0,0,0],
  [6,1,6,0,0,0],
  [0,7,6,0,0,0]]
def FitsPlus (h:Fin 6→ℕ) : Prop :=
  (∃s,runPlus 0 h s=true) ∨ List.ofFn h∈exceptPlus
private def vector (v:List ℕ) (j:Fin 6) : ℕ := v.getD j.val 0
private def test (v:List ℕ) (w:ℕ) : Bool :=
  if w=0 then decide (List.ofFn (vector v)∈exceptPlus) else runPlus 0 (vector v) (decode 20 w)
private def audit : List (List ℕ)→List ℕ→Bool
  | [],[]=> true
  | v::vs,w::ws=> test v w && audit vs ws
  | _,_=> false
private theorem sound {vs:List (List ℕ)} {ws:List ℕ} (ok:audit vs ws=true) :
    ∀v∈vs,FitsPlus (vector v) := by
  induction vs generalizing ws with
  | nil=> simp
  | cons v vs ih=>
    cases ws with
    | nil=> contradiction
    | cons w ws=>
      obtain ⟨a,b⟩:=Bool.and_eq_true_iff.mp ok
      intro t ht
      rcases List.mem_cons.mp ht with rfl|later
      · unfold test at a
        split at a
        · exact Or.inr (of_decide_eq_true a)
        · exact Or.inl ⟨_,a⟩
      · exact ih b t later
set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem checked : ∀v∈exceptions,FitsPlus (vector v) := by
  apply sound (ws:=[0x2a46261128944a80,0x3034944c240208944a25,0x30249c4c220308944a25,0x0,0x0,0x1814512211289458a1,0x0,0xd281688904825,0x1812522211289446a1,0x0,0x0,0xd2916088c4625,0x0,0x0,0x0,0x6029141c44025128944a81,0x6049289844041128944a25,0x180c4d2c1128944a25,0x0,0x0,0x1c51225128b05881,0x349c44225160904881,0x0,0x349c442251208c4a81,0x224e2251208c4881,0x1a522251288c4681,0x244d225158b05681,0x389a44225118ac5681,0x349c44225128884a81,0x224e225120884a81,0x244d225158a84a81,0x1a4e22b1289044a1,0x348c492a1110884a25,0x0,0x0,0x0,0x0,0x69189848025128944a25,0x30189254225128944a25,0x0,0x0,0x0,0x348c54224120944a25,0x0,0x0,0x349450224118944a25,0x71148d04225158b04a81,0x348856223118944a25,0x69188cc42251208c4a81,0x0,0x349450222128944a25,0x71148d04225128a84a81,0x69188cc4225128884a81,0x0,0x0,0x0,0x0,0xd231109004a25128944a25,0x603114a044a25128944a25,0x0,0x0,0x0,0x0,0x34a044824128944a25,0x0,0x0,0x0,0x0,0x69189844823128944a25,0x34a444623128944a25,0x0,0x0,0x69189844425128944a25,0x0,0x0,0x0,0x6031148c9022a110c85422,0x0])
  decide +kernel
theorem upgrade (h:Fin 6→ℕ) (old:Exceptional h) : FitsPlus h := by
  have out:=checked (List.ofFn h) old
  have eq:vector (List.ofFn h)=h := by
    funext j
    fin_cases j <;> rfl
  exact eq ▸ out
end Toroidal54Plus

namespace ToroidalSide54Two
open Finset ToroidalThreeHorizontal Toroidal54Execute ToroidalSide54Lane ToroidalLinkedPairs
open ToroidalSide54TwoGeometry
variable {I:Type*} [LinearOrder I]

def Used (R:I→Finset K) (U:Finset I) (h:I→K) := U.biUnion (fun i=> shift (R i) (h i))
def Apart (R:I→Finset K) (U:Finset I) (h:I→K) : Prop :=
  ∀i∈U,∀j∈U,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))
end ToroidalSide54Two


namespace Toroidal54Confined
open Finset ToroidalSide54Lane ToroidalThreeHorizontal ToroidalSide54Two
variable {I:Type*} [LinearOrder I]

def Three : Prop := ∀(A B C:Finset F),A.card=3→B.card=3→C.card=3→
  ∃u v:F,Disjoint A (shift B u) ∧ Disjoint A (shift C v) ∧ Disjoint (shift B u) (shift C v)

private theorem zero_shift (A:Finset F):shift A 0=A:=by
  ext x
  constructor
  · intro mem
    obtain ⟨z,hz,e⟩:=mem_map.mp mem
    change z+0=x at e
    simpa only [←e,add_zero] using hz
  · intro hx;exact mem_map.mpr ⟨x,hx,add_zero _⟩

private theorem field (three:Three) (E:I→Finset F) (s:Finset I) (size:s.card=3)
    (each:∀i∈s,(E i).card=3) : ToroidalLinkedPairs.joint E s := by
  classical
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩:=card_eq_three.mp size
  obtain ⟨u,v,one,two,three⟩:=three (E x) (E y) (E z) (each x (by simp)) (each y (by simp)) (each z (by simp))
  let h (i:I):F:=if i=y then u else if i=z then v else 0
  refine ⟨h,?_⟩
  intro i hi j hj ne
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl
  all_goals first | exact (ne rfl).elim | simp only [h,if_neg xy,if_neg xz,if_neg yz.symm,if_pos rfl,zero_shift]
  all_goals first | exact one | exact one.symm | exact two | exact two.symm | exact three | exact three.symm

private theorem lift (b r:L) (x u:F) : make b x+(make r u-make b 0)=make r (x+u) := by
  have bx : make b x=make b 0+spin x := by simpa only [zero_add] using (make_spin b 0 x).symm
  have ru : make r u=make r 0+spin u := by simpa only [zero_add] using (make_spin r 0 u).symm
  rw [bx,ru,←make_spin r x u]
  rw [show make r x=make r 0+spin x by simpa only [zero_add] using (make_spin r 0 x).symm]
  abel

theorem in_lane (three:Three) (R:I→Finset K) (s:Finset I) (r:L) (sz:s.card=3)
    (cards:∀i∈s,(R i).card=3) (mono:∀i∈s,∃b:L,∀x∈R i,lane x=b) :
    ∃h:I→K,Apart R s h ∧ ∀i∈s,∀x∈shift (R i) (h i),lane x=r := by
  classical
  have pick (i:I):∃b:L,i∈s→∀x∈R i,lane x=b := by
    by_cases hi:i∈s
    · obtain ⟨b,t⟩:=mono i hi;exact ⟨b,fun _=> t⟩
    · exact ⟨0,fun m=>(hi m).elim⟩
  choose b row using pick
  let E (i:I):=(R i).image site
  have sizes (i:I) (hi:i∈s):(E i).card=3 := by
    apply Eq.trans (card_image_of_injOn _) (cards i hi)
    intro x hx y hy e
    exact same ((row i hi x hx).trans (row i hi y hy).symm) e
  obtain ⟨p,apart⟩:=field three E s sz sizes
  let h (i:I):=make r (p i)-make (b i) 0
  have moved (i) (hi:i∈s) (x) (hx:x∈shift (R i) (h i)) :
      lane x=r ∧ site x∈shift (E i) (p i) := by
    obtain ⟨y,hy,ex⟩:=mem_map.mp hx
    change y+h i=x at ex
    have y0:make (b i) (site y)=y:=by rw [←row i hi y hy,make_lane_site]
    have point:x=make r (site y+p i):=by rw [←ex,←lift (b i) r (site y) (p i),y0]
    rw [point,lane_make,site_make]
    exact ⟨rfl,mem_map.mpr ⟨site y,mem_image_of_mem _ hy,rfl⟩⟩
  refine ⟨h,?_,fun i hi x hx=>(moved i hi x hx).1⟩
  intro i hi j hj ne
  exact disjoint_left.mpr (fun x hx hy=> disjoint_left.mp (apart i hi j hj ne) (moved i hi x hx).2 (moved j hj x hy).2)

theorem reserve (three:Three) (R:I→Finset K) (T:Finset I) (n:ℕ) (small:n ≤ 3) (tc:T.card=n+3)
    (cards:∀i∈T,(R i).card=3) (mono:∀i∈T,∃b:L,∀x∈R i,lane x=b) :
    ∃h:I→K,Apart R T h ∧ Toroidal54Execute.occ (Used R T h) 0=0 ∧
                          Toroidal54Execute.occ (Used R T h) 1 ≤ 3*n := by
  classical
  obtain ⟨U,sub,us⟩:=exists_subset_card_eq (show n ≤ T.card by omega)
  let W:=T\U
  have ws:W.card=3:=by rw [card_sdiff_of_subset sub,tc,us];omega
  have inside:W⊆T:=sdiff_subset
  obtain ⟨U',extU,back,szU⟩:=exists_subsuperset_card_eq sub (show U.card ≤ 3 by omega) (show 3 ≤ T.card by omega)
  obtain ⟨f,pf',lf'⟩:=in_lane three R U' 1 szU (fun i hi=> cards i (back hi)) (fun i hi=> mono i (back hi))
  have pf:Apart R U f:=fun i hi j hj d=> pf' i (extU hi) j (extU hj) d
  have lf i (hi:i∈U):=lf' i (extU hi)
  obtain ⟨g,pg,lg⟩:=in_lane three R W 2 ws (fun i hi=> cards i (inside hi)) (fun i hi=> mono i (inside hi))
  let h (i:I):=if i∈U then f i else g i
  have cross (i) (hi:i∈U) (j) (hj:j∈W):
      Disjoint (shift (R i) (f i)) (shift (R j) (g j)) :=
    disjoint_left.mpr (fun x hx hy=>(by decide: (1:L)≠2) ((lf i hi x hx).symm.trans (lg j hj x hy)))
  refine ⟨h,?_,?_,?_⟩
  · intro i hi j hj ne
    by_cases ip:i∈U <;> by_cases jp:j∈U <;> simp only [h,ip,jp,ite_true,ite_false]
    · exact pf i ip j jp ne
    · exact cross i ip j (mem_sdiff.mpr ⟨hj,jp⟩)
    · exact (cross j jp i (mem_sdiff.mpr ⟨hi,ip⟩)).symm
    · exact pg i (mem_sdiff.mpr ⟨hi,ip⟩) j (mem_sdiff.mpr ⟨hj,jp⟩) ne
  · rw [Toroidal54Execute.occ,slice_card,card_eq_zero,filter_eq_empty_iff]
    intro x hx e
    obtain ⟨i,hi,hit⟩:=mem_biUnion.mp hx
    by_cases ip:i∈U
    · have c:=lf i ip x (by simpa only [h,if_pos ip] using hit)
      exact (by decide:(0:L)≠1) (e.symm.trans c)
    · have c:=lg i (mem_sdiff.mpr ⟨hi,ip⟩) x (by simpa only [h,if_neg ip] using hit)
      exact (by decide:(0:L)≠2) (e.symm.trans c)
  · rw [Toroidal54Execute.occ,slice_card]
    have sub':(Used R T h).filter (fun x=> lane x=1)⊆Used R U f:=by
      intro x hx
      obtain ⟨hit,e⟩:=mem_filter.mp hx
      obtain ⟨i,hi,inside⟩:=mem_biUnion.mp hit
      by_cases ip:i∈U
      · exact mem_biUnion.mpr ⟨i,ip,by simpa only [h,if_pos ip] using inside⟩
      · have c:=lg i (mem_sdiff.mpr ⟨hi,ip⟩) x (by simpa only [h,if_neg ip] using inside)
        exact ((by decide:(1:L)≠2) (e.symm.trans c)).elim
    calc
      _ ≤ (Used R U f).card := card_le_card sub'
      _ ≤ ∑i∈U,(shift (R i) (f i)).card := card_biUnion_le
      _ = ∑_i∈U,3 := sum_congr rfl (fun i hi=>(card_map _).trans (cards i (sub hi)))
      _ = 3*n := by simp [us,Nat.mul_comm]
theorem six (three:Three) (R:I→Finset K) (T:Finset I) (tc:T.card=6)
    (cards:∀i∈T,(R i).card=3) (mono:∀i∈T,∃b:L,∀x∈R i,lane x=b) :
    ∃h:I→K,Apart R T h ∧ Toroidal54Execute.occ (Used R T h) 0=0 ∧
                          Toroidal54Execute.occ (Used R T h) 1 ≤ 9 := reserve three R T 3 (by decide) tc cards mono

end Toroidal54Confined

namespace ToroidalSide18Seven
open Finset ToroidalThreeHorizontal
abbrev G := Fin 18
abbrev D := Fin 8

def gap (d : D) : G := Fin.ofNat 18 (d.val+1+(if d.val < 5 then 0 else 1))
def digit (w : ℕ) (i : Fin 7) : ℕ := w >>> (8*i.val)
def rankOf (w : ℕ) (i : Fin 7) : D := Fin.ofNat 8 (digit w i >>> 5)
def start (w : ℕ) (i : Fin 7) : G := Fin.ofNat 18 (digit w i%32)
def point (w : ℕ) (j : Fin 14) : G :=
  let i:=Fin.ofNat 7 j.val
  if j.val < 7 then start w i else start w i+gap (rankOf w i)
def supply (w : ℕ) (d : D) : ℕ := (univ.filter (fun i=> rankOf w i=d)).card
def valid (w : ℕ) : Bool := decide (List.ofFn (point w)).Nodup
def audit : List (List ℕ) → List ℕ → Bool
  | [],[] => true
  | v::vs,w::ws => decide (List.ofFn (supply w)=v) && valid w && audit vs ws
  | _,_ => false

def parts : ℕ → ℕ → List (List ℕ)
  | 0,s => if s=0 then [[]] else []
  | n+1,s => (List.range (s+1)).flatMap (fun a=>(parts n (s-a)).map (a::·))

theorem parts_mem (v : List ℕ) : v∈parts v.length v.sum := by
  induction v with
  | nil => decide
  | cons a l ih =>
    simp only [List.length_cons,List.sum_cons,parts,List.mem_flatMap]
    exact ⟨a,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨l,by simpa using ih,rfl⟩⟩

theorem audit_sound {vs : List (List ℕ)} {ws : List ℕ} (ok : audit vs ws=true) :
    ∀v∈vs,∃w, List.ofFn (supply w)=v ∧ Function.Injective (point w) := by
  induction vs generalizing ws with
  | nil => simp
  | cons v vs ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨ex,rest⟩:=Bool.and_eq_true_iff.mp ok
      obtain ⟨cv,good⟩:=Bool.and_eq_true_iff.mp ex
      intro y hy
      rcases List.mem_cons.mp hy with rfl|later
      · exact ⟨w,of_decide_eq_true cv,List.nodup_ofFn.mp (of_decide_eq_true good)⟩
      · exact ih rest y later

private theorem normalize : ∀u v:G,u≠v → (u-v).val≠6 → (u-v).val≠12 →
    ∃d:D,v=u+gap d ∨ u=v+gap d := by decide +kernel

private theorem positions (w : ℕ) (i : Fin 7) (z : G)
    (hit : z∈shift ({0,gap (rankOf w i)}:Finset G) (start w i)) :
    ∃a:Fin 14,Fin.ofNat 7 a.val=i ∧ point w a=z := by
  obtain ⟨b,hb,e⟩:=mem_map.mp hit
  change b+start w i=z at e
  have small:=i.isLt
  rcases mem_insert.mp hb with zero|last
  · let a:Fin 14:=⟨i.val,by omega⟩
    have id : Fin.ofNat 7 a.val=i := Fin.ext (Nat.mod_eq_of_lt small)
    refine ⟨a,id,?_⟩
    simpa [point,a,small,id,zero] using e
  · let a:Fin 14:=⟨i.val+7,by omega⟩
    have id : Fin.ofNat 7 a.val=i := Fin.ext (by change (i.val+7)%7=i.val; simp [Nat.mod_eq_of_lt small])
    refine ⟨a,id,?_⟩
    have h:a.val ≥ 7 := by dsimp [a];omega
    simp only [point,if_neg (Nat.not_lt_of_ge h),id]
    simpa [mem_singleton.mp last,add_comm] using e

/-- A finite occupancy record supplies enough disjoint slots for arbitrary
row labels, including multiplicities of identical gaps. -/
theorem of_cover (cover : ∀v∈parts 8 7,∃w,List.ofFn (supply w)=v ∧ Function.Injective (point w))
    {I : Type*} [DecidableEq I] (s : Finset I) (R : I → Finset G) (small : s.card ≤ 7)
    (pairs : ∀i∈s,(R i).card=2)
    (good : ∀i∈s,∀a∈R i,∀b∈R i,a≠b → (a-b).val≠6 ∧ (a-b).val≠12) :
    ToroidalLinkedPairs.joint R s := by
  classical
  have norm (i : I) : ∃d:D,∃o:G, i∈s → shift (R i) o=({0,gap d}:Finset G) := by
    by_cases hi:i∈s
    · obtain ⟨a,b,ne,ab⟩:=card_eq_two.mp (pairs i hi)
      have eq := good i hi a (ab ▸ mem_insert_self a _) b (ab ▸ mem_insert_of_mem (mem_singleton_self b)) ne
      obtain ⟨d,e|e⟩:=normalize a b ne eq.1 eq.2
      · refine ⟨d,-a,fun _=>?_⟩
        rw [ab,e];ext z
        simp [shift,Equiv.toEmbedding_apply,add_comm,add_left_comm]
      · refine ⟨d,-b,fun _=>?_⟩
        rw [ab,e];ext z
        simp [shift,Equiv.toEmbedding_apply,add_comm,add_left_comm,or_comm]
    · exact ⟨0,0,fun h=>(hi h).elim⟩
  choose k o same using norm
  let used (d:D):=s.filter (fun i=> k i=d)
  let demand (d:D):=(used d).card+if d=0 then 7-s.card else 0
  have mass : (∑d:D,(used d).card)=s.card := by
    simpa [used] using sum_card_fiberwise_eq_card_filter s (univ : Finset D) k
  have length : (List.ofFn demand).length=8 := by simp
  have total : (List.ofFn demand).sum=7 := by
    rw [List.sum_ofFn]
    simp only [demand,sum_add_distrib,mass]
    simp [small]
  have mem:=parts_mem (List.ofFn demand)
  rw [length,total] at mem
  obtain ⟨w,eq,inject⟩:=cover _ mem
  have cap (d:D) : (used d).card ≤ supply w d := by
    have e:=List.ofFn_injective eq
    have t:=congrFun e d
    change supply w d=(used d).card+_ at t
    omega
  let avail (d:D):=univ.filter (fun j:Fin 7=> rankOf w j=d)
  have chooseSlots (d:D) : ∃f:used d ↪ Fin 7, Set.range f⊆(avail d : Set _) :=
    Function.Embedding.exists_of_card_le_finset (by simpa [avail,supply] using cap d)
  choose f ff using chooseSlots
  let slot (i:I):Fin 7:=if hi:i∈s then f (k i) ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩ else 0
  have kind (i:I) (hi:i∈s) : rankOf w (slot i)=k i := by
    dsimp only [slot];rw [dif_pos hi]
    exact (mem_filter.mp (ff _ ⟨_,rfl⟩)).2
  have castSlot (i:I) (hi:i∈s) (d:D) (e:k i=d) :
      slot i=f d ⟨i,mem_filter.mpr ⟨hi,e⟩⟩ := by
    subst d;dsimp only [slot];rw [dif_pos hi]
  have slots : Set.InjOn slot (s : Set I) := by
    intro i hi j hj eq
    have sameKind : k i=k j := (kind i hi).symm.trans ((congrArg (rankOf w) eq).trans (kind j hj))
    let a:used (k j):=⟨i,mem_filter.mpr ⟨hi,sameKind⟩⟩
    let b:used (k j):=⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩
    have left : slot i=f (k j) a := castSlot i hi (k j) sameKind
    have right : slot j=f (k j) b := castSlot j hj (k j) rfl
    exact congrArg Subtype.val ((f _).injective (left.symm.trans (eq.trans right)))
  refine ⟨fun i=> o i+start w (slot i),?_⟩
  intro i hi j hj ne
  rw [←ToroidalLinkedPairs.shift_twice,←ToroidalLinkedPairs.shift_twice,same i hi,same j hj,←kind i hi,←kind j hj]
  apply disjoint_left.mpr
  intro z iz jz
  obtain ⟨a,aa,ea⟩:=positions w (slot i) z iz
  obtain ⟨b,bb,eb⟩:=positions w (slot j) z jz
  have eq:=inject (ea.trans eb.symm)
  exact ne (slots hi hj (aa.symm.trans ((congrArg (fun z:Fin 14=> Fin.ofNat 7 z.val) eq).trans bb)))

end ToroidalSide18Seven

namespace ToroidalSide18Seven
def prefixCover (pre : List ℕ) (k s : ℕ) : Prop :=
  ∀v∈parts k s,∃w,List.ofFn (supply w)=pre++v ∧ Function.Injective (point w)
theorem prefix_of_audit {pre : List ℕ} {k s : ℕ} {ws : List ℕ}
    (h : audit ((parts k s).map (pre++·)) ws=true) : prefixCover pre k s := by
  intro v hv
  exact audit_sound h _ (List.mem_map.mpr ⟨v,hv,rfl⟩)
theorem prefix_step {pre : List ℕ} {k s : ℕ}
    (h : ∀ a:ℕ,a ≤ s → prefixCover (pre++[a]) k (s-a)) : prefixCover pre (k+1) s := by
  intro v hv
  obtain ⟨a,ha,hs⟩:=List.mem_flatMap.mp hv
  obtain ⟨t,ht,rfl⟩:=List.mem_map.mp hs
  simpa only [List.append_assoc,List.singleton_append] using
    h a (by have := List.mem_range.mp ha; omega) t ht
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node000000 : prefixCover [0,0,0,0,0,0] 2 7 := by
  apply prefix_of_audit (ws:=[0xe6e5e4e3e2e1e0,0xe6e5e4e3e2e1c0,0xe6e5e4e3e2c1c0,0xe6e5e4e3c2c1c0,0xe6e5e4c3c2c1c0,0xe6e5c4c3c2c1c0,0xe6c5c4c3c2c1c0,0xc6c5c4c3c2c1c0])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node000001 : prefixCover [0,0,0,0,0,1] 2 6 := by
  apply prefix_of_audit (ws:=[0xe6e5e4e3e2e1a0,0xe6e5e4e3e2c1a0,0xe6e5e4e3c2c1a0,0xe6e5e4c3c2c1a0,0xe6e5c4c3c2c1a0,0xe6c5c4c3c2c1a0,0xc6c5c4c3c2c1a0])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node000002 : prefixCover [0,0,0,0,0,2] 2 5 := by
  apply prefix_of_audit (ws:=[0xe6e5e4e3e2a1a0,0xe6e5e4e3c2a1a0,0xe6e5e4c3c2a1a0,0xe6e5c4c3c2a1a0,0xe6c5c4c3c2a1a0,0xc6c5c4c3c2a1a0])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node000003 : prefixCover [0,0,0,0,0,3] 2 4 := by
  apply prefix_of_audit (ws:=[0xe6e5e4e3a2a1a0,0xe6e5e4c3a2a1a0,0xe6e5c4c3a2a1a0,0xe6c5c4c3a2a1a0,0xc6c5c4c3a2a1a0])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node000004 : prefixCover [0,0,0,0,0,4] 2 3 := by
  apply prefix_of_audit (ws:=[0xe6e5e4a3a2a1a0,0xe6e5c4a3a2a1a0,0xe6c5c4a3a2a1a0,0xc6c5c4a3a2a1a0])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node000005 : prefixCover [0,0,0,0,0,5] 2 2 := by
  apply prefix_of_audit (ws:=[0xe6e5a4a3a2a1a0,0xe6c5a4a3a2a1a0,0xc6c5a4a3a2a1a0])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node000006 : prefixCover [0,0,0,0,0,6] 2 1 := by
  apply prefix_of_audit (ws:=[0xe6a5a4a3a2a1a0,0xc6a5a4a3a2a1a0])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node000007 : prefixCover [0,0,0,0,0,7] 2 0 := by
  apply prefix_of_audit (ws:=[0xa6a5a4a3a2a1a0])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00001 : prefixCover [0,0,0,0,1] 3 6 := by
  apply prefix_of_audit (ws:=[0xe7e6e4e3e2e180,0xe7e6e4e3e2c180,0xe7e6e4e3c2c180,0xe7e6e4c3c2c180,0xe7e6c4c3c2c180,0xe7c6c4c3c2c180,0xc7c6c4c3c2c180,0xe7e6e4e3e2a180,0xe7e6e4e3c2a180,0xe7e6e4c3c2a180,0xe7e6c4c3c2a180,0xe7c6c4c3c2a180,0xc7c6c4c3c2a180,0xe7e6e4e3a2a180,0xe7e6e4c3a2a180,0xe7e6c4c3a2a180,0xe7c6c4c3a2a180,0xc7c6c4c3a2a180,0xe7e6e4a3a2a180,0xe7e6c4a3a2a180,0xe7c6c4a3a2a180,0xc7c6c4a3a2a180,0xe7e6a4a3a2a180,0xe7c6a4a3a2a180,0xc7c6a4a3a2a180,0xe7a6a4a3a2a180,0xc7a6a4a3a2a180,0xa7a6a4a3a2a180])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00002 : prefixCover [0,0,0,0,2] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e4e3e28180,0xe8e7e4e3c28180,0xe8e7e4c3c28180,0xe8e7c4c3c28180,0xe8c7c4c3c28180,0xc8c7c4c3c28180,0xe8e7e4e3a28180,0xe8e7e4c3a28180,0xe8e7c4c3a28180,0xe8c7c4c3a28180,0xc8c7c4c3a28180,0xe8e7e4a3a28180,0xe8e7c4a3a28180,0xe8c7c4a3a28180,0xc8c7c4a3a28180,0xe8e7a4a3a28180,0xe8c7a4a3a28180,0xc8c7a4a3a28180,0xe8a7a4a3a28180,0xc8a7a4a3a28180,0xa8a7a4a3a28180])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00003 : prefixCover [0,0,0,0,3] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e3e2848180,0xe7e4e2c9838180,0xe4e3c9c8828180,0xe4c9c8c3828180,0xc9c8c4c3828180,0xe8e4e3a9828180,0xe4e3c9a8828180,0xe4c9c8a3828180,0xc9c8c4a3828180,0xe8e4a9a3828180,0xe4c9a8a3828180,0xc9c8a4a3828180,0xe8a9a4a3828180,0xc9a8a4a3828180,0xa9a8a4a3828180])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00004 : prefixCover [0,0,0,0,4] 3 3 := by
  apply prefix_of_audit (ws:=[0xe8e4e389828180,0xe8e4c389828180,0xe3cec988828180,0xc9c4c388828180,0xe8e4a389828180,0xe3c8aa84828180,0xc8c3aa84828180,0xe4aaa983828180,0xc4aaa983828180,0xaaa9a483828180])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00005 : prefixCover [0,0,0,0,5] 3 2 := by
  apply prefix_of_audit (ws:=[0xe8e38a84828180,0xe4c98a83828180,0xc9c48a83828180,0xe4aa8983828180,0xc4aa8983828180,0xaaa48983828180])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00006 : prefixCover [0,0,0,0,6] 3 1 := by
  apply prefix_of_audit (ws:=[0xe48a8983828180,0xc48a8983828180,0xaa8b8483828180])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00007 : prefixCover [0,0,0,0,7] 3 0 := by
  apply prefix_of_audit (ws:=[0x8b8a8483828180])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00010 : prefixCover [0,0,0,1,0] 3 6 := by
  apply prefix_of_audit (ws:=[0xe7e6e5e3e2e160,0xe7e6e5e3e2c160,0xe7e6e5e3c2c160,0xe7e6e5c3c2c160,0xe7e6c5c3c2c160,0xe7c6c5c3c2c160,0xc7c6c5c3c2c160,0xe7e6e5e3e2a160,0xe7e6e5e3c2a160,0xe7e6e5c3c2a160,0xe7e6c5c3c2a160,0xe7c6c5c3c2a160,0xc7c6c5c3c2a160,0xe7e6e5e3a2a160,0xe7e6e5c3a2a160,0xe7e6c5c3a2a160,0xe7c6c5c3a2a160,0xc7c6c5c3a2a160,0xe7e6e5a3a2a160,0xe7e6c5a3a2a160,0xe7c6c5a3a2a160,0xc7c6c5a3a2a160,0xe7e6a5a3a2a160,0xe7c6a5a3a2a160,0xc7c6a5a3a2a160,0xe7a6a5a3a2a160,0xc7a6a5a3a2a160,0xa7a6a5a3a2a160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00011 : prefixCover [0,0,0,1,1] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e5e3e28160,0xe8e7e5e3c28160,0xe8e7e5c3c28160,0xe8e7c5c3c28160,0xe8c7c5c3c28160,0xc8c7c5c3c28160,0xe8e7e5e3a28160,0xe8e7e5c3a28160,0xe8e7c5c3a28160,0xe8c7c5c3a28160,0xc8c7c5c3a28160,0xe8e7e5a3a28160,0xe8e7c5a3a28160,0xe8c7c5a3a28160,0xc8c7c5a3a28160,0xe8e7a5a3a28160,0xe8c7a5a3a28160,0xc8c7a5a3a28160,0xe8a7a5a3a28160,0xc8a7a5a3a28160,0xa8a7a5a3a28160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00012 : prefixCover [0,0,0,1,2] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e3e2858160,0xe7e5e2c9838160,0xe5e3c9c8828160,0xe5c9c8c3828160,0xc9c8c5c3828160,0xe8e5e3a9828160,0xe5e3c9a8828160,0xe5c9c8a3828160,0xc9c8c5a3828160,0xe8e5a9a3828160,0xe5c9a8a3828160,0xc9c8a5a3828160,0xe8a9a5a3828160,0xc9a8a5a3828160,0xa9a8a5a3828160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00013 : prefixCover [0,0,0,1,3] 3 3 := by
  apply prefix_of_audit (ws:=[0xe8e5e38a828160,0xe5e3c988828160,0xe3c9c885828160,0xc9c8c385828160,0xe8e3a985828160,0xe3c9a885828160,0xc9c3a885828160,0xe5aaa983828160,0xc5aaa983828160,0xaaa9a583828160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00014 : prefixCover [0,0,0,1,4] 3 2 := by
  apply prefix_of_audit (ws:=[0xe8e38985828160,0xe5c98a83828160,0xc9c58a83828160,0xe5a98a83828160,0xc5aa8983828160,0xaaa58983828160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00015 : prefixCover [0,0,0,1,5] 3 1 := by
  apply prefix_of_audit (ws:=[0xe58b8a83828160,0xc98b8583828160,0xa98c8583828160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00016 : prefixCover [0,0,0,1,6] 3 0 := by
  apply prefix_of_audit (ws:=[0x8b898583828160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00020 : prefixCover [0,0,0,2,0] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e3e26160,0xe8e7e6e3c26160,0xe8e7e6c3c26160,0xe8e7c6c3c26160,0xe8c7c6c3c26160,0xc8c7c6c3c26160,0xe8e7e6e3a26160,0xe8e7e6c3a26160,0xe8e7c6c3a26160,0xe8c7c6c3a26160,0xc8c7c6c3a26160,0xe8e7e6a3a26160,0xe8e7c6a3a26160,0xe8c7c6a3a26160,0xc8c7c6a3a26160,0xe8e7a6a3a26160,0xe8c7a6a3a26160,0xc8c7a6a3a26160,0xe8a7a6a3a26160,0xc8a7a6a3a26160,0xa8a7a6a3a26160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00021 : prefixCover [0,0,0,2,1] 3 4 := by
  apply prefix_of_audit (ws:=[0xe7e6e3e2886160,0xe7e6e2c9836160,0xe6e3c9c8826160,0xe6c9c8c3826160,0xc9c8c6c3826160,0xe8e6e3a9826160,0xe8e6c3a9826160,0xe6c9c8a3826160,0xc9c8c6a3826160,0xe8e6a9a3826160,0xe8c6a9a3826160,0xc9c8a6a3826160,0xe8a9a6a3826160,0xc9a8a6a3826160,0xa9a8a6a3826160])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00022 : prefixCover [0,0,0,2,2] 3 3 := by
  apply prefix_of_audit (ws:=[0xe8e6e389826160,0xe6e3c988826160,0xe3c9c886826160,0xcdc9c886826160,0xe8e3a986826160,0xe3c9a886826160,0xc9c8a386826160,0xe6aaa983826160,0xc6aaa983826160,0xaaa9a683826160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00023 : prefixCover [0,0,0,2,3] 3 2 := by
  apply prefix_of_audit (ws:=[0xe8e38986826160,0xe6c98b83826160,0xc9c68a83826160,0xe6aa8983826160,0xd0aa8983826160,0xaaa98683826160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00024 : prefixCover [0,0,0,2,4] 3 1 := by
  apply prefix_of_audit (ws:=[0xe68b8983826160,0xc98a8683826160,0xaa898683826160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00025 : prefixCover [0,0,0,2,5] 3 0 := by
  apply prefix_of_audit (ws:=[0x8a898683826160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0003 : prefixCover [0,0,0,3] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e3e2666160,0xe8e3e2c7666160,0xe6e2c9c8636160,0xe3c9c8c7626160,0xc9c8c7c3626160,0xe8e6e2a9636160,0xe7e3c9a8626160,0xe3c9c8a7626160,0xc9c8c7a3626160,0xe8e3a9a7626160,0xe7c9a8a3626160,0xc9c8a7a3626160,0xe8a9a7a3626160,0xc9a8a7a3626160,0xa9a8a7a3626160,0xe8e7e389626160,0xe7e3c988626160,0xe7c9c388626160,0xc9c8c387626160,0xe7e3aa88626160,0xe8c3a987626160,0xc9c8a387626160,0xe8a9a387626160,0xc7aaa983626160,0xaaa9a783626160,0xe7e38988626160,0xe7c98a83626160,0xc9c78b83626160,0xe7aa8983626160,0xc7aa8983626160,0xaaa98783626160,0xe78a8983626160,0xc98a8783626160,0xaa898783626160,0x8a898783626160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0004 : prefixCover [0,0,0,4] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e369626160,0xe8e7c369626160,0xe3c9c867626160,0xcdc9c867626160,0xe8e3a967626160,0xe3c9a867626160,0xc9c8a367626160,0xe8a9a367626160,0xc9a8a367626160,0xaaa9a863626160,0xe8e38967626160,0xe3c98867626160,0xc9c88a63626160,0xe8a98a63626160,0xc8aa8963626160,0xaaa98863626160,0xe88a8963626160,0xc98a8863626160,0xaa898863626160,0x8a898863626160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0005 : prefixCover [0,0,0,5] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e36967626160,0xe3c86967626160,0xc9c86a63626160,0xe8a96a63626160,0xc8aa6963626160,0xaaa96863626160,0xe88a6963626160,0xc98a6863626160,0xaa896863626160,0x8a896863626160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0006 : prefixCover [0,0,0,6] 4 1 := by
  apply prefix_of_audit (ws:=[0xe86a6963626160,0xc96a6863626160,0xaa696863626160,0x8a696863626160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0007 : prefixCover [0,0,0,7] 4 0 := by
  apply prefix_of_audit (ws:=[0x6a696863626160])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00100 : prefixCover [0,0,1,0,0] 3 6 := by
  apply prefix_of_audit (ws:=[0xe7e6e5e4e2e140,0xe7e6e5e4e2c140,0xe7e6e5e4c2c140,0xe7e6e5c4c2c140,0xe7e6c5c4c2c140,0xe7c6c5c4c2c140,0xc7c6c5c4c2c140,0xe7e6e5e4e2a140,0xe7e6e5e4c2a140,0xe7e6e5c4c2a140,0xe7e6c5c4c2a140,0xe7c6c5c4c2a140,0xc7c6c5c4c2a140,0xe7e6e5e4a2a140,0xe7e6e5c4a2a140,0xe7e6c5c4a2a140,0xe7c6c5c4a2a140,0xc7c6c5c4a2a140,0xe7e6e5a4a2a140,0xe7e6c5a4a2a140,0xe7c6c5a4a2a140,0xc7c6c5a4a2a140,0xe7e6a5a4a2a140,0xe7c6a5a4a2a140,0xc7c6a5a4a2a140,0xe7a6a5a4a2a140,0xc7a6a5a4a2a140,0xa7a6a5a4a2a140])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00101 : prefixCover [0,0,1,0,1] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e5e4e28140,0xe8e7e5e4c28140,0xe8e7e5c4c28140,0xe8e7c5c4c28140,0xe8c7c5c4c28140,0xc8c7c5c4c28140,0xe8e7e5e4a28140,0xe8e7e5c4a28140,0xe8e7c5c4a28140,0xe8c7c5c4a28140,0xc8c7c5c4a28140,0xe8e7e5a4a28140,0xe8e7c5a4a28140,0xe8c7c5a4a28140,0xc8c7c5a4a28140,0xe8e7a5a4a28140,0xe8c7a5a4a28140,0xc8c7a5a4a28140,0xe8a7a5a4a28140,0xc8a7a5a4a28140,0xa8a7a5a4a28140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00102 : prefixCover [0,0,1,0,2] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e5e2848140,0xe8e7e5c2848140,0xe5e4c9c8828140,0xe5c9c8c4828140,0xc9c8c5c4828140,0xe8e5e4a9828140,0xe5e4c9a8828140,0xe5c9c8a4828140,0xc9c8c5a4828140,0xe8e5a9a4828140,0xe5c9a8a4828140,0xc9c8a5a4828140,0xe8a9a5a4828140,0xc9a8a5a4828140,0xa9a8a5a4828140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00103 : prefixCover [0,0,1,0,3] 3 3 := by
  apply prefix_of_audit (ws:=[0xe8e5e48a828140,0xe8e4cf89828140,0xe4c9c885828140,0xc9c8c485828140,0xe8e4a985828140,0xe5c8aa84828140,0xc8c5aa84828140,0xe5aaa884828140,0xc8aaa584828140,0xaaa8a584828140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00104 : prefixCover [0,0,1,0,4] 3 2 := by
  apply prefix_of_audit (ws:=[0xe8e58a84828140,0xe8c58a84828140,0xc8c58a84828140,0xe5aa8884828140,0xcfaa8884828140,0xaaa58884828140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00105 : prefixCover [0,0,1,0,5] 3 1 := by
  apply prefix_of_audit (ws:=[0xe88b8584828140,0xc88c8584828140,0xa88b8584828140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00106 : prefixCover [0,0,1,0,6] 3 0 := by
  apply prefix_of_audit (ws:=[0x8b888584828140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00110 : prefixCover [0,0,1,1,0] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e4e26140,0xe8e7e6e4c26140,0xe8e7e6c4c26140,0xe8e7c6c4c26140,0xe8c7c6c4c26140,0xc8c7c6c4c26140,0xe8e7e6e4a26140,0xe8e7e6c4a26140,0xe8e7c6c4a26140,0xe8c7c6c4a26140,0xc8c7c6c4a26140,0xe8e7e6a4a26140,0xe8e7c6a4a26140,0xe8c7c6a4a26140,0xc8c7c6a4a26140,0xe8e7a6a4a26140,0xe8c7a6a4a26140,0xc8c7a6a4a26140,0xe8a7a6a4a26140,0xc8a7a6a4a26140,0xa8a7a6a4a26140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00111 : prefixCover [0,0,1,1,1] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e2846140,0xe8e7e6c2846140,0xe6e4c9c8826140,0xe6c9c8c4826140,0xc9c8c6c4826140,0xe8e6e4a9826140,0xe8e6c4a9826140,0xe6c9c8a4826140,0xc9c8c6a4826140,0xe8e6a9a4826140,0xe8c6a9a4826140,0xc9c8a6a4826140,0xe8a9a6a4826140,0xc9a8a6a4826140,0xa9a8a6a4826140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00112 : prefixCover [0,0,1,1,2] 3 3 := by
  apply prefix_of_audit (ws:=[0xe8e6e489826140,0xe8e6c489826140,0xe4c9c886826140,0xc9c8c486826140,0xe8e4a986826140,0xe6c8aa84826140,0xc8c6aa84826140,0xe4a9a886826140,0xc8aaa684826140,0xaaa8a684826140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00113 : prefixCover [0,0,1,1,3] 3 2 := by
  apply prefix_of_audit (ws:=[0xe8e68b84826140,0xe8c68a84826140,0xc8c68a84826140,0xe6aa8884826140,0xc8aa8684826140,0xaaa88684826140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00114 : prefixCover [0,0,1,1,4] 3 1 := by
  apply prefix_of_audit (ws:=[0xe88a8684826140,0xc88a8684826140,0xaa888684826140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00115 : prefixCover [0,0,1,1,5] 3 0 := by
  apply prefix_of_audit (ws:=[0x8a888684826140])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0012 : prefixCover [0,0,1,2] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e4e2666140,0xe7e6e2c9646140,0xe7e6c9c2646140,0xe4c9c8c7626140,0xc9c8c7c4626140,0xe7e6e2aa646140,0xe7e4c9a8626140,0xe4c9c8a7626140,0xc9c8c7a4626140,0xe8e4a9a7626140,0xe7c9a8a4626140,0xc9c8a7a4626140,0xe8a9a7a4626140,0xc9a8a7a4626140,0xa9a8a7a4626140,0xe8e7e489626140,0xe8e7c489626140,0xe4c9c887626140,0xcec9c887626140,0xe8e4a987626140,0xe4c9a887626140,0xc8c7aa84626140,0xe7aaa884626140,0xc8aaa784626140,0xaaa8a784626140,0xe8e78a84626140,0xe8c78b84626140,0xd1c88a84626140,0xe7aa8884626140,0xc8aa8784626140,0xaaa88784626140,0xe88a8784626140,0xc88a8784626140,0xaa888784626140,0x8a888784626140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0013 : prefixCover [0,0,1,3] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e46a626140,0xe7e4c968626140,0xe4c9c867626140,0xc9c8c467626140,0xe8e4a967626140,0xe4c9a867626140,0xc9c4a867626140,0xe4a9a867626140,0xc7aaa964626140,0xaaa9a764626140,0xe8e48967626140,0xe7c98a64626140,0xc9c78b64626140,0xe7aa8964626140,0xc7aa8964626140,0xaaa98764626140,0xe78a8964626140,0xc98a8764626140,0xaa898764626140,0x8a898764626140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0014 : prefixCover [0,0,1,4] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e46a67626140,0xe7c96a64626140,0xc9c76a64626140,0xe7aa6964626140,0xc7aa6964626140,0xaaa96764626140,0xe78a6964626140,0xc98a6764626140,0xaa896764626140,0x8a896764626140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0015 : prefixCover [0,0,1,5] 4 1 := by
  apply prefix_of_audit (ws:=[0xe76a6964626140,0xc96a6764626140,0xaa696764626140,0x8a696764626140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0016 : prefixCover [0,0,1,6] 4 0 := by
  apply prefix_of_audit (ws:=[0x6a696764626140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00200 : prefixCover [0,0,2,0,0] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e5e24140,0xe8e7e6e5c24140,0xe8e7e6c5c24140,0xe8e7c6c5c24140,0xe8c7c6c5c24140,0xc8c7c6c5c24140,0xe8e7e6e5a24140,0xe8e7e6c5a24140,0xe8e7c6c5a24140,0xe8c7c6c5a24140,0xc8c7c6c5a24140,0xe8e7e6a5a24140,0xe8e7c6a5a24140,0xe8c7c6a5a24140,0xc8c7c6a5a24140,0xe8e7a6a5a24140,0xe8c7a6a5a24140,0xc8c7a6a5a24140,0xe8a7a6a5a24140,0xc8a7a6a5a24140,0xa8a7a6a5a24140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00201 : prefixCover [0,0,2,0,1] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e2854140,0xe8e7e2c6854140,0xe6e5c9c8824140,0xe6c9c8c5824140,0xc9c8c6c5824140,0xe8e6e5a9824140,0xe8e6c5a9824140,0xe6c9c8a5824140,0xc9c8c6a5824140,0xe8e6a9a5824140,0xe8c6a9a5824140,0xc9c8a6a5824140,0xe8a9a6a5824140,0xc9a8a6a5824140,0xa9a8a6a5824140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00202 : prefixCover [0,0,2,0,2] 3 3 := by
  apply prefix_of_audit (ws:=[0xe8e6e58b824140,0xe6e5c988824140,0xe6c9c885824140,0xc9c8c685824140,0xe8e6a985824140,0xe8c6a985824140,0xc9c8a685824140,0xe8a9a685824140,0xc9a8a685824140,0xa9a8a685824140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00203 : prefixCover [0,0,2,0,3] 3 2 := by
  apply prefix_of_audit (ws:=[0xe8e68985824140,0xe6c98885824140,0xc9c88685824140,0xe8a98685824140,0xc9a88685824140,0xa9a88685824140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00204 : prefixCover [0,0,2,0,4] 3 1 := by
  apply prefix_of_audit (ws:=[0xe8898685824140,0xc9888685824140,0xa9888685824140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node00205 : prefixCover [0,0,2,0,5] 3 0 := by
  apply prefix_of_audit (ws:=[0x89888685824140])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0021 : prefixCover [0,0,2,1] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e2654140,0xe8e7e6c2654140,0xe8e7c6c2654140,0xe5c9c8c7624140,0xc9c8c7c5624140,0xe8e7e2a6654140,0xe7e5c9a8624140,0xe7c9c5a8624140,0xc9c8c7a5624140,0xe7e5aaa8624140,0xe7c9a8a5624140,0xc9c8a7a5624140,0xe8a9a7a5624140,0xc9a8a7a5624140,0xa9a8a7a5624140,0xe8e7e58a624140,0xe7e5c988624140,0xe5c9c887624140,0xc9c8c785624140,0xe8e5a987624140,0xe7c9a885624140,0xc9c8a785624140,0xe8a9a785624140,0xc9a8a785624140,0xa9a8a785624140,0xe8e78985624140,0xe7c98885624140,0xc9c88785624140,0xe8a98785624140,0xc9a88785624140,0xa9a88785624140,0xe8898785624140,0xc9888785624140,0xa9888785624140,0x89888785624140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0022 : prefixCover [0,0,2,2] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e569624140,0xe7e5c968624140,0xe5c9c867624140,0xc9c8c567624140,0xe8e5a967624140,0xe5c9a867624140,0xc8c7aa65624140,0xe7aaa865624140,0xc8aaa765624140,0xaaa8a765624140,0xe8e78a65624140,0xe8c78b65624140,0xd1c88a65624140,0xe7aa8865624140,0xc8aa8765624140,0xaaa88765624140,0xe88a8765624140,0xc88a8765624140,0xaa888765624140,0x8a888765624140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0023 : prefixCover [0,0,2,3] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e76a65624140,0xe8c76a65624140,0xc8c76a65624140,0xe7aa6865624140,0xc8aa6765624140,0xaaa86765624140,0xe88a6765624140,0xc88a6765624140,0xaa886765624140,0x8a886765624140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0024 : prefixCover [0,0,2,4] 4 1 := by
  apply prefix_of_audit (ws:=[0xe86a6765624140,0xc86a6765624140,0xaa686765624140,0x8a686765624140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0025 : prefixCover [0,0,2,5] 4 0 := by
  apply prefix_of_audit (ws:=[0x6a686765624140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0030 : prefixCover [0,0,3,0] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e5e2464140,0xe7e6e2c9454140,0xe7e6c9c2454140,0xe7c9c6c2454140,0xc9c8c7c6424140,0xe7e6e2aa454140,0xe7e2c9a6454140,0xe6c9c8a7424140,0xc9c8c7a6424140,0xe8e6a9a7424140,0xe7c9a8a6424140,0xc9c8a7a6424140,0xe8a9a7a6424140,0xc9a8a7a6424140,0xa9a8a7a6424140,0xe8e7e689424140,0xe7e6c988424140,0xe6c9c887424140,0xc9c8c786424140,0xe8e6a987424140,0xe7c9a886424140,0xc9c8a786424140,0xe8a9a786424140,0xc9a8a786424140,0xa9a8a786424140,0xe8e78986424140,0xe7c98886424140,0xc9c88786424140,0xe8a98786424140,0xc9a88786424140,0xa9a88786424140,0xe8898786424140,0xc9888786424140,0xa9888786424140,0x89888786424140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0031 : prefixCover [0,0,3,1] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e669424140,0xe7e6c968424140,0xe6c9c867424140,0xc9c8c766424140,0xe8e6a967424140,0xe7c9a866424140,0xc9c8a766424140,0xe8a9a766424140,0xc9a8a766424140,0xa9a8a766424140,0xe8e78966424140,0xe7c98866424140,0xc9c88766424140,0xe8a98766424140,0xc9a88766424140,0xa9a88766424140,0xe8898766424140,0xc9888766424140,0xa9888766424140,0x89888766424140])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0032 : prefixCover [0,0,3,2] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e76966424140,0xe7c96866424140,0xc9c86766424140,0xe8a96766424140,0xc9a86766424140,0xa9a86766424140,0xe8896766424140,0xc9886766424140,0xa9886766424140,0x89886766424140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0033 : prefixCover [0,0,3,3] 4 1 := by
  apply prefix_of_audit (ws:=[0xe8696766424140,0xc9686766424140,0xa9686766424140,0x89686766424140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0034 : prefixCover [0,0,3,4] 4 0 := by
  apply prefix_of_audit (ws:=[0x69686766424140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node004 : prefixCover [0,0,4] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e649424140,0xe7e6c948424140,0xe6c9c847424140,0xc9c8c647424140,0xe8e6a947424140,0xe8c6a947424140,0xc8c7aa46424140,0xe7aaa846424140,0xc8aaa746424140,0xaaa8a746424140,0xe8e78a46424140,0xe8c78b46424140,0xd1c88a46424140,0xe7aa8846424140,0xc8aa8746424140,0xaaa88746424140,0xe88a8746424140,0xc88a8746424140,0xaa888746424140,0x8a888746424140,0xe8e76a46424140,0xe8c76a46424140,0xc8c76a46424140,0xe7aa6846424140,0xc8aa6746424140,0xaaa86746424140,0xe88a6746424140,0xc88a6746424140,0xaa886746424140,0x8a886746424140,0xe86a6746424140,0xc86a6746424140,0xaa686746424140,0x8a686746424140,0x6a686746424140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node005 : prefixCover [0,0,5] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e74a46424140,0xe8c74a46424140,0xc8c74a46424140,0xe7aa4846424140,0xc7aa4846424140,0xaaa74846424140,0xe88b4746424140,0xc88c4746424140,0xa88b4746424140,0x8b884746424140,0xe86b4746424140,0xc86b4746424140,0xa86c4746424140,0x8b684746424140,0x6b684746424140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node006 : prefixCover [0,0,6] 5 1 := by
  apply prefix_of_audit (ws:=[0xe84b4746424140,0xc84b4746424140,0xa84b4746424140,0x8c484746424140,0x6c484746424140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node007 : prefixCover [0,0,7] 5 0 := by
  apply prefix_of_audit (ws:=[0x4c484746424140])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01000 : prefixCover [0,1,0,0,0] 3 6 := by
  apply prefix_of_audit (ws:=[0xe7e6e5e4e3e120,0xe7e6e5e4e3c120,0xe7e6e5e4c3c120,0xe7e6e5c4c3c120,0xe7e6c5c4c3c120,0xe7c6c5c4c3c120,0xc7c6c5c4c3c120,0xe7e6e5e4e3a120,0xe7e6e5e4c3a120,0xe7e6e5c4c3a120,0xe7e6c5c4c3a120,0xe7c6c5c4c3a120,0xc7c6c5c4c3a120,0xe7e6e5e4a3a120,0xe7e6e5c4a3a120,0xe7e6c5c4a3a120,0xe7c6c5c4a3a120,0xc7c6c5c4a3a120,0xe7e6e5a4a3a120,0xe7e6c5a4a3a120,0xe7c6c5a4a3a120,0xc7c6c5a4a3a120,0xe7e6a5a4a3a120,0xe7c6a5a4a3a120,0xc7c6a5a4a3a120,0xe7a6a5a4a3a120,0xc7a6a5a4a3a120,0xa7a6a5a4a3a120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01001 : prefixCover [0,1,0,0,1] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e5e4e38120,0xe8e7e5e4c38120,0xe8e7e5c4c38120,0xe8e7c5c4c38120,0xe8c7c5c4c38120,0xc8c7c5c4c38120,0xe8e7e5e4a38120,0xe8e7e5c4a38120,0xe8e7c5c4a38120,0xe8c7c5c4a38120,0xc8c7c5c4a38120,0xe8e7e5a4a38120,0xe8e7c5a4a38120,0xe8c7c5a4a38120,0xc8c7c5a4a38120,0xe8e7a5a4a38120,0xe8c7a5a4a38120,0xc8c7a5a4a38120,0xe8a7a5a4a38120,0xc8a7a5a4a38120,0xa8a7a5a4a38120])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01002 : prefixCover [0,1,0,0,2] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e5e3848120,0xe7e5e4c9838120,0xe7e5c9c4838120,0xe7c9c5c4838120,0xc9c7c5c4838120,0xe7e5e4aa838120,0xe7e5c9a4838120,0xe7c9c5a4838120,0xc9c7c5a4838120,0xe7e5aaa4838120,0xe7c9a5a4838120,0xc9c7a5a4838120,0xe7aaa5a4838120,0xc9a7a5a4838120,0xa9a7a5a4838120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01003 : prefixCover [0,1,0,0,3] 3 3 := by
  apply prefix_of_audit (ws:=[0xe7e5e48a838120,0xe7e4c985838120,0xe7c9c485838120,0xc9c7c485838120,0xe7e5aa84838120,0xe7c5aa84838120,0xc7c5aa84838120,0xe7aaa584838120,0xc7aaa584838120,0xaaa7a584838120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01004 : prefixCover [0,1,0,0,4] 3 2 := by
  apply prefix_of_audit (ws:=[0xe7e58a84838120,0xe7c58a84838120,0xd1c58a84838120,0xe5aa8784838120,0xc5aa8784838120,0xb0aa8784838120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01005 : prefixCover [0,1,0,0,5] 3 1 := by
  apply prefix_of_audit (ws:=[0xe78c8584838120,0xc78b8584838120,0xa78b8584838120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01006 : prefixCover [0,1,0,0,6] 3 0 := by
  apply prefix_of_audit (ws:=[0x8b878584838120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01010 : prefixCover [0,1,0,1,0] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e4e36120,0xe8e7e6e4c36120,0xe8e7e6c4c36120,0xe8e7c6c4c36120,0xe8c7c6c4c36120,0xc8c7c6c4c36120,0xe8e7e6e4a36120,0xe8e7e6c4a36120,0xe8e7c6c4a36120,0xe8c7c6c4a36120,0xc8c7c6c4a36120,0xe8e7e6a4a36120,0xe8e7c6a4a36120,0xe8c7c6a4a36120,0xc8c7c6a4a36120,0xe8e7a6a4a36120,0xe8c7a6a4a36120,0xc8c7a6a4a36120,0xe8a7a6a4a36120,0xc8a7a6a4a36120,0xa8a7a6a4a36120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01011 : prefixCover [0,1,0,1,1] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e3846120,0xe7e6e4c9836120,0xe7e6c9c4836120,0xe7c9c6c4836120,0xc9c7c6c4836120,0xe7e6e4aa836120,0xe7e6c9a4836120,0xe7c9c6a4836120,0xc9c7c6a4836120,0xe7e6aaa4836120,0xe7c9a6a4836120,0xc9c7a6a4836120,0xe7aaa6a4836120,0xc9a7a6a4836120,0xa9a7a6a4836120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01012 : prefixCover [0,1,0,1,2] 3 3 := by
  apply prefix_of_audit (ws:=[0xe7e6e489836120,0xe7e4c986836120,0xe7c9c486836120,0xc9c7c486836120,0xe7e6aa84836120,0xe7c6aa84836120,0xc7c6aa84836120,0xe7aaa684836120,0xc7aaa684836120,0xaaa7a684836120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01013 : prefixCover [0,1,0,1,3] 3 2 := by
  apply prefix_of_audit (ws:=[0xe7e68c84836120,0xe7c68a84836120,0xd1c68a84836120,0xe7aa8684836120,0xc7aa8684836120,0xaaa78684836120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01014 : prefixCover [0,1,0,1,4] 3 1 := by
  apply prefix_of_audit (ws:=[0xe78a8684836120,0xd18a8684836120,0xaa878684836120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01015 : prefixCover [0,1,0,1,5] 3 0 := by
  apply prefix_of_audit (ws:=[0x8a878684836120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0102 : prefixCover [0,1,0,2] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e4e3666120,0xe7e6e3c9646120,0xe6e4c9c8636120,0xe6c9c8c4636120,0xc9c8c6c4636120,0xe8e6e4a9636120,0xe8e6c4a9636120,0xe6c9c8a4636120,0xc9c8c6a4636120,0xe8e6a9a4636120,0xe8c6a9a4636120,0xc9c8a6a4636120,0xe8a9a6a4636120,0xc9a8a6a4636120,0xa9a8a6a4636120,0xe8e6e489636120,0xe8e6c489636120,0xe4c9c886636120,0xc9c8c486636120,0xe8e4a986636120,0xe6c8aa84636120,0xc8c6aa84636120,0xe4a9a886636120,0xc8aaa684636120,0xaaa8a684636120,0xe8e68b84636120,0xe8c68a84636120,0xc8c68a84636120,0xe6aa8884636120,0xc8aa8684636120,0xaaa88684636120,0xe88a8684636120,0xc88a8684636120,0xaa888684636120,0x8a888684636120])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0103 : prefixCover [0,1,0,3] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e6e46a636120,0xe6e4c968636120,0xe4c9c866636120,0xc9c8c466636120,0xe8e4a966636120,0xe4c9a866636120,0xc9c8a466636120,0xe6aaa964636120,0xc6aaa964636120,0xaaa9a664636120,0xe8e48966636120,0xe6c98b64636120,0xc9c68a64636120,0xe6aa8964636120,0xd0aa8964636120,0xaaa98664636120,0xe68b8964636120,0xc98a8664636120,0xaa898664636120,0x8a898664636120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0104 : prefixCover [0,1,0,4] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e46b66636120,0xe6c96a64636120,0xd0c96a64636120,0xe6aa6964636120,0xc6aa6964636120,0xa9a66a64636120,0xe68b6964636120,0xc98b6664636120,0xa98c6664636120,0x8b896664636120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0105 : prefixCover [0,1,0,5] 4 1 := by
  apply prefix_of_audit (ws:=[0xe66a6964636120,0xc96b6664636120,0xa96b6664636120,0x8b696664636120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0106 : prefixCover [0,1,0,6] 4 0 := by
  apply prefix_of_audit (ws:=[0x6b696664636120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01100 : prefixCover [0,1,1,0,0] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e5e34120,0xe8e7e6e5c34120,0xe8e7e6c5c34120,0xe8e7c6c5c34120,0xe8c7c6c5c34120,0xc8c7c6c5c34120,0xe8e7e6e5a34120,0xe8e7e6c5a34120,0xe8e7c6c5a34120,0xe8c7c6c5a34120,0xc8c7c6c5a34120,0xe8e7e6a5a34120,0xe8e7c6a5a34120,0xe8c7c6a5a34120,0xc8c7c6a5a34120,0xe8e7a6a5a34120,0xe8c7a6a5a34120,0xc8c7a6a5a34120,0xe8a7a6a5a34120,0xc8a7a6a5a34120,0xa8a7a6a5a34120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01101 : prefixCover [0,1,1,0,1] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e3854120,0xe7e6e5c9834120,0xe7e6c9c5834120,0xe7c9c6c5834120,0xc9c7c6c5834120,0xe7e6e5aa834120,0xe7e6c9a5834120,0xe7c9c6a5834120,0xc9c7c6a5834120,0xe7e6aaa5834120,0xe7c9a6a5834120,0xc9c7a6a5834120,0xe7aaa6a5834120,0xc9a7a6a5834120,0xa9a7a6a5834120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01102 : prefixCover [0,1,1,0,2] 3 3 := by
  apply prefix_of_audit (ws:=[0xe7e6e58c834120,0xe7e6c985834120,0xe7c9c685834120,0xc9c7c685834120,0xe7e5aa86834120,0xe7c9a685834120,0xc9c7a685834120,0xe6a9a785834120,0xc9a7a685834120,0xa9a7a685834120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01103 : prefixCover [0,1,1,0,3] 3 2 := by
  apply prefix_of_audit (ws:=[0xe7e68985834120,0xe7c98685834120,0xc9c78685834120,0xe6a98785834120,0xc9a78685834120,0xa9a78685834120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01104 : prefixCover [0,1,1,0,4] 3 1 := by
  apply prefix_of_audit (ws:=[0xe7898685834120,0xc9878685834120,0xa9878685834120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node01105 : prefixCover [0,1,1,0,5] 3 0 := by
  apply prefix_of_audit (ws:=[0x89878685834120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0111 : prefixCover [0,1,1,1] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e3654120,0xe8e7e6c3654120,0xe6e5c9c8634120,0xe6c9c8c5634120,0xc9c8c6c5634120,0xe8e6e5a9634120,0xe8e6c5a9634120,0xe6c9c8a5634120,0xc9c8c6a5634120,0xe8e6a9a5634120,0xe8c6a9a5634120,0xc9c8a6a5634120,0xe8a9a6a5634120,0xc9a8a6a5634120,0xa9a8a6a5634120,0xe8e6e58b634120,0xe6e5c988634120,0xe6c9c885634120,0xc9c8c685634120,0xe8e6a985634120,0xe8c6a985634120,0xc9c8a685634120,0xe8a9a685634120,0xc9a8a685634120,0xa9a8a685634120,0xe8e68985634120,0xe6c98885634120,0xc9c88685634120,0xe8a98685634120,0xc9a88685634120,0xa9a88685634120,0xe8898685634120,0xc9888685634120,0xa9888685634120,0x89888685634120])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0112 : prefixCover [0,1,1,2] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e6e569634120,0xe6e5c968634120,0xe5c9c866634120,0xc9c8c566634120,0xe8e5a966634120,0xe6c8aa65634120,0xc8c6aa65634120,0xe8a9a566634120,0xc8aaa665634120,0xaaa8a665634120,0xe8e68b65634120,0xe8c68a65634120,0xc8c68a65634120,0xe6aa8865634120,0xc8aa8665634120,0xaaa88665634120,0xe88a8665634120,0xc88a8665634120,0xaa888665634120,0x8a888665634120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0113 : prefixCover [0,1,1,3] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e66a65634120,0xe6c86a65634120,0xc8c66b65634120,0xe6aa6865634120,0xc6aa6865634120,0xaaa66865634120,0xe88b6665634120,0xc88c6665634120,0xa88b6665634120,0x8b886665634120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0114 : prefixCover [0,1,1,4] 4 1 := by
  apply prefix_of_audit (ws:=[0xe86b6665634120,0xc86b6665634120,0xa86c6665634120,0x8b686665634120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0115 : prefixCover [0,1,1,5] 4 0 := by
  apply prefix_of_audit (ws:=[0x6b686665634120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0120 : prefixCover [0,1,2,0] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e5e3464120,0xe7e6e3c9454120,0xe7e6c9c3454120,0xe5c9c8c7434120,0xc9c8c7c5434120,0xe7e6e3aa454120,0xe7e5c9a8434120,0xe7c9c5a8434120,0xc9c8c7a5434120,0xe7e5aaa8434120,0xe7c9a8a5434120,0xc9c8a7a5434120,0xe8a9a7a5434120,0xc9a8a7a5434120,0xa9a8a7a5434120,0xe8e7e58a434120,0xe7e5c988434120,0xe5c9c887434120,0xc9c8c785434120,0xe8e5a987434120,0xe7c9a885434120,0xc9c8a785434120,0xe8a9a785434120,0xc9a8a785434120,0xa9a8a785434120,0xe8e78985434120,0xe7c98885434120,0xc9c88785434120,0xe8a98785434120,0xc9a88785434120,0xa9a88785434120,0xe8898785434120,0xc9888785434120,0xa9888785434120,0x89888785434120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0121 : prefixCover [0,1,2,1] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e569434120,0xe7e5c968434120,0xe5c9c867434120,0xc9c8c567434120,0xe8e5a967434120,0xe5c9a867434120,0xc8c7aa65434120,0xe7aaa865434120,0xc8aaa765434120,0xaaa8a765434120,0xe8e78a65434120,0xe8c78b65434120,0xd1c88a65434120,0xe7aa8865434120,0xc8aa8765434120,0xaaa88765434120,0xe88a8765434120,0xc88a8765434120,0xaa888765434120,0x8a888765434120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0122 : prefixCover [0,1,2,2] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e76a65434120,0xe8c76a65434120,0xc8c76a65434120,0xe7aa6865434120,0xc8aa6765434120,0xaaa86765434120,0xe88a6765434120,0xc88a6765434120,0xaa886765434120,0x8a886765434120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0123 : prefixCover [0,1,2,3] 4 1 := by
  apply prefix_of_audit (ws:=[0xe86a6765434120,0xc86a6765434120,0xaa686765434120,0x8a686765434120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0124 : prefixCover [0,1,2,4] 4 0 := by
  apply prefix_of_audit (ws:=[0x6a686765434120])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node013 : prefixCover [0,1,3] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e549434120,0xe7e5c948434120,0xe5c9c847434120,0xc9c8c547434120,0xe8e5a947434120,0xe5c9a847434120,0xc9c8a547434120,0xe8a9a547434120,0xc7aaa945434120,0xaaa9a745434120,0xe8e58b47434120,0xe7c98a45434120,0xc9c78b45434120,0xe7aa8945434120,0xc7aa8945434120,0xaaa98745434120,0xe78a8945434120,0xc98a8745434120,0xaa898745434120,0x8a898745434120,0xe8e56947434120,0xe7c96a45434120,0xc9c76a45434120,0xe7aa6945434120,0xc7aa6945434120,0xaaa96745434120,0xe78a6945434120,0xc98a6745434120,0xaa896745434120,0x8a896745434120,0xe76a6945434120,0xc96a6745434120,0xaa696745434120,0x8a696745434120,0x6a696745434120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node014 : prefixCover [0,1,4] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e54947434120,0xe7c94a45434120,0xc9c74a45434120,0xe7aa4945434120,0xc7aa4945434120,0xaaa74945434120,0xe78a4945434120,0xc98b4745434120,0xa98c4745434120,0x8b894745434120,0xe76a4945434120,0xc96b4745434120,0xa96b4745434120,0x8b694745434120,0x6b694745434120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node015 : prefixCover [0,1,5] 5 1 := by
  apply prefix_of_audit (ws:=[0xe74a4945434120,0xc94b4745434120,0xa94b4745434120,0x8b494745434120,0x6b494745434120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node016 : prefixCover [0,1,6] 5 0 := by
  apply prefix_of_audit (ws:=[0x4b494745434120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node02000 : prefixCover [0,2,0,0,0] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e5e42120,0xe8e7e6e5c42120,0xe8e7e6c5c42120,0xe8e7c6c5c42120,0xe8c7c6c5c42120,0xc8c7c6c5c42120,0xe8e7e6e5a42120,0xe8e7e6c5a42120,0xe8e7c6c5a42120,0xe8c7c6c5a42120,0xc8c7c6c5a42120,0xe8e7e6a5a42120,0xe8e7c6a5a42120,0xe8c7c6a5a42120,0xc8c7c6a5a42120,0xe8e7a6a5a42120,0xe8c7a6a5a42120,0xc8c7a6a5a42120,0xe8a7a6a5a42120,0xc8a7a6a5a42120,0xa8a7a6a5a42120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node02001 : prefixCover [0,2,0,0,1] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e5842120,0xe8e7e6c5842120,0xe8e7c6c5842120,0xe8c7c6c5842120,0xc8c7c6c5842120,0xe8e7e6a5842120,0xe8e7c6a5842120,0xe8c7c6a5842120,0xc8c7c6a5842120,0xe8e7a6a5842120,0xe8c7a6a5842120,0xc8c7a6a5842120,0xe8a7a6a5842120,0xc8a7a6a5842120,0xa8a7a6a5842120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node02002 : prefixCover [0,2,0,0,2] 3 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e685842120,0xe8e7c685842120,0xe8c7c685842120,0xc8c7c685842120,0xe8e7a685842120,0xe8c7a685842120,0xc8c7a685842120,0xe8a7a685842120,0xc8a7a685842120,0xa8a7a685842120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node02003 : prefixCover [0,2,0,0,3] 3 2 := by
  apply prefix_of_audit (ws:=[0xe8e78685842120,0xe8c78685842120,0xc8c78685842120,0xe8a78685842120,0xc8a78685842120,0xa8a78685842120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node02004 : prefixCover [0,2,0,0,4] 3 1 := by
  apply prefix_of_audit (ws:=[0xe8878685842120,0xc8878685842120,0xa8878685842120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node02005 : prefixCover [0,2,0,0,5] 3 0 := by
  apply prefix_of_audit (ws:=[0x88878685842120])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0201 : prefixCover [0,2,0,1] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e4652120,0xe7e6e5c9642120,0xe7e6c9c5642120,0xe7c9c6c5642120,0xc9c7c6c5642120,0xe7e6e5aa642120,0xe7e6c9a5642120,0xe7c9c6a5642120,0xc9c7c6a5642120,0xe7e6aaa5642120,0xe7c9a6a5642120,0xc9c7a6a5642120,0xe7aaa6a5642120,0xc9a7a6a5642120,0xa9a7a6a5642120,0xe7e6e58c642120,0xe7e6c985642120,0xe7c9c685642120,0xc9c7c685642120,0xe7e5aa86642120,0xe7c9a685642120,0xc9c7a685642120,0xe6a9a785642120,0xc9a7a685642120,0xa9a7a685642120,0xe7e68985642120,0xe7c98685642120,0xc9c78685642120,0xe6a98785642120,0xc9a78685642120,0xa9a78685642120,0xe7898685642120,0xc9878685642120,0xa9878685642120,0x89878685642120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0202 : prefixCover [0,2,0,2] 4 3 := by
  apply prefix_of_audit (ws:=[0xe7e6e569642120,0xe7e5c966642120,0xe7c9c566642120,0xc9c7c566642120,0xe7e6aa65642120,0xe7c6aa65642120,0xc7c6aa65642120,0xe7aaa665642120,0xc7aaa665642120,0xaaa7a665642120,0xe7e68c65642120,0xe7c68a65642120,0xd1c68a65642120,0xe7aa8665642120,0xc7aa8665642120,0xaaa78665642120,0xe78a8665642120,0xd18a8665642120,0xaa878665642120,0x8a878665642120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0203 : prefixCover [0,2,0,3] 4 2 := by
  apply prefix_of_audit (ws:=[0xe7e66a65642120,0xe6d16a65642120,0xd0c76a65642120,0xe6aa6765642120,0xc6aa6765642120,0xaaa66765642120,0xe78c6665642120,0xc78b6665642120,0xa78b6665642120,0x8b876665642120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0204 : prefixCover [0,2,0,4] 4 1 := by
  apply prefix_of_audit (ws:=[0xe76b6665642120,0xd16b6665642120,0xa76b6665642120,0x8c676665642120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0205 : prefixCover [0,2,0,5] 4 0 := by
  apply prefix_of_audit (ws:=[0x6c676665642120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0210 : prefixCover [0,2,1,0] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e5e4462120,0xe7e6e4c9452120,0xe6e5c9c8442120,0xe6c9c8c5442120,0xc9c8c6c5442120,0xe8e6e5a9442120,0xe8e6c5a9442120,0xe6c9c8a5442120,0xc9c8c6a5442120,0xe8e6a9a5442120,0xe8c6a9a5442120,0xc9c8a6a5442120,0xe8a9a6a5442120,0xc9a8a6a5442120,0xa9a8a6a5442120,0xe8e6e58b442120,0xe6e5c988442120,0xe6c9c885442120,0xc9c8c685442120,0xe8e6a985442120,0xe8c6a985442120,0xc9c8a685442120,0xe8a9a685442120,0xc9a8a685442120,0xa9a8a685442120,0xe8e68985442120,0xe6c98885442120,0xc9c88685442120,0xe8a98685442120,0xc9a88685442120,0xa9a88685442120,0xe8898685442120,0xc9888685442120,0xa9888685442120,0x89888685442120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0211 : prefixCover [0,2,1,1] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e6e569442120,0xe6e5c968442120,0xe5c9c866442120,0xc9c8c566442120,0xe8e5a966442120,0xe6c8aa65442120,0xc8c6aa65442120,0xe8a9a566442120,0xc8aaa665442120,0xaaa8a665442120,0xe8e68b65442120,0xe8c68a65442120,0xc8c68a65442120,0xe6aa8865442120,0xc8aa8665442120,0xaaa88665442120,0xe88a8665442120,0xc88a8665442120,0xaa888665442120,0x8a888665442120])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0212 : prefixCover [0,2,1,2] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e66a65442120,0xe6c86a65442120,0xc8c66b65442120,0xe6aa6865442120,0xc6aa6865442120,0xaaa66865442120,0xe88b6665442120,0xc88c6665442120,0xa88b6665442120,0x8b886665442120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0213 : prefixCover [0,2,1,3] 4 1 := by
  apply prefix_of_audit (ws:=[0xe86b6665442120,0xc86b6665442120,0xa86c6665442120,0x8b686665442120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0214 : prefixCover [0,2,1,4] 4 0 := by
  apply prefix_of_audit (ws:=[0x6b686665442120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node022 : prefixCover [0,2,2] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e6e549442120,0xe6e5c948442120,0xe6c9c548442120,0xc9c6c548442120,0xe6e5a948442120,0xe5c8aa46442120,0xc8c5aa46442120,0xe6aaa945442120,0xc6aaa945442120,0xaaa9a645442120,0xe8e58a46442120,0xe6c98b45442120,0xc9c68a45442120,0xe6aa8945442120,0xd0aa8945442120,0xaaa98645442120,0xe68b8945442120,0xc98a8645442120,0xaa898645442120,0x8a898645442120,0xe8e56b46442120,0xe6c96a45442120,0xd0c96a45442120,0xe6aa6945442120,0xc6aa6945442120,0xa9a66a45442120,0xe68b6945442120,0xc98b6645442120,0xa98c6645442120,0x8b896645442120,0xe66a6945442120,0xc96b6645442120,0xa96b6645442120,0x8b696645442120,0x6b696645442120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node023 : prefixCover [0,2,3] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e54a46442120,0xe6c94a45442120,0xc9c64a45442120,0xe6aa4945442120,0xc6aa4945442120,0xaaa64945442120,0xe68b4945442120,0xc68a4945442120,0xaa8b4645442120,0x8b8a4645442120,0xe66a4945442120,0xd06a4945442120,0xaa6b4645442120,0x8b6a4645442120,0x6b6a4645442120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node024 : prefixCover [0,2,4] 5 1 := by
  apply prefix_of_audit (ws:=[0xe64a4945442120,0xc64a4945442120,0xaa4b4645442120,0x8b4a4645442120,0x6b4a4645442120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node025 : prefixCover [0,2,5] 5 0 := by
  apply prefix_of_audit (ws:=[0x4b4a4645442120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0300 : prefixCover [0,3,0,0] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e6e5e4272120,0xe7e5e4c9262120,0xe6e4c9c8252120,0xe5c9c8c7242120,0xc9c8c7c5242120,0xe8e6e4a9252120,0xe7e5c9a8242120,0xe7c9c5a8242120,0xc9c8c7a5242120,0xe7e5aaa8242120,0xe7c9a8a5242120,0xc9c8a7a5242120,0xe8a9a7a5242120,0xc9a8a7a5242120,0xa9a8a7a5242120,0xe8e7e58a242120,0xe7e5c988242120,0xe5c9c887242120,0xc9c8c785242120,0xe8e5a987242120,0xe7c9a885242120,0xc9c8a785242120,0xe8a9a785242120,0xc9a8a785242120,0xa9a8a785242120,0xe8e78985242120,0xe7c98885242120,0xc9c88785242120,0xe8a98785242120,0xc9a88785242120,0xa9a88785242120,0xe8898785242120,0xc9888785242120,0xa9888785242120,0x89888785242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0301 : prefixCover [0,3,0,1] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e569242120,0xe7e5c968242120,0xe5c9c867242120,0xc9c8c567242120,0xe8e5a967242120,0xe5c9a867242120,0xc8c7aa65242120,0xe7aaa865242120,0xc8aaa765242120,0xaaa8a765242120,0xe8e78a65242120,0xe8c78b65242120,0xd1c88a65242120,0xe7aa8865242120,0xc8aa8765242120,0xaaa88765242120,0xe88a8765242120,0xc88a8765242120,0xaa888765242120,0x8a888765242120])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0302 : prefixCover [0,3,0,2] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e76a65242120,0xe8c76a65242120,0xc8c76a65242120,0xe7aa6865242120,0xc8aa6765242120,0xaaa86765242120,0xe88a6765242120,0xc88a6765242120,0xaa886765242120,0x8a886765242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0303 : prefixCover [0,3,0,3] 4 1 := by
  apply prefix_of_audit (ws:=[0xe86a6765242120,0xc86a6765242120,0xaa686765242120,0x8a686765242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node0304 : prefixCover [0,3,0,4] 4 0 := by
  apply prefix_of_audit (ws:=[0x6a686765242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node031 : prefixCover [0,3,1] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e549242120,0xe7e5c948242120,0xe5c9c847242120,0xc9c8c547242120,0xe8e5a947242120,0xe5c9a847242120,0xc9c8a547242120,0xe8a9a547242120,0xc7aaa945242120,0xaaa9a745242120,0xe8e58b47242120,0xe7c98a45242120,0xc9c78b45242120,0xe7aa8945242120,0xc7aa8945242120,0xaaa98745242120,0xe78a8945242120,0xc98a8745242120,0xaa898745242120,0x8a898745242120,0xe8e56947242120,0xe7c96a45242120,0xc9c76a45242120,0xe7aa6945242120,0xc7aa6945242120,0xaaa96745242120,0xe78a6945242120,0xc98a6745242120,0xaa896745242120,0x8a896745242120,0xe76a6945242120,0xc96a6745242120,0xaa696745242120,0x8a696745242120,0x6a696745242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node032 : prefixCover [0,3,2] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e54947242120,0xe7c94a45242120,0xc9c74a45242120,0xe7aa4945242120,0xc7aa4945242120,0xaaa74945242120,0xe78a4945242120,0xc98b4745242120,0xa98c4745242120,0x8b894745242120,0xe76a4945242120,0xc96b4745242120,0xa96b4745242120,0x8b694745242120,0x6b694745242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node033 : prefixCover [0,3,3] 5 1 := by
  apply prefix_of_audit (ws:=[0xe74a4945242120,0xc94b4745242120,0xa94b4745242120,0x8b494745242120,0x6b494745242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node034 : prefixCover [0,3,4] 5 0 := by
  apply prefix_of_audit (ws:=[0x4b494745242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node040 : prefixCover [0,4,0] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e529242120,0xe7e5c928242120,0xe7c9c528242120,0xc9c7c528242120,0xe8e7a529242120,0xe5c8aa27242120,0xc8c5aa27242120,0xe5aaa827242120,0xc8aaa527242120,0xaaa9a825242120,0xe8e58a27242120,0xe8c58a27242120,0xc9c88a25242120,0xe8a98a25242120,0xc8aa8925242120,0xaaa98825242120,0xe88a8925242120,0xc98a8825242120,0xaa898825242120,0x8a898825242120,0xe8e56b27242120,0xe8c56a27242120,0xc9c86a25242120,0xe8a96a25242120,0xc8aa6925242120,0xaaa96825242120,0xe88a6925242120,0xc98a6825242120,0xaa896825242120,0x8a896825242120,0xe86a6925242120,0xc96a6825242120,0xaa696825242120,0x8a696825242120,0x6a696825242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node041 : prefixCover [0,4,1] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e54a27242120,0xe5c84a27242120,0xc9c84a25242120,0xe8a94a25242120,0xc8aa4925242120,0xaaa94825242120,0xe88a4925242120,0xc98a4825242120,0xaa894825242120,0x8a894825242120,0xe86a4925242120,0xc96a4825242120,0xaa694825242120,0x8a694825242120,0x6a694825242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node042 : prefixCover [0,4,2] 5 1 := by
  apply prefix_of_audit (ws:=[0xe84a4925242120,0xc94a4825242120,0xaa494825242120,0x8a494825242120,0x6a494825242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node043 : prefixCover [0,4,3] 5 0 := by
  apply prefix_of_audit (ws:=[0x4a494825242120])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node05 : prefixCover [0,5] 6 2 := by
  apply prefix_of_audit (ws:=[0xe8e52a27242120,0xe8c52a27242120,0xc9c82a25242120,0xe8a92a25242120,0xc8aa2925242120,0xaaa82925242120,0xe88a2925242120,0xc98b2825242120,0xa98c2825242120,0x8b892825242120,0xe86a2925242120,0xc96b2825242120,0xa96b2825242120,0x8b692825242120,0x6b692825242120,0xe84a2925242120,0xc94b2825242120,0xa94b2825242120,0x8b492825242120,0x6b492825242120,0x4b492825242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node06 : prefixCover [0,6] 6 1 := by
  apply prefix_of_audit (ws:=[0xe82a2925242120,0xc92b2825242120,0xa92b2825242120,0x8c292825242120,0x6c292825242120,0x4c292825242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node07 : prefixCover [0,7] 6 0 := by
  apply prefix_of_audit (ws:=[0x2c292825242120])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10000 : prefixCover [1,0,0,0,0] 3 6 := by
  apply prefix_of_audit (ws:=[0xe7e6e5e4e3e200,0xe7e6e5e4e3c200,0xe7e6e5e4c3c200,0xe7e6e5c4c3c200,0xe7e6c5c4c3c200,0xe7c6c5c4c3c200,0xc7c6c5c4c3c200,0xe7e6e5e4e3a200,0xe7e6e5e4c3a200,0xe7e6e5c4c3a200,0xe7e6c5c4c3a200,0xe7c6c5c4c3a200,0xc7c6c5c4c3a200,0xe7e6e5e4a3a200,0xe7e6e5c4a3a200,0xe7e6c5c4a3a200,0xe7c6c5c4a3a200,0xc7c6c5c4a3a200,0xe7e6e5a4a3a200,0xe7e6c5a4a3a200,0xe7c6c5a4a3a200,0xc7c6c5a4a3a200,0xe7e6a5a4a3a200,0xe7c6a5a4a3a200,0xc7c6a5a4a3a200,0xe7a6a5a4a3a200,0xc7a6a5a4a3a200,0xa7a6a5a4a3a200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10001 : prefixCover [1,0,0,0,1] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e6e5e4e38200,0xe8e6e5e4c38200,0xe8e6e5c4c38200,0xe8e6c5c4c38200,0xe8c6c5c4c38200,0xc8c6c5c4c38200,0xe8e6e5e4a38200,0xe8e6e5c4a38200,0xe8e6c5c4a38200,0xe8c6c5c4a38200,0xc8c6c5c4a38200,0xe8e6e5a4a38200,0xe8e6c5a4a38200,0xe8c6c5a4a38200,0xc8c6c5a4a38200,0xe8e6a5a4a38200,0xe8c6a5a4a38200,0xc8c6a5a4a38200,0xe8a6a5a4a38200,0xc8a6a5a4a38200,0xa8a6a5a4a38200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10002 : prefixCover [1,0,0,0,2] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e6e5e3848200,0xe6e5e4c9838200,0xe6e5c9c4838200,0xe6c9c5c4838200,0xc9c6c5c4838200,0xe6e5e4a9838200,0xe6e5c9a4838200,0xe6c9c5a4838200,0xc9c6c5a4838200,0xe6e5a9a4838200,0xe6c9a5a4838200,0xc9c6a5a4838200,0xe6a9a5a4838200,0xc9a6a5a4838200,0xa9a6a5a4838200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10003 : prefixCover [1,0,0,0,3] 3 3 := by
  apply prefix_of_audit (ws:=[0xe6e5e48b838200,0xe6e4c985838200,0xe6c9c485838200,0xc9c6c485838200,0xe6e5aa84838200,0xe6c5aa84838200,0xc6c5aa84838200,0xe6aaa584838200,0xc6aaa584838200,0xaaa6a584838200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10004 : prefixCover [1,0,0,0,4] 3 2 := by
  apply prefix_of_audit (ws:=[0xe6e58b84838200,0xe5d08a84838200,0xc6c58a84838200,0xe5aa8684838200,0xc5aa8684838200,0xaaa58684838200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10005 : prefixCover [1,0,0,0,5] 3 1 := by
  apply prefix_of_audit (ws:=[0xe68b8584838200,0xc68b8584838200,0xa68b8584838200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10006 : prefixCover [1,0,0,0,6] 3 0 := by
  apply prefix_of_audit (ws:=[0x8c868584838200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10010 : prefixCover [1,0,0,1,0] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e5e4e36200,0xe8e7e5e4c36200,0xe8e7e5c4c36200,0xe8e7c5c4c36200,0xe8c7c5c4c36200,0xc8c7c5c4c36200,0xe8e7e5e4a36200,0xe8e7e5c4a36200,0xe8e7c5c4a36200,0xe8c7c5c4a36200,0xc8c7c5c4a36200,0xe8e7e5a4a36200,0xe8e7c5a4a36200,0xe8c7c5a4a36200,0xc8c7c5a4a36200,0xe8e7a5a4a36200,0xe8c7a5a4a36200,0xc8c7a5a4a36200,0xe8a7a5a4a36200,0xc8a7a5a4a36200,0xa8a7a5a4a36200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10011 : prefixCover [1,0,0,1,1] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e5e3846200,0xe7e5e4c9836200,0xe7e5c9c4836200,0xe7c9c5c4836200,0xc9c7c5c4836200,0xe7e5e4aa836200,0xe7e5c9a4836200,0xe7c9c5a4836200,0xc9c7c5a4836200,0xe7e5aaa4836200,0xe7c9a5a4836200,0xc9c7a5a4836200,0xe7aaa5a4836200,0xc9a7a5a4836200,0xa9a7a5a4836200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10012 : prefixCover [1,0,0,1,2] 3 3 := by
  apply prefix_of_audit (ws:=[0xe7e5e48a836200,0xe7e4c985836200,0xe7c9c485836200,0xc9c7c485836200,0xe7e5aa84836200,0xe7c5aa84836200,0xc7c5aa84836200,0xe7aaa584836200,0xc7aaa584836200,0xaaa7a584836200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10013 : prefixCover [1,0,0,1,3] 3 2 := by
  apply prefix_of_audit (ws:=[0xe7e58a84836200,0xe7c58a84836200,0xd1c58a84836200,0xe5aa8784836200,0xc5aa8784836200,0xb0aa8784836200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10014 : prefixCover [1,0,0,1,4] 3 1 := by
  apply prefix_of_audit (ws:=[0xe78c8584836200,0xc78b8584836200,0xa78b8584836200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10015 : prefixCover [1,0,0,1,5] 3 0 := by
  apply prefix_of_audit (ws:=[0x8b878584836200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1002 : prefixCover [1,0,0,2] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e4e3656200,0xe7e5e3c9646200,0xe5e4c9c8636200,0xe5c9c8c4636200,0xc9c8c5c4636200,0xe8e5e4a9636200,0xe5e4c9a8636200,0xe5c9c8a4636200,0xc9c8c5a4636200,0xe8e5a9a4636200,0xe5c9a8a4636200,0xc9c8a5a4636200,0xe8a9a5a4636200,0xc9a8a5a4636200,0xa9a8a5a4636200,0xe8e5e48a636200,0xe8e4cf89636200,0xe4c9c885636200,0xc9c8c485636200,0xe8e4a985636200,0xe5c8aa84636200,0xc8c5aa84636200,0xe5aaa884636200,0xc8aaa584636200,0xaaa8a584636200,0xe8e58a84636200,0xe8c58a84636200,0xc8c58a84636200,0xe5aa8884636200,0xcfaa8884636200,0xaaa58884636200,0xe88b8584636200,0xc88c8584636200,0xa88b8584636200,0x8b888584636200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1003 : prefixCover [1,0,0,3] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e5e46b636200,0xe5e4c968636200,0xe4cfc968636200,0xcec9c568636200,0xe5e4a968636200,0xe4c8aa65636200,0xc8c4aa65636200,0xe5aaa964636200,0xc5aaa964636200,0xaaa9a564636200,0xe8e48a65636200,0xe5c98a64636200,0xc9c58a64636200,0xe5a98a64636200,0xc5aa8964636200,0xaaa58964636200,0xe58b8a64636200,0xc98b8564636200,0xa98c8564636200,0x8b898564636200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1004 : prefixCover [1,0,0,4] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e46a65636200,0xe5c96b64636200,0xc9c56a64636200,0xe5aa6964636200,0xcfaa6964636200,0xaaa56964636200,0xe58a6964636200,0xcf8b6964636200,0xaa8b6564636200,0x8b8a6564636200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1005 : prefixCover [1,0,0,5] 4 1 := by
  apply prefix_of_audit (ws:=[0xe56b6964636200,0xcf6a6964636200,0xaa6b6564636200,0x8b6a6564636200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1006 : prefixCover [1,0,0,6] 4 0 := by
  apply prefix_of_audit (ws:=[0x6b6a6564636200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10100 : prefixCover [1,0,1,0,0] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e4e34200,0xe8e7e6e4c34200,0xe8e7e6c4c34200,0xe8e7c6c4c34200,0xe8c7c6c4c34200,0xc8c7c6c4c34200,0xe8e7e6e4a34200,0xe8e7e6c4a34200,0xe8e7c6c4a34200,0xe8c7c6c4a34200,0xc8c7c6c4a34200,0xe8e7e6a4a34200,0xe8e7c6a4a34200,0xe8c7c6a4a34200,0xc8c7c6a4a34200,0xe8e7a6a4a34200,0xe8c7a6a4a34200,0xc8c7a6a4a34200,0xe8a7a6a4a34200,0xc8a7a6a4a34200,0xa8a7a6a4a34200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10101 : prefixCover [1,0,1,0,1] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e3844200,0xe7e6e4c9834200,0xe7e6c9c4834200,0xe7c9c6c4834200,0xc9c7c6c4834200,0xe7e6e4aa834200,0xe7e6c9a4834200,0xe7c9c6a4834200,0xc9c7c6a4834200,0xe7e6aaa4834200,0xe7c9a6a4834200,0xc9c7a6a4834200,0xe7aaa6a4834200,0xc9a7a6a4834200,0xa9a7a6a4834200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10102 : prefixCover [1,0,1,0,2] 3 3 := by
  apply prefix_of_audit (ws:=[0xe7e6e489834200,0xe7e4c986834200,0xe7c9c486834200,0xc9c7c486834200,0xe7e6aa84834200,0xe7c6aa84834200,0xc7c6aa84834200,0xe7aaa684834200,0xc7aaa684834200,0xaaa7a684834200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10103 : prefixCover [1,0,1,0,3] 3 2 := by
  apply prefix_of_audit (ws:=[0xe7e68c84834200,0xe7c68a84834200,0xd1c68a84834200,0xe7aa8684834200,0xc7aa8684834200,0xaaa78684834200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10104 : prefixCover [1,0,1,0,4] 3 1 := by
  apply prefix_of_audit (ws:=[0xe78a8684834200,0xd18a8684834200,0xaa878684834200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node10105 : prefixCover [1,0,1,0,5] 3 0 := by
  apply prefix_of_audit (ws:=[0x8a878684834200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1011 : prefixCover [1,0,1,1] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e4e3664200,0xe7e6e3c9644200,0xe6e4c9c8634200,0xe6c9c8c4634200,0xc9c8c6c4634200,0xe8e6e4a9634200,0xe8e6c4a9634200,0xe6c9c8a4634200,0xc9c8c6a4634200,0xe8e6a9a4634200,0xe8c6a9a4634200,0xc9c8a6a4634200,0xe8a9a6a4634200,0xc9a8a6a4634200,0xa9a8a6a4634200,0xe8e6e489634200,0xe8e6c489634200,0xe4c9c886634200,0xc9c8c486634200,0xe8e4a986634200,0xe6c8aa84634200,0xc8c6aa84634200,0xe4a9a886634200,0xc8aaa684634200,0xaaa8a684634200,0xe8e68b84634200,0xe8c68a84634200,0xc8c68a84634200,0xe6aa8884634200,0xc8aa8684634200,0xaaa88684634200,0xe88a8684634200,0xc88a8684634200,0xaa888684634200,0x8a888684634200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1012 : prefixCover [1,0,1,2] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e6e46a634200,0xe6e4c968634200,0xe4c9c866634200,0xc9c8c466634200,0xe8e4a966634200,0xe4c9a866634200,0xc9c8a466634200,0xe6aaa964634200,0xc6aaa964634200,0xaaa9a664634200,0xe8e48966634200,0xe6c98b64634200,0xc9c68a64634200,0xe6aa8964634200,0xd0aa8964634200,0xaaa98664634200,0xe68b8964634200,0xc98a8664634200,0xaa898664634200,0x8a898664634200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1013 : prefixCover [1,0,1,3] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e46b66634200,0xe6c96a64634200,0xd0c96a64634200,0xe6aa6964634200,0xc6aa6964634200,0xa9a66a64634200,0xe68b6964634200,0xc98b6664634200,0xa98c6664634200,0x8b896664634200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1014 : prefixCover [1,0,1,4] 4 1 := by
  apply prefix_of_audit (ws:=[0xe66a6964634200,0xc96b6664634200,0xa96b6664634200,0x8b696664634200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1015 : prefixCover [1,0,1,5] 4 0 := by
  apply prefix_of_audit (ws:=[0x6b696664634200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1020 : prefixCover [1,0,2,0] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e4e3464200,0xe8e7e4c3464200,0xe6e3c9c8444200,0xe4c9c8c7434200,0xc9c8c7c4434200,0xe8e6e3a9444200,0xe7e4c9a8434200,0xe4c9c8a7434200,0xc9c8c7a4434200,0xe8e4a9a7434200,0xe7c9a8a4434200,0xc9c8a7a4434200,0xe8a9a7a4434200,0xc9a8a7a4434200,0xa9a8a7a4434200,0xe8e7e489434200,0xe8e7c489434200,0xe4c9c887434200,0xcec9c887434200,0xe8e4a987434200,0xe4c9a887434200,0xc8c7aa84434200,0xe7aaa884434200,0xc8aaa784434200,0xaaa8a784434200,0xe8e78a84434200,0xe8c78b84434200,0xd1c88a84434200,0xe7aa8884434200,0xc8aa8784434200,0xaaa88784434200,0xe88a8784434200,0xc88a8784434200,0xaa888784434200,0x8a888784434200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1021 : prefixCover [1,0,2,1] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e46a434200,0xe7e4c968434200,0xe4c9c867434200,0xc9c8c467434200,0xe8e4a967434200,0xe4c9a867434200,0xc9c4a867434200,0xe4a9a867434200,0xc7aaa964434200,0xaaa9a764434200,0xe8e48967434200,0xe7c98a64434200,0xc9c78b64434200,0xe7aa8964434200,0xc7aa8964434200,0xaaa98764434200,0xe78a8964434200,0xc98a8764434200,0xaa898764434200,0x8a898764434200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1022 : prefixCover [1,0,2,2] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e46a67434200,0xe7c96a64434200,0xc9c76a64434200,0xe7aa6964434200,0xc7aa6964434200,0xaaa96764434200,0xe78a6964434200,0xc98a6764434200,0xaa896764434200,0x8a896764434200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1023 : prefixCover [1,0,2,3] 4 1 := by
  apply prefix_of_audit (ws:=[0xe76a6964434200,0xc96a6764434200,0xaa696764434200,0x8a696764434200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1024 : prefixCover [1,0,2,4] 4 0 := by
  apply prefix_of_audit (ws:=[0x6a696764434200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node103 : prefixCover [1,0,3] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e449434200,0xe7e4c948434200,0xe4c9c847434200,0xc9c8c447434200,0xe8e4a947434200,0xe4c9a847434200,0xc9c8a447434200,0xe8a9a447434200,0xc9a8a447434200,0xaaa9a844434200,0xe8e48947434200,0xe8c48947434200,0xc9c88a44434200,0xe8a98a44434200,0xc8aa8944434200,0xaaa98844434200,0xe88a8944434200,0xc98a8844434200,0xaa898844434200,0x8a898844434200,0xe8e46b47434200,0xe4c96847434200,0xc9c86a44434200,0xe8a96a44434200,0xc8aa6944434200,0xaaa96844434200,0xe88a6944434200,0xc98a6844434200,0xaa896844434200,0x8a896844434200,0xe86a6944434200,0xc96a6844434200,0xaa696844434200,0x8a696844434200,0x6a696844434200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node104 : prefixCover [1,0,4] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e44947434200,0xe4c94847434200,0xc9c84a44434200,0xe8a94a44434200,0xc8aa4944434200,0xaaa94844434200,0xe88a4944434200,0xc98a4844434200,0xaa894844434200,0x8a894844434200,0xe86a4944434200,0xc96a4844434200,0xaa694844434200,0x8a694844434200,0x6a694844434200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node105 : prefixCover [1,0,5] 5 1 := by
  apply prefix_of_audit (ws:=[0xe84a4944434200,0xc94a4844434200,0xaa494844434200,0x8a494844434200,0x6a494844434200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node106 : prefixCover [1,0,6] 5 0 := by
  apply prefix_of_audit (ws:=[0x4a494844434200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node11000 : prefixCover [1,1,0,0,0] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e5e32200,0xe8e7e6e5c32200,0xe8e7e6c5c32200,0xe8e7c6c5c32200,0xe8c7c6c5c32200,0xc8c7c6c5c32200,0xe8e7e6e5a32200,0xe8e7e6c5a32200,0xe8e7c6c5a32200,0xe8c7c6c5a32200,0xc8c7c6c5a32200,0xe8e7e6a5a32200,0xe8e7c6a5a32200,0xe8c7c6a5a32200,0xc8c7c6a5a32200,0xe8e7a6a5a32200,0xe8c7a6a5a32200,0xc8c7a6a5a32200,0xe8a7a6a5a32200,0xc8a7a6a5a32200,0xa8a7a6a5a32200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node11001 : prefixCover [1,1,0,0,1] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e3852200,0xe7e6e5c9832200,0xe7e6c9c5832200,0xe7c9c6c5832200,0xc9c7c6c5832200,0xe7e6e5aa832200,0xe7e6c9a5832200,0xe7c9c6a5832200,0xc9c7c6a5832200,0xe7e6aaa5832200,0xe7c9a6a5832200,0xc9c7a6a5832200,0xe7aaa6a5832200,0xc9a7a6a5832200,0xa9a7a6a5832200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node11002 : prefixCover [1,1,0,0,2] 3 3 := by
  apply prefix_of_audit (ws:=[0xe7e6e58c832200,0xe7e6c985832200,0xe7c9c685832200,0xc9c7c685832200,0xe7e5aa86832200,0xe7c9a685832200,0xc9c7a685832200,0xe6a9a785832200,0xc9a7a685832200,0xa9a7a685832200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node11003 : prefixCover [1,1,0,0,3] 3 2 := by
  apply prefix_of_audit (ws:=[0xe7e68985832200,0xe7c98685832200,0xc9c78685832200,0xe6a98785832200,0xc9a78685832200,0xa9a78685832200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node11004 : prefixCover [1,1,0,0,4] 3 1 := by
  apply prefix_of_audit (ws:=[0xe7898685832200,0xc9878685832200,0xa9878685832200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node11005 : prefixCover [1,1,0,0,5] 3 0 := by
  apply prefix_of_audit (ws:=[0x89878685832200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1101 : prefixCover [1,1,0,1] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e3652200,0xe8e7e6c3652200,0xe6e5c9c8632200,0xe6c9c8c5632200,0xc9c8c6c5632200,0xe8e6e5a9632200,0xe8e6c5a9632200,0xe6c9c8a5632200,0xc9c8c6a5632200,0xe8e6a9a5632200,0xe8c6a9a5632200,0xc9c8a6a5632200,0xe8a9a6a5632200,0xc9a8a6a5632200,0xa9a8a6a5632200,0xe8e6e58b632200,0xe6e5c988632200,0xe6c9c885632200,0xc9c8c685632200,0xe8e6a985632200,0xe8c6a985632200,0xc9c8a685632200,0xe8a9a685632200,0xc9a8a685632200,0xa9a8a685632200,0xe8e68985632200,0xe6c98885632200,0xc9c88685632200,0xe8a98685632200,0xc9a88685632200,0xa9a88685632200,0xe8898685632200,0xc9888685632200,0xa9888685632200,0x89888685632200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1102 : prefixCover [1,1,0,2] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e6e569632200,0xe6e5c968632200,0xe5c9c866632200,0xc9c8c566632200,0xe8e5a966632200,0xe6c8aa65632200,0xc8c6aa65632200,0xe8a9a566632200,0xc8aaa665632200,0xaaa8a665632200,0xe8e68b65632200,0xe8c68a65632200,0xc8c68a65632200,0xe6aa8865632200,0xc8aa8665632200,0xaaa88665632200,0xe88a8665632200,0xc88a8665632200,0xaa888665632200,0x8a888665632200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1103 : prefixCover [1,1,0,3] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e66a65632200,0xe6c86a65632200,0xc8c66b65632200,0xe6aa6865632200,0xc6aa6865632200,0xaaa66865632200,0xe88b6665632200,0xc88c6665632200,0xa88b6665632200,0x8b886665632200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1104 : prefixCover [1,1,0,4] 4 1 := by
  apply prefix_of_audit (ws:=[0xe86b6665632200,0xc86b6665632200,0xa86c6665632200,0x8b686665632200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1105 : prefixCover [1,1,0,5] 4 0 := by
  apply prefix_of_audit (ws:=[0x6b686665632200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1110 : prefixCover [1,1,1,0] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e5e3462200,0xe7e6e3c9452200,0xe7e6c9c3452200,0xe5c9c8c7432200,0xc9c8c7c5432200,0xe7e6e3aa452200,0xe7e5c9a8432200,0xe7c9c5a8432200,0xc9c8c7a5432200,0xe7e5aaa8432200,0xe7c9a8a5432200,0xc9c8a7a5432200,0xe8a9a7a5432200,0xc9a8a7a5432200,0xa9a8a7a5432200,0xe8e7e58a432200,0xe7e5c988432200,0xe5c9c887432200,0xc9c8c785432200,0xe8e5a987432200,0xe7c9a885432200,0xc9c8a785432200,0xe8a9a785432200,0xc9a8a785432200,0xa9a8a785432200,0xe8e78985432200,0xe7c98885432200,0xc9c88785432200,0xe8a98785432200,0xc9a88785432200,0xa9a88785432200,0xe8898785432200,0xc9888785432200,0xa9888785432200,0x89888785432200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1111 : prefixCover [1,1,1,1] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e569432200,0xe7e5c968432200,0xe5c9c867432200,0xc9c8c567432200,0xe8e5a967432200,0xe5c9a867432200,0xc8c7aa65432200,0xe7aaa865432200,0xc8aaa765432200,0xaaa8a765432200,0xe8e78a65432200,0xe8c78b65432200,0xd1c88a65432200,0xe7aa8865432200,0xc8aa8765432200,0xaaa88765432200,0xe88a8765432200,0xc88a8765432200,0xaa888765432200,0x8a888765432200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1112 : prefixCover [1,1,1,2] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e76a65432200,0xe8c76a65432200,0xc8c76a65432200,0xe7aa6865432200,0xc8aa6765432200,0xaaa86765432200,0xe88a6765432200,0xc88a6765432200,0xaa886765432200,0x8a886765432200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1113 : prefixCover [1,1,1,3] 4 1 := by
  apply prefix_of_audit (ws:=[0xe86a6765432200,0xc86a6765432200,0xaa686765432200,0x8a686765432200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1114 : prefixCover [1,1,1,4] 4 0 := by
  apply prefix_of_audit (ws:=[0x6a686765432200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node112 : prefixCover [1,1,2] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e549432200,0xe7e5c948432200,0xe5c9c847432200,0xc9c8c547432200,0xe8e5a947432200,0xe5c9a847432200,0xc9c8a547432200,0xe8a9a547432200,0xc7aaa945432200,0xaaa9a745432200,0xe8e58b47432200,0xe7c98a45432200,0xc9c78b45432200,0xe7aa8945432200,0xc7aa8945432200,0xaaa98745432200,0xe78a8945432200,0xc98a8745432200,0xaa898745432200,0x8a898745432200,0xe8e56947432200,0xe7c96a45432200,0xc9c76a45432200,0xe7aa6945432200,0xc7aa6945432200,0xaaa96745432200,0xe78a6945432200,0xc98a6745432200,0xaa896745432200,0x8a896745432200,0xe76a6945432200,0xc96a6745432200,0xaa696745432200,0x8a696745432200,0x6a696745432200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node113 : prefixCover [1,1,3] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e54947432200,0xe7c94a45432200,0xc9c74a45432200,0xe7aa4945432200,0xc7aa4945432200,0xaaa74945432200,0xe78a4945432200,0xc98b4745432200,0xa98c4745432200,0x8b894745432200,0xe76a4945432200,0xc96b4745432200,0xa96b4745432200,0x8b694745432200,0x6b694745432200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node114 : prefixCover [1,1,4] 5 1 := by
  apply prefix_of_audit (ws:=[0xe74a4945432200,0xc94b4745432200,0xa94b4745432200,0x8b494745432200,0x6b494745432200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node115 : prefixCover [1,1,5] 5 0 := by
  apply prefix_of_audit (ws:=[0x4b494745432200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1200 : prefixCover [1,2,0,0] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e6e5e3272200,0xe7e5e3c9262200,0xe6e3c9c8252200,0xe6c9c8c3252200,0xc9c8c7c6232200,0xe8e6e3a9252200,0xe8e6c3a9252200,0xe6c9c8a7232200,0xc9c8c7a6232200,0xe8e6a9a7232200,0xe7c9a8a6232200,0xc9c8a7a6232200,0xe8a9a7a6232200,0xc9a8a7a6232200,0xa9a8a7a6232200,0xe8e7e689232200,0xe7e6c988232200,0xe6c9c887232200,0xc9c8c786232200,0xe8e6a987232200,0xe7c9a886232200,0xc9c8a786232200,0xe8a9a786232200,0xc9a8a786232200,0xa9a8a786232200,0xe8e78986232200,0xe7c98886232200,0xc9c88786232200,0xe8a98786232200,0xc9a88786232200,0xa9a88786232200,0xe8898786232200,0xc9888786232200,0xa9888786232200,0x89888786232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1201 : prefixCover [1,2,0,1] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e669232200,0xe7e6c968232200,0xe6c9c867232200,0xc9c8c766232200,0xe8e6a967232200,0xe7c9a866232200,0xc9c8a766232200,0xe8a9a766232200,0xc9a8a766232200,0xa9a8a766232200,0xe8e78966232200,0xe7c98866232200,0xc9c88766232200,0xe8a98766232200,0xc9a88766232200,0xa9a88766232200,0xe8898766232200,0xc9888766232200,0xa9888766232200,0x89888766232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1202 : prefixCover [1,2,0,2] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e76966232200,0xe7c96866232200,0xc9c86766232200,0xe8a96766232200,0xc9a86766232200,0xa9a86766232200,0xe8896766232200,0xc9886766232200,0xa9886766232200,0x89886766232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1203 : prefixCover [1,2,0,3] 4 1 := by
  apply prefix_of_audit (ws:=[0xe8696766232200,0xc9686766232200,0xa9686766232200,0x89686766232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node1204 : prefixCover [1,2,0,4] 4 0 := by
  apply prefix_of_audit (ws:=[0x69686766232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node121 : prefixCover [1,2,1] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e649232200,0xe7e6c948232200,0xe6c9c847232200,0xc9c8c647232200,0xe8e6a947232200,0xe8c6a947232200,0xc8c7aa46232200,0xe7aaa846232200,0xc8aaa746232200,0xaaa8a746232200,0xe8e78a46232200,0xe8c78b46232200,0xd1c88a46232200,0xe7aa8846232200,0xc8aa8746232200,0xaaa88746232200,0xe88a8746232200,0xc88a8746232200,0xaa888746232200,0x8a888746232200,0xe8e76a46232200,0xe8c76a46232200,0xc8c76a46232200,0xe7aa6846232200,0xc8aa6746232200,0xaaa86746232200,0xe88a6746232200,0xc88a6746232200,0xaa886746232200,0x8a886746232200,0xe86a6746232200,0xc86a6746232200,0xaa686746232200,0x8a686746232200,0x6a686746232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node122 : prefixCover [1,2,2] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e74a46232200,0xe8c74a46232200,0xc8c74a46232200,0xe7aa4846232200,0xc7aa4846232200,0xaaa74846232200,0xe88b4746232200,0xc88c4746232200,0xa88b4746232200,0x8b884746232200,0xe86b4746232200,0xc86b4746232200,0xa86c4746232200,0x8b684746232200,0x6b684746232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node123 : prefixCover [1,2,3] 5 1 := by
  apply prefix_of_audit (ws:=[0xe84b4746232200,0xc84b4746232200,0xa84b4746232200,0x8c484746232200,0x6c484746232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node124 : prefixCover [1,2,4] 5 0 := by
  apply prefix_of_audit (ws:=[0x4c484746232200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node130 : prefixCover [1,3,0] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e629232200,0xe7e6c928232200,0xe7c9c628232200,0xc9c7c628232200,0xe8e7a629232200,0xe6c8aa27232200,0xc8c6aa27232200,0xe6a9a728232200,0xc7aaa926232200,0xaaa9a726232200,0xe8e68b27232200,0xe7c98a26232200,0xc9c78b26232200,0xe7aa8926232200,0xc7aa8926232200,0xaaa98726232200,0xe78a8926232200,0xc98a8726232200,0xaa898726232200,0x8a898726232200,0xe8e66a27232200,0xe7c96a26232200,0xc9c76a26232200,0xe7aa6926232200,0xc7aa6926232200,0xaaa96726232200,0xe78a6926232200,0xc98a6726232200,0xaa896726232200,0x8a896726232200,0xe76a6926232200,0xc96a6726232200,0xaa696726232200,0x8a696726232200,0x6a696726232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node131 : prefixCover [1,3,1] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e64a27232200,0xe7c94a26232200,0xc9c74a26232200,0xe7aa4926232200,0xc7aa4926232200,0xaaa74926232200,0xe78a4926232200,0xc98b4726232200,0xa98c4726232200,0x8b894726232200,0xe76a4926232200,0xc96b4726232200,0xa96b4726232200,0x8b694726232200,0x6b694726232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node132 : prefixCover [1,3,2] 5 1 := by
  apply prefix_of_audit (ws:=[0xe74a4926232200,0xc94b4726232200,0xa94b4726232200,0x8b494726232200,0x6b494726232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node133 : prefixCover [1,3,3] 5 0 := by
  apply prefix_of_audit (ws:=[0x4b494726232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node14 : prefixCover [1,4] 6 2 := by
  apply prefix_of_audit (ws:=[0xe8e62a27232200,0xe7c92a26232200,0xc9c72a26232200,0xe7aa2926232200,0xc7aa2926232200,0xaaa72926232200,0xe78a2926232200,0xd18a2926232200,0xaa8b2726232200,0x8b8a2726232200,0xe76a2926232200,0xc76a2926232200,0xaa6b2726232200,0x8b6a2726232200,0x6b6a2726232200,0xe74a2926232200,0xc74a2926232200,0xaa4b2726232200,0x8b4a2726232200,0x6b4a2726232200,0x4b4a2726232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node15 : prefixCover [1,5] 6 1 := by
  apply prefix_of_audit (ws:=[0xe72a2926232200,0xc72a2926232200,0xaa2b2726232200,0x8b2a2726232200,0x6b2a2726232200,0x4b2a2726232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node16 : prefixCover [1,6] 6 0 := by
  apply prefix_of_audit (ws:=[0x2b2a2726232200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node20000 : prefixCover [2,0,0,0,0] 3 5 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e5e40200,0xe8e7e6e5c40200,0xe8e7e6c5c40200,0xe8e7c6c5c40200,0xe8c7c6c5c40200,0xc8c7c6c5c40200,0xe8e7e6e5a40200,0xe8e7e6c5a40200,0xe8e7c6c5a40200,0xe8c7c6c5a40200,0xc8c7c6c5a40200,0xe8e7e6a5a40200,0xe8e7c6a5a40200,0xe8c7c6a5a40200,0xc8c7c6a5a40200,0xe8e7a6a5a40200,0xe8c7a6a5a40200,0xc8c7a6a5a40200,0xe8a7a6a5a40200,0xc8a7a6a5a40200,0xa8a7a6a5a40200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node20001 : prefixCover [2,0,0,0,1] 3 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e5840200,0xe8e7e6c5840200,0xe8e7c6c5840200,0xe8c7c6c5840200,0xc8c7c6c5840200,0xe8e7e6a5840200,0xe8e7c6a5840200,0xe8c7c6a5840200,0xc8c7c6a5840200,0xe8e7a6a5840200,0xe8c7a6a5840200,0xc8c7a6a5840200,0xe8a7a6a5840200,0xc8a7a6a5840200,0xa8a7a6a5840200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node20002 : prefixCover [2,0,0,0,2] 3 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e685840200,0xe8e7c685840200,0xe8c7c685840200,0xc8c7c685840200,0xe8e7a685840200,0xe8c7a685840200,0xc8c7a685840200,0xe8a7a685840200,0xc8a7a685840200,0xa8a7a685840200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node20003 : prefixCover [2,0,0,0,3] 3 2 := by
  apply prefix_of_audit (ws:=[0xe8e78685840200,0xe8c78685840200,0xc8c78685840200,0xe8a78685840200,0xc8a78685840200,0xa8a78685840200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node20004 : prefixCover [2,0,0,0,4] 3 1 := by
  apply prefix_of_audit (ws:=[0xe8878685840200,0xc8878685840200,0xa8878685840200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node20005 : prefixCover [2,0,0,0,5] 3 0 := by
  apply prefix_of_audit (ws:=[0x88878685840200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2001 : prefixCover [2,0,0,1] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e6e4650200,0xe7e6e5c9640200,0xe7e6c9c5640200,0xe7c9c6c5640200,0xc9c7c6c5640200,0xe7e6e5aa640200,0xe7e6c9a5640200,0xe7c9c6a5640200,0xc9c7c6a5640200,0xe7e6aaa5640200,0xe7c9a6a5640200,0xc9c7a6a5640200,0xe7aaa6a5640200,0xc9a7a6a5640200,0xa9a7a6a5640200,0xe7e6e58c640200,0xe7e6c985640200,0xe7c9c685640200,0xc9c7c685640200,0xe7e5aa86640200,0xe7c9a685640200,0xc9c7a685640200,0xe6a9a785640200,0xc9a7a685640200,0xa9a7a685640200,0xe7e68985640200,0xe7c98685640200,0xc9c78685640200,0xe6a98785640200,0xc9a78685640200,0xa9a78685640200,0xe7898685640200,0xc9878685640200,0xa9878685640200,0x89878685640200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2002 : prefixCover [2,0,0,2] 4 3 := by
  apply prefix_of_audit (ws:=[0xe7e6e569640200,0xe7e5c966640200,0xe7c9c566640200,0xc9c7c566640200,0xe7e6aa65640200,0xe7c6aa65640200,0xc7c6aa65640200,0xe7aaa665640200,0xc7aaa665640200,0xaaa7a665640200,0xe7e68c65640200,0xe7c68a65640200,0xd1c68a65640200,0xe7aa8665640200,0xc7aa8665640200,0xaaa78665640200,0xe78a8665640200,0xd18a8665640200,0xaa878665640200,0x8a878665640200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2003 : prefixCover [2,0,0,3] 4 2 := by
  apply prefix_of_audit (ws:=[0xe7e66a65640200,0xe6d16a65640200,0xd0c76a65640200,0xe6aa6765640200,0xc6aa6765640200,0xaaa66765640200,0xe78c6665640200,0xc78b6665640200,0xa78b6665640200,0x8b876665640200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2004 : prefixCover [2,0,0,4] 4 1 := by
  apply prefix_of_audit (ws:=[0xe76b6665640200,0xd16b6665640200,0xa76b6665640200,0x8c676665640200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2005 : prefixCover [2,0,0,5] 4 0 := by
  apply prefix_of_audit (ws:=[0x6c676665640200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2010 : prefixCover [2,0,1,0] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e7e5e4460200,0xe7e6e4c9450200,0xe6e5c9c8440200,0xe6c9c8c5440200,0xc9c8c6c5440200,0xe8e6e5a9440200,0xe8e6c5a9440200,0xe6c9c8a5440200,0xc9c8c6a5440200,0xe8e6a9a5440200,0xe8c6a9a5440200,0xc9c8a6a5440200,0xe8a9a6a5440200,0xc9a8a6a5440200,0xa9a8a6a5440200,0xe8e6e58b440200,0xe6e5c988440200,0xe6c9c885440200,0xc9c8c685440200,0xe8e6a985440200,0xe8c6a985440200,0xc9c8a685440200,0xe8a9a685440200,0xc9a8a685440200,0xa9a8a685440200,0xe8e68985440200,0xe6c98885440200,0xc9c88685440200,0xe8a98685440200,0xc9a88685440200,0xa9a88685440200,0xe8898685440200,0xc9888685440200,0xa9888685440200,0x89888685440200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2011 : prefixCover [2,0,1,1] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e6e569440200,0xe6e5c968440200,0xe5c9c866440200,0xc9c8c566440200,0xe8e5a966440200,0xe6c8aa65440200,0xc8c6aa65440200,0xe8a9a566440200,0xc8aaa665440200,0xaaa8a665440200,0xe8e68b65440200,0xe8c68a65440200,0xc8c68a65440200,0xe6aa8865440200,0xc8aa8665440200,0xaaa88665440200,0xe88a8665440200,0xc88a8665440200,0xaa888665440200,0x8a888665440200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2012 : prefixCover [2,0,1,2] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e66a65440200,0xe6c86a65440200,0xc8c66b65440200,0xe6aa6865440200,0xc6aa6865440200,0xaaa66865440200,0xe88b6665440200,0xc88c6665440200,0xa88b6665440200,0x8b886665440200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2013 : prefixCover [2,0,1,3] 4 1 := by
  apply prefix_of_audit (ws:=[0xe86b6665440200,0xc86b6665440200,0xa86c6665440200,0x8b686665440200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2014 : prefixCover [2,0,1,4] 4 0 := by
  apply prefix_of_audit (ws:=[0x6b686665440200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node202 : prefixCover [2,0,2] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e6e549440200,0xe6e5c948440200,0xe6c9c548440200,0xc9c6c548440200,0xe6e5a948440200,0xe5c8aa46440200,0xc8c5aa46440200,0xe6aaa945440200,0xc6aaa945440200,0xaaa9a645440200,0xe8e58a46440200,0xe6c98b45440200,0xc9c68a45440200,0xe6aa8945440200,0xd0aa8945440200,0xaaa98645440200,0xe68b8945440200,0xc98a8645440200,0xaa898645440200,0x8a898645440200,0xe8e56b46440200,0xe6c96a45440200,0xd0c96a45440200,0xe6aa6945440200,0xc6aa6945440200,0xa9a66a45440200,0xe68b6945440200,0xc98b6645440200,0xa98c6645440200,0x8b896645440200,0xe66a6945440200,0xc96b6645440200,0xa96b6645440200,0x8b696645440200,0x6b696645440200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node203 : prefixCover [2,0,3] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e54a46440200,0xe6c94a45440200,0xc9c64a45440200,0xe6aa4945440200,0xc6aa4945440200,0xaaa64945440200,0xe68b4945440200,0xc68a4945440200,0xaa8b4645440200,0x8b8a4645440200,0xe66a4945440200,0xd06a4945440200,0xaa6b4645440200,0x8b6a4645440200,0x6b6a4645440200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node204 : prefixCover [2,0,4] 5 1 := by
  apply prefix_of_audit (ws:=[0xe64a4945440200,0xc64a4945440200,0xaa4b4645440200,0x8b4a4645440200,0x6b4a4645440200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node205 : prefixCover [2,0,5] 5 0 := by
  apply prefix_of_audit (ws:=[0x4b4a4645440200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2100 : prefixCover [2,1,0,0] 4 4 := by
  apply prefix_of_audit (ws:=[0xe8e6e5e4270200,0xe7e5e4c9260200,0xe6e4c9c8250200,0xe5c9c8c7240200,0xc9c8c7c5240200,0xe8e6e4a9250200,0xe7e5c9a8240200,0xe7c9c5a8240200,0xc9c8c7a5240200,0xe7e5aaa8240200,0xe7c9a8a5240200,0xc9c8a7a5240200,0xe8a9a7a5240200,0xc9a8a7a5240200,0xa9a8a7a5240200,0xe8e7e58a240200,0xe7e5c988240200,0xe5c9c887240200,0xc9c8c785240200,0xe8e5a987240200,0xe7c9a885240200,0xc9c8a785240200,0xe8a9a785240200,0xc9a8a785240200,0xa9a8a785240200,0xe8e78985240200,0xe7c98885240200,0xc9c88785240200,0xe8a98785240200,0xc9a88785240200,0xa9a88785240200,0xe8898785240200,0xc9888785240200,0xa9888785240200,0x89888785240200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2101 : prefixCover [2,1,0,1] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e569240200,0xe7e5c968240200,0xe5c9c867240200,0xc9c8c567240200,0xe8e5a967240200,0xe5c9a867240200,0xc8c7aa65240200,0xe7aaa865240200,0xc8aaa765240200,0xaaa8a765240200,0xe8e78a65240200,0xe8c78b65240200,0xd1c88a65240200,0xe7aa8865240200,0xc8aa8765240200,0xaaa88765240200,0xe88a8765240200,0xc88a8765240200,0xaa888765240200,0x8a888765240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2102 : prefixCover [2,1,0,2] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e76a65240200,0xe8c76a65240200,0xc8c76a65240200,0xe7aa6865240200,0xc8aa6765240200,0xaaa86765240200,0xe88a6765240200,0xc88a6765240200,0xaa886765240200,0x8a886765240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2103 : prefixCover [2,1,0,3] 4 1 := by
  apply prefix_of_audit (ws:=[0xe86a6765240200,0xc86a6765240200,0xaa686765240200,0x8a686765240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node2104 : prefixCover [2,1,0,4] 4 0 := by
  apply prefix_of_audit (ws:=[0x6a686765240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node211 : prefixCover [2,1,1] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e549240200,0xe7e5c948240200,0xe5c9c847240200,0xc9c8c547240200,0xe8e5a947240200,0xe5c9a847240200,0xc9c8a547240200,0xe8a9a547240200,0xc7aaa945240200,0xaaa9a745240200,0xe8e58b47240200,0xe7c98a45240200,0xc9c78b45240200,0xe7aa8945240200,0xc7aa8945240200,0xaaa98745240200,0xe78a8945240200,0xc98a8745240200,0xaa898745240200,0x8a898745240200,0xe8e56947240200,0xe7c96a45240200,0xc9c76a45240200,0xe7aa6945240200,0xc7aa6945240200,0xaaa96745240200,0xe78a6945240200,0xc98a6745240200,0xaa896745240200,0x8a896745240200,0xe76a6945240200,0xc96a6745240200,0xaa696745240200,0x8a696745240200,0x6a696745240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node212 : prefixCover [2,1,2] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e54947240200,0xe7c94a45240200,0xc9c74a45240200,0xe7aa4945240200,0xc7aa4945240200,0xaaa74945240200,0xe78a4945240200,0xc98b4745240200,0xa98c4745240200,0x8b894745240200,0xe76a4945240200,0xc96b4745240200,0xa96b4745240200,0x8b694745240200,0x6b694745240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node213 : prefixCover [2,1,3] 5 1 := by
  apply prefix_of_audit (ws:=[0xe74a4945240200,0xc94b4745240200,0xa94b4745240200,0x8b494745240200,0x6b494745240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node214 : prefixCover [2,1,4] 5 0 := by
  apply prefix_of_audit (ws:=[0x4b494745240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node220 : prefixCover [2,2,0] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e529240200,0xe7e5c928240200,0xe7c9c528240200,0xc9c7c528240200,0xe8e7a529240200,0xe5c8aa27240200,0xc8c5aa27240200,0xe5aaa827240200,0xc8aaa527240200,0xaaa9a825240200,0xe8e58a27240200,0xe8c58a27240200,0xc9c88a25240200,0xe8a98a25240200,0xc8aa8925240200,0xaaa98825240200,0xe88a8925240200,0xc98a8825240200,0xaa898825240200,0x8a898825240200,0xe8e56b27240200,0xe8c56a27240200,0xc9c86a25240200,0xe8a96a25240200,0xc8aa6925240200,0xaaa96825240200,0xe88a6925240200,0xc98a6825240200,0xaa896825240200,0x8a896825240200,0xe86a6925240200,0xc96a6825240200,0xaa696825240200,0x8a696825240200,0x6a696825240200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node221 : prefixCover [2,2,1] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e54a27240200,0xe5c84a27240200,0xc9c84a25240200,0xe8a94a25240200,0xc8aa4925240200,0xaaa94825240200,0xe88a4925240200,0xc98a4825240200,0xaa894825240200,0x8a894825240200,0xe86a4925240200,0xc96a4825240200,0xaa694825240200,0x8a694825240200,0x6a694825240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node222 : prefixCover [2,2,2] 5 1 := by
  apply prefix_of_audit (ws:=[0xe84a4925240200,0xc94a4825240200,0xaa494825240200,0x8a494825240200,0x6a494825240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node223 : prefixCover [2,2,3] 5 0 := by
  apply prefix_of_audit (ws:=[0x4a494825240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node23 : prefixCover [2,3] 6 2 := by
  apply prefix_of_audit (ws:=[0xe8e52a27240200,0xe8c52a27240200,0xc9c82a25240200,0xe8a92a25240200,0xc8aa2925240200,0xaaa82925240200,0xe88a2925240200,0xc98b2825240200,0xa98c2825240200,0x8b892825240200,0xe86a2925240200,0xc96b2825240200,0xa96b2825240200,0x8b692825240200,0x6b692825240200,0xe84a2925240200,0xc94b2825240200,0xa94b2825240200,0x8b492825240200,0x6b492825240200,0x4b492825240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node24 : prefixCover [2,4] 6 1 := by
  apply prefix_of_audit (ws:=[0xe82a2925240200,0xc92b2825240200,0xa92b2825240200,0x8c292825240200,0x6c292825240200,0x4c292825240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node25 : prefixCover [2,5] 6 0 := by
  apply prefix_of_audit (ws:=[0x2c292825240200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node3000 : prefixCover [3,0,0,0] 4 4 := by
  apply prefix_of_audit (ws:=[0xe7e6e5e4080200,0xe6e5e4c9070200,0xe5e4c9c8060200,0xe4c9c8c7050200,0xc9c8c7c6040200,0xe8e5e4a9060200,0xe7e4c9a8050200,0xe6c9c8a7040200,0xc9c8c7a6040200,0xe8e6a9a7040200,0xe7c9a8a6040200,0xc9c8a7a6040200,0xe8a9a7a6040200,0xc9a8a7a6040200,0xa9a8a7a6040200,0xe8e7e689040200,0xe7e6c988040200,0xe6c9c887040200,0xc9c8c786040200,0xe8e6a987040200,0xe7c9a886040200,0xc9c8a786040200,0xe8a9a786040200,0xc9a8a786040200,0xa9a8a786040200,0xe8e78986040200,0xe7c98886040200,0xc9c88786040200,0xe8a98786040200,0xc9a88786040200,0xa9a88786040200,0xe8898786040200,0xc9888786040200,0xa9888786040200,0x89888786040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node3001 : prefixCover [3,0,0,1] 4 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e669040200,0xe7e6c968040200,0xe6c9c867040200,0xc9c8c766040200,0xe8e6a967040200,0xe7c9a866040200,0xc9c8a766040200,0xe8a9a766040200,0xc9a8a766040200,0xa9a8a766040200,0xe8e78966040200,0xe7c98866040200,0xc9c88766040200,0xe8a98766040200,0xc9a88766040200,0xa9a88766040200,0xe8898766040200,0xc9888766040200,0xa9888766040200,0x89888766040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node3002 : prefixCover [3,0,0,2] 4 2 := by
  apply prefix_of_audit (ws:=[0xe8e76966040200,0xe7c96866040200,0xc9c86766040200,0xe8a96766040200,0xc9a86766040200,0xa9a86766040200,0xe8896766040200,0xc9886766040200,0xa9886766040200,0x89886766040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node3003 : prefixCover [3,0,0,3] 4 1 := by
  apply prefix_of_audit (ws:=[0xe8696766040200,0xc9686766040200,0xa9686766040200,0x89686766040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node3004 : prefixCover [3,0,0,4] 4 0 := by
  apply prefix_of_audit (ws:=[0x69686766040200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node301 : prefixCover [3,0,1] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e649040200,0xe7e6c948040200,0xe6c9c847040200,0xc9c8c647040200,0xe8e6a947040200,0xe8c6a947040200,0xc8c7aa46040200,0xe7aaa846040200,0xc8aaa746040200,0xaaa8a746040200,0xe8e78a46040200,0xe8c78b46040200,0xd1c88a46040200,0xe7aa8846040200,0xc8aa8746040200,0xaaa88746040200,0xe88a8746040200,0xc88a8746040200,0xaa888746040200,0x8a888746040200,0xe8e76a46040200,0xe8c76a46040200,0xc8c76a46040200,0xe7aa6846040200,0xc8aa6746040200,0xaaa86746040200,0xe88a6746040200,0xc88a6746040200,0xaa886746040200,0x8a886746040200,0xe86a6746040200,0xc86a6746040200,0xaa686746040200,0x8a686746040200,0x6a686746040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node302 : prefixCover [3,0,2] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e74a46040200,0xe8c74a46040200,0xc8c74a46040200,0xe7aa4846040200,0xc7aa4846040200,0xaaa74846040200,0xe88b4746040200,0xc88c4746040200,0xa88b4746040200,0x8b884746040200,0xe86b4746040200,0xc86b4746040200,0xa86c4746040200,0x8b684746040200,0x6b684746040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node303 : prefixCover [3,0,3] 5 1 := by
  apply prefix_of_audit (ws:=[0xe84b4746040200,0xc84b4746040200,0xa84b4746040200,0x8c484746040200,0x6c484746040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node304 : prefixCover [3,0,4] 5 0 := by
  apply prefix_of_audit (ws:=[0x4c484746040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node310 : prefixCover [3,1,0] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e629040200,0xe7e6c928040200,0xe7c9c628040200,0xc9c7c628040200,0xe8e7a629040200,0xe6c8aa27040200,0xc8c6aa27040200,0xe6a9a728040200,0xc7aaa926040200,0xaaa9a726040200,0xe8e68b27040200,0xe7c98a26040200,0xc9c78b26040200,0xe7aa8926040200,0xc7aa8926040200,0xaaa98726040200,0xe78a8926040200,0xc98a8726040200,0xaa898726040200,0x8a898726040200,0xe8e66a27040200,0xe7c96a26040200,0xc9c76a26040200,0xe7aa6926040200,0xc7aa6926040200,0xaaa96726040200,0xe78a6926040200,0xc98a6726040200,0xaa896726040200,0x8a896726040200,0xe76a6926040200,0xc96a6726040200,0xaa696726040200,0x8a696726040200,0x6a696726040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node311 : prefixCover [3,1,1] 5 2 := by
  apply prefix_of_audit (ws:=[0xe8e64a27040200,0xe7c94a26040200,0xc9c74a26040200,0xe7aa4926040200,0xc7aa4926040200,0xaaa74926040200,0xe78a4926040200,0xc98b4726040200,0xa98c4726040200,0x8b894726040200,0xe76a4926040200,0xc96b4726040200,0xa96b4726040200,0x8b694726040200,0x6b694726040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node312 : prefixCover [3,1,2] 5 1 := by
  apply prefix_of_audit (ws:=[0xe74a4926040200,0xc94b4726040200,0xa94b4726040200,0x8b494726040200,0x6b494726040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node313 : prefixCover [3,1,3] 5 0 := by
  apply prefix_of_audit (ws:=[0x4b494726040200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node32 : prefixCover [3,2] 6 2 := by
  apply prefix_of_audit (ws:=[0xe8e62a27040200,0xe7c92a26040200,0xc9c72a26040200,0xe7aa2926040200,0xc7aa2926040200,0xaaa72926040200,0xe78a2926040200,0xd18a2926040200,0xaa8b2726040200,0x8b8a2726040200,0xe76a2926040200,0xc76a2926040200,0xaa6b2726040200,0x8b6a2726040200,0x6b6a2726040200,0xe74a2926040200,0xc74a2926040200,0xaa4b2726040200,0x8b4a2726040200,0x6b4a2726040200,0x4b4a2726040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node33 : prefixCover [3,3] 6 1 := by
  apply prefix_of_audit (ws:=[0xe72a2926040200,0xc72a2926040200,0xaa2b2726040200,0x8b2a2726040200,0x6b2a2726040200,0x4b2a2726040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node34 : prefixCover [3,4] 6 0 := by
  apply prefix_of_audit (ws:=[0x2b2a2726040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node400 : prefixCover [4,0,0] 5 3 := by
  apply prefix_of_audit (ws:=[0xe8e7e609040200,0xe8e7c609040200,0xe8c7c609040200,0xc8c7c609040200,0xe7e6aa08040200,0xe7c6aa08040200,0xc7c6aa08040200,0xe6aaa907040200,0xc6aaa907040200,0xaaa9a806040200,0xe7e68c08040200,0xe6c98b07040200,0xc9c88a06040200,0xe8a98a06040200,0xc8aa8906040200,0xaaa98806040200,0xe88a8906040200,0xc98a8806040200,0xaa898806040200,0x8a898806040200,0xe7e66a08040200,0xe6c96a07040200,0xc9c86a06040200,0xe8a96a06040200,0xc8aa6906040200,0xaaa96806040200,0xe88a6906040200,0xc98a6806040200,0xaa896806040200,0x8a896806040200,0xe86a6906040200,0xc96a6806040200,0xaa696806040200,0x8a696806040200,0x6a696806040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node401 : prefixCover [4,0,1] 5 2 := by
  apply prefix_of_audit (ws:=[0xe7e64a08040200,0xe6c94a07040200,0xc9c84a06040200,0xe8a94a06040200,0xc8aa4906040200,0xaaa94806040200,0xe88a4906040200,0xc98a4806040200,0xaa894806040200,0x8a894806040200,0xe86a4906040200,0xc96a4806040200,0xaa694806040200,0x8a694806040200,0x6a694806040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node402 : prefixCover [4,0,2] 5 1 := by
  apply prefix_of_audit (ws:=[0xe84a4906040200,0xc94a4806040200,0xaa494806040200,0x8a494806040200,0x6a494806040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node403 : prefixCover [4,0,3] 5 0 := by
  apply prefix_of_audit (ws:=[0x4a494806040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node41 : prefixCover [4,1] 6 2 := by
  apply prefix_of_audit (ws:=[0xe7e62a08040200,0xe6c92a07040200,0xc9c82a06040200,0xe8a92a06040200,0xc8aa2906040200,0xaaa82906040200,0xe88a2906040200,0xc98b2806040200,0xa98c2806040200,0x8b892806040200,0xe86a2906040200,0xc96b2806040200,0xa96b2806040200,0x8b692806040200,0x6b692806040200,0xe84a2906040200,0xc94b2806040200,0xa94b2806040200,0x8b492806040200,0x6b492806040200,0x4b492806040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node42 : prefixCover [4,2] 6 1 := by
  apply prefix_of_audit (ws:=[0xe82a2906040200,0xc92b2806040200,0xa92b2806040200,0x8c292806040200,0x6c292806040200,0x4c292806040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node43 : prefixCover [4,3] 6 0 := by
  apply prefix_of_audit (ws:=[0x2c292806040200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node5 : prefixCover [5] 7 2 := by
  apply prefix_of_audit (ws:=[0xe7e60a08040200,0xe6c90a07040200,0xc9c80a06040200,0xe8a90a06040200,0xc9a80a06040200,0xa9a80a06040200,0xe88b0906040200,0xc88c0906040200,0xaa8b0806040200,0x8b8a0806040200,0xe86b0906040200,0xc86b0906040200,0xaa6b0806040200,0x8b6a0806040200,0x6b6a0806040200,0xe84b0906040200,0xc84b0906040200,0xaa4b0806040200,0x8b4a0806040200,0x6b4a0806040200,0x4b4a0806040200,0xe82b0906040200,0xc82b0906040200,0xaa2b0806040200,0x8b2a0806040200,0x6b2a0806040200,0x4b2a0806040200,0x2b2a0806040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node6 : prefixCover [6] 7 1 := by
  apply prefix_of_audit (ws:=[0xe80b0906040200,0xc80b0906040200,0xaa0b0806040200,0x8c0a0806040200,0x6c0a0806040200,0x4c0a0806040200,0x2c0a0806040200])
  decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem node7 : prefixCover [7] 7 0 := by
  apply prefix_of_audit (ws:=[0xc0a0806040200])
  decide +kernel
end ToroidalSide18Seven

namespace ToroidalSide18Seven
theorem node00000 : prefixCover [0,0,0,0,0] 3 7 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node000000
  · exact node000001
  · exact node000002
  · exact node000003
  · exact node000004
  · exact node000005
  · exact node000006
  · exact node000007
theorem node0000 : prefixCover [0,0,0,0] 4 7 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node00000
  · exact node00001
  · exact node00002
  · exact node00003
  · exact node00004
  · exact node00005
  · exact node00006
  · exact node00007
theorem node0001 : prefixCover [0,0,0,1] 4 6 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node00010
  · exact node00011
  · exact node00012
  · exact node00013
  · exact node00014
  · exact node00015
  · exact node00016
theorem node0002 : prefixCover [0,0,0,2] 4 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node00020
  · exact node00021
  · exact node00022
  · exact node00023
  · exact node00024
  · exact node00025
theorem node000 : prefixCover [0,0,0] 5 7 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node0000
  · exact node0001
  · exact node0002
  · exact node0003
  · exact node0004
  · exact node0005
  · exact node0006
  · exact node0007
theorem node0010 : prefixCover [0,0,1,0] 4 6 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node00100
  · exact node00101
  · exact node00102
  · exact node00103
  · exact node00104
  · exact node00105
  · exact node00106
theorem node0011 : prefixCover [0,0,1,1] 4 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node00110
  · exact node00111
  · exact node00112
  · exact node00113
  · exact node00114
  · exact node00115
theorem node001 : prefixCover [0,0,1] 5 6 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node0010
  · exact node0011
  · exact node0012
  · exact node0013
  · exact node0014
  · exact node0015
  · exact node0016
theorem node0020 : prefixCover [0,0,2,0] 4 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node00200
  · exact node00201
  · exact node00202
  · exact node00203
  · exact node00204
  · exact node00205
theorem node002 : prefixCover [0,0,2] 5 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node0020
  · exact node0021
  · exact node0022
  · exact node0023
  · exact node0024
  · exact node0025
theorem node003 : prefixCover [0,0,3] 5 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node0030
  · exact node0031
  · exact node0032
  · exact node0033
  · exact node0034
theorem node00 : prefixCover [0,0] 6 7 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node000
  · exact node001
  · exact node002
  · exact node003
  · exact node004
  · exact node005
  · exact node006
  · exact node007
theorem node0100 : prefixCover [0,1,0,0] 4 6 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node01000
  · exact node01001
  · exact node01002
  · exact node01003
  · exact node01004
  · exact node01005
  · exact node01006
theorem node0101 : prefixCover [0,1,0,1] 4 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node01010
  · exact node01011
  · exact node01012
  · exact node01013
  · exact node01014
  · exact node01015
theorem node010 : prefixCover [0,1,0] 5 6 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node0100
  · exact node0101
  · exact node0102
  · exact node0103
  · exact node0104
  · exact node0105
  · exact node0106
theorem node0110 : prefixCover [0,1,1,0] 4 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node01100
  · exact node01101
  · exact node01102
  · exact node01103
  · exact node01104
  · exact node01105
theorem node011 : prefixCover [0,1,1] 5 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node0110
  · exact node0111
  · exact node0112
  · exact node0113
  · exact node0114
  · exact node0115
theorem node012 : prefixCover [0,1,2] 5 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node0120
  · exact node0121
  · exact node0122
  · exact node0123
  · exact node0124
theorem node01 : prefixCover [0,1] 6 6 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node010
  · exact node011
  · exact node012
  · exact node013
  · exact node014
  · exact node015
  · exact node016
theorem node0200 : prefixCover [0,2,0,0] 4 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node02000
  · exact node02001
  · exact node02002
  · exact node02003
  · exact node02004
  · exact node02005
theorem node020 : prefixCover [0,2,0] 5 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node0200
  · exact node0201
  · exact node0202
  · exact node0203
  · exact node0204
  · exact node0205
theorem node021 : prefixCover [0,2,1] 5 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node0210
  · exact node0211
  · exact node0212
  · exact node0213
  · exact node0214
theorem node02 : prefixCover [0,2] 6 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node020
  · exact node021
  · exact node022
  · exact node023
  · exact node024
  · exact node025
theorem node030 : prefixCover [0,3,0] 5 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node0300
  · exact node0301
  · exact node0302
  · exact node0303
  · exact node0304
theorem node03 : prefixCover [0,3] 6 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node030
  · exact node031
  · exact node032
  · exact node033
  · exact node034
theorem node04 : prefixCover [0,4] 6 3 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node040
  · exact node041
  · exact node042
  · exact node043
theorem node0 : prefixCover [0] 7 7 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node00
  · exact node01
  · exact node02
  · exact node03
  · exact node04
  · exact node05
  · exact node06
  · exact node07
theorem node1000 : prefixCover [1,0,0,0] 4 6 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node10000
  · exact node10001
  · exact node10002
  · exact node10003
  · exact node10004
  · exact node10005
  · exact node10006
theorem node1001 : prefixCover [1,0,0,1] 4 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node10010
  · exact node10011
  · exact node10012
  · exact node10013
  · exact node10014
  · exact node10015
theorem node100 : prefixCover [1,0,0] 5 6 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node1000
  · exact node1001
  · exact node1002
  · exact node1003
  · exact node1004
  · exact node1005
  · exact node1006
theorem node1010 : prefixCover [1,0,1,0] 4 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node10100
  · exact node10101
  · exact node10102
  · exact node10103
  · exact node10104
  · exact node10105
theorem node101 : prefixCover [1,0,1] 5 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node1010
  · exact node1011
  · exact node1012
  · exact node1013
  · exact node1014
  · exact node1015
theorem node102 : prefixCover [1,0,2] 5 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node1020
  · exact node1021
  · exact node1022
  · exact node1023
  · exact node1024
theorem node10 : prefixCover [1,0] 6 6 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node100
  · exact node101
  · exact node102
  · exact node103
  · exact node104
  · exact node105
  · exact node106
theorem node1100 : prefixCover [1,1,0,0] 4 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node11000
  · exact node11001
  · exact node11002
  · exact node11003
  · exact node11004
  · exact node11005
theorem node110 : prefixCover [1,1,0] 5 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node1100
  · exact node1101
  · exact node1102
  · exact node1103
  · exact node1104
  · exact node1105
theorem node111 : prefixCover [1,1,1] 5 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node1110
  · exact node1111
  · exact node1112
  · exact node1113
  · exact node1114
theorem node11 : prefixCover [1,1] 6 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node110
  · exact node111
  · exact node112
  · exact node113
  · exact node114
  · exact node115
theorem node120 : prefixCover [1,2,0] 5 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node1200
  · exact node1201
  · exact node1202
  · exact node1203
  · exact node1204
theorem node12 : prefixCover [1,2] 6 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node120
  · exact node121
  · exact node122
  · exact node123
  · exact node124
theorem node13 : prefixCover [1,3] 6 3 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node130
  · exact node131
  · exact node132
  · exact node133
theorem node1 : prefixCover [1] 7 6 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node10
  · exact node11
  · exact node12
  · exact node13
  · exact node14
  · exact node15
  · exact node16
theorem node2000 : prefixCover [2,0,0,0] 4 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node20000
  · exact node20001
  · exact node20002
  · exact node20003
  · exact node20004
  · exact node20005
theorem node200 : prefixCover [2,0,0] 5 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node2000
  · exact node2001
  · exact node2002
  · exact node2003
  · exact node2004
  · exact node2005
theorem node201 : prefixCover [2,0,1] 5 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node2010
  · exact node2011
  · exact node2012
  · exact node2013
  · exact node2014
theorem node20 : prefixCover [2,0] 6 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node200
  · exact node201
  · exact node202
  · exact node203
  · exact node204
  · exact node205
theorem node210 : prefixCover [2,1,0] 5 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node2100
  · exact node2101
  · exact node2102
  · exact node2103
  · exact node2104
theorem node21 : prefixCover [2,1] 6 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node210
  · exact node211
  · exact node212
  · exact node213
  · exact node214
theorem node22 : prefixCover [2,2] 6 3 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node220
  · exact node221
  · exact node222
  · exact node223
theorem node2 : prefixCover [2] 7 5 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node20
  · exact node21
  · exact node22
  · exact node23
  · exact node24
  · exact node25
theorem node300 : prefixCover [3,0,0] 5 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node3000
  · exact node3001
  · exact node3002
  · exact node3003
  · exact node3004
theorem node30 : prefixCover [3,0] 6 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node300
  · exact node301
  · exact node302
  · exact node303
  · exact node304
theorem node31 : prefixCover [3,1] 6 3 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node310
  · exact node311
  · exact node312
  · exact node313
theorem node3 : prefixCover [3] 7 4 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node30
  · exact node31
  · exact node32
  · exact node33
  · exact node34
theorem node40 : prefixCover [4,0] 6 3 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node400
  · exact node401
  · exact node402
  · exact node403
theorem node4 : prefixCover [4] 7 3 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node40
  · exact node41
  · exact node42
  · exact node43
theorem node : prefixCover [] 8 7 := by
  apply prefix_step
  intro a ha
  interval_cases a
  · exact node0
  · exact node1
  · exact node2
  · exact node3
  · exact node4
  · exact node5
  · exact node6
  · exact node7
end ToroidalSide18Seven

namespace ToroidalSide18Seven
open Finset
theorem cover : ∀v∈parts 8 7,∃w,List.ofFn (supply w)=v ∧ Function.Injective (point w) := by
  simpa only [prefixCover,List.nil_append] using node

theorem pack {I : Type*} [DecidableEq I] (s : Finset I) (R : I → Finset G)
    (small : s.card ≤ 7) (pairs : ∀i∈s,(R i).card=2)
    (good : ∀i∈s,∀a∈R i,∀b∈R i,a≠b → (a-b).val≠6 ∧ (a-b).val≠12) :
    ToroidalLinkedPairs.joint R s := of_cover cover s R small pairs good
end ToroidalSide18Seven

namespace Toroidal54Confined
open Finset ToroidalSide54Lane ToroidalThreeHorizontal Toroidal54Execute ToroidalLinkedPairs
open ToroidalSide54OneSchedule ToroidalSide54Two
variable {I:Type*} [LinearOrder I]

private def plan (c:ℕ) : List Step :=
  (if c=0 then [] else [⟨0,1,c⟩]) ++ (if c=7 then [] else [⟨0,0,7-c⟩])

private theorem plan_ok (o:L→ℕ) (c:ℕ) (cap:c ≤ 7) (empty:o 0=0) (one:o 1 ≤ 9) :
    run o (7-c) c (plan c)=true := by
  interval_cases c <;> simp [plan,run,pure_room,cross_room,advance,empty] <;> omega

/-- Place the pairs after allocating two lanes to six confined triples.
Their original positions and relative differences can be arbitrary. -/
theorem after (R:I→Finset K) (P T:Finset I) (sep:Disjoint P T)
    (pairs:∀i∈P,(R i).card=2) (h:I→K) (apart:Apart R T h)
    (choice:∀c:ℕ,c ≤ P.card→ ∃steps,run (occ (Used R T h)) (P.card-c) c steps=true)
    (good:∀i∈P,Set.InjOn (fun x:K=> x.val%18) (R i:Set K)) : joint R (P∪T) := by
  classical
  let O:=Used R T h
  let C:=P.filter (fun i=> Set.InjOn lane (R i:Set K))
  let M:=P\C
  have sub:C⊆P:=filter_subset _ _
  have split:M∪C=P:=sdiff_union_of_subset sub
  have sep':Disjoint M C:=disjoint_left.mpr (fun i hi hc=>(mem_sdiff.mp hi).2 hc)
  have count:M.card=P.card-C.card:=card_sdiff_of_subset sub
  obtain ⟨steps,accept⟩:=choice C.card (card_le_card sub)
  obtain p:=execute ToroidalSide18Seven.pack R M C O steps sep'
    (fun i hi=> pairs i (split ▸ hi))
    (fun i hi=> ToroidalSide54TwoGeometry.mono_pair _ (pairs i (mem_sdiff.mp hi).1)
      (fun e=>(mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,e⟩)))
    (fun i hi=>(mem_filter.mp hi).2) (fun i hi=> good i (mem_sdiff.mp hi).1)
    (by rwa [count])
  rw [split] at p
  obtain ⟨f,_,clear⟩:=glue R T P ∅ h sep.symm (fun _ _=> by simp) apart (by simpa only [O,Used,empty_union] using p)
  exact ⟨f,by simpa only [union_comm T P] using clear⟩

theorem nonloop (three:Three) (R:I→Finset K) (P T:Finset I) (sep:Disjoint P T)
    (pc:P.card=7) (tc:T.card=6) (pairs:∀i∈P,(R i).card=2) (triples:∀i∈T,(R i).card=3)
    (mono:∀i∈T,∃r:L,∀x∈R i,lane x=r)
    (good:∀i∈P,Set.InjOn (fun x:K=> x.val%18) (R i:Set K)) : joint R (P∪T) := by
  obtain ⟨h,apart,empty,one⟩:=six three R T tc triples mono
  apply after R P T sep pairs h apart _ good
  intro c hc
  rw [pc] at hc ⊢
  exact ⟨plan c,plan_ok _ c hc empty one⟩

private def planFive (c:ℕ):List Step :=
  if c ≤ 7 then
    [⟨1,1,2⟩] ++ (if c=0 then [] else [⟨0,1,c⟩]) ++ (if c=7 then [] else [⟨0,0,7-c⟩])
  else [⟨0,1,c⟩] ++ (if c=9 then [] else [⟨0,0,9-c⟩])

private theorem five_plan (o:L→ℕ) (c:ℕ) (cap:c ≤ 9) (empty:o 0=0) (one:o 1 ≤ 6) :
    run o (9-c) c (planFive c)=true := by
  interval_cases c <;> simp [planFive,run,pure_room,cross_room,advance,empty] <;> omega

theorem five_of_three (three:Three) (R:I→Finset K) (P T:Finset I) (sep:Disjoint P T)
    (pc:P.card=9) (tc:T.card=5) (pairs:∀i∈P,(R i).card=2) (triples:∀i∈T,(R i).card=3)
    (mono:∀i∈T,∃r:L,∀x∈R i,lane x=r)
    (good:∀i∈P,Set.InjOn (fun x:K=> x.val%18) (R i:Set K)) : joint R (P∪T) := by
  obtain ⟨h,apart,empty,one⟩:=reserve three R T 2 (by decide) tc triples mono
  apply after R P T sep pairs h apart _ good
  intro c hc
  rw [pc] at hc ⊢
  exact ⟨planFive c,five_plan _ c hc empty one⟩
end Toroidal54Confined


namespace N54SmallThree
open Finset ToroidalLinkedPairs ToroidalSide35Difference ToroidalThreeHorizontal
abbrev G := Fin 18

private def Two (p : G → Prop) : Prop := (p 2 ∧ p 4) ∨ (p 2 ∧ p 8) ∨ (p 4 ∧ p 8)
private def Signs (p : G → Prop) : Prop := (p 1 ∨ p 5 ∨ p 7) ∨ p 6 ∨ Two p

/-- The six differences of a normalized triple give the three short classes or a unit. -/
private theorem signs (A : Finset G) (ha : A.card=3) : Signs (linked A) := by
  have test : ∀a b:G,a≠0 → b≠0 → a≠b →
    Signs (fun d => d∈([a,-a,b,-b,b-a,a-b]:List G)) := by
    unfold Signs Two
    decide +kernel
  obtain ⟨x,y,z,xy,xz,yz,eq⟩:=card_eq_three.mp ha
  let a:=y-x
  let b:=z-x
  have trans (d:G) (tag:d∈([a,-a,b,-b,b-a,a-b]:List G)) : linked A d := by
    have pair (i j:G) (hi:i∈A) (hj:j∈A) (e:d=j-i) : linked A d :=
      ⟨i,hi,by rw [e]; convert hj using 1; abel⟩
    have hx:x∈A:=by simp [eq]
    have hy:y∈A:=by simp [eq]
    have hz:z∈A:=by simp [eq]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at tag
    rcases tag with h|h|h|h|h|h
    · exact pair x y hx hy h
    · exact pair y x hy hx (by rw [h];dsimp [a];abel)
    · exact pair x z hx hz h
    · exact pair z x hz hx (by rw [h];dsimp [b];abel)
    · exact pair y z hy hz (by rw [h];dsimp [a,b];abel)
    · exact pair z y hz hy (by rw [h];dsimp [a,b];abel)
  have out:=test a b (sub_ne_zero.mpr xy.symm) (sub_ne_zero.mpr xz.symm)
    (fun h=> yz (sub_left_inj.mp h))
  rcases out with (h|h|h)|h|(⟨h,k⟩|⟨h,k⟩|⟨h,k⟩)
  · exact Or.inl (Or.inl (trans 1 h))
  · exact Or.inl (Or.inr (Or.inl (trans 5 h)))
  · exact Or.inl (Or.inr (Or.inr (trans 7 h)))
  · exact Or.inr (Or.inl (trans 6 h))
  · exact Or.inr (Or.inr (Or.inl ⟨trans 2 h,trans 4 k⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨trans 2 h,trans 8 k⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨trans 4 h,trans 8 k⟩)))

private def Together (A B C:Finset G) : Prop :=
  ∃a b c:G, Disjoint (shift A a) (shift B b) ∧ Disjoint (shift A a) (shift C c) ∧
     Disjoint (shift B b) (shift C c)

private theorem cycle {A B C:Finset G} : Together B C A → Together A B C := by
  rintro ⟨b,c,a,bc,ba,ca⟩
  exact ⟨a,b,c,ba.symm,ca.symm,bc⟩

private theorem zero_shift (A:Finset G) : shift A 0=A := by
  ext x
  constructor
  · intro hx
    obtain ⟨u,hu,e⟩:=mem_map.mp hx
    change u+0=x at e
    rwa [←e,add_zero]
  · intro hx
    exact mem_map.mpr ⟨x,hx,show x+0=x from add_zero x⟩

private theorem finish {A B C:Finset G} {u d:G} (ha:A.card=3) (hb:B.card=3) (hc:C.card=3)
    (ab:Disjoint A (shift B u)) (nz:d≠0) (occupied:linked (A∪shift B u) d)
    (third:linked C d) : Together A B C := by
  obtain ⟨x,hx,hxd⟩:=third
  have ne : x≠x+d := by intro eq; exact nz (by simpa using (add_left_cancel (a:=x)
    (show x+d=x+0 by simpa using eq.symm)))
  have save:=already_linked _ C x (x+d) d hx hxd ne (by abel) occupied
  rw [card_union_of_disjoint ab,show (shift B u).card=B.card from card_map _,ha,hb,hc] at save
  obtain ⟨v,sep⟩:=any_shift _ C (show (diff (A∪shift B u) C).card < Fintype.card G by exact save)
  refine ⟨0,u,v,?_,?_,sep.mono_left subset_union_right⟩
  · simpa only [zero_shift] using ab
  · simpa only [zero_shift] using sep.mono_left subset_union_left

private theorem raw {A B C:Finset G} (ha:A.card=3) (hb:B.card=3) (hc:C.card=3)
    {d:G} (nz:d≠0) (a:linked A d) (b:linked B d) : Together A B C := by
  have bound:=diff_le A C
  rw [ha,hc] at bound
  obtain ⟨u,free⟩:=any_shift A C (by change (diff A C).card<18;omega)
  have a':linked (A∪shift C u) d:=by
    obtain ⟨x,hx,hd⟩:=a
    exact ⟨x,mem_union_left _ hx,mem_union_left _ hd⟩
  obtain ⟨x,z,y,xz,xy,zy⟩:=finish ha hc hb free nz a' b
  exact ⟨x,y,z,xy,xz,zy.symm⟩

private theorem high {A B C:Finset G} (ha:A.card=3) (hb:B.card=3) (hc:C.card=3)
    {d:G} (hd : d∈([1,5,7]:List G)) (dir:linked C d) : Together A B C := by
  have ten : ∀d:G,d∈([1,5,7]:List G) → ∀i j:Fin 10,i.val • d=j.val • d → i=j := by decide +kernel
  have nz : d≠0 := by intro eq; subst d; exact (by decide : (0:G)∉([1,5,7]:List G)) hd
  have escape : ∃x∈diff A B,x+d∉diff A B := by
    by_contra! stable
    obtain ⟨a,aa⟩:=card_pos.mp (by omega : 0 < A.card)
    obtain ⟨b,bb⟩:=card_pos.mp (by omega : 0 < B.card)
    have mem:=ToroidalLinkedPairs.walk stable (member.mpr ⟨a,aa,b,bb,rfl⟩)
    let f (i:Fin 10) := a-b+i.val • d
    have inj:Function.Injective f:=fun i j e=> ten d hd i j (add_left_cancel e)
    have sub : univ.image f⊆diff A B := by
      intro x hx;obtain ⟨i,_,rfl⟩:=mem_image.mp hx;exact mem i.val
    have large:=(card_le_card sub).trans (diff_le A B)
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,ha,hb] at large
    omega
  obtain ⟨u,free,x,hx,edge⟩:=ToroidalLinkedPairs.link_of_boundary escape
  exact finish ha hb hc free nz ⟨x,mem_union_left _ hx,mem_union_right _ edge⟩ dir

private theorem heavy {A B C:Finset G} (ha:A.card=3) (hb:B.card=3) (hc:C.card=3)
    (h:linked C 1 ∨ linked C 5 ∨ linked C 7) : Together A B C := by
  rcases h with h|h|h
  · exact high ha hb hc (by decide : (1:G)∈([1,5,7]:List G)) h
  · exact high ha hb hc (by decide : (5:G)∈([1,5,7]:List G)) h
  · exact high ha hb hc (by decide : (7:G)∈([1,5,7]:List G)) h

private theorem coupled {A B C:Finset G} (ha:A.card=3) (hb:B.card=3) (hc:C.card=3)
    (a:Two (linked A)) (b:Two (linked B)) : Together A B C := by
  rcases a with ⟨a2,a4⟩|⟨a2,a8⟩|⟨a4,a8⟩ <;>
    rcases b with ⟨b2,b4⟩|⟨b2,b8⟩|⟨b4,b8⟩ <;>
      first | exact raw ha hb hc (by decide : (2:G)≠0) a2 b2
            | exact raw ha hb hc (by decide : (4:G)≠0) a4 b4
            | exact raw ha hb hc (by decide : (8:G)≠0) a8 b8

private theorem place (A B C:Finset G) (ha:A.card=3) (hb:B.card=3) (hc:C.card=3) : Together A B C := by
  rcases signs A ha with a|a
  · exact cycle (heavy hb hc ha a)
  rcases signs B hb with b|b
  · exact cycle (cycle (heavy hc ha hb b))
  rcases signs C hc with c|c
  · exact heavy ha hb hc c
  have ss {X Y Z:Finset G} (sx:X.card=3) (sy:Y.card=3) (sz:Z.card=3)
      (x:linked X 6) (y:linked Y 6) :=raw sx sy sz (by decide : (6:G)≠0) x y
  rcases a with a|a <;> rcases b with b|b <;> rcases c with c|c <;>
    first | exact ss ha hb hc a b | exact cycle (ss hb hc ha b c)
          | exact cycle (cycle (ss hc ha hb c a)) | exact coupled ha hb hc a b
          | exact cycle (coupled hb hc ha b c) | exact cycle (cycle (coupled hc ha hb c a))

theorem pack (A B C:Finset G) (sa:A.card=3) (sb:B.card=3) (sc:C.card=3) :
    ∃u v:G,Disjoint A (shift B u) ∧ Disjoint A (shift C v) ∧ Disjoint (shift B u) (shift C v) := by
  obtain ⟨a,b,c,ab,ac,bc⟩:=place A B C sa sb sc
  have move (X Y:Finset G) (p q:G) (free:Disjoint (shift X p) (shift Y q)) :
      Disjoint (shift X (p-a)) (shift Y (q-a)) := by
    rw [sub_eq_add_neg,sub_eq_add_neg,←shift_twice,←shift_twice]
    exact (disjoint_map _).mpr free
  refine ⟨b-a,c-a,?_,?_,move _ _ _ _ bc⟩
  · simpa only [sub_self,zero_shift] using move _ _ _ _ ab
  · simpa only [sub_self,zero_shift] using move _ _ _ _ ac
end N54SmallThree

namespace Toroidal54Confined
open Finset ToroidalSide54Lane ToroidalLinkedPairs
variable {I:Type*} [LinearOrder I]

theorem packed (R:I→Finset K) (P T:Finset I) (sep:Disjoint P T)
    (pc:P.card=7) (tc:T.card=6) (pairs:∀i∈P,(R i).card=2) (triples:∀i∈T,(R i).card=3)
    (mono:∀i∈T,∃r:L,∀x∈R i,lane x=r)
    (good:∀i∈P,Set.InjOn (fun x:K=> x.val%18) (R i:Set K)) : joint R (P∪T) :=
  nonloop N54SmallThree.pack R P T sep pc tc pairs triples mono good

theorem five (R:I→Finset K) (P T:Finset I) (sep:Disjoint P T)
    (pc:P.card=9) (tc:T.card=5) (pairs:∀i∈P,(R i).card=2) (triples:∀i∈T,(R i).card=3)
    (mono:∀i∈T,∃r:L,∀x∈R i,lane x=r)
    (good:∀i∈P,Set.InjOn (fun x:K=> x.val%18) (R i:Set K)) : joint R (P∪T) :=
  five_of_three N54SmallThree.pack R P T sep pc tc pairs triples mono good

end Toroidal54Confined

namespace Toroidal54Fine
open Finset Toroidal54Class ToroidalThreeHorizontal ToroidalLinkedPairs
variable {I:Type*} [LinearOrder I]

private theorem pair_zero : ∀q:Q,coarse q=0→q.val<5 := by decide +kernel
private theorem all_in_lane : ∀q:Q,5 ≤ q.val→q.val<9→coarse q=2 := by decide +kernel

private theorem confined (A:Finset K) (card:A.card=3) (w:K)
    (orientation:Toroidal54Execute.occ (shift A w)=Toroidal54Inter.shape 2) :
    ∃r:Fin 3,∀x∈A,ToroidalSide54Lane.lane x=r := by
  let E:=shift A w
  have size:E.card=3:=(card_map _).trans card
  have count:(E.filter (fun x=> ToroidalSide54Lane.lane x=0)).card=3 :=
    (ToroidalSide54Lane.slice_card E 0).symm.trans (congrFun orientation 0)
  have e:E.filter (fun x=> ToroidalSide54Lane.lane x=0)=E :=
    eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  refine ⟨-ToroidalSide54Lane.lane w,?_⟩
  intro x hx
  have hit:x+w∈E:=mem_map.mpr ⟨x,hx,rfl⟩
  have z:=(filter_eq_self.mp e) (x+w) hit
  rw [ToroidalSide54Lane.lane_add] at z
  calc
    _ = (ToroidalSide54Lane.lane x+ToroidalSide54Lane.lane w)-ToroidalSide54Lane.lane w := by abel
    _ = _ := by rw [z,zero_sub]
end Toroidal54Fine


namespace Toroidal54Fine
open Finset Toroidal54Class

def tripleCount (h:Fin 24→ℕ) : ℕ := ∑q∈univ.filter (fun q:Fin 24=>5 ≤ q.val),h q
end Toroidal54Fine


namespace Toroidal54Plus
open Finset Toroidal54Class Toroidal54Fine

def Needed (cs : List ℕ) : Prop :=
  cs.getD 3 0 ≠ 0 ∨ cs.getD 4 0 ≠ 0 ∨ cs.getD 5 0 ≠ 0
instance (cs : List ℕ) : Decidable (Needed cs) := by unfold Needed; infer_instance

/-- Preserve exactly the order of the original exceptional groups. -/
def needPlus : List (List ℕ) := exceptPlus.filter (fun cs=> decide (Needed cs))

private theorem confined_sizes :
    exceptPlus.all (fun cs=> decide (Needed cs ∨ cs.getD 2 0=5 ∨ cs.getD 2 0=6))=true := by decide +kernel
private theorem wide : ∀q:Q,9 ≤ q.val→coarse q=3 ∨ coarse q=4 ∨ coarse q=5 := by decide +kernel
private theorem low : ∀q:Q,q.val<9→(5 ≤ q.val ↔ coarse q=2) := by decide +kernel
end Toroidal54Plus


namespace N54Physical
open Finset Toroidal54Class Toroidal54Fine Toroidal54Plus ToroidalThreeHorizontal ToroidalLinkedPairs
private theorem geometric_confined (h : Q→ℕ)
    (z3:fold3 h 3=0) (z4:fold3 h 4=0) (z5:fold3 h 5=0)
    (n:fold3 h 2=5 ∨ fold3 h 2=6) : (∀q:Fin 24,9 ≤ q.val→h q=0) ∧ (tripleCount h=5 ∨ tripleCount h=6) := by
  have vanish (q:Q) (hq:9 ≤ q.val) : h q=0 := by
    have hh : h q ≤ fold3 h (coarse q) := by
      apply single_le_sum (f:=fun t=> h t) (fun _ _=> Nat.zero_le _)
      exact mem_filter.mpr ⟨mem_univ q,rfl⟩
    rcases Toroidal54Plus.wide q hq with e|e|e
    · simpa only [e,z3,Nat.le_zero] using hh
    · simpa only [e,z4,Nat.le_zero] using hh
    · simpa only [e,z5,Nat.le_zero] using hh
  have total : tripleCount h=fold3 h 2 := by
    simp only [tripleCount,fold3,sum_filter]
    apply sum_congr rfl
    intro q _
    by_cases hi:9 ≤ q.val
    · simp [vanish q hi]
    · simp only [Toroidal54Plus.low q (Nat.lt_of_not_ge hi)]
  exact ⟨vanish, total.symm ▸ n⟩


private theorem needed_eq : needPlus=([[1,12,0,0,0,3],[0,13,0,0,0,3],[0,13,0,0,1,2],[0,13,0,1,0,2],[0,13,0,1,1,1],[0,13,1,0,0,2],[11,0,0,0,0,4],[10,1,0,0,0,4],[0,11,0,0,0,4],[0,11,0,0,1,3],[0,11,0,1,0,3],[9,0,0,0,0,5],[8,1,0,0,0,5],[7,2,0,0,0,5],[6,3,0,0,0,5],[0,9,0,0,0,5],[9,0,0,0,1,4],[0,9,0,0,1,4],[9,0,0,1,0,4],[0,9,0,1,0,4],[9,0,1,0,0,4],[7,0,0,0,0,6],[6,1,0,0,0,6],[0,7,0,0,0,6],[7,0,0,0,1,5],[6,1,0,0,1,5],[0,7,0,0,1,5],[7,0,0,1,0,5],[6,1,0,1,0,5],[0,7,0,1,0,5],[7,0,0,1,1,4],[7,0,1,0,0,5],[6,1,1,0,0,5],[7,0,5,0,0,1]]:List (List ℕ)) := by decide +kernel
private theorem only_confined (h:Fin 24→ℕ) (member:List.ofFn (fold3 h)∈exceptPlus)
    (outside:List.ofFn (fold3 h)∉needPlus) :
    (∀q:Fin 24,9 ≤ q.val→h q=0) ∧ (tripleCount h=5 ∨ tripleCount h=6) := by
  let cs:=List.ofFn (fold3 h)
  by_cases works:Needed cs
  · exact False.elim (outside (List.mem_filter.mpr ⟨member,decide_eq_true works⟩))
  · have anySize:=of_decide_eq_true ((List.all_eq_true.mp Toroidal54Plus.confined_sizes) cs member)
    have three:cs.getD 3 0=0 := by
      by_contra hn
      exact works (Or.inl hn)
    have four:cs.getD 4 0=0 := by
      by_contra hn
      exact works (Or.inr (Or.inl hn))
    have five:cs.getD 5 0=0 := by
      by_contra hn
      exact works (Or.inr (Or.inr hn))
    exact geometric_confined h three four five (anySize.resolve_left works)

theorem easy_native :
  let base:Fin 24→Fin 9→ℕ := fun (j:Fin 24) (r:Fin 9) => (![2,5,17,65,257,196608,132096,67584,66576,98304,135168,70656,82176,66048,66624,147456,73728,82944,131328,66816,69696,86016,69888,81984] j:ℕ)/4^r.val%4
  let norm := fun (R:Fin 54→Finset (Fin 54)) (U:Finset (Fin 54)) (c:Fin 54→Fin 24) =>
    ∀i∈U,∃v:Fin 54,∀r:Fin 9,
      (((R i).map (Equiv.addRight v).toEmbedding).filter (fun x=> Fin.ofNat 9 x.val=r)).card=base (c i) r
  ∀(R:Fin 54→Finset (Fin 54)) (P T:Finset (Fin 54)),
  Disjoint P T → (T.card,P.card)∈([(3,13),(4,11),(5,9),(6,7)]:List (ℕ×ℕ)) →
  (∀i∈P,(R i).card=2) → (∀i∈T,(R i).card=3) →
  (∀i∈P,Set.InjOn (fun x:Fin 54=> x.val%18) (R i:Set _)) →
  let U:=P∪T
  (¬∃c:Fin 54→Fin 24, norm R U c ∧
    (let h:=fun j:Fin 24=>(U.filter (fun i=> c i=j)).card
     List.ofFn (fun j:Fin 6 => ∑q∈Finset.univ.filter (fun q:Fin 24 => (![0,1,1,0,1,2,2,2,2,3,3,3,3,3,3,4,4,4,4,4,4,5,5,5] q:Fin 6)=j),h q)∈([[1,12,0,0,0,3],[0,13,0,0,0,3],[0,13,0,0,1,2],[0,13,0,1,0,2],[0,13,0,1,1,1],[0,13,1,0,0,2],[11,0,0,0,0,4],[10,1,0,0,0,4],[0,11,0,0,0,4],[0,11,0,0,1,3],[0,11,0,1,0,3],[9,0,0,0,0,5],[8,1,0,0,0,5],[7,2,0,0,0,5],[6,3,0,0,0,5],[0,9,0,0,0,5],[9,0,0,0,1,4],[0,9,0,0,1,4],[9,0,0,1,0,4],[0,9,0,1,0,4],[9,0,1,0,0,4],[7,0,0,0,0,6],[6,1,0,0,0,6],[0,7,0,0,0,6],[7,0,0,0,1,5],[6,1,0,0,1,5],[0,7,0,0,1,5],[7,0,0,1,0,5],[6,1,0,1,0,5],[0,7,0,1,0,5],[7,0,0,1,1,4],[7,0,1,0,0,5],[6,1,1,0,0,5],[7,0,5,0,0,1]]:List (List ℕ)))) →
  ∃w:Fin 54→Fin 54,∀i∈U,∀j∈U,i≠j→Disjoint
    ((R i).map (Equiv.addRight (w i)).toEmbedding) ((R j).map (Equiv.addRight (w j)).toEmbedding) := by
  classical
  dsimp only
  intro A P T dis mem two three good
  intro strange
  have band:3 ≤ T.card ∧ T.card ≤ 6 ∧ P.card=19-2*T.card := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with e|e|e|e <;> obtain ⟨e1,e2⟩:=Prod.mk.inj e <;> omega
  have size:=band.2.2
  let U:=P∪T
  obtain ⟨kind,v,w,ori⟩:=family A P T two three
  have rank i (hi:i∈P∪T):=(ori i hi).1
  have rough i (hi:i∈P∪T):=(ori i hi).2.2
  let h:=hist U kind
  have norm:normal A U kind:=(normal_iff _ _ _).mpr (fun i hi=>⟨v i,(ori i hi).2.1⟩)
  have outside:List.ofFn (fold3 h)∉needPlus := by
    intro member
    exact strange ⟨kind,norm,needed_eq ▸ member⟩
  have fits:=Toroidal54CoarseCover.cover_rows P T dis kind rank band.1 band.2.1 size
  rcases fits with ⟨s,valid⟩|exceptional
  · rw [hist_coarse] at valid
    apply Toroidal54Inter.execute ToroidalSide18Seven.pack A (fun i=> coarse (kind i)) U s
      (fun i hi=>⟨w i,rough i hi⟩)
    · intro i hi zero
      exact good i ((rank i hi).mp (Toroidal54Fine.pair_zero (kind i) zero))
    · exact valid
  rcases Toroidal54Plus.upgrade (fold3 (hist (P∪T) kind)) exceptional with ⟨s,valid⟩|remaining
  · rw [hist_coarse] at valid
    apply execute_plus ToroidalSide18Seven.pack A (fun i=> coarse (kind i)) U s
      (fun i hi=>⟨w i,rough i hi⟩)
    · intro i hi zero
      exact good i ((rank i hi).mp (Toroidal54Fine.pair_zero (kind i) zero))
    · exact valid
  obtain ⟨none,t⟩:=only_confined h remaining outside
  have hiTriple (i) (it:i∈T):5≤(kind i).val := by
    have no:i∉P:=fun ip=> disjoint_left.mp dis ip it
    exact Nat.le_of_not_gt (fun lo=> no ((rank i (mem_union_right P it)).mp lo))
  have mono (i) (it:i∈T) : ∃r:Fin 3,∀x∈A i,ToroidalSide54Lane.lane x=r := by
    have inU:i∈U:=mem_union_right P it
    have pos:0 < h (kind i):=card_pos.mpr ⟨i,mem_filter.mpr ⟨inU,rfl⟩⟩
    have upper:(kind i).val<9:=Nat.lt_of_not_ge (fun high=>(Nat.ne_of_gt pos) (none (kind i) high))
    have eq:=Toroidal54Fine.all_in_lane (kind i) (hiTriple i it) upper
    apply Toroidal54Fine.confined (A i) (three i it) (w i)
    simpa only [eq] using rough i inU
  have tk:tripleCount h=T.card:=hist_triple P T kind dis rank
  rcases t with t|t
  · apply Toroidal54Confined.five A P T dis (by omega) (by omega) two three mono good
  · apply Toroidal54Confined.packed A P T dis (by omega) (by omega) two three mono good
end N54Physical

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := N54Physical.easy_native
