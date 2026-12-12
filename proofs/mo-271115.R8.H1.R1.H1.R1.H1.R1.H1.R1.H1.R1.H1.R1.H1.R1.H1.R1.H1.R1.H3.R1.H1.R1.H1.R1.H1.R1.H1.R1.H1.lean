import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Nine-lane schedules up to multiplication by a unit modulo nine. Credit: @Katsurado -/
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

namespace Toroidal54Class
open Finset
abbrev Q := Fin 24
def coarse : Q→Fin 6 := ![0,1,1,0,1,2,2,2,2,3,3,3,3,3,3,4,4,4,4,4,4,5,5,5]
def fold3 (h:Q→ℕ) (j:Fin 6) : ℕ := ∑q∈univ.filter (fun q=> coarse q=j),h q
end Toroidal54Class

namespace ToroidalSide18Seven
def parts : ℕ → ℕ → List (List ℕ)
  | 0,s => if s=0 then [[]] else []
  | n+1,s => (List.range (s+1)).flatMap (fun a=>(parts n (s-a)).map (a::·))

theorem parts_mem (v : List ℕ) : v∈parts v.length v.sum := by
  induction v with
  | nil => decide
  | cons a l ih =>
    simp only [List.length_cons,List.sum_cons,parts,List.mem_flatMap]
    exact ⟨a,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨l,by simpa using ih,rfl⟩⟩
end ToroidalSide18Seven

namespace Toroidal54FineGroups
open Finset Toroidal54Class ToroidalSide18Seven

def ranks (j:Fin 6) : List Q :=
  ![[0,3],[1,2,4],[5,6,7,8],[9,10,11,12,13,14],
    [15,16,17,18,19,20],[21,22,23]] j

def group (h:Q→ℕ) (j:Fin 6) := (ranks j).map h

def rebuild (a b d e x y:List ℕ) : Q→ℕ :=
  ![x.getD 0 0,y.getD 0 0,y.getD 1 0,x.getD 1 0,y.getD 2 0,
    a.getD 0 0,a.getD 1 0,a.getD 2 0,a.getD 3 0,
    b.getD 0 0,b.getD 1 0,b.getD 2 0,b.getD 3 0,b.getD 4 0,b.getD 5 0,
    d.getD 0 0,d.getD 1 0,d.getD 2 0,d.getD 3 0,d.getD 4 0,d.getD 5 0,
    e.getD 0 0,e.getD 1 0,e.getD 2 0]

theorem rebuild_groups (h:Q→ℕ) :
    rebuild (group h 2) (group h 3) (group h 4) (group h 5) (group h 0) (group h 1)=h := by
  funext q
  fin_cases q <;> rfl

private theorem fibers : ∀j:Fin 6,(ranks j).toFinset=univ.filter (fun i=> coarse i=j) := by
  decide +kernel
private theorem no_repeat : ∀j:Fin 6,(ranks j).Nodup := by decide +kernel

theorem group_mem (h:Q→ℕ) (j:Fin 6) :
    group h j∈parts (ranks j).length (fold3 h j) := by
  have eq : (group h j).sum=fold3 h j := by
    rw [fold3,←fibers]
    exact (List.sum_toFinset h (no_repeat j)).symm
  have member:=parts_mem (group h j)
  rw [eq] at member
  simpa only [group,List.length_map] using member

theorem coverage (exceptions:List (List ℕ)) (Accept:(Q→ℕ)→Prop)
    (checked:∀cs∈exceptions,
      ∀a∈parts 4 (cs.getD 2 0), ∀b∈parts 6 (cs.getD 3 0),
      ∀d∈parts 6 (cs.getD 4 0), ∀e∈parts 3 (cs.getD 5 0),
      ∀x∈parts 2 (cs.getD 0 0), ∀y∈parts 3 (cs.getD 1 0),
      Accept (rebuild a b d e x y)) (h:Q→ℕ) (exc:List.ofFn (fold3 h)∈exceptions) : Accept h := by
  have out:=checked (List.ofFn (fold3 h)) exc (group h 2) (group_mem h 2)
    (group h 3) (group_mem h 3) (group h 4) (group_mem h 4) (group h 5) (group_mem h 5)
    (group h 0) (group_mem h 0) (group h 1) (group_mem h 1)
  rwa [rebuild_groups] at out

end Toroidal54FineGroups

namespace Toroidal54Fine
open Finset Toroidal54Class

def tripleCount (h:Fin 24→ℕ) : ℕ := ∑q∈univ.filter (fun q:Fin 24=>5 ≤ q.val),h q

def Accept (h:Fin 24→ℕ) : Prop :=
  (∃s,ToroidalSide54NineLayers.run9 h 0 s=true) ∨
  ((∀q:Fin 24,9 ≤ q.val→h q=0) ∧ (tripleCount h=5 ∨ tripleCount h=6))

end Toroidal54Fine

namespace Toroidal54FineAudit
open ToroidalSide18Seven Toroidal54FineGroups Toroidal54Fine

abbrev Triple := List ℕ × List ℕ × List ℕ × List ℕ
abbrev Pair := List ℕ × List ℕ
abbrev Test := (Fin 24→ℕ) → ℕ → Bool

/-- The outer factors in these products vary more slowly. -/
def triples (cs:List ℕ) : List Triple :=
  (parts 4 (cs.getD 2 0)) ×ˢ ((parts 6 (cs.getD 3 0)) ×ˢ
    ((parts 6 (cs.getD 4 0)) ×ˢ (parts 3 (cs.getD 5 0))))
def pairs (cs:List ℕ) : List Pair :=
  (parts 2 (cs.getD 0 0)) ×ˢ (parts 3 (cs.getD 1 0))

def shape (t:Triple) (p:Pair) : Fin 24→ℕ :=
  rebuild t.1 t.2.1 t.2.2.1 t.2.2.2 p.1 p.2

def audit_pairs (check:Test) (t:Triple) : List Pair → List ℕ → Bool
 | [],[] => true
 | p::ps,w::ws => check (shape t p) w && audit_pairs check t ps ws
 | _,_ => false

def audit (check:Test) (cs:List ℕ) : List Triple → List (List ℕ) → Bool
 | [],[] => true
 | t::ts,w::ws => audit_pairs check t (pairs cs) w && audit check cs ts ws
 | _,_ => false

def Good (cs:List ℕ) (ts:List Triple) : Prop :=
  ∀t∈ts,∀x∈parts 2 (cs.getD 0 0),∀y∈parts 3 (cs.getD 1 0),Accept (shape t (x,y))

theorem pairs_sound (check:Test) (sound:∀h w,check h w=true → Accept h)
    (t:Triple) (ps:List Pair) (ws:List ℕ) (ok:audit_pairs check t ps ws=true) :
    ∀p∈ps,Accept (shape t p) := by
  induction ps generalizing ws with
  | nil => simp
  | cons p ps ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨hit,rest⟩:=Bool.and_eq_true_iff.mp ok
      intro a ha
      rcases List.mem_cons.mp ha with rfl|later
      · exact sound _ _ hit
      · exact ih ws rest a later

theorem good_of_audit (check:Test) (sound:∀h w,check h w=true → Accept h)
    (cs:List ℕ) (ts:List Triple) (books:List (List ℕ)) (ok:audit check cs ts books=true) :
    Good cs ts := by
  induction ts generalizing books with
  | nil => intro t ht;contradiction
  | cons t ts ih =>
    cases books with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨row,rest⟩:=Bool.and_eq_true_iff.mp ok
      intro a ha x hx y hy
      rcases List.mem_cons.mp ha with rfl|later
      · exact pairs_sound check sound _ _ _ row (x,y) (List.mem_product.mpr ⟨hx,hy⟩)
      · exact ih ws rest a later x hx y hy

theorem good_append (cs:List ℕ) (l r:List Triple) (hl:Good cs l) (hr:Good cs r) :
    Good cs (l++r) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (hl t) (hr t)

def chunk (cs:List ℕ) (start count:ℕ) : List Triple := ((triples cs).drop start).take count

theorem join_chunks (cs:List ℕ) (start m n:ℕ)
    (head:Good cs (chunk cs start m)) (tail:Good cs (chunk cs (start+m) n)) :
    Good cs (chunk cs start (m+n)) := by
  unfold chunk at *
  rw [List.take_add,List.drop_drop]
  exact good_append cs _ _ head tail

theorem all_of_chunk (cs:List ℕ) (count:ℕ) (len:(triples cs).length ≤ count)
    (ok:Good cs (chunk cs 0 count)) : Good cs (triples cs) := by
  simpa only [chunk,List.drop_zero,List.take_of_length_le len] using ok

/-- Computes the coverage length without constructing the product. -/
theorem triples_length (cs:List ℕ) :
    (triples cs).length=(parts 4 (cs.getD 2 0)).length*((parts 6 (cs.getD 3 0)).length*
      ((parts 6 (cs.getD 4 0)).length*(parts 3 (cs.getD 5 0)).length)) := by
  simp only [triples,List.length_product]

theorem grouped (cs:List ℕ) (ok:Good cs (triples cs)) :
    ∀a∈parts 4 (cs.getD 2 0), ∀b∈parts 6 (cs.getD 3 0),
    ∀d∈parts 6 (cs.getD 4 0), ∀e∈parts 3 (cs.getD 5 0),
    ∀x∈parts 2 (cs.getD 0 0), ∀y∈parts 3 (cs.getD 1 0), Accept (rebuild a b d e x y) := by
  intro a ha b hb d hd e he x hx y hy
  have mem:(a,b,d,e)∈triples cs:=
    List.mem_product.mpr ⟨ha,List.mem_product.mpr ⟨hb,List.mem_product.mpr ⟨hd,he⟩⟩⟩
  exact ok _ mem x hx y hy

end Toroidal54FineAudit

namespace Toroidal54Fast
open ToroidalSide54NineLayers
abbrev B : ℕ := 1024
def encode : (n:ℕ) → (Fin n→ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => f 0+B*encode n (fun i=> f i.succ)

def digit (z i:ℕ) := (z / B^i)%B
def bump (j k:ℕ) := B^j*k

def slot0 : Fin 24→Fin 9 := ![0,0,0,0,0,8,5,5,2,7,6,5,4,4,3,7,6,5,4,4,3,6,4,3]
def slot1 : Fin 24→Fin 9 := ![0,1,2,3,4,8,8,5,5,7,8,6,7,4,5,8,6,7,8,5,6,7,6,7]
def slot2 : Fin 24→Fin 9 := ![0,0,0,0,0,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8]

def readStep (word:ℕ) : Step :=
  ⟨Fin.ofNat 24 (word%32), Fin.ofNat 9 ((word/32)%16), (word/512)%16⟩

def test (o:ℕ) (s:Step) : Bool :=
  if s.j.val<5 then
    if s.j=0 then decide (2*(digit o s.r.val+2*(s.k-1))<6)
    else decide (fits9 s.k (digit o s.r.val) (digit o (s.r+Fin.ofNat 9 s.j.val).val))
  else decide (s.k=1 ∧ digit o (s.r+slot0 s.j).val+digit o (s.r+slot1 s.j).val+
    digit o (s.r+slot2 s.j).val<6)

def addSites (o:ℕ) (s:Step) :=
  o + bump (s.r+slot0 s.j).val s.k + bump (s.r+slot1 s.j).val s.k +
    (if s.j.val<5 then 0 else bump (s.r+slot2 s.j).val s.k)

def go : ℕ→ℕ→ℕ→ℕ→Bool
  | 0,h,_,w => decide (w=0 ∧ h=0)
  | f+1,h,o,w =>
    if w=0 then decide (h=0)
    else let s:=readStep w
         decide (0 < s.k ∧ s.k ≤ digit h s.j.val) && test o s &&
           go f (h-bump s.j.val s.k) (addSites o s) (w/8192)

def bounded (h:Fin 24→ℕ) : Bool := decide (∀i,h i < B)
def ok (h:Fin 24→ℕ) (word:ℕ) : Bool := bounded h && go 20 (encode 24 h) 0 word
end Toroidal54Fast

namespace Toroidal54Fast

def unit {n:ℕ} (j:Fin n) (k:ℕ) (i:Fin n) := if i=j then k else 0

theorem encode_zero (n:ℕ) : encode n (fun _=>0)=0 := by
  induction n with
  | zero=> rfl
  | succ n ih=> simp only [encode,ih,Nat.mul_zero,Nat.add_zero]

theorem encode_add (n:ℕ) (f g:Fin n→ℕ) :
    encode n (fun i=> f i+g i)=encode n f+encode n g := by
  induction n with
  | zero=> rfl
  | succ n ih=>
    simp only [encode]
    rw [ih (fun i=> f i.succ) (fun i=> g i.succ)]
    ring

theorem encode_unit (n:ℕ) (j:Fin n) (k:ℕ) : encode n (unit j k)=bump j.val k := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun t=>?_) j
    · simp [unit,encode,bump,encode_zero,Fin.succ_ne_zero]
    · change unit t.succ k 0+B*encode n (fun i=> unit t.succ k i.succ)=_
      have f:(fun i=> unit t.succ k i.succ)=unit t k:=by funext i;simp [unit]
      rw [f,ih]
      have z:(0:Fin (n+1))≠t.succ:=Ne.symm (Fin.succ_ne_zero t)
      simp [unit,bump,z,pow_succ']
      <;> ring

theorem digit_encode (n:ℕ) (f:Fin n→ℕ) (small:∀i,f i < B) (i:Fin n) :
    digit (encode n f) i.val=f i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases ?_ (fun j=>?_) i
    · simp only [digit,Fin.val_zero,pow_zero,Nat.div_one,encode]
      change (f 0+1024*encode n (fun r=> f r.succ))%1024=f 0
      have :=small 0
      change f 0<1024 at this
      omega
    · let g:=fun r=> f (Fin.succ r)
      have lower:(f 0+B*encode n g)/B=encode n g:=by
        have :=small 0
        change f 0<1024 at this
        change (f 0+1024*encode n g)/1024=encode n g
        omega
      change ((f 0+B*encode n g)/B^(j.val+1))%B=g j
      rw [pow_succ',←Nat.div_div_eq_div_mul,lower]
      exact ih g (fun t=> small t.succ) j

end Toroidal54Fast

namespace Toroidal54Fast
open Finset ToroidalSide54NineLayers
abbrev J := Fin 24
abbrev L := Fin 9

private theorem fields : ∀(j:J)(a r:L), rotate9 j a r=
    unit (a+slot0 j) 1 r+unit (a+slot1 j) 1 r+unit (a+slot2 j) (if j.val<5 then 0 else 1) r := by
  decide +kernel

theorem upper : ∀(j:J)(a r:L),rotate9 j a r ≤ 3 := by decide +kernel

theorem digit_test (o:L→ℕ) (small:∀i,o i < B) (s:Step) :
    test (encode 9 o) s=allowed9 o s := by
  by_cases p:s.j.val<5
  · simp only [test,allowed9,if_pos p,digit_encode 9 o small]
  · have eq:(∑u,o u*rotate9 s.j s.r u)=
        o (s.r+slot0 s.j)+o (s.r+slot1 s.j)+o (s.r+slot2 s.j) := by
      simp [fields,p,unit,Nat.mul_add,Finset.sum_add_distrib,mul_ite]
    simp only [test,allowed9,if_neg p,digit_encode 9 o small,eq]

private theorem times_unit (n:ℕ) (i j:L) (k:ℕ) : n*unit j k i=unit j (n*k) i := by
  by_cases e:i=j <;> simp [e,unit]

theorem encode_advance (o:L→ℕ) (s:Step) : encode 9 (advance9 o s)=addSites (encode 9 o) s := by
  let a:=s.r+slot0 s.j
  let b:=s.r+slot1 s.j
  let c:=s.r+slot2 s.j
  let k:=if s.j.val<5 then 0 else s.k
  have eq:advance9 o s=fun t=>((o t+unit a s.k t)+unit b s.k t)+unit c k t:=by
    funext t
    by_cases p:s.j.val<5 <;>
      simp [advance9,fields,Nat.mul_add,times_unit,k,a,b,c,p,Nat.add_assoc]
  rw [eq,encode_add,encode_add,encode_add,encode_unit,encode_unit,encode_unit]
  by_cases p:s.j.val<5 <;> simp [addSites,a,b,c,k,p,bump]

theorem encode_consume (h:J→ℕ) (s:Step) (cap:s.k ≤ h s.j) :
    encode 24 (consume9 h s)=encode 24 h-bump s.j.val s.k := by
  have eq:h=fun t=> consume9 h s t+unit s.j s.k t:=by
    funext t
    by_cases e:t=s.j <;> simp [consume9,unit,e,Nat.sub_add_cancel cap]
  have sum:=congrArg (encode 24) eq
  rw [encode_add,encode_unit] at sum
  omega

end Toroidal54Fast

namespace Toroidal54Fast
open ToroidalSide54NineLayers

private theorem finish (h:J→ℕ) (small:∀i,h i < B) (e:encode 24 h=0) : ∀i,h i=0 := by
  intro i
  have d:=digit_encode 24 h small i
  simpa only [e,digit,Nat.zero_div,Nat.zero_mod] using d.symm

private theorem go_sound (fuel:ℕ) (h:J→ℕ) (o:L→ℕ) (word:ℕ)
    (hs:∀i,h i < B) (room:∀i,o i+45*fuel < B)
    (ok:go fuel (encode 24 h) (encode 9 o) word=true) :
    ∃steps,run9 h o steps=true := by
  induction fuel generalizing h o word with
  | zero =>
    have e:word=0 ∧ encode 24 h=0:=of_decide_eq_true ok
    exact ⟨[],decide_eq_true (finish h hs e.2)⟩
  | succ fuel ih =>
    by_cases zero:word=0
    · rw [go,if_pos zero] at ok
      exact ⟨[],decide_eq_true (finish h hs (of_decide_eq_true ok))⟩
    let s:=readStep word
    have small (i) : o i < B:=by have:=room i;omega
    have pre : ((0 < s.k ∧ s.k ≤ h s.j) ∧ allowed9 o s=true) ∧
        go fuel (encode 24 h-bump s.j.val s.k) (addSites (encode 9 o) s) (word/8192)=true := by
      rw [go,if_neg zero] at ok
      change ((decide (0 < s.k ∧ s.k ≤ digit (encode 24 h) s.j.val) && test (encode 9 o) s) &&
        go fuel (encode 24 h-bump s.j.val s.k) (addSites (encode 9 o) s) (word/8192))=true at ok
      simpa only [Bool.and_eq_true,decide_eq_true_eq,digit_encode 24 h hs,digit_test o small] using ok
    obtain ⟨⟨⟨kp,cap⟩,pass⟩,tail⟩:=pre
    rw [←encode_advance,←encode_consume h s cap] at tail
    have smallH (i):consume9 h s i < B:=by
      by_cases e:i=s.j
      · exact lt_of_le_of_lt (by simp [consume9,e]) (hs i)
      · simpa only [consume9,if_neg e] using hs i
    have smallO (i):advance9 o s i+45*fuel < B:=by
      have mk:s.k ≤ 15:=by
        have:=Nat.mod_lt (word/512) (by decide : 0<16)
        change (word/512)%16 ≤ 15;omega
      have cost:=Nat.mul_le_mul mk (upper s.j s.r i)
      have orig:=room i
      change o i+s.k*rotate9 s.j s.r i+45*fuel < B
      omega
    obtain ⟨rest,good⟩:=ih _ _ _ smallH smallO tail
    exact ⟨s::rest,by simp only [run9,Bool.and_eq_true,decide_eq_true_eq,kp,cap,pass,good,and_self]⟩

theorem ok_sound (h:J→ℕ) (word:ℕ) (accepted:ok h word=true) : ∃s,run9 h 0 s=true := by
  obtain ⟨range,yes⟩:=Bool.and_eq_true_iff.mp accepted
  apply go_sound 20 h (fun _=>0) word (of_decide_eq_true range) (fun _=>(by decide : 0+45*20 < B))
  rw [encode_zero]
  exact yes
end Toroidal54Fast

namespace Toroidal54Leaf
open Toroidal54Fine Toroidal54FineAudit
def special (h:Fin 24→ℕ) : Prop :=
  (∀q:Fin 24,9 ≤ q.val→h q=0) ∧ (tripleCount h=5 ∨ tripleCount h=6)
instance (h:Fin 24→ℕ) : Decidable (special h):=by unfold special;infer_instance
def check (h:Fin 24→ℕ) (w:ℕ) : Bool :=
  if w=0 then decide (special h) else Toroidal54Fast.ok h w
def Sound := ∀h w,check h w=true→Accept h
def unpack (width:ℕ) : ℕ→ℕ→List ℕ
 | 0,_ => []
 | n+1,w => w%(2^width) :: unpack width n (w >>> width)
def books (m:ℕ) (rows:List (ℕ×ℕ)) := rows.map (fun p=> unpack p.1 m p.2)
def Segment (cs:List ℕ) (lo n:ℕ) : Prop := Sound→Good cs (chunk cs lo n)
theorem of_check (cs:List ℕ) (lo n m:ℕ) (rows:List (ℕ×ℕ))
    (ok:audit check cs (chunk cs lo n) (books m rows)=true) : Segment cs lo n :=
  fun sound=> good_of_audit check sound cs _ _ ok
theorem append (cs:List ℕ) (lo n m:ℕ) (a:Segment cs lo n) (b:Segment cs (lo+n) m) :
    Segment cs lo (n+m) := fun sound=> join_chunks cs lo n m (a sound) (b sound)
end Toroidal54Leaf

namespace Toroidal54Leaf
theorem sound : Sound := by
  intro h w ok
  by_cases z:w=0
  · subst w
    right
    exact of_decide_eq_true (by simpa only [check,eq_self,ite_true] using ok : decide (special h)=true)
  · left
    exact Toroidal54Fast.ok_sound h w (by simpa only [check,if_neg z] using ok)
end Toroidal54Leaf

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


namespace N54Numeric
open Finset Toroidal54Class
def groups : List (List ℕ) := [[1,12,0,0,0,3],[0,13,0,0,0,3],[0,13,0,0,1,2],[0,13,0,1,0,2],[0,13,0,1,1,1],[0,13,1,0,0,2],[11,0,0,0,0,4],[10,1,0,0,0,4],[0,11,0,0,0,4],[0,11,0,0,1,3],[0,11,0,1,0,3],[9,0,0,0,0,5],[8,1,0,0,0,5],[7,2,0,0,0,5],[6,3,0,0,0,5],[0,9,0,0,0,5],[9,0,0,0,1,4],[0,9,0,0,1,4],[9,0,0,1,0,4],[0,9,0,1,0,4],[9,0,1,0,0,4],[7,0,0,0,0,6],[6,1,0,0,0,6],[0,7,0,0,0,6],[7,0,0,0,1,5],[6,1,0,0,1,5],[0,7,0,0,1,5],[7,0,0,1,0,5],[6,1,0,1,0,5],[0,7,0,1,0,5],[7,0,0,1,1,4],[7,0,1,0,0,5],[6,1,1,0,0,5],[7,0,5,0,0,1]]
theorem complete (h:Fin 24→ℕ) (listed:List.ofFn (fold3 h)∈groups)
    (ok:Toroidal54Fine.Accept h) : accept h := by
  rcases ok with plan|special
  · exact (accept_iff h).mpr plan
  have tag : ∀q:Fin 24,3≤(coarse q).val → 9 ≤ q.val := by decide +kernel
  have empty (j:Fin 6) (hi:3 ≤ j.val) : fold3 h j=0 := by
    apply sum_eq_zero
    intro q mem
    exact special.1 q (tag q ((mem_filter.mp mem).2.symm ▸ hi))
  have live : ∀cs∈groups, ¬(cs.getD 3 0=0 ∧ cs.getD 4 0=0 ∧ cs.getD 5 0=0) := by
    decide +kernel
  exact False.elim ((live _ listed) ⟨empty 3 (by decide),empty 4 (by decide),empty 5 (by decide)⟩)
end N54Numeric

namespace Toroidal54Orbit
open ToroidalSide54NineLayers
abbrev U := Fin 6
abbrev J := Fin 24
abbrev V := Fin 9
def mul (u:U) (v:V) : V := (![1,2,4,5,7,8] u : V)*v
def undo (u:U) : U := ![0,3,4,1,2,5] u
def rank (u:U) (j:J) : J := (![![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23],![0,2,4,3,1,5,7,6,8,16,18,20,17,15,19,10,13,14,9,11,12,22,23,21],![0,4,1,3,2,5,6,7,8,13,9,12,14,10,11,18,15,19,16,20,17,23,21,22],![0,4,1,3,2,5,7,6,8,18,15,19,20,16,17,13,9,12,10,14,11,23,21,22],![0,2,4,3,1,5,6,7,8,10,13,14,11,9,12,16,18,20,15,17,19,22,23,21],![0,1,2,3,4,5,7,6,8,15,16,17,19,18,20,9,10,11,13,12,14,21,22,23]]) u j
def phase (u:U) (j:J) : V := (![![0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],![0,0,0,6,8,8,2,2,2,8,8,4,0,0,2,8,8,2,0,2,8,8,0,8],![0,0,8,0,7,6,6,6,0,6,7,7,2,8,6,6,7,6,8,8,7,7,8,6],![0,5,0,6,0,5,8,8,2,0,5,8,5,5,8,0,5,0,5,8,7,5,5,0],![0,7,5,0,0,3,3,3,0,5,7,3,5,3,4,5,7,5,3,3,7,7,3,5],![0,8,7,6,5,2,5,5,2,3,4,5,6,6,7,3,4,5,6,6,7,4,6,3]]) u j
def pos (u:U) (j:J) (r:V) : V := mul u r+phase u j
def turn (u:U) (s:Step) : Step := ⟨rank u s.j,pos u s.j s.r,s.k⟩
def pull (u:U) (h:J→ℕ) : J→ℕ := fun j=> h (rank u j)

private theorem inverse : ∀u:U,(∀v:V,mul (undo u) (mul u v)=v ∧ mul u (mul (undo u) v)=v) ∧
    (∀j:J,rank (undo u) (rank u j)=j ∧ rank u (rank (undo u) j)=j) := by decide +kernel
def lanes (u:U) : V ≃ V := ⟨mul u,mul (undo u),fun x=>((inverse u).1 x).1,fun x=>((inverse u).1 x).2⟩
def kinds (u:U) : J ≃ J := ⟨rank u,rank (undo u),fun x=>((inverse u).2 x).1,fun x=>((inverse u).2 x).2⟩

private theorem rank_type : ∀(u:U)(j:J), ((rank u j).val<5 ↔ j.val<5) ∧
    (rank u j=0 ↔ j=0) ∧ (9≤(rank u j).val ↔ 9 ≤ j.val) := by decide +kernel
private theorem mono_pos : ∀(u:U)(r:V),pos u 0 r=mul u r := by decide +kernel
private theorem pair_pos : ∀(u:U)(j:J)(r:V), j.val<5 →
    (pos u j r=mul u r ∧ pos u j r+Fin.ofNat 9 (rank u j).val=mul u (r+Fin.ofNat 9 j.val)) ∨
      (pos u j r=mul u (r+Fin.ofNat 9 j.val) ∧ pos u j r+Fin.ofNat 9 (rank u j).val=mul u r) := by
  decide +kernel

private theorem base_image : ∀(u:U)(j:J)(v:V),base j v=base (rank u j) (mul u v-phase u j) := by
  decide +kernel
private theorem minus : ∀(u:U)(r v:V),mul u (v-r)=mul u v-mul u r := by decide +kernel
theorem shape_image (u:U) (j:J) (r v:V) :
    rotate9 j r v=rotate9 (rank u j) (pos u j r) (mul u v) := by
  unfold rotate9 pos
  rw [base_image u j (v-r),minus]
  congr 1
  abel

private theorem symmetric (k a b:ℕ) : fits9 k a b ↔ fits9 k b a := by unfold fits9;omega

private theorem permitted (u:U) (O:V→ℕ) (s:Step) :
    allowed9 (fun v=> O (mul u v)) s=allowed9 O (turn u s) := by
  unfold allowed9 turn
  simp only
  obtain ⟨r5,r0,_⟩:=rank_type u s.j
  by_cases pair:s.j.val<5
  · rw [if_pos pair,if_pos (r5.mpr pair)]
    by_cases mono:s.j=0
    · rw [if_pos mono,if_pos (r0.mpr mono),mono,mono_pos]
    · rw [if_neg mono,if_neg (fun e=> mono (r0.mp e))]
      rcases pair_pos u s.j s.r pair with ⟨a,b⟩|⟨a,b⟩
      · rw [b,a]
      · rw [b,a]
        exact decide_eq_decide.mpr (symmetric ..)
  · rw [if_neg pair,if_neg (fun e=> pair (r5.mp e))]
    have dot:(∑v:V,O (mul u v)*rotate9 s.j s.r v)=
        ∑w:V,O w*rotate9 (rank u s.j) (pos u s.j s.r) w := by
      calc
        _=∑v:V,O (mul u v)*rotate9 (rank u s.j) (pos u s.j s.r) (mul u v) := by
          apply Finset.sum_congr rfl;intro v _;rw [shape_image u s.j s.r v]
        _=_ := (lanes u).sum_comp (fun w=> O w*rotate9 (rank u s.j) (pos u s.j s.r) w)
    rw [dot]

private theorem next_hist (u:U) (H:J→ℕ) (s:Step) :
    consume9 (pull u H) s=pull u (consume9 H (turn u s)) := by
  funext j
  have eq:rank u j=rank u s.j ↔ j=s.j := (kinds u).injective.eq_iff
  simp [consume9,pull,turn,eq]
private theorem next_occ (u:U) (O:V→ℕ) (s:Step) :
    advance9 (fun v=> O (mul u v)) s=fun v=> advance9 O (turn u s) (mul u v) := by
  funext v
  simp only [advance9,turn,shape_image u s.j s.r v]

/-- Every placement schedule survives multiplication of all lane labels by a unit modulo nine. -/
theorem transport (u:U) (plan:List Step) (H:J→ℕ) (O:V→ℕ) :
    run9 (pull u H) (fun v=> O (mul u v)) plan=true →
      run9 H O (plan.map (turn u))=true := by
  induction plan generalizing H O with
  | nil =>
    intro h
    have all:∀j:J,H (rank u j)=0:=of_decide_eq_true h
    apply decide_eq_true
    intro j
    obtain ⟨i,hi⟩:=(kinds u).surjective j
    exact hi ▸ all i
  | cons s rest ih =>
    simp only [List.map_cons,run9,Bool.and_eq_true,decide_eq_true_eq]
    rintro ⟨⟨quota,ok⟩,remaining⟩
    refine ⟨⟨quota,(permitted u O s) ▸ ok⟩,ih _ _ ?_⟩
    rwa [next_hist,next_occ] at remaining

theorem from_orbit (u:U) (H:J→ℕ) (ok:∃s,run9 (pull u H) 0 s=true) : ∃s,run9 H 0 s=true := by
  obtain ⟨s,accepted⟩:=ok
  exact ⟨_,transport u s H 0 accepted⟩

end Toroidal54Orbit
namespace Toroidal54Orbit
open Finset Toroidal54Class ToroidalSide54NineLayers

/-- Units are indexed by their residues 1, 2, 4, 5, 7, 8. -/
def product (u v:U) : U :=
  (![![0,1,2,3,4,5],![1,2,5,0,3,4],![2,5,4,1,0,3],
    ![3,0,1,4,5,2],![4,3,0,5,2,1],![5,4,3,2,1,0]] u) v
private theorem product_rank : ∀(u v:U)(j:J),rank (product u v) j=rank u (rank v j) := by
  decide +kernel
theorem pull_product (u v:U) (h:J→ℕ):pull v (pull u h)=pull (product u v) h := by
  funext j;simp [pull,product_rank]

/-- Read the 24 counts in their existing lexicographic order. Their values
in the finite certificate are below sixteen. No injectivity is needed. -/
def key (h:J→ℕ) := (List.ofFn h).foldl (fun w x=>16*w+x) 0
def Canonical (h:J→ℕ) := ∀u:U,key h ≤ key (pull u h)
theorem representative (h:J→ℕ) : ∃u:U,Canonical (pull u h) := by
  obtain ⟨u,_,least⟩:=univ.exists_min_image (fun v:U=> key (pull v h)) univ_nonempty
  refine ⟨u,fun v=>?_⟩
  rw [pull_product]
  exact least _ (mem_univ _)

/-- Reflection exchanges the two three-cell shapes having a double residue
and a single residue. The other four coarse shapes keep their type. -/
def coarseMap (u:U) (j:Fin 6) : Fin 6 := if u.val%2=1 then ![0,1,2,4,3,5] j else j
private theorem same_coarse : ∀(u:U)(i:J)(j:Fin 6),coarse i=j ↔ coarse (rank u i)=coarseMap u j := by
  decide +kernel
theorem fold_pull (u:U) (h:J→ℕ) (j:Fin 6) : fold3 (pull u h) j=fold3 h (coarseMap u j) := by
  simp only [fold3,pull,sum_filter]
  calc
    _=∑i:J,if coarse (rank u i)=coarseMap u j then h (rank u i) else 0 := by
      apply sum_congr rfl;intro i _;by_cases he:coarse i=j
      · simp [he,(same_coarse u i j).mp he]
      · have no:coarse (rank u i)≠coarseMap u j:=fun eq=> he ((same_coarse u i j).mpr eq)
        rw [if_neg he,if_neg no]
    _=_ := (kinds u).sum_comp (fun i=> if coarse i=coarseMap u j then h i else 0)

def twist (u:U) (cs:List ℕ) := match cs with
  | [a,b,c,d,e,f]=> if u.val%2=1 then [a,b,c,e,d,f] else cs
  | _=> cs
private theorem twist_list (u:U) (s:Fin 6→ℕ) :
    List.ofFn (fun j=> s (coarseMap u j))=twist u (List.ofFn s) := by fin_cases u <;> rfl
theorem mem_pull (ex:List (List ℕ))
    (closed:∀u:U,ex.all (fun cs=> decide (twist u cs∈ex))=true)
    (u:U) (h:J→ℕ) (has:List.ofFn (fold3 h)∈ex) :
    List.ofFn (fold3 (pull u h))∈ex := by
  rw [show fold3 (pull u h)=(fun j=> fold3 h (coarseMap u j)) by funext j;exact fold_pull u h j,twist_list]
  exact of_decide_eq_true (List.all_eq_true.mp (closed u) _ has)

theorem of_minima (ex:List (List ℕ))
    (closed:∀u:U,ex.all (fun cs=> decide (twist u cs∈ex))=true)
    (all:∀h:J→ℕ,List.ofFn (fold3 h)∈ex→Canonical h→∃s,run9 h 0 s=true)
    (h:J→ℕ) (mem:List.ofFn (fold3 h)∈ex) : ∃s,run9 h 0 s=true := by
  obtain ⟨u,small⟩:=representative h
  exact from_orbit u h (all _ (mem_pull ex closed u h mem) small)

end Toroidal54Orbit
namespace Toroidal54OrbitCodec
abbrev J := Fin 24
abbrev Slot := J × ℕ

/-- Read a move from its index among the available kinds, its batch size,
and its rotation. The first rotation is fixed at zero. -/
def expand : ℕ → Bool → List Slot → ℕ → ℕ
  | 0,_,_,_ => 0
  | _+1,_,[],_ => 0
  | n+1,first,(slot::tail),code =>
    let avail := slot::tail
    let index := code % avail.length
    let choice := avail.getD index (0,0)
    let kWord := code/avail.length
    let k := kWord % choice.2 + 1
    let rWord := kWord / choice.2
    let r := if first then 0 else rWord%9
    let rest := if first then rWord else rWord/9
    let newAvail := if k=choice.2 then avail.eraseIdx index else avail.set index (choice.1,choice.2-k)
    choice.1.val+32*r+512*k+8192*expand n false newAvail rest

def word (h:J→ℕ) (code:ℕ) : ℕ :=
  expand 20 true ((List.ofFn (fun j:J=>(j,h j))).filter (fun s=>0 < s.2)) code

def check (h:J→ℕ) (code:ℕ) : Bool := Toroidal54Fast.ok h (word h code)

theorem sound (h:J→ℕ) (code:ℕ) (yes:check h code=true) :
    ∃s,ToroidalSide54NineLayers.run9 h 0 s=true :=
  Toroidal54Fast.ok_sound h (word h code) yes

end Toroidal54OrbitCodec
namespace N54OrbitAudit
open ToroidalSide54NineLayers Toroidal54Orbit ToroidalSide18Seven Toroidal54FineGroups
open Toroidal54FineAudit (Triple Pair Test triples pairs shape)
def Eligible (h:J→ℕ) : Prop := Canonical h→∃s,run9 h 0 s=true

def test (h:J→ℕ) (v:ℕ) : Bool :=
  if v%8=0 then Toroidal54OrbitCodec.check h (v/8)
  else decide (key (pull (Fin.ofNat 6 (v%8)) h) < key h)

theorem test_sound (h:J→ℕ) (v:ℕ) (ok:test h v=true) : Eligible h := by
  intro canonical
  unfold test at ok
  split at ok
  · exact Toroidal54OrbitCodec.sound h _ ok
  · exact (not_lt_of_ge (canonical _) (of_decide_eq_true ok)).elim

def audit_pairs (check:Test) (t:Triple) : List Pair → List ℕ → Bool
 | [],[] => true
 | p::ps,w::ws => check (shape t p) w && audit_pairs check t ps ws
 | _,_ => false

def audit (check:Test) (cs:List ℕ) : List Triple → List (List ℕ) → Bool
 | [],[] => true
 | t::ts,w::ws => audit_pairs check t (pairs cs) w && audit check cs ts ws
 | _,_ => false

def Good (cs:List ℕ) (ts:List Triple) : Prop :=
  ∀t∈ts,∀x∈parts 2 (cs.getD 0 0),∀y∈parts 3 (cs.getD 1 0),Eligible (shape t (x,y))

theorem pairs_sound (check:Test) (sound:∀h w,check h w=true → Eligible h)
    (t:Triple) (ps:List Pair) (ws:List ℕ) (ok:audit_pairs check t ps ws=true) :
    ∀p∈ps,Eligible (shape t p) := by
  induction ps generalizing ws with
  | nil => simp
  | cons p ps ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨hit,rest⟩:=Bool.and_eq_true_iff.mp ok
      intro a ha
      rcases List.mem_cons.mp ha with rfl|later
      · exact sound _ _ hit
      · exact ih ws rest a later

theorem good_of_audit (check:Test) (sound:∀h w,check h w=true → Eligible h)
    (cs:List ℕ) (ts:List Triple) (books:List (List ℕ)) (ok:audit check cs ts books=true) :
    Good cs ts := by
  induction ts generalizing books with
  | nil => intro t ht;contradiction
  | cons t ts ih =>
    cases books with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨row,rest⟩:=Bool.and_eq_true_iff.mp ok
      intro a ha x hx y hy
      rcases List.mem_cons.mp ha with rfl|later
      · exact pairs_sound check sound _ _ _ row (x,y) (List.mem_product.mpr ⟨hx,hy⟩)
      · exact ih ws rest a later x hx y hy

theorem good_append (cs:List ℕ) (l r:List Triple) (hl:Good cs l) (hr:Good cs r) :
    Good cs (l++r) := by
  intro t ht
  exact (List.mem_append.mp ht).elim (hl t) (hr t)

def slice (cs:List ℕ) (start count:ℕ) : List Triple := ((triples cs).drop start).take count

theorem join_chunks (cs:List ℕ) (start m n:ℕ)
    (head:Good cs (slice cs start m)) (tail:Good cs (slice cs (start+m) n)) :
    Good cs (slice cs start (m+n)) := by
  unfold slice at *
  rw [List.take_add,List.drop_drop]
  exact good_append cs _ _ head tail

theorem all_of_chunk (cs:List ℕ) (count:ℕ) (len:(triples cs).length ≤ count)
    (ok:Good cs (slice cs 0 count)) : Good cs (triples cs) := by
  simpa only [slice,List.drop_zero,List.take_of_length_le len] using ok

/-- Computes the coverage length without constructing the product. -/
theorem triples_length (cs:List ℕ) :
    (triples cs).length=(parts 4 (cs.getD 2 0)).length*((parts 6 (cs.getD 3 0)).length*
      ((parts 6 (cs.getD 4 0)).length*(parts 3 (cs.getD 5 0)).length)) := by
  simp only [triples,List.length_product]

theorem grouped (cs:List ℕ) (ok:Good cs (triples cs)) :
    ∀a∈parts 4 (cs.getD 2 0), ∀b∈parts 6 (cs.getD 3 0),
    ∀d∈parts 6 (cs.getD 4 0), ∀e∈parts 3 (cs.getD 5 0),
    ∀x∈parts 2 (cs.getD 0 0), ∀y∈parts 3 (cs.getD 1 0), Eligible (rebuild a b d e x y) := by
  intro a ha b hb d hd e he x hx y hy
  have mem:(a,b,d,e)∈triples cs:=
    List.mem_product.mpr ⟨ha,List.mem_product.mpr ⟨hb,List.mem_product.mpr ⟨hd,he⟩⟩⟩
  exact ok _ mem x hx y hy


def unpackRow (width:ℕ) : ℕ→ℕ→ℕ→List ℕ
  | 0,_,_ => []
  | k+1,flags,words =>
    let tag:=flags%8
    if tag=0 then 8*(words%2^width)::unpackRow width k (flags/8) (words >>> width)
    else tag::unpackRow width k (flags/8) words

def books (k:ℕ) (rows:List (ℕ×ℕ×ℕ)) : List (List ℕ) :=
  rows.map (fun row=> unpackRow row.1 k row.2.1 row.2.2)

theorem of_check (cs:List ℕ) (lo n m:ℕ) (rows:List (ℕ×ℕ×ℕ))
    (ok:audit test cs (slice cs lo n) (books m rows)=true) : Good cs (slice cs lo n) :=
  good_of_audit test test_sound cs _ _ ok

theorem all_rows (ex:List (List ℕ)) (closed:∀u:U,ex.all (fun cs=> decide (twist u cs∈ex))=true)
    (checked:∀cs∈ex,Good cs (triples cs)) (h:J→ℕ) (listed:List.ofFn (Toroidal54Class.fold3 h)∈ex) :
    ∃s,run9 h 0 s=true := by
  apply of_minima _ closed _ h listed
  exact coverage _ Eligible (fun cs hc=> grouped cs (checked cs hc))

end N54OrbitAudit

namespace N54OrbitAudit
open Toroidal54FineAudit (triples)
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part3_0 : Good [1,12,0,0,0,3] (slice [1,12,0,0,0,3] 0 1) := by
  apply of_check _ _ _ 182 [(51,0x924924924924924924925224925248124a49000929200000948000000140000000004924924924924924924929124929240925248004949000004a40000000a000000000,0x4bd257eb14500034bb0445ac00f454d0fabd86b0e1518552a84ea70a88494e00549ac7270622d664c7abd7ac461e86292e6b8091824f007d302513d30327a030d7d0b876d20058c6f80b740108d0255c751300cced7a4017e1b43bbaaa735c0180e9500eeb11e426ea2595400b4e341259b00096c9581fc2468ebec132151c0574aba4a543802926fe22d07000715d4f310e0227a689ba79c277a2f967b638022d92ce95c70064b0b43d9ce0006ccbb8c51c001474399c0380f72e681b767002673fb263a802285f90eccc0333a0f4be6da0003c9c69a6841c34e1e66a3540254d74f3186806925d7d1b0a00645892d3fc200dbf48f2a759cc2d6322b694801f947f29e6a0134e9dd8865a02fe233e8464804493f282d88030db1aa44c540773ec7d83e2422bc25b1a573c0174002adbfd008fe088280ef3b4d7ceaec5b80244372648a8e1bb6f69bc131c05f8b5871133804af9b9692270003932d8ba8e00e2d39ffdc9c007e5a925c3380066a3143ce7008728858264e000a34e982f1c05c2585ff27380286d757cf0e)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part3_1 : Good [1,12,0,0,0,3] (slice [1,12,0,0,0,3] 1 1) := by
  apply of_check _ _ _ 182 [(52,0x924924924924924924925224925248124a49000929200000948000000140000000004924924924924924924929124929240925248004949000004a40000000a000000000,0x2976251c2c002db0857e4cc00019b959926c033a84215bb780b1ecd7e593e00471d60d546f9004576ae226e103d46147a86ec008895dfae1c800cca010484351b55b16ca5769009a698d2505d0000b102537e00dda92fcbd8c0021df5eadc15c00693908e93c1001ec39a85f8110715ded616310d9ada247752d0039279b7906a0629fb691b8f60015fdca06fe20000c9d9dc49200003fa6da01a000d718afcff2000c31db3a3bc000dbdf416c8a00014be323a56002e8ac08f956003e6732c36e4000109860cda2f0ffb7585cacd0002a13604e6c0730a07603ec9000702e7745cdd312a7adb5b9800529b0494fa5029bac28c133000288b0a814d9044e0c3e0a31800acf78551b681811b0f92fdfc0cf6d78fc88a40a12ea76148dc000ee3e42325c092a99e32d9210029df1bec95c00962c99037880082588e2b30c12e7e1aa7e1e8006e209b252c60157863802c160019633958f4aca0c5fdbda8be001e91ad0b3a20042c33e1a9e2002cb5f4874c4000047cefc13a003746d8adc2a0035d93984e320065f13b24a700000de31d31db)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part3_2 : Good [1,12,0,0,0,3] (slice [1,12,0,0,0,3] 2 1) := by
  apply of_check _ _ _ 182 [(53,0x924924924924924924925224925248124a49000929200000948000000140000000004924924924924924924929124929240925248004949000004a40000000a000000000,0x52bafd99a803d14dbba5df5000168fc45d40000df0a432d4c018dcaef4ad6a200d56a9e16f18002283772a072016f90f854cf40006faab0e221200fcf1d94bbc10048fc3a9247c0036155ade34c000fc36e22d1aa0ef8ed97ee49d0040cb51f75260009cb111964d00054d02386318002075fd5a1f103b9a3e8f19fc00055af6cc43cc17eee14e2edb2000b13afe52a30001a03e3a93d8004d6c24d992c001425c87065600196b766714f027ac79160e3a80068096da23b40011689595ad6001a44213058f0000064923b8d0010c194e2ef7008fa32d9fdaaa0050e7669734d0596db863fa2a00988dfdbd02201bdc8da5296b2005519e9b3c280033933bda8f203d78acaf17ad007e7d48e1bca200a831c6d416c42d7c799b4e0c820de2f198cf300f35bcdb0a3f008464a34df2f5002ff60a359908003755e0fff341934a0332256a00a0f5d75060d001b2c4d8aaf58014391194256c00295041feca60000156b360010001be70f4bee800598d940ef2e09d28eacf9caa0000067a59ae3000bc1571a1678008ccd4df11ac0736f58aad146000144368e5d2)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part3_3 : Good [1,12,0,0,0,3] (slice [1,12,0,0,0,3] 3 1) := by
  apply of_check _ _ _ 182 [(51,0x924924924924924924925224925249124a49000929200000948000000140000000004924924924924924924929124929248925248004949000004a40000000a000000000,0x17327f47163c000f38f46854802bca73a2c53261bddff0cd623ddee53754f9842d7f046cf5f80d575964d9d801aba6a521698002ed91b7e3cc4010a62dbcd4009e5e8ac9ad300f68da073c8c3128ae23c42ac99890d84413080329e2ef4c1100a8a994a3d4e6f842c1d59da13a54b566b9b90044c626004b38395ce21658c700061da1a1b8e02c04ffcd671c0202857608538044e9fc17ce7000044fd976ce000a9c25d561c00298c5c1993803297584e4c700737b5605f8e017837475c800002b7d64b6890065b9f37d3e8026405f7e00f066cdfc4b79650508515d6feaa20b97d246b95006cade4a9a58c0439c1609de500961b521518d1683f9dd1c8140261b61b61a58013310f06b510c275c1b12d1a26684b1de6fbc021b45a3ed26c349105fe54809f4afedacd75351ff12771898000ef4279865ce493e203d0711c002d07e9e0b38002941ef914700b6415b70a0e007fb79967a9c00749ce05d938037ca9a0cfe700752db6218ce0555cf92b251c0525066c328380036b87b2290)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part3_4 : Good [1,12,0,0,0,3] (slice [1,12,0,0,0,3] 4 1) := by
  apply of_check _ _ _ 182 [(49,0x924924924924924924925224925248924a49000929200000948000000140000000004924924924924924924929124929244925248004949000004a40000000a000000000,0x303faf992800004c5ab271f008378c9b367208239533928102a708eecbd48006f9f4747001163e7fb697200386fe485650b9bd3e5b468819bc50a5671008dfd421d4d000a20ce426444edd28ee5494017d4a82449840b29ad61ac48056b4aed69a0383524b359601f7746d76e5046eeb154bf12401bc06feaf4a00020cebdcd00115de2e1bc48019f75089994029c01c37f52008e11f02b4d1935dde512ee80016ce3b6a441c8c45bb30c001190370b97e00155ec45baa803ab2516a78800143f81dc4c0b7d9be9be6e1bf76d34f250007b6825ec330456eddab4cec00d2ff8e14f200b265c6f2ce58f97951a30a807cb60e3107c04b7c4fdf0da81892b9284ee00afe8338ca62afa383d17c310359510557d082252e851a846e7c4ff19a931ee1a735b8ef000325fee9601010a68cd9e210013969776404000dd08d8c1a0032d43726e50bcb8c14d1ce8011bfb1d7d8c00b6d8a0313e00acbbe10ded02073927523e805df816e4c4400f3cd2a611b)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part3_5 : Good [1,12,0,0,0,3] (slice [1,12,0,0,0,3] 5 1) := by
  apply of_check _ _ _ 182 [(53,0x924924924924924924925224925248124a49000929200000948000000140000000004924924924924924924929124929240925248004949000004a40000000a000000000,0x2d020efa39a131572b801826008993ea230eb806d66a8a9f0380da640176142a001a25b1ebe5100cbac833b0f1800d20c6ce009400c5e2c8c978c0091f623aad1b0279c9021e5fa8016fafb066f400034969c1b61a001d5f395742c014539b161f38000969576462bc00ba9e0924aec0d4a91df2f60508dc9ce3e283300077276108c0c001b97716391400008816eb16d0000e8d964df7004273921633a8001b7b72a64b600011118bb37e000f7b43e39bc80006ad3c11b88004f3d692f60e00265779f991b0006effca46690098efed4138f40e659352d88c20000dc586e592000a8454a43f28010f6421cedf400019ec473d7409a17c5c72d6f015ba5b1d1ead0000603de0404808f6096bc0b1c0032d9e34512e0032596a294b600130bc234c5e402f4fee184f220837ee55dce5600001b50d0974031cd8ee695cc64123c982a2faa05ae821bf8c32054c18647b85300054569b937f40019b9ae412de000c2510437e300047e70a9e7d800b379b9f6d4000294667c00de0014fa223ddfa000414a48e77080008bacae753400210167a6290000cbc148f69b)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part3_6 : Good [1,12,0,0,0,3] (slice [1,12,0,0,0,3] 6 1) := by
  apply of_check _ _ _ 182 [(55,0x924924924924924924925224925249124a49000929200000948000000140000000004924924924924924924929124929248925248004949000004a40000000a000000000,0x3d22231f9920009439387cde0000ce93911334008e2bb5a32b380000cc547ecde803facd933dca04004ca6ce60172800649b029e049000d4373aa736a031c42348891f4002a774b33ed08004e49dcb1578003601e2ac7a6000a92b68de20d400404031309aa800801e776fff1030fe95ef636ca078a3477ac7e84048429238490100012a94affa7600003cd0f4a28400005f756b6bc8001689764a7c90000af295ebda00007b12789eb7400005116202528000104b5a33a50004918f1fb7da000515c3ed4d2400008c6b72774c0000570adeb2c800375a6f18bac00b868ee58130815ea8a077846240087d20479bd08003bdc410c279000ffd8ac350c8002b7efeef92f4000a748cb426a0004841f7c7a50264dc144830b02000bae12af85940219b54366e7600554b93a594800123a0c7e58c490f0bcf29cb9c040648236238fc280f2b0d9fbb9410004af854a44d400124d12255ec00025e52c526ef00006151f16b7a0000e79fdd7fb400074fd01c03e8000a9dee2f10e00001728b10c02000398c3a02be400061674d596c800216903ab9330000fbae2f189b)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part3_7 : Good [1,12,0,0,0,3] (slice [1,12,0,0,0,3] 7 1) := by
  apply of_check _ _ _ 182 [(53,0x924924924924924924925224925248924a49000929200000948000000140000000004924924924924924924929124929244925248004949000004a40000000a000000000,0x15c557991328006710bb8473001e60b6b944e00043fdda4563d003306a9ec60e028455873c139401153588777e800d06547d13250c1238d56d7d6860efffbe539800059f0d8f08e8002a35bb11e4802177dceef616019eb992ff8df01064c9508d460004e652dfa04102a88e74272e202d00ab4a1fd9000c0aa5ec538200233cdbf8723000509d15109180006af48e5b5403c3e42140d320456fc084e2d50010ddc46d90df09c62bbd5c5f400029b4baffa60034f4cb0d6b9000d3dccd04e58003caa183fa6807bebf23141800033461730575025b3a2d263d4802e59fed96e5000b44f0fa52ca0afc0ebd8debd0015a3b71e38e0018e44cf76f200730c77f20fc01ba5de47e55e0023942740c0a6801803ad6e6d50006cd0da359f20ad1947154ec90566f65240988ac2de74f0b57b01084ae805af080976f6006b5a400217855616c180075c0f0bd2ac00285c0d8a186002210c399a0500000d40ce7f980018f10313cbc009050ac843d204bac04b3e13b032d9df4d733b800a6be913b3cc0057297a014f60000c9ac0fe52)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part3_8 : Good [1,12,0,0,0,3] (slice [1,12,0,0,0,3] 8 1) := by
  apply of_check _ _ _ 182 [(53,0x924924924924924924925224925248924a49000929200000948000000140000000004924924924924924924929124929244925248004949000004a40000000a000000000,0x1814b119bc8000274cc3ea3400d5407d418580003ed30118010014f223e7e488002e22f49d60400035b8c6eb8a00bd2a6dccd680259711299176801aef2702bf52aea7078dd0eaa002ad5893ce0d0020035316db080cae39b9c9cb400213dfad795ad89bbbd5f9c8904ece6bfac768032986949c5510005d67869aa86000317d9fcc9300009808fbad580009a95785a040020f67bbda06000bf7b05356b00009adff3a9580005a0911b48c0095dfb1700d200555f6d7c8030006ffe6546c18000835c07d0680021fcb5d0f4a001010f0732a500252644224ee81a677248c5e300074aa65d9ee0000c8fba1d9cd001cc477552e2001547eb09c01001629bd87d53a01f412b50f06404732fe43a8b8801a2f6276b31013fa906931b9000301145ad02500538f26836480014c85efae8659a7d4e9761a2a134a31e3a2959002595b3ded65800059bff6d04400000e95dab06000095b1300ef0119349c0910580ae8891c728ac003eb390aa9360000480cf39cb0009188a934ed8188c8b9e092b400936491128c60009e58ac3f5b)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part3_9 : Good [1,12,0,0,0,3] (slice [1,12,0,0,0,3] 9 1) := by
  apply of_check _ _ _ 182 [(55,0x924924924924924924925224925248924a49000929200000948000000140000000004924924924924924924929124929244925248004949000004a40000000a000000000,0x1d814b9b61dc80001b929d76e40003b90e1145770182f83049cf20000f90dc25cf780677bfc88373b806260110762b500c2593f1ca3e80421764e27abf0025749341f3b4800ef3752b66e900aa851d7480760018bd82990fe8000013bad233f00016ccad697c4001ca4bf9bbfa0018c18c4b42f50013e89e532ac280069d914a7f238000073db9fe870000888a45c84e005769559b1d1c001c361aba82380043594430c070001f09753a44e000088ad23d21e10215a5060fe38009142696bf2700293e0264330e000027e4d33688005b9fd1aabe800058ebe115eba009356e3068e000016c77955b3a000965bd4216140135d8de30d33000020a8fde0bdc006283626ae5e000b8f215d64750012e61c606fc4039ace2c3fb73c0037b6d9d171500022998a1b136005a85a3bc66a800133e06019c40005279654deec0090ffa8ddd81203a3f7a9f827e60028610a0724ce001781dfa6749c04fb1e6ce94a3800025d6c3e2270006316ebe174e0007d64e52849c001dab33dcd6380059ff36474c70084ca2bb6678e011209120df79c0097f0759417380003220a7907a)]
  decide +kernel

theorem group3: Good [1,12,0,0,0,3] (triples [1,12,0,0,0,3]) := by
  apply all_of_chunk _ 10 (by rw [triples_length];decide +kernel)
  exact (join_chunks [1,12,0,0,0,3] 0 5 5 (join_chunks [1,12,0,0,0,3] 0 2 3 (join_chunks [1,12,0,0,0,3] 0 1 1 part3_0 part3_1) (join_chunks [1,12,0,0,0,3] 2 1 2 part3_2 (join_chunks [1,12,0,0,0,3] 3 1 1 part3_3 part3_4))) (join_chunks [1,12,0,0,0,3] 5 2 3 (join_chunks [1,12,0,0,0,3] 5 1 1 part3_5 part3_6) (join_chunks [1,12,0,0,0,3] 7 1 2 part3_7 (join_chunks [1,12,0,0,0,3] 8 1 1 part3_8 part3_9))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part4_0 : Good [0,13,0,0,0,3] (slice [0,13,0,0,0,3] 0 2) := by
  apply of_check _ _ _ 105 [(48,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x7cdf28c87013cdca44ea7001df8ee4ce70343cd8db4c7698ccdde88479a0f0ae49547004fb9c30867003aefd96b2700b610431fc70414bec58c07047c74eaaf070069554a7527003107caea8709b67426740701e3838fdde7040edc5f3b670c2d5e156d0700b9148b5887003babe11a47002d97a42ba7041cf7aaf18704909d773fa700bc2970c30c00ea7e77180000a0cf802cfc000499857ae80002cc2cde8e0125cb7e2ed8001098763c6a01338edf785c00038a5ef208001f9d424d3a00248852987c001537fd737400001e3d315f),(45,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x28a2fdc860022b9e177e400e4014ce6e00f38a6a9c4049064186a681ffa731bdb410c61eb5a40006bbaf9b016a471d01759ade3c78246ad691ad75a3620022b31b509275cdb6be0885f5fd8d7f341c93de2856a1e747e84b0902d2eac5e0c867dbd98af7402024fe972439ddc6ade3d0954797fac68330da927aa4015854895bb0049176ea0d800b03e323280057046aca6006e8469bdb05835b8c20d802f8ffe2cc8012020603b6004175f1562000825ef4ad00484ec1fe280219f1de7f6002411fefd8)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part4_2 : Good [0,13,0,0,0,3] (slice [0,13,0,0,0,3] 2 2) := by
  apply of_check _ _ _ 105 [(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x10422f9144005820bc05180010adda78102d9724e9d4602f49037004c0175c53f3be995b9f2a96010029c30a0e760c96f8f598cc0135372ac6580058b116c132b10305371b3118a3d9650cc162a536d1e0810465076eab0266cbe67fb602d0ab55110419dac093115801afd95026301df03139b16029b96250f0c1640efc4d9d801aeb96487a020c16dd3bc60f76ffd6c7ec01398c3ffad000022681613009d389ec3e401096db33cac00130e5dfdd00005528aa5a0043048fa9640042d15c826c0e55be9bed580024dc31833),(48,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x1ad20bce4287030ad0a14b4701de88f905a700c0f5009e4730565e73fa6700e3ead970a7003f2fc11b87019de20fe9c79f4bb514d827020e1fe322c70047d60d40c70021f76100c75a6cbf2f86e704e2945ce0a70448f7c771670403a2a3d9870260ca8a0bc7017e86eb46070047d5ca63e70126cd0c118705aa45a9a5c7132d9e84f98700f478be2f4600169daef57c002bca121b720005f2343f3c037feb3ecd4800d5dea4e1c00027a32f1f5e0006d5e2fbb000076b6b23b80011211c016a003d93107ad0003158976bcc0000f921f457)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part4_4 : Good [0,13,0,0,0,3] (slice [0,13,0,0,0,3] 4 2) := by
  apply of_check _ _ _ 105 [(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x102172e5053eb15c3addcd8005486ab4f2e001ba94f3ba815fe9654320032ba43caba00c9d85521b805f488d74a0813e8ce08fb200352be70de936e443e0dba21b4eebdfe701545e30083a009a1093f810004311c2aaa0925764d30984995833933200dda3161d6000f4c8fafbe006a4a66b428ad573c2788e09829d6317300026224167a07f16eb08a6c0191fc6a4d3000302d16fcc00921571f2a01ecfd55e9ec004b3e0ddba0024096a70ec008a4ccdf1300081a4b42a8001ecbf7c6a01e33501096c00381c0f4f4),(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x2fabfcd5fe004cb43833fbc0c912fd965b031645f4b465b4151285c99005880db36cc1082ffb52fd001240aa3abc0087d459fba053abd63d46c02602dee7eb0070c437dd83fed2cef293b0578597b1a2c883f5db663405f9b4614b8408dd420279001db48b92ba8017678ec4e0005e066e9f541a804ee04110156afcc68cc00d411b72e60094335a9af4028a3ec8299000035c20470049b0ec56ee0260103a4cf8009e3d4be2c000e5ea938f000520efb16a0b83ffd8f3c404ca50518c7030288c528040114c101549)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part4_6 : Good [0,13,0,0,0,3] (slice [0,13,0,0,0,3] 6 2) := by
  apply of_check _ _ _ 105 [(48,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x49e7051cc0015934d089c0132b5b524e602a921edd54a317ca085957c0022d054938800036ca5537200703e69266a0018f8f9273a001e7a877eba001ae2b454ee0031a4c3168a2471440a80da0024ff9c196a02450e19a05402442dc98c080256a5475a6401c8c0ea21e00008d83b4e7a021288c77cc2c0903011e57c00fc84115a2a00d33c654b5b000a55e5cd8a00a3c6f593130003ff154e7b0085ef265073001437c660fb00318be32bd30000218859b300003e1793ba0009fdaab4d30076f496d29b00437444de9b00000aa4991a),(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x142bfb777c095254f99c980c45cbb3173042e77e73e36050e378d7adc0b1d8f54269813b16bed6f30353cf82919e023553022c1c0a91359ff3980ca0db8d5bb0343f6f9b0660eee054d49cc08b683eda0180033c6c2ce9035a11fc71c606e52afb95cc0e4976ec5c3b7813206cdb30646f42ba5476519b47a20ec3f5ad884d2f81cce3f4ed12013a463908a40018bb438b2c0014f3ea48d0003ea52feb30017bb70a8f60006a3d86dcc001942fe23907df31cea8f301ea91d4da7603c907b3d58c09aad048d59000157c726e7)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part4_8 : Good [0,13,0,0,0,3] (slice [0,13,0,0,0,3] 8 2) := by
  apply of_check _ _ _ 105 [(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x950b6eb79b0c7682c5265c00261d78043007cd34d052d42e1042995300869e418df402736cacc1d098228334abc112a464775b00e88acfdb4c03901c352e90da5b04cc3ec0f5c953e36bf31c27184fa4023d4a67d9b0a78da3cbd3c17388acaa2307786a20374c0186ec0307300446274fcaee9b5fd109eb00ebde03dc5c00806c72f4b00359754c2e8018b407dfdb0001ff69c76c02b6f6eee130004ba32fdac04dbd561ebb000117be6dcc0007e83bcd305ce3ceb330c00607592a0b00575e71bce800005c20bd9),(49,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x5037e0ac21c53c32575f7ce5f681dfddba710429d0a8c2380c82c599561c00d0cded980e0242483f3307055111b7768382b42e078ae9c0018aa519f8e010584bb28c701f9060e03a382362ee68f59c14fefc17d78e002fac29eb87013a2e19d743a858a9e02f89c07bdf71eb78e03bf1c5f8ee702768a9898c3ce6675898989c270b36867b0e002efaeb795e00cac014418c00078f09099080045b4a063780013dd2d8aaa0009f12e98b400012e9a2ea900014d9c838d80004c29decaa000ebf86eb5a0008737a3ef5803808e5ae3200000066037e7)]
  decide +kernel

theorem group4: Good [0,13,0,0,0,3] (triples [0,13,0,0,0,3]) := by
  apply all_of_chunk _ 10 (by rw [triples_length];decide +kernel)
  exact (join_chunks [0,13,0,0,0,3] 0 4 6 (join_chunks [0,13,0,0,0,3] 0 2 2 part4_0 part4_2) (join_chunks [0,13,0,0,0,3] 4 2 4 part4_4 (join_chunks [0,13,0,0,0,3] 6 2 2 part4_6 part4_8)))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part6_0 : Good [0,13,0,0,1,2] (slice [0,13,0,0,1,2] 0 2) := by
  apply of_check _ _ _ 105 [(48,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x171ee56b46000da57d0f10000c44bdb882001a096e42261a855413943a003761abb34802e3026f30860014e915fc522907795490de0006e5764f4202a625c2487a00263d62b14a0a284b67c7c00019a5d5339a8a21b05943d801908737df823829563ec312020d5189e4bc0005f65be57a00248643e6ba008a7158e42a0261a440d37e040364453eb300a1ee9c15930000975008da00028438fe0a0004763a16fb3d163ebc7d930004dfc861fb00321cc5c55a00004fbb13fa00014549aa7300c6545cb45b000db672258a00013e845144),(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x581a7544e0014b3dd8b1400734d510630010dff27b8c01a8fca5ba6bc4c19ec93fd64346f8e49f017e064b293c060be34737c02c475c0286409a677e3e850096d48599b409d57ef7468060b8b5d497c007debe888d028bf4152eb00e62397f7d5031cd9cb4b480023c1c22110396f83e27d407c986202b90634d1faaedc006cb3898a602c3da552f1402ba0ab803c0008231e1b380001ded3775000fa7dda32803d85313fed000fd4445e480018f6132b02ed5094d3b5400753503a55002881a624c8001e9d59d27)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part6_2 : Good [0,13,0,0,1,2] (slice [0,13,0,0,1,2] 2 2) := by
  apply of_check _ _ _ 105 [(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x3462ef66880cfbe55dcd9011df3eda242000c8723c35473c6a83585900257562abf420ca58b62ac60415ccc964241627bd74eba0010f621dba51e842c5b2432004e27e840140052a7ed40e82568751281253e514e8f892033a8599a380076c2dbe518800ac4d2f639002526a9536a003810e0916511475f3573280284b855d0d000350a6af12006cc79fa2f600205964e0ec007eac663f98003553ad9130116131d7d760194206e7288000a04c58c50004db64a44200004244c5a6007f8c442be800159932f898000034bddf8),(49,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x6eddaf90c00b8e35b1c22010e1f841c7403ef3ddca72b800166314da8004b1877e2a6604856087ebbf005c00f43dd8803eebf181614015e4c63b832055310045a210065e85d8465002711cff0de73a70b9ceb240000af0986ae9007f4670458f00308670040000416191be0160016233843761be64845a3ac876bcbe0ca50007c54dfd01f60004b9bf8da30061a0698fec800ee494fd65c0002e165d8f20066a3c5c6b20028e7ab07688000408ed91ac000901dd4e7c000019e57e480007e6cab740800227c3913fc0326c3d98a6600002f8165a3)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part6_4 : Good [0,13,0,0,1,2] (slice [0,13,0,0,1,2] 4 2) := by
  apply of_check _ _ _ 105 [(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0xe04fca9a70377e791cac006607e03e6201443b64290c07df0fa58b304fe745407700191e90183c00e6961570a40b2711cd48e0096acb2c8a539bcdba5e080082cb8c79d0a088ff94f7b036aa1f1f94400288ab074106a1507856a413bb7e2d7d1045717f9cb94010006b214ca4de122715dc03c93bd91660b2551278cdc009bd7253d601b0b49f981406675e620a100013b02b0f882248e1d5000340d5bdd650003aec8dd590000b05de1f8001fb1f27cf0002522d45080e1efb6e536001e48a4da40000f00c8855),(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0xd01bfa68800f93e3c6410e65b1c664e00029035d771428c996b512b001dbf71f0a10021b93574ba024b4fb3b6040406ea09166000ac81b2145002aa6282ba21a95df4db520174a3c165ac000a1456a7db0027934cfb38003d801ddf201b07fd9bee600fa330c940d00b8347db0420022313a7e5528f6df0e1a485562d7c25370080b6eaee4a0155e13dea3602e8af2b0788019b01bd15d000e99d49cdb0031c2c86b0400eb95d26568001ac73a2f98006ed0db1330220f74d19840045544885ec00af871a1790001e0898e28)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part6_6 : Good [0,13,0,0,1,2] (slice [0,13,0,0,1,2] 6 2) := by
  apply of_check _ _ _ 105 [(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x1506efce521cdf3dfcdb682763bbc7bcc000b1e96d32812bf2f9144a006a67811d280cd305d8932008d8e622f0800e3906c29e0025d72f1f3803548598c6e36da779c070b50eea0f266e009a10938ab001ab5ad02020027f6ece1ca82d97efe32a0a3fa45d0ae8003782495ba04420d9d84c87376df8752a03d1259d6338114e674164a07c36d44d64c0e780e260130001c41f57280014fe8abe2054f03d975ec0defde0f23202e7adad8acc0008f3a318a00170e6a716c005ea70d13200aca5a07f880004539ac00),(50,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x83935d1a2500955618d38040002ede643f1000560cbb31900ed4eea5cea2a08a42e1870340005e6b424f700470503f1274000690a2df8400403f68f0268009c0efc295400bf4c0b7587c0049adfe5b8800009e5236e6c0192ccb30cce0003a184b1c24285cedc7fa4f0070c4cfe091c001253102cd40005e066ee4bc008f64c147a70194b723d07a400c92e85568e001e2b3c1bee800bc97c49ced00010fe4a8c580000df0eebe1000172ecd361800099aae6554001a57ebfc36400002887130900049459fa498001a69971fcd0004a433a8c48000105c274db)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part6_8 : Good [0,13,0,0,1,2] (slice [0,13,0,0,1,2] 8 2) := by
  apply of_check _ _ _ 105 [(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x20502d7a0038b9127f500953f6600ea005c98b1b7992133e24c1aa03bf139e7108046a2737a32f0507b756d48009778dea0a0056800ca76803162b6ff2251fd51da6c000b206794b360a307d47e6a80299ff3dc0a000616fda758432b47b32ba06b66dd3cd8001023eb2e9209b50a967d1008e64dca6fa0afc552f25000075ea372220016168dbd680f04af54fbb00157bfca70806a13c5dcd301426729f76c09bf01e9f020000f6aa2ee8007ca1e90330027f01136cc02a3dc0b73b005bdb3c4248000bd6864b8),(49,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x1916b8deb7e3f0b9dcf9fa016209f75e9f005ccac657a7001dd9e70d2100035d90f782e000d8a474282000c75e9afa4004a96685ad3400322fbe43d210f5a81a5d2c05ac4db6580f813ff0360673c033dbbe61f48000deccdf1d5002c7d8b9b1c00936e68b879c0057039bd47000b4f2b098b2019084ebdba880233e539c0700250002e70ea00811bad0ef50007572ba01a8019a44190e1800004ec29bf2007c2f93c1c60016df743138802dad2ece3640008ea1bf6c4000028746bba0005da7112ea801c3e3a05ce830689f22f7040002ab1469a9)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part6_10 : Good [0,13,0,0,1,2] (slice [0,13,0,0,1,2] 10 2) := by
  apply of_check _ _ _ 105 [(51,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x2bc4949d30003a2eec2c23814ac9a10bdaf0025c1c6cbd0e00058dca8297800f9110aeb73000f0addd79db004a5fe7b7f0e0004a3e307fb001a4af0422ec0012ec76700afd2a59c64a03ee0002d69b65e14000e3d9b990280010772694ab032e0ce0ed6ba05ea48a32718c001f2a1063a8000fb5b604e4d00482518ec93a01209f4865cb401ab991482b88000960978e7d000288f6ddbd200020853bcc6800003de481fb8007762bdd60c0000638ef3214000efb3e32848000094f5558c80000ea55e63200d3adc2abd9a00006d062187000021a59ee45800000eaf89fd),(52,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x31e77536e868a07302588dc200015a65532fc000027d5b40922acb7d98b5d080003e4ba65b6e0001ba17ea2a80016f170c368a00217522fe3f201f67e566708e001ace2cf1c9a0151f78198c700016b971cd30a01505999f5e420001c191399f400078723436da00138e6024484001b74a5418ca000c654ffc13a003eb30ef4442003738b87196a007b9135f476a000cd3034df82000e0bf4020a200002a24fe9620000067c5665300050308ba79200e74e74c6dca000052a11017b000096af6098a00000c0abf67300005fa7a89720009f909ac6a200132bc47fc7b00001c309cf7c)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part6_12 : Good [0,13,0,0,1,2] (slice [0,13,0,0,1,2] 12 2) := by
  apply of_check _ _ _ 105 [(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x1372785d3c1f46dd7170780016111f7dc20062c456d12c063824bf96981b0195f9f2e01b723caa80a003b53c9fbcc0867c13990e80115aba5c45002198afbada04591d34e3ac2be8042bc8e002c876611ef00dcc918e8660017138075d80298caa466baa73660bf22300151dbda2ee0c059ad0c0c0035c92dea76009e835c6c05001180e3f17b00a3493dd154000a872168ec0002f479de1000b3d100e1b000f02950f04005d4eb8046c00023f294fd800107556f13000ce26f68a401c466276488006303d2fed80001607538e),(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x5489ea98001febc3d7d00046939852d000426fc80900029867b38bc0183922d05100e6c5db089a014854dfcc0c00116aa2c08cab7cf1fba7200f5a6417cee00bf0212de4fa69e28d4a2a800a58dd949300143b47a93703e64a2b15e60707f1fe66b409c6cf98c3380152ff205ac00155acebe2e0040d8c58c3c141bc6727628000cea174a6002430062f2c0021dd70ca68001a353511500001a63c3ef000729dd992400222e41720c03ab7aa7911800035fefd120005e19daaf40077da38821c04969ad73f000000ac7a197)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part6_14 : Good [0,13,0,0,1,2] (slice [0,13,0,0,1,2] 14 2) := by
  apply of_check _ _ _ 105 [(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x1ddfba7f480027ca93515011f7a72ba78002c28694cc4a99c737e4bf00c236335d8c0111651506b2021a2066ed5403d3f0608c10018af059e55021945d57fd0006a0702e124cb92d9acdff00a5e9ed0f6b00f76b46ab18001a0e57729802ec76355508073340f1b49013bfadafd58d68b9a6f3cf0226d424a41a82f767ea54cf00071de15bbb00f42eae0c84000d2f66ef680293c0f3d498003581c37d300ca8ae80ba600a4eea2bd6c0002f4a977d8003d90619bb0009d703a7f4005e4d5c4b6c0fb4ceab89d800396e4be9a),(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x413dd0b1640082ae20afd0091eb2fed3700230b9d8a7a007e473e7b7c0431161fc3d800d0ffb91cc0a9a13dfcf9451914f2e3dd8f3f26dfdf2596998021e36e00d3b744d396ea8f47a24d15ea8e43fa4d8905bc88c065e44043166ffd20726326f2e280e39c44cc4f80732dbfc89805d722f6d706059aec624657297d4e20b518184ffb1edb50a76b6316b8e0018232d9d7000056abada90001648fb7920002312e539e021992a83f4800086a04a6c8000281594c200dd39af3cbc00076258b0fc002f43805bb8000a1f4d042)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part6_16 : Good [0,13,0,0,1,2] (slice [0,13,0,0,1,2] 16 2) := by
  apply of_check _ _ _ 105 [(49,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x1680eee14010dc949065200203c17f1b7000b63051ce4c52c9f6fbd7bc004206d49c620016f95d813c011e3f34829e005557bf9fe24008d8757cf3a00451c56a492000bdd821bde801b376e42fb804b945b4722c00705269602700bc6e8be3a08066ca6dd2e7c014d531a158a00195115090c00394de8d6f0887c4d107ef880c0c935f5f6600328ff9e831000458197c4980214b5799a18000081cecff4000258fec76f00029ba1c4f58000f1d3fc96800ba4cc289e60000e4e7fe820007e85b24a0800146b0948b800d4b9a63e1c00018949ac8f),(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x8db9a10c00320041a048008c06e519469159d4cc949b6c9b10a20a0015711efb480ad61ac9ada039c5af005a80588b28917074b2cdef88e8052e05eee4c1c3534b7610b3ccc0d50e9a0c3231d7e830009ce5185d206a35aacdf98170a97c08fa000abca3028000ec2e1fa5610327fa491685894ef843ea123899bdac081015185f633006f6c776cec194a0dcd65b0002f7125d6c00010e220a201581b017b6c00f5de3d4fb000fd26b0acc004dd19acbb00381d41d4ec00dc7f9eddb001daae066e8000165976dc)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part6_18 : Good [0,13,0,0,1,2] (slice [0,13,0,0,1,2] 18 2) := by
  apply of_check _ _ _ 105 [(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x65bcaaaa45a0056bba1fb4b2675564122a0062d67b713056f7ed2538a00633563ee20537dcb2deae035e961a5c48d343cdeaf3e057f1b8cfd2aa3e204fca42fca633e583c029d19bb554e06c4b951ed380131f3230d20758c17792f82869f3de0b8058e711bac7000c000e62ea027fca06250a735470b658a0a7a4fc5811819dc186e6d208fa8b6b73cc00f4c8d5bf20000c7f167ec00015d8151b003fb3bdddec023000bee7a0016985f996c0aa79424a930020e942baec002485dcbfb0495eb887aa80020cfa5e64),(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x11b0e39b162800331f0905e400145ee631900442c37c69405b937ab6575f68e01afd8400222903b8704d532a177f009d9a83b23e0016d3fe364c0307ce8e57c01680dce8d542633704e98300622ac01f440009c20d8f80049cd1d38be47fcb972df702dfd92ab5f40097f0391085c4f95e5b96803c4c7258aa00242a567ad8013a90f81b5005e0190063400d3141183a011d6108cbbc039fc68ed5d001ec5eeba880786ea21d8f0003d573e5d80006a2f5770002ed603618800231b7ec480050ad1483f80007b933ecf)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part6_20 : Good [0,13,0,0,1,2] (slice [0,13,0,0,1,2] 20 2) := by
  apply of_check _ _ _ 105 [(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x25c5b966f7805403f701090008c0c46b5a00638eff573c88ed500ab6380a5fd245dff008187cea0a4048c9d53a0b8007dbe101590014522d95b0028d9e9a68ea002361afc1a800a06404e08000b9348a3c200006c0a35a200d9f033ac940ac90094a1481f20205c401001593abb57c00b2dc2161f106312c1689a84a405af521b0001922813da002af92720e4148e557a3c6c00049d4c1cd8003404d7fa200cc3bc9c5e6029148051aec0002e9fbb69800191b4871a003a9e1927b6006e66fc09cc0076cef471d8000f408eb6a),(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0xb2994234800663e11622800c81d70e0b001bcd6dc68406b25fc0313403e8b801344000672d57606000cee7843be02c997a5981c076c4e74ed88025fe76966d093a5793aa0605f7223dbadc0adb0d76b4e000888e716ef02f25d9e30060adfbae0c840066f8f37545001623385457b8d766c1a4ea14524c4cdb53c371c5dd2a78010451dc9d5006840ec802c0107c34c0d78001298ff52e0001d3e8f432000ce279c968015cbc62086000022df1aee0046644e800200249b5f5a8c0158199c4198152a580bfc4800016ef3377)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part6_22 : Good [0,13,0,0,1,2] (slice [0,13,0,0,1,2] 22 2) := by
  apply of_check _ _ _ 105 [(50,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x4d0c8da6f0004eb72b6d500007b9d1ea1f0001d47d09fcb814b1889f249005cec7e01ff41b67c694b509000ab69d1b24400151277ff0d00346ce8d15fc01ebedcf75570e211cf1e86fc022b44a2034f000555d1d8c3c06faf36570f5002f030a5fe14010149e3e8d700267d181a734000b3bba8e5100c415eb64bdc026b5e1822c400f261be71a0000051e1aee5d0002e5897cc080005ec1c4a4000011f09aa8a80004a5250d49000265b2fc2ec001b2181959001882f224fa1800001aa310c200f2be52c8a940013fb733cfe001fe6846054400003501b285),(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x5d913735500c16305f77b0365b30d61f6000bbea49b08a390cd8ae36800d714551dd005ff7eb560a03fd277d487404019a01e8c80383d9936a501c9adb428ea412dde5f45ac0d71e78c3ea8026f437451a0026001cbb10081af2e62b18087dc2058f480dda96fbd590023d720bae29d72f726948421681da85288198836b38c50108b43ea073013218529b140035c0406b680017815cced8008012fb3d201870e39c62600a96277c5a8000f1d3152d0000e567ce5a016b5d177bb600e4182e5b680c6cae5536d000a1c4dbe74)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part6_24 : Good [0,13,0,0,1,2] (slice [0,13,0,0,1,2] 24 2) := by
  apply of_check _ _ _ 105 [(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x7082db3a007cc49756b82ab785c276e025a9bde932974b173869b6008f9828d1a8a5f77d85fb200605000db4829e78952ea400976a8e50c02c36e1f4aca00c57b65bf2abd1ff6ec57200746749db015a6761d980847242749fb10212328015ea0a1f455061280150ed0f9ac022ae7968d00499bb2eb5080a27a304f8e81b69a7754d300100747f3ec01516a5c5bb0035dca22e6c001fd70603a00277d6bb0cc0153f1285330000b617396c00322407c6a003470188e880cede53d59b000e1e27ff08000342254c0),(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x3ad17815220009649286080ce1fe46809001c46fd2dec0b00339b2b8006ba61b464801b14842fbb0460cf30d8c0166b0657eb6002fc5f1f2056a7b70ac7b6007021e941e4ce1a0cbc0a606ac83375d64010218de67604e9f9e7217413bfb7121b9002d31a4bda3a78bac9dfe1a13bc36854440802191acb40547e3a119d0004bbc3ae9a00479c115878002806dd1fb0082665eb39c0352ed961be018018ad7c8408b72e0d7dd001c20e45c4c00016c7aff20001f46fcbf800a800bd26d000a53e1c54c0001f2b654e)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part6_26 : Good [0,13,0,0,1,2] (slice [0,13,0,0,1,2] 26 2) := by
  apply of_check _ _ _ 105 [(48,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x411d22efc00026f21539a000224120f8a0dbcfccd93d6096e75f450fe005253e336c6000ab942656a0589c7c9b826000e793475be003a22b3f76a00c9c61a092202eb5e23046202e3183cc324001726911ea802b47a9b77ce000810fcc83001e9f206c5aa0317f42653520502c07936a00648f5e648c2ca0a82396b3a057940c2173400096885449b00d4dc43fe33000273e0f89b0003d399b5fb00a0caae05930002a4c5920200046b576fca000a213a887b0001e267327a0052c8093b1b000b684b5333002063ad8493000022676144),(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x9dba7063f8002999b5b8ab2569ad927cb17677ed938ec1161c3f9a01170cd8993f4c0725779ccc1049c2e693bc409cfe8bf74301d546007164b147213be233d72a218b6bc681cef0b9c10063a50d48195be95ac2ce21815a6079b04034b14b862303d23095a7f403e48be0c8f58448f2c38d4221498bf78705dbf7d2943401d70eee6e6033fd3d93a64009392491f700209a0c785800023f823320014e4101ae4008b8ad5cf6000191a5b57c0062f3b055600095a3c9ce803a3f38c53602fed6b3ddd8000adcb6973)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part6_28 : Good [0,13,0,0,1,2] (slice [0,13,0,0,1,2] 28 2) := by
  apply of_check _ _ _ 105 [(45,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0xeadd0e4e003cb1f98a5200039de3485c412c8c76738204210d81d80353418b24200f54e2968b0056d5e25cc09f76434dab40052130091a45459cb17b5003c8d8cd6b0a50dbe7a0342aa84955fe40e2b0d9be86047d91357fa0691f3abf19c01b399cbe100557e29b82508ff1e8c6eb0756d50e170069180e8e8aa006272ad8e701a116d09b48022beb1bba8002190488f6000cb53207e0139a73046b020a6bc4d6f800849522e0202bfae4bc6c0281c48bbbb812554bd125c1fb4170e1fe00035bc55ce),(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x5268ff4f12c70955e7ee281eecd0b5ba265ce8d4e00780ef04a011ae004baa533b412bb5a558132016dd0f0c8a959db19c21ea0051220a3bc0008ef6de39c0082d6eaae680d29035d36a04fe473631c8289789e7c8a0cefa26871d8043a8f8f5b00817a3dd89e0532a1a492d0086b05d18e2830cf0b8f2f826601e7c5738001f30818e20105175950880c612b1a8f300be8ea6746c00c8be03d5b003cb0d9b34c007f9c48d330000427d4268048673740bb001bc3ce1c8807ac3b7ec9b0020594413ec0019865bdcc)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part6_30 : Good [0,13,0,0,1,2] (slice [0,13,0,0,1,2] 30 2) := by
  apply of_check _ _ _ 105 [(48,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0xb4531df201cb74163892000aea70f26a2b6f99ec57680048495ca9b2002bdc5b9da2002b0df32558006628ce965a011e5fc3cff60056c370877e001b67d901aa043afcbd7e1eb54796f29a2400113342c17007754115c9b201b1af5aa0a602313d412d2a021f49666abe000a0282be5203d966b5bc9e4e34c2e1983a01f14f0cf0f6000fd104e90201328d1fb37b00084363d11b000924a9787b0002ef8a8712000ba4c439b30005d268af9200021a72e00a0000114a55fb0000c5b0be3b00d42351799b004d98f97a820001ca8624ca),(50,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x9a7ab99300037e3d5b21800060f95b98a0b6904a8177b400116c2cb3f50009a759f39780b971a67aa9300053b77f23e0009869665a68001c7110bc8c8018c3c4a10ca0004fb11af7340015554098f60005585b9cfac0175573c514300319cc2aea1c0193a72170de01537bf82148c001730303722889231028978c01c59584ad9d00553faf666b0000d734d59aa003af97e047080032fea0cfd900008d09e6cc800073fbe5cf600012bdc150ec0004202e067d00003025ea9f400085041e2eb0001d6274083c001a10756116000e4c35e6e6800003016acc3)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part6_32 : Good [0,13,0,0,1,2] (slice [0,13,0,0,1,2] 32 2) := by
  apply of_check _ _ _ 105 [(53,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x1f4f98a12fb000019f13269fc0001b0b36848c0000b9e2b2fd000001e6785a57800233b4349e8c0000fa10c46a600106b9fbc0de000cfe00f6ca700017b45d97b500031e04c40eac0001756c442ec000954e79c0d5a13e7939a8e64800013dd00e5ea00688e316c6410005ad9ea45c680003ccd53055000016f7096082001ecae0c937500adfeda88c7e8007807036bcb80000f383b0d33000073c5df871000475f7ffcacc00000bd01a0e4000003a3a43b3000009352368d800015452f616c0031c13c9c9f600000bdad485b00000795d41110000a54948716c0004f07d9bab60000200336174),(50,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x6ff4143820476f5669817800021c4542ca00073a27fc30821828256e7c60003a3646dca0008ccd0d8bb0006c86d3721900016275c63fb000236aa38be2228aecf08385009aa3edec4840700614006ef0000b44a8baf40187145b7483000bcec5e31a001e5b39cc907012446f23427c000cfb08c75d0f131e48373800128edc2f49300c2ab212f9ac0002771fa057000303a62de3800669106524a000013987da8800090f9132d100019044de4900002ad4205a300005cd92b2fc004a4d23763700014897216a8001426ce13b900019c0dd27cc000178164587)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part6_34 : Good [0,13,0,0,1,2] (slice [0,13,0,0,1,2] 34 2) := by
  apply of_check _ _ _ 105 [(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x3247bac54005cdd00eb5400c56dda47d0025b5b6eee01167ec5ba7f813152e37f0c17b6acf32ba008cdde9bf24003edc7248b001858d5ba64070597620ac0040976ebb399bb758c3529002947d36968000f33a02f500c72b7f1b14041cfbabd9306b0b5ee86e81978b71fcb0005fb51953581bcb803a05c063f45b0e61c0030b4177b802322c76b36c004e1e0c74300013987da88073d5c35af6000a44bd6dc400425113f76000864a010a40011be4390b000858666288008b0f5308e0006bfdfd47800152c1713f),(52,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0xb538fa7a000063d55172c00007e31a4eba000161e34f3deab6b24865e4300004756b6f2c6000be94e7a4ba019f315897bd2002cdf78136200001fdf9ddfc80003f5a35e19407f115b0d7bc6001652dddc9f000193146db79a0078153b8a5ec001d6256a9f700010d038c40f80046dbe95159200015133d17be000a7ef1aac0a0056ac970e3120054acc3389580000ba0c58c1b0002044480e220000069cca27b00002d3767ab20009a5f6fbd520006c9493967b0000bf7f20b8a00008114dfdb30000ebb4a52930001d49191bb300005ae2ba9ea0000b3d951a3b000022dbbdb4a)]
  decide +kernel

theorem group6: Good [0,13,0,0,1,2] (triples [0,13,0,0,1,2]) := by
  apply all_of_chunk _ 36 (by rw [triples_length];decide +kernel)
  exact (join_chunks [0,13,0,0,1,2] 0 18 18 (join_chunks [0,13,0,0,1,2] 0 8 10 (join_chunks [0,13,0,0,1,2] 0 4 4 (join_chunks [0,13,0,0,1,2] 0 2 2 part6_0 part6_2) (join_chunks [0,13,0,0,1,2] 4 2 2 part6_4 part6_6)) (join_chunks [0,13,0,0,1,2] 8 4 6 (join_chunks [0,13,0,0,1,2] 8 2 2 part6_8 part6_10) (join_chunks [0,13,0,0,1,2] 12 2 4 part6_12 (join_chunks [0,13,0,0,1,2] 14 2 2 part6_14 part6_16)))) (join_chunks [0,13,0,0,1,2] 18 8 10 (join_chunks [0,13,0,0,1,2] 18 4 4 (join_chunks [0,13,0,0,1,2] 18 2 2 part6_18 part6_20) (join_chunks [0,13,0,0,1,2] 22 2 2 part6_22 part6_24)) (join_chunks [0,13,0,0,1,2] 26 4 6 (join_chunks [0,13,0,0,1,2] 26 2 2 part6_26 part6_28) (join_chunks [0,13,0,0,1,2] 30 2 4 part6_30 (join_chunks [0,13,0,0,1,2] 32 2 2 part6_32 part6_34)))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part9_0 : Good [0,13,0,1,0,2] (slice [0,13,0,1,0,2] 0 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part9_2 : Good [0,13,0,1,0,2] (slice [0,13,0,1,0,2] 2 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part9_4 : Good [0,13,0,1,0,2] (slice [0,13,0,1,0,2] 4 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part9_6 : Good [0,13,0,1,0,2] (slice [0,13,0,1,0,2] 6 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part9_8 : Good [0,13,0,1,0,2] (slice [0,13,0,1,0,2] 8 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part9_10 : Good [0,13,0,1,0,2] (slice [0,13,0,1,0,2] 10 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part9_12 : Good [0,13,0,1,0,2] (slice [0,13,0,1,0,2] 12 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part9_14 : Good [0,13,0,1,0,2] (slice [0,13,0,1,0,2] 14 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part9_16 : Good [0,13,0,1,0,2] (slice [0,13,0,1,0,2] 16 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part9_18 : Good [0,13,0,1,0,2] (slice [0,13,0,1,0,2] 18 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part9_20 : Good [0,13,0,1,0,2] (slice [0,13,0,1,0,2] 20 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part9_22 : Good [0,13,0,1,0,2] (slice [0,13,0,1,0,2] 22 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part9_24 : Good [0,13,0,1,0,2] (slice [0,13,0,1,0,2] 24 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part9_26 : Good [0,13,0,1,0,2] (slice [0,13,0,1,0,2] 26 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part9_28 : Good [0,13,0,1,0,2] (slice [0,13,0,1,0,2] 28 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part9_30 : Good [0,13,0,1,0,2] (slice [0,13,0,1,0,2] 30 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part9_32 : Good [0,13,0,1,0,2] (slice [0,13,0,1,0,2] 32 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part9_34 : Good [0,13,0,1,0,2] (slice [0,13,0,1,0,2] 34 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

theorem group9: Good [0,13,0,1,0,2] (triples [0,13,0,1,0,2]) := by
  apply all_of_chunk _ 36 (by rw [triples_length];decide +kernel)
  exact (join_chunks [0,13,0,1,0,2] 0 18 18 (join_chunks [0,13,0,1,0,2] 0 8 10 (join_chunks [0,13,0,1,0,2] 0 4 4 (join_chunks [0,13,0,1,0,2] 0 2 2 part9_0 part9_2) (join_chunks [0,13,0,1,0,2] 4 2 2 part9_4 part9_6)) (join_chunks [0,13,0,1,0,2] 8 4 6 (join_chunks [0,13,0,1,0,2] 8 2 2 part9_8 part9_10) (join_chunks [0,13,0,1,0,2] 12 2 4 part9_12 (join_chunks [0,13,0,1,0,2] 14 2 2 part9_14 part9_16)))) (join_chunks [0,13,0,1,0,2] 18 8 10 (join_chunks [0,13,0,1,0,2] 18 4 4 (join_chunks [0,13,0,1,0,2] 18 2 2 part9_18 part9_20) (join_chunks [0,13,0,1,0,2] 22 2 2 part9_22 part9_24)) (join_chunks [0,13,0,1,0,2] 26 4 6 (join_chunks [0,13,0,1,0,2] 26 2 2 part9_26 part9_28) (join_chunks [0,13,0,1,0,2] 30 2 4 part9_30 (join_chunks [0,13,0,1,0,2] 32 2 2 part9_32 part9_34)))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_0 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 0 2) := by
  apply of_check _ _ _ 105 [(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0xb0fa8a570084c68716041316b6dc3cd006171055d6814d992c1c29ae66373e7224004283f1ad2001240aa6fb8268325f7dbf094e817a822407e112892f7018a43af14241a7536b6fad0ce4a1c99a8c013660b92a404388982a0d81b2588dc53f038c3b324cf40060013067d0e1fc838cf0008f64c146b713017c3966b400c52f3035c001a3dc9e2494407282640a00daff0be5f0002ca0426da00cf2223499803ffe7572a5000159a3b958000780cbc3b0127ce9feaa800a6a1c690d0376e200561c000351e9dc9),(45,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x16c418c3b0038647620501b52971b0310025956bb1905a9e84ad63009d4a11b76c0191d53ef0c1599b6c3672037baee98c780341734bac3b65aefcd87f030134cad45802559295d9c5edfc475a10002d8427cf305e0237564a04fd0c62c09024cf3c9afe810da95189f100d89cbc12586298095b3e0692ec9577e20030e4d103b004fa8450f000a0600fd46400b9d036ac40018ab5cb2c15d611b6c82802331a5298000076a265d4001b47fafe503943d941b4002fff7fba9c12caa8702a2000ae27f5d9)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_2 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 2 2) := by
  apply of_check _ _ _ 105 [(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x1d7454eaf00890d8f47700034f78d9680001cc3c6b638023bf3862ad43fcb559c1858046581b663101a620659e26063874d5488c015bded76e280254588a1af0775ea49b4a60cf933cbba240537f12c86080073e92650b0420d42752d60418fa8915c40f6d5f2585f800feb8c3731a096c439d80208a13b9b43ec173917f72e78001e7f0f593005c0bb0bfbc01634e0420f800fbfb85abd800325cbb0d700170c2fcf500078b7fddff8000122f958400004ce845690025674888da0012869750580232863728a00003d5195b9),(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0xee9d01a0600410cb98fec00494402e2300452409fdd401204c443edfe4b85be26e499020c5574d040b5f1038b401011614b835d74e1c9987800ca59ded0d000d10de6922717b882834d182c72cce5cc0115e77548503e98bec36080dc7c08fd3f03b64d79751c0167ef78365067ed918538c17ff6a84f8d0d283bc0800c010d346d1b0002df391457400b37adacca000299c79bf80003ab4c458001a8981ec00001f789fdab0013b31a64f800520ccfa510076209ef414010ee2fbbe6001854576d9800022c18c4a)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_4 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 4 2) := by
  apply of_check _ _ _ 105 [(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x2590f2c688dc46ec5b4c88501fbb35427673144024f52fe0345b0ceed4c05b1e101245000c28ce98f30057cbf091e004490793f8e4009d8ce4ab782070a4da3e59fde9a1402460241ca033ea401e67d47f0680ff2d0faad30399b804cbea016ccbbc55ec0879cc8a8c0800049702ee300155775c67e45e47037e1f82f0d0bfae42001a4e201b2c002a209b3cc800dc13f6b0c0016c82e3492800027a733b5001de1b321f80140fc2dd71400012177a82803c192af565000642a23e3a007069a814d00008c645cec800006e268af),(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x1723cc81bc00795182ac1817c04d176100038e9276e7e00c77af6a76400d704cc76a0012cfa3fac906a69f7f26da003f2832cc0c010c4ac52a301b1a32167bea1ffd0987ddc004daed6248c18adc398222800fbe063aa50024e68e9b2207a36c37e470f26df94a383800217e38908052ed6e6b3f2094e5ac2af741966ce7888a80e64c24c36b00b674862ffa0009781587d0002232ae122800522904d26003e70b9d318000b0e6cab4400048e5efd90003f04bd2420049900dfa40003aed2a27740082692c2fb000022f6c5ef)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_6 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 6 2) := by
  apply of_check _ _ _ 105 [(43,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x269d95d24129dce28fa966dd539f392a5b93325da0a8a03a729444b4801e73889724f7817213588f661e6c86ce718e47847caafed8d4da737c050bc945f979b106bc309bbc3772e5576280a82dc38cf1a049b2e1e6665d0b7371517d6bca01c8b373a7f1456a2361939366ae00061bb54bd823d38480628340f561155aa31f3e011984d80f4015082a2c98002b769d1de513269761e14d44f5b434001df9c62900027540b5a0030ac71010014450d07e804833b3d4e8000ae302fd),(45,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0xf9cb8a0c00ad95b34fe071e5b42d2f0a6fc9ff112f6c2068e3adc1e162ba6fbe217eb660e6705aa8f692ae037df29aac740b7ff52e9be0263a0114c3087210d62d48b209fcfb51c030012f5d16332a3af40010d48291bdbe8004071286f41c3a03b6c86008db545ed100697b26269847003a39e844cc315c091a0754749c135781c1bf8b020118f1f64bc400bdfa3ec6a000ee49608c00148987f910021400034540019fd95e5c001a8989a484dd8ef2661e003c436b32e407968fa3dd40000ae427ab)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_8 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 8 2) := by
  apply of_check _ _ _ 105 [(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x78acf364d900434693195400ca83524bb26982496372410a08ae71e3009bae1628c401d2d2acebb028a80f021d409c179e9f0d0024da9c03c40037a7111c901a5c02d621408f7e68a33d0188fb8fd11c023fb4942bd02f011bab2c41263e8a5bcf01dbd2bbf21c0163ce2928f1ce0f7d758640de97f77d13b1b084284f9410b46f0674a01b0d2e867240461ad5ce390009054d5758001038ecb7100103b14a76003c92889c42008c5939c1a40003d5fa35d0021caecf6b8061be001ea2002db57c9458001219543f3),(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x29d30f8d50084c68715e81a76e79284e0096a5774a1400598a61983009cc2acbb8c0197bd4d99600a268ca0f4401538f7863302ec8e578a9d124d1df983ba62f4772c7fc2323be95648059077d1de5400a85e435ea01ea515b055c1b25a53679706c9a7e1dc54017300c95d10ee037490ada5b48f2de5180b0dcc1d417c00116b4830e00205059756805dd66b947900053558fa38030f670d216003282b5cc44055d58774af01e4d90a7a500006a88cc9e020b9d27649802e36d8d3ba0231a818bf440006724af1a)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_10 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 10 2) := by
  apply of_check _ _ _ 105 [(51,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x20d00239800042216877380040961984970002bef27e414005374872887c000770cde72b800893e76a7e50035b2f72af400002a89893eb8014b55374826652b8f3bdc84d001791b36c4161b4bde38839c010806521711b82ae66076b399091551a4f2c6e0038d058012c0006c42e6f8078000433aba362003965975a66600efa4634722402dfac342741800872908fbb200150fd033f26000a637ddf24800012e3396bf8000071a32e060001d574092f8000103c9626480003bff9028a80002e20725070000e2f1424c40006a53c7ea18009ad2efe63b00001af9c3a8d),(45,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x1f3399a4382401b6abe73be005e7a6fbdf90a51fa503d84445d094a4c30d381b6219030c6ddb85bdcc32b63eed80353e17991400b6602f6561162cc93f8427e394e2b268744d3b1a59450571caa18c01fe1a4cab90251a6a3340832dba9c4eb427c6560bdfc002401f15ef00859161b98b7b41af5a3407751a84117a0052182fc48000e975e19f80a58b261c9c00bf5dffdf40057dee62dd004a823326a8006a2e5fce000d2e4faa960026dc790310031ec1596380509b3860b828c81565556027a4724592)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_12 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 12 2) := by
  apply of_check _ _ _ 105 [(45,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x15f02be7fc413668a02a9e0c26ac307010012ab621e887b4a1faac9e8fc37312466006a04c33df00685847a29001051118654032dd43225e007d023998f008842a8e10f378b458ff64056c23fee6e1817449732d002e133f7af8c64d30d923409ea61b36de177caff49bc0ece56ba565883dce5269fc2ca8910aabe0cc485c620319eef92e0d10022ba7449e800cd1c4e1f60002b768ebd0098e8d6df386b461037f6400bf302de8c0478d99a257001b17c2cde80c7229ea8e800a15caa35c00012ce3497),(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x25e95bc4cc001539bcaca800f7bffdbc50030b88293fa0073681774040d469c3dae28013ef186d47064ff91ede9ed62c0fbb819400e4f51aac3814550d36d5d0040fd102aeabce0be79c5fc03f767fbeda80064f978cbf83351b8e51c015896a933764046276ff6de8018aefb90670460e911332e0060173cb64c01d26cac5a38006f9707bc50034d17c17e2018f447800240008c94262a8099fce04699002b82950d9a005dc1498d88000c16231a70002122bf7d6001a95f4d434007ff8e4483809fc0de0bff8000039fee1b)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_14 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 14 2) := by
  apply of_check _ _ _ 105 [(44,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x2f90b2b7ff3317a85e0c91f6dff7dad500ae128ffd900f22afa69388eada95dcf08d4dd5df9510d39c0ea1501449a28d6f0103de224b70647d05f96322c3b346a4f285ded0449f1862d8623cb018c5a17ed3271a0d8f79f03eb5ccdc79006acbb50c5008034027b7010b22c32f93c6448aa3151049c9e169300c58f86bfc00a0bbf2c8f02c0da89de1000d8e2c2b5007cffaf6db04ff03adfed00588b3724a0003a7dcefd0000d75f1a12e31d26a95e0e5fe013f5205a47a3aa6e0006fc0e945),(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x7ad6b3383a9018bac3182ac062a5f0f757055530ec258c00fc06ca6610a3c8c2d921c00bc638b7cd002f465d0aa4005c4203fb503dbfd3814240d36521181d01f6ba8071099bbb2b0e4e1031db63c532f7181dd67aed033db378da9c34d880468410897243deb9c836c66f238302ffa5fe53540510c99ec1b0517ba3aec7c0089fe535e9010af2fd2428009e3f76a820001b05a20e00017b107a02000e573c2e7404423c54afa0004858acc040009eb68865013f55879eb8039954320d900266d5b31b80003501b45d)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_16 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 16 2) := by
  apply of_check _ _ _ 105 [(50,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x870e77ad002fac36fa70c04bc75b2e1b50026fc6ae83c538ac9ebcab1f0b69ca0ad03dc002b3a4a2fc4007f11c6ea52400069734a749000a0e5dda4541ef73c4e25730044b5a74f32c02389f62617800013d2515ca4000a184c27f70007c55a39ca7f546ef612aff00618efc446bc000a2135fcbd03615c27da61c000f7f9bbfc100ce983b85c640012d1d31ae600312c1d7a9b400380d52c0d100009a931e5340004bc18a8d5001304777127c0004cdad706c0000038383998000377012bb6002a5b448ad2400084abc46c100010bc17e62400052856f1c9),(51,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x1bfd050e7c005428f1d49a8096c315281eb008d7103202f806da258f54c0c0010736d35c6801d776f485a70028721382cea0002b10c1d1240004daebf1e4814c76308dbf90021c843547d204b2d85932b5400487bb4794680007dec220d50006a88cef62a001ee316f425c000744aa73a18000ca91973cb85496c8136d2a092190b32add400792ad671018006e845429a500017c671f78e00009759ad60c0000afd3078a0001a1497cea9000107ded24a4000f596a09c78000020fe836900000741626c600008513c5dce00182adb12730006af29deed280000d458347b)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_18 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 18 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_20 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 20 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(52,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x97117a99e0000bd4745d6b000090baf05db000114a1575cd01238b403264e00005aeecbade0000f24b6647c0008f06c0afe8000088e45f9280001a364bb5cb000423e9418770044b26b721650007e61b837a6cade98e66ecb5000e8b412b35f00104d126abbe001b3b7f63fc50018ae93f3b8100007e68a2fab00019f7b987600025a3bbdfc000009cbba11a2600003a70e955a0006e8db9bae30000133791d56000005b90615601674d191bea7000078f52da9f0001365546b7b00078aeafa7df0003df254861200018ae7155cb0006621b9ccfe00013b12c9b3a000026aae6ac6)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_22 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 22 2) := by
  apply of_check _ _ _ 105 [(45,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x10b6af72001ce0affbf800cc905d46c0bb92571292873a670e0dcc00abeb2c02ed1be750856c000e81d6815801a428b6d4c23178304fc76ddacb837b8012a48f1b039054836557fc01617951d8800571692d1f05e02375e9087ad5915bdf411c1490c4b612fec3efab600d58cda4630399f0ed5abc3a0f2694a78003d90261af01c1ab9b649ae0c875ef668dd1947bfbf400024646a7f028c42f019b0026dadf18bc00702f0735203b0ba51c6e00ab22c6ee080617b538f88004c61419c40004862b5f6),(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x61873004f003404c231fc0d23e349cd1802041c8603c01afcffb792068202572ce4128d7746a78044def887d9c0698bc7ab860a374484c9640254b5c2d040758c153cc246ae6017efd308a2247c671c0041829814600b27c2648dc173396471b7000a27c50868e90b1888081010d707320a1c1797c02b39132685c4155400843e38d3301d204089b1c006b23eb3630007538a01f8000d789c54a006eaa489660048386822b70003436ebee801ea2892a7a0054d8fd1b4401ae943ee5e001a967029ac00121d48346)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_24 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 24 2) := by
  apply of_check _ _ _ 105 [(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0xc7013c0f901c4526f45d408bd07cc90b003500965e8c00ee8a6c721d962a16423341857267dd7500522d32b2ac14d0d0c29040065ba86436c02bb214f0bf016e7eaa93f41208a2ac91d041a5bad256417bbe21936100222d11a6d41354dc89c4306d368bda4f40021c96a2e3006c4e5e3bd4224c543a5b101be78096bdc00c54fe456e00b71bd4c968005df4ce37b0017b2342b280066593910f00399425be2c00b892d45a2016abca2b41400359619ae70017a2075e34002e4555103001ef132116c00060af81df),(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x19e7245d0d029c877a41ec006915dd9210002a79794bc5e0b7b138350414f6c0674c00f4a560bcb002f4b1a2f541a542c453850240eafa9c64ff8bc250fc3c16af7afae4416a494152470cb853bef10c012fb6097e30843c13f9b8c1dbab9cbec9c058ecbd050800282a2535103f2144e2fd4080327684c2006ac9e888d4116870c706600133eb7703804d80681027000626d264ac0037fb0547700027612a000012f6899f8b0000b2de56d8000768c4d890021ad48ad7800d8670ba4a22b97e1f070800661b69b27)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_26 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 26 2) := by
  apply of_check _ _ _ 105 [(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x1a82db06fca006486e2d7d40037f789031004ace6cb65c05e21e429530927fa60c9c40165b46432b007d02ef204c13f656d83ac003097f0af0c0567574dbb539e6c368364c2bccf0fc30132a99bf2ea34069f68c2cc6003593d1136c0c1a3d0a5d106528008f864003c86071b5da5c27722aac13fa3a13c19b182c8a76b4c0ec084cac2f002b3de2fe5c03b8308466a000d3b748d0800080c6f972001d47fc192c01d4aaee31e00086fe2d3c800864cfdf1f01d20f1adf880217a2a0813029b86aa04d80004b14f183),(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x406677d5b030c5022f924007e40579c0002d6fa6d72c01afc03732f0016a9d8a0a001dbd2278290035aeb8e7a00808d4084b3000d373a664013104293b8b0060a31ff7a2f8aaa79a8ff02ea3d1f46c8002300adaaa05fdad15a970dd9b5b02e0b0da8914017e4014e0492d8c84057a6909f402585a255c406c499b1e77c0ed80f5af12000ca18834c4008578f302a008d45915c7c004bc18a88700f9cdbbcfbc003c66fa4ed000090aa0fe4003752ef79202634a78cc0800a6a1c6b3d001c221aab580001ad6589f)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_28 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 28 2) := by
  apply of_check _ _ _ 105 [(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x1685eb344065e209084b0009070012c7002d849601d0023b1619c77400d74c36b1e0104d1ee4d7302e28ff3e9f60048ce46980c004fb1d02a380bdc8d911ff1b1f454a0a66bb6a840de56000d5a61fb730015eeca75fe07c4446636e84305e8240840060244c75978110f2d19064035f13ff2acb513fe78b726c06eb6553e0a000a5a66a41600d5fca73a9201eec900752800105406c96802888dfb85a001065408a5401489301fe4800048e5ea9f80f27712a27500291faa624e002f5eed6aa804bfc28cf99000013eea1f6),(50,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x75b313df00004806f44b78000aabc967db001e2941c85380127f7d3126b05bba34c157b80016b3bc876900073f722332800bd089c332d0004f061e9af9b9bd3919cfcd074865f4485ec022b44a1e5e700071ecdcc7bc016d19577e9b00334b1b7fcf00298344c022d000376ceaca0c00128c5930dfe515bc5c1fd300014227bd372004859fd865f40000848fa8320018115d2b2fc002e251faad600015124227f80002b395630f0001323d92a680002f434fc5d000033ce7fd2c0003fd7b9d11002f0abee1898000c1424389b0003811f370080000c93dcefa)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_30 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 30 2) := by
  apply of_check _ _ _ 105 [(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x17c6a790f406efcf22ebd0006e2b2ff090179f34fcbce0043222393f400e7aff5d3780fddc41ade90012b968c0aa0038ba946ca4057327a6c5e800c52910f63210a1cf6ad7fd2373258858c06cf9dc266880134dfc1d570407fc87a3be073702cacc9c0047556c14f80092defc7290561d6796fda12fc69d5dba40f818c34a19000e2f592246001746f8ea9200224193a118010de6d382880000e7c95f7000912ec0eec000c01da76ac000f7485997801e5f7756ef008d596398120006ce09f3e80051270295380010ff1aeb2),(45,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x9c290b16c0100a35b16600eb4e363a303c2d8e8623814fb122725c0102542abce0e01eef4e4300a6ac0d81b806c8014b08c0393d46dda2040db6de1ab247078e5edf84055bfed5242bd13390587fed73758e6b09c09aa5a7283261a73db240265c9169560fca14ca1b70c5b837d97e8282f0c1f1981b83c22a156010491443d801d056d78b2024d14558d9c003689e52f6062d9842bb30008ba2da0c0012d114eb180229a0aec7c0004da1ce350002ff2f16380158cb9341c32f36582ffe000a267025d)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_32 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 32 2) := by
  apply of_check _ _ _ 105 [(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x256bd3c7e00d4560ca2f0002ed12afa7000c2ce22b4410dfaed374200cbe01cd734019caab87e1036c38319ca40151909e0d790b3881df39c0092998cc609e01bad70da41a6da4f9d17006390d7507400796a2a76b00c4784b6c9413c0c5def8f058ff0878104a3d4faab047a91280f59d2d039e34e398f02bc586fff6c007b35b965101ba0208a5cc024d0b4b84700f35b26890c0001d7d3683001d0ff049b80351c0f39bf0020607709dc004271bae9600005d43a6dc004ce5f7fb9001fc693193c0001f2b6557),(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0xaec77444004180be015140e4db1eabf107cee34f5a60080ae23a234002d779f2f4801af25d528b014fe32fae3a018eacd0097c00e760b9503814b143df9fd5e36e1cbc137d4d2c699d8ec00d5709060381c48fcdd605069433a165ff17220f751f9c0d9e7397fcc0089f79bc495027450071a440257880418f41080dce98188006cb38901c0029e8a9c98c02d3ca4fa6ec011bf2a1bff00044b7829b3000f2226b83e0ceabc2908080000e89304b8003e44b01cf000bd20bc4dc01106c933674002abef99a700011bd8d3cf)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_34 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 34 2) := by
  apply of_check _ _ _ 105 [(49,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x108be34b4020708b113be006a103157470002f319c7348002bd22dac9c004a182ffe5200ecb0e6b446008ba7dd366c000c5ed2e875c01b207e47db61bd7b66d266100019de28ea2804b75b5c8dd7fe901f73a78e0012592e520d00796e4e5534801f4440f589c0007451a9d6200004de342a900085d4f51719d0e12e716b3401177e5041060062b2e8e237002d91c575cd80244f98a778c0000d52ec99400168b325ee900019b5f938b0000fc3cd3f640001a5f0758c000217c7460f004ad0c7f5140011d85869e4c00c4edcbad0e00001b46299b),(43,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0xefc453ef042199aebd18029c7f0afd032b2d1727a70b7458e63d49be72bb0f8c528934c0d008ef70e8fa19b09ef46bc04d84afd7c89bcffb3ccd2852accd59b3790a7fa7546cf9dc264a8e0299b4ac321cbf52ed2e56c3b92e7bc0bef77a5c8a2dd05fa8ab6d3ac3944eaa7ff8982cb4e83c9a58f48054c6f5f0601f2458ef2c3860810e53803e84e69ab806efa3c2cf00cb5cce7b401dc43f37f8235b2bae8280160c6f5d90f60a6ab8340135513321806bc2bf41e8000ae3065a)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_36 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 36 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_38 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 38 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(50,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x79b670ed1002baeff742800001c7ccefef0048be029d56c0035c8fb817c0011fa44cd14800c5a028fbd50036d8a3c5c140196b9d1ec2b0034dc03d83e0013ca9e95173000efe87bc2dc06ae6017e2c9a0dbba263968c00131cf83f97015433726c71c00c8df21e2f0001282c01c0500049b01ac0af08b2038dc7d540191c5caf49400bf1658809bc014036e3e17a00109f5b400840053dddc2ee8000002fe5d22000003ae7365b0001dc29fab00000e37f59ab8001109a6cc35c0bbbe14a4f3f003288175541c0004bbcf0b080002067a532880008d232ad65)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_40 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 40 2) := by
  apply of_check _ _ _ 105 [(50,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0xdf26a2298000407c655aa800057e33f6e50003506475aac0b102d01f5bf0037f5bb6d3f400423e3bc8e300292378e921c02dea73b62e60006e060458f6f4e9f49d63cb0127322545b8c0267e15546bc00e2abbc2165c00a0b3dbcb7300a240eb67748007c5df57cba00760bd3c25802662d0cf92d80005398ebda0400e9d9cf33a000d4a415aa69c00148054c639000251e6d427400093c3e170a0000626d28de80000996372740001e345023b40003ddba261f00053497c7b1c0000b776a4490000410b2e6040014e2d5174200006b7c8096c000009ea45ba),(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x1a9553d28b0007b1419542800a02d8a4a901efc28e685201a0e3a5b84c00d704cd2228008dc699b1500091ce87102029c9ac2e9940044a69d148001114224b5b06343c4849ab2e80d4cb6ea404a77931ce380180fdba4cf01e1031b46aa0703a4757d340b4d9cc6a180b7a0d17c8d7008c10c4a4ca12a1ded8ae3807ee0844d0a8006273588d10056517210f6002ccae04878013fc7e2f7080000eafbac500d3bda5fe0a006ad6fc0e8c006c202179480024bfc0094001593397d1a002127c16f8800795ee52c180015104756a)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_42 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 42 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_44 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 44 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(44,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x55140dd20104929161500760a5f617053197e48c40a6742d0514085fb5167adeca35cb182503248000e2b0a38430b400016d5c1984f10ec92a32c709a7c8cde47932bf5bf6e72e79dc311930153601dcaf1e0188e562d0aad3824df90ff28d0739b00823d7a3b935dd9c2b4c41eb64d292af0df65841eab0072b946d290bd5195108b11b4f1db97500049a704af0001db41b0100218c018dc001165b28d200487bbc91a00180b8f5970042602b93700f4733f4c500c8a131a3b00006e079e9)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_46 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 46 2) := by
  apply of_check _ _ _ 105 [(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x3215aac1703d50cec049c00aabc96bf5078e2e55fa8412044ecaa9f0516cabfea440f5d26fdbd900b535ba2a2c0838dea151486662c9eb0680583372138b044a601cbbe018969afe917005c70590c8001c659fa0eb06f2f9ec702017accec39b709738a62a28c00bfd4313bdec5c861b75e4295a522e779118ad12d116c00e096fd15b002e5897b1600093c3e1721000bcbb9e924003bd15ef00012efe4816ec006bbbcfcf90004eb229974000621190c101afc34598b8035015b3c34004a533f24840001b27b56e),(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x53ff1df250038d3612ca004d1cd75713027f1e5dfa78d0c5c1d210904d96dcdb59c0093cc575e60019e8815cf110c665922ff0030c77cb2d4ad60e41e3b612f8a2f0a7c03eb933572bf0071d8c6fcf80ff3491f829fc6b449bd65f9cdbe7a424e02f68e8a8f9c0e808d6b5200e699e7c9e19a85a28ce2e2047702c012fc0a9239a56d111794e7d4db5a14a99f356b0001a5b18d440067dc2cbd20020ca8103340086b2c2d32000bece1354c0028f070bf4029238343ff800922beef410033ccc552440000ae3029f)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_48 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 48 2) := by
  apply of_check _ _ _ 105 [(49,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x235eb0f18401d020db25be0003a9b94e3900038b25b1e382b57879edcf4002c4f4e6a3e001d1f6e98d7002c85ac38fb803a21e26d8dc00f2a789c92a000794844b8b0009d01e669f803571c7435c40522e0aa5b7a025514ab467d0085b016bad6801cc9845abfc02d031f4aac6006bbd99d1ae00047011179d804997a7575a401fb737fb31a0008a8e7ae01019d97177c150018211909714000119539062000033ce551600019bd8e0a280005e39ccee800735ddf27e00000e998b49da6b5d5a9dec180179c5f791d80001728ff31200001ef5664b),(43,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x310999eca406619e0e178017413ba5b016b5f8d00a5bb923120040e043263458d05b3aa47b179a28eaa76802e1f13e040df00e33a180e02f5048900712d72aa2a6caf493a340b0bf38b2a94d1812c93301c1d70b20a348f1b7f91403906669f48167ef77af50999a6dfe7c6215d1ff2d6f166adafdc88ee843dbfc1a4fd291986158c54b31d80737c9db6081b4fee179105bc142123801336aecdcc03de63298b8000ace86ed0366262e0820196b5b9524020742bb0f00f41c9d3b1)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_50 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 50 2) := by
  apply of_check _ _ _ 105 [(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x3f1d972d3c0093c023a7a800931fdce5b10e9195b448a05d401ad974cab919d0e1c6801979557ae50115bcc57f1e0b7deeeb95dc00cbc38cad78c90a41a780b76693e1d589a09efcfe93de40562b20167489b6514604dd19c9cdfad91201a9d9f36714080601133c681a10dad4caf0141d4d0d55fc8c9f211a37c23debde0a2680065a5806ea00bda4fcec120180ca1ce7300006c702c700002188673c000164c5877760195392dd6dc00329955d830000696dd02f0089ce061de600a1e273254800287f7ced1800022f912dd),(51,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x2651604cc0008a48a4e1080260232d90d900282ad9a1536a3e848721d6bc00671b26433f8001bd0673dcf004653bf323ba0055208383e9c000afe556828c1fd01384cec9006b7ec463b780dc69d0be3c3c0154194bbb6a8000c3c49f3b50001b4040d43e007fec201249c0000b120647a800215c07157d06f991ce5509e004a53f298eac0f8310efe4ec8001678e2e07d0001e30b28ca8046517374e12c0000fbee545a800000e11cbe90000c82403da200026a660657800001a1d9f3480007e3363c7e00001b291da560003cf552ac9812570de0a76700000cff3c375)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_52 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 52 2) := by
  apply of_check _ _ _ 105 [(51,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x10b6245e4000552bfd63d800090ae905550009acf011a92044c19d9f59fc04c34ca4b5508001d59428933001cc07c7c40200f61fad292f4000486db73bb801c123980483000380370a09e015494859140e391768f799278000a184c1f8d000efe1d5d2ca01f7f999f37e4197de5294aa2800094921c0b900361c8973d8600a7ee342c44c0175549b4561801052b4eb1bd00102ce3507f42fcce8efe5fc80000203e4f0a800008271e692000d13d4d667c0000f82e0a8b0000043158233800108cfec389000025b7fbbcc00008c05fba8c011fad4b062a8000194640e8e),(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x2a1e47dac18009b7e7274c81d39afdc85d2565e2d286b23a020053c6ac01077e3d0a48053420969a3012c090237be002277a71164011722634958016c9fd5f5f2f7b5904b192071134dc460c004433a0c5283008863a86500222781cc620305c367cbe41773233daae8001ad4f7a5104237ce528df84fc9f75d70c1201b19120c809958a750041d3a0413957c01180eab256801701401553000011d3f8150012f2e2bb3c013ffa9b00f4001c12d4e4d8000a724eaf50f6e4fe02d9601dfa7a8f5540651ddee7120002a0f257d7)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_54 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 54 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_56 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 56 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_58 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 58 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_60 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 60 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_62 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 62 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(45,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x34aca591d66bc770829ac049d0161c48005cc56c33d84f183f9cf602dd8a6c39da08feaa3d68f920c1019b3881748ec9ef5c9da81d2f8da46a543fa7c500c0f5e87b20315e16b296067250e4c498015efd1e2980be2bae642b87cf7adafd1417f80054d24004c8da5d5b0299e2b51328f59372fd32427ddfb44dac003e78113a10051b8f7971020e5239cfb4002bef3211e3770b1528ff0010b4f305e800522f6c438002c9b0c4941ede848742c1091abc041c817c732f64b038f6a1b771e000a30d2b35)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_64 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 64 2) := by
  apply of_check _ _ _ 105 [(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x122c0c0e14012f7e2d827009c888c153f0004aad890d6080cc9e9952809acb2bb5b78012a85bee5d044fe83579c6057cb4f45aec0078ec69b16801d1e62e771268ec6b1253401e6f9d8cd64088f636874580e99fed8d5d0069d2491c320228c48194080612d8d471f80009bf9df8185731303a2220044a901341c0b24e5f7de10007b37f3dbe000b61cc19ca000ec2228d54024b383229c00710f3f8bd400016bee157200115dbe93b400446e037658000e998ac910005005c905c002f52145ef4041fb464fe480010f66d049),(45,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x3afb122dfc0059886e6f0209118a0b9f006789b8e8e83fa83cdd83631d4821e3fa05e8cc2d5b00514c99004c8011d3b8589c039f535bfc802bfbaa2b0a0894f6494ff00cbd4e5fa4401bb3cbc5ba014e4f51843112e07440468071a76edc481bac593acd01b130eb8144ff45c0698c004f49ef2b5ac12f0329e58201677e45e550022f101cd38518d889845c002a0a32ef8115602d98d600148285e250004678100d4002ac45b8a6001b571c30d02c65d2e56701b818364658013a4a266ca00155088833)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_66 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 66 2) := by
  apply of_check _ _ _ 105 [(44,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x2c6003ebb04a899a3abf21316171f070110b0dfe6d0a0d874aa1a014315684b10548d22cf5f164385f341931387952fe50ddfaf457970399d686b7b0111931f1e726bf32aeecd188e22a29b1021517226cf12a37912e312e5dba283e5180e06a0742010953b50ae00e9c521ee1fead6129f0d1a7470dc7490cc485c600d00f78b042f701037420ab90001a92f88b00414ac407604cec79f173003eb3b700f0634d0330f20004ecb74cd0088e56745200644c9f9eb098bfb608a600024a70413),(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x2bc213c34c0030fd8a0f98003eb41db0f0282652f2f6636636251c77400d4dc49c8d80ae052809270145d8842216669e611e94340164c866c4cb2fa7e25743ba283d92fec8601a77a4a58b41480d1d2ac7001627cb483504ac1d691c6230bf93223ce4067a824fd2780128a9c32745d1d0fac67ea06035c17aa5405d67b29d618005ae84a31e0073e00651fc000dbc388a3000104e44fb080063e6811aa0001ef7503b8001855450fbc22dafdab6c5000109f96354013ba6eb92f20030129e455008c754ae4cd00025a4e5337)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_68 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 68 2) := by
  apply of_check _ _ _ 105 [(50,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x1f83ae892a90026987a973c401c0b4a089a7002cedf6c08ef6669c035fc5500853eefb13fc00aa6c1d3d6d0003f2bb61cdc0074ca58ebcf000315a74d25c019568f764d903f70b890d3cc01a9a38c3835005662adced6c000cf51fbffd0009db954688400dc2cf75bc700030d239ddb00164a47098c500772b401a5b4037d3f57019500645064a1774000bc7c740060024538fae9d0000bbbbf9eb9000009a7464e4006c420e894f001452c73bc24006261514d6f000048f5402140001595310c30009266cf793400150b727d8d0000bce2b4ea0000f709b4f0f),(43,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0xf9cb9c64127e426ce9814b06ef37b2893b7948661429ef375543c571b27a08162c0184c701f52475892121537bc0a401eeba44b5806a2573a71026d7cb79f26d9c60fe0edaf457edfb88579eb5aed01187335cf4a5f4fec552c5738fb56aa9906c8ace17101614ac5796598faf429ce3cc56651069b6ad312d4f0aba9c1f1d60a3a30176e4000d4ad129006aab096050051feae9641136633ba54026a570ae20029db363b462f6382ef840080957ebf800a39a41108008ff3ee1d)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_70 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 70 2) := by
  apply of_check _ _ _ 105 [(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x1a4d32f99c001851bd2780099003212b50297810842a608fde8e50ec48f01b19e40baaba06b0567f00926f4696a60022bc7dd3b417e9be8de6680106456ba910016c7b82b1e040f5ebf2d9675895714ceb800324d501d3022359b1cfa207c17d860dd40042439292880136b1071e972413f1e80ba857eecea06ec04059afe30b800d730ba3523d5456bb54520099a03b18840011f594cf500a2ffa7f751000c27369d4c013fc282d700001cbd52734800457edbe4200010ff4b58000335636ade8057ce136cc5000e03d39a4b),(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x1e016532f7cc394596e3758800cd26889ef01473bc49e92041737038f2c0a943722c7e801d5942743b0042e70aad2a04a9608fccc402300b966e7806c7ca6f596e4fd3e22cfea0530610a799c1a3eaa59803801f37f6e0f500162b60653e04f8ccb390f4112e461da8d8016ca0f1ef9049e7b18363a10089f4e3d641479db38a9b8056e2bc3cc21dc797d04f80009347d4432c0929fffc6db0002b5938b4b001b749fe742013b453a7db80047461d75f0005edc84b6400d05ce835ea00213cbcc1fc0b7f5579c3e800022503043)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_72 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 72 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_74 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 74 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_76 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 76 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_78 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 78 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_80 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 80 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_82 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 82 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_84 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 84 2) := by
  apply of_check _ _ _ 105 [(52,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0xb1ac95410000b97a2ce9f00007630586f300151bd0e9587000ae780248e7009b8e84c77d50001db004e2cb000a4459ece470005b57c1dd95002ff14c84fdf014d304f6706f0000c9082dd0b06c717dd1ec1b0000a51f4deb1c4800ed44f94f0003ef7dfad710029fe5e7afdf00081914e6343000055f4f4a9700018892bca43072758e70299d003acc55da03100071ec4a94610007f3e6c93370002c0da8a1ec00001589d76370100004e3dbb7000425edb714300008b7cd245500000c8e68a970000077bdf4ca00001f1d82c2900098b5b36bc3000f2a085cfe3000001eda060f),(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x55024e39000efe118b2c0f487321c07001c50001b5c1c00b8162d55a9c66112e140b0f60e6ddb001d146d3c540128bcb133732adc980af04031673010c54d6153b3f31c008de9fd2ff03b6d0c0f33c195f921333f8c3f5f4157ec1f2dc46a9a7003cd5030d34025eb3f9fda053fdc5c4044253c326e84807ace48947d400962580ba300f5687e61b807e1e387d42000e7b562bc80117d0a4de600b64febe27c00b88bde9d2000be499e2bc0038394d9d10036cdf9efb8005ad7d4133002a6a3a6ab80008a6e3b4e)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_86 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 86 2) := by
  apply of_check _ _ _ 105 [(43,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x1c1f37cec069d51ef08f892c8a80190144c5b5a701a49187d9cc1077e3db4e8cc23a09d9d32054c9a82627e3a885f8c3098b4f3219314d5ad3e12130da9decc9efc6985224d6cfb3210b82158e993114162ce3cc522d0f82993c494202b47a781203876a97019a4ebd812ef56f3d01fc96e43ae04a807b61e298411493b6b4c214f81ccb7dc1433add4fb724148b4ba70ccd0a4904e0191ced6d981d5fa7544580214824e1300fc69f8b8e0b6f83875a805b71ecb0101747031d5b),(50,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0xe507be534d700036d57ce6e80068540e77a700002a34b677c072779b8c4430046056bc6ad40016b3b64c23003156ff5683400ae33432839005677e1a11f4131445edcabb0052c4134cff4005026883303000622abfec8c001f39743683004bc4bc95f6c02001279f9ef02a097aceaad000157f890d79001a6cc6c6cc806151bcf1b29003d14286535c0077a3930ebf002215e1a261f542fb55d9e62000109f79d8180001ed23d3eb00264be00412c0008dbb87e52000006e8d2f580000431ebcc20001dcd968d4c00355814553a0001e6f93c6c800006fc0e51f)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_88 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 88 2) := by
  apply of_check _ _ _ 105 [(52,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x2bc5e7ad0155b4a2d197e000c5e281d66600026bfee48e10004e0a7c0559000a0133311b50001713990fb3001879093d1170014c2ffc5d89000090086af28000316730085b000221c6b898f0012180a01e7900002d637a84f00004b1d3d16101214c1b2d433000e74498803fa552224ef29850000cf09403f0027488dbb651d03f87ef44469f001c361f32c0d0000b967e7e5500001d518399f00002dad51b9f00281818a5cef00000ee827a4a000097742d7d70003adc1eb27b00000339b144e000083528babb00001b987e98700002b230b906000765a495add000011bc590ef),(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x1820afc9a4060c0548849800a2dd6966900d8dbc1aa8201629dbcd06409aa7bc1ca400069c57ea9a031059971c5601baa5e206fc07b3758c68780701da4daeb79b4b970a91a01cf1b9fa008119498088bf8018ac053e1501bec9fd24fa3ee54fe73f94018e37837b8817788e6ef45038dcd04a5e70d83a1efbe5c0e44c696d5f800b3c4470ee0007e5b3bbec4ae03b19930c0008425115b000135649dcb0013cde20fee0014a8597fe8001c2700d8b8002c92e681d001f9da5a35a01090beb3cc800b7f8f889d800039643c1f)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_90 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 90 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_92 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 92 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_94 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 94 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_96 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 96 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_98 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 98 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_100 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 100 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_102 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 102 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_104 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 104 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(49,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x1699e4eb4a400f6f94f495600665d20cba200045d2e47f68045cec33e9c40041406874360039f56e8ec309e4b1b64db5800750aa9556c00190bd5fd7e0023cb3b0e9900a4c3fbc9859dc2c86edfe7fee57e1b444ca01b976608eab00b8fae32e818043c4be6ba580294667c3af200013ccee9f922b78683f59a820d6ba2783cc057a068d4892000b975cf35200041ce456498001165d3d608000bdfa3fd44000543a8272300002d364ce300003a1776e1c009f069b7d4400217c5537e300997392bc6900013a4c995a800046778b8160000ea50150b)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part10_106 : Good [0,13,0,1,1,1] (slice [0,13,0,1,1,1] 106 2) := by
  apply of_check _ _ _ 105 [(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x26271809c6eeeb55a12480803f57fb310009e5bff6a200d643ea0cc8003ca359b6080063dbc99290343fa54b22a0512f1963b6c007fe709e3580c4ee093d9b018ace32ed0e076c6c3234c033c0f14424b8065d854b0f70225fbb7f28a0473f7c48cfc04b54e91434800eda16928b06c24bfcd7076193077290ef20733677864800784ec741502ff31b5ab14020532b33f940000d4ad22280012a5ab85200faeffebee601b1608e8278000f74ab6e50038b2e263e60a535979227c00120d749938068a1bf43ab800021fd4783),(45,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x3e0bd874ed2d7ddc521ca00931fde31d0604fb12fb6808173d24fe6bc3745b8e180aaf9f39bf6049c0caacc581c42c37aa4400bb8c33fec0046dc59073683b7b4ca4d5b1336b1792c2997eda2eda0dc3b6a21eb0f86036b7d2802ac0f3ea8c018e00b8eb610141bad9b528f4db49d918c0665fbf5ec5a2d3b6edfe00e979aa7170561c3c2ef982ad38c4a38800d22366e160006c58c7ae003c6fa26b7001450c3d64800a5be04eb0000587d92d704d65c8a707001f4475fc6c0167d7146ee000359de06f)]
  decide +kernel

theorem group10: Good [0,13,0,1,1,1] (triples [0,13,0,1,1,1]) := by
  apply all_of_chunk _ 108 (by rw [triples_length];decide +kernel)
  exact (join_chunks [0,13,0,1,1,1] 0 54 54 (join_chunks [0,13,0,1,1,1] 0 26 28 (join_chunks [0,13,0,1,1,1] 0 12 14 (join_chunks [0,13,0,1,1,1] 0 6 6 (join_chunks [0,13,0,1,1,1] 0 2 4 part10_0 (join_chunks [0,13,0,1,1,1] 2 2 2 part10_2 part10_4)) (join_chunks [0,13,0,1,1,1] 6 2 4 part10_6 (join_chunks [0,13,0,1,1,1] 8 2 2 part10_8 part10_10))) (join_chunks [0,13,0,1,1,1] 12 6 8 (join_chunks [0,13,0,1,1,1] 12 2 4 part10_12 (join_chunks [0,13,0,1,1,1] 14 2 2 part10_14 part10_16)) (join_chunks [0,13,0,1,1,1] 18 4 4 (join_chunks [0,13,0,1,1,1] 18 2 2 part10_18 part10_20) (join_chunks [0,13,0,1,1,1] 22 2 2 part10_22 part10_24)))) (join_chunks [0,13,0,1,1,1] 26 14 14 (join_chunks [0,13,0,1,1,1] 26 6 8 (join_chunks [0,13,0,1,1,1] 26 2 4 part10_26 (join_chunks [0,13,0,1,1,1] 28 2 2 part10_28 part10_30)) (join_chunks [0,13,0,1,1,1] 32 4 4 (join_chunks [0,13,0,1,1,1] 32 2 2 part10_32 part10_34) (join_chunks [0,13,0,1,1,1] 36 2 2 part10_36 part10_38))) (join_chunks [0,13,0,1,1,1] 40 6 8 (join_chunks [0,13,0,1,1,1] 40 2 4 part10_40 (join_chunks [0,13,0,1,1,1] 42 2 2 part10_42 part10_44)) (join_chunks [0,13,0,1,1,1] 46 4 4 (join_chunks [0,13,0,1,1,1] 46 2 2 part10_46 part10_48) (join_chunks [0,13,0,1,1,1] 50 2 2 part10_50 part10_52))))) (join_chunks [0,13,0,1,1,1] 54 26 28 (join_chunks [0,13,0,1,1,1] 54 12 14 (join_chunks [0,13,0,1,1,1] 54 6 6 (join_chunks [0,13,0,1,1,1] 54 2 4 part10_54 (join_chunks [0,13,0,1,1,1] 56 2 2 part10_56 part10_58)) (join_chunks [0,13,0,1,1,1] 60 2 4 part10_60 (join_chunks [0,13,0,1,1,1] 62 2 2 part10_62 part10_64))) (join_chunks [0,13,0,1,1,1] 66 6 8 (join_chunks [0,13,0,1,1,1] 66 2 4 part10_66 (join_chunks [0,13,0,1,1,1] 68 2 2 part10_68 part10_70)) (join_chunks [0,13,0,1,1,1] 72 4 4 (join_chunks [0,13,0,1,1,1] 72 2 2 part10_72 part10_74) (join_chunks [0,13,0,1,1,1] 76 2 2 part10_76 part10_78)))) (join_chunks [0,13,0,1,1,1] 80 14 14 (join_chunks [0,13,0,1,1,1] 80 6 8 (join_chunks [0,13,0,1,1,1] 80 2 4 part10_80 (join_chunks [0,13,0,1,1,1] 82 2 2 part10_82 part10_84)) (join_chunks [0,13,0,1,1,1] 86 4 4 (join_chunks [0,13,0,1,1,1] 86 2 2 part10_86 part10_88) (join_chunks [0,13,0,1,1,1] 90 2 2 part10_90 part10_92))) (join_chunks [0,13,0,1,1,1] 94 6 8 (join_chunks [0,13,0,1,1,1] 94 2 4 part10_94 (join_chunks [0,13,0,1,1,1] 96 2 2 part10_96 part10_98)) (join_chunks [0,13,0,1,1,1] 100 4 4 (join_chunks [0,13,0,1,1,1] 100 2 2 part10_100 part10_102) (join_chunks [0,13,0,1,1,1] 104 2 2 part10_104 part10_106))))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part12_0 : Good [0,13,1,0,0,2] (slice [0,13,1,0,0,2] 0 2) := by
  apply of_check _ _ _ 105 [(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0xe5780f080d9410cd3b100100433b10a000b39d8c74404da7cbae4e800799117d61001a30c58ca2023da0c928e006f8563f65a800d280893f1203b25766598006eaafe2549444aa16400e82737effa063001cb225c94a03d7b4e3e9dc018f0fed56b843dd1bc698c00202761837804970d2d7bb409baa5e376d81d57fdb9fcd01685db3ffaa026b63dfbbb60023e51ec26c0068620928d8000085df58a00d2f303dc04001e20f5c9ec02725b8b51d0000127df2db01545f7e2a440055e830706c008671576cd80001af1535c),(51,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x1f70a8bf60000cf81b1227000eda6bd353900016375e6cd562d3865c321c800168df226c90001646949d0600f091f82aa86000a3858d13fc0083bb4786a580275b65f03400007be81b07c0004a8608b165400c13d0e883c00121a815f6c600018df6836680c16a82b7b9ac005d5d17f8d60017d3c638d51000250c0e92760045027910d3800a352a5c79b0009d49d3962a0001743b59a420021eb500b8280001d08d1dca000001ded3932000991499f9c200007500be60000020b571fb7000000ba009ed0001b92bb2162003aeda8d00c00080603ec6b600008a3225fef)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part12_2 : Good [0,13,1,0,0,2] (slice [0,13,1,0,0,2] 2 2) := by
  apply of_check _ _ _ 105 [(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x15ef4408880cbc74b29dd00b17476f9c2004f0655d6d40b0db4549e2a893df6798fc00079c2cef0206a28261f5240060fa012288001d82e13250006d2ef665c002cae4c5c140e1cb293f9f000899a160d10011875cdb1003cd5ad4439c892664e700a000499de65a9014dd8594e2a04942c77935460fdfb271c680f99e8a3649002bc6267a4a007b9134d1a6002c545d636802850bcd8ed000e0d014f530003ca9456360045968cd6280000aed22bd80042a56609a000ee9340936004bda36e9ec007a75c946d8000c43cc5c4),(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x1114a05ccb29013da0a070f805755d65a2149743df46f9d8191d453f3545c6a0adf75c195eecac17b0328887c43c4066cead2fa101522ecdd91c11aaf52f441000edc1331559f77ba570270bb684eeabf8169eb6c953c064047952efff28a4cbaf3a06dfe185dfec015d22457f5d380ad71c494994b00865f508d7a1f7c1081109f1b66c2024de9f8a404000cd848c6402e488e3a28801f47b110d900265cfc3aec0036a7600a60010d88a8c3800877a1410b19a019c509c4008cc00fdd401b8e396ed580002f816a73)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part12_4 : Good [0,13,1,0,0,2] (slice [0,13,1,0,0,2] 4 2) := by
  apply of_check _ _ _ 105 [(45,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x11d6861080c01c69b09e520ea2bdd832c052200621746cec6a2ee955a999b2438ba00607e99a11037c568c2d680d3ab542ce402601b9065e1234c84a8b41b5d2531c5105402e0502cc009e928844e0015fdc92e209244efeeb2063c4b25a7e801d09e73de001d88c8b7c704b56dbedcfad9c5f480320264b06ee76e009c2b5ac11044448c10110167b2393fc8009e9fde994000c45ce4c501da1f15898000c73bb1c74002e5d635ba063d9851bc6939ee08b08d006ba83fa5b402a2b18b090002568291a3),(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x10a4ec2da8fd6af384e10805fce069fd00066e856f4091a918e94458009a635c702801b457481c6003f30583e8801ac788111000628583ed0992e6b9eac2e00520c0e8fcb7ddaeb37382001fe2279c2801cff3f42700335892cfa9004de96fd3920018654a0f7002a3223123a06b8b7dea8682e2d0f764320d2594e4f3a8365cf9f994a0028317f3f28ba66e11b06a015d22308ecc031e3cc024a01bebdc0e16800975a1527b5e6f173646a80064fd6ab1a0046eeddad6c003c44b41db0766bf8b5fcc0011bb9f6e8)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part12_6 : Good [0,13,1,0,0,2] (slice [0,13,1,0,0,2] 6 2) := by
  apply of_check _ _ _ 105 [(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x149f0a9f100264300bb748111b1a0a72a07d8f36ed90800cf951ecaa00e7517d3f4805d69da945a014f2dafd288051a9ac77620443149e97b0197b2993d4a00d8a0dfaf982e248f196a80827771cec600297b11fe6807a2e800b2701e4a4e35cb60a1aa1b84dd0016541ff7ea0038d72808224ee3f94cbce106efa1dc2c000c0d7beb1b02185d7bb1cc002cfaad43b000227c402080002b2b90920013ef15d34c000fa8b2efb0004c5997d4c00153f45e3b0197e41f8a6c00cffcd9b82003bd82fa0ec004c384441c),(51,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x29faa25e000012f7e2de330000907000e700000e281569ec00499508414f800949e7c3466000dc679992b404167e2eff5d800022bc7df7d0000cbb3a1e72dbe17444cc20d000395c14235c0c767911a70d4000ab0b7399b8010bf3dc4c5b0024561ae98f0003ac89f9dd380177b7eccf3c03147e07dd9ce00038eff50c2e005ffbeae52c400a9860ac09a0007f6e39eae10001e58a16388017d85269c5f400002e51b4d980001a77e1667000741acc18c400080d26657640003621e94d70000472f2b913000098a0dc84e0006a53c7fb48003e250e4e5a800000b1c7a77)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part12_8 : Good [0,13,1,0,0,2] (slice [0,13,1,0,0,2] 8 2) := by
  apply of_check _ _ _ 105 [(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x1004ea1e000599b7808c85dbd9d2694e0045553ad54801bf926dfa24df4f2a5d25bd97a675924406bc18760c68009e0b25e4a007fccfe2d100b59a7b7e4615eaf860410b9e14e69d0d212bd77136f78012ed62051004eeba9b99c936f4b15f698050fdc5c5f681511df5590e03a242aa0a7814735ab46520e68f7e9b70000c0aae44db0063a782fc6c0051879b75b002900dac46c0038c851533002e85129a6c04b12e05c532828819775880038286b33b001d531c8dec002aec7da3b001414e95b480010ceced02),(52,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x82b3dbbe000c2c3bc421e0006aa423d47e000080096942e0101436f27cc5013ec5bcac81e000126e74dfb10001316b7c6eb000e6bda6a337025bd8a20cfbe8324c02c05f64000522fb9168800234ae6620930016aceb71183000272aad1b75001e340b3b9f200d3bd2bf1b09002a83f26513c00009442cc871001615452a4c900140169a7b54002795d2bfbe9000cc704b8fd700044092f132e0000db545b4be0002b02b08127003d3344e35010004f2e32dc13000442896be2d000d45da3b2530000113d4e66a000a24f04130f0000f3d5b3202000059b1d26a6000100caca6d3)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part12_10 : Good [0,13,1,0,0,2] (slice [0,13,1,0,0,2] 10 2) := by
  apply of_check _ _ _ 105 [(50,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x3b0d5772a47d100117ee9a2ea40039a69da59f002f5fcaffcb0063c611c8f37006e62108948000031f5c0e2600031777ae5bc000fb466e0570303f912ffb800030ae7ab76d002f36d46e38c009378cbf7460007072afcabc018685a730fa000f0e6448104007f3b5e98a70003b1642217000093ea2539d00904a31d0b100201217284bd00d7404e2528800049558c32a0000dde441cdc00050df7beee0000a3aebe93c00062191b1660004b97b02cdc0050cf1dc45701d043845ba9800023c0641fb0001efb4590940002e455441f0000a14d6252800001ab8a816),(45,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0xe18bf2d9f81469e0e2cb011004a3aae6fd9077052d600a76bf5d10806f8dbef1dcd3bc7c9a8b2161ca9847cc03e4f7f7088005321aa2938227a0c376c89f7fb10a9f512a639b17fb06695546dd60017bf3b00380561c7a044804383bced1e84e983d60a3800f719ff8b80d9143dcc783f3020fb9a082800cab84d0177e65f9dbb07c8b2d52410014949fbfcc01d3da1dbf6001618d273b003658b163d803fd51621ec002be9f18e6751d117c773009ffb1bd3d800ad49db5ec1e1c950dc36000344b68c8)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part12_12 : Good [0,13,1,0,0,2] (slice [0,13,1,0,0,2] 12 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part12_14 : Good [0,13,1,0,0,2] (slice [0,13,1,0,0,2] 14 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part12_16 : Good [0,13,1,0,0,2] (slice [0,13,1,0,0,2] 16 2) := by
  apply of_check _ _ _ 105 [(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0),(0,0x124924924924924924924a24924a4892494925492524adb49292b6db69295b6db6da55b6db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part12_18 : Good [0,13,1,0,0,2] (slice [0,13,1,0,0,2] 18 2) := by
  apply of_check _ _ _ 105 [(47,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x40566d54800c3734a0080004bae263040029bc1f353c03d4f00636d801fcaffe122001b5dbf9f22002a29c5160406f4dde5a2900622d137acb02200a876c66013fb0400f680a73d0a3fbe019d18c8aac35aac027575920006d9e34c0c05bfe1fcef6803a4eef1b8c0010dd03339e00542ed86bdc10675d37d35820fbe81e2f00017e3bf0ddb005358490cf60017397690ec00060f1d99d80005193f59b000bbadcdef6001e0cd4016c00029f31e2d8000540a6ffb0443f88ee576001584e11c6c000e30a83dd800073c09898),(45,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x10b6222580172f45cdfc006e6abc31a00996a5d700b0c62bd44c000f4b5084bd20167882ee7600718c8422fd40117369448200861bc8f808f002fd0150040756e0f505f41e8bb14810738db7dfa0067851b596014bd1948bc873cfa433f2c155a3c0c4b800d4da097d502dbb9174880a7bf03f795401f4d636e5400116b4813e0637e95fe79001a584e93e000081cebe240001631328a00ab0409f5f00fa8cbec7a8007d391cfe2001f903781f00186bb420b802dfb51edf800328dcc16600007a2141f)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part12_20 : Good [0,13,1,0,0,2] (slice [0,13,1,0,0,2] 20 2) := by
  apply of_check _ _ _ 105 [(45,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x10d71a3a100210dc1cc8c1581dd0f08000c6bbf6ec56d0b4f8a5018254826bc8f00153b55f3421e5b9d32185004983140d182b4d0a19620048d3781e9cb114ba7db0327fb1873e4e002be751299817403401d0617234006eb9011abe86f0c803b4312a54001d1830926a00f68219ae9241989d1d308cd4bc98122400f49d447db0061b081a4d80227ca406ec0018157a2b60035570bdbb00644567c9d80249f36766c00047b7dd7600067d4679b027fc5b7d9d8037b15982ec0184bc700f60022dea21d8),(50,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x37e2b6ac26e6a00472dea7edd4007c757fd64c00042ff25754800a99172bac30006a683153a40013a49425320000e13d854b80008eee23fa900057a9f85c3c0883e0ce5fea02f7aa353874827a7a51232550000b6662bbe00149ebaba7570002efd89e95c009c4ee3b313000356df406780012561f439c00c86d3d46cc8027c83c484b200c380dbcfad400025db69a2b0000c969ef59c00b26d7fa3bb00001dee75f5801f32256f4bf0000ea994166c0003c91157fa00012b3695a7c002be5d81feb0000a7ba9a16800064627183100032a0923cd800001e4f334b)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part12_22 : Good [0,13,1,0,0,2] (slice [0,13,1,0,0,2] 22 2) := by
  apply of_check _ _ _ 105 [(49,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x36b08bc70400202d63a668000c7d213302046d609adc3d0014fb513525018c05e95845200f11af33a7900029bad00b38020d3fe9d1c4006014ef478e006fa42c09780011e822b3a7016fc7a968cb0001bc11f6b1d9e0599d1d3b00005c197db88803f54a3b1d980139cc9e68840007e68a1e76000b8fcfb0e30082a1e1fa2bc017ff90899d200053cc58ec30027df5ef8d7800074bf934b80000b72b7c760003ef470901003ce806c79d00120165465d40000b237420c000265b6711e00015c3c4bfb80023e0ccf108000529f0e29c0000074ff1b3),(46,0x124924924924924924924a24924a489249492409252480009292000001290000000050000000000,0x509e177c40018f5545cb0008946643547cb057f10e6bb4f6356e804062171a757a004a63cf675608aa78bb73384e520e5d3540023578d6368116b145636003d7490cdb928515e451158007678a2cdd800fe657c3ac0b0a766aeca02644323c2f6099494e435f000b15ea12dc00b1f4daa11051e66b7bd1e082e6623a70800c10520abb00452fd1a3ec042159a34bb00053abd0eec00b38644d1b0013eefeacec0b7a146469b00014e482c6c0034fac935b0086110e896c0b1822fb8db00175008d26c000e38f0430)]
  decide +kernel

theorem group12: Good [0,13,1,0,0,2] (triples [0,13,1,0,0,2]) := by
  apply all_of_chunk _ 24 (by rw [triples_length];decide +kernel)
  exact (join_chunks [0,13,1,0,0,2] 0 12 12 (join_chunks [0,13,1,0,0,2] 0 6 6 (join_chunks [0,13,1,0,0,2] 0 2 4 part12_0 (join_chunks [0,13,1,0,0,2] 2 2 2 part12_2 part12_4)) (join_chunks [0,13,1,0,0,2] 6 2 4 part12_6 (join_chunks [0,13,1,0,0,2] 8 2 2 part12_8 part12_10))) (join_chunks [0,13,1,0,0,2] 12 6 6 (join_chunks [0,13,1,0,0,2] 12 2 4 part12_12 (join_chunks [0,13,1,0,0,2] 14 2 2 part12_14 part12_16)) (join_chunks [0,13,1,0,0,2] 18 2 4 part12_18 (join_chunks [0,13,1,0,0,2] 20 2 2 part12_20 part12_22))))
end N54OrbitAudit
open Finset

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  have checked : ∀cs∈([[1,12,0,0,0,3],[0,13,0,0,0,3],[0,13,0,0,1,2],[0,13,0,1,0,2],[0,13,0,1,1,1],[0,13,1,0,0,2]]:List (List ℕ)),N54OrbitAudit.Good cs (Toroidal54FineAudit.triples cs) := by
    intro cs hit
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group3
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group4
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group6
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group9
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group10
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group12
    exact (List.not_mem_nil hit).elim
  have closed : ∀u:Toroidal54Orbit.U,([[1,12,0,0,0,3],[0,13,0,0,0,3],[0,13,0,0,1,2],[0,13,0,1,0,2],[0,13,0,1,1,1],[0,13,1,0,0,2]]:List (List ℕ)).all (fun cs=> decide (Toroidal54Orbit.twist u cs∈([[1,12,0,0,0,3],[0,13,0,0,0,3],[0,13,0,0,1,2],[0,13,0,1,0,2],[0,13,0,1,1,1],[0,13,1,0,0,2]]:List (List ℕ))))=true := by decide +kernel
  intro h listed
  change List.ofFn (Toroidal54Class.fold3 h)∈([[1,12,0,0,0,3],[0,13,0,0,0,3],[0,13,0,0,1,2],[0,13,0,1,0,2],[0,13,0,1,1,1],[0,13,1,0,0,2]]:List (List ℕ)) at listed
  apply (N54Numeric.accept_iff h).mpr
  exact N54OrbitAudit.all_rows _ closed checked h listed
