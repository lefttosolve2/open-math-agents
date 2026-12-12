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
theorem part13_0 : Good [11,0,0,0,0,4] (slice [11,0,0,0,0,4] 0 15) := by
  apply of_check _ _ _ 12 [(75,0x0,0x3bb0d360379c72a833daff67d119c786a69bd88e83fd8b9a1dd0001623152c7c584eca00000a9a77b018a687c0002dc1e0eab84466380000008708bd1da7a30000000161c44e22f9a000000024ba874ce7540000000084a9452de68000000034dda2be8250000000005a42adef89),(74,0x0,0x3302510149a69a2b772ae7e42ce1a3811ce00155c9d4f81a5b41ac00082c487f89b02ae700000f1874810e58b2c0000020cc12068f1c7000000dcead3f03d99c00000303c3bf0be9e700000004304d896ef2c0000000301fc980e07000000001dbb4006b580000000006f407863a),(65,0x0,0xc0fca9c43c52489a3a8e41c07737d3e6f21f4e72974d1d436047d1ebfd7c5ce1a0000063e6ed9f96d0048f81f6f375a64c004968df5b6bf2e400001b6d49252f130000002589e561cd0000011e97dd5e94c0000011f76651276000005fa9e5e70e1),(76,0x0,0x237017b2376ed7edf9d49db0258922f47000075a28dc96badf97000002686c8cf4a4c86000004010f0281f2cda0000dba8219647b3bda00000430c9fccf5e77a00000000af8bbfe2e8b00000000f731ad51e3b000000001b1784d60d70000000027faf57ee6f00000000000e4c98b18),(0,0x492492492,0x0),(0,0x249249249,0x0),(64,0x0,0xb23ee2f68ca75bcb4cc51ec213f4a64c0d702d0ab14707fd00d53f1bd513ff3500010bd2a50646d20001cb10dde0076a000c5dc1eb944b260000045fccb87ef5000000215b899535000000f136fb04d40000006e1f5d5b4a00000002aaa75afa),(0,0x492492492,0x0),(0,0x492492492,0x0),(0,0x249249249,0x0),(0,0x249249249,0x0),(0,0x249249249,0x0),(0,0x249249249,0x0),(0,0x249249249,0x0),(0,0x249249249,0x0)]
  decide +kernel

theorem group13: Good [11,0,0,0,0,4] (triples [11,0,0,0,0,4]) := by
  apply all_of_chunk _ 15 (by rw [triples_length];decide +kernel)
  exact part13_0

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part14_0 : Good [10,1,0,0,0,4] (slice [10,1,0,0,0,4] 0 7) := by
  apply of_check _ _ _ 33 [(75,0x140a05028140a05028140a050,0x16051b6425128f7a9d5832a6d7084012a09df9802a4efe71e7aead873005f9bd9dc8bc09ede60008684617119bb89cc0017d4fbd5ca82c5398000028e496f4c54bb3000007b9c0d04d90de6000000136610f732acc0000004e7c666274598000000025b581fa3e6),(68,0x140a05028140a05028140a050,0x86ea9a5c75b55bb766ff291a0a11dd13180506608033ed884a60e85a1269e407d169000015db780eb0432006263ae69da6cb3d001f0c1424720f5a100000458213f6fdf600000f8b7f74ac17c000000bba989fbfae0000003809b23ecbb),(74,0x140a05028140a05028140a050,0x2d2df1869e082129155440a2890d7a57201fefea603a8a4bbb560057827e7acdb47e398000611e90e1c2cb6630002eabaf9f65a50fb8000005933bc8c82343000000fe61148dc5b380000008a9b0cfdc7b600000025c954ea12ae400000001039b1e3dfb),(73,0x140a05028140a05028140a050,0x1ab247b842abcd899a8b3d4195a7cba59bdc048d41fa00195fa922001e02ec2e534883818003bf07deb1f848e0c00786a68dff3f58502000009920ad94e9c7a000000207952a8e4e980000001f53e212e9d80000016fe1cae5f5d0000000024c8c461d5a),(74,0x140a05028140a05028140a050,0x1733d42646a513688ee36089540aae763d8cc46975a0c1da31d53f3000004276a180949fcc000dd8b751b31d223300002348bdbba0737cc0002a2843119bf91b30000091106ac4a538cc0000001d82bb5670b300000064e49560e49cc0000000494d515f8fa),(73,0x140a05028140a05028140a050,0x121b3ae73d0c71b69f9cfea637d1be94656a211ea9654258c4205400014f9cec89304b57000003ef78d9807ea580001e600949bab84b0000000d35903758f46000000ddb12743f4bf0000000235811aacb580000012b4f8944c1dc000000024c92465367),(75,0x140a05028140a05028140a050,0x1fcd396764d7bdbd9a482248897590f166140001091d912e11cbd3c00093bc5b153356bac2000426bfa3bec765f6400005e7d4d56223150800003e45880dd40b4f0000004c2d42efe9b40000000063e0cee97c5c00000003db9d513bb600000000011a061e8b0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part14_7 : Good [10,1,0,0,0,4] (slice [10,1,0,0,0,4] 7 7) := by
  apply of_check _ _ _ 33 [(65,0x140a05028140a05028140a050,0x7c5d4f39c8b8b22b4bb3a02bbad0ec2d6c932b8b8964a5020c83ba07a72671f2e80056031460aa4ba00037ca05912ec432006705ee02dc578400041b2bdb854e6e800015d7c06e67564000055ba838e5112000000d3819fa761),(70,0x140a05028140a05028140a050,0x12b1412c5b9f8ac82ab9b39770a7e409d9180374e45008d2c2f3213944e67438e53c93800252f21902ce0618000756de7f356f10c8000745d1ae0a729a200001ce13d5a846fa4000000475124fa762000006db0327bb1b78000000147b5e21fdb),(77,0x140a05028140a05028140a050,0x3d155f124f248e0a4e59040487627212aaec600009d296df5280c65e00175d560ec97cfb14e80000e2489d0ef0db53000019de90926f6caa6e000001ed126e100e24100000002ff7357f00ed8000000234417ec486fc00000010611dc10628a0000000031c236df8da),(66,0x140a05028140a05028140a050,0x6980a2538a3a8546e9c5d3585d17c70bc4be333101456e5861039954008dbf2b4800bf21fde2fc50d0000443d426c100e28002079b9c88387d60000375c32f1dfe5800001091f1e07c17000000310bce07cec000000e88f9f673d),(77,0x140a05028140a05028140a050,0xc6d687e84bca5f36a0011ad23d7c6d81c0cc009d1849789397e8da2000058386b129089fe8000000174accb08c88a4000047be2447144cc4600000021f6b75b6bdba000000157f9a4c0d1fe800000011f3afebec2580000000228c99b0ce7a000000002fe92e0b093),(77,0x140a05028140a05028140a050,0x607e85a1511c1a6856e808560311b3ee606231e0001cb37921fc1d9714001c1fca88345e699b1000051e319e88cc3e6ec0000031c92258fa7996000008a9e8ceba0add60000000040e37f2702f80000000237d1aa511bc0000000841c12dcb6ee0000000019329b7eefa),(70,0x140a05028140a05028140a050,0x34fe7b2a2ee2556568aefea140ee7e71e7c1b788d5aed11bcbdf000733a0b54b16963c0000b6ddd379acf1b00003c42c1de19977c0001771a7a8fcb6b20000009d60cf54276c000000c0064385ab40000035e4ed7ce031c000000344d3ed86ba)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part14_14 : Good [10,1,0,0,0,4] (slice [10,1,0,0,0,4] 14 1) := by
  apply of_check _ _ _ 33 [(73,0x140a05028140a05028140a050,0x25fa22134c51970a2a78364696c78beaf2e60ead5256d03d498ff30025a0ebf1a763847980005f9f043e6ce05cc0037103aa9476eb0e60001fc5d71b13c78f3000000e39091d860198000002cbd66e52d3cc000001b36e7bd64b66000000045deb7eefbe)]
  decide +kernel

theorem group14: Good [10,1,0,0,0,4] (triples [10,1,0,0,0,4]) := by
  apply all_of_chunk _ 15 (by rw [triples_length];decide +kernel)
  exact (join_chunks [10,1,0,0,0,4] 0 7 8 part14_0 (join_chunks [10,1,0,0,0,4] 7 7 1 part14_7 part14_14))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part18_0 : Good [0,11,0,0,0,4] (slice [0,11,0,0,0,4] 0 3) := by
  apply of_check _ _ _ 78 [(54,0x924924924924924a24925244925248024a480001290000001400000000,0x199bb14f6bcc180faf38ca1730065adba6c56cc0c2faec0bb2730c244dc72001cc093b12b29b4f35888e0c2ba2acc111066b22f27300612b4d3185cc1a1286c420a7387bfc5a6d543cd2c38d5a8f6af344c0afc5526ccc0071027ad32330433d5cb3f24cc069e45c32180a0fcfc7429b0de80001d8fb5ba4e0104bdb73cdd880001c15302bde003bf5c126b45800173cce2c21e00029f6be687680053a5397571a000456a9a07e4800023d683a369),(55,0x924924924924924a24925244925248024a480001290000001400000000,0x6f86c617ed29001db105e5043600b26506039cfc000248da44d8d8000c4e1b51abf0052f8542564f80069e2b5e5dbf90a7af601ac33d00250bde15fffb0010035ffd925a00850264f9aafc00026c5a2d0fb003a94e03b80d9000a846a94060700bedd166277e4000b274f7b0aec3323eab3a0f1b000083a0d5564a00028d89ffb04e0000efdb170ee8002eb607af27580009628089bbb000027adb31714000047d96de21c000889410f659000028e481d123),(53,0x924924924924924a24925244925248024a480001290000001400000000,0x865294df5e001902032622c00d3f24042cfc00003aa4541bcc00057f57c102402b4eaaf10ef70515752e6e0e395e91b849c3d38092125f67609e000eee288aeef0292df1f6be1c800a1298d32a080c0d8fd967c93c467f9724f4bb045fd8674bba798aee9f1286e6827d17e4710e2600008fbf252120003b1ca8ec8d002a0084eee16c0383b44b8a1a40405715910612051f2d97d18c980027777b982ec001b619c4f1260000caa044d7d)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part18_3 : Good [0,11,0,0,0,4] (slice [0,11,0,0,0,4] 3 3) := by
  apply of_check _ _ _ 78 [(51,0x924924924924924a24925244925248024a480001290000001400000000,0x16fcb8bdd090504beaf907139129eb5e4cbb8000eb27c5ca680017bdf14b6f04881287d490e01e83ec5d5ee84880002ea4bb0038f077dc121803615c7647670c9fca961a049424dd5858574833a7aac5065d80a246173d18802ce0677863c604c45cfcbb7980cc91791fa9d8002f0ab8729a025ce6d94aacc004c9c1a4b83c0020c408b8cb8000a4e18fc3a00849cbd9f62e0262399cad06800654f22f52b00011da7dfa00),(55,0x924924924924924a24925244925248024a480001290000001400000000,0x5fa313832b9980024169d374b31ba8c3adc6fa6600166ff63680cc01a58f679ea398005769964a67301e59345372be6003aff946cf1cc0af07fc428b79ca58150dfe15f301081b9954cae60020ae6e81bccc081670c244899800da701196df301219fa2b124e600035b424cd09800235b953b54f0062c3e9d10d220004729544194c0008bd4f9cff98000e0146fc2250001d1342f74d2001746b50aa07c000b017a743148001bf759e68690001034737c539),(51,0x924924924924924a24925244925248024a480001290000001400000000,0x1b70ca852d8695c6409af4ec90cd8329810611e1796e55979c9b63a731669087aff2e5e34c0a935fbde4ffcb278ac78f6cbc690ef14d40d58041549d8e12300261906d4e7400e897f45ae14402b27b9a1b14b5c8147257a2007c88b9c66f400f1d9a89001c0b13d876f663801641256a1270001145ac3fec0000708d788e800608123861580061d1021e3e0000ca87916e4004bd76a8ac9c00d45e833d4380010c22f5e3a)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part18_6 : Good [0,11,0,0,0,4] (slice [0,11,0,0,0,4] 6 3) := by
  apply of_check _ _ _ 78 [(54,0x924924924924924a24925244925248024a480001290000001400000000,0x4aa537374e40116477b32e3800113b2f59ef44001236666898100086476eb65f402e535bb6eca30f5fc5fda02dcc00059de980481214caec7fe9d840003416866485011c7b54ee382400156fcebad1100e7689256e1100102c152aed1b011bbbeb5558b4001d2f74b828200868f45de9014000158fb864ce03303dd3078e280009d246b36460056e892848b4a0889eb523b11c00000814597cc8016a35f651e4e000525720f4fe800024644130e1),(50,0x924924924924924a24925244925248024a480001290000001400000000,0x3a3cad0f404859120fd9700b480c6f490cc0816571de1d5005a8f50ac2d7ac401442ffe400d16d1e259140426271ca0db007eff4e2441c031d085e4be10393deff52a7c0117ef3f653d00afc95fc182401f4761deacf16c7fa795628006a079c0208a0060676f022ac031f0750ec195120c25fb18640000fa1e69d90000bd6a6030c0805ffabf7b100012bcb00f1000eda592d2a9004a8eded6b6400003b1d7ec3),(52,0x924924924924924a24925244925248024a480001290000001400000000,0x15342d7ffeea83b2dbcf61200898eea68098004fa9ba4f1842001aaa24f06605f6d22c03ba0002195511dc0d2007608fbdd64b06235ba3faad6005fe4cae2d23078123ff13243006e37ba82cab006c0d4d134f80036f52df42b209afeb1bf235d001385b82be270003d446edc870000ba87fdb2700d6d111c9fb600e2bbc9bdb47000b573673b8b00068ccf81fc700075d3fd5d9e0103f1f34bbcb0355ce42f47bb0006d15902494)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part18_9 : Good [0,11,0,0,0,4] (slice [0,11,0,0,0,4] 9 3) := by
  apply of_check _ _ _ 78 [(51,0x924924924924924a24925244925248024a480001290000001400000000,0x44eeb27eabb051614139c07a00c300491ba9400c0cca0ec30c005441adc922051e8adfa021a8da35bdc4ec5600be07ce5057c02a2b55e4b85003c0b9ba7a2e0579d700a078a00e69e634194c00bb1078b91c8035a0ddee74f0e1c3019cd0a60037044627a4c006ba99fedc9800b4dc73571a000ca59044e340018bbffba7680053722be3b908d334541f1530001dbb5cc1e400716dff6c3ec006279c5a6590000d46d7f89d),(50,0x924924924924924a24925244925248024a480001290000001400000000,0x29a3c27d1eb3e2cb52e41f01f632810dbfc001f3635a3bb3c83ae2e2ea3c166f46caf634b4bff514bbb59ca997c73a3c71f903d99ff9ac009f5a7bb1b90d5ff2bf3295c508e143facb7005d5328badc406ab4fb292ef168ca4556a2b801a12fccbb20004e61c1d88140050baaaaf6701bc9a4e7d58c1497112399c5001de89c79874005267a168ca032410f6c1720049ce4098cfa05669f15a8a30000a4e7663a7),(48,0x924924924924924a24925244925248024a480001290000001400000000,0x168e273fda374bf6afd3700c74340a535f02756353457b02d4a952f5fd348a83f0ce484f27ded9c3d385adc5b1a4774779aea3f4cdc8964de8bf364dbbda3f49c402675790b4933bc0ae4d3ebe3119d4dc05a7af0e50c22e9f01d4495e7532001091b4a6bb0c06ad19c2bb000f663d8d520493af7a447b01445048161a000648e45c52010dfebe1b1a026427036e5a010febb0e0720002594ee26c)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part18_12 : Good [0,11,0,0,0,4] (slice [0,11,0,0,0,4] 12 3) := by
  apply of_check _ _ _ 78 [(53,0x924924924924924a24925244925248024a480001290000001400000000,0xda0803e0abcf0068193611de6b0055311072cd5001f8d5d6ac83804d80506f738e044c1359c3713015ff7d3f642d801c81bea45c1f5dd7bc9343fd0762452fc1bfee04bdcb8d6143d0011924265fc7c079471de9c1f6d3579ddec94bb09cd6b17230b980043db5c1ab4c01fe9b368b3a60001a262ff506000008a6b159f8005a7f4afc71c00020d3f81d0c000c5f0a9a93a00df9343f223d003134fbdeb77c006660b87164c00048b90adcbd),(55,0x924924924924924a24925244925248024a480001290000001400000000,0x11cb1f835c12aae1ba89e846009fa8df39ee4e042e34ade58af0021eac473e66580427476cf14e200ab9462ec682e0004c434ddedec04ca0d7a94bb87fc5534f42482700bf6069b53e4e000750dc206a9c050cbf0970c67003ae5b4b1c23300f6a0b23c2b560000175438e3bc0000ce519100d0044f64612bb5b00015ad82b01340003e0471530e800109843ff86d000014d8e6cf9a0002cd48124fcc00296edaaf1c0c000482db3eb358000613b0de6a7),(54,0x924924924924924a24925244925248024a480001290000001400000000,0x355cf9fcbcc00a4c55adfaf30487c799acdbcc002d14f054eb300eeda68da4dcc00aaf1a75d4f3100fb0ae3225cf252d4e77c56732bfde389935dccef429eaacc1b303ba9acc9122cc071302e16ad330531e7272952cc5131b82f932f307a953572798cc0022dc00f5c16000f45e22e46c800009127fdf120004180020e7c80037da5c3a356000e64314ce11800190bb6fb3ee00bfda77eb0598044b6a8865bb20010d2b343044800044e79213d9)]
  decide +kernel

theorem group18: Good [0,11,0,0,0,4] (triples [0,11,0,0,0,4]) := by
  apply all_of_chunk _ 15 (by rw [triples_length];decide +kernel)
  exact (join_chunks [0,11,0,0,0,4] 0 6 9 (join_chunks [0,11,0,0,0,4] 0 3 3 part18_0 part18_3) (join_chunks [0,11,0,0,0,4] 6 3 6 part18_6 (join_chunks [0,11,0,0,0,4] 9 3 3 part18_9 part18_12)))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part19_0 : Good [0,11,0,0,1,3] (slice [0,11,0,0,1,3] 0 3) := by
  apply of_check _ _ _ 78 [(58,0x924924924924924a24925244925248024a480001290000001400000000,0x17a609d6c0800014f47850aae0017d62941b0eb80004b5a482e8df000dd44e726ce58004a6bbcf4a5240010a976b71d4a80000cfb2d91d0202b63139d44611800159cfd8295869ff00e6055b4dc81aa6cd7503f60600234c7ea9c48980008e2bdbebac2000140ffdd3b40c00021724e4a1ca0000a167b1b2a6800002965de5ec70000017cc0d852c0000537a7b221a00003dc9510838800129acf32359200003ef6ab9f46c0023c5cd7265a2000a4e35f828a48000389b26d2896),(54,0x924924924924924a24925244925248024a480001290000001400000000,0x226889428cf400112ed8ddbd900bb039e34a01e0472cbe42a55400028297a8d8ec023d2b62ae58109db1f9b3a482c04d7f63cefee901537a87c9daa4058dcd43e88ad00c416b2f1942402791993930b40008b93f346e351abd34235ec850036b10b89bb1c01bc217e479fa00010127344720005ac1a2012f5000002672a6914004e0d0585d290000c7377aa4d4000508dbf8660000154d7087cc400013e05270f1009d62cac25af0003d3508474b2),(52,0x924924924924924a24925244925248024a480001290000001400000000,0x7097c0e17036398170699b04561c758cf4c0021f6f2be8e1002d09976fac801e553ee4b560002049da2002b05584d5b1c1f702857f2a41921000d36d7c1eed00ac368d3d68500016aef37e3cd531b387c8c2c0628da64c2f21023f7fa11923d01020d1bd653c000416b640ef30001410446f840062bf4138e9b006e4cd5b1191000a3c46c361200006b8a1ec4300038f5ef36440009ac8f78ecc02709175bbb9b00000cf2542f3)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part19_3 : Good [0,11,0,0,1,3] (slice [0,11,0,0,1,3] 3 3) := by
  apply of_check _ _ _ 78 [(51,0x924924924924924a24925244925248024a480001290000001400000000,0xba5790adc064d4f5e449d200d5928609dc401186d8e327580d310381b3290175038b94b9a010cda108ed55163a6971e3a883031710135440267ef4e41b6a00233c27571cc243d0235ac8e00219d6e5bec501937a12fdec6066c63f49e0bc00cf0c67fbaec00a2fffb13cb00054476033bb000074c295ac4083f59edf3d1c00d080af5613800218336af9a001569a4bd2ce07ae54be93a2800153f52be238000871588990),(54,0x924924924924924a24925244925248024a480001290000001400000000,0x42960bae5a20000c5d216db7b00bede67a1a71400181ec4106a9006e27fa5b96a400af5f8732bfb0bc4b812044eac00380c2df001308c20f358f40100030053302c3b0002831b929d8c001a5e30a686400072781c8f6e404254f09a9b7680de92c181e0000008334dbc34100056a304c4d24007e6c22d0eb1000ec8d60f41640002e00cee231000040f338f5a8000096a64fb4400015ba42693f000dd59a20628600038ea03e9e4800010b8ece073),(51,0x924924924924924a24925244925248024a480001290000001400000000,0x29039680d48104645c029298c027522c62e202419dd6116e0000260cfc82a02246d1db0a8335eeb7b83862c0063c50f3f97ca1a6c0b1046000056081701e3012babe105d5800318d0e2bddc0f770ca4b3442754a2d0efa5f01b6262851af2bb78e99cabbac004bcc6c0c110008bed0176530081698d411820019e4e917d10002fe499cd2900080c7ed246e000a46043572200b5bb183f3dc08415e77c81680002440fe9ab)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part19_6 : Good [0,11,0,0,1,3] (slice [0,11,0,0,1,3] 6 3) := by
  apply of_check _ _ _ 78 [(56,0x924924924924924a24925244925248024a480001290000001400000000,0x8cbd866cb000c020de176a800101c8c967bd700129fd7d8f17b8c85bdf6271fb40002eec92cc43500a326208c91090004659f7c7b0b0041de0d60ec4f061c1d0c52a379001ec8579ada5d000332b5cafb1100324ebc568db900058db6940b9b00391617a43b010000e70cb24b380000933fa960da0000162ac7543d00089fa2f7d27500002ea473283500000c2084543600038b65dab1a5000002b1bc79a6000116b920b8e900005bfba409400000211b2ead9a),(52,0x924924924924924a24925244925248024a480001290000001400000000,0x75ae9858565a80011c24e58f6800149077bc9590024928abd19400051ecccd55c04045664b1b900056067a8906baef763ef910e90516a730b2dd1000669a63519c0010873b4e461004dfdff9415c1fdb031fb36910070548ad2f8403746d18f6641021497dc5be2d000e83db017bb00dabeeaf49db00010d441357b0003a5ef57905220cce76a88a30006a6f70ff1d0004760392a62001a785eff13d0133c05894d05000030ef047a3),(51,0x924924924924924a24925244925248024a480001290000001400000000,0xa3f516a67d4032a35b08dd2c04fd55fe77a92164fea27b406400871903b9e8830391a0b126d0680e92c438be00e753e6bc2e414eb02e5ba10804a836aa6f810c319e84cca7005f4626cafe8027d5e8dd5daf84950d8bc6069937a581974a1205db5b5bd0db0006d7086ce008002afe441b9e4c51a34fe434200030c1e3e0c400213e8d221d8003e16a22cf3001d14768773e03f4f84cdb35000f4ad2667128001cc0cd1d25)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part19_9 : Good [0,11,0,0,1,3] (slice [0,11,0,0,1,3] 9 3) := by
  apply of_check _ _ _ 78 [(52,0x924924924924924a24925244925248024a480001290000001400000000,0x6078a9059360024f60fd28c20ede8a964f6eb0748cdd1bf59a0023306e73b3c0622040f322fd042b717e8305200b1ac01c1af6f3c66daedabec000ffbf2b572b0f2b46a57b54e005a9167885c8002b83aec926200675b6d9e67a0a73fda0ff9ed002be6e0fd2eb016331b41e79a438c32388c5da00072721da34600f76da694ab6001cd4e8feebb00007108938fa00080b9fb9fb20006d2b164f6b001d60f6d2dfa0005d7891a344),(60,0x924924924924924a24925244925248024a480001290000001400000000,0x106f3cd9c520003de8c8f78f06000095dee3f3f3000003d46a3459e801b3ff25eda83810002868cc1853ee0004585dedb3dd600083e7d3e7cf9400003daa905a1f2000998b67e0e0960002b01ffd45cd200058de25af9e3a0007e85c5bcca4900007b38232ab420000004b40fb31e000b911bef0b48b0001476ba96474ab21e346c9229b07000008d8bae7f5b0001fb1fab28f2b000007d4849224e0000018fc7b0d470000083f854f16200001e4c616f1b2000005c03a3a2e2000002a36bb38d1),(52,0x924924924924924a24925244925248024a480001290000001400000000,0x2389934d1983041fd9230aa9b4b6ec1a901f6901de9ebf61567002b2416bf74302dede72aaddf017f4e3c2d6a9004d12e19d87f050a8b037e19e94817003536fc040a3199b9343003cc9043ebb1002a0ab505f0100171048e946305b5a9d534d9f0272e076c73da0959c1afe94cd014c2bbb34c02145361a8c7e7a00000fa1e4c750003aeb26bc000000f6db325da0061531739242000f575d2fc22002314958a23c0187b6b479451)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part19_12 : Good [0,11,0,0,1,3] (slice [0,11,0,0,1,3] 12 3) := by
  apply of_check _ _ _ 78 [(51,0x924924924924924a24925244925248024a480001290000001400000000,0x1053001d98798000b7febc24d04fd55fec39ce030b37bb85e04b17c739f81ce83fa564007b00047dee9e6350a13505cdc05927d020d45cef92001b5088ff27910eba83769e320088b167fd1a413eaf3c6063a0a9464eea89cc0afe1ef75dc880244348b3330c00eb7d604d8c804dd174f0a430145cb16e97680029fbbe23ba80049675020dc800540dca65850000de04f94d60014f4aa688d40066e86684948000424fb01ba),(57,0x924924924924924a24925244925248024a480001290000001400000000,0x3e08ad941668d4c00a75ab90d10d0002cc40299169300021b1037b1888000c60c1b14df8078e64660897c600b32ebdaa9d7b0010e954d3b4ff81ccc91925ac1fc0003f808370974003bb5ddee46df00004ca7a4fe9d80017b5e858e6f40071465c94b73a001d97744a8de90000143a3b1854800034c17d82bdc0001a7a45ad7ae000da684294d47000010ae70363c800ef5e22acb8ec0000323959c45b00004dfc9a800f0002b8d6dfe52c800a73e100e1ec400000d1e18bf68),(51,0x924924924924924a24925244925248024a480001290000001400000000,0x2061b7628fc9705af6d07928a101e09a20df02a051a3cf4f134400f082a96c8383b6ad438833f015a3dbab29e21418b11e9800406d0c3fc7dd980229d6e5114a0538e625634ee2b1e06a17d7a4185ce6d5a6d2829773f16317c100b57e9a97120059eeb622e1469635a61a1868009cb15fdb1a00099a00f41a00001af3665eb0005b308b132c0001ad6f43f8d000e16eb97ff40020f057957e800893cd0141a800c5e8d03d39)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part19_15 : Good [0,11,0,0,1,3] (slice [0,11,0,0,1,3] 15 3) := by
  apply of_check _ _ _ 78 [(49,0x924924924924924a24925244925248024a480001290000001400000000,0xf365e0d95800368631f73312b8fdc9793d00606bb209abc227526a3a35c2462ac824cced8bed0bb804880a2698d5155c0463be1004280116416c12ba1cc7508a169b00604c435d3903ddd27cd0a220123ef536f22039085da7b8200010918c26b80b10055c3f24001761a17aeb0018b0af372d8137ba0c6701000416a02062e0003181d221c31eecc1e0b9d801d0566e686c0300d6ddcd94001bba532155),(51,0x924924924924924a24925244925248024a480001290000001400000000,0x4bf1810998003d160df00501d0f58eaecc000c5bac21d8800050d68dc40a032d84a7e42e50266caf62914f2654a03a25a92561b60d92b230002d5095750b00a0ae7f5d6cc00bb7e0c9030429a9d2e9c6fe802f72b4d1a44059269463dc52030eaf6155fa40023e9eed53400b3f71de000a0041ececdd01000360bd6226480000d56dffa4800025ac6d74900fd30550d71403eef6918f6880a4493463b480004c771510ea),(52,0x924924924924924a24925244925248024a480001290000001400000000,0x6f7fe01a0d51287f14b1146cf020921474ce85001fe484b5baf00f9cd8b73bd9022b805c814130010f98dd940905028fe4de694000a26976b08d001d592363e99028c00e63f14100410279b72b501d59f704a5f5cbcc8489740c504a390777501d87e4d4cf87fd3002a5aaec77dc000141042af14000081a10459f00ae0ef5da3d100630608ab931000056bea9c1f00cafa5d3bd7d01123eebf01b501c8464ca013700000d2268f3d)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part19_18 : Good [0,11,0,0,1,3] (slice [0,11,0,0,1,3] 18 3) := by
  apply of_check _ _ _ 78 [(53,0x924924924924924a24925244925248024a480001290000001400000000,0x238653bb69e600103d788a5a90013ed21793998009b9a76f56100036630442f7001b387049848501f4654111aaccc723294861db40c80d1c70978001238d691392401f73ec4058c20003b49695eae00b38529b3d06002f8ff53c3ba36e6d9f1956adb800188877ba1780033184cd836a0000d135f5b1a00009668d4cb2004fd0045d47ac00076bd9e376c0cca3411975940000ac98c3845807bda6387ba24047b2e757e5d2000031fefa15d),(53,0x924924924924924a24925244925248024a480001290000001400000000,0x65e319f2740017ba692506600e72af2d404600117727c08ad80000f5441ada40801493d5aca40025cc3f93fad434fa3c2a53628009b750d6fea8002221002520201a66f21fa0bf001bb9cb2b0748003b4f2eb540c009249cc32cb208895a9e3166d0006c203f6efa8002896f13bfc400a25691a995a0047098537f2d80a9a1efe4949c0014d784bcf44000aaaf8d405a00073a9c08fcd00055f59d9e868001a6dce4eb0e00011f9e74f5e),(50,0x924924924924924a24925244925248024a480001290000001400000000,0x138c7296e06851c9f9b99b301647a390eae1800aae3bf887885b1c1d0fa3480c23eb0e2c1811bef443d46000a2e9539ba2408af32721637c0385dbfe305201599357f35e016ad1b2973880e544b8afc83805be4ab9096000a9431572c0800d1e83abb6e003e60cb9089c01515dbdf46702c58596f8aac03b09cbc30cb1b563e6c4f0980009079b54e700041dca9e7d8009d4929155a0101b2c0a479c003d4bc9e40a)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part19_21 : Good [0,11,0,0,1,3] (slice [0,11,0,0,1,3] 21 3) := by
  apply of_check _ _ _ 78 [(50,0x924924924924924a24925244925248024a480001290000001400000000,0x5232ab479e4009e14ecd72c0883a5ded46d39c3d0d5daa4800032a707c2000d8ade1f0bfc0022b9e4ff3d0012f7e722f440ae64a7d5db2803848af5836c4256122d18da0349b0ac10b0c0c0037aca8aa00179fcc359b4002c012dfce2400f02632db2926b3b36b459c80017eb0129350018a7bf73ca8009d3acb2dce003f49847cf9000111e9e69400003cc6342668092af983eb12003552dc8fcd80013161a1302),(51,0x924924924924924a24925244925248024a480001290000001400000000,0x1001b3387abcf73e5e473400020f6683c2080003131e3a71623b2b7acaf1f82e678188310c006fc6a2e32121761fe230484401b5896b3962001ac665c3ef5043272817638a009b7ae5cb69000e6b5ac12d080fd0123bf2980503a54f7e3e0007fbbd4de92c0c17459939b980099e5ee5e9f0000cf7ab5e86003c9eca039cc00095c6331f3000a28fe2487d005e5e4afb5dc01b2bf24f315c003ffd0914d90001cd2e65c12),(55,0x924924924924924a24925244925248024a480001290000001400000000,0x52652edddadf300bca057371512009f1bacce33800015d03a2f69c000d9c9cbdd4dd000d1c530fa2300008ecc9c2c4580016b69a416a080214de4d0b76200075099ffcc6401c3765d9b04840101bed79d979805031ba0ed3e3000d428534a4ce010155648db7700002e7d916626c00969ddb5aefd8000bf692eb967000028fcddac0f548cfe10e1b19c0012b681c4af380024850c8f1a7013d32e3c5cc9c00eda8d133889c0076b32911bd3800003998e2916)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part19_24 : Good [0,11,0,0,1,3] (slice [0,11,0,0,1,3] 24 3) := by
  apply of_check _ _ _ 78 [(48,0x924924924924924a24925244925248024a480001290000001400000000,0xd6a9dd9ab491b48cc7d028364585b8dd43901532db21bd93dafb1c88a795c529ba63d06d713b29a61f401ba7a5406b13ad85462a2710f8bf19e2a6601bc62a9fea53866fffb46b15a5e7a51595c066640422e815b0be85cb0ec00eaf1239384008a3bccbbf5036dff6bcdaa0032525b983a024866f5431a0061fc0bcfe2002dc5436e8c005f5a593f1a0de3b871a58d0167a1a903ba00038ec26eab),(55,0x924924924924924a24925244925248024a480001290000001400000000,0x55085794f818019d8d100fae20035e0f2fdccf200098d8040c1bc0007b3612b96500172b824a58b3002fef1f7c1f3e004de7b4f756dc00188e041b8a580448201bbf49bd38b3709bef1ca00004913952d5801fa1125b56d1000108f5108b3000256899662e94004eb404dcb4ac0003c8356671580001a6f03a45300000ce6b5ca4a0001795c7177ac00038bd7ff97100007adab870e9000ec767a2aef20000892276528000049127cf71d0002101866f37e),(56,0x924924924924924a24925244925248024a480001290000001400000000,0xf06fb2251bb64900036e0aeafff50017da12dc64ee0019e34be3647b000074664bcd05001fe5e4bbff3500248ce36b84640005dabe45fefc0000b397c90e3e00013dbcb90b5600238e90ddddea000261b798e30c006f84703621cd0083305fbc1d69002596223de1fa00012a2d247d3c0001c2029c303a0007041de8fc6400000550af091e00005d4bd167490000da88c22dfa00000422088b8600006a05b1cdb0000297f51c683a00014b1a0065aa000001a30dbfbb)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part19_27 : Good [0,11,0,0,1,3] (slice [0,11,0,0,1,3] 27 3) := by
  apply of_check _ _ _ 78 [(50,0x924924924924924a24925244925248024a480001290000001400000000,0xa231d2445da4420bffff5e28848d17fed3384021337741c29832d39290dec02a5da223db5702066f4381400039b4cd18f49106c5b67a403c00b364e4bc8109aa9b023524c70ecf922e13c0bd5058e23e5c005a9458ff8c1e2200374997000626614bdbe00095389c648c000f2fda28630002483a8a96c002bab770a0b0000bd5126e2c000b3b2eb543010c9c8639eac046df3d18213002b5ece2848c000994d8d30b),(52,0x924924924924924a24925244925248024a480001290000001400000000,0x9b09b04d8900fff1661e529024bbd26b730d0001194a0836b824d3ca0db4c80037efebac4953b075a7363fe5003b5ae81df0903eb4258531b0000fd65fcd1f900187c3fa1665001d393d1f6912043824565f4c011ede1f96adc01c4c490024a100266b84b09c901e1cf9e876a10005a8ad02e8300030dfd41c6b000a57d81c1f20006a6c45e9620000f43a5400300069c626de420018a50c0f25b000f4f81205a300011554de9f2),(48,0x924924924924924a24925244925248024a480001290000001400000000,0x91e59fbe01489c1c1c608642436a801b00052727d6d76b0638c862875e03621b47609e0caad9d5befc449d70e463f04387642082500a6ea99ef2c890be637d31ed52e81893b210070018ea6a8e0a35350bb42ad1337a73924201d1a4c247e70311739c080700545d7c85c700bc9e3307c70029ff9cfcda00ee7aedfbf20f64a7cdea47001f1141c68b7be97be9459b012a0ff389bed7492c600b76)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part19_30 : Good [0,11,0,0,1,3] (slice [0,11,0,0,1,3] 30 3) := by
  apply of_check _ _ _ 78 [(52,0x924924924924924a24925244925248024a480001290000001400000000,0xfaf674f4aca27f00d673731f02a55949789fa8cf940ef23e66001a8ce20d936060896739c0c703cf7c6e231040097d3c52da5e8cc1945c144060283b3cb09bda01dd76abd333a0035e761c8c56007d12303944200c64d5ba56e806dd6875d7fa6033ad19f7183b0037460f53852000c6a019a0270007068c991ea000f84479ac7b11ca8bbf2eee70001ff614d9a217e965dcdcbcb010420bbcb582001b639e5dde700269e7f20054),(50,0x924924924924924a24925244925248024a480001290000001400000000,0xaa4762fb219eebac84baa402968e7f2f5242429f7464cbb0027108862c5c0fe0cf0066500d747ed67221405f56e2087690052089ca8924162e297de5357814bdd12dbcc002044a9dbfe072f239ca66fc0666404080fd118509e4be420018c66558c0a05335660fdee80d6f95429d2a0003a458a4840002e7158cbd4002cf9e6d490400b5454b2b060009ba6dfece80167f09719fe879aeedcffab8000b36e072fb),(51,0x924924924924924a24925244925248024a480001290000001400000000,0x1a8cab2a0468a588b5dd8cdd05e1a835238a979e597329f3d4088f3f857f6e81bca9023b28500263fa24e7060fd8c3c180a301a82501754b2009b0e340ccd5000b7c19ecb1a1a98600f3e9740268555a6eb20034a8efe040400573b651f1220071fa64b876c0520e5152cd5800ba91587873007803364b18c000e6c9fe299c0024beaceae28000aa9c7a004000258a6316d200c4cd687da38003bab7447d60001040a64685)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part19_33 : Good [0,11,0,0,1,3] (slice [0,11,0,0,1,3] 33 3) := by
  apply of_check _ _ _ 78 [(49,0x924924924924924a24925244925248024a480001290000001400000000,0x3b783da65990c9923b1458d0e2691bd625dbd006d6a0245e4c00714cd73006655cc9d3a4781ee8057bf4b902297786a0b28a31f06af76bc249b697f03de30bf663bf92300f305e4333e81a4114aab2680327a7c314b403770199517d01173b248b96c02ff1b8bd34c0c4f3ac168ce00028c491d9d02c94552ae4d801ee4a862dec006e64584d7b005085d74be3800f540b8c29c01ab74d734ec0004db96f544),(54,0x924924924924924a24925244925248024a480001290000001400000000,0xf1696f4de1353801e2911cc5959000233014efbe4001cf7ecdd3e8000582b4fa84ec041f4ecb92eb1004c8cdf379938003b5ae8058540078014d28b57c000c587f52521009ce92441a1e8016bb7e40ea21012a4e381e2ba4049bc6601296502193fd3f888040015d3537155a000053ca32cd3410c41beb8e6c900118c93c2cd6400080f7ddefda00008eb8c87e6000468334301de00313aea40a368005c7e3dbe5310008424d1cbfe400001128405d3),(51,0x924924924924924a24925244925248024a480001290000001400000000,0x39245b350a6982bca096bd60600326f3c8127000056c9196edc00c0b065a19a1f84c2698ea9904af63debef7206f7d79ec4f600569dee1deb200238997334ea0015be59e3e4a0072a31da457efbcde7475e5f8d81ae4286d8507a715d6e7002004e0541a61b8033e5e035b69800074db50c520000312d86a84002c46ff441b80493c7e228c10001056d2c2b00008b5c7d00b2032e817eab4cc007b82b0cca00002bdc3705a0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part19_36 : Good [0,11,0,0,1,3] (slice [0,11,0,0,1,3] 36 3) := by
  apply of_check _ _ _ 78 [(52,0x924924924924924a24925244925248024a480001290000001400000000,0xb75e4012670014802317bf00037d4497f61400228936e035100210f67774a801d919d0e835c004555d00c2bf05c40849c1df900164fda797289e23afa99486303b0c150a469561bb0a60b569102dbe7b86e80d022f4c15000380361e24ccb1f500087941b9050018c6f701546e00018d91778dc000c18224bc1a01270f28b511a00050af8b85b40481723ea1b7a00093e0dc9719000d34d158fe8001c2a4af7c1a00002b3882b69),(48,0x924924924924924a24925244925248024a480001290000001400000000,0x40eaa826050044efffe1611beb103f25a100cef130e351002cd25f23100ca9c07f5c48056941d22605274d481eb81145adc7d549a80f28a82be17500d008dcc50900d42dcd4fb93ffd0c0c7bb427fdb362c9e024e18919d8640fd9ecf746750033af8d03d4002148f67e059f59193e5887010d5efb1c6b000205b80f650053befbbb4c00059e0fe18701867692e875005ecb1e28bb001f53d1fd4d),(52,0x924924924924924a24925244925248024a480001290000001400000000,0x6873225b0d01cff5d80d50922b0a48d22ff500017ba49ddc82b39cd90fba0100368728f5d250276af93bd96d3446b61cd7491022d2384efbfd01d43172bb8f500fd5f5aa29706b43a76a68374054ec7422ccf9fa05d879ddea9017a9d95c928d000b2408167d20015062c3ff9400472a6610425047347d9a66c100e43a13fdf2c00078acf6edd6000523574946300001c11ef82d01a5f7003002f001e92282b0090001d133f6b15)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part19_39 : Good [0,11,0,0,1,3] (slice [0,11,0,0,1,3] 39 3) := by
  apply of_check _ _ _ 78 [(51,0x924924924924924a24925244925248024a480001290000001400000000,0x55d1b57ead3f812a63b4fa608bc43dbedbec0dbd37a04cbe8015652f36f3103de8e29861d209abaf52da34603260b26ae7f026045ff62824803ff18cff91e0d3ab8c014a38001df1e00f05804d2137de1838084c6494a9670dc6bc02cc13c0007913ecb66c00d4efd6220dc6006c367c38600025c044bb9504be8a47d5d9c00284efef533000729b118e1a01ff8550177b6003107de940b8164304f2153580441d33db064),(52,0x924924924924924a24925244925248024a480001290000001400000000,0x308ecdef29401d1f7d1d8402040aec10692d8003c09dfca6e001dbfa368eec200377f1da41b604c6441fc65dc00659e91a627a8c9a398523c94004c478d8c4ac001b9acd0efcc0039b035c8fee0aef48f7c45960027b5eb3d9c60762edaaa66a00014a1f93019200148100a3fe7002b01a3267e700063e135c7870006769f9d00700146d3b32467012cc674de4e700bfa7d7fbecb00011f6610e07002d77f9add8b00014064a68bc),(51,0x924924924924924a24925244925248024a480001290000001400000000,0x74b4ef75130719bc8cc9ca000ed49c14297be534f9ef4b44404b28b962d8c03e35284fe5910706a52e9a00800b929ba835e00af25705e10c80093cfa68569c06efb509f7e8003e95239d81419d3d40e1ed4850673e8aa1fdfe80e1de84b5a0097c15363460006a9777b4788082c9760ecda001556a0ce17c00363090fd68800028d25725c8003acfb7f325000200e4cfdc4002cbc5533d8810470d42fca40000b36e0e94b)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part19_42 : Good [0,11,0,0,1,3] (slice [0,11,0,0,1,3] 42 3) := by
  apply of_check _ _ _ 78 [(50,0x924924924924924a24925244925248024a480001290000001400000000,0x649e01ba97b4000c70557ebc08deb5c4b5ef0028bb01f7e7c08a2ad666d860059cd4754fe10d8a5491540e443c07b9dc77000d36b1869917c3010d5a11e410f97020161d0024283766a65179d8b159acb406ad393afda81b0ca35afe5b4017f17a7f2ea005a3b05df1f400ec23440725000146dfbc71c0009064cc4f20003d6cb9aae400684678828b0019a1b880e3c017098357c431a9c5abaf3bb42f0e46d24dd2),(52,0x924924924924924a24925244925248024a480001290000001400000000,0x15237b8189903b3df3562b4304a1ba80e2c8e0cd15a83369720046f3d7f5fbe04e68faa0cb2200f61cd3d7a59069051a4e1c3e0eb0edd205c46d7425897021f6088346f3fca82001a68f12be1a0af9df35fbd3c004cee0a62af60a43a71a1b6880011e98df64260001acdabc2c72cc91b439cf2700002bd3d662701b93295cc25e0013e2bad8a27000b0683db3d200028fa9d6327000d4243f0847001227406ca6200002099ef130),(53,0x924924924924924a24925244925248024a480001290000001400000000,0x2d375614862a03175d3a36a4800c6809a8f36c000d19ab51b6000059b632ff044044d8c05be651012a9cff30d2401d661497ecf04096337bb91d10002d820b70175a4f979e24c9b4800d18c2a07d1009a4badbcaa040034bd7e5f67d00ea3ebd768a800015340a8bdb0002f81ce4c12c0b79285d566e2005fd1d6482230954d60c2d8fb8000bc6ead26e0005bb2011d1d60000e30530caa001f66a5f18428001d8f84d9e720002cba1a2ddb)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part19_45 : Good [0,11,0,0,1,3] (slice [0,11,0,0,1,3] 45 3) := by
  apply of_check _ _ _ 78 [(52,0x924924924924924a24925244925248024a480001290000001400000000,0x6f19837383017e034b1d42402808e64160e40010789b336f50016a9aad3b37004aa34ba3505014f8b425c36e00f3ed98685a58af583984df3201811ed86cc4360338fe063ff4001caf41c295201d71110ba21b012b214363cfd04ee9298c95a900124addbf72a00107453ff1a70005c3438ba310058c8f6acddf0002eb0a955d3000978fa5f7430001d4de2761d00041597c8d4900009c58f297600d2157c97d7c00004dfce28a9),(53,0x924924924924924a24925244925248024a480001290000001400000000,0x2dfec2d861001c6809f58ef50132e5156822a0003a99e005350005fd8a1e906a01fa5315a6d7c00b1aafe2743c00015d6f817e040b13e56f6470b39c4ed011f94901afe5ef6a0c2000b7c08ce70b400b8d7b3218135ae82a29b7ea002079c0f2010880123451034e6400142ec7ee7e20000e87aac7aa001752e18919480077ae4606840000906b1eaba40000c575ec0cc00004bfd9b2660006304865784000023049b35f40002656652efb),(50,0x924924924924924a24925244925248024a480001290000001400000000,0x4c8e6254a81500188c3005b4500b2ea094d3140210a578c928162fbc1557b9043c0478ced5c2e692d66dd47c1adc79719f4103e719831e7040097259e20290557acb1e79ec01edfd4579a0aa1b4a623c6d0448441348e10007346c300b60003d29cd9b93002e15cf9fecc126d05279a9900044fb50b68c004a8266522c000886f79e48c00471d6c6b7b00233d772674c085a627594031ab7afaee2b34000176350b37)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part19_48 : Good [0,11,0,0,1,3] (slice [0,11,0,0,1,3] 48 3) := by
  apply of_check _ _ _ 78 [(51,0x924924924924924a24925244925248024a480001290000001400000000,0x9a6f62d1d4781513cb62bbac01d517d591882000f169f63e44017f23acb46082122442150ff0019add17929a00a39baad2ef40806bdb73ca80df923d9b17150022b76f3cbf800c4855937202130fc1749296003acbe8ea1bc0b8225d1a93100020d85fca9ac08a47ea1e9b88007704769da600011b83d96f60022ce5f4739800174ca53f31800c633fa0a9f01c1842bebf8e00095fb03569843853112ccd58000303e9009a),(53,0x924924924924924a24925244925248024a480001290000001400000000,0x52d847dd08a00144bc6ae9bc10db276f4e6b20023890341d3f000c755669d62caf535fffa38220037051a69d8f00126fde6cdcf8097801f89bc6c040b335cb8a840323985693afb01920dd50441cc022bec69d1ca581dfcdf7724bf0351a55923eaa0007f2576292ec046d3c45ea5c401a8bf360446700c2a198753a38d20d28fe4a51c06529853c818e000db07b2263b0000edd464b838005d1cbcdc6ec05108926342ac006655c15e47c),(50,0x924924924924924a24925244925248024a480001290000001400000000,0xdf99d9d5cf817f24d8a6ac60da523d066ab8ae727da8006200340365aa5b46fae8da32be3041b2683e870c08e88b935c97ee8a628d646f005454e6730a60d1bff7deeba8081b8457977c00dd6decccd180b3c29a54322189cac8b04d3000192799ec87002d1ca0ba19c0013bc9edc0a0004ba638d1ac003db7d058e70033e51f102ac015c6b92d7270027a7ea614180092580107320031a0d21a8580001bb91ab4a)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part19_51 : Good [0,11,0,0,1,3] (slice [0,11,0,0,1,3] 51 3) := by
  apply of_check _ _ _ 78 [(52,0x924924924924924a24925244925248024a480001290000001400000000,0x82ea037f2c000573cf8cefc001bcb76cfa7900004c9217b0c04be85123634c007526616b1d116a2617dff43902a5bd82bebc500429552feaac000b57bd7292002a8f0dee691995c1484d12dfa00d1e8f99e5b40035497034da007ee2c9e01fc1000cd3dc93a3600dc236984ac00016243175b89004c39a208a5a001c9d70b4ab6000358d8d7d3900093a2124b920000bf58f74e00008d0f6cf1b20008af59c63aa0002cba1a92fb),(52,0x924924924924924a24925244925248024a480001290000001400000000,0x17488b86d3501b356165323c4007bb2caac0001f5d46ab7e1900279c05921ab0017245899f95bfe9180169eb50a6e4d1e1091001fe3b36f445400140b5707b3c03bf2589a0f65001c344711b7403b430b0685890023919ef05f1026bb7e3134f806f9299f11b830008e5eff151b002b442055cb30000d37970b99000c98f5732530011c46b239310004554fe1ffb0002dbf5108fd000a4272c1e1b029fabfd035a50001c99c41d5b),(51,0x924924924924924a24925244925248024a480001290000001400000000,0x1039d68be31022a4a6b13d5c088dd20ae57c4000e253a4fb48032ba7ed6e0c0714db7ace97e04fe371c5787001608fe506d080403a5e7195403382816a4a2600084a389183d048ed9593409802d938db644400c087b64698813bdb2df177680051013ff329c00bb289853d38008dbea4727b0002ed23dbfce00070ff8eeb9c0005774cc833807dc5024a5a70020ffdfe65ce00572b55ea49c0609bbfe12d3809cefea3ee62)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part19_54 : Good [0,11,0,0,1,3] (slice [0,11,0,0,1,3] 54 3) := by
  apply of_check _ _ _ 78 [(49,0x924924924924924a24925244925248024a480001290000001400000000,0x1a391d4fa3c63f3c26b6ae790a045a8ecff2808b19191c9941e40ad3bd5c0119f70dc6dec1354b09b8eaa008981b7885204d869d4b0c18022a79ca648124a19fc08dba824e79fbbd3e4083d708eaf6a0178b54031290a16b0d18f72049a6201a4b2802c69c797cd400bfce84a4aac7f7f20c2665003d69085ee90006d19de690a000186abd1fd0058b82cb162803fac74bebc8016b3c9ad3dc0004b004ea7b),(50,0x924924924924924a24925244925248024a480001290000001400000000,0xb9571886cd380672114615fe009739f1aae7400ebb43608280000fdb15519a2593528d0b4a003eb079b24180135428cf7f901e6acf077044006b884cd5ac066582a7bd3940f8a710561eb0045c6062869c02e7899c927c00cb668118fa0016c3664cff396c01a25689e52d2ba694ead30011e04030c84004fb30da3626def67998c3880078a6942eca0003ad26d7a1410f18ec6f51407dfaa64c73140002a8e4d9d6),(52,0x924924924924924a24925244925248024a480001290000001400000000,0x149f1e11e9402fadbbcb0d1403bdcd51850a50597caf4c6e18001e1b2adfb63001a69418c4c119b124d3eaa8958ed2b793eb5a001214ded9b51082528c969b2900f07774701e9002dba91e0f6503519513851d48975b1b3e0bb6017b98229a02c0b50096470c72000d0b24d5b7200004db8a90b20010fb266721802b23f98210690007cc6287e1a00007f27ed532000497ac1433a0014201548ef00009dcb4c90da00000c58f437a)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part19_57 : Good [0,11,0,0,1,3] (slice [0,11,0,0,1,3] 57 3) := by
  apply of_check _ _ _ 78 [(51,0x924924924924924a24925244925248024a480001290000001400000000,0xfdc28aa8f2c04b824e55dc6400ae9ce76a2f8004ae2fdfadd0012bb12e882a82227d3a1e31100eebe289717810d7fb640c56c3f4d61e8501a03df0dcf1fbff0a2aa7acd468a00ac75bc865601ff4964c29dec998e31eabdad1f8b7d86b81a8001afa18b09d80808c67f201c8007c618541820000aeefbb91600119dc0e4a98009a202dfbf4802571f3f67f702358ff2e307201d8173c83988007a7aff2fdc800715b97e4d2),(52,0x924924924924924a24925244925248024a480001290000001400000000,0x1f2154f4105000907ec42119046745e26f964002973715ad7c0001636d78a410010b911869cc0449d12b0ec180039f03bc49ad0397e61d2d5780025b1898166b000c3b7568f1fade6acd153dfd1c9cfa60fec1803226ed29914905726d9b6971d00237362110fd00394e97406cf000055fe0abc10002896a1e80600962ca68ed3b000f9c4c9e30b10bc948ccfed3007e471dc92230011ff58c952b00146140405b3001a4f35e974b),(49,0x924924924924924a24925244925248024a480001290000001400000000,0xef7f052fc79c4ab151b5f7cc71fe2eb0c65c82389034f67b8027c8b3a8cdc684e718baefb1ebcf38992530876f1f66c9980973f872836006f5c826c1a200d4bef00a209fe52574f29c05f8d935b2eec0cc9ce4436f24d935d31742d135d4cee5b71c0207ec9b9e4e201b732e66a700453cc9fd1582fa47bb6db6c033ec5570b36000eee772fa736ce794ac863800d70a0fb79c00568e14df37306c205c7454)]
  decide +kernel

theorem group19: Good [0,11,0,0,1,3] (triples [0,11,0,0,1,3]) := by
  apply all_of_chunk _ 60 (by rw [triples_length];decide +kernel)
  exact (join_chunks [0,11,0,0,1,3] 0 30 30 (join_chunks [0,11,0,0,1,3] 0 15 15 (join_chunks [0,11,0,0,1,3] 0 6 9 (join_chunks [0,11,0,0,1,3] 0 3 3 part19_0 part19_3) (join_chunks [0,11,0,0,1,3] 6 3 6 part19_6 (join_chunks [0,11,0,0,1,3] 9 3 3 part19_9 part19_12))) (join_chunks [0,11,0,0,1,3] 15 6 9 (join_chunks [0,11,0,0,1,3] 15 3 3 part19_15 part19_18) (join_chunks [0,11,0,0,1,3] 21 3 6 part19_21 (join_chunks [0,11,0,0,1,3] 24 3 3 part19_24 part19_27)))) (join_chunks [0,11,0,0,1,3] 30 15 15 (join_chunks [0,11,0,0,1,3] 30 6 9 (join_chunks [0,11,0,0,1,3] 30 3 3 part19_30 part19_33) (join_chunks [0,11,0,0,1,3] 36 3 6 part19_36 (join_chunks [0,11,0,0,1,3] 39 3 3 part19_39 part19_42))) (join_chunks [0,11,0,0,1,3] 45 6 9 (join_chunks [0,11,0,0,1,3] 45 3 3 part19_45 part19_48) (join_chunks [0,11,0,0,1,3] 51 3 6 part19_51 (join_chunks [0,11,0,0,1,3] 54 3 3 part19_54 part19_57)))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part22_0 : Good [0,11,0,1,0,3] (slice [0,11,0,1,0,3] 0 3) := by
  apply of_check _ _ _ 78 [(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part22_3 : Good [0,11,0,1,0,3] (slice [0,11,0,1,0,3] 3 3) := by
  apply of_check _ _ _ 78 [(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part22_6 : Good [0,11,0,1,0,3] (slice [0,11,0,1,0,3] 6 3) := by
  apply of_check _ _ _ 78 [(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part22_9 : Good [0,11,0,1,0,3] (slice [0,11,0,1,0,3] 9 3) := by
  apply of_check _ _ _ 78 [(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part22_12 : Good [0,11,0,1,0,3] (slice [0,11,0,1,0,3] 12 3) := by
  apply of_check _ _ _ 78 [(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part22_15 : Good [0,11,0,1,0,3] (slice [0,11,0,1,0,3] 15 3) := by
  apply of_check _ _ _ 78 [(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part22_18 : Good [0,11,0,1,0,3] (slice [0,11,0,1,0,3] 18 3) := by
  apply of_check _ _ _ 78 [(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part22_21 : Good [0,11,0,1,0,3] (slice [0,11,0,1,0,3] 21 3) := by
  apply of_check _ _ _ 78 [(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part22_24 : Good [0,11,0,1,0,3] (slice [0,11,0,1,0,3] 24 3) := by
  apply of_check _ _ _ 78 [(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part22_27 : Good [0,11,0,1,0,3] (slice [0,11,0,1,0,3] 27 3) := by
  apply of_check _ _ _ 78 [(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part22_30 : Good [0,11,0,1,0,3] (slice [0,11,0,1,0,3] 30 3) := by
  apply of_check _ _ _ 78 [(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part22_33 : Good [0,11,0,1,0,3] (slice [0,11,0,1,0,3] 33 3) := by
  apply of_check _ _ _ 78 [(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part22_36 : Good [0,11,0,1,0,3] (slice [0,11,0,1,0,3] 36 3) := by
  apply of_check _ _ _ 78 [(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part22_39 : Good [0,11,0,1,0,3] (slice [0,11,0,1,0,3] 39 3) := by
  apply of_check _ _ _ 78 [(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part22_42 : Good [0,11,0,1,0,3] (slice [0,11,0,1,0,3] 42 3) := by
  apply of_check _ _ _ 78 [(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part22_45 : Good [0,11,0,1,0,3] (slice [0,11,0,1,0,3] 45 3) := by
  apply of_check _ _ _ 78 [(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part22_48 : Good [0,11,0,1,0,3] (slice [0,11,0,1,0,3] 48 3) := by
  apply of_check _ _ _ 78 [(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part22_51 : Good [0,11,0,1,0,3] (slice [0,11,0,1,0,3] 51 3) := by
  apply of_check _ _ _ 78 [(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part22_54 : Good [0,11,0,1,0,3] (slice [0,11,0,1,0,3] 54 3) := by
  apply of_check _ _ _ 78 [(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part22_57 : Good [0,11,0,1,0,3] (slice [0,11,0,1,0,3] 57 3) := by
  apply of_check _ _ _ 78 [(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0),(0,0x924924924924924a2492524492524ad24a4adb69295b6db6956db6db6d,0x0)]
  decide +kernel

theorem group22: Good [0,11,0,1,0,3] (triples [0,11,0,1,0,3]) := by
  apply all_of_chunk _ 60 (by rw [triples_length];decide +kernel)
  exact (join_chunks [0,11,0,1,0,3] 0 30 30 (join_chunks [0,11,0,1,0,3] 0 15 15 (join_chunks [0,11,0,1,0,3] 0 6 9 (join_chunks [0,11,0,1,0,3] 0 3 3 part22_0 part22_3) (join_chunks [0,11,0,1,0,3] 6 3 6 part22_6 (join_chunks [0,11,0,1,0,3] 9 3 3 part22_9 part22_12))) (join_chunks [0,11,0,1,0,3] 15 6 9 (join_chunks [0,11,0,1,0,3] 15 3 3 part22_15 part22_18) (join_chunks [0,11,0,1,0,3] 21 3 6 part22_21 (join_chunks [0,11,0,1,0,3] 24 3 3 part22_24 part22_27)))) (join_chunks [0,11,0,1,0,3] 30 15 15 (join_chunks [0,11,0,1,0,3] 30 6 9 (join_chunks [0,11,0,1,0,3] 30 3 3 part22_30 part22_33) (join_chunks [0,11,0,1,0,3] 36 3 6 part22_36 (join_chunks [0,11,0,1,0,3] 39 3 3 part22_39 part22_42))) (join_chunks [0,11,0,1,0,3] 45 6 9 (join_chunks [0,11,0,1,0,3] 45 3 3 part22_45 part22_48) (join_chunks [0,11,0,1,0,3] 51 3 6 part22_51 (join_chunks [0,11,0,1,0,3] 54 3 3 part22_54 part22_57)))))
end N54OrbitAudit
open Finset

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  have checked : ∀cs∈([[11,0,0,0,0,4],[10,1,0,0,0,4],[0,11,0,0,0,4],[0,11,0,0,1,3],[0,11,0,1,0,3]]:List (List ℕ)),N54OrbitAudit.Good cs (Toroidal54FineAudit.triples cs) := by
    intro cs hit
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group13
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group14
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group18
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group19
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group22
    exact (List.not_mem_nil hit).elim
  have closed : ∀u:Toroidal54Orbit.U,([[11,0,0,0,0,4],[10,1,0,0,0,4],[0,11,0,0,0,4],[0,11,0,0,1,3],[0,11,0,1,0,3]]:List (List ℕ)).all (fun cs=> decide (Toroidal54Orbit.twist u cs∈([[11,0,0,0,0,4],[10,1,0,0,0,4],[0,11,0,0,0,4],[0,11,0,0,1,3],[0,11,0,1,0,3]]:List (List ℕ))))=true := by decide +kernel
  intro h listed
  change List.ofFn (Toroidal54Class.fold3 h)∈([[11,0,0,0,0,4],[10,1,0,0,0,4],[0,11,0,0,0,4],[0,11,0,0,1,3],[0,11,0,1,0,3]]:List (List ℕ)) at listed
  apply (N54Numeric.accept_iff h).mpr
  exact N54OrbitAudit.all_rows _ closed checked h listed
