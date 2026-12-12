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
theorem part33_0 : Good [9,0,0,0,0,5] (slice [9,0,0,0,0,5] 0 8) := by
  apply of_check _ _ _ 10 [(72,0x0,0x9ae385932eff7d599b759ce5b85debd31024017ecc15eb5d6a3404063277bdb44c162be8002c1e45b36e4bb9f0001c8d2428f16824d80000050333e17b06180000006653d3cd1e880000018b63d52c08bc000001dcd8638f191b),(75,0x0,0x171dbd679bcf9a9a56601d405f3b91fc45133003810b501683339454000393d4bb3e6e4afe8000002ecb6e4a2f16d00009122729b3a79e1a00000020f577e5076540000b5931b65e363acc000135079b2976eecd0000000001a553bfd92),(70,0x0,0x9f7f4ff5936f62dd546b058ae76fbdad712041ce3010e4b2fe61c00298c55a5a4602e70000007dbfee11356c00002516d5a72968700014ba998a75736c80000014dbe3975a5b000f5b09a2c36e669c000000028f36ed951),(74,0x0,0x2721b2f84e70ae6d624c148db0fef864ed7a002afdb6f549227bcec0143b06e35de5d3a86000078635b659e1d3e800001a075f944434260000138d50ffbc5bf980000270529c7e6b73a0000037197a509ffc980000065f8571e603d5),(73,0x0,0x6d2f023d29060e6b24c2db6001b921ff7200ce4ba3ec48faf00580002057d9c3472e08800009e0da7d0bf1a36000019d4cc454a3f6200000002c12d4bf8990000000590bb22d78c80000000bba56ec0f76000000000145e8f855),(0,0x12492492,0x0),(0,0x9249249,0x0),(65,0x0,0x31aa1b9609029dcf21013be8f50c30c8f710ff10118a6bf600ff4a319e859fe8006a480499694d2c00066895cdc3aedd00016e8ff87ac9200000037e22ea49c100000735e748d66dc000006b5bfd054cb)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part33_8 : Good [9,0,0,0,0,5] (slice [9,0,0,0,0,5] 8 13) := by
  apply of_check _ _ _ 10 [(63,0x0,0x1c58d0be62e8b2b6b7f89971fc961af0b3d060c68c2952000169ee610a49a4197c834bd453a1580121ba5b69e8cfc005ae31c55389842004fdba672a2968800000692533f4138013765173bdcd4b),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x12492492,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0)]
  decide +kernel

theorem group33: Good [9,0,0,0,0,5] (triples [9,0,0,0,0,5]) := by
  apply all_of_chunk _ 21 (by rw [triples_length];decide +kernel)
  exact (join_chunks [9,0,0,0,0,5] 0 8 13 part33_0 part33_8)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part34_0 : Good [8,1,0,0,0,5] (slice [8,1,0,0,0,5] 0 7) := by
  apply of_check _ _ _ 27 [(75,0x5028140a05028140a050,0x147461877fcf446dbce3df8939ea0de4bb1fe004e62b56a17b48e2fc002fd0a0ebe5830d3f80007fe59788aea637f0000db7f2ddfe8f24fe000001deb36b97b9afc0020003e09d1b3be5f800000093fcd5193a0c),(74,0x5028140a05028140a050,0x2c219655718763501a31adcc89f0cad99b99e000f38caafee4b9173200069538fec8d3342600000033239e9932f420000a3efa502974320800024cdf2f108dee8800000b628fb998cbfc8000000035b8544626a),(72,0x5028140a05028140a050,0xce83b15efdd3b64a6736a83ebbe3929717c321b674333fc36fb8a301fca08aff32f313470000014be6067394fe0002ae46e2ce875371000016ce8cdbab1f13000000cfa3297340fe00022a3ef46174f607),(76,0x5028140a05028140a050,0xa4100a8b1d22857aec867bbb6048e8cbd1b026d95325ffebfabe8600004d28ebb0f4146960000003a06fd631a2cc0003b547aa3778bd8c000000190eb1e17372da000000127a1d34ded7500000000223e7591e7a),(70,0x5028140a05028140a050,0x44b6e5969363cbb2223f0355760dd84af0e36855e86f28d5df7300c6132cc70e4cbf9c03c5a090fe51c1d6306ff705dced498ba3c0078bc1ca2ecbbf5300002ab109bbd0e5cc0000070e8df7ba89b),(74,0x5028140a05028140a050,0xacdb71cd0154523b84f3be8cd0cc6947432fc00c1225b982f11b03f07be5f8f1855c5f2cfc000014ab66dc1450ff0003d5070eb8ffc89fc0000235316eb44c8ff00003a7c502423f66fc000001e4716abbd428),(72,0x5028140a05028140a050,0xc88e1aa4ae7bf815caeb7c1ce5bd7c49dcd40150d014202a5d898201ecf1f2e485ac7d320003152d068d1f9170000185d4fec5771e020002e5045441e12eb2000001465623f1cd8800000001c06c64f28a)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part34_7 : Good [8,1,0,0,0,5] (slice [8,1,0,0,0,5] 7 7) := by
  apply of_check _ _ _ 27 [(67,0x5028140a05028140a050,0x4f280977279a30ff90ed5875fba56646020d0dfe1c1611c25fccf2b5c1985c6c3b78043b745651cd183d0da8112eb6260fd6801c0223cd5fa00778000004141c5a90668000001b1abf0177d),(72,0x5028140a05028140a050,0x370bee825b977d27eadffa0d47b39ea46ed000e85b1231d15be50002a855d5ab1ef266d00011a7b6986c6c14c00000ce0905918f0ad0000027a11bbb444b9000009f9076c1ad3a10001dc1d3b011c65ef),(70,0x5028140a05028140a050,0x35c7d8cf6a6cffed3f099986e60d9a5d5f34011b0865bd691eb95042d3f6b227725394c042d295cb41167793004fd086bb126f288c00009c9543594fd66002dfb6a717adcbb2800000310696ff413f),(78,0x5028140a05028140a050,0x28e9fde1629ab6ed3a93d1ea6fa8ce9e04d908007d7e9c88fe0b20dd20000045ba49ed7665f080000eac3bff9ec7a4080001029476977dfd7f600001437da030a59976c000000ca5549d31b071000003224ea5894b6923),(76,0x5028140a05028140a050,0x1093c012c78efb5ae9152c06f6e2512efd30022a28ec698a082d210001827eaed80c208550001b664606d5423245000026c944f96b8cc85000000a7efce27e121a00000155619e115e62300000079748a3869c5b),(74,0x5028140a05028140a050,0x50b3e4367a88afc486a45cc776a2e7c7964e40006b85c2496fff23700004064c17b411b4d400a28c8a47ab8f4a0900133fb36b2a3873d6c0000068604d0fc75a7000001e94c832b9872c0000002505e24386e5),(66,0x5028140a05028140a050,0x247d270e5da28bc8b004a1e44508ad2edc1395202bd3b4b503001936594ef9d68a0001aae6dee2ad9370001b0e44e925db7c0004c77ba35ac75f00087919ccbf66a4c00019ae4c01d1fb7)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part34_14 : Good [8,1,0,0,0,5] (slice [8,1,0,0,0,5] 14 7) := by
  apply of_check _ _ _ 27 [(70,0x5028140a05028140a050,0x6f4aaefeadc6869bba7f90aa743d931a24403d6850f3b9268c5701eae4e6fb2ebdd630000be980bad49440c00087e24e3484f377c0000445d401bc4240000106325db1551ad000000000cb5f1f47a),(71,0x5028140a05028140a050,0xdf8159a498915069a83748a23bed4f26aba0a42aac5185bc8d190000251e328626750100804d732e91f9e65e00013c59195cea67a40000a4e2251fce3cc000ad9803c372b729b000000282f3703807a),(73,0x5028140a05028140a050,0x2977ab2f59f19422cd0ec2f73b2a4d981f78003af3e4d90b7eee38001816f71b0c516a7e0000b00fa58ff8119e000074ef2269c1336200002387c8f96b018e800114acf161de998c2000000141a25143f5b),(67,0x5028140a05028140a050,0x2cc40dc3ff757c0b3ef07d24d19166ef8037538a911870583cc0bb34fcbbdc42bb58105a01e2232c158c000d919ecda0820700000b75297823941808c39488fb0a75d1000005bc583abae9b),(80,0x5028140a05028140a050,0x11cf87e60bfb384d1bbca8873cc552a55b7252300029417fae3b717ded300001aac74843f90ef830000001d44c528b697430000027613c012ebccd300000007d80b8cf0fb1300000001c0533ff4cb0300000140012f1b2e0abb),(71,0x5028140a05028140a050,0x45848bff54e5a9fd8b0087547db574085f8645aeb51d68ea43700c007a2df0a735807318015bb32575dadff030006ae555cc1d3696600001efb67d1f7a69c0001c32020d761c19800000b088730a55e2),(78,0x5028140a05028140a050,0x2c7d9046a6242e31e54413089d98a67e6101f9fc00d0a8f5a1ab9c7f6bf0001b8d00075ab3934fc000580ca60f46c5127f00001e12093d7d2717fc0000026e0f48185613f00000013dff952b94dfc00000015ba26ec22228)]
  decide +kernel

theorem group34: Good [8,1,0,0,0,5] (triples [8,1,0,0,0,5]) := by
  apply all_of_chunk _ 21 (by rw [triples_length];decide +kernel)
  exact (join_chunks [8,1,0,0,0,5] 0 7 14 part34_0 (join_chunks [8,1,0,0,0,5] 7 7 7 part34_7 part34_14))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part35_0 : Good [7,2,0,0,0,5] (slice [7,2,0,0,0,5] 0 4) := by
  apply of_check _ _ _ 48 [(74,0x24a00928024a00928024a00928024a009280,0xcb5ab4c41250b837eff101de8609cdf9611642d5a80f170b3d66d2100884a3cd49334a9dff0aed8e8ab85b464e3d0002c65d1d50c9b62bf00004cb3caf3fbf08700208326e2a1d7b4fff00006e7eb68954a9580000ec47ac8d5506cff000038a98cc0c7c3960000470f24f4a90dd7f00477fefe0713adb3700000bbd2789eb96bbf00001e79bba4eaee6fc00000037359000f1f4),(72,0x24a00928024a00928024a00928024a009280,0xd2ee61a0079bfe324403042773ab96312b2334548126fed1d9b5650b0a4c266f46eab0f2d9deee011f9057ddac01250541f02dbfa93200007a2f1b00da8d350000bbccaf1d07d338000075ff7bd41d2a550011ca1198eedd5c2205a6c9a7c2eecef72c00298f8529719c3c48005f1705ea6be270cd000001d962983a6e02000000043a374409a000000009ccb425d82a),(73,0x24a00928024a00928024a00928024a009280,0x447140a2f97ecccda121279e53e749af14eea8ab4e30ded72ada07a04ce8f3b54b7c094b3015763c1ecf6c74cfb8002873ef4d80ac5f25160d190d8a107c3610000056e2209384780500028413bede9b7fb280028e566d0bf4fe29c000116e8aa9c10a8fa000014f0dfd10b7071000015091088b6e61a80000047c5d88e86ba00016752161d037d61e0000159202f58b48fa),(69,0x24a00928024a00928024a00928024a009280,0x138ad02f9620bec8242b9b1f86a2be8b1a16686b0cab4bf3372109da748691ecc8641bf7c4ab5acceac549b9b4390ca4e70bbf00ba195b3e69b3ad620586a09914e902f3e0001de619321e910f00000f09695a67aa78000b53bf20ca99d58002dbd1502dcd65390001a2e28036776a480008da002d2de138002276fce02e69a0680000004c9ccc967fb)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part35_4 : Good [7,2,0,0,0,5] (slice [7,2,0,0,0,5] 4 4) := by
  apply of_check _ _ _ 48 [(72,0x24a00928024a00928024a00928024a009280,0x1616600c2b0b5f8f13014fecd11c2d72c05b3c486d06bd3d3688040786a038366794c7f39ef20f6715f49570340003c4c71a2b0c487f001378ad159c807f7d0000dbea0d4215e81300ee5c954a0759296400000afefaaced8f6b00b0752c9852237b050000086a7b090564530000ac5992cc544b4400002f183bfb39456f0000331b44cac37edb000001771d2bfa95cb),(73,0x24a00928024a00928024a00928024a009280,0xf042098c30939f34ff81cfe066e216ef3ff402909098b21398ba4c018e8e57dec4cf16b3f1b23bbaa2e1a392a200008fbbfcfdc53212fc039aea56c63d09e7e80026e119409037903f023d116426c686670e000116fabae0ec899fc16f9d5b817aee6d488000004bb92378260ff00003d4905f1cd92600001fe7f8ec5055a4fc00000c7aee9dd843fe000000a99c65d34678),(70,0x24a00928024a00928024a00928024a009280,0x8145fe6757020668818d07708a5330c73af4e2925cd464a67a142a6d6a667e3320920026834a287b1f2a4d400a9aad42131fe092000be8e3f4ca3aaa30001211e70d9a88f2200ebab8c276a6a6e3400284dfb2464c33480000e432c8dd8164f40000fd5f5eab08954009c3bf0b942cfb850005981834f381704800589b18793bf600300000029111fad2f9a),(72,0x24a00928024a00928024a00928024a009280,0xd29a538cdd173514e3000cca5f6cbd56ad5d122a3c3e81b6bcc9bd02d254f8af81de210d0010bd7cb62b6bb39c0008ab79c0f89874890040e7dca89822b4b60079976ff42baaa6af00295e4b3225e97e300000a5c5cb7e400c13000065114f4b32f11f0000024f1d6cae7220000027f9951dadfb310013acf40635a8db5c0001129d4589f67c6d000000002814bc881c)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part35_8 : Good [7,2,0,0,0,5] (slice [7,2,0,0,0,5] 8 4) := by
  apply of_check _ _ _ 48 [(67,0x24a00928024a00928024a00928024a009280,0xb2fddeacdc9f52faa563446e287206a98559a6229bbe77ddb490dbe4f6719d34c15032bd2d62d9cf49ae6e0b2cf59a28e12d4032c0e291d6b6de7001ea676100bd288f000cc181caefb5f6601125482e8dee9f04000589d0362c91f900007d8066b5cdd9001cdca0707acb29860069199646358dd340059d1092fedb75600000c79b8ffff7aa),(71,0x24a00928024a00928024a00928024a009280,0x556b7517a4161d056a03f6d78d33a1e7a47af3b0db81ff0391795824cb4a8cf3b6fd84b00a4c36ef988a70cd800058c28569a9b979800d4206f3394b1f8600007296321591ae950000249cc162a4bae000000b9b524206d7d800015f8c2d2d028bc8000044c92903090de000bf96a4521e61ca60000003936fd9384780001200909a1865e5800000144c2bf234e2),(72,0x24a00928024a00928024a00928024a009280,0xc2fa19c36f79d1e0b412d6e2713b605844f3648aa7f947ed92468c01d7107fbf5b8b6ecc006271ac9875f3e3dd00193d2c350b3d3cb820934dc74a519c29c4002f7687d9525940e2000917a51c3cb44fcc000005a1be98aac74200042802b209193f3500000b82c639e39ae200076703dd44b0b33d000001234a059eea4200000c288676172190000068338d779dfd3a),(71,0x24a00928024a00928024a00928024a009280,0x8a7550258a15152ac20221f38a9c7a7023e8dd4646bcba7da96da0464ec22ebb8a3b033158b7f9d602c37c9be007190999f6908f476c61d75d45959275a400399eacb08f4e1de200080b4f65f7102a9800f09c13d49237c1ec000093ff5b1c84186000007b10dfcbd1b2b00006cdfff06a0354e00006be0ec3319c9e400003d3ae5d43d762800000253f62f3bf67)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part35_12 : Good [7,2,0,0,0,5] (slice [7,2,0,0,0,5] 12 4) := by
  apply of_check _ _ _ 48 [(71,0x24a00928024a00928024a00928024a009280,0x11d0686836a8dfbcf4cce69469f35c55498bbb56408065c79b64005537d5519343467808faf878d45e090098001a66b13ec44b0ef030eddd5a35f3a0194800061b133fb9bc0bb00015bf8b6b3e4d9580099c9e6d5f0bbc5ac1008895bdde906bfc00000200b479c8fc99000f9ee177c571fd7c0000013c4d6f4c47a40000043cf9cc9ea0a80000d44b8e4c3555e),(70,0x24a00928024a00928024a00928024a009280,0xb78e4c4f41c55a88cc00449ddfa881826933626fc4580437db8300032c06b7729a047308faf888cbab3cd3980068a6d2570f9f7cc0078997adeb31b5fc80002e31e7e266351f0019ddac3674eee6fc00dbcc196481fb9bf00008702f84b96762800009de0fc34802b70000a08d45071bf1bc0000d94d0f16bdc78002785e57f091a8360000000c32f3ead5b4),(71,0x24a00928024a00928024a00928024a009280,0x91b2cd5d7b8cd1856603460d3434dddc36ecfabd194b5d21c012f83c4bc72e4830d82ba008e9e4650cd9c614a443c2649c3d7759e7003f5d509b2426ea778000acab43dc5d5a2e00001c218b28b4bfa800001c504914ed376c00058187865fdde4f8000031f31e69783cb007e72352f0310a9ca000020f389b7ea447c004711aa1c43b589d800000614237b7ca87),(70,0x24a00928024a00928024a00928024a009280,0x4bca853ca8174f4818024c47498be2000067b32b6553bfc8ff4c4007f3f984a3345d329c495bb0bfe8ecfc5801320d6ca30d7c6d8001247e7828528c230011f0881099e5baa2012e37687fa45d82d40000143c7cf5d85b800138764e0d88d243000005e8f2b0f789ef0000969958199e16f800002dec44a9c6cec000002e08076f284a0000000e9dc4912c3a)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part35_16 : Good [7,2,0,0,0,5] (slice [7,2,0,0,0,5] 16 4) := by
  apply of_check _ _ _ 48 [(69,0x24a00928024a00928024a00928024a009280,0x6486ba75cc735c1a8a3280f518a36b440a74587d59c4c09b8fe0026bb7f766ffdb7a00781ec57ab31ab97000452e9c00e7530e82942d73738987c874011dcf5db1d98b06104859b332dd51211e00002f8a6e81b14ea400034223a4922ecf40000595d510affbe10000f16d08921d4260000033a59bcbe22d80001d8f5f11d7988c00002ee68a9b2a2be),(68,0x24a00928024a00928024a00928024a009280,0x875d88480bd0996b418124cbaf2ea128664b9e2762717a3fe31015e02039fc36293a37838100b1afa15c90152cfe4a5872b3500227c5879002ba74e0014e32346b11fcb50001cf085d5a99dc100000709739199f18067248cc3addd24c60012a8bf04e84e8fa01259abe8a44fc4b500000d06f1c7f1bf8000004de82e8166a800000041127d09573),(72,0x24a00928024a00928024a00928024a009280,0x1bbba1f047a854f8301dec164658a5abf8bf4accc34d5e697316c00115665fd3b709b3304742c09da3e24ca0d003143446b45dc62c3009227eb187da944d5002cf7e7cbbba504f302ab20ca826410602d0000039028aa568593000e5afdbcf14da94d000011eda7784f7b73000114413057b0bff40002bffeb711826033000025400aff1095a30000eb6d28ea4346f2),(76,0x24a00928024a00928024a00928024a009280,0xdb725ad84286a76e7d7002252a1e803cdc771b01408b89e1e07b43a9500222be82b0e4a89ea700c451cc11cd29c715c0002e9c8da4fc4d4c470007a6baf35d43fa6cc00001bb83c90faa9e830001f6316d2a53d6695000000df8a50f39e0e7000076fa9339c46f25d0010bcb263f54086f7700000200f38349b2395000000e12068a74581300000014ac478fb4193000000066154fd22022)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part35_20 : Good [7,2,0,0,0,5] (slice [7,2,0,0,0,5] 20 1) := by
  apply of_check _ _ _ 48 [(74,0x24a00928024a00928024a00928024a009280,0x17f047fbe0b7039bfc03ea3d8d07e2feb58c65bbb495fd256b1655206c560c3f62fa6a8ff553290bded07e129670000fc335d2eef089ff54edf38db00b45fd980000441ecf9627a72ff00006828d6b8eaa50a00007e67da88f2b79bf000064a29796e74396000001e6c9b5a792cff0000113cb9e87a318300000020055323baf7f0000757d55a16d729fc0001c18bc2b43b5614)]
  decide +kernel

theorem group35: Good [7,2,0,0,0,5] (triples [7,2,0,0,0,5]) := by
  apply all_of_chunk _ 21 (by rw [triples_length];decide +kernel)
  exact (join_chunks [7,2,0,0,0,5] 0 12 9 (join_chunks [7,2,0,0,0,5] 0 4 8 part35_0 (join_chunks [7,2,0,0,0,5] 4 4 4 part35_4 part35_8)) (join_chunks [7,2,0,0,0,5] 12 4 5 part35_12 (join_chunks [7,2,0,0,0,5] 16 4 1 part35_16 part35_20)))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part36_0 : Good [6,3,0,0,0,5] (slice [6,3,0,0,0,5] 0 2) := by
  apply of_check _ _ _ 70 [(79,0x928140024a05000928140024a05000928140024a050009281400,0x9c57ac568d416666dfb80039da04b28a9c80f1fc003a868b8c1ded869bf800023ef21e6ad0a6d1c03cdcc983eabc17842d6001b8b7a73f1f56db2a000034e646e295ce7bc40003ea9ab810a4db707f00807e4e9e81f31726b60011c0db8e10ef0344000009eb9a8f726b829f60000053516dfa30b10ff0008fdcabe6665e451960007ee87c770a01382b0000b4b3ef6d115d0384000003a62215d737757f000042846a563d8576760000004f0332e3dab9e00000d44662f5330bdac00000049b536ef389fbf0000e0870d6a324b29560000062e9516e29973e000000960805afb82d14000000022215719270ff0000027ae4c59e677fd80000000feb75373bc2fc000004f871b1d27cfff800000079d0a808a9594),(78,0x928140024a05000928140024a05000928140024a050009281400,0x85ff44a26d4388025004b7ef3a87bd7510a1c00407957d089ef8457b00001d90503714343eb39b9f5845fdadc9ee75380038b7e1ffdd8dc4c2c0025432b04cc3b174614000098bee16bba453e8002de3a8f330b7fbfb40001f745eeb70f4a605d00047ff7245755c522f4000009c1426415e0b220008ecd8797acd9586400000d345aa4d97e635c001ab6c3d93e5361e7f4000009522ebd95f5b02000000b18b92e8c264600000021296e7c1275140004b1734811d574b890000002217541f001bc200001e648a9dec06408000019f9c0b270ecc7950004d2cedab352aca754000001e37c9b29858c200000235824a9de925b000000265976f49fd698000000320d71bca59da000000046b1ca791f95a)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part36_2 : Good [6,3,0,0,0,5] (slice [6,3,0,0,0,5] 2 2) := by
  apply of_check _ _ _ 70 [(78,0x928140024a05000928140024a05000928140024a050009281400,0x651444d7646b940343000126994fef74af6c1d000d0f4793dacadb7d5c000002bfe9f25212c1bfaa1387908790fdbdc540018e770fe5d03b3e1f003fafa172545a28594000035f4a72e904cbc97006502d48e6588fe8e4400004ba1428e73bc72400003ae4a35774aed0fc0000008e002500ed8ff0000e830091d50e864e0000309fef11f6332c340000126fc8463c5057e000000e59ff602762940000008e1e76cf44cfda00000008f26a937c458f00001578c2a3676b583000000000da12c44e2d400005244ea2e2898527c000001b3623359b1f0700000116d937c476de400000000930728d732be000001410b62c28fe01c000000d2cb3f1a583b0000004ae4ff5c7464c3c000000008d6e2b2b0b2),(75,0x928140024a05000928140024a05000928140024a050009281400,0x947bbd82384a65030cc0047755a1ff0ed5664001cda4f47065ebf74100000ff598bb4f929db00cda4066427ac006440037752225abb5d55a40a65ce3fc453e3b488818a8bc3304a56e4082010c7b5267e1a27520000143b320c21ca202b400e651c1c5a1aa0e2a800175045f811b91e1a003d24687910f6e1a7c0000178208f6c87d2e400109737a6f4606a5c80091afaf3d5c44b1cd006db1f64f5bab79ba40026c1ee4786e238e18000015af6d2101df8e00000001d8a81c683d601192f2194ee2fcde54000010deb0634b99ef800002f8343be22e650800000042d08766d0c70000086fbeb39b207280000000d58b069c92100000016aad8d81b77c000000003a1b530c19a)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part36_4 : Good [6,3,0,0,0,5] (slice [6,3,0,0,0,5] 4 2) := by
  apply of_check _ _ _ 70 [(72,0x928140024a05000928140024a05000928140024a050009281400,0x95879e6bfdf04eb03507c6385098eaeba033066f0c4181907bf9c3001fd44d5107b06ba21b841927e795753bf92426cd4e494b7d390404b46231980ecf14cd0004328cccfd0251231efab32ea27e45d639001e6a0a0f430bf6bd002e35565975c57e7d001425af186e04ff1300bb6147d313822c4100026b1eb6a84dff5d0004c71f11dc8b176500000c92a11090bc430000bb9a975e04aca1001915b0276534d05400001a6c9c979bda0c0000030b9b77da58db004fc7380fae0c48e10017aed3cbf64e95550000575632e1d7643d00000020b868ffc903000027d7b346f273bd000009f59f01c6202300048a1c223aea975b000002350ca01445a2),(69,0x929140024a45000929140024a45000929140024a450009291400,0x47ab6aff4362983f7ba341da16f91cd5f88958cbb0c81c00b51b6ca99a1381def89961abb8f08723ac1581b3e25210921d1c9f814a0b3421ee7f1a404ec1860dd1b4cd5600012bb669bbb5fdbf01dc3e0e04e59497800821570e4fa3dde2040bf98d621f25ea7e33264ee3020adf17c0235400845c9ad7a0000004d6f6788e63fc0cdb2c0df533e8e30003e8ac908f848640000002d654dc0b87f80004b68c08d4fdbfc01fc054545ee229fe0000099301c171a18)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part36_6 : Good [6,3,0,0,0,5] (slice [6,3,0,0,0,5] 6 2) := by
  apply of_check _ _ _ 70 [(70,0x928940024a25000928940024a25000928940024a250009289400,0x1658fc335e6fbfb28402fc2a3d6b7816d788008857acce2bed2bae2c78cee9746020790201f9541253ff083d00f18191dfa0f1dfc8014de3137a8a2573c0298ef76100c68069400077586c13c825a200168697d637c0f134002fa57bada044e1c013d94f2f2fc0e696000ba9fde5da6803c4000052530c24eee430000147336dca1948217bca5ee89c7a072d000045b990fa6f000400000872ba45881f2000ce4e320f21b82ec0046edeaca527088d000000131e7440224a),(73,0x928140024a05000928140024a05000928140024a050009281400,0x2561d53481952703ad8290664eaad78a0a97c0371a60c65ded5956e000b9136601963067bade2e81d817914e2d78039d047a1d820fe5000150cb5831e331ed860479e5d556e9b0b1b70219ac6c8afc485982801d389589bc8cd550400a846afea3ea06934000fb02459c310a1f0006176f1db0e4d7f0680007b78a74e1eeb74400006b70afb677657800002b5035bbecdd6b0003607e420e73802b0000004cd8c1166b49c0000032dd34c5f2e480000708f62a5ec5273016103dc007118071a80000846ee40f214414000022f2b37096d22c0000001d395a16e5ef0000005f77b8daeb1a800000293c1c6a2fb4c000019eb9cfa56591a00005073dc9d4471b5)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part36_8 : Good [6,3,0,0,0,5] (slice [6,3,0,0,0,5] 8 2) := by
  apply of_check _ _ _ 70 [(75,0x928140024a05000928140024a05000928140024a050009281400,0x3b013647b288fa1e600f306fb3542ca588b00007b12737bdebb818800001bfc29ce2a6bc2b47f14d9b996e90abee00444be7148dd511118001d06488ee4457c1c8003e2a7544de100c21017a4637d5aa23967ee0001d759601da62a7e40029be455d12072555800006049d61fcc2110024bc0a75dc5199efcc001c1a2f623ce747490000d52bf6200a0e97f8000008dabceeab6480005b7e6e6f54c182cce0000039071358e4f6e40000062ed6789f9719800000034332bd4a9bc0001b1ca3c9a57f4dda00000bac06baf9b9e440000f047cc26aff26c0000000381bb86ec45d0000096aeaf8f259eb80000001551cf304875c0000002ff889ceaf44800000006230ce373ae),(68,0x929140024a45000929140024a45000929140024a450009291400,0xf4ce18e604570361be8ab89f39c96b0e13009a39cb0d77f21ea3f1d5cd85283dd8f10b4a6edef80a823130015228d3d378ec0c00dc7050db34a9a100491a1de3420bffef0006293e2cb8ad50911414f18b3d0d71b600194930c6471539400000f9f5627a2fb10001b2bc7e929a1380000082303c8d50f200003c90d57e2a9b3000313ab04163779300020696acd528e1a00000d5c2bbffd19e0000452d085dcd2c900000e0a72f4c178900000b03029b2294b)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part36_10 : Good [6,3,0,0,0,5] (slice [6,3,0,0,0,5] 10 3) := by
  apply of_check _ _ _ 70 [(71,0x929140024a45000929140024a45000929140024a450009291400,0x2712a7d081d16d724da2a504071995378403775f6eca115a49aab2b0f26bfe29b338680083772716f2f21b50012cb3be7b18f74a400e2f3c2567c7075f00a9e5455e3961e032000117d6cf6fcc4b68000b5be0c862f6d5fa01a18bf90f1cac7274000313dffa258172900000b904cc16cf114000d70294ba3737208000000497bd662d8200df9d5a485f13eb02805005b8b478ddcd44000002a509e44ca558000011c9471bb1dbe00030bb4520412dd4400000036eae5b04f23),(64,0x928940024a25000928940024a25000928940024a250009289400,0x368afa7a96fc67099c2efe21f684700900308baf94b257fb7b37fca2e50c620dc0492349b2c7a1e006d1361043e378a9272ec1833a5340e03bf9d617585c1be7019c5801eea8e697045d96aebe31bf44e12e8669ba7f7a70000703282d2aa6e206670e43bb5a0920014b0d31f950f6740003fc3385a126920000ec0637d6813c00233f8b334c1254000113567520df5106ac87bcd16da7bc00253f218b23a7db009e531a89139a9a),(71,0x928940024a25000928940024a25000928940024a250009289400,0x2c05429d00b1a95e101160378646292dcbe001177be4728515898098f6419be8911cc14ee497696c83aa86f5000029de0a1e1b12520088aa039a9a48e1b800607dff55463ad740003b6f5f4eb7d988f00040e1126448dd75000032d41e25afe777400013883d82a856bf000013b8553d0349500001e83294ad4258a800000669fe3a5a70bc002fdc97f7f92655e8000057e3162a1d39c000006371277635c4a00000f58ba71f8eefc00000056878dbcfdc800000e6c91e2f679c)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part36_13 : Good [6,3,0,0,0,5] (slice [6,3,0,0,0,5] 13 3) := by
  apply of_check _ _ _ 70 [(65,0x928940024a25000928940024a25000928940024a250009289400,0x17b9ae746252872b78c1c03d1fe7637a980094f955617a206f1bc54540129534066f7d7c4985c2ae2d012bcd1cbca7d69b8318a55bdc6e548f8522b2a297bbee946006c43538467bb37000fea5beb8c226b007f31fee4d130d3000a0673acc39b3f022dabb00f47a3c0d00076d7907f6eba50000e172068b9cea00d097c98f8787600000184550f5404fa0002e9345f63a707801f9992e352fc7f00000e4761b50c308000008e3752a7b1b),(68,0x929140024a45000929140024a45000929140024a450009291400,0x1657805724f9323b0130504094c353cb1008df3ad5c97e2dfb97a5c5621c25883b78835813cfbbdbf21c00d15c58efb17486d000b64c623c2d2a8c0e41d3631295a476d0280f06db36eebaaf09cdd32c2e19672bf07d7f444f503d67300008e7841bd14b87b00013d561320a4785004a4cf7e2039e73f00071102b2fc3e38f00043f4770dd2db8c000060808d1d5aff700012d9417d98681c005c4f0f941efe32b0053b4e5b975eca680000005849bdefe1a),(67,0x928940024a25000928940024a25000928940024a250009289400,0x36c4cdc72ebfd5cce8bb7ba47d915e68402352ca1b17871cec4179dcf44efe77f8d5a14935391b62cbc0004e3f1fe6dda55009204b2748f9c57846d652f9cebb2320e81bb9412ea566b05c00271002ecaed8df8016ce9747ac0fb4f40003d209a5b9668f00056d1e83f9c4f2907b535b45599f799a0000017716dd65868000719e99e22dc4880053a65f369ee6f50113e097d8baf441a0001481db55ddc2f800089dff9268167f00000c0246e8b01fa)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part36_16 : Good [6,3,0,0,0,5] (slice [6,3,0,0,0,5] 16 3) := by
  apply of_check _ _ _ 70 [(67,0x928940024a25000928940024a25000928940024a250009289400,0x25a22afa4881e6f00944b82a35bad873a0283313c7b16c73e4cb297a439bf5636044b0c8f0b548fe7d301f81fc2414be125600157ec7b31995400029aad3ec632cc6e0172d6503c4dd9bf9000e02ee1fac9bbc000c39e6ced9ed6e3400c0c4a5b452301a8000d2c69b76424d205c31da62e3f8d98200000edaa2ce1afb401ced9b522a6fde08115f3f1c0663fe0000000265a9c738b1200032f7f8e69dd2c80067f52cd5d7d5368000009c4205aaaa7),(71,0x928940024a25000928940024a25000928940024a250009289400,0x3057cfa4c3134438001c9e4b1bcb056ad6001df2bc6ff3d5a86c1bb49edee810bf518e52592edee58d0bf4e051548289b6fbf7d800147ecb34779323c1407e1da42741255566000023fe3c327c9ce00000cedf415c3040cc0003cc9d48a601fb98000bafd301fe81b5700000518887518523c0000019023d6ed70f2000673bae2749708300001889baee5a795b000037b21622871dc50004f3fd89b1958d2c002e484b0ef8ecd8c800003dafd7a8de498000000243c9e0544da),(72,0x928940024a25000928940024a25000928940024a250009289400,0x9258e60aa614bef3d7000f8c6545aeee6e43000d3c78d6f3ae112b159e895879f8dc1dd4042e74f945d9c2ab0d0116cc4ca3b5ce2d33006ec7f4c54f3ea744004237ea3b790b8cd5000086db2753e89cd30001d84d72a6ff920400de23f9bb2723cfa5000115cca7d25ea0d300076bb5e9b8f6e52c000003abb07fcdab3c000001205e4e1ef5030000642d902f00799d0000067dec5099d7bd0000009de4ec154963000111a39b20b9d77300095f2f3c1be87c9f0000af96199ebb07f2)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part36_19 : Good [6,3,0,0,0,5] (slice [6,3,0,0,0,5] 19 2) := by
  apply of_check _ _ _ 70 [(70,0x928940024a25000928940024a25000928940024a250009289400,0x23a4452e9026fa003014937e32e4cb9600c00b44ea405db6e9cbd3f9a2537052269db1617693f9ac9aab74c000b79613fd2d8e0cc05dee994fbf7e41950321884e7b2bab1130014327d8fdd790013009df3c2dfc7dfb2f0003d97febcabc8fbc0003d100fe8fa902fc000253670c5478d4d0011a243e0914f34b4000a3b917625e2ba3000250df440dd197500000e9ed5146448b400002779ba8952073c005d9852ba1d4037300005145c3874619fc0000024a932c552e2),(70,0x928940024a25000928940024a25000928940024a250009289400,0x10ca00e1477a1ceff28dcc5eb067e0475fc2494846d8c6011a7cb4674f6c71759b2db00719f50b078eadacc013fc737a3ca0c96fc0146fb2a0f1d952dc028c908a046e112d10004224a8f1e0b3eff0030e86680153d5220031ed87d760be4d50002f5cdb03e6d94dfc027b008d6d9fb47080003b8c15869d8548000001d6d772e5893f00004eedd4cbd7c540001d4a3c032fc345c000006ee58900540fc00fbc6c4e2a409b3f0000ffdb465ad2bffc000006ed7b85f09f4)]
  decide +kernel

theorem group36: Good [6,3,0,0,0,5] (triples [6,3,0,0,0,5]) := by
  apply all_of_chunk _ 21 (by rw [triples_length];decide +kernel)
  exact (join_chunks [6,3,0,0,0,5] 0 8 13 (join_chunks [6,3,0,0,0,5] 0 4 4 (join_chunks [6,3,0,0,0,5] 0 2 2 part36_0 part36_2) (join_chunks [6,3,0,0,0,5] 4 2 2 part36_4 part36_6)) (join_chunks [6,3,0,0,0,5] 8 5 8 (join_chunks [6,3,0,0,0,5] 8 2 3 part36_8 part36_10) (join_chunks [6,3,0,0,0,5] 13 3 5 part36_13 (join_chunks [6,3,0,0,0,5] 16 3 2 part36_16 part36_19))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part39_0 : Good [0,9,0,0,0,5] (slice [0,9,0,0,0,5] 0 3) := by
  apply of_check _ _ _ 55 [(66,0x49249249249449252409292001290000050000000,0x4188b4121c6523f0005504ec251b79fc00119dfb56e5d87f0014a6fc6a1514ffc0edf08916a3dae7fc2b91a2545e2c65fc00022f3a6717b77f000e62dd61a048dfc001732f7e07817bf001072f091e07d1fc0034eea19ba70c84093fdb6014a02a950000009574457ca2c00002c26c7c967cb00008f41f17cbe04000007133f3a6071c000097fd32796d1ac00002d934da6f3aa000008bd3abc9ba7b),(58,0x49249249249449252409292001290000050000000,0x228f73aca0a5168300065d3c6b9d8800b991b81d1f5007035666eca6ab1dd9b3f99f5706201f3e15a11cf990213a2c3f7b830c058645464200a0800126c6b12ca9c0817a8e0d6d0188004871926664da0004ecbec0be7cc00163ed676a42a00004de4077908c0000ed8aba8e2a000fb8b457c6b28085065548a4863003f15d3ca670cc008c3010eb9f52),(64,0x49249249249449252409292001290000050000000,0x2f564712280537c00000ffe3792790700057ca04f43cc4599c55db2ec85f7de0011536987fec0ed001a0415af038925000003d9c93153910056402f03a7f6050010bdb3020de1cd04145d2b85126c5002f4b0922589d61200012f6b4bc2b91200151e260615cea7000295e55833b12700001e0d608756b200000535691548b200001c9a12b5b2fa008045e4379e113a0000a7794ea2b057)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part39_3 : Good [0,9,0,0,0,5] (slice [0,9,0,0,0,5] 3 3) := by
  apply of_check _ _ _ 55 [(53,0x49249249249449252409292001290000050000000,0x2794b86e29f0006047ff9aef6a5e61e29abf3865d945aab16b2529c3f313618630076471d8598946f3225fe2ba0801a0016b634322cade445c4d1bc3009c018a4c54085c0f697e15300b0fbbb8b28307a34a06b55b680bc890c2fd337aed699e8bdd33000a8c08c258d80075a6b460b4cab5d0ddbe3ff402aa335bfab56),(60,0x49249249249449252409292001290000050000000,0xd9f9d9f4d5558f01241bc3744185f000084cac01a4f3000e1803ac8145300f9b131c4c06c701b032efd1b08ef00b099a6525f9f3016ebc9b133ebf300b21f4d1afb64f02033d53ea9f60f0034602726ec9db991b178c438c5fb002d054be61c332001da97378b459b002184f61f70de2004e19ffe1c49620028bd99fc0fb220002fdd851e3a9b0000234a3057ded),(59,0x49249249249449252489292001290000050000000,0x23e2244785a5ff9d2f3a7c9e4477f0074733cc46c57e23497e5f11207fc00ed6abcc73fdf81d1b2a7b43e47fd56846cfe4d11fe0546f2f532184fc036545cfcea9bf8004d07c3de96b00003491367eb3a8032de7035cbe68000b20d946ce46a00450915d086ce00001ed7c92e95080021c611509e3e011c3cd5b2a8d9600000383e8eb8bb)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part39_6 : Good [0,9,0,0,0,5] (slice [0,9,0,0,0,5] 6 3) := by
  apply of_check _ _ _ 55 [(56,0x49249249249449252449292001290000050000000,0x943acdc10702000235c3d6b0a408000550f38de209e3057af11e780043a3a7a4249200ce28f93f14823cee1bd8926ee20169dc3565367800f6873e62a6420298423a8861ba00752ccec2aef38d87b3266dd2730001d5c13a9b7a00013cb909d563003344628fc363f2a08b7bd9a4e30e456d9a3b0933001857a16ee3ac),(59,0x49249249249449252409292001290000050000000,0x1e923b338c5cc4001e22fc25060f000ac3d7b445b9f000686c33531406044ea111d064db40008ac94144cbd8076ef13de9a6501308d02655f4c46cb0ded769e640640066122acc897b80000c4a69337aea03dd31306188fc00006690b2b9864054fd8051b4a8c801d20e1ade5a0400176e0226945080004aa602c5348400422fdb70273a0000461f821a61f),(56,0x49249249249449252409292001290000050000000,0x53eac9611e7b501d4bad953a3f000154feec727b9006575ba8f96000b275db01af6a50b1ff1b762ddc9f9b88453eeceff05042de4e361330185df4febadc10083fa1d3e3b59fb7f4e2b8d9046000daa479472110000999d3197d9021b3f91e66fa600fdf0ec6be47100d400e58e73f400010bd8b0e00400010772fda70b0002bf6f139f9a)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part39_9 : Good [0,9,0,0,0,5] (slice [0,9,0,0,0,5] 9 3) := by
  apply of_check _ _ _ 55 [(59,0x49249249249449252489292001290000050000000,0x12db294eb234d802836427baffa91551b30087bc7e6022d0db778426e4020953f3bea5bf8400d0824c2bcc3001077aaf62d287249c29485b12fac06f7a1b96090a48000043955568b1002290ea65c4a2c00009b480360dac0000037475a37100014facd659774000233e21cb3daa00ad7025f12ccf80056c8d51fb1ca000000ec50933f1),(59,0x49249249249449252489292001290000050000000,0x64c45c3c87bee01007120c7a743096fd22a448da0480030cef76543b48093ff54a7603d900059decfebe0e23128ad39ddb651000ecd4ac072c088010d1ddb279692004d60193f249fa000939fcdc70166008682c59de3128000ae805a77811802cfa2c5b29073000beb4297f41660008abb3e0b2c8d20d5defcc51845000266af18cc6dc),(57,0x49249249249449252449292001290000050000000,0x61445b476f8b804a378930ce0000356808b0eb3f86bfe283a54a86400a931f283500c0e8d7be98174580c93cd37689c940023e99e2f493bc343181fd7278ec16c0089f8980fa02a514accfe80d0e2ba2be45765ec000617ddc3c6a434f60ee50c11e722bf01b6172153800dd697c621dec017c9edcbe73e40001a9200f3e29)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part39_12 : Good [0,9,0,0,0,5] (slice [0,9,0,0,0,5] 12 3) := by
  apply of_check _ _ _ 55 [(56,0x49249249249449252449292001290000050000000,0x498f86135404b038c2306fd0bd90012d8f6a35779098caed7d9448fee9f660a84c67f00324c65d8cc210093f08ba82d8f00ea01616700dd12307f9eae6abf00098775b5da8a0016ed390e4c3000b54266e9114500003eb36561d2002092930c2cf6000b4a13d30c6a001d0d65a9c474000009893ee99d00249e8f413969),(55,0x49249249249449252449292001290000050000000,0x2d1d3f3ae72f6805c8b29e5dc5f160ccc33a8813e11dbcda09ba24411a388f632f028a1baed2b8344dda8c5ac46841060539acfde1db3054baec7913fb186edc8567805eb0018c964dc43c0001259421cefd8025f0296f3539806b3d61d03bc801a29995f18d06005272ff88b2ec35a676f6a2f60800005701a2cba),(56,0x49249249249449252489292001290000050000000,0x55a4d1569d6b004b0dcfdcdaf50a2e1c26169d930987abdb7778b00b8099d719b79011a80faf8cfda5b7b7ff440be1900f05bd5cef23a400a46c3f0296660466260229e3e70009ea36d3250706130ffc027aba000f815a99eeb2001f95cf6edd470028763959c552006ca8717f7f3b144999b4e4871a0002334ee0bba2)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part39_15 : Good [0,9,0,0,0,5] (slice [0,9,0,0,0,5] 15 3) := by
  apply of_check _ _ _ 55 [(61,0x49249249249449252449292001290000050000000,0x75e8d5022b03800034e13c850139000ae07dc9c70f30005c99b7f72832c025d5e55f63a2bc00001983f60dc0b002e6de7c114c2400015e0d27e0035ac5abf252b2c4864066d7be39268d6600014c5bb6840ad00039578dfd0746c00000d8da99e7660015b9346af12f3000ef26f40368ed00009b3b461b254c1a7a51a91d6e5740000023a2f1b138),(62,0x49249249249449252449292001290000050000000,0x3ed76e00f08c0050bbb9bc3af690006ad569a1d727c00012c2f5365fad0000fa1abed1e8dc0066ab235a66d7d0000d6794edea50c00164b4b6f5543900306cb32df4bb48000155294bd50b2a166284d49bd4ca00122c089be15ec200002fbda6d2d6880000294d9db50ec00024f3013da99a808b79a7aa6d5830000311fc21ca1fb80009f6d7585828a),(56,0x49249249249449252449292001290000050000000,0x99c263272c8c005f00eefa425903b4282f82c1ce15ce02fc1b91f600b1d0dc3f11bce54be3307462321b221cebd8bb3898ac9fcf6bc8fb0075d0db9997eb0787d2882341260000e21c6e6a7b0013226c08123b017a78d5db74530260e234d814130030350ac972e6330e96f638c69a002e4a44c2795a003f274f3fb7f4)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part39_18 : Good [0,9,0,0,0,5] (slice [0,9,0,0,0,5] 18 3) := by
  apply of_check _ _ _ 55 [(58,0x49249249249449252449292001290000050000000,0x808e53273a3205c005b002860e9df02ca094812aad8c12c2c878f61a730074aebbea7101c0d7f530ff7bff315d8d484e916f8c217f21494c4e7b078d1c6233d4adc1206842f3bb86200007697df2996c0413a3f223da3b0002c1756c267c8000176faf9e43b00d0d12662143880037a738d4f8b2000b846733597c8008fa5e7b53815),(61,0x49249249249449252449292001290000050000000,0x11313f1df6306013bb1abab780c30054dd8d09c18c1806437914c8fa28c031721f26daa0c60152c62cb2316c30020d6aeb1778cf807d95cfd556eb5c0149431163a88e64d1f27ee1e269e2ae25b44b7d537b9000030b4e79921ec00f82b589ca614400002aa4887cc2b00004ffccebc9ed8007fee976d05688000917c8780c36400006aecf7cdc41),(64,0x49249249249449252449292001290000050000000,0x417cd06c09e4bf00020d5e85fd463f045acf0024527e3ff01054f85211fbff0084a517053a037f00126362f6377aff00004b9d2f1c777f00407a80a1c9f7ff1090d000ccd54c7f0001090e9ae22b1400053d70037ccb7c00dfe7ae6a8342100000ab4f2d1c97f800002499915ef5b800f74cd9660f50b40017ae88d5efe01c0028a7f0d47a01f0000105e3a6eea9eb)]
  decide +kernel

theorem group39: Good [0,9,0,0,0,5] (triples [0,9,0,0,0,5]) := by
  apply all_of_chunk _ 21 (by rw [triples_length];decide +kernel)
  exact (join_chunks [0,9,0,0,0,5] 0 9 12 (join_chunks [0,9,0,0,0,5] 0 3 6 part39_0 (join_chunks [0,9,0,0,0,5] 3 3 3 part39_3 part39_6)) (join_chunks [0,9,0,0,0,5] 9 6 6 (join_chunks [0,9,0,0,0,5] 9 3 3 part39_9 part39_12) (join_chunks [0,9,0,0,0,5] 15 3 3 part39_15 part39_18)))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part40_0 : Good [9,0,0,0,1,4] (slice [9,0,0,0,1,4] 0 6) := by
  apply of_check _ _ _ 10 [(69,0x0,0x24410c5379595f514f4bf5ead39a60ba0ba8761e95d22ec1d00008fdaebd0736b280005004d9ed3819c6000880269ceba5e330000049f72d47465d0000018260358d62cc000067f87c4162ef400000132251124a9a),(70,0x0,0x30843d9f5c77e676b16e1c673aa419151e00123e3b3fe092acac00651668e6cec5d960000eb3b60653256f40002786d6cd773cdd0000a3ea549de615c000002a500892a869a0000007005b47edac400000c73e81e85c27),(65,0x0,0x24d01954754337e05d6b1c0b863a24521909196461e829814686924f4c45ad80053323a0e16923c00123d24dcb21dde0012d58847a9873b80003fb820038f3f40000a3341462461400000022f9919aad),(73,0x0,0x2427180611c7c8ff5d7c97edc6763e31600cf405547570841e08001e101a18d762a4000007bb29dc24b516500000019b99969bd403000010fb6c58fcc591000000b0f4537401c1800000028f60c05eb80000000000dce68003b),(69,0x0,0x3d537c2093e45ed2b803e50f48a51012ea3008ffc7dfdd6b35f98000bcc30a8916648c000abe60444467f34000218f1c8be3d173000029bc7441d95b980000c6ebab58c3968000000620dbe6b3c6000000004037e5424),(68,0x0,0x496609835511e765956e365d97e9ab81c0a197b2e775ac7d8100c58c0662f9afae00002809d24795a701000658adb1598a8e10000147cc35f7ca7e0000009be0b8aae3400000334d5f2c947000004d3ca2ac532fd)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part40_6 : Good [9,0,0,0,1,4] (slice [9,0,0,0,1,4] 6 6) := by
  apply of_check _ _ _ 10 [(72,0x0,0xe5ec13fa22a6488a260182a5b691e11903c2e854bf4f39d0180004d2e90247b24d7e00001751d9636553ca000024dd97fc4a4af10000001e3921ad67ff00000009b176927586000000358052babcad00000000a19651cfdc),(70,0x0,0x85be698498123155a408454207152ee35690db267d3308fe3aaf4004e3174065b9071900002cfc3618145650000518c3fa87dc7910000684a9360a82c08000017654e7198e4100000006532b7ca4540000000661026eafd),(71,0x0,0x1240c3de07acc1194b6c089fd938efbd0486021214d51b5daa786c0009938661cf780fe80000459a9f503622600001b7e2039f3b030000005291eb8a5de060000002b8e59c5b51400000076c8f44587080000008db63377e96),(72,0x0,0x5cbf82a7664320ffb9ca597f37e223ae2210129059f776c11eddc00026157ba233c19ca00002f572faa8f91ef000044f494bacd3ef60000014f4394bd40c400000010c1fc99b518000000018cb77bfbff000000000625463a95),(75,0x0,0x258599d41c5d7277d1cc7d732396c85bba70006896306dc9c565f40002dca2a39486eb9c0000000aa04c8ff722380000420a22185b69e2000000047562dc3fcd200000058752db488ac80000001478d40a5fa9000000000019a31724e),(68,0x0,0x240d563e37d9bcbc964bfc63a5d0b44e08094d3acd6b8c5d200624ed81a602e30f0001e91ffa203eb340000d791457575fff000001c9c3ed7d348000034bd158984ea400002e6a46454016b000008d7f19d0b6ab)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part40_12 : Good [9,0,0,0,1,4] (slice [9,0,0,0,1,4] 12 21) := by
  apply of_check _ _ _ 10 [(68,0x0,0x1880e605a63058f85f655d411b6153aa07890c7eb2e6ab89b0026e4736bf215d5800010e11621bd2cb300000c455727e099d00000ffbdb0f5a8aa000001969237b794b00000171c63dce6fe0000000e1ae6074e5),(71,0x0,0x1df81dd9dde36bf6ae7f21ff0a2f39d6a01a8b0dd992995730a000016c3311e8aa2c80000f91af3e8194208000028db5000aa856000003efa8676030c000000bb2c7e30ed9d800006e6b957c23e9a800000000412c9fe07),(74,0x0,0x3e598f99b09cfca3a2813db9b546968c4f30000072cfd16fc1a5cc0002f6979b887709730001e2bb1e68f39ab8c00006c04beac8b035a00000ac4a9802462bcc00000519dfe15d941a00000000bf44721b82800000003dd83269274),(0,0x24924924,0x0),(0,0x24924924,0x0),(0,0x24924924,0x0),(0,0x24924924,0x0),(0,0x24924924,0x0),(0,0x24924924,0x0),(0,0x24924924,0x0),(0,0x24924924,0x0),(0,0x24924924,0x0),(0,0x24924924,0x0),(0,0x24924924,0x0),(0,0x24924924,0x0),(0,0x24924924,0x0),(0,0x24924924,0x0),(0,0x24924924,0x0),(71,0x0,0x17870b5824cc6c4faf5280af8d2bc09836a3000f40267efc6b21b40008d8106445c1e18c01c95992202c1d23980001174eea62ef0b300000471c175ebf474000000bd39cb3bbda800002e3584856bcd9800000032248ced1d2),(61,0x0,0x169488d9f62fb6d1a98036245d175d083f212cab8411e0003839b9590eca406c7406ac8ccdcc03bd7fefb7ccbca000d1f08f1fed13000c1dde318aa098000015c42e02ce2009778111a21001),(66,0x0,0x97cfd5a46feb97eed610bc642413ece122eecc9c71d4640bec0b086f2f463c511a000072c4d2ccaeff8001e25e6885fbbc2000021844764588e00000258a3bdb3e4a00000034a93c2a70c000069c5142027f2)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part40_33 : Good [9,0,0,0,1,4] (slice [9,0,0,0,1,4] 33 6) := by
  apply of_check _ _ _ 10 [(65,0x0,0xa7069342fa7ed50e00c31fcbfe17ee5fcaf2d69db1ab686b8267791cf58ad9940007ac2871b9491b400203f10ed56f7930000eef5e09898b78000031ec5ce520b400005ac0e1fb175000000231673cb38b),(69,0x0,0x13ee8fe94d944b4b90ebfadc5f8a8b69b3014d0daf72105f7f180021a0979312388cc00070a95618f3c4460001d5b8ac8e821a3000003fe84e1fbc99800020e6f995030ccc000005bb5bbe3af4600000014bc78d5c8e),(70,0x0,0x1fb770e23b8bc56a6c12d845e015e73c002bd8e1cd07a862860003a5754d390e6626000006d507895b31bc00002427f493fd7de0000063fd38413e6f0000035a5da63a72c80000006f2027b8dc3800000002d50c88d0b),(68,0x0,0x7cb5e47d632dca1eac72526609907bd58031304db04a1eb27400102c62103ad22e70001ea86f975b03d50001288c08ba903c500000ad3932c0dc9900002a50960d95de900003013a68abdbba00000006d586b26b5),(64,0x0,0x8027e75f7f6aca91ac8d23bbffd2ea7b449dbbdc016fdbd003e71f52c5831a80000a76913252b7900125a5f5a80bf11002acde9dc2a84cc00001cd1ca9954fd000019122102aae5000001737a72a1eb),(69,0x0,0x2a00e5c7a4466a95dd9480a277b72a6607c0024ba4006d537b970000c1279f35c1ab68000811c519ee7f0540004e86a692da156f000003354dfeadb008000156f6d2a5cb538000000f105f62a28400000017d1483190d)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part40_39 : Good [9,0,0,0,1,4] (slice [9,0,0,0,1,4] 39 25) := by
  apply of_check _ _ _ 10 [(69,0x0,0x20764870b0418bac2600bf3b26c2f854c62fc28c93158da95ab90008c674f422d7f8f400038253f12a4fbcc000208b1888c3967f00000128d971a2b7f800007cfd0a8e2405c000007fea91e7a14e000000025d34727f2),(70,0x0,0xdda9fdea67b0341e7b4272eaaa37a969300284382ec97a709fc003b9461d053a75af002fb900583f893d1c0005ccda2ddb9220700000148e2d958e98c000021822c040ee9e00000032f9f2e7403c00000026784007186),(71,0x0,0x21d2fa32a821fda09c086d18f9676ef2c430011bbad3d0ec7d8d8043e134218ca709f7c0000baba9807d365900000014813d9917070000020b51d44353be000014a588d9801ab80000000b1104dce6e8000000006e16b1b72),(69,0x0,0x242c24d6b98c3f8350c1f5703b43ed1f4f000fca1b3ba8e16758000389b469ad40f6800049917a8c72d2fc000159e426644a3fb000012da3005e67a580000422e198bf4eac0000000faf751140800000722bad6a3163),(71,0x0,0x9a95fa13cec4f9df240423f20415f96c2022b0ef5c62ed9bd0e0016e4e6ee1c2b7ed80000aaadc77ad2bbd800067c139eb31167c000001271d5d49d4740000009ea6020e51b000000017396fa89d3000000068f8e88363a),(67,0x0,0x7d2bf521768afc734848655243f7b68f30009ce3f1a99130540509a1943cb1535cc004fe7e0aa04adb980055680f3c285b7300006a342ea34b3e60000068fc12fdbacc000002f18e3d13d9800000f9734d2c4f2),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part40_64 : Good [9,0,0,0,1,4] (slice [9,0,0,0,1,4] 64 25) := by
  apply of_check _ _ _ 10 [(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part40_89 : Good [9,0,0,0,1,4] (slice [9,0,0,0,1,4] 89 1) := by
  apply of_check _ _ _ 10 [(0,0x12492492,0x0)]
  decide +kernel

theorem group40: Good [9,0,0,0,1,4] (triples [9,0,0,0,1,4]) := by
  apply all_of_chunk _ 90 (by rw [triples_length];decide +kernel)
  exact (join_chunks [9,0,0,0,1,4] 0 33 57 (join_chunks [9,0,0,0,1,4] 0 6 27 part40_0 (join_chunks [9,0,0,0,1,4] 6 6 21 part40_6 part40_12)) (join_chunks [9,0,0,0,1,4] 33 31 26 (join_chunks [9,0,0,0,1,4] 33 6 25 part40_33 part40_39) (join_chunks [9,0,0,0,1,4] 64 25 1 part40_64 part40_89)))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_0 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 0 3) := by
  apply of_check _ _ _ 55 [(64,0x49249249249449252409292001290000050000000,0x7c1a3b8ae9b8000015234d7c07f0000a99e8471b5984000031f62b8655e2bd9e9c203797b722000048c121be18ac001c343683c8b96200074f3a4115c7c20003471769a569d40001395b249d8c42000001f7ec44b1fa00001291492a355a00001a54ad0f53fa0000bbbd41943b2300000198d6607b8a00000cb2f7b0f53a002ac9c5389d04f3000000e702fb7a3a000000397a55d92e),(57,0x49249249249449252409292001290000050000000,0x4af4ae1a4ead921547ba0f6fbd3e0116cdab679e39000bc449bd440dac5ba0588c47c84164deef44bd4880c6ba5bee998bb3d9d9548a048b381a15f33ca19ba400da83c312ef8200428a45077c320081f67e601a00d2bda7cb47c1c140020580d0691cc000965bacff62200021583c41da300065b599a9121400350958b25a1000b641d2b157a7),(58,0x49249249249449252409292001290000050000000,0x4a368e0b102c690013938158dda54000231ed3957700012e95237ea305799cd49a8403b10101615ae8d53c00fe6fe6cae36c00014ca6906e5c1410d9230e16ddd102b2ef52f9ba0162929946cab0fe300012a881b14d980199f1bd1d603c0000d1df78fc284000d671268a059004663d8d5a8ccc018aaacfa4eb5401a4504b9daa3fc0000115a86c145)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_3 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 3 3) := by
  apply of_check _ _ _ 55 [(57,0x49249249249449252409292001290000050000000,0x13684a3e8cfd3a642020fdf2e92480005401ffe502b0007617c88149885e0a3e4eb1b538044c23d162693c0000e25f4c91ab4b7870a960bed7009e3d463a8adb4011681a4fe2c3e0003b46dd9b9d10007c2ffc953e5800354ff8c7ad740295e5174b4fca00003e743a8c3e005bd5c2ec60e48021809633c991003b5c30aed460c000019198b973a),(58,0x49249249249449252409292001290000050000000,0x1fe36c851a81ed200a4bb335720e4a07d34df41263d20c2fa2e355706f00299dbb118e16800031a880b42708017f2bc99b08b806a1f70e4ff1b080168735d0e67e00002425efdb670800008c5da05f7300d5a8dfc7a438c017c5edaedc7e30000aac341e8b8c01c74c480ea023006cfbcf2db8fcc00071b97a348fa00173a70f7ed88c00000bd65d187c),(52,0x49249249249449252409292001290000050000000,0xa23da23d91ab006242e6c7cd456112ba73571d193be8b048e3204557ec9b662f0710d276c765b3b09a94cc91bc35a8fdbd92698f3308471969d983a9540f0cdea40491f0777f820623b49155af81059ebaade49d00280a1e653c1021198ac14df10042b0d4239a6004ee201afd9c02af0061fc6c0000ee90b924f6)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_6 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 6 3) := by
  apply of_check _ _ _ 55 [(52,0x49249249249449252409292001290000050000000,0x3d4e1611c5e52280ca196ab2580031ddf8debca7aea23ce66d3803138ef7f4a85054fced0170729f134403b541206a0d363967f0725f38fb165c79159f78e4ffff8a2ab93f6c0200c4fe6e187e7900095559f7bdb0b81875d101220fd9fe367e7c4001e9d5d09b9300ae24d84014f1ecc6424bc74200019b6030ac0),(51,0x49249249249449252409292001290000050000000,0x62d4645f549f81aa53871f17ba688e3a0637ca08e65ae7ce8e40c0eee47220e2e2eaa5cee2e900592508e57cb2131fc989f55884abf1f0615cc400b3ae83ac38003fe7412f9d0b66e4849e1082c21d77d711cc1869f445832380041e89e251c00c3e31b1ca302d2ead52159640ef47ef46d4133c2b37dee359),(55,0x49249249249449252409292001290000050000000,0x194788b7c7205c241bc2ad9285986e82f0d1e1c15060affc1f807fa130cbb67be9c74395808dfbf5b78010c201acd3d5163d412e917c860132043b7b636c258e13de9806302e96c508380cd0002f595fc5bf2003a309c6e09d8000153d0b3369001a261c869df9037fbb245436dd4ec25eb7c956b80007999facb890000094ed47022)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_9 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 9 3) := by
  apply of_check _ _ _ 55 [(57,0x49249249249449252409292001290000050000000,0x114303480b003c400395a77c1665200f2a37615deb4017e2272064626002343b78089fc4099f506e787ee80003cb9e7dde34001796458514ccf2367bc7d17b190250bb0fa2ee80a00127fbdb8ab3100010521e03c26000b2df0c0723d0002c714587d4dc1b957d16af05b00003aebceeec2b003a04dc3dc2bf0036cdf280d1dac000bbac1393b15),(54,0x49249249249449252409292001290000050000000,0x3ae90d8e5b4c310d897465661383f06f753908ba037627292e09cc878efa79f56ce004b59e2717c24002c53bd27acf1904bb766b6700401b58e2f8d8b02094948ff6740000ed1b6ff6a00375edd384f57001a1b95054d2d1c732f3a42cac817d04d30c0f87016ee5bc6adb8ab15dcade04ecf23a3900e4ede9005627ce2ab652),(58,0x49249249249449252409292001290000050000000,0x67b1bfc6c679b300125f738e96ed400584ded8ce3180e569c99fce55c409a43dd9d2d405037ea987e68e3c40001ad8e120ad95fc7cf326cddbfe596f9454bc3349002b96f6a7cd63000195898c88f9b0005a4921ad5c4c001261f3bdf687004bc3d2ef03ce8000a23ffc70faa004116e62f5e9b000b83e435f299f00168c624a6433c001c6be91687b1)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_12 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 12 3) := by
  apply of_check _ _ _ 55 [(59,0x49249249249449252409292001290000050000000,0x33c69e6ca0d02e4001ef4c6a92b04803037ba8380ef74778f03c45b70e7365e23d7c30ce0c043b6a4fe4bceb00000e25f56ffc90075583dabe745c02a400a6aef029400123d767672d680002e4f80aa9d803dd5984ceb1fba000440c9d399294005823fe79f3010000a492f33f2e100072112978cae8010138e8316fc7802463d68fe38cd000000ae0535c9a),(59,0x49249249249449252409292001290000050000000,0x11069d43882f0031b68216c9c9680039d182a1a245011471ae3d7353803ddc76781adad80105bad73434eb00012cafc84422f0063c0be1051d08023f46279261af7ed35f76ca2160480041d10230c5c400004a401867c2a07f4db3d5b097b400016799af2a8700065746bc2957d00001b211812228000925e39a23fc4004235a36e3bbf0000360456f4ffa),(61,0x49249249249449252409292001290000050000000,0x5274a2e95d7b700013e189048b624000e092c8ea9c5400d593cb4d80281004ad2279b65ffc0008754e88ada784000a4d5ea9d3f5200aec3d827b3a4a003bf7c7e90fb508002aded0cb76e0400044984e2b42da03c294be04ae1ad66764dc6f55ede280040464af01c71400000dccb71a45a0001c66904b23198000159adffce3a8187c91af97e8846000001e7291f324)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_15 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 15 3) := by
  apply of_check _ _ _ 55 [(55,0x49249249249449252509292001290000050000000,0xc7789e83072101626fb59eba2cebd6743d29dd802a3b0fe25775008ca3f2f088c10e9299d500d6b235873b0d3752384ab734be167389731dbf0964ff902e3c18ed92f6300ae3b5edaed5401abc6b68616cc075c6ddc83b350000b3949636f36b046b32a9617411c29105f3458c1cb57605f1cdd000c1a853561f2),(54,0x49249249249449252509292001290000050000000,0x82f990be3201b3e6c3cccdf306714286de56d74e6eb53b788e92c5f9af714b24044486a3f15f4704dc3fda02d9a861bb7fe91a4441f822e0e20f26c0a89b8602e614036e39d8587d40025a4b484f72503f5c1b53f067000088e34fc8423e52661a974e200b2ff57119d0d0002386d67837400016d5b3d492),(57,0x49249249249449252509292001290000050000000,0x499d3a7ce471e0002044577fa5bc018b3737c70c9c829831a7f2e4d940026d399477ad0090f3404476f9b032348fc455c4b8001a6d5a11e90023bb813141cba7be097d31e2c8fd157666c9f015b480444808e17d25c0002cd35bde85a001d4a30fe8289000f8d226e690b8005a7b1a151cf400da95d2c36312004ea456fd7192)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_18 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 18 3) := by
  apply of_check _ _ _ 55 [(58,0x49249249249449252509292001290000050000000,0x70d5648ac28cc002e025140a59500410c215e855a400403425ae2897024868c267af7fc071fe18b1aae3202dd29a1a983ad00948a6e4f95cd69e0c17acaf4323c0158dfe3236b7608ad1a0a6612f505e8d2d7673c174000051982202d7c00013b334ef37e002291b96ec38b80007414578ed6d028235d89bbc5d00002c1ae3ae157),(59,0x49249249249449252509292001290000050000000,0xa934b0199f6d90001268ddd3d9f28e0cae51fea84300141e006d298608032033ee19f8110088484b98a06f200169a5e8fcc824030c775cff2ab0a66ac93d07949f2002f0773838faf3017a143ffc8e9660015389594f22cc0347c46a1880350045cbb3fa3e0b300057ba19d289660007a53790976e80163220ebb75150000030a954ee44),(56,0x49249249249449252509292001290000050000000,0xaff1fb9dbdf0f3018d46eb5d76df14e88c8a94d26b131ef64a9c251e42de16f7074d010001a94daeb3ab0915e054285c1f00bce68dbe95b40099679909d0af003a82d75f144600690fbaffdbfd000bc0fe0466450074768eceb4b5000056c9336a940005c99989e430000030552d3ccc00c51f98648fbe00002db7f4d5bf)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_21 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 21 3) := by
  apply of_check _ _ _ 55 [(58,0x49249249249449252509292001290000050000000,0x80903506cbc6e0007933c6c3c74fe010e4625dce23ed950619da5aa1380007f89a46660c00066be2610216a00133e1f1dcf3642b97daa28b6f19037cfc56e0fe2380018f43264c24a157b5e2bf89dd3801021b7c352b0d0237296da9de614000c77fab5525b0500f95010f9bf4000a00bbd8e5b8076c493e4051b4000001cb0b6393c),(57,0x49249249249449252509292001290000050000000,0x7205b34625c6002c7f7315b02d002a7b32d16d7d821d2d894843dbc001ca48b401a5c0035d2027400b8023aa208ee2e30801e3b02ad71a5400e2ee698cdfb1910525b6109cec00a43030ca6fda001e60f883139200000a175810c086234c142a5f3f0012a17969c96558017b419a3e2dd00033582ed4263a0015befab54d6d),(57,0x49249249249449252509292001290000050000000,0x51823d77f4412056bfb57bf03f702dec07061584182821835384d09c0875fcd03a79f0001cf6c84c7032f6a948dfb9a848820c38720231c7c376c72c013855200283f178a61f1000529a6a99f9e86b9e1ef997305000010d7ad82aa20101b93a6f6f29124ad9e9f54e4a8001fc37786a4f16653a99883d91a005ceefb2db287)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_24 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 24 3) := by
  apply of_check _ _ _ 55 [(59,0x49249249249449252509292001290000050000000,0xa2d192a7d398d388c31cedec329c00153886e16408d0076abc67e86c4000107c5dba01efc007ad2e50bde9e000117b0db98b728002f927430b472eafa74e1fb6651880000eaec0e86f60007973c8008b440044dd2d66192f000008276ad88188000165ce1421ee00001cb28862b620953d5c45dbd9180000e7d9b3ef0f80001d95b2ba0c1),(57,0x49249249249449252509292001290000050000000,0x6617ced1c80fe001f03eec2940101db5336bb013800205901b1ef02400229d11b1f3bc02e858919caaea0056affbeac6fe0002c1a7314cd8c0061b4eee98b84024e7ec6c8c44f0009eb112c3a0780096fc26d5372c00073eb300fc540005d4cb525d770d2639a2b292110000427de467e7b0c2a49d8acb9d2000023715888b5),(54,0x49249249249449252509292001290000050000000,0x3f4a9780c89306efc7a93076b007c2d2209c1aa406ba9ec6230b30fb0f08e131b0001ebe7c7ce7e8ba95d6854302c001d74c04851f1014ada43788da0002c4d083c189039b0c12d8ccf08cc4f4b90b8bc33da957b333bc40144baa02acbc0486ca418a011c128c5818a2138091382cdc032d0000de8a93b0d2)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_27 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 27 3) := by
  apply of_check _ _ _ 55 [(59,0x49249249249449252509292001290000050000000,0x32da8e68c5a49942edb80586deac0003e6b8ec17f1e0131251801bae840032a0d713866f804258a4a6c1c7f00aa50d755252aa00d4a7230bc141a5e01e000b17fc680001f7bb1ad29d00004594f6fb672003a24871491d68000028ca83427a000e134248691142e6b4334ea1a7ae0010b7b5bf770e400092ca85f9560000002762bfd9ba),(58,0x49249249249449252509292001290000050000000,0xb3f4a1023844400157c54f599c50008516d713b6d400693b0ce7eb11000d2980454f6ec008ce7878f74ad0712b7b3227e57333f84c7b442bc5026907b5d32bf540027ce8d21616500064ee9361aca44b1f97069eea9e003705d2bcd4944001c37fb75a9720c68fa14a10c1ec002fca9415ba2c0005ff2785f204000001929ed22fa),(55,0x49249249249449252509292001290000050000000,0x34cb6fbd9114f909d080ff77dde01b190af4370a640a803105e09c40b3a3273a9fab800ce47f774beb201f093dc7b2f286fc81bc25f46c8a5ed393f989ea0000bfddc0d4ca05b78845b3317411a973fcaef5cc103d6f683535180172b2dbcf6230071d407236866006036563442cc1a17d125eb1d181c058ee8f02ee)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_30 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 30 3) := by
  apply of_check _ _ _ 55 [(56,0x49249249249449252409292001290000050000000,0xe0c70951fdd19006d5c6064aa182005986079baa9020a1090be709b0011e6833eb7cf4018549b30503c8047282b90aca540f9f5bdd416fe202fa5ef0eebf2c00a80dc4f87a48056af98381a3f373c2269b48ffb3000b1c78517a7349d9df8a3ee6b30001aee9a8d5e3790b1ad2eb8f63000899d76810b300ccd3ec3d62330000bd76223dda),(57,0x49249249249449252409292001290000050000000,0x3849d8adec697c04835eb8e0e2d80004237757bd26033ae693a3c700826b346c86684940147033ee17908004575efa79804004fdb1200b3a1f856d09e128bd6001984e364c7b42016ff3015008fa005c829b653e0680656e4ebb432e800003d85be2dfc0154ea7cbd9fda00050515707fec801e63111ccbf68004e14a66a1c9400001501cf887f),(60,0x49249249249449252409292001290000050000000,0x698de708e89dd9001ef9f2fa053440023a3fa1f153a5000aa9baba64a90000af4ea6a5b98f0048dd8098d3df8049c8aa98f3a314000655474295b900030b9c8b9e7b5130d90c26960dc3c005fefe1a6bfc7d000f80e5883b93a00011a0f3bc492f0000137e07e28800000c682226c4c70149444a3294397bcb612af1ecd3f70000104ad0d8fb30000006f55a1bbb)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_33 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 33 3) := by
  apply of_check _ _ _ 55 [(61,0x49249249249449252409292001290000050000000,0x3b1bf87146b0cb8004af1cd2e981c20f220c8f36734d40023962eaf17e2a644220f38c9f1ef80097c98156e4a88000058f152d680b024b004cf816bba0001ecaec3f0602cb1ccaa008194ecc0002ecde561d10c000041355520c4580000f3e46c5ec2000004cc8d79e0b60000111ca70e21a0008552440848ab8006ffa1ff35e82c025c895be75c06000000191984e9fa),(57,0x49249249249449252409292001290000050000000,0x5e1d09017bcbc0087052368ec5594a15f995a28bb80003405d9075490ae2e225405a49001526c4488e2480006cae3192a420fa7feeafed24e02c016000d7a1904ed777fb8d31e4000335dcd7d93302d00ecc3b59f500002ffc55a6b28000588a26349e600019109ea56b3001f9bac5d213d01b7712dccfb1cc02c03bcac9b5c60001e197ebebb2),(59,0x49249249249449252409292001290000050000000,0x23f38ddddb0bfa40003c8a0110270004dce6b8087bea00536bf6e6e9a5e00319d2d0dbd22007b645ce27bf55000016f6d376c05000ae4fe544bed918c267d666420080d661c1d0bce3c806f3e52c0235840004e2f88027b48000086a33e658f40000e7cc68ea0100001d997d18e4009e0d4341562dcc00067724daac9b00342e12dc4c5cf00001a80036f9a2)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_36 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 36 3) := by
  apply of_check _ _ _ 55 [(55,0x49249249249449252409292001290000050000000,0x13c2afdfd0dd61c001b365200f9080b9d16e1bf55a07ebbdf9ac9a5601cf8dc42d09df15d187a0b89720037cbff294a3500e734b8e5c0c8016b371d72e21463d82f435931dc997db68d19dea0207e5cd65181200145a3e53aadc01b3fded9be480013e18e55759a0003cecac19e6805c87994f23a3c00eb17fa4263f8005aaf2aff3d6),(55,0x49249249249449252409292001290000050000000,0x11a6b094c16564029982c66fe82680011b9f84d04500a5ee6bd461d2008db230a2e3500221a309c30cb04db22678454f3193f40868f9a1221e1d8f4b7b21c375833e95448385e8f5e2a31bc0000b7b45a7d7ea0172f7bfb29f04000431532459480011c2362748d00087aa1f377da001a8de4ee4570002ed8e08aac780084ad7c7a35a),(57,0x49249249249449252409292001290000050000000,0x2749f5313a33c0087fce0d6fb7814ba0381bfdb370a7651ae9173f4802dcf5eea3a03c0111de9121dc3218ed68e43da8110032060f8486d5813aca5ad430a700a547d34c8b5ae000226aa7a2572024e0eeb5783dc00fbffbad242568047a6bcf11ed400000616fc6ada9009dff6486ed31000231e0b6e5ad80ed04b290beafb86aeb1820b2ee6)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_39 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 39 3) := by
  apply of_check _ _ _ 55 [(58,0x49249249249449252409292001290000050000000,0xb0ab250029eb50001a7875b0c844004a550904dfe00000d0a6b73143000b3df91bb6d950002922eddc8dc404ebe8853c28b1b337dd5b07015c0008718b4f73e1001a31147be066900002c17137c90a008a8989957668402452f5515436200133a76f90aa1c00013539df6a0300066ff456c0774013543dc7efdb800c38e5125e00c00001c395fd1653),(57,0x49249249249449252409292001290000050000000,0x89ab80129d4e000c084df0fc73c2912e87995ca220064b48d8d54d98003813fba223340019f0c4695da800011f2ab20e84002c89be5483970021b979a7e5732948103ed5a34b80366afcd77a58b000af31d90e27b800144396764174000137e4fe8d6e00002a110121870005f4fef08b118001139bff28d9c0028c4c9aecae00001f562f8692e),(52,0x49249249249449252409292001290000050000000,0x3c76d148fb81027a0942a01c402435f811df19004b6004500645b6dcb731009400268dbdc0ca5003443bdfd7c001ac6680029b796fb0168c6a8950af7af2cd151045241a7b5c9300e3816d846ce1ec0a692743370006e559165f80072442f3f28b26c2b06afaeff01ec4ed3dd138000dcc00a6037003c00df9a313)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_42 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 42 3) := by
  apply of_check _ _ _ 55 [(51,0x49249249249449252409292001290000050000000,0xb2a66caaaef4c02721fecbd668ac0a297217340d513d38120ae101a172cd8beffe055ff44fbd81345e405fac104be54f822cce1f620bb0909304d7693f79ed4ce19abea918d40018a56a2b6fa0371e45be4fa81c816d5b873913f17f2c4907302cc8bbd3edc00a0371163688407b2a1c81153800dcaafddcf6),(58,0x49249249249449252409292001290000050000000,0x100bcb5ac073820001270ecb8d8180170c90decd26f8d6ff082249b37009deecd447f7ae000dcf55295d93000f2cfda027d0f01886894a90cb3c00a2eb6611c57400f5ebd00155cec023a61a421820a0002d8be8c3e9f8000079cc5a1ed6008217f71e1289c0000b0d710371501043162dc13d5c001277bfbe148c01d455412b1f46000012f61d196af),(56,0x49249249249449252409292001290000050000000,0x90321dfcd613320106c344653730029314477fe37215d48eec005bc007bf31047af7b83d44f310111bc03262a80be88a9800b02cc37e646c2269550031d5300187b1edd19f24008c2439d0d4630009351529b57300070c6e30b9730003a27e16c2f3053d21da8b039a00a12d3fe86ab3046779341b2b230001de75ea9d1a12b29928825a3e)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_45 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 45 3) := by
  apply of_check _ _ _ 55 [(59,0x49249249249449252489292001290000050000000,0x3a1cafb1d0e1240087cb362ecf4b4000dd7275ac72e40cf9009ca27ccb00a507f6fb40c5900008b5ec68d138002d835f38a74a000498a3bce48ecb0ab9c2161e91b9000f924dfb456f32332f6b69169bd40003f9acb9a90a80010b2db3a20518012780e82a9d7a00027b67266e8460ba80740cddb7cc0000e7d1be574d00000352cadff1c),(56,0x49249249249449252489292001290000050000000,0x3d786b88d55004001944db4f814e0c5791c207fcab2c4c0e623ad03db9ab1552a4400068c438d73f700001ae93897d718b8798d9ebbb7009718497f0724000c67b86617c1000df80de7820c00036d7dd5a985000b1a8274340e00001a10e0b0ed00c2537d32f5841aabbb25cbba4f0001a18827f78c0000fc649ebf99),(55,0x49249249249449252489292001290000050000000,0x155171f102f5803005b74aff2fa7ad34021ed22a0d234aed73cef465850250b7574004253d820c318b0c8d90a5f1c520025f20ea8dc10068017768be5a8396b85bfaf941005655abbf40a203cb80ac01c50403ea89476bd2e80fce10a65f50f003ff07400044e0294a1f9e1af841f2b2e8362dea00004109c4d90b)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_48 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 48 3) := by
  apply of_check _ _ _ 55 [(56,0x49249249249449252489292001290000050000000,0x30fe1cc9a25f00120729c1264d00396f90e4660f0055da3de99de905cf0576490189f00b335ef25167032d0997e0d197000fbf991f4684004d0ba89d562a0001e4eb34aacb023e90dc046ce40000885f1cd6f40aa827128cc4790000254bbee0b00013e875694294001cbf6ee3a790004ef1a09f95660000021bceae91),(57,0x49249249249449252489292001290000050000000,0xbcd6c8b93024008d57a4c683520015f75162cbb607c517d37f0f2c86714ff6e54fad80f9a7b3b4f18b400b40e2b3445c20016500339670481e849601543b640005307d8618a300010bcb9bccd1cd48b29782b56cc000232f7453d66001792af6a20da001590eb9cba99800b87fcb5db7a803fdaa8c82ce46000166a957cfd4),(53,0x49249249249449252489292001290000050000000,0x539baa045a2733f5a38497db1ab10418cfe08ea148d6a2dc91c0b02c9de93ae2043275d40b2a6489186e2656e3108fd25b5504cc0703d912f17120017d426de819001ebf12b521e0009e22b2578440601ef0db5de2115481eba400909902c9b93ab60138e477b4f020000e3be0e274c000b222e43446)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_51 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 51 3) := by
  apply of_check _ _ _ 55 [(56,0x49249249249449252489292001290000050000000,0x58d3d8ca53402399d33ce2b9e0019ae39ceff7900455334b728f400396c6f32cb2c002fbaea2d298d0880e199f66a3d972af1aaf69e720cefe4b11e6570032bb731b6786b0031c24bc34d7e002863ecf0de0f008e572dfdd664004bd6d15cf9600095a65ac3d107004284661341aa05d3d269049df9061ad0a6f77aad),(57,0x49249249249449252489292001290000050000000,0x2c082fa2b1a000794f5165a851000d586e2bf30a8024d402927fda40c26500f97618b9cbfe7ed7e8821045b12b079e2668013b761eeed7b41b0cd5a3b1071200ab6ea7ac87810000a9ca21e7ea8002879e56ea14c00000c49facf7a000a144d1bf3800005ba48af293c003ce910fe3693410b2a84358119a0019618dd80b38),(57,0x49249249249449252489292001290000050000000,0xbe36621e8c202498fd7e51e92087ccb73ead20e8033b6fd9d1e9f01574d01ba3dbda082629df1f0d2f04ca7359765eb781626455fb208fc1ae26ac46bb32c0000e30ec1eef60063e7dff663e40009ca57d5c17d8002c8342fac186020e58eaad928e0180b81a0f528800278bad74010061c6306649b13b8002eed1dd23215)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_54 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 54 3) := by
  apply of_check _ _ _ 55 [(55,0x49249249249449252489292001290000050000000,0xa83f45d24f980306c021a7b590ad92274f69cc0586a524a916104638ff7d38729481726b5d195a49c61d44f1aeb4180cf16b1c5741d0400266f73c7478001579c35be14000f7cb76b3d68027f5e3530bf30040ecf4b89b008000867c7561e1000d69cf694488001a4e1d9bf43c0054d21e955a88439579c510ffd),(56,0x49249249249449252489292001290000050000000,0x1eeaea5cadd903046c7c3895d4019cd8c29c52ba1e5a79cf42c5480aa93097876ff4002a4a6bd4126273f151f6b5c6c4fdd5b8b8b065be0b716fae7c4cac0001ad838ab4f60001fc0086a143001703b3ecdebc015ddafab912ee0000a4173abe110017a42261a59f001982ea7688b5000029bb232846000a5ef1674290),(59,0x49249249249449252489292001290000050000000,0x12dd92e9651a8f630810dc62971f82625375bcfe3602525a8dacc0a24000fd3eca1066c8005f6c998e1b5700000cf0f2af62206b5f05f5601344068169c6123596000013c24723689003a9038abe49b2000d42fe97c216c00000b9d0a0c8d80000245c2c763f0025fe808f99e78043e02e4cb703e402564b1bc11a7100002f1c79ca753)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_57 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 57 3) := by
  apply of_check _ _ _ 55 [(58,0x49249249249449252489292001290000050000000,0x256e99e8ca995400120432385a670019ce57e21b6d809761c6ab0cddb006ded61cc9631c04e63dbc119d2e011239ca631d227afa3ab98f9054700070373c580fd4030ff8011f8a7605a72c21557d6480318a1874316c800001ad47de3fec00ec7a703380fe000533b9c6f3ec030ccc265349531000ffe652bfc6c807a255375147c6),(57,0x49249249249449252489292001290000050000000,0x3460327c72c31a002ab6e238e60b04182decd19246fcba0e97d9b1f98018b28668aba82015e513ac3679c04c8ed66d93c8b8a6bf1081f52e3000dd2b9a0e2c2e0011e9d4727fa9006138b433bfb100010958e9019c80072f541edb86a00003d4fc99a9900eaeb6acb75c20049a4073c95108e244346c9b63602622215687103e),(64,0x49249249249449252489292001290000050000000,0x5ebe4bc18d082000004284f19aa32920c7d26162babd4000bbd7cb596b0a20029ecb18b6ba6a801e3040c01f24fd00016e3eafc0d74f000352479c67145400032016185b01970000942f63da270da0005b4637de937e3000011865ac4130a0009481bd26cc0f30000c65b75f6986a0001b013a9cd69ca092d8111fba346ca000434cb6e2fb86a00002da3dfa50d1c)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_60 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 60 3) := by
  apply of_check _ _ _ 55 [(59,0x49249249249449252489292001290000050000000,0x14039e493e6e613e346b4e08e73c000665ff456b684036edcf376ba920004e633770cea9022dead13f5950ccd1e93505beb5440066a2cd7072c402ceaf28b8428f6005f875597c4af3006004c59b1754601be7715b4e87cc0003e9b357b9ad00031dcdf21cff300003d50254bec6000e335dc7f518c00049e7888891980000442516e8ea),(56,0x49249249249449252489292001290000050000000,0x26f7620bc480010997cba95a4a0223fd4fc587b615f6109bb06e4f1123afb03287bf00bc8dfcf5e76711b6879cb94c4906f6de55fe4e2f0047355e60b5700020f1032f685685b6a5bd8e495e00068ff5cff58902df08da0b78e800139c965677750030762e0ed3b600226e4134f1560000277ca63d4e000010a44b1587),(54,0x49249249249449252489292001290000050000000,0xe7202b4a42e71a1ac96da5f1500562e3f1a11c402b03d4f7c78105f5c75b0de3a45a92b176a142d1a5544f6ec59700f1072617cb75038b1fbf3545400235297a2407702029e13fa9f5c08255bba0df1103fe01f51b2fb808c9cca24897f0046d78024e698304c8e48734fb001f72e101d6b000012b2405eda)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_63 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 63 3) := by
  apply of_check _ _ _ 55 [(57,0x49249249249449252489292001290000050000000,0xf73196306342a075f2a661c570c00e4d7ccc2f49c806ad7b8b7f699011baaee77c1a9a00f2cfdb6b6463020225ff675753d4582098aae1e7401a892ee5662ce000b71793b195f006dff7674389900008766afa1018011aa7fe40ec462e0b25e12c2328000507adc69e35800a6c8a43880a80274e7df078e8e00000b9c4aeaa9),(56,0x49249249249449252489292001290000050000000,0x7ebab872c31200b2bb9c1c1e7811e0f02363bb422f76b05092de78328c021fe240240005bd002066b0a6b6280699b54c02ef1c3261a0a814efa3c8a8b41200017f4c36f7b3002b0801c09e6a03efb1d30f99330337e82902e28a00017663a1089a0236313f7c2e4a00246898b340b3000079bb13fa2a00a5b951f20616),(58,0x49249249249449252489292001290000050000000,0x6951c1cec37009070c9225f7cf000e95f23a9d14688e5f274d5e4cf004a9f3dfd5d43c00024b0a99029200f4a257d434d5400709913abb69d040072f7fbf76080002171237225200699bfd4da6be000062da4b11f5b003560b15b3e404025f490119e4f0008d0eb8ab59d780003403c933e110000431e8c7eaa8000430f13df045)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_66 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 66 3) := by
  apply of_check _ _ _ 55 [(56,0x49249249249449252489292001290000050000000,0x607398817361700134c6a23b6600098b7075a6cea0134cd6e2389ce04ecc5c7681730008df3de94ec2704758130071627003eb83e78f0c7004b23f6afe8dc001861f5e2fbb28173ac3a77438800013600b7c0e30c572918fd9d19005031801fc411000035686a4a3b000865dfed9a630081313b3dbd9b002b3a6a449ae4),(51,0x49249249249449252489292001290000050000000,0x2c6b1128157dea2fb27eba2d4a075a99c2f7f42d304f33fc838c266904f7e76480b80178d1f39043b42887a4d07646554ddd674319e2b9daaee05b072c59b74c0102d3127b6fe0079d43427704ac9f185493918013c2547682901c84d85c7a62bf43e3485379400747b1d088c8005eadb1f9fb),(56,0x49249249249449252489292001290000050000000,0xcf0022eee5820004b21de6d5a700c209d9a3345704a2a00216056c0004ee8af358e20072955417b25084040c2853c49307183e0393ddfe0f2f239189c3ea00024a6c8380465cdf554ee84b0d0006f2797685ee001536195b61960001b03bc674ea01b7dc9658fd9002f739d73af4e60009f04b85bdf2004a6ecda9cfee)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_69 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 69 3) := by
  apply of_check _ _ _ 55 [(57,0x49249249249449252489292001290000050000000,0x12d514d79a4a00fa53ffcc2de9000ef330f10a0481b86254330e174076431ff57ace80005b167bd64f0344a31e789c5ea81ba68c87d665a400a53db7c6ceebd915b12fd58a960008a90d40afe3802481e64f9714c0003591a4957b4007f510ed3a9520006b1d00fc2b60002072188000cc0068f2e85466cc00008a1b1d0901),(54,0x49249249249449252489292001290000050000000,0x2324322c29018ea27c1148f2027ab0e880f2200365b5d42a7281c99e5013d7b1c03eb1e00c46a500326d766fdc1857dbb53cda70501d233537529d80abd62d9e74e0ee2e4f16c2a4dc0342c9361bf160398c59f6de41c08c624b921c9600461f28e6e288001d29cf3009b000299d26f643c00023856fccc9),(56,0x49249249249449252489292001290000050000000,0xd4b44d598e00604e0a6484af50a1f04192cccf400ecef4efc3a3903f5239322d37c0b6fd08a5aaf3c03ebd3da282b0582702b7f8645701325e4caf22377001fb81ad5ce0401f76475f353f701b47c5e5044ca000095b606529f00093adf2ef327014c936bfb8dce006955881fc06e0009d75db6a10e00021287e0f45b)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_72 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 72 3) := by
  apply of_check _ _ _ 55 [(52,0x49249249249449252489292001290000050000000,0x902c5d3d5983c559deaa8f32cc41a29cb4cb00d0513c077ec7698291bd8e546ff0053164653b0f1e56443bd43e603d1b09b45be60381d44286e41725a725d7b36069e93f58125e300d1759aa10120022975e59cd00006a1aa5fd221716d7f07c307020ff6d4bcfce07a9e77d252f202a8241936fd7),(58,0x49249249249449252489292001290000050000000,0x45a027759a0c03f7d4ebdd7f6d3a879219848265401280f6a57a45157e9ef40959a00819c9e1bfac7a640c9f4774de0d6fc00afbd822bfc16002750ab865614c038544e2ffaeff041e11953087a5800099c27c00ada0000145ca8e216800265deb5ecc0d0000256d37403fae6d456dfbdd18f0008cb67f3ecfa800005c59707d9a),(53,0x49249249249449252489292001290000050000000,0x1aa6c61eb2f508547ed41c0f1092f51fe5943144b15d8e236ac23f0b54a5e93da40717677d3f0a2a95a868c0fce801fca59b3dc820237485e1e4b44000569397378a0610387b152598059b977474c8c002eee49852d4002ada12a723301835c20bee71804bc240ed738c0f1187bef71c60057517942294)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_75 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 75 3) := by
  apply of_check _ _ _ 55 [(55,0x49249249249449252489292001290000050000000,0x4c4f1a4b8828002077b0d1b5fc00c2af22a9c4780767e79d0721800869ce67b03ce020455daecf5680454452bce2a500015e45133c109787524aad84da030ecb72ae161a011f4af4c5ede6003511bf53b98c000b4c2f6383981d176f5e516e3d3700a11dfcfc60245fb7c7933cc00b08fce9462500258f599a4cbe),(57,0x49249249249449252489292001290000050000000,0xcd9c77d0ae36079fb634766f3903f0f6df4fb98bd7ebf77fbe4628c0f4eeddb6ea0c80004262e73de62000128e734c158826c5ad769b4e583f88acd8682022000c681bbc8e740003e551ed012b0249223188ecd1807bc496162b3cc04fe787f9dd756160ac7532efae8016e8cb8e8bbf200078518d1d9cba00019e3a1f0532),(56,0x49249249249449252489292001290000050000000,0xda8cd47caf5e3503205820a7315c0307f57dc7e50000145c2df2b194004e2d01d623b50002f83529716c0a4cf04e9baef1001f0c7d74cbc104c6851fec92e4001b1bfc19f148029ad5d16bb81e0009cc897e42b600064e673772570000e516e234c7000390dba4589218be51404ee57f0160f0be4485cd08f03ab5c7fb9a)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_78 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 78 3) := by
  apply of_check _ _ _ 55 [(56,0x49249249249449252489292001290000050000000,0x512b5ebf649024e61956cf36fa7ecf62e8f336d070b015cd6891c00326bacf65cf700027ecd9ed11300698f4c88f17909b3d52a7820ae00d05ca079551c032fb01adfa4ea0000d50052e73f000073c54fb975000264b701d022000c0292ab9a2b0010a5f225166b0606c70797f86a00041150e1bbce00001a8eaac05a),(57,0x49249249249449252489292001290000050000000,0x1fbc69188b601cbdfbecf551e00103a33e707d566f75d4ead5e9650037a064110a9495d9abce572a61807767255eb59ea0778144492220485030c9484758a800184972df51da039892c4b005d9802e9e2aa48d42814f23c6725d866000270f04c95e303ca1887be6f9181a8ba8d10e7acc0039ccf541609400001bebdad08e),(58,0x49249249249449252489292001290000050000000,0x1607c0d61ba400080d97d3477201cedcf01c974480cf8a7eac53377000f8dca8ea9d780c5550ee6e461f0017cc9024b7980007089f4c6b22c037be51415bdca20e9c8f923a872800091dbc00c82b8033877c045ee20000021af64b4690000dcc6d95a86f009da8efa60a2180384ca98e77228008932c6d8398280713724bfb7b06)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_81 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 81 3) := by
  apply of_check _ _ _ 55 [(60,0x49249249249449252489292001290000050000000,0x34f86c6b7ca780001fa2b84f1e50b2025e2bee7621c00076eb958ef03d00027f7d343a1af00332d56e95232a000ca50d3be09130064adbcb0e159d00ce91ce99d4f2300042e9fb4abb61000b27c5aea4688001f522d6761ef30000104d91241a5000995e322afec9000f59a1a70c3c3001976939d54c630000cb69ca089af000010e9e9b2b25),(52,0x49249249249449252489292001290000050000000,0x3b4ad4e0482b3db30ee66c9944c43e5fdfb7c32acf3fc211b81342436cce10a76d2cb6fd5dd1b4080d1917b9273a84a16689e838017a5bad2b1900546d92529c5007021ae59d9500da9a021d7af03fc7997460dd064ce07c0201000266cf2b843403465826d4e8c24d0300126a79afa4bd9537ee9),(56,0x49249249249449252489292001290000050000000,0x698c965e396d70c892345989bbc06334efc859a4a0221943efa8dca0087670f7666e604a82541bcda45ce6b721d43051d197f189bf8facc043e788694e35c0000d3da6a74a2025c28b25683f0000379a948692c00002e5057d12e0061bed45d8f8b01e64cc8e997ee001f0ca0c47caa0002b037aaa1720001a2c3d7f45a)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_84 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 84 3) := by
  apply of_check _ _ _ 55 [(54,0x49249249249449252489292001290000050000000,0x7af0ee7b6220400d7424227f910877d2d000b870585ede035b67500226c3bfef08406180f422a16001209344fa8e008293156897b1066cb56996ac71420512efa78bcc003056422a283c019e99d75ab4b000239c948f03c0f24c45bb0b36c11f7871c0419400330f1b1c9721af99df72b32b40003213dadc1a),(55,0x49249249249449252489292001290000050000000,0x253ff89e5a24bd832088381cf208033c95c01762dc024c309129c8080001c079cee7d01fd5b676dade4620a3a83c985380089385f8e9bc06f72233814f2b00012535df2c00013deb89683b360006d059bbe554a0f6bc30ad28b98869348a4a110027ed5c832fb2e0003a7e8ec556c06066b31ea1bd8000044cecb723),(56,0x49249249249449252489292001290000050000000,0x18dc7b0c9fc02aed515b2bd410017156c3b1d411a237c66a9c508048e24d5a51c6300037ffca77ef4c9b991574459240089b809497d58079f42823322d06416bf540cf9ce0012f03605df030014cd9ebdb37f0000dd46d98f750000a81c34b973000c1897d5128801499f0b3b1a09001b623be61151000000d9579f92)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part41_87 : Good [0,9,0,0,1,4] (slice [0,9,0,0,1,4] 87 3) := by
  apply of_check _ _ _ 55 [(56,0x49249249249449252489292001290000050000000,0x5197bb2abfc600671e90b13dec0b8c3587ea795a0d7ee56a0ba5d4003f4d01ed37370002ae4a3fca8101496e6943a03480f25a7bc2f58c06a88da71d3bb3097bb52af548bb6b6a4330f44ba60051006172b72600009743e2f3430016415a1173ea0021f57159e7de008cc57d4db8060001ed7570ded70003ee281cb3ae),(56,0x49249249249449252489292001290000050000000,0x8ecf0df64d24027d7561a98b6d004b97d20344a117a1dc4dc46992fc557d596ae92c0006224e5ed28c00ae31d915e33d0086fd3f317a530b3174356cc33d0004c0c4afb87a0173e3b77f48ef00270aa5298a1e000b16bccb8c81015963e2157fbe0142b590e30a9a0005e3b18ebb4501ce5d9c4cdf58000014ecdc465b),(62,0x49249249249449252489292001290000050000000,0x3c515015837100003f88ecad2ab80003a8c1a6feae804546f79a5feb1a801011811f93e2cd0002fe5b9a7e1b780004d611ae215c0801803b069177262b363e134a03f887000079c918d74a73002689fa83f6d1cc000020a028790e30012fadfd4f620cc0000229e06dd9aa000c133b298a7fcc001ac6a6b9024a3000f255b66159acc000125f28fcb9ea)]
  decide +kernel

theorem group41: Good [0,9,0,0,1,4] (triples [0,9,0,0,1,4]) := by
  apply all_of_chunk _ 90 (by rw [triples_length];decide +kernel)
  exact (join_chunks [0,9,0,0,1,4] 0 45 45 (join_chunks [0,9,0,0,1,4] 0 21 24 (join_chunks [0,9,0,0,1,4] 0 9 12 (join_chunks [0,9,0,0,1,4] 0 3 6 part41_0 (join_chunks [0,9,0,0,1,4] 3 3 3 part41_3 part41_6)) (join_chunks [0,9,0,0,1,4] 9 6 6 (join_chunks [0,9,0,0,1,4] 9 3 3 part41_9 part41_12) (join_chunks [0,9,0,0,1,4] 15 3 3 part41_15 part41_18))) (join_chunks [0,9,0,0,1,4] 21 12 12 (join_chunks [0,9,0,0,1,4] 21 6 6 (join_chunks [0,9,0,0,1,4] 21 3 3 part41_21 part41_24) (join_chunks [0,9,0,0,1,4] 27 3 3 part41_27 part41_30)) (join_chunks [0,9,0,0,1,4] 33 6 6 (join_chunks [0,9,0,0,1,4] 33 3 3 part41_33 part41_36) (join_chunks [0,9,0,0,1,4] 39 3 3 part41_39 part41_42)))) (join_chunks [0,9,0,0,1,4] 45 21 24 (join_chunks [0,9,0,0,1,4] 45 9 12 (join_chunks [0,9,0,0,1,4] 45 3 6 part41_45 (join_chunks [0,9,0,0,1,4] 48 3 3 part41_48 part41_51)) (join_chunks [0,9,0,0,1,4] 54 6 6 (join_chunks [0,9,0,0,1,4] 54 3 3 part41_54 part41_57) (join_chunks [0,9,0,0,1,4] 60 3 3 part41_60 part41_63))) (join_chunks [0,9,0,0,1,4] 66 12 12 (join_chunks [0,9,0,0,1,4] 66 6 6 (join_chunks [0,9,0,0,1,4] 66 3 3 part41_66 part41_69) (join_chunks [0,9,0,0,1,4] 72 3 3 part41_72 part41_75)) (join_chunks [0,9,0,0,1,4] 78 6 6 (join_chunks [0,9,0,0,1,4] 78 3 3 part41_78 part41_81) (join_chunks [0,9,0,0,1,4] 84 3 3 part41_84 part41_87)))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part43_0 : Good [9,0,0,1,0,4] (slice [9,0,0,1,0,4] 0 25) := by
  apply of_check _ _ _ 10 [(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part43_25 : Good [9,0,0,1,0,4] (slice [9,0,0,1,0,4] 25 25) := by
  apply of_check _ _ _ 10 [(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part43_50 : Good [9,0,0,1,0,4] (slice [9,0,0,1,0,4] 50 25) := by
  apply of_check _ _ _ 10 [(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part43_75 : Good [9,0,0,1,0,4] (slice [9,0,0,1,0,4] 75 15) := by
  apply of_check _ _ _ 10 [(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0)]
  decide +kernel

theorem group43: Good [9,0,0,1,0,4] (triples [9,0,0,1,0,4]) := by
  apply all_of_chunk _ 90 (by rw [triples_length];decide +kernel)
  exact (join_chunks [9,0,0,1,0,4] 0 50 40 (join_chunks [9,0,0,1,0,4] 0 25 25 part43_0 part43_25) (join_chunks [9,0,0,1,0,4] 50 25 15 part43_50 part43_75))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part44_0 : Good [0,9,0,1,0,4] (slice [0,9,0,1,0,4] 0 4) := by
  apply of_check _ _ _ 55 [(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part44_4 : Good [0,9,0,1,0,4] (slice [0,9,0,1,0,4] 4 4) := by
  apply of_check _ _ _ 55 [(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part44_8 : Good [0,9,0,1,0,4] (slice [0,9,0,1,0,4] 8 4) := by
  apply of_check _ _ _ 55 [(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part44_12 : Good [0,9,0,1,0,4] (slice [0,9,0,1,0,4] 12 4) := by
  apply of_check _ _ _ 55 [(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part44_16 : Good [0,9,0,1,0,4] (slice [0,9,0,1,0,4] 16 4) := by
  apply of_check _ _ _ 55 [(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part44_20 : Good [0,9,0,1,0,4] (slice [0,9,0,1,0,4] 20 4) := by
  apply of_check _ _ _ 55 [(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part44_24 : Good [0,9,0,1,0,4] (slice [0,9,0,1,0,4] 24 4) := by
  apply of_check _ _ _ 55 [(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part44_28 : Good [0,9,0,1,0,4] (slice [0,9,0,1,0,4] 28 4) := by
  apply of_check _ _ _ 55 [(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part44_32 : Good [0,9,0,1,0,4] (slice [0,9,0,1,0,4] 32 4) := by
  apply of_check _ _ _ 55 [(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part44_36 : Good [0,9,0,1,0,4] (slice [0,9,0,1,0,4] 36 4) := by
  apply of_check _ _ _ 55 [(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part44_40 : Good [0,9,0,1,0,4] (slice [0,9,0,1,0,4] 40 4) := by
  apply of_check _ _ _ 55 [(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part44_44 : Good [0,9,0,1,0,4] (slice [0,9,0,1,0,4] 44 4) := by
  apply of_check _ _ _ 55 [(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part44_48 : Good [0,9,0,1,0,4] (slice [0,9,0,1,0,4] 48 4) := by
  apply of_check _ _ _ 55 [(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part44_52 : Good [0,9,0,1,0,4] (slice [0,9,0,1,0,4] 52 4) := by
  apply of_check _ _ _ 55 [(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part44_56 : Good [0,9,0,1,0,4] (slice [0,9,0,1,0,4] 56 4) := by
  apply of_check _ _ _ 55 [(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part44_60 : Good [0,9,0,1,0,4] (slice [0,9,0,1,0,4] 60 4) := by
  apply of_check _ _ _ 55 [(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part44_64 : Good [0,9,0,1,0,4] (slice [0,9,0,1,0,4] 64 4) := by
  apply of_check _ _ _ 55 [(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part44_68 : Good [0,9,0,1,0,4] (slice [0,9,0,1,0,4] 68 4) := by
  apply of_check _ _ _ 55 [(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part44_72 : Good [0,9,0,1,0,4] (slice [0,9,0,1,0,4] 72 4) := by
  apply of_check _ _ _ 55 [(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part44_76 : Good [0,9,0,1,0,4] (slice [0,9,0,1,0,4] 76 4) := by
  apply of_check _ _ _ 55 [(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part44_80 : Good [0,9,0,1,0,4] (slice [0,9,0,1,0,4] 80 4) := by
  apply of_check _ _ _ 55 [(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part44_84 : Good [0,9,0,1,0,4] (slice [0,9,0,1,0,4] 84 4) := by
  apply of_check _ _ _ 55 [(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part44_88 : Good [0,9,0,1,0,4] (slice [0,9,0,1,0,4] 88 2) := by
  apply of_check _ _ _ 55 [(0,0x49249249249449252449292b69295b6da55b6db6d,0x0),(0,0x49249249249449252449292b69295b6da55b6db6d,0x0)]
  decide +kernel

theorem group44: Good [0,9,0,1,0,4] (triples [0,9,0,1,0,4]) := by
  apply all_of_chunk _ 90 (by rw [triples_length];decide +kernel)
  exact (join_chunks [0,9,0,1,0,4] 0 44 46 (join_chunks [0,9,0,1,0,4] 0 20 24 (join_chunks [0,9,0,1,0,4] 0 8 12 (join_chunks [0,9,0,1,0,4] 0 4 4 part44_0 part44_4) (join_chunks [0,9,0,1,0,4] 8 4 8 part44_8 (join_chunks [0,9,0,1,0,4] 12 4 4 part44_12 part44_16))) (join_chunks [0,9,0,1,0,4] 20 12 12 (join_chunks [0,9,0,1,0,4] 20 4 8 part44_20 (join_chunks [0,9,0,1,0,4] 24 4 4 part44_24 part44_28)) (join_chunks [0,9,0,1,0,4] 32 4 8 part44_32 (join_chunks [0,9,0,1,0,4] 36 4 4 part44_36 part44_40)))) (join_chunks [0,9,0,1,0,4] 44 24 22 (join_chunks [0,9,0,1,0,4] 44 12 12 (join_chunks [0,9,0,1,0,4] 44 4 8 part44_44 (join_chunks [0,9,0,1,0,4] 48 4 4 part44_48 part44_52)) (join_chunks [0,9,0,1,0,4] 56 4 8 part44_56 (join_chunks [0,9,0,1,0,4] 60 4 4 part44_60 part44_64))) (join_chunks [0,9,0,1,0,4] 68 12 10 (join_chunks [0,9,0,1,0,4] 68 4 8 part44_68 (join_chunks [0,9,0,1,0,4] 72 4 4 part44_72 part44_76)) (join_chunks [0,9,0,1,0,4] 80 4 6 part44_80 (join_chunks [0,9,0,1,0,4] 84 4 2 part44_84 part44_88)))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part49_0 : Good [9,0,1,0,0,4] (slice [9,0,1,0,0,4] 0 16) := by
  apply of_check _ _ _ 10 [(63,0x0,0x3553988480301f6123825a713afed2a39177eb019d48606639478fc44b1c93cc055a3045b7aaed98074b64053fac073000296d0e8e0f7e600008001684adacc000032ddcdd06798000006d667bb19c),(65,0x0,0x5382a9086f6b7530ff2e47f4fb1b95902723193edcdd4f280589daa32ef46044007d46a6894f89fc00047ab1002679b900004784f0e879820000021bf57e49fb40000056e034d76a0000003b9c44b0f6a),(60,0x0,0x457d75f6e0b7145a86637731fe2263466452d3dd873b43a9cba856d5a3ea0010f7876e0588904ca195799bf3ae004701ca373e0e3001adbc1fb5e0e100001169331ecd5000003e58c70a93),(66,0x0,0x10099e6e57594a5e74208a5182216005349ee1f0a766eee700035ac40506c721b00003e11ba83d7d5400195152650bf5fe0000d40ec6691b6c80000156f115c40b20000034b69788f03400000754a53b2efa),(0,0x12492492,0x0),(0,0x9249249,0x0),(64,0x0,0x16ff53a265353810c1465c1ac89ce49a2f6836724cb9e83001b0aa15433b1690000e9e102eaa337000082bb18736f0e000101605ea21b70000016581980001400000176962671510000002306b9d5bc),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(66,0x0,0x91ccf60bf5f52c0082cddeddaa234377300a9690116cf70d8c002b7189b93afe2a00002b551ef2c6d8c00006ea74fdd0fb300006232d3e308ccc000050fa85a6cdf3000000eae12a86dcc00000007acc4d4ea)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part49_16 : Good [9,0,1,0,0,4] (slice [9,0,1,0,0,4] 16 25) := by
  apply of_check _ _ _ 10 [(59,0x0,0xd362af6ce73e7d0f7f0c54ce20d71bbace04361f80e5829af8119876204140cc4377b354b002c4a1a42175ba00263044c7cf1b2000601bd7d89b080000ac12aa243f000002a8deac406),(64,0x0,0xce40a194ca5e361a0c9b88345ad0b74e72e1890565a473b1002b34f29939d2b500345f14846a6a7f000eb5f3f4b1613a0000358b20a7829e0000160969d3030e000000187601df9e00000012406951b2),(73,0x0,0x6e548fd80053fd70695f3b3d296f625c00d0df9ecb41732da89000004ec8a0527f61e80000b6ca64c760f7b400003a3b91b6de0ab600000028e9f48a0993800000025017882a00800000005eee6ff76b6000000000a8f44d74b),(0,0x12492492,0x0),(0,0x24924924,0x0),(64,0x0,0x4123b0ffdf1ad14caed870034cd978ab159c3fa529c240018d295d5ba824c000a22c5533c8074000fd66cba04e8d00000c84605d266aa000000cc404ba78d000000ae44a68309000001013a3e1646),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x24924924,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part49_41 : Good [9,0,1,0,0,4] (slice [9,0,1,0,0,4] 41 19) := by
  apply of_check _ _ _ 10 [(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(71,0x0,0xfc0372da7c6974b941a36bcc8669f7817300174f52d66e75d1660000cff8c52341facc00001aa9633c7ed3980008319baffb17bf30000053bfc33cd92e600000095fb6a5893cc000004b3eb43a157980000004119458052e),(68,0x0,0x759adcc087048dd61c909c286728f1772a7ef107e1458d79ea0005267b91f5b750a000010affee31815600006c18a56760f4d00000b06975fd2a5a0000014a934d97388000000155f236e3ae0000000253082266b),(69,0x0,0x83fde54a345ae770db1ed237bede15a6002e193d6c09a7047000ab06744788454580004f94b1b1908986000007808848ebc67000005a74ef4b7bb78000005c911ce956700000005467c2beb4c00000001c4f03be7b),(68,0x0,0x2c380f9f6c1f5a6a25b3de6805cd1cbc12486193a5acca8530070b73666217a4080000420b4e9f49eca000408dc2cf3537af0000008137af022d30000011f42143070b00000282398a916ab000000017070dafb7),(0,0x12492492,0x0),(0,0x9249249,0x0),(64,0x0,0xd0cf69f3f28def18e37006a48ed5fc950021f3357221a389029d9b20f1b1221100276ddf57ed3b0d00015eaae526f91900001749c920074b00000ce8cec3462f000013798999521300000000bc6dd228),(0,0x12492492,0x0),(0,0x12492492,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0),(0,0x9249249,0x0)]
  decide +kernel

theorem group49: Good [9,0,1,0,0,4] (triples [9,0,1,0,0,4]) := by
  apply all_of_chunk _ 60 (by rw [triples_length];decide +kernel)
  exact (join_chunks [9,0,1,0,0,4] 0 16 44 part49_0 (join_chunks [9,0,1,0,0,4] 16 25 19 part49_16 part49_41))
end N54OrbitAudit
open Finset

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  have checked : ∀cs∈([[9,0,0,0,0,5],[8,1,0,0,0,5],[7,2,0,0,0,5],[6,3,0,0,0,5],[0,9,0,0,0,5],[9,0,0,0,1,4],[0,9,0,0,1,4],[9,0,0,1,0,4],[0,9,0,1,0,4],[9,0,1,0,0,4]]:List (List ℕ)),N54OrbitAudit.Good cs (Toroidal54FineAudit.triples cs) := by
    intro cs hit
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group33
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group34
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group35
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group36
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group39
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group40
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group41
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group43
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group44
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group49
    exact (List.not_mem_nil hit).elim
  have closed : ∀u:Toroidal54Orbit.U,([[9,0,0,0,0,5],[8,1,0,0,0,5],[7,2,0,0,0,5],[6,3,0,0,0,5],[0,9,0,0,0,5],[9,0,0,0,1,4],[0,9,0,0,1,4],[9,0,0,1,0,4],[0,9,0,1,0,4],[9,0,1,0,0,4]]:List (List ℕ)).all (fun cs=> decide (Toroidal54Orbit.twist u cs∈([[9,0,0,0,0,5],[8,1,0,0,0,5],[7,2,0,0,0,5],[6,3,0,0,0,5],[0,9,0,0,0,5],[9,0,0,0,1,4],[0,9,0,0,1,4],[9,0,0,1,0,4],[0,9,0,1,0,4],[9,0,1,0,0,4]]:List (List ℕ))))=true := by decide +kernel
  intro h listed
  change List.ofFn (Toroidal54Class.fold3 h)∈([[9,0,0,0,0,5],[8,1,0,0,0,5],[7,2,0,0,0,5],[6,3,0,0,0,5],[0,9,0,0,0,5],[9,0,0,0,1,4],[0,9,0,0,1,4],[9,0,0,1,0,4],[0,9,0,1,0,4],[9,0,1,0,0,4]]:List (List ℕ)) at listed
  apply (N54Numeric.accept_iff h).mpr
  exact N54OrbitAudit.all_rows _ closed checked h listed
