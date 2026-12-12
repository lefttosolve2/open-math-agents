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
theorem part55_0 : Good [7,0,0,0,0,6] (slice [7,0,0,0,0,6] 0 10) := by
  apply of_check _ _ _ 8 [(66,0x0,0x3c08ac0e3b31853610bdcccc7c59233c0c9756cb56663d1501a4a90e7c0b1359252c33fc3016fb1d50002b35f5e6f5e97201b8907997369497800019bd7302adfe5),(62,0x0,0x7bc286119adf8afbbe9fd4c03c0b422221da4638533aac8f3642d873da17ab1e1ef0523d0d73ee6a8b1cf2b3d5772c666d7646e9ef2fc23d84fa7123d68e),(66,0x0,0x40a39949ce0a7179a3a524c683bcad81a00551896d287f5d4800734b92c659d9230011928a03b655ecc40304d3a0d5476f300859c74b9d8b9bcc01b5b2dc44f0091a),(66,0x0,0xfc07cb3fbb5ebf02d3616f45c84565f624a0b051e96722e6809945a1a1d1b0907043acfd5394eac21c007a55eb23e3e587023b5b7829d83209c02139b3fa4f01c0b),(67,0x0,0x1f806408ee03d6d9200478950d45a6e288001e00f8a25d03ed84ff98c2303c36d320000444b3798db8b60985581e27e8db4eee4009ab9c050dd4980010838985c4eeea),(65,0x0,0x12c0db238857b45ff736d2014f7dc5aa81c9268ee9595ed7e1dd2403176452cea00480a037ad187db8972e0297d5d754ac067a19032c80daa60001b3a80b827744),(0,0x492492,0x0),(0,0x249249,0x0),(64,0x0,0xffdbeba5ce357affdb8e262334a8c201d69a0658f3602001662887ca04c4ac021650a6df56ed9d10812d6b981b3391000477ee93ed70e1000009625c2e28d2),(66,0x0,0x2099375cff733906e054482a8e05d440f00172fe4a5d89da700471a726bb77ed9d0158ffcd164faedf4002789f345e7885c102e7d0522e05f4940018b4e0ac49b37d)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part55_10 : Good [7,0,0,0,0,6] (slice [7,0,0,0,0,6] 10 18) := by
  apply of_check _ _ _ 8 [(68,0x0,0x200a94f2e8715d690b4c4efd072d9934c11d692ab3203ffb9c002d2cc8dbc3a7f0e00015408479f290d297bf985906ff6d3bb000066aaecd19667800012fc135d5d775b),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(64,0x0,0x39916d25c9a9edbb48a3c8f91d4558f202c2ffe0fca99720046059f94ee7e72d0b5f8043b6e74b1309f404b6cc6b468404d4f6574a6a65189f34d0ff8a36de51),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0)]
  decide +kernel

theorem group55: Good [7,0,0,0,0,6] (triples [7,0,0,0,0,6]) := by
  apply all_of_chunk _ 28 (by rw [triples_length];decide +kernel)
  exact (join_chunks [7,0,0,0,0,6] 0 10 18 part55_0 part55_10)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part56_0 : Good [6,1,0,0,0,6] (slice [6,1,0,0,0,6] 0 9) := by
  apply of_check _ _ _ 21 [(71,0x140a05028140a050,0x1313bd5d60ffa5a6d707176d88d4ae67c425815239a464033d6a0b002cafc908aa63101600f6443f1a16d041ac00b5977ef82f32545800477ab370dfe6c22),(68,0x140a05028140a050,0x22e3b0bab20daa6828626e59ca2582fb040132dd4d7454300b6051e946f8bf275430000baaf96ebe2f9f800388440d80802bc886397df398f5f57f2),(66,0x140a05028140a050,0x263abc77408d1bcb2838e5b5b116dfae5c19e67928b1e12dd70b4583e2116bf8c0006bb73eca4e53edb037b65f23fbeffd600909eb5449dab0f3),(67,0x140a05028140a050,0x16c7e697dcda8b8a981660306f1feee9730048b0ad0cb6894a20045086413694a65c00a0cdc00b806092403ae9289958ec76d801be92113e553c87),(71,0x140a05028140a050,0x713cb7bd05d1f398abd8fabf015cab4d010003a5e9902ce4034a00194ef9cd9ff0ecfe000207def0d68c29c8007ce00a6acb3c4b980009691a1b7cd3013),(68,0x140a05028140a050,0x22407beb702ceba1ea068de74d78d8468e006fa896706a53a777cbbfa58bfdd8749e00c0d9a865144141b01f20914d5a0d749a00209e4072d26d6ae),(71,0x140a05028140a050,0xfc83f6e15230e0e911d02ce5d8315f3471580b267e6228adef2cb00f0596c1b2e683d96003b86b8f24859d32c0223c95c52dabaa15cb884a488bb686bf64),(66,0x140a05028140a050,0xfcf1a2bb74ff13fbf6cb8e112210f7048071b1412f4da83764cc05ee02affc9e8002e32405ccb026be038aa23bb0699cb9802645955b9def31b),(68,0x140a05028140a050,0x1a2179585d08a40ecc04d176fdd4c2101801bedc90ecd8d699401105c91512491358000327b47cafaac5400567c2bcc1ac295d000a68d7552f666a0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part56_9 : Good [6,1,0,0,0,6] (slice [6,1,0,0,0,6] 9 9) := by
  apply of_check _ _ _ 21 [(66,0x140a05028140a050,0x16f2b558ad03d8405c989848d46580ca3c091cc2ff02d27d370e8c99e945e14c85c012ee89a5e96399f008377ff2ac3e4ff000fb646ebd220b1d),(62,0x140a05028140a050,0x293de761a107fa9200a074271d1ac763431f575afd7def104ba75d73a2a85c038a031e94ee236002cf004f1f60d84111c4ad9f5ded58),(67,0x140a05028140a050,0x26a7ed47f1b8f372375e0a32849392860080f850b960de3190636dfd1a80e35782002fa49a7c6e31b0403f30633945419e6ac2ecf18b63e3b701),(67,0x140a05028140a050,0x11f49d7b0c99ade9f8e6742cd9f767496d5cbb46f97e3744bc4347f088165606d194020bc7d22e2b7beb801d85994af57a4ef001272eadf16eb27a),(67,0x140a05028140a050,0xaed856c382c081cceb3947c116f594f76006c471bae2b7edab309a12300569fd11000c593f3f3d70c86004b40e2c8a319374003140fe06ca4c933),(64,0x140a05028140a050,0x105de2530002903ac91df6fed2f9637806da1421433eae4305947b279836d2d500b99caf7a10084f0005891884d7d08f001ede60f799423c),(67,0x140a05028140a050,0x7ad5555a44943f6b1ef3c71789df4208004b6c5df41eb4c900078065f0dc4c9b80006ba2f7fe19b36e00148a6367f4d92c40005b75409d8d0dc2),(67,0x140a05028140a050,0x29646696b70c17cf243f85cef1e728983848a3a6a307fa727b02fc072c21dfca4180094918441c5d0e88015136a00d30ea9b80049be310c093264),(65,0x140a05028140a050,0x599e5c056366525c9cd26d8d28b818ea604d5b002cae67973009d28e2d6f067ce80f267fa8253867200dd3e950e09d61f60054f0d53bfd80b2)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part56_18 : Good [6,1,0,0,0,6] (slice [6,1,0,0,0,6] 18 9) := by
  apply of_check _ _ _ 21 [(66,0x140a05028140a050,0x16132067aba2e2507d490d6339ecc94e38ac7a02065e42b0ec0103d24b1b1311b1805c65f0b231f619302580ce737b3cc3340c917fbcfa2cef1a),(64,0x140a05028140a050,0xddae5d52c3b072c0424997d3715365a10ab3e14eac1504a433abdb18c007c63500993541a28944c901702f9abf68449900c91d52cace5071),(62,0x140a05028140a050,0x20bf5a796ced158bf488386e1a5193803efab7e5ead1f110df59696908eec74067a488bf6b01990d9e81ab928938740000ea08d19e2a3),(66,0x140a05028140a050,0xf6b064cd5e178a9ac3aec3ad64d25b82825fa2abf59d743480d64a6652c72d10b807a47876605023687992e07115dcb14d800d68cfa6c9c9226),(66,0x140a05028140a050,0x1bfd063787b441893ddb776ac258d5314c33732968b7ef6dab2537e12862b73dd8c01c4ce190156433e021fb78a9764fc1f80085b76c64d152b2),(66,0x140a05028140a050,0x13469da95b08fe5229acff58ca914a3eac039f6a8ed5d502e39c8005bf612fcf8ac0184ef47d10e52b306ec1c01ba955460c0057fcbf6088d7de),(64,0x140a05028140a050,0xed515511d80a3132bf61be6511206dde27f803b9ce40dee8e37562c388f0515a0bdf3a0b016b42ab019aa5117225d79b001c7e6031ea1193),(70,0x140a05028140a050,0x251577106f8593ae39040b7e7f7743f8a8800c6d7b43037264d200da663c721aca246c009b10fa3c77e9780003c5c6c6106ce95180023d950d2b4a79ea),(66,0x140a05028140a050,0x8d60bafb5f73ced3cabdfcef3305695b8f3b6c545ac8393b7735313a083e1032cc05a613bc8dfa9ef701768033e7b207a1c01752c709b74f3f3)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part56_27 : Good [6,1,0,0,0,6] (slice [6,1,0,0,0,6] 27 1) := by
  apply of_check _ _ _ 21 [(72,0x140a05028140a050,0x5a13340e637bee2c49806e202f302f7c68b031603fa00b54a8c6b008bef0afbd703926b982be7d9cef0f5c62b06a19ac5395401ec8b000686e9185fe06204)]
  decide +kernel

theorem group56: Good [6,1,0,0,0,6] (triples [6,1,0,0,0,6]) := by
  apply all_of_chunk _ 28 (by rw [triples_length];decide +kernel)
  exact (join_chunks [6,1,0,0,0,6] 0 18 10 (join_chunks [6,1,0,0,0,6] 0 9 9 part56_0 part56_9) (join_chunks [6,1,0,0,0,6] 18 9 1 part56_18 part56_27))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part59_0 : Good [0,7,0,0,0,6] (slice [0,7,0,0,0,6] 0 5) := by
  apply of_check _ _ _ 36 [(69,0x24924925124a481290001400000,0xab0829e9b4b6bb14580001ff169d77c93ac034b864d58fbd391600008ce0d203cc6cb0e2e97ef2479cdd25800087734f6c00e71800004d27344ef876400387a2593c4a15d6000074a852cc2330b0002c2d212f6b564b01af5ab6239addcda80000022c67fd8820d),(62,0x24924925124a481290001400000,0x2fa6e32bb918773bdc8f183ba31da62378b7217bf7a8c00042781015454ca283448f49dcec0bc0004aeeac30407f00005dc54569ea2c0c8edb6bce8a452000ac9d1452333c802286047054fa52000849d2fb47502c000049f905b77c0),(63,0x24924925124a481290001400000,0xf0da67f39f8e0804c5df6dcebcd6ec28f9b2b239cd70c97577e40f8f39279006091c95ea5eb490c2f2abeab1e528c18b4fcac7c014a900011ec91223ccf2001065fe23c483343d0a2d1cff7b87cf5f57897b90c5b118016acb697fd36b6),(61,0x24924925124a481290001400000,0x561542c2b071851955fa72819de24c005de821e52ca64006b68deb78c5ac000c04e53cb3cad5121e58c79ea161801770c551e2514e09745862ff22d3b0000c390cae82158004cf2ba2b26c6c005a4d1d2baaa2c00ecc535f03f6b2),(63,0x24924925124a481290001400000,0xcb02c297bd77fcd0000cdb2fbefdf5280e8924983ec38d9802758df6aca911a00386ba7e7285906000075a6feec2a4c0d66e9d5f3e1f09805dc66bd6a17a7b000a4b27cba95d26205b1b91acaa3b889be5877a10d60f1000002b009401668)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part59_5 : Good [0,7,0,0,0,6] (slice [0,7,0,0,0,6] 5 5) := by
  apply of_check _ _ _ 36 [(66,0x24924925124a481290001400000,0x3b5d6006f0419b8031fd3586b8f44df00108397dc2d15f0c0042acca8dcd4dd3d0c32525d559ac0dc000321c3902039ee02d4f377efe193f380011e017575f9a2a003f028894a6ac538000e42b6747870de000269eefe0ddb7780000011a1cce2b1f),(70,0x24924925124a481290001400000,0xb288e2e298b22c0001263706310848b920cdafd19733ca9ac714703b8acf2bbcab008cf9bf34dc86322c00011fdfa38df612a150469c39b4c6cf9b80000ac831052a9c38000a322d2dbefb6cf80429b0d65558702f60046d3ef2e238395d800001ad7fa054505d),(63,0x24924925124a481290001400000,0xa1a7105d634b8cdc1a39ad090d09840aed3685de1f67c878d65d81c47d0b65505f07f5217396aec0027ddd120771efc0026ef66e7486df80004db7a7c3bdea0000c9be57f40bac003d2bcb2e921ffc0072cad417a862d00003b2fadb2a494),(58,0x24924925124a481290001400000,0xde3cc18330ab06c137ade5f1e0b9d6c5b7b80eddcc353ceccd08e1573503314761cefa32c00526965e71a61001d1c8d904f8c000080923cb9a21007d1f156f5fec805ba70e3a5f7c02a45e97a39d52f00059389ae89d5a),(65,0x24924925124a481290001400000,0x683092d29e137c00000615e6c6dd4f40055886e7dd3e488000f6c04d8a7372fb3e026c5a27e2d6600000806aac9b746400001888a26dec2a004f614d9a20132c0000335bcfa4be6280000ea33828b556c0341f5a0d9fbe1a200002d9ad5fa88c5)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part59_10 : Good [0,7,0,0,0,6] (slice [0,7,0,0,0,6] 10 5) := by
  apply of_check _ _ _ 36 [(60,0x24924925124a481290001400000,0x77c43600c36cf013f8c8131d479b1969fb83bc733510071a72e3872bc30054c0036293b6b0033aeff788eade0002ec3053a1810a166f87600cefd40000550035e5cfe00217658b22eef200286eb7b8acbf800009c5d1010de6),(65,0x24924925124a481290001400000,0x55a9992794d8b80000186e3e8a0d34029f8a99616bc68200412cefd6312d4400048605e5ac6b62801df74150c88470c000099ef80ff6186000021569dccc7bceeff98a1b2bfe3d88016e0330789400382628edacfbd5576400000a50ed39978b),(65,0x24924925124a481290001400000,0x31a60ac7895530b9dc443a30ddee940298a61320f5143cb6bcfabe36167fd89efab92c8f6c85060000392ddd1989ffc00003e83f5a13ffe575d5d5d4835cff20000281f6db8c25d80004ab78390733fc1764c9779a5a26f64117fe89e74029a4),(63,0x24924925124a481290001400000,0xa445f55f3a1be0d8004c4072ef4e793c0123c96d41296d080342ebd925ed81000034138e2be37a60763b6658304c2c86e9e8e785beb2798002a46771f3905200cd802b1a48a134275ada10d793afc80030a4f33e7143980001e87cf27e7e5),(61,0x24924925124a481290001400000,0x7843dfaf35c1a4ef7cfaff5597bb1c1c3edba5aaaf2922429a960eb8725f1b920607d6d290a19edf2146718e3f819b6fc23422494003c359db22b9ce600121ffd2ea93ef9abe7135e4baea98034f85296d4feb40c06bee67acb809)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part59_15 : Good [0,7,0,0,0,6] (slice [0,7,0,0,0,6] 15 5) := by
  apply of_check _ _ _ 36 [(62,0x24924925124a481290001400000,0xd6da01b02d9e5c5c00009573412c27001f0da41b835983003ce505c8811718002c9dbca5cbdda40142161ad31b0050004705f26a3530c00070e15a9d09860003823d71679a187f0a6642083733904bb2bde894c957c00800919b271f12),(63,0x24924925124a481290001400000,0x380689f3ea06246e00074dbd53645a8807151d83415fff180041b25c07a7d6f80a744b25e98a9767657b2d255716c940000c4b696e746500456fbbc56b08c2003351efae653ee6000077f3ff10f198001bae97d290ff801a4e53d9aadc209),(66,0x24924925124a481290001400000,0x711b08960ac3d000244719f53a21d802b582e3669bbd4604ecb9233077e26630002f53f693986fa29fd471b48db2bb2302c5a1f80db675448004dfb9a4d3641a30000499d36255148c00012149f4975ab300009326db20b3fcc00000afe7ea0d4fe),(62,0x24924925124a481290001400000,0x66a8cd659e9fa8ce1d70c1cb311a054c6278e6d6d8d0004b3cc18a32d1d006fac6a229c8fe000b659e46bf931a01ac8f969aa13058010f057f3051ffa00007ad571a97f9c3889cf843da18e70421ec391f3a1c9c00005de4d019540),(62,0x24924925124a481290001400000,0x59d3481344e24984c134fc8dcadd1b0a3fa69290e7640008629cbfe9d11132b68077cedd0040089ec2cc6cdac0bcd57e370838d7c40006170883ee7420008c7224195141c00041c4d7093e4601663952b3a68df0000004f08c27e4d)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part59_20 : Good [0,7,0,0,0,6] (slice [0,7,0,0,0,6] 20 5) := by
  apply of_check _ _ _ 36 [(61,0x24924925124a481290001400000,0xb26d0736879d0e28a6512d1237ca5800ae7728a3cb55a0188975fe617b1e80013fbbf1c7dcd801cb2ea48feaed014690a8c573c2fb4000b66e1df346d1000105a345ec5a5800534e3c2bc806c09abe5801c8957a002736d2243e9ad),(64,0x24924925124a481290001400000,0x93d77b7918b50a9e002758648e6a7764020f5b5180baba320016be2626f1fc2100cdc7a46f2f5eda023b01910477d9471259a63d18f3ce7b0000e138c96c395a0003341ff181619a0000a3ed4b32b53a0310e9222ad0555600005766cbb03a5a),(67,0x24924925124a481290001400000,0x15f0e0620ecf04cce00005d1a40be852cc04ebb1ba7a0a62db80001e9faa82a42cb18b07797dbca14406000033c560868c24c000210ac4ae07189800001af625fd33bbb755556de1dad8126000198e3c8084388983523e42f8b698110033e6911abe0c51d),(62,0x24924925124a481290001400000,0xf63d6893e1d170ed21e263d3c0567e0004dfeb7cf2ed7001211b36d37efbb0a01d96d65278e8c0000c30aebeea0b00011fe09d2239180000959393360d2000d2b0608298c7800017cc9a0e170b000b52665b90577c000808a416bf611),(60,0x24924925124a481290001400000,0x2c0d0a55b103da3004cb1f8ccda3bb0ddf554f2575c439c669d358254da3039ba145857ebd70006fdd6881dea2027971fb45014fb09a449fd524c51302c3fd36352bab200013ef9e238f5b00002abe696c53b00002e8bd2264b4)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part59_25 : Good [0,7,0,0,0,6] (slice [0,7,0,0,0,6] 25 3) := by
  apply of_check _ _ _ 36 [(65,0x24924925124a481290001400000,0x13fc4b1a551d1f780010440b9ffa1548009c4e41b1a253de0bd4a3f7ca6a714baa57b60bbe89a7550061fe41bd21ef3a8229611664ab78e4600002693bd4ec0cf0038eb8d759dd55b8024185e177794ba80019cc64742ccbd400000a74b29a5b25),(62,0x24924925124a481290001400000,0x7b2106dfda0b00c01b20332f88541b00bc67a460a82858041b1364f9a28fe006759335e2cf26c00a1345ad00868ec3ea839db7be598c00690adda8508c7000bf8e7473450ec87f2953fdbc0d3f003121025758afb92fe7380466505f0),(68,0x24924925124a481290001400000,0x8f04fef8bebaa4b001088aa62eefd44b00fbc461ad9c9fe8b000a3df7058c6726b1a7774b5a9aa2484b005eac8ff3c37c066014a0ec73aa9ec46ce3778db4bae67916c00014fc496240dd3c002f99cb5584a182c0007d249a71ad94ea00002e9426f498eb5)]
  decide +kernel

theorem group59: Good [0,7,0,0,0,6] (triples [0,7,0,0,0,6]) := by
  apply all_of_chunk _ 28 (by rw [triples_length];decide +kernel)
  exact (join_chunks [0,7,0,0,0,6] 0 15 13 (join_chunks [0,7,0,0,0,6] 0 5 10 part59_0 (join_chunks [0,7,0,0,0,6] 5 5 5 part59_5 part59_10)) (join_chunks [0,7,0,0,0,6] 15 5 8 part59_15 (join_chunks [0,7,0,0,0,6] 20 5 3 part59_20 part59_25)))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part60_0 : Good [7,0,0,0,1,5] (slice [7,0,0,0,1,5] 0 8) := by
  apply of_check _ _ _ 8 [(65,0x0,0x3d2183ced01f4219b27f1df1bd3242e7e71d09ef1868f141213117bab8d8d7b000392c93490778700020fea45339abed8f42b782671b4afe00a581bc32ffeba5),(65,0x0,0x43ddea64a4aee14c18c0923ce39606e404a628baba5d7eaa002e571e82d6a8c001b779a0f00f9f48803e3b39b99fe3008000971bd539edaa803e2d2b0d1f27af3),(64,0x0,0x3f0392800e3c4f32b60e7d450e54d9ac0560014a1caef0c3080394e487b04dac004fcc3ce4c3f9530047083eb5f3a46d00c8c3083708edcc001072673f3be9ff),(63,0x0,0xa538292f9dcbc8bc12495e1e45e785642d90c92fc57219e00225a1a7462fb0e000255a47d37a4560144cc5deb68c664000127e3d111dfa00342532e399ddae),(63,0x0,0x829fd510f407bc5a1b15bb24ff2694b022220377e6ec54701f7e78d3ca0b733009325e84fa3f9c40008bee91185bd300529d7c2a762c1a801507fa2232d412),(67,0x0,0xc5ed30a5a8ed621d707ae1c363f47e42c0274a8602dfcea3581834026834197e96020c26138c63b41cc0043aa06f2c7b3638017ca817c2c2dd73000140137db103dca),(71,0x0,0x732c9a59f34fdbe76248f482a3639b90a00001a8222ca703bbc8042686ef8036c016200000637446af93a10000270dc94e11bb714000028f76c7d5505c00000062db5fc02909),(62,0x0,0xa1ff4bcc29c681a82e4870c4dea513100b799d67ef317f800b9c79ccbe3498000169bf97070d880015d8e4eba4bb0020c4c69c0868f0000000138649f91f)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part60_8 : Good [7,0,0,0,1,5] (slice [7,0,0,0,1,5] 8 8) := by
  apply of_check _ _ _ 8 [(69,0x0,0x330ba82d2dc016d650abd3c3b3bd4bafc2bf4e6ecac162d0c2001edca8e9b41749200005139176ab70820001dcb0be2ffd4a3000743180c77cc2a12000000204f0608ec1),(65,0x0,0x9ee4823f04b2d8160078ca06e9521525c0674bc11d4061de40190bb610f89c7ff00106185d119b8ca80212419c991253b400003858d700f2c2000049af75c42a8f),(68,0x0,0x1d457c5e66fae5a8d34f33efbf1a47300073f37037f4e6ea50009ec640960c396400004b9c2e3bbb588000001ee517fb02120000008dc53b624950001e461e389464e3),(63,0x0,0x556fff2f596e0d8f6e23df852547ea90b7228e61c111f99a05beb32f1bd241e632f9a9006365e3a00043dea25e6b0c403bee639026d8a800ab02d0cbb599d2),(63,0x0,0x61d1f1e9fc315421b50f82c758d7f9e8247b2627417643185f58e2de89dbfff000cd2f0fcd4ef7c00007cc8bb67b5a4038092b0f7fb2d8000f8edb6ddc7e58),(66,0x0,0x10c253ace6fcf7a6b30a4fd12734b9d0704484be6d36f17b80001ad500a5222f7f018baa0c1b55e84880ac138a3218eb96601794e8b3756216bc0007a7c7258eb961),(67,0x0,0x85769435641465ff766003cfe1288650c32db0a125f62ea84801be828dbbda18740000410fb091546da0018bda90c2d2def004390e9d79c6e1aa000052e7b1e5ffc7f),(66,0x0,0x113b0c41c9bd27f878c098dc69f88252301d0541c929da53c41b029278c23be722000c7a0cb829bea78368dc3bdd7ea4fab0007ea30e100887f0000b6386736a2bf3)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part60_16 : Good [7,0,0,0,1,5] (slice [7,0,0,0,1,5] 16 29) := by
  apply of_check _ _ _ 8 [(65,0x0,0x34eb5d8f8f817f4b61bbfe3016fcfcd6c13ac8c9a69917b7000292b205e3ca5b0001213da16df1b6203fbb41b39731e2d800b600b2f4c89ef80014458dbcc72481),(62,0x0,0x294e42884e4db6c6adc7b83044ada1001e527c7ad277f33c8c4d548a73f5b3b420d0a3b13d40002e18a94f3bb2390000eeb6c91538a00004dbf6b0dae8b),(65,0x0,0x27faf38383d592faa3fc642ed66f9ce889102da5e430e9e06bd5b36fd49adb304c07c9aa18afc110063c1626f551265c023c669135f698ce00003cf4f72820f1),(63,0x0,0x805e35e832312b62aed25e5cfc57fa98129a6921f62112f046a51b48d5dc56600116245d59cd1ae235f3e3c55f1b81825a7f161897db4784bcb24d1722ffe2),(66,0x0,0x165650c9dd42caa5394d909a2ca9305ff0aebbe43efbcc31fc14b9831729ef473f001efb901147e3b1800756f6cdac3adc600002a2f53cc4fd2c0000df3652e6b8b0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(68,0x0,0xd35dca596365a8e278836816d14f9d97fed479d86f1ff44ebf007561ac54dc6cefb000046b328d954a0a00055d3a51188fe9b000bb9982c2be2a7f0002407b27db3479c),(67,0x0,0x1a359f9bdd8203315cb38f865f4699ed20074af60a92dc6aee00091529bf39b3ec002c1a5f4577443ab80000355a34cfe1d48004991d0c1ffef7200006677a4ea0e8da),(64,0x0,0xf808376a741ff1a7c0e04b323c2d99bd0a4c330dd7f5dd4909e874eb157b2fb900a6f07da516665413190dcf4522fde000479b61ad41e96e0012acaad8a62bbb)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part60_45 : Good [7,0,0,0,1,5] (slice [7,0,0,0,1,5] 45 8) := by
  apply of_check _ _ _ 8 [(65,0x0,0x62d64bb2495744cdee524b4ea7f950a78066944018771139006518e4a5cc82dad0000800dc2f78f3100002c2c74dbe815001d9346b7129f16800199e813f888c26),(66,0x0,0x6caaae0ffdbe437891764ef39d6a94593e2f030713d48929ac005961b62cb5b7a30000023236b1b5fa40001f5cf009d42a700011eb7e004bd5c80004e4808e5f00df),(66,0x0,0x55a44cc91719124c21de225e9b923f6eb3ca52acfd2ed41efc0273089508e5197f00312cb044342da6c0000ef1ac9a1302b00c03f129ba5c98a8000009957b46257c),(67,0x0,0x1e7eca20fe10127e674feee5da298cafcabfb1a9b256a27039005620ae4ef115bd2000438d8b77891a52000cdaadb9d8107400f6b38be4ce79f4e0001bf8d407f76963),(63,0x0,0xb59bfecfac920d3801d689abad0e45082c1c16553a783dc803e1c5bded065600c54937dca9ec18a00ad246db1356e7c09e6c259fe929f480003c20f85b5a20),(62,0x0,0x1f3c121d8cc634f02d8a5693a6bbed0953684b7a821ecf14a23d1f3af2d7050b008d2f75e412640014de719f021fc00006ae17f4b0a241702ab24733c3ac),(63,0x0,0x533667faf35e2145560fbb8002427ca429af2987bc0cf5d822bd9d3f493967600018187cb7edd1a0005773cae35f0580000cb3a06120fe80026fbed5481447),(64,0x0,0xa46570673bbdd1baf2de1b78676264c001c8cf27a29a814206b7110fe0dfd4b20064ffb97bf9469222e890f1c6409a920a1432491c0512f00000019c2aa62423)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part60_53 : Good [7,0,0,0,1,5] (slice [7,0,0,0,1,5] 53 8) := by
  apply of_check _ _ _ 8 [(65,0x0,0x32d65cff16b08d538c6c419330f58fd778b0b95b925d12bde0509579be8ed289a000362be509ebf8180003273a3b93b1d0000a6fd08067fa0800008597b42951fa),(60,0x0,0xd8b679dad5f37f857ff89cf82f503972c6e3944a567df022c77200463c4c02d0c08d7f44dfd0a45780f5436f0d00019066adf4c0601057ba09906fe0),(67,0x0,0x7151acef0342d871b4aaa236ba46625c017b62b90f99253b80036edc1d1b3ba07000460fac9ded48ee00001cb17084fe0bc00023e660f00556b800017ab6c308a7ad),(63,0x0,0xd550dead449ceaa44a781afa337c7bcc010c89887310e0f81d87846f9c962d50029c0a9bf47677e01c0a1b6634a4f440019ebf27ef9c208000030cf76271bb),(66,0x0,0x4dfb72f1f63e45ec90a828b6b39b7bc6ccd160731ee0a063063d97206973987a0000030e81331f2afc0075f1c632fba231007aa33859257a318000162075a8769a6),(64,0x0,0xd2b97b3f854406059a22f03b7ecab88e022add3fc99bfff5000086edbf76bab70001fcca0e32bb7d004b465a0e6ef5a9000020f422b93bdb000c97b418cf7359),(64,0x0,0x153de870faac13dab5136b615b935da80640f6c7dbb67aba10cc751abcdfd69b00990c7998eb68ba000bf4e02c09a0c400b91d4057684ede0005c607cbf2398e),(65,0x0,0x921dba81581bfd710822ed1c1297b87cc2dc9bfa49c3efe4e0486d2d854e8dd43000035474648533f0000b8b6b1787108c3b8f94e081a4ca8600000ed5eed87e22)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part60_61 : Good [7,0,0,0,1,5] (slice [7,0,0,0,1,5] 61 32) := by
  apply of_check _ _ _ 8 [(64,0x0,0x21f7514ed97a712b8dbb9b056b7cb65003d5c8eb4b4be13025f5ba8c92aa073009ed34f53e3f11e0001d906a4f8c123002cffd24ce2ac3709231b3b892556e2),(62,0x0,0xa843950d81ce5615db98ce42a6359ba3d29985a69d99fc0dbff83f79c4b4b00ca656e11b315fc06f290857a6d3db0000b90fba4f992c00005f0bcaa1d00),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part60_93 : Good [7,0,0,0,1,5] (slice [7,0,0,0,1,5] 93 32) := by
  apply of_check _ _ _ 8 [(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part60_125 : Good [7,0,0,0,1,5] (slice [7,0,0,0,1,5] 125 1) := by
  apply of_check _ _ _ 8 [(0,0x492492,0x0)]
  decide +kernel

theorem group60: Good [7,0,0,0,1,5] (triples [7,0,0,0,1,5]) := by
  apply all_of_chunk _ 126 (by rw [triples_length];decide +kernel)
  exact (join_chunks [7,0,0,0,1,5] 0 53 73 (join_chunks [7,0,0,0,1,5] 0 16 37 (join_chunks [7,0,0,0,1,5] 0 8 8 part60_0 part60_8) (join_chunks [7,0,0,0,1,5] 16 29 8 part60_16 part60_45)) (join_chunks [7,0,0,0,1,5] 53 40 33 (join_chunks [7,0,0,0,1,5] 53 8 32 part60_53 part60_61) (join_chunks [7,0,0,0,1,5] 93 32 1 part60_93 part60_125)))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part61_0 : Good [6,1,0,0,1,5] (slice [6,1,0,0,1,5] 0 9) := by
  apply of_check _ _ _ 21 [(66,0x140a05028140a050,0x106a982829f42c2a9990798cff7b3ccb80ae4d362684ae17605f88855386a3d3b065821b1c33fa9ba605d7d4a7ab75009140029b7f166988f4e),(70,0x140a05028140a050,0xe46e860b0626f1d19729802f78bd668f140115b5a257d33846400015be2744c33780c000e84ab6c4cb74b3001afa095a5dd1202c00254dcd096621e0c),(67,0x140a05028140a050,0x3886c943015a648071f3b57da331c7f5b82758da15d803e308156b663b4994556d00007683e9639d8c2000b7e5d2e06bbb1a001011d54004d93db),(67,0x140a05028140a050,0x11041aa2e4f1336333b9dd870b0869de08086adefe9beda88a0005f749044d6fbca0039947c467a98d1c0003ecd5e1009792800aed35ab535ff3b),(64,0x140a05028140a050,0x331bde690d4fe66f18f183e04fea277c1ee5c141935d5fac882b2a393d35491500c0c0f630063ecd00080f619994994d00002ae27504dce9),(68,0x140a05028140a050,0x4edd5e42db7de8b7fc5c11926642113d4c031cc3df8c48f0642106647386752bdf4a01320059e61a198140134cea0b4abee326000075b566149980e),(70,0x140a05028140a050,0x3bdf22684bb5309e842bf54fc1e6c3006d54060f09041c6981d7c016a367d19102424d0005a69bc03b899fdc0018b7122992376cb4000031edc2897c150),(65,0x140a05028140a050,0x4564bbbf0a495507ec72f2ef9bca5419001d89c1a063b5c2f006d3de6c852f8a6000062423e9ee53a00e28b02c2a805f2801db796daa81c9e7),(65,0x140a05028140a050,0x4ac0e12f8ef1e23f0b28965b1ac36393007725936fe3f9d1d0024af15fe3e456a80a2353eb16b7a1b00089021eeae1e6c0000c15de8862e2fc)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part61_9 : Good [6,1,0,0,1,5] (slice [6,1,0,0,1,5] 9 9) := by
  apply of_check _ _ _ 21 [(66,0x140a05028140a050,0x137e444359e20031efb5b0a3d71b208083a2638ffc4fc5522018199b6023f4274c00447dd43b4534d30179153a363ec57300000044ad1035f31),(65,0x140a05028140a050,0x787071b9688d8eca428f15a88a0b8d37e6a214861f063c2d0ce795bf78fe30b6806ff02450fda05d006f13e447c4a94b0045621477a7345f4),(68,0x140a05028140a050,0xd09349c7c9d6473c1026fca597a83f9647003ea45ea7accccf1000114eb9f54d59130000bc5e8e56c43530026fbd1e1c5ce60c00062aa94b494208d),(64,0x140a05028140a050,0x8ecc33bcb188e79117e2c11c7e8625980315655ebcb7b97a0c91b59541d24bfc002f1dc017ebaf36001581d9d84eca6c01bbdc25991b17b9),(67,0x140a05028140a050,0xf466f05d5ec381932e63a905ca3349474474761bc42fcf80bda9767c603d28f6001b677381505db7800038c3b366917ca800d664a0f19cf30d),(67,0x140a05028140a050,0x53aa91ced387ad6e98a137f4be0cb29f801736bc9793bf774001082ac6aad924ee15224078050ac1adc000c981ce11c58278001046b57dc95663),(69,0x140a05028140a050,0x479a1a219bb3941df0da55f81dceffaa6205694652122af1861000067b38303299728000173aeee4afc7b800950cf28a04491880001bc4fe2d9c1d20),(63,0x140a05028140a050,0x382b8cd288481ca181645e46c0a350d14af14d101df495d01ca3a16c456c7cb0d7df095cf110b1800381c0e8d7560a8000e934196e3669),(67,0x140a05028140a050,0x1817ed3eb6c68847a4d765e09ff72c5de0377a297c8c9bc60b0011fb4cf2939af0c0005928731de38154002935ec30c07fe4800596bd2b9521fd0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part61_18 : Good [6,1,0,0,1,5] (slice [6,1,0,0,1,5] 18 9) := by
  apply of_check _ _ _ 21 [(67,0x140a05028140a050,0x6444be60f2deaceb6ccaa8c4c1c26b6035f55ee884a36f54001139116b2d6cbfa000413813bf58bc6403d29965b802899a800033ecf9e14f859),(65,0x140a05028140a050,0x33aba4523faa416bbdd21035b694462722ad118c2ececfd952e2edb768792dd0a8003afbc26bfe7334078643f98a4416fe000018de9364182a),(69,0x140a05028140a050,0x18fc92a95d588b31afebe381f16e30d8d040040c77bcc1f4b566018ae64f1dc8b22bb0014d2e8dccc6d4b6002ea06ee50a19b4ec001dac77b5e14cdaa),(67,0x140a05028140a050,0x909c168af83998f0a4e98241d0d4cd285001534d7938b4d8c20057c3a28bd4413c80285299bbcb90043050a88a4cd27ee84f800686cafb083985e),(68,0x140a05028140a050,0xbb79b7529f3536e4001657c73ce4a7bc3300165b521bd9bebde061665aef0600ac7d000d680763dfaf2fd000074cf45c1957ac000087025e446aa62),(69,0x140a05028140a050,0xb7f74ef1b2036ed3217383842467c8702002181f653e7f9bd80029c29bbc0758f3780000c3581011d19b4003237c474a254e5200000599478051aa5),(65,0x140a05028140a050,0x4f83d0997473b3869b43b26a622a1328012a7b433ec5ca11011bc4690474a883800458f3a133c3c6400a3e189c37a90c2018ee3e3029f627a),(67,0x140a05028140a050,0x1512a64692812a42a3956e7f27d04d7de81055fd6f228972170063907d3dc86f1f80132c125f6b1b3bb40002f62a25b6f36280122f1da4c3666cf),(68,0x140a05028140a050,0x6885ccef2ad00ecebb520f5b0497b6dda05035d1e576008ef8000c325522c7e14fe000f6108629c7fa8001b80c84d92b693fc0001ddac4efd7b1db)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part61_27 : Good [6,1,0,0,1,5] (slice [6,1,0,0,1,5] 27 9) := by
  apply of_check _ _ _ 21 [(67,0x140a05028140a050,0x12a08dee8a959207e1fb310ba6bb5f443e800c8d78745f3b6dd03c9dcc377e080268003a7b35b4a81698c0f9a159b66375e2a800135df9714125e4),(63,0x140a05028140a050,0x485a86108584a99fe12c8e51164ca7311394f4b2533d18d00227dcd979acff0110f926379686530216b698619c055d805db36239f277bd),(67,0x140a05028140a050,0x57ab7fb5c84267aa6184d931824c9c24f80c7241b4870d1c3a03df246efa4748868000031a7701a594280220971b0e5447c100024137eac417789),(64,0x140a05028140a050,0x54837f20e1772428172d04777af8a166111085c6ef17ee14006ca7eb0cc774b9993968f39f9674d004686444a8bb1735000032c0591ec340),(64,0x140a05028140a050,0x37e48fd6faa3db003fd28f388b535570fcdab0f21dbb9db009efe80c6eae5b904b5ad5977beb47df88ac78d845dd6de042f747e3f52e132),(64,0x140a05028140a050,0x9d62bdfa50beb0d4aae827b6a77bc11f0077d0bccc5535e500429e0c276d5ab1000caa93841ea3bf314372cee364a41d000046acde4917e9),(63,0x140a05028140a050,0xdadd27f71eb522aa575f3fab9d0485f00710b2f861067a800efeae555e6adca08d4efa4310bf978236af9e4ee42be280000cea4ac9e32f),(64,0x140a05028140a050,0x75aa69586e90a6e0999c51f4d60ce18093a80944051cb200d21c4c43fdea7348b502f6c778ea0ad00052b3bfd81db6e04c3b816043885eb),(65,0x140a05028140a050,0x1e18edde870994db3adc4a7f73e3e0de5ce70881825d752c33b97a00ee81a410001d3d4984d7c0f25f027db2577d89c28006b4d939e5dc532)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part61_36 : Good [6,1,0,0,1,5] (slice [6,1,0,0,1,5] 36 9) := by
  apply of_check _ _ _ 21 [(67,0x140a05028140a050,0x1d20900b9d35b4b018031c44ff0e3c5f70832f35f24a26bc142012de5cb9815614e40061ecfe46b43cdc402146e8affbc6288800673c9bce165be8),(63,0x140a05028140a050,0x17bf930ff11fa57bac6a5a6d0ec022db08232afc667f7160005cf428119f3dfa0600723442c01ad81dc6e75c861c23e000389823f831e84),(63,0x140a05028140a050,0x1331d5d64bd3d68081691102f43ecc0c8080474750463e8c0957c3abb54ed60208a6a57a53b5728426a10d8928414b98008c5cf7712eb44),(68,0x140a05028140a050,0x4825cbd98c02cedc8601bcdd6cd9f29dd001313740920736f700339660cd2a3dbbf00153f704f998dbdd0006383fb21d86294000002f97cfb149b3),(64,0x140a05028140a050,0x8d8b9ce7c94f102cb2a19dabb16d57b51af244de2ac9d6651fa72c7290a5a80d00196b3b8ed2500d002469744d9a3fd4012d2ee7672789dc),(65,0x140a05028140a050,0x7cda5769b243146fdcb0ff97799775714048f30990073f28af1c624ddc605eb80000c1bcfda19e28e4199584060527f5980000875cbeb1062b),(68,0x140a05028140a050,0x39724ee455b9506284253d2159d52c1040d80110badc78462804db0b6e2641b6514000406dd2221368ee005f58dd6c4bf079a0084c0349aab9067f),(69,0x140a05028140a050,0x68df7b33b00b55b5041467887ccf542f77a00722f1dc049269e5022e5157cdb82d21600282c0e13fdcc3c9400037f5379543557800159636105253d22),(66,0x140a05028140a050,0x4a100970f6459837e378552e38117f4f02aa6ceeec6287e6f03db25bcbda28ba9c06801dea985b9ef529d203cb9b626dfd400618ebf3d0b8e31)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part61_45 : Good [6,1,0,0,1,5] (slice [6,1,0,0,1,5] 45 9) := by
  apply of_check _ _ _ 21 [(66,0x140a05028140a050,0x35b9d7a1ba09ff3165dee11fb7fec05544104b91a4494178d91defd7e21f227dfe406df6a2cfb5f5b46051dac6d8a3c15a30000028c613dad98e),(64,0x140a05028140a050,0x81217148617947f32bbc6f2fdf3ea67c0314dcba6995bf13019a5b64d32fed0d01a43f89bb6c0233083c38b0ebfb41d50019fc2d342c3026),(63,0x140a05028140a050,0x3cec1b622f64dd6c24e501764fd33234dcf20cbe72b9db8019d40711d20106a28c0bc402fb76d30dd6990e8c50e5863e3a6baa5771fabf),(70,0x140a05028140a050,0x2b203aec575334d14f5ce42a74d9803a29000bd19ccd221a023c005f29c49fa52c4654002ed1961f44b0bb5001a8d8355133b4850001bb2a13d9a9b142),(67,0x140a05028140a050,0x8dccc70c9f8c5f61f2e46a8122db05702072c772f4aee00c0138b8ef6ba4180560000995f2af5b9d8c00096d5b0ff3f19f00008a041d6681c77),(61,0x140a05028140a050,0x3c4b99857d639106a6f8a54d86a67680bbdeb1749bd768ea1e028f4eece7d80095af673338ffc5e2deaf86e1b9e008f7f6871c93cf1),(68,0x140a05028140a050,0x4e4428cc378f6781b9e51682e25479e5f82dace90b6c770222402be85e7ed59cb8ee0020607c40dd99eea0011c76f24c8d26cc00045315855add88c),(66,0x140a05028140a050,0x27ce2d07db1202c9c908a0beb3656ced5017f18d7d1432349c087a8a8acf07b17d00014e46e004cbe58034b8083d34e48fb4032a5af8d4688ef8),(65,0x140a05028140a050,0x308fae9640cbe3fe7dbb0d029145be9e815fb9a010f77267507246facb21067a2002ddafac8954612402590586a85d71de00126e78f43897e5)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part61_54 : Good [6,1,0,0,1,5] (slice [6,1,0,0,1,5] 54 9) := by
  apply of_check _ _ _ 21 [(64,0x140a05028140a050,0xa6d7276ef3ff78a5ec260fac9a7dd0ce034f5ea8663df1aa00212e92daea29be00b784029c61ce3806029ddbb3c6bd62004c248182a27989),(62,0x140a05028140a050,0x15d7fbdc36c5433e9d250fa96652bb41c52ef9543d83b91991844c87281ba82c08e30c538a61c002570fc7d51e93411156904eb389b8),(60,0x140a05028140a050,0x4b1cc5d175b97547c3933c539e741d7916ab896f6fc8a630f7cc3a7ee3f003e41ed777c0fc4022a9392e41e454d16904be890a05),(64,0x140a05028140a050,0xb0a38bb1c07dc57831b84e2929e85d36237dd130093cd68a00d810d3a13786a90005c27943743b0c05b044699c323b313ef485df9fef2282),(62,0x140a05028140a050,0x2a25519f35a9764a41974f8e6d201bed9a48c0e4ffe2c15321922e62fbb3a4c3305d2842ed4dc706988cfceb0cb1ac004dea3c01ea711),(67,0x140a05028140a050,0xcd06e2af4d7931f9a1d12bfebd49314ea03488ce01100743440010d7747e0b877fc005aa09e4f6c7faa454e6e3820221302b0000a688862313004),(71,0x140a05028140a050,0xc4fff79260eaa5575596786fdad6e511a001dc027c6b1c1985d00153045c93f8a2e2a00003bae3e25d49a540000531d25767edb28001590b58a22c1e5e),(67,0x140a05028140a050,0x5f19a109075d9b68ff1565b6464f0bc1e813e3cdb97edd80cc03ee49af712cb2e580085eb40b9ecb95505431577b8eebfe1e000000313c629c4bf),(69,0x140a05028140a050,0x5b8e3e6d674f8431a119a355605b0862900841e180d4e16a12c03730933d5f0c46bf00154cc6e2d9062050007a4869306f6b238000005c10daf2f40b)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part61_63 : Good [6,1,0,0,1,5] (slice [6,1,0,0,1,5] 63 9) := by
  apply of_check _ _ _ 21 [(67,0x140a05028140a050,0xbfccda01db4a85fef1f678d09198921302be05f510d484c4a077dfe5aee0d208a4140dbda07604b5ef8002492ada90bfb1a0012ca8bd882b555e),(66,0x140a05028140a050,0x96eb84671f77e5c2fd86b06b0aaf53e3407bd78a7fe36e4bc03fa9b3ab5a115bd001c57a238600dd5b00447011bd488a46c0010d310a5f34ce8),(63,0x140a05028140a050,0x99226b404f51bf932fdbcaa132addd28332a91c11140abd66fcd32107ea990a0013a0da591a1a1c005ce865014888781590fd2d1ae4d45),(66,0x140a05028140a050,0x742a68042ca469e4c64aa31169b4d093c00e5e355a7283e4c002156873621a2684001a9b35f62f26790e10a870667eeacd80000445dbea1204a),(65,0x140a05028140a050,0x32b9bc5635a53f5ffa3502e23cc94b03a0e224fc0154d745c0706327a37d4ea2a00005786742d993f002cbb8e5d6f6965a033c2c45de1741f3),(70,0x140a05028140a050,0x16683b8243c7bfdaae2b3cf621dd730b3f003de74a5ee2a1d49a02da19a4c23aee7e6000024b6b9b06740ca0018d208b12ccf914800292af1ed744ecbf),(66,0x140a05028140a050,0x2c3f2f786b2746e3c3e54a9a66d5818aec03e9761d1c5f12bd001d96b24d0ef304400030d01305963b3073cec09d8bf3bb14024d88639df605e1),(63,0x140a05028140a050,0x1a86e2f24445245f621ad484958f6cdec59082b94126aa0c01fc05db5f6afe2a036b187d03665a54001004b5629b98c004e667d1b4e2384),(66,0x140a05028140a050,0x58b4547f55d67752079b3f6dce1c64ea0ddd1470a6673d9b054f6b796a5cf05d000d86043248f6c320000e68bc81f6e76c00bbf10d07118aed)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part61_72 : Good [6,1,0,0,1,5] (slice [6,1,0,0,1,5] 72 9) := by
  apply of_check _ _ _ 21 [(65,0x140a05028140a050,0x9278aee0dae83421d4742788026c320196497ef1a67fec40033db81a9f389620002701ce86c7abe00012e0a0613bedb80048a25e9eae30f9),(65,0x140a05028140a050,0x2bf32ace44c5d1142c472423cf04619dab0a89aa4ed4d85a30321e7629cb74a168035f2b4ca5992aec00711a60602f43ea009ed2b855bdb655),(64,0x140a05028140a050,0xbc7666bb648fe1e5a325cfd5667940e50ee513f5900ace8f45129e92aab60d6f64ec06d87711685f08b94a558326d3a00020a133d552c22c),(64,0x140a05028140a050,0x82a91a1fe1eae5032aa2a25c0e08c96e06b6a8038763c372007c0f60290d9c1d00660e2f31da6ac002a44035e1523c5800132e819775ed92),(67,0x140a05028140a050,0x435ba6d13c5176a6772c579c6ba5b34b009ee156707045777000105d94298f1cf200ac8c392676539400064f4d1deea79cc8003b950f6eee954c),(68,0x140a05028140a050,0x63b8ced7fc7c80065ce5d115c99c7953ad00ec6d238096c690d00028aa1f2745d7280001a7c76d7b777bc0000630c2dd25e1140000287aca53600c4),(65,0x140a05028140a050,0x55a156fe0170dbb40bb6effd0b16d8c1a11bb146bf537c979787be2761bd7cbe08001ac0f738e186900c4372d479f1888200e441f81703af29),(64,0x140a05028140a050,0x45c2f3c6c4732911f22c57e7c61b74e10c52b30f4ac1a9e80025e2cfe5bec3790100a2281cea913f00025eea528f3acc0000a81e4224cf9b),(70,0x140a05028140a050,0x2112264f9efa06eba100c6528a7e899c2188006a69be7576c85830080fc4b3b0cc18d7c004f3a05bab4f7fce0000165801966b77180000073ead997632a)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part61_81 : Good [6,1,0,0,1,5] (slice [6,1,0,0,1,5] 81 9) := by
  apply of_check _ _ _ 21 [(65,0x140a05028140a050,0x46bd0ddf675cec2f064a680eb7dab4f4608d7e3e6647ead7401067e77cbbea916000b4bc72dab8cdd11103b46004938d2801874f21caa83287),(66,0x140a05028140a050,0x7affeaa6f78257eea55f079059a4cf4b04115dd6590dcd3bc0054b3b4b0f0258140104b87ab829b01d0000f7eb5c8f42a0404228f8cd1432b86),(67,0x140a05028140a050,0x6fc3f73d259d8f92b035f9125d23f2bda05e263076194db314012eb8a335df0206004aae9163c1f23098001e6e54bf8eeab7000b55bb065c26ea2),(66,0x140a05028140a050,0x25980be9fee78acca7733fb858f7fe0ee1183b6dce433643c000f137cb7149f3058085dabdc63dc45ae0aaf150aa56b8c1c004835e3b9ce3697f),(71,0x140a05028140a050,0x165c876578f659a18a17ee0c1062984cf1e801f0df940f62aba7d0101f9207270841ab800105479ffbb5a40f0000331e04b494a932800092ab4c7a17f082),(66,0x140a05028140a050,0x18c5ca74fff81b951c029933de898636d017bcf0200a70ebac0418aeaa1c18fd09c0099790dbb7c3bdc00f9f90970b50db80005a8154a87125b2),(66,0x140a05028140a050,0x4aa32eb95e755c6c8218b3a300cd57b3004af15b6adb4fa31002a2f7279f9e5cd8000456e1c2d40b650004041518c05ccd80010b88a18aba366),(64,0x140a05028140a050,0x9d2d2bdd8f83a5867478616ff2e1ab7544486f393dd04a11000247f7b7b525d90094c856a534064d001f05276597502c00094fae11d1a6e6),(66,0x140a05028140a050,0x39dd0d57a408a11bd62c44bb36cddfe72c5940e4bcff1a3d47e761d58176e79e20001ad7574330ae7e7482e5a3dcdef187002a19d040260a0b2)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part61_90 : Good [6,1,0,0,1,5] (slice [6,1,0,0,1,5] 90 9) := by
  apply of_check _ _ _ 21 [(67,0x140a05028140a050,0x194254a4c579bfdc683e35e8912bbf08e8393815bb51eaa8ad1f4d528120070506a03547abdbf8a219f4001271ff0eb740ea803fbc17107603030),(64,0x140a05028140a050,0x8bac27baa1c1e773f0841108e6e91fe815660198e16d760a3bc90065c191a2cc000e7caf195834530003ac35ad965ca500001e146a3ae2d3),(68,0x140a05028140a050,0x4fc71b90c8b0f850975bc8593cbac958001fc2b6c119bf8481000de219d218cbe6e0445d6b836e1581ad00003d566ea5c90a8000178ff7f3008054),(70,0x140a05028140a050,0x21264fdb23e77207c417f487a5d770f4833800e7a66a73e4d5a880000f174ba5815281c0000e4c98f4adefc000004838ccf10422a800013762f6aaeb0a3),(69,0x140a05028140a050,0x4de1d4661b8f132cb0d74c4349bb041fda00d575559b0a7dcc400041bd7cbfb015b281fd23667a07c0a4100000dec84cfda4c6800012804f056a17f9),(65,0x140a05028140a050,0x52907861412dcc2add429d3b7db2b116a24ef91fdb20e738755d4eec1e68d4ed603400033697c5a93c14083fe643350b9e00002ce07e2b6a2c),(65,0x140a05028140a050,0x11965b9c84dc0694a25426483f40789c22d8fe968f40dc8d6004ab9e50951784d0000047cd44eefa500007b10dbf91341c01a29b0bc83780c1),(65,0x140a05028140a050,0x36bbcef1f0fcdb1e3751177b31ff949c093528eaecae7eb9095d2f582e9d0ae7007d93e867af23af803cc73bddd9d0cb200138e6babac2a15),(65,0x140a05028140a050,0x2964f59edbba0452feaf6634407f02ea024a49bd5bb6f3e00a9aedaf83ec747d8037607ffd1a853d000091cbba778565a042295f765db7f25)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part61_99 : Good [6,1,0,0,1,5] (slice [6,1,0,0,1,5] 99 9) := by
  apply of_check _ _ _ 21 [(66,0x140a05028140a050,0x2430d7538d3551d54c08321afd14977938176418d5471356ed0024ed1b8694975700085b651492facf1000faaac509b1bc9000005247c86a8547),(67,0x140a05028140a050,0x143ae73f248c80b104b9f09e95ee606a8d002d54510c7a6233b007afb29ce25013be00f123d84fa96b27000a2af812b7941270000b9171ee38d339),(68,0x140a05028140a050,0x786a8f2c2f0b5878c6def637c4766a06d003e97c2ca12096f503a2370be84c635b40023f764e2377df2d008e91fa686683b2e000014dafff668059),(66,0x140a05028140a050,0x170053d7853955f7da59ef5fefc9f14743d73fc1a13db8f6d153ad2e165e6b7a700029c5184e349ee502071cbc19a06f6541d4d2f333b06cd63),(63,0x140a05028140a050,0x12982b755b562cb8e7c98fc59aca71ed84d83b72e973198551f5823393e4ddaa001f527c3e95dbdc0042cc20f4cd7360013ce852f7163d3),(68,0x140a05028140a050,0x8bd21ad37b493d87f5577482e31638c77e03df8a27b32760674000b9956f7435fc660001caeec124710e60001ea6afdc27f80a001bbe2bf656438bf),(66,0x140a05028140a050,0x3e1756ca7dd9a29eaaa2dc83328f740ae029a33f51a712df80ce780e564c710b78004cd2a49e3f7f27600099e6bdde70503c0152e6f634e603ba),(62,0x140a05028140a050,0x1368a7643c6f1d474ad149c62e553fb67dd786a20720f447d8d606282633d40de3df3bf717a241f9918aea8288f90001b1e227a68f42),(72,0x140a05028140a050,0x2d3a9f4bacf8093f99f0ef125231e76d63800249b535169fd8990017187b2c7915f727500046c92f1e993c9ef000861c2bd7911074d0000d9c4e2cc518f0b)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part61_108 : Good [6,1,0,0,1,5] (slice [6,1,0,0,1,5] 108 9) := by
  apply of_check _ _ _ 21 [(64,0x140a05028140a050,0xa9b9a6bb3d735771ec4465de28fab6a912cea9b0c0408d1c0057f5f088b6eebe000140b5e33cb1d40bfca8e4ff4796cd000048b0db6cb020),(66,0x140a05028140a050,0x3fbef0e6bd933c41ae212e759fff6abf140208faf2c0cd9da500289a134141becfc0126cf4b07887b33000317585b1192f5000049c5881626882),(66,0x140a05028140a050,0x2c8e012cb3bb3567f35bbc5ec45f305d305d388af1a1bdc27f117e4c682550f9a98041f7bf01c9736cb014adbddbc3c886609f821a8419b1dffb),(66,0x140a05028140a050,0x1a10838a1aa237dc9aa6877cc1322ca104744e61f828d8ccd005407c09efdd7658023c88dc995cfe74002605c2629a5cef400c3adceaf022da2),(68,0x140a05028140a050,0xdec442dea8c3bd728027f0d0126bc6faa004f70bc703689d190009e78000c6b5d8900346a7b9faa90f4d00079ec08aafb60ab006279ace6bcb53bd),(68,0x140a05028140a050,0x2306bfda0116207ebf6cacfa7ddefa54f00151aa041e45370d100f3e1501c69c272700ae0e32d22dedc3c000d8ea01be890c4f000566a47791178ec),(62,0x140a05028140a050,0x1494047804e876fd0b3722db082c6f670bd98a1cae290ef239e2d4032321b3808007f4dd38f8dd0998520d1b3dca8c58f01c35f000c7d),(65,0x140a05028140a050,0x475ba8f97c74912253e732963833e071ba09b7f2976de7ed0010a1c1875ee98e000007ed9864e66d41df857fda9d0467a4f70630ea238d4c2),(67,0x140a05028140a050,0x19479b662535dfc3c4df2317ab8518d8aa81249063c6e581bc0058dcacb4a7febb60005a238a52664dc9c021f15c8db07e1320007fbb43c838bc40)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part61_117 : Good [6,1,0,0,1,5] (slice [6,1,0,0,1,5] 117 9) := by
  apply of_check _ _ _ 21 [(64,0x140a05028140a050,0x83e3338240f73049dd627f0b4fafdfc56bc32421faa9180e12383a621915726100f0fc3e1b81da4a0009fda939ce4c5c0001336ca1416644),(62,0x140a05028140a050,0x1e89c6f845b0335e57f34340520df1c9c28ea00c20fcd9161cfb615a50acb41227b36d854abc80027abbd578854ec67011f3ffacfe8f),(68,0x140a05028140a050,0x9f7fc84afb4361c1b5da08cbeadc4da2d009f90b88dcd35108014d944724697b887000539a7b3f4746a70013c900fa0658c1d00000b953030971a4),(69,0x140a05028140a050,0x393100e8605c55b2ab3ddd2e3b5f06d480a00464706f7953e36e00fe6927a9925478f000f7aeb6a0f25baf80001e20c42b05dbe20006f03d831ad4fa8),(67,0x140a05028140a050,0xd2f0e1e3625d152f7587353b4c125fb0baa69abcd4420e62002b2540c4d37d31c00398728747c23040025097798a1c2e0d80037b2a69064707b),(62,0x140a05028140a050,0x23488f873e0f198e106088b0c017706429fc72e65382ab61f5f3504131e258400011f0561424b9028030f747078b7012a33d42ec74f7b),(68,0x140a05028140a050,0x6277fb55907ddf297df04857fb7ba088d402337a8c81061528d0da60075cf31464d5037a0f59f4a776014007b5b2a6587e734c0016961ff0e456fbf),(66,0x140a05028140a050,0x3d24bd2b5407cbda3fa39b264392861110050aa1ddc31b7d7c04fc1c178b0a1c274044daffcfa237d650005401a2ed7c653401adf68655d2c233),(64,0x140a05028140a050,0x355fd51378849c2a95e9714b8f9f7dc1e92fc306878af76bb2bf53e892ec7c81cc489b5949e60c8e722df62b059245c012e3007e16e44cb)]
  decide +kernel

theorem group61: Good [6,1,0,0,1,5] (triples [6,1,0,0,1,5]) := by
  apply all_of_chunk _ 126 (by rw [triples_length];decide +kernel)
  exact (join_chunks [6,1,0,0,1,5] 0 63 63 (join_chunks [6,1,0,0,1,5] 0 27 36 (join_chunks [6,1,0,0,1,5] 0 9 18 part61_0 (join_chunks [6,1,0,0,1,5] 9 9 9 part61_9 part61_18)) (join_chunks [6,1,0,0,1,5] 27 18 18 (join_chunks [6,1,0,0,1,5] 27 9 9 part61_27 part61_36) (join_chunks [6,1,0,0,1,5] 45 9 9 part61_45 part61_54))) (join_chunks [6,1,0,0,1,5] 63 27 36 (join_chunks [6,1,0,0,1,5] 63 9 18 part61_63 (join_chunks [6,1,0,0,1,5] 72 9 9 part61_72 part61_81)) (join_chunks [6,1,0,0,1,5] 90 18 18 (join_chunks [6,1,0,0,1,5] 90 9 9 part61_90 part61_99) (join_chunks [6,1,0,0,1,5] 108 9 9 part61_108 part61_117))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part62_0 : Good [0,7,0,0,1,5] (slice [0,7,0,0,1,5] 0 5) := by
  apply of_check _ _ _ 36 [(63,0x24924925124a481290001400000,0x9330c26df0f50506c46e7a9f2c187684dd7249c0830d6500042a4deeb8e5fe93786eac73d9e61404cf2b7e6623c6fc00a1ea72fbf9d3f00a2223e93dd81e60da59c4611635ff6037eec76154b97ac20e969ab7c1153500000091b8f1ebea),(63,0x24924925124a481290001400000,0x34a939df75aa82aabc135cc140cf8bdc8e19579d86337a02be1b597640527408b118b56ea7362762d3f39ecaebe48400de6ac4d50fb0800abc63f04ec3f1800d69d4f0091e6a8000e5c988b78a844004ee9ac55ef816000e08f22df1eb19),(63,0x24924925124a481290001400000,0xcbac9d2553a82005ec0949f0c05600080c0e49e429f479b5f784f26e26ef0018486a250579d803562b1bd509f2b40231076481922e20088fbfe8c2b7fee0000ccae5a9ed950000942fe7ee68b9800299a998643df281463053135c3e5d),(60,0x24924925124a481290001400000,0x83ed1ac39bf8c9126454b8fc04987007ab949d8c13090005f97a075f4393a7d0a453520626b073a9a5abb7744000bdfa981e44996522b873826c29903d61967b4631bc0002740448794c800044d337cc2f840005dc9873697be),(61,0x24924925124a481290001400000,0x961154eb4f79805c795c4e044c3028d63615c90abd9975fae8d3b1606c28c6441f7263e898000c7db93cf00b0011c40040dd28920866c14140ed1fc0e59d9b8ead92a980001ce03e762504730e0b99a575236056b2a3441bdfa2)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part62_5 : Good [0,7,0,0,1,5] (slice [0,7,0,0,1,5] 5 5) := by
  apply of_check _ _ _ 36 [(63,0x24924925124a481290001400000,0x5043ea684982c2400ad91da615171281b522f23ddc928e07259bc6a2138cbe10e03efe0ed9efac0558fc2edc2a16ac0005fcea1c4891f80004c82e23ce9320000c6d5f62d41ff4a4f7ddbcd485c5800083ce17b0b95f800094953217df36),(57,0x24924925124a481290001400000,0x28ab06546de81802897881fdb0d563d09cf9b4799a00d5833b3302340fed46da64f3cacbd28c72cf8e60845f3163da653a08ec2ead8efe981001208cd74d06601621097ba48250663d859afa35440917f2f1df0935),(58,0x24924925124a481290001400000,0x482d674d6c68ee801bd9337bbe4b60016437d93599c6c58c95c241c765053053550808354967e51b8f6967c000300d5e2c23a03b88cddac2ebdb007f71579b180340387d395309825392c6b7f133b94871971ac12b0b74),(59,0x24924925124a481290001400000,0x1e6326dccf3f910000517652d8356c006e112ddcadd9832caf35b1aa8aa7391a5d6bf945b00002ee91b27b566a56cffbd7a443e02d4368e7f321e805f812bd71cf996009f70466496fe0000df91d5ba710000189ec0122473),(62,0x24924925124a481290001400000,0xb8c4c01b48381c0000558b2c64d0d002fc00ff48ab56b93853e52e82efe000418c8581cfad7c13731508914b0a400003cec530763180003573db0fa5ff039635e3ae9b329c001f771c0bc2dca0771c653b60dda280000ddb58347532)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part62_10 : Good [0,7,0,0,1,5] (slice [0,7,0,0,1,5] 10 5) := by
  apply of_check _ _ _ 36 [(63,0x24924925124a481290001400000,0x39e99630a13bb3c00037dca31a4ef4c049113ac132c03984533f518592169c12368e5808b0137caf52264ee486f18a196e45d90984928900bb2f421e37aa8008e2b6bbb868d18000887f54f88e270012a3b23d0c8670805b70bb89a88833),(58,0x24924925124a481290001400000,0x34f6992d54a096a6f6137d7ca0a4005d05823ae39d00598558705b4c70656f48827dc8f44f39230aa814711aa60c5638b2764001e1c1b8b668d002485927c3d3b401be474c92896500238702cf457740000277b780087),(58,0x24924925124a481290001400000,0x16f35d9e6770207cced948acdcbd8c8e47624f33b1400bd8b983207941c5b2838fd0f0503b59761b59fb291e71459d973a1c82e6e046fb1354113204124e96e2e4016b86da68d90a120ab04cbf1eab80190943c665440),(61,0x24924925124a481290001400000,0xbdec4e3751d3a6c802e6f86ec54ef6428aeb4dfdcbe29e1f33550c47a59370b875b6798ae75a81c6b45a892105cc2a86bdf603501feb82f27077efc80f000412369e6413f92ff861263ea7f9ddc32977348e3ac600316ce215a80f4),(61,0x24924925124a481290001400000,0x971625201513583800a2cbedb3de25c007558a5d3700b01229da984ef387b2ab1b0f679e004da27d13b6402f32ed4acef29406a8d62001cbab8b4e69fc000b0b43fb964438000c778da49f87de6b8f29478417a200001cf6cdc4507)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part62_15 : Good [0,7,0,0,1,5] (slice [0,7,0,0,1,5] 15 5) := by
  apply of_check _ _ _ 36 [(60,0x24924925124a481290001400000,0x18ccce87465cecf33e1fca8f590bc011ac5add9a78419d15538bccac0190038b578eaf8ead07c368f7a28b454053787b362432d401cdfb74de426910001cce351f33a0ab624e79dc9ad3f002042d2a8d42a40063c2cdfe7a071),(61,0x24924925124a481290001400000,0x3f6309f312da4d80006fcfe66dffef76123eeb4422d10000411dbb3dc34622fe6c742b6d365000002fbacb6f078000300f66e1af360686caed89bdba72d4a415a1ea02ed00062cf7839cb3f40000d7f1e69e6b408d8e75eae7fc3b),(59,0x24924925124a481290001400000,0x2496804ef1d958074c1b615e1e8b81268ae1d926fb3006e1a24f1cea26017c872597cf0860012f237d2f66f00303a68cff1aa60009c7f71c5124400494f1f7a4530400f6cd505d0f7f2de7504bcf6431a00025fc28aa156b),(58,0x24924925124a481290001400000,0x7cb390be35584012693e5088b3d55430d605ceefec39d905f4ab9361d94e48bbaf3e9fc029071edd2ac2c000071e86b5b39c6bf3e34beff9c20206d12d67c274c84851f41d05fef08f6f84432737c4176af0903b117d),(61,0x24924925124a481290001400000,0x37d7f95cdca75df80d7fdd15237ab90023f7a4e958583a3248dbf7592d68d00203dc9b01dad2e1b01872b91f27700a386d1b39cb2860001a70cb8ea1210002d9a136e503b00062c33121c110c0088ca57408f58600047e14d4ddca2)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part62_20 : Good [0,7,0,0,1,5] (slice [0,7,0,0,1,5] 20 5) := by
  apply of_check _ _ _ 36 [(65,0x24924925124a481290001400000,0xccbac69c048ad5d0c9bccd691db7080027e795d88f96bce390f98c34fe80d20024d1154549dfa600309249b594c8eac029e401d1eb7a8c40000868c62ec27da001685f561dd09df0000bc47dcf5783a8001bd3263d25263605f664bf54a4f214),(62,0x24924925124a481290001400000,0xe6339b7b7e2f84873f238988257c3c0052d47c12a019d8192eaaa15059198011bfacb90b4d1f8000c14b03cf801b00e3821ba316cc98007e68bbf23960b372642d67cb978aa397cd1f3f8fdfc20000ac2c6a2245c803d0000a91ee2ec),(66,0x24924925124a481290001400000,0x5854e53cb3ae2140001d7aec822741f00022722c02593d5462a54f8214c9db6594accc7591a2dd2f4008ea85b246e62400058d582277b1000405d245c77b97afe20000065e438c4ac5000040a5a58510b71000007a1491cdc9d0000000289b5a6a55),(61,0x24924925124a481290001400000,0x2cb46a2d3ac52011c46aa52c41b1447429d1ddfc5d42a7bb0cd8a70dd29004ce5756b030ebca7af246f61d700c0003758fc56af0b39dbd557f6436b1000211e77bb32f2000b4ee71204c9f0002bc1c986e742a0052e5fe82ade3f),(63,0x24924925124a481290001400000,0x26a9984f9b01ea957b7c130f0375744013a972173318888009e682153722d4003fa54c2d31f52a0d051e084fbfff840037873b9a3bd38000cbf14b24df0500000d1373f07d114127fbaee051734440000e94c817c09100000fa15d9c473a)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part62_25 : Good [0,7,0,0,1,5] (slice [0,7,0,0,1,5] 25 5) := by
  apply of_check _ _ _ 36 [(58,0x24924925124a481290001400000,0x82c59f3b97bc1d5ff92528e2f0b9507d5fa3eddd8a30d1194a3590f42d01a6981117d0eb40253a09c1442e38661e3257be247c0403931e7babd3007adf3ed8d01cc01f9f2d04941ba0001c93bb1ff48c079ae90f8178b9),(63,0x24924925124a481290001400000,0xba735dc8737358f601563e8d7022b66c0d0d3d8e959fd840c7400bad7356cee25f51cf1e241249417167e8190ec23ac0000a02d601012f00fa9e71695c56db000c3b40df2cc7f4128d6715fd3b0ffc18ae2f916cf375d82c718042138a876),(61,0x24924925124a481290001400000,0x210de154d8f2daf00073e08f19f0c7404568cf68c2fb4739fc6537054da630102668135f00660015b80cf7e630c80035d38e5f2179801d309c043c67611aba2cc7e3fdeda000004bdf49bc5942cfa8d04f28c7d807bcc15afcaf32e),(59,0x24924925124a481290001400000,0x61ff43f2682be259b21c9bf22f93d311708a2b455c800105ebdf2f1f1003115b0598a4c600036d32b3334bfca4469b0d4df3b05e634c2ef7d34a001550b4755c9e80031fd5e1b861fc000d7187d60f9a0092842d18af6f5),(58,0x24924925124a481290001400000,0x26eb30e8bfd5b7d81d3f87e9b45d958626e6540eca9144240b26b7917792a1ac7944e7b864de80df7e6e75c0002c47bb7e8d4c0e926d4e8c1cd50503c53c54ae524003c6ea7e598f0000c68f1128d4bc2f6983152362c3)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part62_30 : Good [0,7,0,0,1,5] (slice [0,7,0,0,1,5] 30 5) := by
  apply of_check _ _ _ 36 [(62,0x24924925124a481290001400000,0x2430364a034090c0081d910c569cfb050cb7fe28865c7c4b38658062f7cb60548aa62306f582af4782152df46e6f00009eff8247831805ee2d18e5f56980006255224372cf8007b3196d82c10c05aabfa36e9e07b025058dc82c94d01),(61,0x24924925124a481290001400000,0xbc7c91a6999b0b196a81c234441ccb40078c5ec435f626003e0ac2c92e42311ba5198c9915768000afda5692b9d412a25da0882629000315c1814dd27c0241739a25776c684edbd4e274eaf44047114b83821f581ebc5c7e501365a),(61,0x24924925124a481290001400000,0x48026d03ff7664102e8c7870697a948abe512b255ad10000b600bda305873482fecd2cd06f382da4abaf24a7ec40002d1fd3c8494a000086b6d16c7df00944f09b1e221cd452ace382c724100000105dfa894b800002f704af4eca),(60,0x24924925124a481290001400000,0x1ea9d722c74c72000a05c7f836eae002309e8ccc5d1a2be114674912b4d004d4bd977f7db80004fc00daa03559af3b6e8b35a6aa01de4eea2990c1d06e70ab66a4ef7801ab8b9edb80ba56122e7ab351317000004dc596bee58),(58,0x24924925124a481290001400000,0x3d9c98856a195c0002aeb4a20568961f07334f8ce428e66bdb4aec9fcc01379b79844ca8c96fb62cc39b8215487ff1b68cdaa20b01a5054c7693005747450ed6cdc00ed8d27939761009030cfe0352111a7bb27a3b5fbc)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part62_35 : Good [0,7,0,0,1,5] (slice [0,7,0,0,1,5] 35 5) := by
  apply of_check _ _ _ 36 [(61,0x24924925124a481290001400000,0x2816c35e737e7ffdb159fdc2b21f402a8d685841de480015461e71908bb9002c9db7687d1ec8000740b16089294000fcc170ddc8d800524dad384d50c0000ceb01f1abf8cf213cbc9274c51d75a3bad754e7de400280ed31e28cb2),(61,0x24924925124a481290001400000,0x500a70f32b45c82b2214861f4890455965238eb97937baa09f5ac1a4255ff6840cd5f1fef88037d5b3f1df2500203ba74107d4b64016463cfaf1ca0d0000d7b4ddc21e90003cab1022ea7f00d5c5febf81c618002ce7d9ba66b49),(58,0x24924925124a481290001400000,0x4631528cb7e5ae40068734c9da76b28cbd4cdcc3894d99e89291e2fe78b19de7faa3a60be5d526e1edd041a01761c9ee25ff9c0555191f5b96d5007896be5978fbc01cbfa3f414c13aa396e0fa62bd7807376240787779),(58,0x24924925124a481290001400000,0x22f33b74022ebf00419d130c7afad0044aebf599f6d400ec6836e2fecb8771d9f3a70e5b409d93fb931fb0000c99662214e218000ffdc32646ee0484f8e3b24751001facef431b21a480487cfd5a3a980003559f431b8d),(64,0x24924925124a481290001400000,0x22c4ec02a0945fdf899b66aeddcdfcd02cf3fb118508575e70b2879333666e4002bf81f8e561e840000453e016d1863298e1ef03f1d548b00002b1e68512977003a85e8f52e096a001ca099cf3cba8b2d1abc36c734335c00000bcc63a21f52)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part62_40 : Good [0,7,0,0,1,5] (slice [0,7,0,0,1,5] 40 5) := by
  apply of_check _ _ _ 36 [(62,0x24924925124a481290001400000,0xbcbd07b442adcf421c1eda62b980a5a3180642a27817d4001fb9d9359e7351d3cb9a507ce80100c0ece2e94a2033356c967de6111ecc0033a643490bda3001a8cf77449274c004664e34e9673c021f26825eae64e8000018609f533b5),(64,0x24924925124a481290001400000,0xa8f42dce5b5360003d4b770a3d552004a096ca8c58fdc00057a0f20d3afda94f12b7c91f6183f0a9765b3cc14337f00634424d6705dab010221ffa6c3246600002ab17b15801b095d767aaf5e465e00e47c16af35c9020008fc1378c001fc),(63,0x24924925124a481290001400000,0x21eb38222fad2a98a400cde61b1f5506cfc44878e0196d07b928f712af8a180fb2bc0a2dc756980002e7e23b5bb6ed6eafe33c0a9b03f800438d2dcb61bdb000e2745cb6825047c6428b5eb1d24fc1edb1f3b689ea5f800006f3ecc39d8e),(61,0x24924925124a481290001400000,0xf1355bcda14b7f6803e353e22e5d8540017f6afee365f88d9289ea46690ed0057c7bda0dfb48000109419a1643f40006fc9cab3d6a40832d18dd04103001ad6342e1bc718800182ffcd8d09881bc9c8a87d37fe8000013c590decca),(62,0x24924925124a481290001400000,0x2f6f5e63f92290000b728998ef6b07022f678ff8cdcb4016c9233503c0c8001dbf60c2431f9c04a42ed544ea5f5000cabcd211946a2b910030f594dc3725c17abe137486c40001ae0470565930005b7a97ef776800000112c6381bda)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part62_45 : Good [0,7,0,0,1,5] (slice [0,7,0,0,1,5] 45 5) := by
  apply of_check _ _ _ 36 [(58,0x24924925124a481290001400000,0x5a05b5eb6d67100d1e8e6b816805baf5b3827d844e400862995fed1490329a00f1a9bf7802cb0e503cc710000f3dd92c39440153fd8eae5534800004ba9c6c186809597e4e65de440043db7b10fbdd0000858945fbea6),(62,0x24924925124a481290001400000,0xc7e57603dbe5034ad187c94e1fbcb099e94b758264d00094a6a8182ba5400285b4dea54c6300076abf85572233000024ebbe8224cc0755092df4a9abc0000d25d1ece1e0c00027a259007f430012a54607f79c7c000030287b6da67),(66,0x24924925124a481290001400000,0xaa57e6a8ee7ec00736669f90f05e1200227d5e02a61013223ecbb80af353ed8002cd05f0813fdcc00013a5ff88cec09b0025c384bae97acf80000aef2852efcbf005314daf0b11fdf8000fb0db0d0759db10a2892a9595b77fc0017de90599c0391),(64,0x24924925124a481290001400000,0xcaf8634204dec000059ab0cdb4d5403809c06559417040004b7920807373cc26f38a95f3d947b01d35cc1e5f378b400012a3f4f70a632000024695522ea3c000016101931a0e200306ac07ba19b62007616f4ca053fc200009574c84ecee3),(59,0x24924925124a481290001400000,0x1950a2460df3eb600c6cc7dff59674049ed2a1bb52debb9008b07cdace200c10775e343cca00f18c58a8781e0016154ad341fb38001f722c50c8c564e8e6d5acc71e795c20fd531c491c0001ab8f531c8380663247f4a4d18)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part62_50 : Good [0,7,0,0,1,5] (slice [0,7,0,0,1,5] 50 5) := by
  apply of_check _ _ _ 36 [(60,0x24924925124a481290001400000,0xb8085866937361598a07e2c626ddb0a76666433a86be4049a653289cee9332e2923aa81cfdc040f5eb26c361cc89ba56aa5ccd070029f329d827ee212c48bca811380bb0c7d6188255fcc0000c4dd6ae1cce907fb93bac355e84),(60,0x24924925124a481290001400000,0x8973eacb60541e8001db81ace844c70067cc0d1bb00b20018a5ae8b9b4df0e7398c622c8361120ec1c5deee16ce8473d26153f3dc508cf1de8433bd90000115f31eabdf06693aa48e531e4101c70a3463f8cc000773ce19c4ed1),(57,0x24924925124a481290001400000,0x73d8c2ff723020015596f4601f5c0071d296b52528008fe13509bd540adcfedc05c1bd0066801dbf489a002ebec1703e67a0009b0c43be44c01ce651d2e479149324401013d70009f8d11c1ed4700044cec2de8729),(59,0x24924925124a481290001400000,0x77deb2813fd282b398318a5266800c6a922902469c0007246b62563bbb92ea73c540b7aa0017eb9607bdfbc0056cc2b27ee1a0012154c0b772ab0507b46f32b223a1b5d67ece232cb4257a2f597dfed4a4a21f4517adc67),(60,0x24924925124a481290001400000,0xeb3417f8de5cc2a009ac599240816e01316189fffe7fe000c0867ea025f24061eaa839522b00a5026455bae71200023556ad429200007d8dc4f03acd0005979b2a1bc5d02ba5ec3809270e1d67f98313204bc007811bb1caee0c)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part62_55 : Good [0,7,0,0,1,5] (slice [0,7,0,0,1,5] 55 5) := by
  apply of_check _ _ _ 36 [(57,0x24924925124a481290001400000,0x6b035299fd316e801b58cca8606a808a49b6fe79ea6095798251618c6034bd7e8b02825800cec0bfcd4b7c0049401b4b0c3001a6d16ac202940003f3ecc5ba5b80036bb10b3dc9ef0e45294ab113800135aef6afe83),(60,0x24924925124a481290001400000,0xf63012e35fd68005135d520cf6900063afffe609ad895bcb71bdfc90806ebf51733c57bf7003d951d0c6dc15001ae71eb277aa90000f1d834989bd001fcd2c019bd6d00922a41adf80140e2100f43d9cd260003434f806cb9f),(58,0x24924925124a481290001400000,0x282882a0689fa4189312732f029919608b227047d7800649dedc5d53c93143380be90da5efbf16c077749e00737aeb43e3190022ec9320afea00a664c1cd8642a800106853757b550008d34f5eb9f901121de667523f3),(60,0x24924925124a481290001400000,0x19a03b7159f209343aee044534208db0d358514b1e09336214807ff88052354471643c546b53da978549010001a63581f820fe24745d1ddaa047a822d9c30fbbc69f000d20336b1a64f013ae5278b942e9077e728090d3581),(62,0x24924925124a481290001400000,0x26360b87dcce15000292db00afd11e00600a5f74e99d3b71309d241fd4fd115564fd4996a436419e67957a459f0700007e2ce12ca728002ba63b37a6a6800998b399ec848200e418aca29b3c9e0232bf24df2513a81b4f1ed47e3e95b)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part62_60 : Good [0,7,0,0,1,5] (slice [0,7,0,0,1,5] 60 5) := by
  apply of_check _ _ _ 36 [(63,0x24924925124a481290001400000,0x585f27e9798a45a000d45d997c349924385cb18a3715ae0000f54b257953350937a0c8a2be0a820acd667e56518a2c438e558cda0ae7180001328046b56b20066399a7ffc60760005185f61fca84c0019c5621d621df800b5cd037118c8b),(62,0x24924925124a481290001400000,0x1df17dfe4564813619c0fcc69f59d340056fe32fe50fb54004f3906ce0b8d700849159abce6b3006db99a9a020ac305f3bb289ac182cc00001261c81c1e6000001f38493934ca9b45263b40e6b31b652555a2c8d32c0348009231a2c22),(63,0x24924925124a481290001400000,0xe566ceb47442842a00e8b80e92bc2af01d0d67673edb6890068b97a5415e3d2ab8fe8da3e10cd24046d496da4fcd7680085da3e4f27c0d80001bfeea28acbf0018cb56c1c8fe7e009794e720b5d9fc16976fcb6290a970002f3202b168ed0),(61,0x24924925124a481290001400000,0x3e94440a97581e6ab1e576f2041b800624a7d61595f948094bf2cae820da003159ef57eb0d705e8a05dc7c91c2c15909959854d4a40673dcbe98b61860001728b2b54c3f802fbebeaa1fe41800014fd1b6ddbac10403798ffd15fb),(64,0x24924925124a481290001400000,0x860b3bb883140f8bbcd46c17f08c32505272490190a723c0094e11e64989e5d00076a34b6da79d30004bd523ffb40810000f2d07a5cb7e100019f93b819fc8100c57ea15560106c00027384d7f7708200017b3d3f7dd5f1000118264c0d2833)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part62_65 : Good [0,7,0,0,1,5] (slice [0,7,0,0,1,5] 65 5) := by
  apply of_check _ _ _ 36 [(63,0x24924925124a481290001400000,0x243920f660b7a20000e152fe84ec5a400a02637d28c7b8000167decd5c9417ab7977d3e55933280000574d391201d000730ccf7f7270e0000450a788778bd00199108c5ea2f6201aafc4b61be53f0000ac1e46d79da2000014759fde5e65),(60,0x24924925124a481290001400000,0x1d617449c40e17d2e7abf5833de7d204da8336c4d45e515e4ed90058b8eb0060db1b6aea63c0035a66b676abd020b52039f3d1abe00030bc8279328e001016b37284b000017fe1d9246e26c3f304b46e15b7c00006ee3a8b8653),(64,0x24924925124a481290001400000,0xb540fcd10c21c0012d4558e5196350019faf116e18fc40000c507491bc96503fef11b7834e4fd000554a2b1d5495a00fb42bf0071525f031032ebb3d242e90000005509f3b65a000044ef11aa12e3c5c8878fb9bd5d1f0000530a83434e9b),(65,0x24924925124a481290001400000,0x616e765806456a824844e76471ccbd804bb428a3ae330f00a69576b4eced566923265c2401b4c1f80009404cace94958000ad5f472d8141c2a8224d01a391b3600109a4cdb32928b0930bfdb95d9220580747ce2e297c9a4c0005b6d8af207c14),(61,0x24924925124a481290001400000,0x8ef6e7c17d69d6c4ad3cbc3188c650027b9d226cdf34a009abaec2c92e6f00102b701b35fef80010d29f7a9a9600052e6fae0f46800080a45ce5a397c00034f2b777e059003a34cc639c7ff000045327deffb820053044158db101)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part62_70 : Good [0,7,0,0,1,5] (slice [0,7,0,0,1,5] 70 5) := by
  apply of_check _ _ _ 36 [(60,0x24924925124a481290001400000,0xe8161a8acf8df53028c33f7f660a0201615d9c18a0f38011f6f125330a760fedd4d744c02600000e36b035029c00001d2cc8325300011449a56d8acd000f02c98dcf15c000039c2095f67854b150b836dd6aa05e2c1c34fad6c3),(59,0x24924925124a481290001400000,0x5c5d4d8ce4521b0002a801c7ff59c00446a4e53c4472806cafdf46b9bdb008063398fc816c00e57d9bbd4620283e04721aac14e00065d6067a62d000001280e2763020142259e55583d40006f82a59b8fc803190cf556f209),(58,0x24924925124a481290001400000,0x2cea82b1020f9bc061e25dff543594125a1503f7a8780b6fe608acd165d12579e67fbe4f826ff2355e2d19d009750954c33f6c0010fbbb9e7607006919a9f77bda800e0e10347bfaa04b20b9421c05ac005237cbde214d),(63,0x24924925124a481290001400000,0x1c494fee85e5deb20b1f0b6a440b3300ef09fba14cf9168d43a88cc04e7bf60011b992474db97e26a13511550a345025a740a381098048fded09c56dc962032015351e27a4858000f5011c34850c0000610b6a5059c20546901e5919789a),(61,0x24924925124a481290001400000,0x9c654934e30228defd018e61e1d3c776d09aa9b7573f6e3809740480b930a56e894847463780013dad09caf07400ac4e34eeb3d3803001ecc9e424df0000209a55e80621a101e1182e64940005e56c69cfad7a0077f1b7f9f81dd)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part62_75 : Good [0,7,0,0,1,5] (slice [0,7,0,0,1,5] 75 5) := by
  apply of_check _ _ _ 36 [(61,0x24924925124a481290001400000,0x21dbb750202704ef69970e7c49c041a86ec0fdcb01a0048b026d7891a6061a61db791235e2f6b4e7b322acccbad5db841996f16652f5c8f457c462f00068d9d306762a00007cdaa423b2ac00001faad5b84f000df27d2411d38a),(57,0x24924925124a481290001400000,0x13aa439bd7b0a446865355cee2b6c8d7ed4c95a64600fcfbb448273b01083946cca4ca80027176963bd270b5dfba8fdc0ee88da20593c87530007c1f9408e5a0042cc918e739ec02a0b31b8d69d800b056ae51b861),(59,0x24924925124a481290001400000,0x4161668198398e82fb6391b44777408658d9e2df543d87c0e4c7930d7e93f0c5fb976471ca004402609d4caf4000ff7d524875a033ecea434c008502ba19c9e98d08801c1b093ca2120fdfb65a7f537b3200038192b7e07c1),(62,0x24924925124a481290001400000,0x1c68e5fc04bfc6c4002bd150eee2ee7a5128728d2e02cb002a9b13b0130a19043508df74fd79046fa8462e54c3a361842cecfbdd2cf40001403e63f1eac42f569460c76b56e0000052ca42cdd810002e50747d6c7e000000387a6d8835),(61,0x24924925124a481290001400000,0xf070e5b56848171001f57f9f5bfc0000d86097c0a21ad40007a2fc9da649e007ad456a0c15428000ff332cf4d2b00a48480667e798e00125b168bed8b445a1ecd9be042f48004bc6c5d92123c7062ee9eb200f5400024108758abc8)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part62_80 : Good [0,7,0,0,1,5] (slice [0,7,0,0,1,5] 80 5) := by
  apply of_check _ _ _ 36 [(61,0x24924925124a481290001400000,0x60d5323922fadff6cc1424264e443aaf75cb1b7e61212af44a159d6b6112fb466f60ccbe48142d5ec229baee8000cf6b4322dd6216588c5957e25b9000296cc1c67c57800c2079aa83e3d001883b7e57bca2c00002beec29a3fb),(62,0x24924925124a481290001400000,0x22ffe90f0c809f940012a701e8d49f50a5527a3eb4525de78716afcd8b129c19f0dfccc73070f000020f6ae1bfa210000c2e86accc6480001914b01d387f00a5981b3c9702c4063603c97540ab3009a617898d81cb000023d6e2cfdb12),(59,0x24924925124a481290001400000,0x213c66534a887e2001b76bd140a7964b94b60ba7483e837a94e5865ff148b300b53b4ae528009f774487fcff000ed1f4725cb7b0001732f16ab4110037f044c8c04540c1add1b5c8ecb04aeafe94c221c3001d7a286581ea5),(62,0x24924925124a481290001400000,0x153e0713348b6dbd9252a315b862120dd0067ef3fa705805a49359575cadc5a4eb88da60cbd4801198cba5cfcecb0010192b2d65352c0067839b75d109600492080594bcb28002c55499381d1b00041e3697d6372c041c79679b8e1e4),(61,0x24924925124a481290001400000,0x5b7d877f3588ee202d3fab665de4fe00009bc4e722b59c003061251af43ccda1f4374b7a8f7710bc27de5ccff1fc0081df6be15b4b63b5defe91a0aa3f0062f09173bab1ffddaeaff576951fc2695795f06d7e7602eee32c2cb3abc)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part62_85 : Good [0,7,0,0,1,5] (slice [0,7,0,0,1,5] 85 5) := by
  apply of_check _ _ _ 36 [(65,0x24924925124a481290001400000,0x65667616f9712900002fe1030f035940018ae104339fb2804c794f8d31b06f4971a210b81e9b212000001107d082c784000dc80efc4d99e00031aa2fdfd5d5990003b6e1e6a504bc0000d6801cc3bd250029b5b470039e24a0000c1647aa50533),(59,0x24924925124a481290001400000,0x18c40b007526c1a5b6b77212b12e3036aa876365f379272ad6907b5c78033a19c420a866e4cf546c8d553f640016dcbcfc211d8185d1ebe9e44ec084c344396703c809881d4af8cc6ec0027a22c5412692c588b452abfeba),(62,0x24924925124a481290001400000,0xa6df7478283fb3f03305979e6ebe13502c09a5cdcfdd3501846713d855ed540032ac6d16a71f5000b8d914e82b35a0aa9fbe8d67d0d70000e12bde73db6e6f2b2e5dc8320f54001e3907d56a704001022e64fce4db800002c9c76b7cbb),(62,0x24924925124a481290001400000,0xe8912d395d4acd5053ac8713afa47bc0e02f87135342390016495983aa90bc01a3208c5656b070000c6a31c7d7c0600b7442d2eaead0c004b505888ffdd300165150fcaa465c0022202b6dbd31300119711f952f6cc000adfd3abb9e8b),(64,0x24924925124a481290001400000,0xcfe2335b1d3e96bc724c2489b664239f04f273b275c0a2180048c5ef3ce84bf412bbe856f9cdb0be00073fbfdf7e20b2000072252162c21b06436493c349b63f1f902d10c16463ff76ea2f85067b20ff01dfe614b485d7bf007657d67b900024)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part62_90 : Good [0,7,0,0,1,5] (slice [0,7,0,0,1,5] 90 5) := by
  apply of_check _ _ _ 36 [(60,0x24924925124a481290001400000,0x1a73a9ba2e95b587c324deb464c6d00f61ed9ada7a5e98ac0f6f7e24ab500235db071ff0dd0054017031be6290004fc4f7ecd7d207f37834ee54dd40032a6fc86e05020098eb97a603f480003be4a6de3cb8000039744eaad63),(62,0x24924925124a481290001400000,0x48dcd4ae117365000156f14f7d83a501f652c62329eb08009d30d8ada52df0023cf03af1446800030b9fe979655300fe7868c078be9c00a67ecd16632cd000048fa2bc7c266e6cb677200287a7015fac3b5042a0280bb4315ec47fa50),(59,0x24924925124a481290001400000,0xef7c375f867daf60026e0906a160d80476b01a3e724c81e3278e9ab627900aef7655ebefbe11cc5b4df6728ec0048a4a80051e6800ca069f4c06d4002ee91fd868b2200a677474bf889c4c4b77b3f2372a0000e0bbcb1e9ba),(63,0x24924925124a481290001400000,0x1dd3da9e9d63f1200024d3f5cc126200364a6e4662520200084101961e593600ee471e598f12931687ba78c36fff9800061def0eaa9b08061d59eb47026d5000013824f5ae92600084ce37f11d82409263a9435a90f70000002fb617214a),(59,0x24924925124a481290001400000,0x5cd2ae14b42ef18db4d1f8c50b847004a5999ec92546c9a3c913e9e03cd011108b801ff4d8017ee4386052f0808099339fdf5d00f15c6d3e5c86120035c0228bbc6040bd2a43d467a7341d10dd533a6d9c000060e08175b5a)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part62_95 : Good [0,7,0,0,1,5] (slice [0,7,0,0,1,5] 95 5) := by
  apply of_check _ _ _ 36 [(57,0x24924925124a481290001400000,0xb466178aac46af80071433f72e055b98c3ae86e5180083f97fd28dfa009788ff62e25bb800115bdc4a29a4116f53a90334ce5006dc9a8be17d01554b1fd94e73000d139a05afc1c045ac7d476d3f2001145beb8e172),(57,0x24924925124a481290001400000,0xa37b1eb681a02d00f4b1ad7d6ce15a2696cf2e2b690724e38051ed91c008a3ac6d84a5e9b8041e352fedbc5590e4f6d6f632246aa411902ee70ddc9dc4ef31250cb353da4cbc2a8031fc9af248d320002d2472a4e05),(58,0x24924925124a481290001400000,0x7d19329f5c5d440426d74e2de390223eab72917c9e62c7f23087371f10332433798f715490f41bec5f358f148afec44212c4c01611670ce2e83141dda972336704031870cf990dab0001e245a5af674038215a78eca17),(61,0x24924925124a481290001400000,0xb55f106835c127280032c67883d7d00025f5df0cb9bb403684b305642fead00301fbb9d5e4ba000623ebb23852140378b83d6950a3c005bd1d063ad82300f81002a4b21cab60aff3131bbf8040009ea5163634ac0001315975c00b2),(62,0x24924925124a481290001400000,0x2b4dbe5c3ae39c46ca5ca3d3203c9011c8e4dbe12c6700269a79c96440f4068ee71215d89fc40007f0d52cb0590000009fe18074a80037bb6e8fe0e5810000628265e582ab1b838bbb830e9ca0454c7a41b1c289c0098b2ed30fefba)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part62_100 : Good [0,7,0,0,1,5] (slice [0,7,0,0,1,5] 100 5) := by
  apply of_check _ _ _ 36 [(61,0x24924925124a481290001400000,0x7ab3329a4923a07c78070f46951d6890dcf8ca2fc3c4014bf6b011314f0000116219ceaf930009a87df9aaefb40004e0e2763bf2a000ad4fbe8930e302f0188f3ef575381b5a65a2dfc949000264249b97606600003eac909b65a),(60,0x24924925124a481290001400000,0x136edba386d31b6793f0c90b91dff9000cf0b3c7df3c1001937ea3f8384d43a5e13f119ca250001c85736cb99404e63a84f23bcca5399f6dde91d996000c90f5854b50a00067ee0714824bb40cac1225bb4bc0196c1a49ed21db),(58,0x24924925124a481290001400000,0x48b75ad7b61545018fcbc62421ddc0dff086992257c42c565cef5d4694f0d01d83ce303918acd1f0d4b767f10d842138adbb302330372e5fddb30073437804c95ccc8bd72714b725e00395d5079195c800db830e7ba5a2),(60,0x24924925124a481290001400000,0xb7208baa82d0975de5646b22fb2342e150ca332f8ae5000bfd70108e5db05c6297ecb63004000acb40552cf2917ac963211b3af700000a9d8fd59d30472c4cbd678003f97ae91440ce8e70cea8b57fe404ef0100c44997499db),(67,0x24924925124a481290001400000,0x1750e462d7d034180001f0c94a2746a3a395a6984ae0162a800e8caec8ed44f439000bb038fb3341b840000a5f9a524672fc00000a4d0db0868d800cb677ccf398d3f001369b64da99907e00477567ed009dafc000738d1250b2841000193a25422758d6)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part62_105 : Good [0,7,0,0,1,5] (slice [0,7,0,0,1,5] 105 5) := by
  apply of_check _ _ _ 36 [(65,0x24924925124a481290001400000,0x46e90b320814bd600025f0dc0b99113000186dca24e11268000c29af36401034f4cbbb843bcc6b5600000f40643f94988047d06a8252b4d7e010ec886a477cc7f0076d3da26f6922100041772f32b5f3fc0c16e5021fd2317e006cdcbcb4935b1c),(62,0x24924925124a481290001400000,0xf8f519189e4b1fb402aa078ea57c5ad0043c2af97d16ff00007aef9bbadfcd0020f23fcba943b12462ce6424d4f780005ffa514b99148003ae318e0700900000494cd969ca800003689016b26b50000003eaa6293c80007299fa1cbcb3),(58,0x24924925124a481290001400000,0x75418951960043c02a65010a52af42b7fececb823b80133260efc79ff4061ef0b90b64ede873734c9b266e00001dc2a2c6683c000b6a02d9690d0079937ee5ce06c0093c71079009101a80aa2506237faf203be5352287),(61,0x24924925124a481290001400000,0xacedb6cd2d5f88005527a6ae9cbd8030bbe4dc1bf4094497ae0f937b5dd007d51bd39e1657008da300c71728c95c91e2cfea48dd03bf9de84882c21d038905f08f675ce0001f2c3bd0b685000c7b0a6ecbc7cc00001b76985196e),(63,0x24924925124a481290001400000,0x1e2027078aaf1a0b54bb09390de25401e24b726ca513241d484bc75d0072d00726ad7ca8ad8e8018dce8cb72ce78c00021fee90c0b298000a9588de6cab30007692ec3a99a6e0000021097f8321803be24ce03d8a198138e4494999bb0b)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part62_110 : Good [0,7,0,0,1,5] (slice [0,7,0,0,1,5] 110 5) := by
  apply of_check _ _ _ 36 [(59,0x24924925124a481290001400000,0xfc48d3dc061696005c3f43ab58d0aba8c7f6ba4c9d20034db727f818dc08d00f67a648c85a833997813c60fc006fb55e163fff800a52aee2c99bf0b7278bbf22c7f60009a07ae5221fc0076fa3d0773ff816c4170b885ef0),(61,0x24924925124a481290001400000,0x3833416c023a6fa0004ee06ccfcbb10579b6eb2cb2a358000d543e10cfabde4b0cf6d46111fa80179eb06cd367c00b6c2b74fb55e440000d7a922837f1b795a40507eb4f000126fec6ab18f8800cec6f9aa2d18400180a92a115bb3),(61,0x24924925124a481290001400000,0x9c4175621956680085ef68a93a98c27e281212b37bf5166e9fef13165b9004f55609f6f6d2000072a2f6864aa400184ab4d08d58411b5201e7e5117103135a2deb8b412807771d8f52c58540049b2b0a406d2a00fa6395652f655),(59,0x24924925124a481290001400000,0x228dbaf27e6d4006bff1a02f03802cb32f27415f15803bb01a0c28d4f00fdef6df743e3f03e7b2ea9cdd4dc00066f2a5674f480009d521713b54076d8e85e1bdb6a000e02d262f129c000df1639f2d0c8000661b25b0fb4),(59,0x24924925124a481290001400000,0x2c82902ab9a61fc001f3b57d5fc18c020038aaecfb8883e38773bdafa1f029b819dd496f85441d9ae6d317724014194766bf361810638aa269addd0004e4e5126fc48000bd0e2b03f6d00387e7cc06e44d006967195f4c478)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part62_115 : Good [0,7,0,0,1,5] (slice [0,7,0,0,1,5] 115 5) := by
  apply of_check _ _ _ 36 [(65,0x24924925124a481290001400000,0x5d2fddf38ddc9c0004e7bd36063ad7406b5718008d4ce7800026e8d23bc542084d98c3510cb386a8000084b42f00bf48000428d7aa02cb680002576145f55068003399dc8254fe8c000009789a29868880008202fbebf0b8400000d9c7f3d02fa),(64,0x24924925124a481290001400000,0x621e5249a0951a88c4189e657241af3f000f6c25d06f61700001fbf7b17b8e7500c7d588614171c000023107ef32d7ed00837a2cb0e449ef172398f57feee8c50da785525a33470c1503a759c7a298ff027f9942359ec7ec0006cf61796712f2),(56,0x24924925124a481290001400000,0xd2d03be9c7e5dd00b156bec3bb9c9ea1fb667def28005f085dd55fd096f280c769e3a0015802a4f290394b3813dd418eaf11c285b45ba3781b7eb01b63560b0025be9c2cda6f699d5944301cd00061116d34d8ed),(57,0x24924925124a481290001400000,0x385fece5ac3094d9308e7ef21848e95d81d016fd72008b91467eca90060ff9c5cc9dd4803bf79b7937de42a69ceebf2d006006ca7304ff8bd003e67dac40e7194f601ad7ec4041e3f4d435233abe00036f2dd8436b),(65,0x24924925124a481290001400000,0x4a5562323b7a00000e2c8a9f6349c072836a61d1a72ba00c8091563865a24d11c68009d913c678000109deeb624db40d69043596a4ac16000359bd0aaebf350000083b837b9315800046499dd3a1e140000c301bdaef1a6000002e8bd7223af)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part62_120 : Good [0,7,0,0,1,5] (slice [0,7,0,0,1,5] 120 5) := by
  apply of_check _ _ _ 36 [(61,0x24924925124a481290001400000,0xfd2614e57e899303bece2a0073c87419647f8c00ced62003e692d62f7f0e00409ee36dbc1c88ab71971368e0090ebb46b5b3ce6b2c007b0741c99fe319eb6dbd232c37650001b1bc5f352578126f206cb9b07ec00077ea2ef8bd06),(58,0x24924925124a481290001400000,0x271093039d3f2c32d8dda162784380f970a8f4d3251800bb65ba035bc5019240e1993d23000462e84c0f5b90105c6f727e0494000c46a2542778003d635dfc589b003e7905f3a66810bccab1655ebfe4000d38b5110ef2),(58,0x24924925124a481290001400000,0x786b2f5574d540f829ad723b3f9025fab7444362c4127d9f5a01feedc69c06c29b393f4037101a6628ae6001bca07313010800178987c1987c0abb998e3223104000654fb250bd6000059069a7ee9800c7ac4b0ad333),(60,0x24924925124a481290001400000,0x13875bc5d5ccf4d074f09764e4d08d02fadb5031765343c85182c89345bcae97d38a3462b3c0011e96bbba5bf3001726eba185fdf6a13013e16e73230c2e281debc4f33157e9935ec28e83001c449ac3a726300a110f9abd59cb),(62,0x24924925124a481290001400000,0xafec559c7c636b003200c2e2bb625d1a8367cfcd293a100022cfa910c39c43e688db4e38764f00821be6ff4ab9f3000107c69b6942cc00010cf27b7dda3000fefb79b8bf8be179a09fedc36697000d7aa4abe6d9b800002094cd972c3)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part62_125 : Good [0,7,0,0,1,5] (slice [0,7,0,0,1,5] 125 1) := by
  apply of_check _ _ _ 36 [(65,0x24924925124a481290001400000,0x9036070c43488aaf0355bc1395274f09000ee7869594583894f057cbdb4165f6841cf53a7cc79067c00077c8e2544206ec00dbfdd8d50030b60000867deff064eb0001c73879886d9f800045ad95e84dafc92cd53b592def9fe0a1ce5f382df0144)]
  decide +kernel

theorem group62: Good [0,7,0,0,1,5] (triples [0,7,0,0,1,5]) := by
  apply all_of_chunk _ 126 (by rw [triples_length];decide +kernel)
  exact (join_chunks [0,7,0,0,1,5] 0 65 61 (join_chunks [0,7,0,0,1,5] 0 30 35 (join_chunks [0,7,0,0,1,5] 0 15 15 (join_chunks [0,7,0,0,1,5] 0 5 10 part62_0 (join_chunks [0,7,0,0,1,5] 5 5 5 part62_5 part62_10)) (join_chunks [0,7,0,0,1,5] 15 5 10 part62_15 (join_chunks [0,7,0,0,1,5] 20 5 5 part62_20 part62_25))) (join_chunks [0,7,0,0,1,5] 30 15 20 (join_chunks [0,7,0,0,1,5] 30 5 10 part62_30 (join_chunks [0,7,0,0,1,5] 35 5 5 part62_35 part62_40)) (join_chunks [0,7,0,0,1,5] 45 10 10 (join_chunks [0,7,0,0,1,5] 45 5 5 part62_45 part62_50) (join_chunks [0,7,0,0,1,5] 55 5 5 part62_55 part62_60)))) (join_chunks [0,7,0,0,1,5] 65 30 31 (join_chunks [0,7,0,0,1,5] 65 15 15 (join_chunks [0,7,0,0,1,5] 65 5 10 part62_65 (join_chunks [0,7,0,0,1,5] 70 5 5 part62_70 part62_75)) (join_chunks [0,7,0,0,1,5] 80 5 10 part62_80 (join_chunks [0,7,0,0,1,5] 85 5 5 part62_85 part62_90))) (join_chunks [0,7,0,0,1,5] 95 15 16 (join_chunks [0,7,0,0,1,5] 95 5 10 part62_95 (join_chunks [0,7,0,0,1,5] 100 5 5 part62_100 part62_105)) (join_chunks [0,7,0,0,1,5] 110 10 6 (join_chunks [0,7,0,0,1,5] 110 5 5 part62_110 part62_115) (join_chunks [0,7,0,0,1,5] 120 5 1 part62_120 part62_125)))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part64_0 : Good [7,0,0,1,0,5] (slice [7,0,0,1,0,5] 0 32) := by
  apply of_check _ _ _ 8 [(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part64_32 : Good [7,0,0,1,0,5] (slice [7,0,0,1,0,5] 32 32) := by
  apply of_check _ _ _ 8 [(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part64_64 : Good [7,0,0,1,0,5] (slice [7,0,0,1,0,5] 64 32) := by
  apply of_check _ _ _ 8 [(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part64_96 : Good [7,0,0,1,0,5] (slice [7,0,0,1,0,5] 96 30) := by
  apply of_check _ _ _ 8 [(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0)]
  decide +kernel

theorem group64: Good [7,0,0,1,0,5] (triples [7,0,0,1,0,5]) := by
  apply all_of_chunk _ 126 (by rw [triples_length];decide +kernel)
  exact (join_chunks [7,0,0,1,0,5] 0 64 62 (join_chunks [7,0,0,1,0,5] 0 32 32 part64_0 part64_32) (join_chunks [7,0,0,1,0,5] 64 32 30 part64_64 part64_96))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part65_0 : Good [6,1,0,1,0,5] (slice [6,1,0,1,0,5] 0 12) := by
  apply of_check _ _ _ 21 [(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part65_12 : Good [6,1,0,1,0,5] (slice [6,1,0,1,0,5] 12 12) := by
  apply of_check _ _ _ 21 [(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part65_24 : Good [6,1,0,1,0,5] (slice [6,1,0,1,0,5] 24 12) := by
  apply of_check _ _ _ 21 [(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part65_36 : Good [6,1,0,1,0,5] (slice [6,1,0,1,0,5] 36 12) := by
  apply of_check _ _ _ 21 [(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part65_48 : Good [6,1,0,1,0,5] (slice [6,1,0,1,0,5] 48 12) := by
  apply of_check _ _ _ 21 [(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part65_60 : Good [6,1,0,1,0,5] (slice [6,1,0,1,0,5] 60 12) := by
  apply of_check _ _ _ 21 [(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part65_72 : Good [6,1,0,1,0,5] (slice [6,1,0,1,0,5] 72 12) := by
  apply of_check _ _ _ 21 [(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part65_84 : Good [6,1,0,1,0,5] (slice [6,1,0,1,0,5] 84 12) := by
  apply of_check _ _ _ 21 [(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part65_96 : Good [6,1,0,1,0,5] (slice [6,1,0,1,0,5] 96 12) := by
  apply of_check _ _ _ 21 [(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part65_108 : Good [6,1,0,1,0,5] (slice [6,1,0,1,0,5] 108 12) := by
  apply of_check _ _ _ 21 [(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part65_120 : Good [6,1,0,1,0,5] (slice [6,1,0,1,0,5] 120 6) := by
  apply of_check _ _ _ 21 [(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0)]
  decide +kernel

theorem group65: Good [6,1,0,1,0,5] (triples [6,1,0,1,0,5]) := by
  apply all_of_chunk _ 126 (by rw [triples_length];decide +kernel)
  exact (join_chunks [6,1,0,1,0,5] 0 60 66 (join_chunks [6,1,0,1,0,5] 0 24 36 (join_chunks [6,1,0,1,0,5] 0 12 12 part65_0 part65_12) (join_chunks [6,1,0,1,0,5] 24 12 24 part65_24 (join_chunks [6,1,0,1,0,5] 36 12 12 part65_36 part65_48))) (join_chunks [6,1,0,1,0,5] 60 36 30 (join_chunks [6,1,0,1,0,5] 60 12 24 part65_60 (join_chunks [6,1,0,1,0,5] 72 12 12 part65_72 part65_84)) (join_chunks [6,1,0,1,0,5] 96 12 18 part65_96 (join_chunks [6,1,0,1,0,5] 108 12 6 part65_108 part65_120))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part66_0 : Good [0,7,0,1,0,5] (slice [0,7,0,1,0,5] 0 7) := by
  apply of_check _ _ _ 36 [(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part66_7 : Good [0,7,0,1,0,5] (slice [0,7,0,1,0,5] 7 7) := by
  apply of_check _ _ _ 36 [(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part66_14 : Good [0,7,0,1,0,5] (slice [0,7,0,1,0,5] 14 7) := by
  apply of_check _ _ _ 36 [(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part66_21 : Good [0,7,0,1,0,5] (slice [0,7,0,1,0,5] 21 7) := by
  apply of_check _ _ _ 36 [(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part66_28 : Good [0,7,0,1,0,5] (slice [0,7,0,1,0,5] 28 7) := by
  apply of_check _ _ _ 36 [(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part66_35 : Good [0,7,0,1,0,5] (slice [0,7,0,1,0,5] 35 7) := by
  apply of_check _ _ _ 36 [(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part66_42 : Good [0,7,0,1,0,5] (slice [0,7,0,1,0,5] 42 7) := by
  apply of_check _ _ _ 36 [(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part66_49 : Good [0,7,0,1,0,5] (slice [0,7,0,1,0,5] 49 7) := by
  apply of_check _ _ _ 36 [(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part66_56 : Good [0,7,0,1,0,5] (slice [0,7,0,1,0,5] 56 7) := by
  apply of_check _ _ _ 36 [(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part66_63 : Good [0,7,0,1,0,5] (slice [0,7,0,1,0,5] 63 7) := by
  apply of_check _ _ _ 36 [(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part66_70 : Good [0,7,0,1,0,5] (slice [0,7,0,1,0,5] 70 7) := by
  apply of_check _ _ _ 36 [(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part66_77 : Good [0,7,0,1,0,5] (slice [0,7,0,1,0,5] 77 7) := by
  apply of_check _ _ _ 36 [(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part66_84 : Good [0,7,0,1,0,5] (slice [0,7,0,1,0,5] 84 7) := by
  apply of_check _ _ _ 36 [(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part66_91 : Good [0,7,0,1,0,5] (slice [0,7,0,1,0,5] 91 7) := by
  apply of_check _ _ _ 36 [(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part66_98 : Good [0,7,0,1,0,5] (slice [0,7,0,1,0,5] 98 7) := by
  apply of_check _ _ _ 36 [(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part66_105 : Good [0,7,0,1,0,5] (slice [0,7,0,1,0,5] 105 7) := by
  apply of_check _ _ _ 36 [(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part66_112 : Good [0,7,0,1,0,5] (slice [0,7,0,1,0,5] 112 7) := by
  apply of_check _ _ _ 36 [(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part66_119 : Good [0,7,0,1,0,5] (slice [0,7,0,1,0,5] 119 7) := by
  apply of_check _ _ _ 36 [(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0),(0,0x24924925124a4a9295b6956db6d,0x0)]
  decide +kernel

theorem group66: Good [0,7,0,1,0,5] (triples [0,7,0,1,0,5]) := by
  apply all_of_chunk _ 126 (by rw [triples_length];decide +kernel)
  exact (join_chunks [0,7,0,1,0,5] 0 63 63 (join_chunks [0,7,0,1,0,5] 0 28 35 (join_chunks [0,7,0,1,0,5] 0 14 14 (join_chunks [0,7,0,1,0,5] 0 7 7 part66_0 part66_7) (join_chunks [0,7,0,1,0,5] 14 7 7 part66_14 part66_21)) (join_chunks [0,7,0,1,0,5] 28 14 21 (join_chunks [0,7,0,1,0,5] 28 7 7 part66_28 part66_35) (join_chunks [0,7,0,1,0,5] 42 7 14 part66_42 (join_chunks [0,7,0,1,0,5] 49 7 7 part66_49 part66_56)))) (join_chunks [0,7,0,1,0,5] 63 28 35 (join_chunks [0,7,0,1,0,5] 63 14 14 (join_chunks [0,7,0,1,0,5] 63 7 7 part66_63 part66_70) (join_chunks [0,7,0,1,0,5] 77 7 7 part66_77 part66_84)) (join_chunks [0,7,0,1,0,5] 91 14 21 (join_chunks [0,7,0,1,0,5] 91 7 7 part66_91 part66_98) (join_chunks [0,7,0,1,0,5] 105 7 14 part66_105 (join_chunks [0,7,0,1,0,5] 112 7 7 part66_112 part66_119)))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part67_0 : Good [7,0,0,1,1,4] (slice [7,0,0,1,1,4] 0 8) := by
  apply of_check _ _ _ 8 [(64,0x0,0x413e41d15be5c5ba8a00e4648f143a5c06d45a90932d9d3800354acd2508d3810044a46ce0e724e43e7684dce52ac16c00000c77f575cef9a8dc727f3796bcd3),(63,0x0,0x242622c9f632d08da0b928c125cf1984006076003d86024802e9e4a6545596a0013d7bbbbaaf8ec00083aaff69b8bd00023f06800a8ac9000061d43927211f),(66,0x0,0x69c8902163ee49242f0b22ac885ac2142302e94ad8757d68c0025b55022bdcb85008f45649a47335ac0000b5a3c8c0807a894a281aab1aaa2f400001d3125b9266a),(59,0x0,0xd9101e10dc51bad1ea7ca41424acc03c58bdad6428a73e76fe594ff7aae0000629a79a2fc20a5cb983c96aac800496dca4e22150072253c1aef625),(62,0x0,0xed86b06d1813236992e34576ed201c50967606d87fb4848d6b50b16a60f43200d8b419346fced000226fec7afbcbc008b59fec030cd401b2b6a63dc5646a),(63,0x0,0xdbc80810acf0352c88c76110bec5480052e0b6fcb053d01d45d07ecdedddf0025b0065da1fe6402c176df0b84de0400654c96236ef978cc46b85c43ece60),(66,0x0,0x2c74216dc9cf5e8395cea2026a931478faf12355670bd8c0000bd6d9586f6837025e14ae7340992fc0000406db69dfb9702818a2effb4015300146b7db117adf63),(66,0x0,0xbb9a57c56ead80048330aca1feb2723ba44cf68a5b784f8c33cf3844f8f9c37f002319a63936b91d4002a33924bf52ba30017cb4cad5c5ee4c000033bf9020fbed)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part67_8 : Good [7,0,0,1,1,4] (slice [7,0,0,1,1,4] 8 8) := by
  apply of_check _ _ _ 8 [(67,0x0,0x74935c5c3649985d573b0fe033624f16c0009fe7be9214fb780027b9fd823d4341000bd6ea3af149aba00005c21224db787802516661905b8ea188351eab2bd9d46b3),(62,0x0,0xb637629112e421bc0c9db23e823a08616bcf453b77edd24265c0a19df47c9434d490ff6725ef0001dbf8732dcbc34011a9d11a9bd9718000b1c22125a704),(64,0x0,0x117fcc41fb49c0418a57d6eca143e930001f341e1ae727f1011a6616624d6459002c04df403d6e4e000154c761a494ef00003e09f1f85eec00000ca2fa43e2e0),(63,0x0,0x8fe8a6a6603e96b9e9df7b29097f4696c29ba81b239aa108000ac074f0cf13c0005890b300c4fb600a5006f3bf8b830df69f3bffc2c5a500048152a02d2962),(65,0x0,0x88f3cc0e4681d6c7012a30e103b4a5704077e3f3300d29df8084293c9743799f30020978becb82dba00cb207c3ea19465c8e6d0541cc9c8d2a007c845ecdfe9475),(63,0x0,0x1e00bb4936085f026d2e2158e2d46277254e37184c3456810f3f478bd8e25b003127b5fbe0781c000b1db2fdd84c480016b2251c8e6a48000027a3b9f4b2d),(62,0x0,0x183c1e0b7a2639cf74940d77e750fd528553fff3f96424000a98cc0cea7662000eae65645d32e000581f3a11e6640580c11f56dbb2cc400c41c55fc4a6a9),(66,0x0,0x65a6cf51669592ecc1e86e36f3b931d0cb48dc01777252bb8400316d2480478e620000679ff80a7b1e40001b432a819d4a20000b2b0cef4dc2a000000038163d4916)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part67_16 : Good [7,0,0,1,1,4] (slice [7,0,0,1,1,4] 16 8) := by
  apply of_check _ _ _ 8 [(64,0x0,0x17400c589744a80788cf282a804b73c0030c366a184acd5a2c06c298e5e59def0000b4d22180b563000069698c4152aa0003b84a529eea9b0969b28f1e69df2d),(63,0x0,0x16d0f61fe7f335c38a610c0405d51fb6716e9b7b03fea025fa7fd93e198e600019751a616171e0004054604c71e6800002f40c7ef0e600000636345b8d02),(63,0x0,0x5e5ddec88322ba211a0abd58c532149c424608da788754e045719eab66a6fdf0b9e042dae46a4a60080b64d13988300044bd143c7e5f0b800049292bcac2a3),(65,0x0,0x35052800f8fe5e31c7f5c066db78c5d44077d2c9267cf20180008d0c1220a167c0001d4b1c225623000004de3459314e0800237ec04b24320200083518e86250f6),(66,0x0,0x6c556dc6ac18462953c668aff7e25b113b1d72b377d4e9480bd8303db800bd120000016a5d46d31b000033a17648268b300001038eb17503d800afb1c34b218270),(61,0x0,0xa9d2ae03771b6b55bd082895b29b89c2d88f39612b159a0006e94db7f2b640000810c920a7a4015b6d49ebfb96bc00040883afe29e80b0d95c6b68ba43),(66,0x0,0x16a2bd6966ee24e0cb66273c3808a5fd49d6c938428b6141f4001ac5417a86265a0007552d9b1d70a60000119407304b15a000006a6984e137dc01a440102a40c250),(64,0x0,0x2865ed98f6e27690b5b28bbad202f3f902b5ff15348cfdad01a552e1dccb6de80001d77e0d8918861cc3b61e6287881c0055b1fa2990ea0c000000071602fc54)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part67_24 : Good [7,0,0,1,1,4] (slice [7,0,0,1,1,4] 24 8) := by
  apply of_check _ _ _ 8 [(65,0x0,0x3f6eea37332c0dc9e3c174b7275cc02000f0d27dba6f2cee002daf94172793c5302d206118426ea6d800061dcf1cfb4f100c12e1f6e3afbba202e4024a66923872),(63,0x0,0xcace0fc56b21ba3e00ff95c690eac6901d73ee5807823d8a5340e9a7597231b006df28eee5de4840002a2fa8cd10b8c11453a0a2494bdb0051b4a89c63d8f3),(63,0x0,0xd52a9c614eb41278d3825f29ff6255b31885ed4270d92800145f8913fa1a1000267eb890116600002b24954691212367358962e76edd6512f9fffcbd33ae),(65,0x0,0xab37a21659fa9c0412a9fc6e0a8b9b9b805c2f859d3e301ac03cd954660b7b05f000018edbfa7ee26807810b7e10465f7000bacf1916a51e222cf9b3fb802c7c58),(64,0x0,0xe5c30e50799e45ca6d28b7ed996b0da804922e26140957d5248a0b0ad66681310177e491b2de7d1200553a4bdca18659000016fc97445477000002a456a5ba54),(60,0x0,0x28002123ce108f96fbf0dc0e263140d7b8b6ea7d1df50308e437aebb7a2006c5990dd6edb027bb6d8d7c37629c00608e35d33b7310c6b13ae2cd66e9),(61,0x0,0xdd5a0e2e6aa42cdee92b3e02513f33143b92904a07d2003128b00b096cd108491392b4df39a01078a44a6c555e015da02013df16c201e147217888e69),(64,0x0,0xf5a568ffa8e5e62f95c7f5a99bd93e2011222fba307410201a66e08a054e9f4006027c6b90f49d700957e0e9e8d63880000c30c3caa744c00004f7c87362582)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part67_32 : Good [7,0,0,1,1,4] (slice [7,0,0,1,1,4] 32 8) := by
  apply of_check _ _ _ 8 [(65,0x0,0x37496740502857fa1d016512ed05c88837868ce90524a7d0a05ac88bea2070184000dbe95fb7cd06b000e669b40641beb004d6cb2059f80e96000000b94a53f37b),(63,0x0,0xa060697fe7a284960aab1615d9ad3c601eafa636ae9415a001ab61a8634d5ce0000da63f1d996400261eabbe3855c2804c7166c84ec7b60001270596458964),(68,0x0,0x4a36da53e4c997d0e0500a21bb99e19efaa6e12553c779000004e93aeeeca91000000adc1f787273d02fc43d0cc25ef6a400e16e705832acbf40000089ed5d684c93),(63,0x0,0x8b1bf733a4bcee9908e55723ea555d003901b98f0e4615c801e73b2efbf4d080d98da5b230a1960013c598a264d2e6c000271515ee90648003846273c9a822),(67,0x0,0xbf8b50faf11f47addbd86762761d870035f278e8fa553e60001d69cd6445743d0137bdb3ca9b251680000e484e15b994d000003c3987362044000146efc30fd0dd6),(66,0x0,0xbded96e1cd34abac0e4c19c76866379dfb5a05050794867dc00c349faa64da2fb00107d9f826483ba404e175dae4fa2110000006b1943e50c60000dbf06907a90ef),(68,0x0,0x1038fa9dc2705433e03b2f7a540c0b06e6001f13845fded090200024700d57bbf6bf000822eeab65ec90f000110755dcf46b98f1ac8058e3f26d6360000002342c59d16e),(62,0x0,0x28d63d61cbac45837fe62133ba6124108f11d2e6e26a4d0025435d38cd9cf90e05208bd2dca404a823ee8195de741000081d3594199480000046273048c0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part67_40 : Good [7,0,0,1,1,4] (slice [7,0,0,1,1,4] 40 23) := by
  apply of_check _ _ _ 8 [(66,0x0,0x21cee0d8c5fc91ace17fe037c131d1272012784bcaa307110405718014b0d276fe000023368f2ede1a80009f0c3bb2e888cea36513ea1ba64108000009a953fc1467),(63,0x0,0xbc9cccd96432cffe1425d9a844f5cd142df0718e4ff740d04f919ff1c52c50500046d09f414a3e00001141f3812fb3000002f2e1bc300d000001d03407d133),(64,0x0,0x8eb6b3405f7ce3914e148d227d1412ae4da7f3aa44b1be5e146e93a73d231a96000120c9a08d80460000131849aeb4390002627192e6847e00000819fca0e4aa),(63,0x0,0xa3be2e2a224af716120915617a66f0c8795c2b332f048b304578ba8a6ee68ee0000adac4af4dd800058c6c10f1f2a9800001214041bf95802c65f78b2133ae),(65,0x0,0xd4c8a6af5ec97a19a8f54079aeba16090129d992c7f81da6222fd41ef73d0f4b0056b3606d373e0d88000089351c141180010097db1c987bf00003e3a61126de31),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(66,0x0,0x4a1ecea1faac09724384cccb03050201485f95b89de72433c000727a24ec1cf6ac000f14c6fb94012440001842940ffbe400000ec9dcc4a197d000023ad8e1b45223),(63,0x0,0x6b9a5e715af6d74491df44423b07c221e4d3ec5d014f03f9841b2c825eca27b67c79cc3a18620033a58d7e418334017a693b416ae010000000eb5aec732),(65,0x0,0x3976b9396cacfbc6c3d4db09c7e23305400ec0d0922e7ed42000260342d70bfd000000aecd716a5370159130efe405e28001d8b4eeb8ff12f8001195131f452a8b)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part67_63 : Good [7,0,0,1,1,4] (slice [7,0,0,1,1,4] 63 8) := by
  apply of_check _ _ _ 8 [(67,0x0,0x3da47c7bd29b9c08746de47398023955eb993a2f44fd82500015b5d00c61b9aa0006c56714905fb80009b45c1e7fa823b3fe5accd50d8e305e000068169a390f84f),(65,0x0,0x22df5c09c2f919bee109c83e0728571301ec58953deceb54802d4f179f6cd4732000125adbb299dbe0001fee2e1c29def002559dae403d0d9800065faa1d5253a1),(66,0x0,0xdb2703da8e84517be88dfd52869a25821d5940cfd9645842800270320267aeabc002a28dd39f9907640001ab95a2f85a03000269a3484bfbc9c0007e8ac93a0c736),(65,0x0,0xf19f9a72dec26d0c3e50a5c5f46277d80a61d52f16be4e180183c8eba25be6870027f160e269beb8000038ce0392cba44000578e3ab1252420000066f2d39586f),(63,0x0,0xa07e6fe4d7fae673835ffd34137019dd113af0e1034e47b00c635405a4ba4ae0001897d6d78ff800000b58ea8c45a4c000160426e3822b800051cc63377107),(65,0x0,0x226edaf8d578b97c8c2695b1fb1489d8003abc05e543061c08d2b871ad1ea22e0010ac4405aa8e1a00000666fc146f1e80f69e3dfbffaec7a0000016bc56f0267),(65,0x0,0x2a34c57eaa38ceddc73f4ce80f3facf4800ece0a315ba401c02bb57872ca4168d000091dfde35936a0000475130c207da4000001078b2cbdbc000a0946e5daddd6),(64,0x0,0x4ffbdf614541e1cbb91f0b4765a3bdb204f342d128350d00231409a4870259001bacc7382f5906006008a3d2367a6400002c0e3d9c85e3000546118fcd23c7)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part67_71 : Good [7,0,0,1,1,4] (slice [7,0,0,1,1,4] 71 8) := by
  apply of_check _ _ _ 8 [(64,0x0,0xdca17b5786c36d278cfa2a0c59e4dfe90d5516e22b4710a500188c7e1e172c340015b58eff488e4c003c3f47079257bd000000f4d940a4e00000872a304123fd),(64,0x0,0xf6af43d2b4424032b89c138458f998a721ea03d2281e603c6077a2b521c0800005d66bb619948004ede297763d87f0dfc8aba6da3be7f000010d6ee5d341c),(64,0x0,0x5d7249d000424e6300c88cf641c81020d59440584a9a97e800424b8f8efdca6206d188a56bd3aa2c025fc1efa4939d7f00067e6265d9d7600644d0289452da94),(69,0x0,0x9555f062d5405ec995b167ac6827d5980019b643728d7dd94c2003cc3d13194333b80006ea5d13cb6d8780001b0ab298bd29dd2a77c6737c6af0982000010531a413b440a),(61,0x0,0xfc92814c35659f5bc33d55d438ea09d8cd6336b1e1bb76fc48b8f5888bc0013d9d0568467882bac0dacb2c19600237cb5461a4238251a3b874235d79),(63,0x0,0xb1fb40add4ea08fc707e53b8e974f09c1eb65a21e81eb12001fc0802283737800027a22c038a212000c1e486451d57c0004cbd482e20eb80068169b73a6c0e),(63,0x0,0xa6305a6e345677d407bc94296a65f5f40262a8b30716f7285066c23d5d72efc04b0594704f41972044065c1bf2cfdc0000683a2bf91f5a00001300a58a1f4b),(66,0x0,0x26e5c6616051746253810b6f4f366457eee8529dbe82d603500231fbc94cf2c5420000046b9813ef918000095c08f3e152302db393a25c85f6b0000000a93414a8c3)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part67_79 : Good [7,0,0,1,1,4] (slice [7,0,0,1,1,4] 79 8) := by
  apply of_check _ _ _ 8 [(63,0x0,0xb043db54ff499d53ca2bb87700e5d610479b0abe30ee8fc07c5dcaaedee42b100e7edbdd403bd62000937cc71d0ab440add86748b67140800101b304bca2b3),(64,0x0,0xd47480a8ca6efd05adea8738f8264cadee75e02299c659051421a9b7044b95004b3e76c1f5f7e200012c1626400fa6005ed495699050190000015fd83d800a),(61,0x0,0xf91d2348872504500c5108d9fc1d600c3804845513d55a00ba8913e3583a10010a13a2eae28f000530821e54d68c0020c0bc104ba7800003a55ab2be8d),(63,0x0,0x800650afee8f01bb5d5df297d7082e701563acc84dbf0cb800738b73a42f78c0000155e6c22d0a600173cbdd2f92a6800000c7b9aad6bf8000043ece3e2ce9),(63,0x0,0x913c121752331c6890202dbbc47e54a01c227460589c67002772513e48698a0002bc7e467d74a009a77372d3117cb80006e8ddf4ab8e98000059ea67acc24),(63,0x0,0x59642d19799b9bd01a67a12b043bb7b00010a7c525f18f80022bd936a6a73540fc2ea0f4d1c63800006066551ff040ad09e50ebaea3c5080005264c3512268),(67,0x0,0x123f68b356ce5b49f808f3b97e7b44e9b000a1ae1d87e5596600021ea5fa926c82700099e6a21958ae4c0000617ac3529591c06edd34c5b7b54b780000007d987e89a9),(62,0x0,0x2e43247e8e323deead71cfcfd245a7c0a713c869f4a164a710d51fb2af111c007759c3e0426cd4035534461301b0d0007a6f844f6669800391a440057350)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part67_87 : Good [7,0,0,1,1,4] (slice [7,0,0,1,1,4] 87 32) := by
  apply of_check _ _ _ 8 [(64,0x0,0x1fc04e2092b1053fa8949378c840dbc062dacefc2676a1200030673bd4b17a7025d806f43d757cd00486ff35bcc821e014246a22d98426000033cc294fcedd4),(68,0x0,0x7842de169bfb0b99df871e31b70f420091942db39cd9014000601ec2124b4592000008fa82f5ac757000043433a2339b8a00000aed65d75ed5402832ede3bb77138e),(65,0x0,0xa53467cbff7db049bc697914bc50bec85afa3d6da9b36a5225637bdaa434c7b8009bf8ad503f5a03a0000a0795f0ce9ca400007d95ab00968000411e241ec04029),(0,0xb6db6d,0x0),(0,0xb6db6d,0x0),(0,0xb6db6d,0x0),(0,0xb6db6d,0x0),(0,0xb6db6d,0x0),(0,0xb6db6d,0x0),(0,0xb6db6d,0x0),(0,0xb6db6d,0x0),(0,0xb6db6d,0x0),(0,0xb6db6d,0x0),(0,0xb6db6d,0x0),(0,0xb6db6d,0x0),(0,0xb6db6d,0x0),(0,0xb6db6d,0x0),(0,0xb6db6d,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part67_119 : Good [7,0,0,1,1,4] (slice [7,0,0,1,1,4] 119 9) := by
  apply of_check _ _ _ 8 [(0,0x249249,0x0),(68,0x0,0x12163f6f64f549f93e5f15461c9b4a86581cf3235b101e9838805c75f7251666d5f400000d7aa7eae8948000025f73101c6a70000002df8a6dc0be00000007961332147d),(65,0x0,0x24e234422050d4185694a10c1bc696da5366550eb165d5042092a6fce63cb475f0412105caa486140800062fdd75f2288c0012d446b9a2d1a00001af3c41e4fb4f),(65,0x0,0x33a7997135291d04b0d6a84ff8ba7ec92133a9103738eb98000363fbb24e559e400003a99205e404e0000724663c9611d0000967a922d678ea0007b5e642f82410),(63,0x0,0xc2dc8f557fa74437a9910e7d2145e2cc1bb74b546c5b910807be0d7ba9a1634006479b245bdaed40417d3a4f0576a900000e1cb937f1368001bf174b2a3e86),(63,0x0,0xd11c341159e68da6dfb505c7e9d66cd02494423687a790200b705d5f52ec5c800a404a8e93edd880007c4cb3883f7d0000023a2bde2f640002dc796be5399e),(63,0x0,0x59ebef14929743155c615f64b296bbd06c078d6e357cf6b8024e296af563fc00076bfe6ccce1c9000d95aaa636036bc0000e31c5a32dec0238ee7630d8a7c2),(63,0x0,0x29c46ae2d585100d4cdee8e852df22c6f76d965c6cd4308b1b4fd89eeaf34085fab7b4fde3498000330abc5971cb80000d36153dae53006c1db3a7babb23),(61,0x0,0x6c5f202d9761afe912975982de694636a5a64830effa1b0574b1c51cd8b0001729108612f881c460c0e4301f200003ad335aca7861ece3f583b64ec9)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part67_128 : Good [7,0,0,1,1,4] (slice [7,0,0,1,1,4] 128 23) := by
  apply of_check _ _ _ 8 [(63,0x0,0xd333964ea8f842b0297aa21180b8d1e04482629242cbd288fcf4c659a702e8e00028b1fcd639f9000f157adf0f9c178011ff1c408c040100004fdf4b4e89de),(66,0x0,0x25b85bcf8186878860e3d58d17aa70f4000036d37d7f7dcdc4000ea609629f06bc0003a11badf150c64000197a32464582c000054d6f5869c17400000260127a5236),(63,0x0,0x3ea08b5973c04020e154e69d1f107101237a18089efc2603f3f658b38d1cd0006e0c03ef3cb06dc9ff96914ee163cc02233f1cb284ccd000796d6e6824ccf),(65,0x0,0x331fab3199ada86025a9bbc5e912e7022213041506de7c220046c7dd5da2fcd9000233addb67934800197aad1a92e3b9007589974b24a22a8000a5677e9bedef3),(63,0x0,0x2d6e91fc4b8ae4b50471833c24957851973ff8395418ca88056077417273db101262a0b69303e1c0155a7c7a0bf402c1c971b47bda754e811de0a1bf3f9461),(63,0x0,0xbccf4874388f2990248972954617cb028296342be31c728030fed9f75f4e641fc68bbdbdf12de200067fe63d14e85834135e394d9e7ba000000108a71ee1d),(68,0x0,0xbd644ef1115d2763cdff24e28b55a609105118e6ec36e4211c000c253910186affc0000334dc834469640578d5539962e353c0011e0d612d8a5c1c00004cdfb9857ae23),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(68,0x0,0x19b6c69c5bccd7600f181d6784e09232058d0885950d81a558021df6c35d1b45780003ce33813c22cfd00000650d8bb862120000014246f9fc48400004cdb2c7f0cf63)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part67_151 : Good [7,0,0,1,1,4] (slice [7,0,0,1,1,4] 151 8) := by
  apply of_check _ _ _ 8 [(66,0x0,0xf28e4461d6e31d5b34216ca2670f290600bdfe55a4b6c88200d8a73cb140064c7019524e76f704ca102a610133b692704901a70a35ba31b6efc001b6daf86bef69e),(66,0x0,0xd91065f5db7aa1346185677c37e12b00108df59f47912a10000e4e9085d7c5600000d08678f761bc00000d485ce98459b1dcef43611f6b4214000a2dcf6e3d09b6),(63,0x0,0x78c5692f3934335d8a6ef6c700903076e78631328775e03816ba36fc7b4af0001ec843be13dd000931c473538f9d8008253105c6201e837471f62c7e1428),(67,0x0,0x4424c0c74f3a31cbc5c664fa1c7f486cbe7656bb7e1a38001d090849d19f2780000354db1faaae640031e92d6faae0f1000021ffdb111b8bc00000149e7c2467d3),(64,0x0,0xbb2e4c8de0d42836144801a40097f0be6446e21174b0c02a300abbade22b50001374156cfaeb3000021729560639200004f0eca119cd7000044fdf3302328),(64,0x0,0x87990f230267fcbc56c4fad51b24cabc007f1897c79de2e801057893430cd1c8001c16691efe17500004bb98f4d3e65e007602a3ff8e0cd400004b25e78ed0a0),(64,0x0,0xa2601e12178e15dab8c2bae477c3cdb398f9dc54fe76cdc03020f572bf889090000e7886aa755b40000b37bffa2430800116a42ae3765bd015893b837447649),(64,0x0,0x9eaa174c9b6648588aab7fc132f32f41037cd056ebb5775c006b812635ea148d042ee0a31dc994b6006acb9bde6e5e3f0000890a702ae50f0000ed1e831833be)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part67_159 : Good [7,0,0,1,1,4] (slice [7,0,0,1,1,4] 159 32) := by
  apply of_check _ _ _ 8 [(65,0x0,0x4aef4244fcaab7aa2a5076bfa6299c08655b3ae505e258c620004c303c5dc1d1100007f578be258be0000d005185b1c5f0000e29fc0944e1e2000001a6181ce18b),(64,0x0,0x42d851c507087509f120e76a047e5fd3006174a74209ac84003c9bbefbea32bc0022332c3ccf8ac000010273e414e11000736d100c626d5a0072b8e627a03103),(65,0x0,0xf51c219d3c5ce7ccf2cc6bc2d27c7440597878cd9ecae936fd2b1a1ebc26b500030e48e7bbe78d2802115f5e456a1a140009b61cd4994112000004af67b44bd3),(68,0x0,0x2d44614f80048dca0ade1fd8406634fc0968e13d54a72d1db400026408d4df0300900af53339ba658cc700003b5d78a753478000002a956d9080930000fd154310d058b),(61,0x0,0xe58f3e3217adb1ed773db8977e927306bd856be6869d0203023bb3f94d8ba300eb263dc88c570046fee80d60935000efaac829e4b58000630e0f657ed3),(66,0x0,0xa4f9db87a5dfceb5149b7a9ea8083c00c588659d9a36a0800675788d30432e400f26701f52b79df40005b90448e7442c006c5ca5152b1efc00000005af0d8e393),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part67_191 : Good [7,0,0,1,1,4] (slice [7,0,0,1,1,4] 191 32) := by
  apply of_check _ _ _ 8 [(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x924924,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part67_223 : Good [7,0,0,1,1,4] (slice [7,0,0,1,1,4] 223 32) := by
  apply of_check _ _ _ 8 [(0,0x924924,0x0),(0,0x924924,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0),(0,0x6db6db,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part67_255 : Good [7,0,0,1,1,4] (slice [7,0,0,1,1,4] 255 32) := by
  apply of_check _ _ _ 8 [(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x249249,0x0),(0,0x249249,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part67_287 : Good [7,0,0,1,1,4] (slice [7,0,0,1,1,4] 287 32) := by
  apply of_check _ _ _ 8 [(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part67_319 : Good [7,0,0,1,1,4] (slice [7,0,0,1,1,4] 319 32) := by
  apply of_check _ _ _ 8 [(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part67_351 : Good [7,0,0,1,1,4] (slice [7,0,0,1,1,4] 351 32) := by
  apply of_check _ _ _ 8 [(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part67_383 : Good [7,0,0,1,1,4] (slice [7,0,0,1,1,4] 383 32) := by
  apply of_check _ _ _ 8 [(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part67_415 : Good [7,0,0,1,1,4] (slice [7,0,0,1,1,4] 415 32) := by
  apply of_check _ _ _ 8 [(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part67_447 : Good [7,0,0,1,1,4] (slice [7,0,0,1,1,4] 447 32) := by
  apply of_check _ _ _ 8 [(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part67_479 : Good [7,0,0,1,1,4] (slice [7,0,0,1,1,4] 479 32) := by
  apply of_check _ _ _ 8 [(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part67_511 : Good [7,0,0,1,1,4] (slice [7,0,0,1,1,4] 511 29) := by
  apply of_check _ _ _ 8 [(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0)]
  decide +kernel

theorem group67: Good [7,0,0,1,1,4] (triples [7,0,0,1,1,4]) := by
  apply all_of_chunk _ 540 (by rw [triples_length];decide +kernel)
  exact (join_chunks [7,0,0,1,1,4] 0 151 389 (join_chunks [7,0,0,1,1,4] 0 63 88 (join_chunks [7,0,0,1,1,4] 0 24 39 (join_chunks [7,0,0,1,1,4] 0 8 16 part67_0 (join_chunks [7,0,0,1,1,4] 8 8 8 part67_8 part67_16)) (join_chunks [7,0,0,1,1,4] 24 8 31 part67_24 (join_chunks [7,0,0,1,1,4] 32 8 23 part67_32 part67_40))) (join_chunks [7,0,0,1,1,4] 63 24 64 (join_chunks [7,0,0,1,1,4] 63 8 16 part67_63 (join_chunks [7,0,0,1,1,4] 71 8 8 part67_71 part67_79)) (join_chunks [7,0,0,1,1,4] 87 32 32 part67_87 (join_chunks [7,0,0,1,1,4] 119 9 23 part67_119 part67_128)))) (join_chunks [7,0,0,1,1,4] 151 168 221 (join_chunks [7,0,0,1,1,4] 151 72 96 (join_chunks [7,0,0,1,1,4] 151 8 64 part67_151 (join_chunks [7,0,0,1,1,4] 159 32 32 part67_159 part67_191)) (join_chunks [7,0,0,1,1,4] 223 32 64 part67_223 (join_chunks [7,0,0,1,1,4] 255 32 32 part67_255 part67_287))) (join_chunks [7,0,0,1,1,4] 319 96 125 (join_chunks [7,0,0,1,1,4] 319 32 64 part67_319 (join_chunks [7,0,0,1,1,4] 351 32 32 part67_351 part67_383)) (join_chunks [7,0,0,1,1,4] 415 64 61 (join_chunks [7,0,0,1,1,4] 415 32 32 part67_415 part67_447) (join_chunks [7,0,0,1,1,4] 479 32 29 part67_479 part67_511)))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part70_0 : Good [7,0,1,0,0,5] (slice [7,0,1,0,0,5] 0 22) := by
  apply of_check _ _ _ 8 [(63,0x0,0xed0483c5590647440bd1605b615faad85e13b4345d02681007f57f1b0bdbd3b02952b1e7021dcb6108e93c12e9174fc00bcd9627280d858011c8ea6952e96c),(63,0x0,0xadf7959868cb3dca0c204bdbfce8899419ed6345fcbe8a904bdc222dd2dbd6c005545b92b250584000d0dc55dfbe1c40397df6169c5ea9000000c524a695d5),(61,0x0,0xa3024a48eaf1fb6875c02f70f549a70abd9fe4f17b67c63c947ea6ed1f7d4020987977cea21b81446922aaf44b8c009b19c5a5ae3280000c02685ce967),(65,0x0,0x4deb01286857b8e6c6357d0cd9d1b60ce55d5348a767e0003eefaf3c2d5e00400008191187214b9000026923300a6e380000a23d4a441120000006afca39a64b),(68,0x0,0x414ed8ea949b79dfb804a5a2b082aa0a71aaa794c3140afc0600068328eb063301c000000fddc859246b000005ff81ada488b000403ce87628acdd000006d9281503a95),(0,0x492492,0x0),(0,0x249249,0x0),(64,0x0,0x5bed36b5d38f212f8d85d412b581125406cdbb4b64fb5263003ddb0cab72d8e500021f250ec8a4d000160a43941b46bb0000316d88832c550001246b29b5ce3d),(64,0x0,0x8726e57f4ab1b34f3b6952f66f1eca9b072a5d9a4294cf09000645238fa0b8450064e8a0b1ffca5500214ee8a5d9e45d00032fdc6a26a24500037f66f52030d3),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x492492,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(67,0x0,0x34596d96eaf4855f93de7fc4850e1abcfc5d595777932e8f7902c9ae9d82d2c417f00180b76db345fc960002fcebaee1665c80003863384dcd0f700059fca89b5118d0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part70_22 : Good [7,0,1,0,0,5] (slice [7,0,1,0,0,5] 22 32) := by
  apply of_check _ _ _ 8 [(65,0x0,0x121bd539eece90555cde9a3377dfe42000c0c027aaed8b90003a70262dc403420016556088f7ace4001daf7ef1064080800904739087085c400000d4c652eca33),(64,0x0,0x90b1fc1cc948bdd2931a82da77c5f4c60399fd54b8d59603005d1a8759d8279b0000ca184289f3050067223040dc2c0f005350d3128f1489000054af811a5e12),(64,0x0,0xad92e3d2182a21862b011df097a104e5065eed16088f13fe0051dd7391f65cd50031b6683701b03e00925b2216f0f5d7000006aa900703d500001520de3ae546),(60,0x0,0xae5abebad488822add7082f92467f33e3822ae424b903fc761dac04e119c0036390bfc46667172a3e4a4fb057f0781403d31056f3004cb29e6bb54e3),(0,0x492492,0x0),(0,0x924924,0x0),(67,0x0,0xbf9bfa5d41f861b94a66d530ba3b513c4caa4e69e07d7d3ad807e8a39e8f8f0e070009d728dd4247476000008437feff816c00001023f0a27a178000cbe99306f960d),(66,0x0,0xcafba2ccd124808ebc5f5281369059e9025ff0e1dff722a540007dce5e8884cc9001c9078b16e942d4004eef8eb95dc1e90000fbb2e20cf491c00001b09dc8c22f4),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x924924,0x0),(0,0x924924,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part70_54 : Good [7,0,1,0,0,5] (slice [7,0,1,0,0,5] 54 30) := by
  apply of_check _ _ _ 8 [(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(67,0x0,0x600fde012bc453912d82507b4b0e92fd626e128d6a8a510d81731ba965244613f00041d836b950e67e00054919bb02288fc00c543cca87e08c300000306286c5431e),(65,0x0,0x9ccc00e3ccfd9931809e9bd353181e94875454b3f0456799200cba2a8e8ed58540014af531e711fd900137abdf380dc4600011c7b4a8a68ea40004be9f389824de),(68,0x0,0x124f9cf5d6bb030baa0caeb5857a2e205300061a308558dcbf1009a39c55b6d01514000857139b0bd02180002fbdb98494b123000003219f1fbdb2b000009218acd32fdb),(68,0x0,0xba0f9201e0ccda3a8a2a65d0655656948086b2f054caaf82880002e77cc56774640000022df28a38c068000001eb60e9408c0000005968df1bc1c60000002df22f01353),(64,0x0,0xc54a82d83025157201d41a8a444ce233013177f5a46c1afb0005c374740cce670006fd6a2a15572b000244b4120b633300010b0d037ddb6f000018145bdcc162),(0,0x492492,0x0),(0,0x249249,0x0),(64,0x0,0xdbee5fcd17b939adc9a323e6a2183500ae55a62680ad9f001e22e84267ca55002b8bdc722feae500019420d034cd5f01569fec8573d4950000766892d7a56d),(64,0x0,0x7884e703f85d98faa9e984967c933a44002143a6314abe89000410c5a6f5fef9004e93ca3f06b171008347b3126c568500000cef8d4fa019000003c32986070c),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x492492,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0)]
  decide +kernel

theorem group70: Good [7,0,1,0,0,5] (triples [7,0,1,0,0,5]) := by
  apply all_of_chunk _ 84 (by rw [triples_length];decide +kernel)
  exact (join_chunks [7,0,1,0,0,5] 0 22 62 part70_0 (join_chunks [7,0,1,0,0,5] 22 32 30 part70_22 part70_54))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part71_0 : Good [6,1,1,0,0,5] (slice [6,1,1,0,0,5] 0 9) := by
  apply of_check _ _ _ 21 [(68,0x140a05028140a050,0x4347097bdc88e0a6efe343b530b24a400505dfbc5b2a5210200000a9e11679b6c5e90092049668f07934c02de5f5533f57bccc00002569a881fc5d6),(65,0x140a05028140a050,0x4f6223279dda5058a7a5a3e5601fe112637be0195d2c9cbcb0091e1fbb0de98b200049a2605d953e7c0ecd3538c8f2a3f80000293b1b6aff05),(70,0x140a05028140a050,0x148f7afd24c47925f89388e220011afcc4000787c5a9f20fbad70122b752ecb67b43b0000fa365b77857fe8000075e376e51fb960001850bb4140acfc0),(62,0x140a05028140a050,0x27020408e602bf7034de76138904baa47cf498bfc0fe039f5af5ef92074a4341230aef18dd85b708c3a270148792940004349d2c8699e),(64,0x140a05028140a050,0x7ef882c7bf824e8cb035ac1679cff785807d60c502a0479d007bbfbb33034b1d006482a55d6a2044038d49c4894ee56d0017c3ce75c6cea3),(65,0x140a05028140a050,0x566de9031fc637ff51723fe743b71411051d976af4f07e84014701bca52cd79f00964b059c2dd23081e9e3556c20c92b800023055a907917f),(68,0x140a05028140a050,0xf5ff19ed7b94268c8011646cdb0385cdf100edff553fc531a3800538c1e3d1f9f3c30001bc4206d0dc98c0000ef8e015bb23dd000002d6e02f90968),(64,0x140a05028140a050,0x2f04443bcc1bb6acf46d679bd864cf992237d1ebbd8dac2a002aa544fde6106c0006b08cd0b7682302b61f772afff7120090ea143a97ba95),(68,0x140a05028140a050,0x68a970b72ad5035c689b0d923ccc0dcb0043a76c573d99fdc00036a644c78ac33c000059dd8be977d6f001edaf23c0b5c9c50006186ba73af0b60)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part71_9 : Good [6,1,1,0,0,5] (slice [6,1,1,0,0,5] 9 9) := by
  apply of_check _ _ _ 21 [(65,0x140a05028140a050,0x45d6fd316edd3feebcea9e0d9d10da60410bf723d322719e0002598dc1e0e35ff00001427d8050afec0006de7589cb387800001770c3de7cf5),(67,0x140a05028140a050,0x30e22d66880c6c1f2173455fa89bcd6ce83ceee6a3b4582a5608115a4dc8ca371aa000402f9534a0e2b4000e979187b87eaa8031bb2f3f13124e2),(65,0x140a05028140a050,0x333eb9eea8a8da087757490ac492d61da04ebd08c036afb6d0012c67c9a8ac3bf804e4e0950091123c034fd6f77d5a3b2a007645a588056a50),(67,0x140a05028140a050,0x1946c548ae78a391d55c5e233e36f40c6702650c5315651e8f00012b939a77973618000044db3ae907c4001f9a2feb62733030000097ee8431ee9d),(67,0x140a05028140a050,0x9c922a56edfec734a582e2ed01dd121807567cb4f29e03dc002a7d83d27d171c6005b7a11a8f8e82d40005f2f6c8869d60000005adb235bed03),(64,0x140a05028140a050,0x9ea073261942af18259b457b631335d020f0898eca2f3e513aaa1d349096cdd00d681075fb504f502b28fd55cc04fb7000037c293c33044),(66,0x140a05028140a050,0x382b61ffb8ca5872a35346724add3ca1401c3856e5ba0043100689ea601e2c11a404f0d9b99f53785e00011656852cdfab40114b352dc94b3e9),(66,0x140a05028140a050,0x89775038b31b43f9b135150dda6b1616c02d05df6d7bf7e720009342076c0025e000100d0bb8aadb720000da69b138f52080090688cd08dc858),(64,0x140a05028140a050,0xe70d9a2926a796405c73fc54fd5883196c06d959f9498f401118ece463dea2100d7b73db3e3e7230024c827f01d133e000033fc7e861990)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part71_18 : Good [6,1,1,0,0,5] (slice [6,1,1,0,0,5] 18 9) := by
  apply of_check _ _ _ 21 [(65,0x140a05028140a050,0x225262e0372652d8c671fca187da8b0da53dad9ff5fe7a0449a7d46d4717c06f2000001b84952c17e40033ca7c12ca46b6000047e0693775b9),(69,0x140a05028140a050,0x2727a94571157f1f2667b6e95332318bea00429387941910e5500004bf7cd21c092080079f5cc858e2b1f00003baad5d4126b780000067632771a03b),(66,0x140a05028140a050,0x3294264b5241a807f027c39385463cd4001711370a903a1e0c00ad78e5734a4ea20004d2d48f2092f9206c0dfff2e067df08020cac05e8d95b7f),(65,0x140a05028140a050,0x51e904c9b6405fd2db2bac689cfb5e18cabb564ca89e4b2342581eb12eb75c969003b688e41885ed300174e6bc57d317de0c45f80b1536977f),(70,0x140a05028140a050,0x2102fc76e33ccb7222a6b599bd3219e8ae7001b6726e3a3de5e850008480bc1e803be940055e46143e75466400003da828a9d617d000005e67d85b22735),(69,0x140a05028140a050,0x52443b375a8a891e64c69af9a42a4f6d003888f635a8c2b305001626fd2b42e10a20013c1cfd92a025bd000a56818e2377d53000051657646bed14f),(67,0x140a05028140a050,0xdcf02fef26f43c9e28cfcd591e8e9ab03006b9d09ce6ba54440287f7c4455df53ca000698abc0c8553b0002ecacfbb966bab001245b446685fb48),(67,0x140a05028140a050,0x19448c27606976efaec12998e3cfe66006800f937d15c86a8f100184500c1882a7980000a6486f22e25500002b0a4b18d16b8800875dcbed6f3b9b),(69,0x140a05028140a050,0x1fc630316e542931fc33d4f004acedd6bc10725139ecebb48aa60007eeca7d6ff01a8000170a71a6a96f7c0072b73faf38e2a6280000106871024fdbf)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part71_27 : Good [6,1,1,0,0,5] (slice [6,1,1,0,0,5] 27 9) := by
  apply of_check _ _ _ 21 [(69,0x140a05028140a050,0x413d672b77c3727cbac5d969f464f8e4180e002cab07cf4de4d0007d67162fc66f6200004bac484be33fd0000113d903368f40a001350b6df7a839a8),(65,0x140a05028140a050,0x37f3f714406247766070ddddc2066b522584fa8b79fba80000e2c5fa88da11cb00000d4c7bd65eed000297b0fa0ed30cc000036dc4db9d2d3),(69,0x140a05028140a050,0x2557ba9d86b305e27d33283f6fcd81486030054a58afacafdf02288a59574135b0800027b85c9669b4c50004f08d2a85d432f6000004a0d42059fd5),(65,0x140a05028140a050,0x3bad407e52a39de7f1f97905369e348e008287175eae047d4011971d14e7eca7000000d5e1838d089c01197c879266bd44009dcd0b73f3c591),(64,0x140a05028140a050,0xd09c7ab75f00b9d19e3f1531eb2d409803c90b68a73f89d400f072178dcf1e4402491750bcaec0f504ec2c37a6551bec000080ad604e458c),(64,0x140a05028140a050,0x517dfec384b8b15b84e2a5cc97fdb6d46a4df817b408ded00194fe6e6888e0f000df70a0dd77f1f02f5df68cf7397040004e78c4ad2e81c),(65,0x140a05028140a050,0x74bc63bbce54c16e4f0a6fd139fb58dec1315aaa242246fc20047ba1395cf8694000087b6325120e3800005899a45538d80055848fec90706f),(69,0x140a05028140a050,0x17569ebeb15aa9ef2d6960c9ed009574a2006eeb51f3ceaa5e200014f1bcc83d1544800b35102ec09aaf080000b1d94233cdd2c00095a49802ee2471),(70,0x140a05028140a050,0x1357475b5928229085885af5d72bda9bdb7c01e5fd2de927b621000014bff9184b1f650000020ba89bbf22580014ebcb0031e1587c0000032c04995da0b)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part71_36 : Good [6,1,1,0,0,5] (slice [6,1,1,0,0,5] 36 12) := by
  apply of_check _ _ _ 21 [(68,0x140a05028140a050,0x950146f6d86407b7608f5893561d12b6a600367eccc66e1524e002e248f50a7929be002ea3f9777f8b31d0000dbb8aabf80696000003808c80f6a5e),(65,0x140a05028140a050,0x318dd6d82ececbbee2010211ebeca87c20020e7ee6e777db600e1c567f28b185c000057c160fb45b9000067007257ac00e00470cc411fc0d71),(65,0x140a05028140a050,0x1440a76779c3e85c9ebe43f527399d3792706b236098b3c890022dadc052303ea000563757ca706d580e1d94fef647011200003eb96cb2eb10),(64,0x140a05028140a050,0x68f14a57ba51fdf35c002754d4e1d14c20006bc6990167d1ea0399a1c344ad34048a854c098d92ed002d7412d037b15500868ba907eb004f),(66,0x140a05028140a050,0x17374bed274941b6abfef06421d6259ff422c9471dce9158c4000a328c365b431cc000a22c0b2015edb000496acb31515fdc01eafcde30fe8383),(68,0x140a05028140a050,0x814ec54b10086833f3c45c140cd4399684008c99c0053322bb6000d8a11ccf309da60002a21bcea8e5d390192a45eefadee338001e6fca90874b0bf),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part71_48 : Good [6,1,1,0,0,5] (slice [6,1,1,0,0,5] 48 12) := by
  apply of_check _ _ _ 21 [(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part71_60 : Good [6,1,1,0,0,5] (slice [6,1,1,0,0,5] 60 12) := by
  apply of_check _ _ _ 21 [(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(0,0x154aa552a954aa55,0x0),(69,0x140a05028140a050,0xc5ba63111f9515afdb7fae19571fb086490e96efee0cafef63600245e7fd5917b77a004235a8a6cc1e08b0001519e9de9489cc80020fbf18bb5972bf),(66,0x140a05028140a050,0x27583ab086664b4a21e55682fdf32cc77029a82600611f9a5400859111f23350b9400145e7fcd5b39f4000342e733fc7ec1000002db4a9d00cdc),(69,0x140a05028140a050,0x2c9bab827c8dae10fc8135ef008b212e6a00ca51df8ffe948d0013c4d38735a22c1680002ce84382b82dd40105c720d9ab381a00000438b45bc2d2df),(64,0x140a05028140a050,0x4329d0ec16ac91d0e6c1fa2f7a618554ce63004f09c02d943d9d36a6f6f0a17500a1b912171d51750027d7a0d21df014000087007beeda09),(69,0x140a05028140a050,0x32ca803bb728bc68e6b47765489b34948a034a688878a11cd05000264ccbdabaf31600000b635928bba6f00048b1a53ea564d2a001741aa5507b4913),(66,0x140a05028140a050,0x2b597ac614395ea4bda628cd5be3ce9cf82abdb520549e4680000e2bc2aca2645b004c9dd8751d937a00d28f646b19957730001fa42080cd98bf),(65,0x140a05028140a050,0x794c206dea9c6bb274ba78613d8f3be82982c21ede0904c5f79f246fbe0687ea800a7422fe058e0140ba001d516a5753c00005d383a30eac2),(69,0x140a05028140a050,0x6a329a49dc724f1fec3cfd346caedd2ca017df11c3642406d400025d5becc6a61b4800096deeb9099a3640015d2a66c389a7940009c871c5c122ea7),(64,0x140a05028140a050,0x2a2993fe59b8a0ecfa4e37e5d9a65eaf051976f7857ea05c377fadb654b876eb011a207d1f9a312d000a650a9560fa4700537f2662e3c208)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part71_72 : Good [6,1,1,0,0,5] (slice [6,1,1,0,0,5] 72 9) := by
  apply of_check _ _ _ 21 [(66,0x140a05028140a050,0x226c9757e2a77a6d3025e7d4e3be5ef8c86b09f79bc5448000bd71aa6c4922adc01e24c16771cc6e20007c4ec4ada36fcc000002127e4be7a9),(66,0x140a05028140a050,0x180087bac9d7eb2d3ede5fa9c26558b41ad415b7de6acfec00cd41ee4597234500262e20b4c3a406c011a437fa9d87897000002359ed7c7278),(67,0x140a05028140a050,0x114da48708e9302f34ac6dafb97fcf2bfa01e325c891594c9670003047921335f1fe00080a42e9bfa05f40004f6d46d214a08000342089ed64646f),(67,0x140a05028140a050,0x4ec78073d7f669a2fa445acd37749ba9a0115664965ecfa630080e5363a2e5b49c0000db95b5997886f4000294aec7288f4c00059ba52104c0b23),(68,0x140a05028140a050,0x7d0dea1e777f8ca93b58dcd6d451a499220009204d7bb951e4904d8265d03eae927200342bef3ee2fb39e0000376959318922a00002ba460da3d8bd),(64,0x140a05028140a050,0x6845dda238bc85b5cec683825bee730d0ec5e28d2f7bde840018df2579d2136c06f074f37f4983c5000c736b59333d7c0000061aea600a1f),(65,0x140a05028140a050,0xd43f9fd392dbee933f6b24e9f85d056c630a79692ca51ac4000970c3a340592a8170f1f65f073b2c40021fa3e0c62001801cbe97f2e73b467),(69,0x140a05028140a050,0x4c4f22c423161413be3e7b03ee9e1edf400307aa3dac2a1c4c005e9027a65feea410000157374f0b7ff70000058a26c2e81b3400000161b21649f5c),(67,0x140a05028140a050,0x15a1ef42ba9a4f74b95213c75afa13fae2807493de6f71f699c025faa4469fe8f4280002aba6464c355440013b5ffb75300fa801f8764292a6ace2)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part71_81 : Good [6,1,1,0,0,5] (slice [6,1,1,0,0,5] 81 3) := by
  apply of_check _ _ _ 21 [(62,0x140a05028140a050,0x2c2fe5af06aed9331cc9d746c492dfb22f264b923870b547526a8b5953470f405302dd6165a99c22f42efaf72c28500071ac064f0dda3),(65,0x140a05028140a050,0x771615c34d86801cf4835407b28cf7b8a011174e3e740104d19251c09b16b57a200f13c0b05ea168b00005c6347d899db60047ce741b4faa77),(66,0x140a05028140a050,0x1f0c84698d82df13faaf126587b260b930d6410055d968bb0c0105eb253d68cc680017cefc87748f20c008796d5086a5941003e7fdf928e0b6bf)]
  decide +kernel

theorem group71: Good [6,1,1,0,0,5] (triples [6,1,1,0,0,5]) := by
  apply all_of_chunk _ 84 (by rw [triples_length];decide +kernel)
  exact (join_chunks [6,1,1,0,0,5] 0 36 48 (join_chunks [6,1,1,0,0,5] 0 18 18 (join_chunks [6,1,1,0,0,5] 0 9 9 part71_0 part71_9) (join_chunks [6,1,1,0,0,5] 18 9 9 part71_18 part71_27)) (join_chunks [6,1,1,0,0,5] 36 24 24 (join_chunks [6,1,1,0,0,5] 36 12 12 part71_36 part71_48) (join_chunks [6,1,1,0,0,5] 60 12 12 part71_60 (join_chunks [6,1,1,0,0,5] 72 9 3 part71_72 part71_81))))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part73_0 : Good [7,0,5,0,0,1] (slice [7,0,5,0,0,1] 0 27) := by
  apply of_check _ _ _ 8 [(66,0x0,0x2d1ddf196028a2a165b708bd4dec2bc330450024315a59b6a800792995d979f31300019e0e9bd49e90c000c6585fd3ebbea000099b2285c3286c000021afc24ede8f),(0,0x492492,0x0),(0,0x249249,0x0),(64,0x0,0x6644cdda66c598e2d68e148f50b945d3070820d3f7ecfc0f009403b4a51c1b0700014c01bf31aad30001d95da91c3cd30000601cc7f20e7700001e8548b1d82b),(0,0x492492,0x0),(0,0x492492,0x0),(66,0x0,0x13b9a6212cc571ea64b0bef37993d7ae24928bb2d4928207800507454206d513e00006ee8d5b8f2ab00000148f7393acba00007c2c8884c905000006a2e6dd7389a),(0,0x492492,0x0),(0,0x492492,0x0),(64,0x0,0x6019c901e2cdb8ab8d9fe9b6ea29e5460e0ac64d871cfd5e00261a62f19ddacd000144db233da3970001e02d38c9d2bb00008d071f0bf0630000042c20446e52),(0,0x492492,0x0),(0,0x492492,0x0),(66,0x0,0x106bd031592ca775e230a0ef86ee52a260108455d847ebba7800138bf66626f97d0000ce5a99edee3d800028bd2b895227d0000006e06662892800000354547d7ff6),(0,0x492492,0x0),(0,0x492492,0x0),(66,0x0,0x356da0cb7840827a60eae99fe53d401030004f1350bd0f730c002bf41dc4bad3e30000db919a05a180c0000176a19414f2b0001a691b0d8eddb80019ccf229c40d3c),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(64,0x0,0xe2b934179d250e93ef21c6f1a8253d020e914a9605bf6f005b585796eb6f4c00028656742400db0046b696411fba4c0005e4af076c44c4000026891d425329),(0,0x492492,0x0),(0,0x249249,0x0),(63,0x0,0x2ad4da6afb8e5addee6e9e68478a6200d5031ce0a8823a8007ef1e71fd811c0002aec538cc0f980006e0d7ff438d50000099e60205542000000471f3d9cb3),(0,0x492492,0x0),(0,0x492492,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part73_27 : Good [7,0,5,0,0,1] (slice [7,0,5,0,0,1] 27 32) := by
  apply of_check _ _ _ 8 [(64,0x0,0x20ee61c0a2c29e60f18bd0c86738a0abce981e2508833e10021d99e231c98de00185c99d1ba30ba001f10a9f7f420ea0000c3692a50a8f800000072ff9f6301),(0,0x492492,0x0),(0,0x492492,0x0),(63,0x0,0x244996446146377c04e052f8ae760c56001ef9fe9091d80533d1b21d1e5430002703d99bb21dc0001d84fc03fa18c00005286c035b61800a2f86a8f63ed2),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(59,0x0,0x411eec2843ae313690ee82562ed120377c3ff448e3db81d7972d223d38e001f3bc981e585c000115cadfce6fc003a611c30d16300000bf6408829a),(0,0x492492,0x0),(0,0x249249,0x0),(63,0x0,0x5867f3e2f9a7d81313bfb8817c08ce180ad445a08456c998001063069e9bee70003155559c485060000838a03dd3bb80000d9e9734ffcb0000062307b2884b),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part73_59 : Good [7,0,5,0,0,1] (slice [7,0,5,0,0,1] 59 32) := by
  apply of_check _ _ _ 8 [(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(63,0x0,0x48ef4107a90c5b719761dfab167d40c1441d9d2bfe6931803a0303730cf1e70009c5cbb9276bc6000ce23c8a0ab12c00018848acf8bf980000376af138e2b),(0,0x492492,0x0),(0,0x249249,0x0),(59,0x0,0x2a9096d0b3f5a12e7ca11e930d138f9fe570b1e79702c3efe4763148b00444c91e452cb600f2709ac28b4b0000118ccf25afb00000a9bb2604fa),(0,0x492492,0x0),(0,0x492492,0x0),(67,0x0,0xf3879f40845e9e56e7c5641c8d62c67322fb3acd32c5c5b94000170f6b721638180000181b558f04f5a000066b92147698fc00000c015a265c60800000275560094f6),(0,0x492492,0x0),(0,0x492492,0x0),(64,0x0,0x331ed9a8556b1d3da54d469bb6a65c5a00cfa4e12c6428d10014a724eff324170001d515e1a6d9820000f94849d4746e00002ce47e12589b000000c2ddbdd06b),(0,0x492492,0x0),(0,0x492492,0x0),(66,0x0,0xc2fa09108064b2f396daacd3e26084307e1cb34611b23bcc0013b1fa574c847600003c4ecb3e6604c0000a5c271480bb700007fcb141ee140c00003448e21f1e6b),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(64,0x0,0x9a30644f1eb0186800ee7052c3ad2f5a016f84750d79c0590006c87066c8557b0000b20e483892fd00038dcf673767110000665312de17c5000014b3c84ddef9),(0,0x492492,0x0),(0,0x249249,0x0),(65,0x0,0xd6261a795457650563dc51539d3ae869977f4aaaa6203760000344113a7b86a000058875e4d2ba5000066cdb8fb8eff8000323c9199133c400000200051aaff0),(0,0x492492,0x0),(0,0x492492,0x0),(59,0x0,0x2a8faf12cfb0aad06b64f028160b24d0c38426e1d7d58233e39849f5597006fa91f21bc876002dc65dcf0982400913b5f64a41580004d4a653e276),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x249249,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part73_91 : Good [7,0,5,0,0,1] (slice [7,0,5,0,0,1] 91 32) := by
  apply of_check _ _ _ 8 [(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(64,0x0,0x89616a67c076a75e06fb7027cfca2d9d000c026e01faed830ac466921c71ee0f0020dbb627d155d800007d5358200dd5000008402320f1bd00001166472f710e),(0,0x492492,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(63,0x0,0xb114a8d453b2287405ac549c40f629cc218ff4c74fe12070004ab84e788b8f6000134c09f55cd5e00001598f960fb0c00004014f2671ef80000024a618ba43),(0,0x492492,0x0),(0,0x249249,0x0),(62,0x0,0xad85e29199af7b0b68cc95ade8a4bc8ac34ad6f46fd320025dfaec9ecfcfc00021169c30c59a0000eb2a5cc14f2c0000735b0127fd9400000365f6d711b),(0,0x492492,0x0),(0,0x492492,0x0),(61,0x0,0x7637b3d03f44d5f0a64d990406b8a10f3c4d6f90dafb40156adea19302e10003df34df51b24800311936d669e3808e6444bb6811be00000ae0853a436),(0,0x492492,0x0),(0,0x492492,0x0),(62,0x0,0x1595bf8ae3fda0ff6eef53767bd1360297c6476bfa785c026f4897598e83b00a05f721f4ecbdc000029f2db0ac6e0000d1042e0501d8000023b7f02325f),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part73_123 : Good [7,0,5,0,0,1] (slice [7,0,5,0,0,1] 123 32) := by
  apply of_check _ _ _ 8 [(63,0x0,0xfe3e83b894573f1a96c5159d4e52a803d52ebe78fe2498000f13a045ad2870001c166a4b2d70e000224d14e2d87d00000fa08ca18b28000001270cd661d7),(0,0x492492,0x0),(0,0x249249,0x0),(54,0x0,0x25be0ce359eef88c563c6c98518232adcfc595413aa67eea174402837b47807254074e471e4f59501e4c3539752f40006e9a6844c5),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(61,0x0,0x9d9f153ed7dc197237efc483dbc66459cac67419bd306021b21cced0eb550004f6804261a998000202ef997ed4c0000e26d1242856000001df9fd50d2),(0,0x492492,0x0),(0,0x249249,0x0),(56,0x0,0x5765a7052a7229deb62105416c4392c0fc16be47a000a09da0412ae0009c789e94e02026b7d7831fff10007997abce198000102772650ef),(0,0x492492,0x0),(0,0x492492,0x0),(65,0x0,0x366b8410f0b65182811bd2bf6e3142e8032cc85724372f6000d439cee78b7bb0000d38383bfb1d5800006278f089f54c000322f6b0a463a6000002bff3b03473),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(62,0x0,0x3498ae93eb0077e06496b18a7a6470000b0aa2377a8abc000128dc1e09bb5000784077c6ac43c000c24f854e78cd00000d44b13bc608000001c26c57304),(0,0x492492,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0)]
  decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
theorem part73_155 : Good [7,0,5,0,0,1] (slice [7,0,5,0,0,1] 155 13) := by
  apply of_check _ _ _ 8 [(0,0x249249,0x0),(58,0x0,0x99a729d4f905eb3d5254266460e00aa3be3f017aac024bd311aedb1e007290fe8f315a80000a5842b411200102f3061b730c0001cc8e9aee37),(0,0x492492,0x0),(0,0x249249,0x0),(55,0x0,0x15f3b474cfbbbf36d0672491b1ae84e03e1fcc4b7486bbae79bdb270005c6a6421c44008974ffc6f30c136b1af7264e7000021e7bc1b62),(0,0x492492,0x0),(0,0x492492,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(0,0x249249,0x0),(62,0x0,0x142f52940c68c2051a68c4f3e0ab0115cd885826bdefb022935d597095e00007fad042591bc0004995f7ff69f7001770cfd8448a3c000982545691475),(0,0x492492,0x0),(0,0x249249,0x0)]
  decide +kernel

theorem group73: Good [7,0,5,0,0,1] (triples [7,0,5,0,0,1]) := by
  apply all_of_chunk _ 168 (by rw [triples_length];decide +kernel)
  exact (join_chunks [7,0,5,0,0,1] 0 91 77 (join_chunks [7,0,5,0,0,1] 0 27 64 part73_0 (join_chunks [7,0,5,0,0,1] 27 32 32 part73_27 part73_59)) (join_chunks [7,0,5,0,0,1] 91 32 45 part73_91 (join_chunks [7,0,5,0,0,1] 123 32 13 part73_123 part73_155)))
end N54OrbitAudit
open Finset

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H4 := by
  have checked : ∀cs∈([[7,0,0,0,0,6],[6,1,0,0,0,6],[0,7,0,0,0,6],[7,0,0,0,1,5],[6,1,0,0,1,5],[0,7,0,0,1,5],[7,0,0,1,0,5],[6,1,0,1,0,5],[0,7,0,1,0,5],[7,0,0,1,1,4],[7,0,1,0,0,5],[6,1,1,0,0,5],[7,0,5,0,0,1]]:List (List ℕ)),N54OrbitAudit.Good cs (Toroidal54FineAudit.triples cs) := by
    intro cs hit
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group55
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group56
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group59
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group60
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group61
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group62
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group64
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group65
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group66
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group67
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group70
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group71
    rcases List.mem_cons.mp hit with rfl|hit
    · exact N54OrbitAudit.group73
    exact (List.not_mem_nil hit).elim
  have closed : ∀u:Toroidal54Orbit.U,([[7,0,0,0,0,6],[6,1,0,0,0,6],[0,7,0,0,0,6],[7,0,0,0,1,5],[6,1,0,0,1,5],[0,7,0,0,1,5],[7,0,0,1,0,5],[6,1,0,1,0,5],[0,7,0,1,0,5],[7,0,0,1,1,4],[7,0,1,0,0,5],[6,1,1,0,0,5],[7,0,5,0,0,1]]:List (List ℕ)).all (fun cs=> decide (Toroidal54Orbit.twist u cs∈([[7,0,0,0,0,6],[6,1,0,0,0,6],[0,7,0,0,0,6],[7,0,0,0,1,5],[6,1,0,0,1,5],[0,7,0,0,1,5],[7,0,0,1,0,5],[6,1,0,1,0,5],[0,7,0,1,0,5],[7,0,0,1,1,4],[7,0,1,0,0,5],[6,1,1,0,0,5],[7,0,5,0,0,1]]:List (List ℕ))))=true := by decide +kernel
  intro h listed
  change List.ofFn (Toroidal54Class.fold3 h)∈([[7,0,0,0,0,6],[6,1,0,0,0,6],[0,7,0,0,0,6],[7,0,0,0,1,5],[6,1,0,0,1,5],[0,7,0,0,1,5],[7,0,0,1,0,5],[6,1,0,1,0,5],[0,7,0,1,0,5],[7,0,0,1,1,4],[7,0,1,0,0,5],[6,1,1,0,0,5],[7,0,5,0,0,1]]:List (List ℕ)) at listed
  apply (N54Numeric.accept_iff h).mpr
  exact N54OrbitAudit.all_rows _ closed checked h listed
