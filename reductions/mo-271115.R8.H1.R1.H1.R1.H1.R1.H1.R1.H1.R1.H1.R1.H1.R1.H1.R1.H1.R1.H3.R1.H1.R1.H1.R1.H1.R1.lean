import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
import Mathlib

/-! Split the four crossing-pair families by their residue counts modulo 9.
Outside the 34 specified profiles, placement follows from geometry in three
classes. Inside them, an admissible schedule places the normalized rows.
Credit: @Katsurado
-/
namespace OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
open Finset

/-- Each of the specified fine count profiles has a nine-class schedule. -/
def H1 : Prop :=
  ∀h:Fin 24→ℕ, List.ofFn (fun j:Fin 6 => ∑q∈Finset.univ.filter (fun q:Fin 24 => (![0,1,1,0,1,2,2,2,2,3,3,3,3,3,3,4,4,4,4,4,4,5,5,5] q:Fin 6)=j),h q)∈([[1,12,0,0,0,3],[0,13,0,0,0,3],[0,13,0,0,1,2],[0,13,0,1,0,2],[0,13,0,1,1,1],[0,13,1,0,0,2],[11,0,0,0,0,4],[10,1,0,0,0,4],[0,11,0,0,0,4],[0,11,0,0,1,3],[0,11,0,1,0,3],[9,0,0,0,0,5],[8,1,0,0,0,5],[7,2,0,0,0,5],[6,3,0,0,0,5],[0,9,0,0,0,5],[9,0,0,0,1,4],[0,9,0,0,1,4],[9,0,0,1,0,4],[0,9,0,1,0,4],[9,0,1,0,0,4],[7,0,0,0,0,6],[6,1,0,0,0,6],[0,7,0,0,0,6],[7,0,0,0,1,5],[6,1,0,0,1,5],[0,7,0,0,1,5],[7,0,0,1,0,5],[6,1,0,1,0,5],[0,7,0,1,0,5],[7,0,0,1,1,4],[7,0,1,0,0,5],[6,1,1,0,0,5],[7,0,5,0,0,1]]:List (List ℕ)) →
  let base:Fin 24→Fin 9→ℕ := fun (j:Fin 24) (r:Fin 9) => (![2,5,17,65,257,196608,132096,67584,66576,98304,135168,70656,82176,66048,66624,147456,73728,82944,131328,66816,69696,86016,69888,81984] j:ℕ)/4^r.val%4
  let move := fun (s:Fin 24×Fin 9×ℕ) (next:(Fin 24→ℕ)→(Fin 9→ℕ)→Bool) (h:Fin 24→ℕ) (o:Fin 9→ℕ) =>
    let j:=s.1
    let r:=s.2.1
    let k:=s.2.2
    let a:=o r
    let b:=o (r+Fin.ofNat 9 j.val)
    let v:=fun u:Fin 9 => base j (u-r)
    let fits:=k=0 ∨ (a=0 ∧ k+b<6) ∨ (b=0 ∧ k+a<6) ∨ (a≤1 ∧ b≤1 ∧ k≤4) ∨ a+b+2*(k-1)<6
    decide (0<k ∧ k≤h j) && (if j.val<5 then
      if j=0 then decide (2*(a+2*(k-1))<6) else decide fits
      else decide (k=1 ∧ (∑u,o u*v u)<6)) &&
      next (fun i => if i=j then h i-k else h i) (fun u => o u+k*v u)
  ∃ss:List (Fin 24×Fin 9×ℕ), ss.foldr move (fun (h:Fin 24→ℕ) (_:Fin 9→ℕ) => decide (∀j,h j=0)) h 0=true

/-- Place a family which does not normalize into one of the specified profiles. -/
def H2 : Prop :=
  let base:Fin 24→Fin 9→ℕ := fun (j:Fin 24) (r:Fin 9) => (![2,5,17,65,257,196608,132096,67584,66576,98304,135168,70656,82176,66048,66624,147456,73728,82944,131328,66816,69696,86016,69888,81984] j:ℕ)/4^r.val%4
  let norm := fun (R:Fin 54→Finset (Fin 54)) (U:Finset (Fin 54)) (c:Fin 54→Fin 24) =>
    ∀i∈U,∃v:Fin 54,∀r:Fin 9,
      (((R i).map (Equiv.addRight v).toEmbedding).filter (fun x=>Fin.ofNat 9 x.val=r)).card=base (c i) r
  ∀(R:Fin 54→Finset (Fin 54)) (P T:Finset (Fin 54)),
  Disjoint P T → (T.card,P.card)∈([(3,13),(4,11),(5,9),(6,7)]:List (ℕ×ℕ)) →
  (∀i∈P,(R i).card=2) → (∀i∈T,(R i).card=3) →
  (∀i∈P,Set.InjOn (fun x:Fin 54=>x.val%18) (R i:Set _)) →
  let U:=P∪T
  (¬∃c:Fin 54→Fin 24, norm R U c ∧
    (let h:=fun j:Fin 24=>(U.filter (fun i=>c i=j)).card
     List.ofFn (fun j:Fin 6 => ∑q∈Finset.univ.filter (fun q:Fin 24 => (![0,1,1,0,1,2,2,2,2,3,3,3,3,3,3,4,4,4,4,4,4,5,5,5] q:Fin 6)=j),h q)∈([[1,12,0,0,0,3],[0,13,0,0,0,3],[0,13,0,0,1,2],[0,13,0,1,0,2],[0,13,0,1,1,1],[0,13,1,0,0,2],[11,0,0,0,0,4],[10,1,0,0,0,4],[0,11,0,0,0,4],[0,11,0,0,1,3],[0,11,0,1,0,3],[9,0,0,0,0,5],[8,1,0,0,0,5],[7,2,0,0,0,5],[6,3,0,0,0,5],[0,9,0,0,0,5],[9,0,0,0,1,4],[0,9,0,0,1,4],[9,0,0,1,0,4],[0,9,0,1,0,4],[9,0,1,0,0,4],[7,0,0,0,0,6],[6,1,0,0,0,6],[0,7,0,0,0,6],[7,0,0,0,1,5],[6,1,0,0,1,5],[0,7,0,0,1,5],[7,0,0,1,0,5],[6,1,0,1,0,5],[0,7,0,1,0,5],[7,0,0,1,1,4],[7,0,1,0,0,5],[6,1,1,0,0,5],[7,0,5,0,0,1]]:List (List ℕ)))) →
  ∃w:Fin 54→Fin 54,∀i∈U,∀j∈U,i≠j→Disjoint
    ((R i).map (Equiv.addRight (w i)).toEmbedding) ((R j).map (Equiv.addRight (w j)).toEmbedding)

/-- A successful nine-class schedule places every family of rows it represents. -/
def H3 : Prop :=
  let base:Fin 24→Fin 9→ℕ := fun (j:Fin 24) (r:Fin 9) => (![2,5,17,65,257,196608,132096,67584,66576,98304,135168,70656,82176,66048,66624,147456,73728,82944,131328,66816,69696,86016,69888,81984] j:ℕ)/4^r.val%4
  let norm := fun (R:Fin 54→Finset (Fin 54)) (U:Finset (Fin 54)) (c:Fin 54→Fin 24) =>
    ∀i∈U,∃v:Fin 54,∀r:Fin 9,
      (((R i).map (Equiv.addRight v).toEmbedding).filter (fun x=>Fin.ofNat 9 x.val=r)).card=base (c i) r
  let move := fun (s:Fin 24×Fin 9×ℕ) (next:(Fin 24→ℕ)→(Fin 9→ℕ)→Bool) (h:Fin 24→ℕ) (o:Fin 9→ℕ) =>
    let j:=s.1
    let r:=s.2.1
    let k:=s.2.2
    let a:=o r
    let b:=o (r+Fin.ofNat 9 j.val)
    let v:=fun u:Fin 9 => base j (u-r)
    let fits:=k=0 ∨ (a=0 ∧ k+b<6) ∨ (b=0 ∧ k+a<6) ∨ (a≤1 ∧ b≤1 ∧ k≤4) ∨ a+b+2*(k-1)<6
    decide (0<k ∧ k≤h j) && (if j.val<5 then
      if j=0 then decide (2*(a+2*(k-1))<6) else decide fits
      else decide (k=1 ∧ (∑u,o u*v u)<6)) &&
      next (fun i => if i=j then h i-k else h i) (fun u => o u+k*v u)
  ∀(R:Fin 54→Finset (Fin 54)) (U:Finset (Fin 54)) (c:Fin 54→Fin 24),
  norm R U c →
  (∃ss:List (Fin 24×Fin 9×ℕ),ss.foldr move (fun (h:Fin 24→ℕ) (_:Fin 9→ℕ) => decide (∀j,h j=0)) (fun j:Fin 24=>(U.filter (fun i=>c i=j)).card) 0=true) →
  ∃w:Fin 54→Fin 54,∀i∈U,∀j∈U,i≠j→Disjoint
    ((R i).map (Equiv.addRight (w i)).toEmbedding) ((R j).map (Equiv.addRight (w j)).toEmbedding)

theorem main : H1 → H2 → H3 → OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  classical
  intro schedule remainder place t p requested R P T dis pc tc two three good
  let base:Fin 24→Fin 9→ℕ := fun (j:Fin 24) (r:Fin 9) => (![2,5,17,65,257,196608,132096,67584,66576,98304,135168,70656,82176,66048,66624,147456,73728,82944,131328,66816,69696,86016,69888,81984] j:ℕ)/4^r.val%4
  let norm := fun (R:Fin 54→Finset (Fin 54)) (U:Finset (Fin 54)) (c:Fin 54→Fin 24) =>
    ∀i∈U,∃v:Fin 54,∀r:Fin 9,
      (((R i).map (Equiv.addRight v).toEmbedding).filter (fun x=>Fin.ofNat 9 x.val=r)).card=base (c i) r
  let U:=P∪T
  by_cases hard:∃c:Fin 54→Fin 24, norm R U c ∧
    (let h:=fun j:Fin 24=>(U.filter (fun i=>c i=j)).card
     List.ofFn (fun j:Fin 6 => ∑q∈Finset.univ.filter (fun q:Fin 24 => (![0,1,1,0,1,2,2,2,2,3,3,3,3,3,3,4,4,4,4,4,4,5,5,5] q:Fin 6)=j),h q)∈([[1,12,0,0,0,3],[0,13,0,0,0,3],[0,13,0,0,1,2],[0,13,0,1,0,2],[0,13,0,1,1,1],[0,13,1,0,0,2],[11,0,0,0,0,4],[10,1,0,0,0,4],[0,11,0,0,0,4],[0,11,0,0,1,3],[0,11,0,1,0,3],[9,0,0,0,0,5],[8,1,0,0,0,5],[7,2,0,0,0,5],[6,3,0,0,0,5],[0,9,0,0,0,5],[9,0,0,0,1,4],[0,9,0,0,1,4],[9,0,0,1,0,4],[0,9,0,1,0,4],[9,0,1,0,0,4],[7,0,0,0,0,6],[6,1,0,0,0,6],[0,7,0,0,0,6],[7,0,0,0,1,5],[6,1,0,0,1,5],[0,7,0,0,1,5],[7,0,0,1,0,5],[6,1,0,1,0,5],[0,7,0,1,0,5],[7,0,0,1,1,4],[7,0,1,0,0,5],[6,1,1,0,0,5],[7,0,5,0,0,1]]:List (List ℕ)))
  · obtain ⟨c,normal,key⟩:=hard
    exact place R U c normal (schedule _ key)
  · exact remainder R P T dis (by rw [tc,pc];exact requested) two three good hard

end OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
