import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Column rotations for sides 92, 93 and 94.
Each case uses the same three bounds for the subsequent row placements.
Credit: @Katsurado
-/
namespace OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open Finset OMA.S_mo_271115

def H1 : Prop := let scale (h:ℕ):ℕ×ℕ :=
    let d:=h-1
    let rad:=2^26*(d+1)^2
    let typ:=2^(d+1)+1
    let K:=(2^25*typ)^64
    let b:=(4*64^2+4)*K+1
    let B:=8*b
    let it:=32*B^2*(64+3)
    let H:=b*2^it
    let M:=40*B*2^it*H
    let P:=1+8*66^2*H+16*(B*(it+1))*(B+4*(64+1)*M)*(66+8*66^2)*M^2
    let u:=65536*K
    let e:=8*u
    let onset:=(4*H+M)+64*P+(6*(524288*K)^4+524288*K+4*K+1)+1
    let W:=(2*(rad+2)+1)^d
    let Z:=(2*(2*(rad+2))+1)^d
    let C:=1000*((8+8*(d+1)^2)+1)
    let F:=1+(256*typ*W^2*C*e*u^2+1)+Z*C*b^2+C*P^2
    (2*(F+1),max onset (16*(4*(64*W*e)^2)^2+1))
  let cut:ℕ→ℕ:=Nat.rec 1 (fun _ h=>max (h+1) ((scale h).1+1))
  let bs:ℕ:=10^22+1
  let N:=max (max (cut bs) ((Finset.range bs).sup (fun j=>
    max (scale (cut j)).2 (scale (cut j)).1))) 1
  ∀(n:ℕ)[NeZero n],n < N→94 < n→¬n.Prime→(¬(∀A:Fin n→Finset (Fin n),(∑i,(A i).card)=n →
  (∀i,(A i).Nonempty→2≤(A i).card)→∃v:Fin n→Fin n,∃r:List ℕ,
    (let ℓ:=fun y:Fin n=>(univ.filter (fun i=>y-v i∈A i)).card
     r.Perm ((univ.filter (fun y=>2≤ℓ y)).toList.map ℓ)) ∧
    (∀k∈r,k=2∨k=3∨k=4) ∧
    16*r.count 4≤n+15∧3*(3*r.count 3+4*r.count 4)≤n+8 ∧
    3*r.count 2+2*(3*r.count 3+4*r.count 4)≤n+1)) →
  ∀S:Finset (Cell n),S.card=n →
    (∀p∈S,∃q∈S,q.2=p.2∧q≠p) →
    let val (v:Shifts n) (d:Fin n):ℕ:=∑p∈S,2^(n*(p.2+d).val+(p.1+v p.2).val)
    (∀c z:Fin n,val 0 0≤val (Function.update 0 c z) 0) →
    (∀d:Fin n,val 0 0≤val 0 d) →
    let c:=fun i:Fin n=>(univ.filter (fun a=>(a,i)∈S)).card
    let D:=univ.filter (fun i=>c i≠2)
    max (2*n^2) (3*n*(∑i∈D,c i))+3*(∑i∈D,(c i)^2) < 3*(∑i∈D,c i)^2+n^2 →
    4≤(univ.filter (fun i=>3≤c i)).card →
    ¬(∃B:Finset (Fin n),(∀i∉B,c i≤4) ∧
      let m:=∑i∈B,c i
      let f:=(3*m-n)+(3*m-2*n)
      9*m^2≤9*(∑i∈B,(c i)^2)+2*n*f ∨
      ∃v:Shifts n,
        let l:=fun y:Fin n=>(B.filter (fun i=>y-v i∈univ.filter (fun a=>(a,i)∈S))).card
        9*(∑y,l y*(l y-1))≤2*f) →
    ∃v h:Shifts n,∀j:Fin n,∃! p:Cell n,
      p∈S∧(shiftRows h (shiftColumns v p)).2=j

def H2 : Prop := ∀ A : Fin 92 → Finset (Fin 92), (∑ i, (A i).card) = 92 →
  (∀ i, (A i).Nonempty → 2 ≤ (A i).card) → ∃ v : Fin 92 → Fin 92, ∃ r : List ℕ,
    (let load := fun y : Fin 92 => (univ.filter (fun i => y - v i ∈ A i)).card
     r.Perm ((univ.filter (fun y => 2 ≤ load y)).toList.map load)) ∧
    (∀ k ∈ r, k = 2 ∨ k = 3 ∨ k = 4) ∧
    16 * r.count 4 ≤ 92 + 15 ∧ 3 * (3 * r.count 3 + 4 * r.count 4) ≤ 92 + 8 ∧
    3 * r.count 2 + 2 * (3 * r.count 3 + 4 * r.count 4) ≤ 92 + 1

def H3 : Prop := ∀ A : Fin 93 → Finset (Fin 93), (∑ i, (A i).card) = 93 →
  (∀ i, (A i).Nonempty → 2 ≤ (A i).card) → ∃ v : Fin 93 → Fin 93, ∃ r : List ℕ,
    (let load := fun y : Fin 93 => (univ.filter (fun i => y - v i ∈ A i)).card
     r.Perm ((univ.filter (fun y => 2 ≤ load y)).toList.map load)) ∧
    (∀ k ∈ r, k = 2 ∨ k = 3 ∨ k = 4) ∧
    16 * r.count 4 ≤ 93 + 15 ∧ 3 * (3 * r.count 3 + 4 * r.count 4) ≤ 93 + 8 ∧
    3 * r.count 2 + 2 * (3 * r.count 3 + 4 * r.count 4) ≤ 93 + 1

def H4 : Prop := ∀ A : Fin 94 → Finset (Fin 94), (∑ i, (A i).card) = 94 →
  (∀ i, (A i).Nonempty → 2 ≤ (A i).card) → ∃ v : Fin 94 → Fin 94, ∃ r : List ℕ,
    (let load := fun y : Fin 94 => (univ.filter (fun i => y - v i ∈ A i)).card
     r.Perm ((univ.filter (fun y => 2 ≤ load y)).toList.map load)) ∧
    (∀ k ∈ r, k = 2 ∨ k = 3 ∨ k = 4) ∧
    16 * r.count 4 ≤ 94 + 15 ∧ 3 * (3 * r.count 3 + 4 * r.count 4) ≤ 94 + 8 ∧
    3 * r.count 2 + 2 * (3 * r.count 3 + 4 * r.count 4) ≤ 94 + 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro later side92 side93 side94 n inst upper lower composite fails
  by_cases after : 94 < n
  · exact later n upper after composite fails
  have cases : n = 92 ∨ n = 93 ∨ n = 94 := by omega
  rcases cases with rfl|rfl|rfl
  · exact (fails side92).elim
  · exact (fails side93).elim
  · exact (fails side94).elim
end OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
