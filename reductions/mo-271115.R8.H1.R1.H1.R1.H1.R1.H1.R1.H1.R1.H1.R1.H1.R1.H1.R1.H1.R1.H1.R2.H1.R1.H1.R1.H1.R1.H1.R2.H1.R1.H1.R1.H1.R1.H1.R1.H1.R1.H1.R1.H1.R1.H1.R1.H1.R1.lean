import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Complete a placement starting with any set of columns containing
all columns of size five or more. Count collisions directly or use an
upper bound from averaging the shifts of the chosen columns.
Credit: @Katsurado
-/
namespace OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  ∀(n:ℕ)[NeZero n],n < N→91 < n→¬n.Prime→(¬(∀A:Fin n→Finset (Fin n),(∑i,(A i).card)=n →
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

/-- Each pair of marks in the same row counts twice in the sum over y. -/
def H2 : Prop := ∀ (n : ℕ) [NeZero n], 84 ≤ n → ∀ (S : Finset (Cell n)), S.card=n →
    (∀ p∈S, ∃ q∈S, q.2=p.2 ∧ q≠p) →
    let c := fun i : Fin n => (univ.filter (fun a => (a,i)∈S)).card
    (∃ B : Finset (Fin n), (∀ i∉B, c i ≤ 4) ∧
      let m := ∑ i∈B, c i
      let f := (3*m-n)+(3*m-2*n)
      9*m^2 ≤ 9*(∑ i∈B, (c i)^2)+2*n*f ∨
      ∃ v : Shifts n,
        let l := fun y : Fin n => (B.filter (fun i => y-v i∈univ.filter (fun a => (a,i)∈S))).card
        9*(∑ y, l y*(l y-1)) ≤ 2*f) →
    ∃ v h : Shifts n, ∀ j : Fin n, ∃! p : Cell n,
      p∈S ∧ (shiftRows h (shiftColumns v p)).2=j

theorem main : H1 → H2 → OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro later good n inst upper lower composite fails S size paired
  intro score one all c D heavy many _
  by_cases ok : (∃ B : Finset (Fin n), (∀ i∉B, c i ≤ 4) ∧
      let m := ∑ i∈B, c i
      let f := (3*m-n)+(3*m-2*n)
      9*m^2 ≤ 9*(∑ i∈B, (c i)^2)+2*n*f ∨
      ∃ v : Shifts n,
        let l := fun y : Fin n => (B.filter (fun i => y-v i∈univ.filter (fun a => (a,i)∈S))).card
        9*(∑ y, l y*(l y-1)) ≤ 2*f)
  · exact good n (by omega) S size paired ok
  exact later n upper lower composite fails S size paired one all heavy many ok
end OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
