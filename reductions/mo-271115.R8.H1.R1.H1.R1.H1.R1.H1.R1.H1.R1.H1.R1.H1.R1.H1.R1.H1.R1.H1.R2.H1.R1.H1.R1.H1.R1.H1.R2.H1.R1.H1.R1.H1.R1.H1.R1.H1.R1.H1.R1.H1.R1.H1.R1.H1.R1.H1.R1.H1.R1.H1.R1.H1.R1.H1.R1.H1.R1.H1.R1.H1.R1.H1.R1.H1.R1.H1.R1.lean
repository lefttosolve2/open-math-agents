import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! A board with four columns of size at least three, plus any number of
pairs, is covered by the previous square bound or by the dense case below.
Credit: @Katsurado
-/
namespace OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
open Finset OMA.S_mo_271115

def H1 : Prop := let g (h:ℕ):ℕ×ℕ :=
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
    let u₀:=(4*H+M)+64*P+(6*(524288*K)^4+524288*K+4*K+1)+1
    let W:=(2*(rad+2)+1)^d
    let Z:=(2*(2*(rad+2))+1)^d
    let C:=1000*((8+8*(d+1)^2)+1)
    let F:=1+(256*typ*W^2*C*e*u^2+1)+Z*C*b^2+C*P^2
    (2*(F+1),max u₀ (16*(4*(64*W*e)^2)^2+1))
  let J:ℕ→ℕ:=Nat.rec 1 (fun _ h=>max (h+1) ((g h).1+1))
  let T:ℕ:=10^22+1
  let N:=max (max (J T) ((Finset.range T).sup (fun j=>
    max (g (J j)).2 (g (J j)).1))) 1
  ∀(n:ℕ)[NeZero n],n < N→108 < n→¬n.Prime→
  ∀S:Finset (Cell n),S.card=n →
    (∀p∈S,∃q∈S,q.2=p.2∧q≠p) →
    let s (v:Shifts n) (d:Fin n):ℕ:=∑p∈S,2^(n*(p.2+d).val+(p.1+v p.2).val)
    (∀c z:Fin n,s 0 0≤s (Function.update 0 c z) 0) →
    (∀d:Fin n,s 0 0≤s 0 d) →
    let c:=fun i:Fin n=>(univ.filter (fun a=>(a,i)∈S)).card
    let D:=univ.filter (fun i=>c i≠2)
    max (2*n^2) (3*n*(∑i∈D,c i))+3*(∑i∈D,(c i)^2) < 3*(∑i∈D,c i)^2+n^2 →
    5≤(univ.filter (fun i=>3≤c i)).card →
    ¬(∃B:Finset (Fin n),(∀i∉B,c i≤4) ∧
      let m:=∑i∈B,c i
      let f:=(3*m-n)+(3*m-2*n)
      9*m^2≤9*(∑i∈B,(c i)^2)+2*n*f ∨
      ∃v:Shifts n,
        let l:=fun y:Fin n=>(B.filter (fun i=>y-v i∈univ.filter (fun a=>(a,i)∈S))).card
        9*(∑y,l y*(l y-1))≤2*f) →
    ¬(∀i,c i≤5) →
    ¬(∃ v:Shifts n,
    let R:=fun y:Fin n => univ.filter (fun i:Fin n => (y-v i,i)∈S)
    let I:=univ.filter fun y => 2≤(R y).card
    let L:=I.filter fun y => 3≤(R y).card
    (∑i∈I,if (R i).card≤4 then 2*(R i).card-1 else 2*(R i).card)≤n+1∧
    3*(∑i∈L,(R i).card)≤n+8∧
    ∃ h:Shifts n,∀ i∈L,∀ j∈L,i≠j→
    ∀ x∈R i,∀ y∈R j,x+h i≠y+h j) →
    ∃v h:Shifts n,∀j:Fin n,∃! p:Cell n,
      p∈S∧(shiftRows h (shiftColumns v p)).2=j

/-- Four specified columns contain more than two thirds of the marks.
Place these four, then the remaining pairs. -/
def H2 : Prop := ∀ (n : ℕ) [NeZero n], 101 ≤ n →
  ∀ (A : Fin n → Finset (Fin n)) (D : Finset (Fin n)), D.card=4 →
    (∑ i, (A i).card)=n → (∀ i∉D, (A i).card=0 ∨ (A i).card=2) →
    2*n < 3*(∑ i∈D, (A i).card) →
    ∃ v : Shifts n,
      let R := fun y : Fin n => univ.filter fun i => y-v i ∈ A i
      let I := univ.filter fun y => 2 ≤ (R y).card
      ∃ h : Shifts n, ∀ i∈I, ∀ j∈I, i≠j → ∀ x∈R i, ∀ y∈R j, x+h i≠y+h j

theorem denseCase (n M Q : ℕ)
    (big : max (2*n^2) (3*n*M)+3*Q < 3*M^2+n^2)
    (cs : M^2 ≤ 4*Q) : 2*n < 3*M := by
  by_contra! small
  have cmp := Nat.pow_le_pow_left small 2
  linarith only [cmp,cs,big,le_max_left (2*n^2) (3*n*M)]

theorem main : H1 → H2 → OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro later four n inst upper lower composite S size paired score one all c D heavy many initial large blocked
  let B := univ.filter fun i => 3 ≤ c i
  by_cases more : 5 ≤ B.card
  · exact later n upper lower composite S size paired one all heavy more initial large blocked
  have fourB : B.card = 4 := by change 4 ≤ B.card at many; omega
  let A := fun i : Fin n => univ.filter (fun a => (a,i)∈S)
  have mass : (∑ i, (A i).card)=n := by
    simp only [A,card_filter]
    rw [sum_comm,← Fintype.sum_prod_type (fun p : Fin n × Fin n => if p∈S then (1:ℕ) else 0)]
    simp [size]
  have two (i : Fin n) (hi : (A i).Nonempty) : 2 ≤ (A i).card := by
    obtain ⟨x,hx⟩ := hi
    obtain ⟨⟨y,j⟩,hy,eq,ne⟩ := paired (x,i) (mem_filter.mp hx).2
    change j=i at eq
    subst j
    have hit : y∈A i := mem_filter.mpr ⟨mem_univ _,hy⟩
    by_contra! low
    have same : y=x := card_le_one.mp (by omega : (A i).card ≤ 1) y hit x hx
    exact ne (Prod.ext same rfl)
  have rest (i : Fin n) (hi : i∉B) : c i=0 ∨ c i=2 := by
    have lt : ¬ 3 ≤ c i := fun h => hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    by_cases e : c i = 0
    · exact Or.inl e
    have low : 2 ≤ c i := two i (card_pos.mp (Nat.pos_of_ne_zero e))
    omega
  have sub : B ⊆ D := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,ne_of_gt (mem_filter.mp hi).2⟩
  have sum : (∑ i∈B,c i) = ∑ i∈D,c i := by
    apply sum_subset sub
    intro i hi off
    exact (rest i off).resolve_right (mem_filter.mp hi).2
  have cs := sq_sum_le_card_mul_sum_sq (s:=B) (f:=c)
  rw [fourB,sum,Nat.cast_id] at cs
  have sqle : (∑ i∈B,(c i)^2) ≤ ∑ i∈D,(c i)^2 :=
    sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
  have dense : 2*n < 3*(∑ i∈B,c i) := by
    rw [sum]
    exact denseCase _ _ _ heavy (cs.trans (Nat.mul_le_mul_left _ sqle))
  obtain ⟨v,h⟩ := four n (by omega) A B fourB mass rest dense
  apply OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.close S size v
  simpa only [A,mem_filter,mem_univ,true_and] using h

end OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
