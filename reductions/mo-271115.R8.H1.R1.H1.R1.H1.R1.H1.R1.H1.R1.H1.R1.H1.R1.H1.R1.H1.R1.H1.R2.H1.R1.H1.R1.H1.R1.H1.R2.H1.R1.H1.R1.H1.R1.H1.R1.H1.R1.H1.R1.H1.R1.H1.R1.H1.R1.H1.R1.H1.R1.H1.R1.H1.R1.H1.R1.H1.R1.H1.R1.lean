import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Reduce to boards on which the improved row packing test fails after
every vertical move. The rows with three or four marks each save one unit.
Credit: @Katsurado
-/
namespace OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  ∀(n:ℕ)[NeZero n],n < N→100 < n→¬n.Prime→
  ∀S:Finset (Cell n),S.card=n →
    (∀p∈S,∃q∈S,q.2=p.2∧q≠p) →
    let s (v:Shifts n) (d:Fin n):ℕ:=∑p∈S,2^(n*(p.2+d).val+(p.1+v p.2).val)
    (∀c z:Fin n,s 0 0≤s (Function.update 0 c z) 0) →
    (∀d:Fin n,s 0 0≤s 0 d) →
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
    ¬((∀i,c i≤5)∧5*(∑i,if c i=5 then 5 else 0)≤2*n) →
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

/-- Pack pairs while allowing a previously placed row to move. -/
def H2 : Prop := ∀ (n : ℕ) [NeZero n], 97≤n →
    ∀ (R : Fin n → Finset (Fin n)) (s : Finset (Fin n)),
    (∀ i∈s, 2≤(R i).card) →
    (∑ i∈s, if (R i).card≤4 then 2*(R i).card-1 else 2*(R i).card) ≤ n+1 →
    let L := s.filter fun y => 3≤(R y).card
    3*(∑ i∈L,(R i).card) ≤ n+8 →
    (∃ h : Shifts n, ∀ i∈L, ∀ j∈L, i≠j → ∀ x∈R i, ∀ y∈R j, x+h i≠y+h j) →
    ∃ h : Shifts n, ∀ i∈s, ∀ j∈s, i≠j → ∀ x∈R i, ∀ y∈R j, x+h i≠y+h j

/-- Complete a placement of the rows with at least two marks, then use
the total number of marks to get a bijection onto the columns. -/
theorem close {n : ℕ} [NeZero n] (S : Finset (Cell n)) (size : S.card=n) (v : Shifts n)
    (setup :
      let R := fun y : Fin n => univ.filter (fun i : Fin n => (y-v i,i)∈S)
      let s := univ.filter (fun y => 2 ≤ (R y).card)
      ∃ h : Shifts n, ∀ i∈s, ∀ j∈s, i≠j → ∀ x∈R i, ∀ y∈R j, x+h i≠y+h j) :
    ∃ v h : Shifts n, ∀ j : Fin n, ∃! p : Cell n,
      p∈S ∧ (shiftRows h (shiftColumns v p)).2=j := by
  classical
  let R := fun y : Fin n => univ.filter (fun i : Fin n => (y-v i,i)∈S)
  let s := univ.filter (fun y => 2 ≤ (R y).card)
  let shift := fun (T : Finset (Fin n)) (z : Fin n) => T.map (Equiv.addRight z).toEmbedding
  have light (i : Fin n) (hi : i∉s) : (R i).card ≤ 1 := by
    by_contra! large
    exact hi (mem_filter.mpr ⟨mem_univ _,large⟩)
  have mass : (∑ y, (R y).card) ≤ Fintype.card (Fin n) := by
    calc
      _ = ∑ i : Fin n, ∑ z : Fin n, if (z,i)∈S then (1:ℕ) else 0 := by
        simp only [R,card_filter]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        exact (Equiv.subRight (v i)).sum_comp (fun z => if (z,i)∈S then (1:ℕ) else 0)
      _ = S.card := by
        rw [sum_comm,← Fintype.sum_prod_type (fun p : Fin n × Fin n => if p∈S then (1:ℕ) else 0)]
        simp
      _ ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact size.le
  change ∃ h : Shifts n, ∀ i∈s, ∀ j∈s, i≠j → ∀ x∈R i, ∀ y∈R j, x+h i≠y+h j at setup
  obtain ⟨h₀,start⟩ := setup
  have ok : ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h₀ i)) (shift (R j) (h₀ j)) := by
    intro i hi j hj ne
    apply disjoint_left.mpr
    intro z hx hy
    obtain ⟨x,hx,ex⟩ := mem_map.mp hx
    obtain ⟨y,hy,ey⟩ := mem_map.mp hy
    exact start i hi j hj ne x hx y hy (ex.trans ey.symm)
  have run (u : Finset (Fin n)) (dis : Disjoint u s) : ∃ h : Shifts n, ∀ i∈s∪u, ∀ j∈s∪u, i≠j →
      Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
    induction u using Finset.induction_on with
    | empty => exact ⟨h₀,by simpa using ok⟩
    | @insert i u fresh ih =>
      obtain ⟨w,hv⟩ := ih (dis.mono_left (subset_insert _ _))
      have hs : i∉s := disjoint_left.mp dis (mem_insert_self _ _)
      have ni : i∉s∪u := by simp [hs,fresh]
      let used := (s∪u).biUnion (fun j => shift (R j) (w j))
      obtain ⟨z,hz⟩ : ∃ z : Fin n, Disjoint (shift (R i) z) used := by
        by_cases zero : (R i).card=0
        · exact ⟨0,by simp [card_eq_zero.mp zero,shift]⟩
        have one : (R i).card=1 := by have := light i hs;omega
        obtain ⟨a,ha⟩ := card_eq_one.mp one
        have uc : used.card≤∑ j∈s∪u, (R j).card := by
          simpa [used,shift] using (card_biUnion_le (s:=s∪u) (t:=fun j => shift (R j) (w j)))
        have sz := (sum_le_sum_of_subset_of_nonneg (subset_univ (insert i (s∪u))) (by intros; omega)).trans mass
        rw [sum_insert ni,one] at sz
        obtain ⟨q,_,hq⟩ := exists_mem_notMem_of_card_lt_card
          (show used.card<(univ : Finset (Fin n)).card by rw [card_univ];omega)
        have geom : a+(q-a)=q := by abel
        exact ⟨q-a,by simpa [ha,shift,geom] using hq⟩
      let h := Function.update w i z
      have new (j) (hj : j∈s∪u) : Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
        have ne : j≠i := fun e => ni (e ▸ hj)
        have subset : shift (R j) (w j) ⊆ used := fun _ hy => mem_biUnion.mpr ⟨j,hj,hy⟩
        simpa [h,Function.update_of_ne ne] using hz.mono_right subset
      have eq : s∪insert i u = insert i (s∪u) := by ext; simp
      rw [eq]
      refine ⟨h,fun j hj l hl ne => ?_⟩
      rcases mem_insert.mp hj with hj'|hj'
      · subst j
        exact new _ ((mem_insert.mp hl).resolve_left ne.symm)
      · rcases mem_insert.mp hl with hl'|hl'
        · subst l; exact (new _ hj').symm
        · have nj : j≠i := fun e => ni (e ▸ hj')
          have nl : l≠i := fun e => ni (e ▸ hl')
          simpa [h,Function.update_of_ne nj,Function.update_of_ne nl] using hv j hj' l hl' ne
  obtain ⟨h,works⟩ := run sᶜ disjoint_compl_left
  have apart (i j : Fin n) (ne : i≠j) :
      Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := works i (by simp) j (by simp) ne
  let dest (p : S) := p.val.2+h (p.val.1+v p.val.2)
  have inj : Function.Injective dest := by
    rintro ⟨⟨r,i⟩,hi⟩ ⟨⟨w,j⟩,hj⟩ eq
    change i+h (r+v i) = j+h (w+v j) at eq
    have mem (r i : Fin n) (hi : (r,i)∈S) : i+h (r+v i) ∈ shift (R (r+v i)) (h (r+v i)) := by
      apply mem_map.mpr
      exact ⟨i,by simpa [R] using hi,rfl⟩
    have same : r+v i = w+v j := by
      by_contra diff
      exact disjoint_left.mp (apart _ _ diff) (mem r i hi) (eq ▸ mem w j hj)
    rw [same] at eq
    have ij := add_right_cancel eq
    subst j
    exact Subtype.ext (Prod.ext (add_right_cancel same) rfl)
  have both := (Fintype.bijective_iff_injective_and_card dest).mpr ⟨inj,by simpa using size⟩
  refine ⟨v,h,fun j => ?_⟩
  obtain ⟨p,hp⟩ := both.surjective j
  exact ⟨p.val,⟨p.property,hp⟩,fun q hq => congrArg Subtype.val
    (inj (a₁:=(⟨q,hq.1⟩:S)) (a₂:=p) (hq.2.trans hp.symm))⟩

theorem main : H1 → H2 → OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro later packing n inst upper lower composite fails S size paired
  intro score one all c D heavy many initial five
  by_cases ok : ∃ v:Shifts n,
    let R:=fun y:Fin n => univ.filter (fun i:Fin n => (y-v i,i)∈S)
    let I:=univ.filter fun y => 2≤(R y).card
    let L:=I.filter fun y => 3≤(R y).card
    (∑i∈I,if (R i).card≤4 then 2*(R i).card-1 else 2*(R i).card)≤n+1∧
    3*(∑i∈L,(R i).card)≤n+8∧
    ∃ h:Shifts n,∀ i∈L,∀ j∈L,i≠j→
    ∀ x∈R i,∀ y∈R j,x+h i≠y+h j
  · obtain ⟨v,budget,limit,large⟩ := ok
    let R := fun y : Fin n => univ.filter (fun i : Fin n => (y-v i,i)∈S)
    let active := univ.filter fun y => 2≤(R y).card
    exact close S size v (packing n (by omega) R active (fun _ hi => (mem_filter.mp hi).2)
      budget limit large)
  exact later n upper lower composite S size paired one all heavy many initial five ok
end OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
