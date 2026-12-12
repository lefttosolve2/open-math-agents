import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Reduce to boards having a column with at least six marks.
For smaller columns, two sums certify that the rows fit after translating the columns.
Credit: @Katsurado
-/
namespace OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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

/-- Control the cost of nontrivial rows and the squares of the larger row sizes. -/
def H2 : Prop := ∀ (n : ℕ) [NeZero n], 97 ≤ n →
    ∀ A : Fin n → Finset (Fin n), (∑ i, (A i).card)=n →
    (∀ i, (A i).card≤5) → 2*n<5*(∑ i, if (A i).card=5 then 5 else 0) →
    ∃ v : Fin n → Fin n,
      let l := fun y : Fin n => (univ.filter fun i => y-v i∈A i).card
      (∑ y, if l y ≤ 1 then 0 else if l y≤4 then 2*l y-1 else 2*l y) ≤ n+1 ∧
      (∑ y, if 3≤l y then (l y)^2 else 0) ≤ n+8

/-- Greedy translation when the previously placed, larger shapes forbid fewer than all offsets. -/
theorem arrangeRows {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
    {I : Type*} [DecidableEq I] (R : I → Finset K) (s₀ : Finset I)
    (budget : ∀ s ⊆ s₀, ∀ i ∈ s, (∀ j ∈ s, (R i).card ≤ (R j).card) →
      (∑ j ∈ s.erase i, (R i).card*(R j).card) < Fintype.card K) :
    ∃ h : I → K, ∀ i ∈ s₀, ∀ j ∈ s₀, i ≠ j → ∀ a ∈ R i, ∀ b ∈ R j, a+h i ≠ b+h j := by
  classical
  suffices hs : ∀ s ⊆ s₀, ∃ h : I → K, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ a ∈ R i, ∀ b ∈ R j, a+h i ≠ b+h j by
    exact hs s₀ (by rfl)
  intro s incl
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases nonempty : s.Nonempty
    · obtain ⟨i,hi,small⟩ := s.exists_min_image (fun j => (R j).card) nonempty
      let t := s.erase i
      obtain ⟨h, placed⟩ := ih t (Finset.erase_ssubset hi) ((erase_subset i s).trans incl)
      let differences (j : I) := ((R j) ×ˢ (R i)).image (fun p => p.1+h j-p.2)
      let bad := t.biUnion differences
      have count : bad.card ≤ ∑ j ∈ t, (R i).card*(R j).card := calc
        _ ≤ ∑ j ∈ t, (differences j).card := Finset.card_biUnion_le
        _ ≤ _ := sum_le_sum fun j _ => by
          simpa only [Finset.card_product, Nat.mul_comm (R j).card] using
            (Finset.card_image_le (s:=(R j) ×ˢ (R i)) (f:=fun p => p.1+h j-p.2))
      have enough : bad.card < Fintype.card K := count.trans_lt (budget s incl i hi small)
      obtain ⟨x,hx⟩ : ∃ x : K, x ∉ bad := by
        by_contra! all
        have inc : (Finset.univ : Finset K) ⊆ bad := fun x _ => all x
        have := Finset.card_le_card inc
        simp only [card_univ] at this
        omega
      have apart (j : I) (hj : j ∈ t) (a : K) (ha : a ∈ R i) (b : K) (hb : b ∈ R j) :
          a+x ≠ b+h j := by
        intro eq
        have mem : b+h j-a ∈ differences j :=
          mem_image_of_mem _ (mem_product.mpr ⟨hb,ha⟩ : (b,a) ∈ (R j) ×ˢ (R i))
        have e : x = b+h j-a := (eq_sub_iff_add_eq).2 ((add_comm x a).trans eq)
        exact hx (e ▸ mem_biUnion.mpr ⟨j,hj,mem⟩)
      refine ⟨Function.update h i x, ?_⟩
      intro j hj k hk ne a ha b hb
      by_cases ji : j=i
      · subst j
        simpa [Function.update_of_ne ne.symm] using apart k (mem_erase.mpr ⟨ne.symm,hk⟩) a ha b hb
      · by_cases ki : k=i
        · subst k
          simpa [Function.update_of_ne ji] using (apart j (mem_erase.mpr ⟨ji,hj⟩) b hb a ha).symm
        · simpa [Function.update_of_ne ji,Function.update_of_ne ki] using
            placed j (mem_erase.mpr ⟨ji,hj⟩) k (mem_erase.mpr ⟨ki,hk⟩) ne a ha b hb
    · refine ⟨fun _ => 0, fun i hi => ?_⟩
      exact (nonempty ⟨i,hi⟩).elim

theorem squareBridge {n : ℕ} [NeZero n] (R : Fin n → Finset (Fin n))
    (cost : (∑ i, if (R i).card≤1 then 0 else
      if (R i).card≤4 then 2*(R i).card-1 else 2*(R i).card) ≤ n+1)
    (energy : (∑ i, if 3≤(R i).card then (R i).card^2 else 0) ≤ n+8) :
    let I := univ.filter fun y => 2≤(R y).card
    let L := I.filter fun y => 3≤(R y).card
    (∑ i∈I, if (R i).card≤4 then 2*(R i).card-1 else 2*(R i).card) ≤ n+1 ∧
    3*(∑ i∈L, (R i).card) ≤ n+8 ∧
    ∃ h : Shifts n, ∀ i∈L, ∀ j∈L, i≠j → ∀ x∈R i, ∀ y∈R j, x+h i≠y+h j := by
  intro I L
  have big (i : Fin n) (hi : i∈L) : 3≤(R i).card := (mem_filter.mp hi).2
  have squares : (∑ i∈L, (R i).card^2) ≤ n+8 := by
    refine le_trans ?_ energy
    refine le_trans ?_ (sum_le_sum_of_subset (subset_univ L))
    apply sum_le_sum
    intro i hi
    simp only [if_pos (big i hi),le_refl]
  refine ⟨?_,?_,arrangeRows R L ?_⟩
  · refine le_trans ?_ cost
    refine le_trans ?_ (sum_le_sum_of_subset (subset_univ I))
    apply sum_le_sum
    intro i hi
    have h : 2≤(R i).card := (mem_filter.mp hi).2
    simp only [if_neg (show ¬ (R i).card≤1 by omega),le_refl]
  · rw [Finset.mul_sum]
    refine le_trans ?_ squares
    apply sum_le_sum
    intro i hi
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (big i hi)
  intro s sub i hi least
  have paid : (∑ j∈s.erase i, (R i).card*(R j).card) ≤
      ∑ j∈s.erase i, (R j).card^2 := by
    apply sum_le_sum
    intro j hj
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (least j (mem_erase.mp hj).2)
  have total : (∑ j∈s.erase i, (R j).card^2) + (R i).card^2 ≤ n+8 := by
    rw [s.sum_erase_add (fun j => (R j).card^2) hi]
    exact (sum_le_sum_of_subset sub).trans squares
  have nine : 9 ≤ (R i).card^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (big i (sub hi)) (big i (sub hi))
  rw [Fintype.card_fin]
  omega

theorem main : H1 → H2 → OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro later place n inst upper lower composite S size paired
  intro score one all c D heavy many initial few blocked
  by_cases small : ∀ i, c i≤5
  · exfalso
    apply blocked
    let A := fun i : Fin n => univ.filter (fun a => (a,i)∈S)
    have mass : (∑ i, (A i).card)=n := by
      simp only [A,card_filter]
      rw [sum_comm,← Fintype.sum_prod_type (fun p : Fin n × Fin n => if p∈S then (1:ℕ) else 0)]
      simp [size]
    have enough : 2*n<5*(∑ i, if (A i).card=5 then 5 else 0) :=
      lt_of_not_ge (fun le => few ⟨small,le⟩)
    have large : 97 ≤ n := (show 97 ≤ 101 by decide).trans lower
    obtain ⟨v,budget,energy⟩ := place n large A mass small enough
    let R := fun y : Fin n => univ.filter (fun i : Fin n => (y-v i,i)∈S)
    have same (y : Fin n) : (univ.filter fun i => y-v i∈A i) = R y := by
      ext i
      simp [R,A]
    simp only [same] at budget energy
    exact ⟨v,squareBridge R budget energy⟩
  exact later n upper lower composite S size paired one all heavy many initial small blocked

end OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
