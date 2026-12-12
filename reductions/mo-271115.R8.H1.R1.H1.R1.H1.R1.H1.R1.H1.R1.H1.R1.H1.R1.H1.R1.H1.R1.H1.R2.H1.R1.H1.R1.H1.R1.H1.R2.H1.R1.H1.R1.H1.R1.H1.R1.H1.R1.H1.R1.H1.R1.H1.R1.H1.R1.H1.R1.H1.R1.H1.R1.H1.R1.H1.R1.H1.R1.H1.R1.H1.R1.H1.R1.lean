import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Use the improved row placement criterion at sides 102, 104 and 105.
Place rows of size four first. The triple bound then allows all triples
to be placed, and the pair bound is the one from the row rearrangement.
Credit: @Katsurado
-/
namespace OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  ∀(n:ℕ)[NeZero n],n < N→105 < n→¬n.Prime→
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

def H2 : Prop := ∀ A : Fin 102 → Finset (Fin 102), (∑ i, (A i).card) = 102 →
  (∀ i, (A i).Nonempty → 2 ≤ (A i).card) → ∃ v : Fin 102 → Fin 102, ∃ r : List ℕ,
    (let load := fun y : Fin 102 => (univ.filter (fun i => y - v i ∈ A i)).card
     r.Perm ((univ.filter (fun y => 2 ≤ load y)).toList.map load)) ∧
    (∀ k ∈ r, k = 2 ∨ k = 3 ∨ k = 4) ∧
    16 * r.count 4 ≤ 102 + 15 ∧ 3 * (3 * r.count 3 + 4 * r.count 4) ≤ 102 + 8 ∧
    3 * r.count 2 + 5 * r.count 3 + 7 * r.count 4 ≤ 102 + 1

def H3 : Prop := ∀ A : Fin 104 → Finset (Fin 104), (∑ i, (A i).card) = 104 →
  (∀ i, (A i).Nonempty → 2 ≤ (A i).card) → ∃ v : Fin 104 → Fin 104, ∃ r : List ℕ,
    (let load := fun y : Fin 104 => (univ.filter (fun i => y - v i ∈ A i)).card
     r.Perm ((univ.filter (fun y => 2 ≤ load y)).toList.map load)) ∧
    (∀ k ∈ r, k = 2 ∨ k = 3 ∨ k = 4) ∧
    16 * r.count 4 ≤ 104 + 15 ∧ 3 * (3 * r.count 3 + 4 * r.count 4) ≤ 104 + 8 ∧
    3 * r.count 2 + 5 * r.count 3 + 7 * r.count 4 ≤ 104 + 1

def H4 : Prop := ∀ A : Fin 105 → Finset (Fin 105), (∑ i, (A i).card) = 105 →
  (∀ i, (A i).Nonempty → 2 ≤ (A i).card) → ∃ v : Fin 105 → Fin 105, ∃ r : List ℕ,
    (let load := fun y : Fin 105 => (univ.filter (fun i => y - v i ∈ A i)).card
     r.Perm ((univ.filter (fun y => 2 ≤ load y)).toList.map load)) ∧
    (∀ k ∈ r, k = 2 ∨ k = 3 ∨ k = 4) ∧
    16 * r.count 4 ≤ 105 + 15 ∧ 3 * (3 * r.count 3 + 4 * r.count 4) ≤ 105 + 8 ∧
    3 * r.count 2 + 5 * r.count 3 + 7 * r.count 4 ≤ 105 + 1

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

/-- Translate the list of row sizes into the three tests on active rows. -/
theorem fromCounts {n : ℕ} [NeZero n] (R : Fin n → Finset (Fin n)) (s : Finset (Fin n))
    (r : List ℕ) (perm : r.Perm (s.toList.map (fun i => (R i).card)))
    (types : ∀ k ∈ r, k = 2 ∨ k = 3 ∨ k = 4)
    (four : 16 * r.count 4 ≤ n + 15)
    (three : 3 * (3 * r.count 3 + 4 * r.count 4) ≤ n + 8)
    (room : 3 * r.count 2 + 5 * r.count 3 + 7 * r.count 4 ≤ n + 1) :
    let T := s.filter fun i => 3 ≤ (R i).card
    (∑ i∈s, if (R i).card≤4 then 2*(R i).card-1 else 2*(R i).card) ≤ n+1 ∧
    3*(∑ i∈T, (R i).card) ≤ n+8 ∧
    ∃ h : Shifts n, ∀ i∈T, ∀ j∈T, i≠j → ∀ x∈R i, ∀ y∈R j, x+h i≠y+h j := by
  classical
  intro T
  let rows (k : ℕ) := s.filter (fun i => (R i).card = k)
  have counts (k : ℕ) : (rows k).card = r.count k := by
    rw [perm.count_eq k]
    have e := s.nodup_toList.card_eq_countP (P := fun i => (R i).card = k)
    simpa [rows, List.count, List.countP_map, Function.comp_def, Bool.beq_eq_decide_eq] using e
  have mass (k : ℕ) : (∑ j ∈ rows k, (R j).card) = k * r.count k := by
    calc
      _ = (rows k).card * k := sum_const_nat (fun j hj => (mem_filter.mp hj).2)
      _ = _ := by rw [counts, Nat.mul_comm]
  have sizes (i : Fin n) (hi : i ∈ T) : (R i).card = 3 ∨ (R i).card = 4 := by
    obtain ⟨mem,ne⟩ := mem_filter.mp hi
    have inList : (R i).card ∈ r :=
      perm.mem_iff.mpr (List.mem_map_of_mem (f := fun j => (R j).card) (mem_toList.mpr mem))
    exact (types _ inList).resolve_left (by omega)
  have split : T = rows 3 ∪ rows 4 := by
    ext i
    constructor
    · intro hi
      have mem := (mem_filter.mp hi).1
      rcases sizes i hi with a | b
      · exact mem_union_left _ (mem_filter.mpr ⟨mem,a⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem,b⟩)
    · intro hi
      rcases mem_union.mp hi with h | h <;>
        obtain ⟨mem,sz⟩ := mem_filter.mp h <;>
        exact mem_filter.mpr ⟨mem,by omega⟩
  have apart : Disjoint (rows 3) (rows 4) := by
    apply disjoint_left.mpr
    intro i ha hb
    have a : (R i).card = 3 := (mem_filter.mp ha).2
    have b : (R i).card = 4 := (mem_filter.mp hb).2
    omega
  have total : (∑ j ∈ T, (R j).card) = 3 * r.count 3 + 4 * r.count 4 := by
    rw [split, sum_union apart, mass, mass]
  have parts : s = rows 2 ∪ T := by
    ext i
    constructor
    · intro hi
      have inList : (R i).card ∈ r :=
        perm.mem_iff.mpr (List.mem_map_of_mem (f := fun j => (R j).card) (mem_toList.mpr hi))
      rcases types _ inList with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,by omega⟩)
    · intro hi
      rcases mem_union.mp hi with h|h <;> exact (mem_filter.mp h).1
  have sep : Disjoint (rows 2) T := by
    apply disjoint_left.mpr
    intro i h ht
    have pair : (R i).card = 2 := (mem_filter.mp h).2
    have big : 3 ≤ (R i).card := (mem_filter.mp ht).2
    omega
  have charge (k : ℕ) :
      (∑ j∈rows k, if (R j).card≤4 then 2*(R j).card-1 else 2*(R j).card) =
        (if k≤4 then 2*k-1 else 2*k) * r.count k := by
    calc
      _ = (rows k).card * (if k≤4 then 2*k-1 else 2*k) := by
        apply sum_const_nat
        intro j hj
        have eq : (R j).card = k := (mem_filter.mp hj).2
        rw [eq]
      _ = _ := by rw [counts, Nat.mul_comm]
  refine ⟨?_,by rw [total]; exact three,arrangeRows R T ?_⟩
  · rw [parts, sum_union sep, split, sum_union apart, charge, charge, charge, ← Nat.add_assoc]
    exact room
  have budget (u : Finset (Fin n)) (incl : u ⊆ T) (i : Fin n) (hi : i ∈ u)
      (least : ∀ j ∈ u, (R i).card ≤ (R j).card) :
      (∑ j ∈ u.erase i, (R i).card * (R j).card) < Fintype.card (Fin n) := by
    rw [← Finset.mul_sum, Fintype.card_fin]
    have remove := u.sum_erase_add (fun j => (R j).card) hi
    rcases sizes i (incl hi) with e | e
    · have bound : (∑ j ∈ u, (R j).card) ≤ ∑ j ∈ T, (R j).card :=
        sum_le_sum_of_subset incl
      rw [total] at bound
      rw [e]
      omega
    · have onlyFour : u ⊆ rows 4 := by
        intro j hj
        have mem := (mem_filter.mp (incl hj)).1
        have low := least j hj
        have high := sizes j (incl hj)
        exact mem_filter.mpr ⟨mem,by omega⟩
      have bound : (∑ j ∈ u, (R j).card) ≤ ∑ j ∈ rows 4, (R j).card :=
        sum_le_sum_of_subset onlyFour
      rw [mass] at bound
      rw [e]
      omega
  exact budget

theorem step {n : ℕ} [NeZero n]
    (vertical : ∀ A : Fin n → Finset (Fin n), (∑ i, (A i).card) = n →
  (∀ i, (A i).Nonempty → 2 ≤ (A i).card) → ∃ v : Fin n → Fin n, ∃ r : List ℕ,
    (let load := fun y : Fin n => (univ.filter (fun i => y - v i ∈ A i)).card
     r.Perm ((univ.filter (fun y => 2 ≤ load y)).toList.map load)) ∧
    (∀ k ∈ r, k = 2 ∨ k = 3 ∨ k = 4) ∧
    16 * r.count 4 ≤ n + 15 ∧ 3 * (3 * r.count 3 + 4 * r.count 4) ≤ n + 8 ∧
    3 * r.count 2 + 5 * r.count 3 + 7 * r.count 4 ≤ n + 1)
    (S : Finset (Cell n)) (size : S.card=n)
    (paired : ∀p∈S,∃q∈S,q.2=p.2∧q≠p)
    (blocked : ¬(∃ v:Shifts n,
    let R:=fun y:Fin n => univ.filter (fun i:Fin n => (y-v i,i)∈S)
    let I:=univ.filter fun y => 2≤(R y).card
    let L:=I.filter fun y => 3≤(R y).card
    (∑i∈I,if (R i).card≤4 then 2*(R i).card-1 else 2*(R i).card)≤n+1∧
    3*(∑i∈L,(R i).card)≤n+8∧
    ∃ h:Shifts n,∀ i∈L,∀ j∈L,i≠j→
    ∀ x∈R i,∀ y∈R j,x+h i≠y+h j)) : False := by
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
  obtain ⟨v,r,order,types,four,three,room⟩ := vertical A mass two
  let R := fun y : Fin n => univ.filter (fun i : Fin n => (y-v i,i)∈S)
  let I := univ.filter fun y => 2≤(R y).card
  let t := fun y : Fin n => (univ.filter (fun i => y - v i ∈ A i)).card
  change r.Perm ((univ.filter (fun y => 2 ≤ t y)).toList.map t) at order
  have eq : t = fun y => (R y).card := by
    funext y
    have sets : (univ.filter (fun i => y-v i ∈ A i)) = R y := by
      ext i
      simp [A,R]
    exact congrArg Finset.card sets
  rw [eq] at order
  exact blocked ⟨v,fromCounts R I r order types four three room⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro later a b c n inst upper lower composite
  by_cases big : 105 < n
  · exact later n upper big composite
  intro S size paired score one all counts D heavy many initial large blocked
  have mid : n = 102 ∨ n = 104 ∨ n = 105 := by
    have odd1 : n ≠ 101 := by rintro rfl; exact composite (by decide)
    have odd2 : n ≠ 103 := by rintro rfl; exact composite (by decide)
    omega
  exfalso
  rcases mid with rfl|rfl|rfl
  · exact step a S size paired blocked
  · exact step b S size paired blocked
  · exact step c S size paired blocked

end OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
