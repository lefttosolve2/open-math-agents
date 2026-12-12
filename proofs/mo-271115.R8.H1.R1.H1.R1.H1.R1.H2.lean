import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1
import Mathlib

/-! One-shuffle transversals for sides 42 and 44. Credit: @Katsurado -/
namespace ToroidalPairPlacementBase
open Finset
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]

/-- Greedy translation when the previously placed, larger shapes forbid fewer than all offsets. -/
theorem ordered_pack {I : Type*} [DecidableEq I] (R : I → Finset K) (s₀ : Finset I)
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

theorem overlap (A B : Finset K) :
    ∃ x : K, Fintype.card K * (A ∩ B.image (fun b => b+x)).card ≤ A.card*B.card := by
  classical
  let pairs := fun x => (A ×ˢ B).filter (fun p => p.1-p.2=x)
  have sum : (∑ x : K, (pairs x).card) = A.card*B.card := by
    simpa [pairs] using sum_card_fiberwise_eq_card_filter (A ×ˢ B) (univ : Finset K)
      (fun p => p.1-p.2)
  obtain ⟨x,hx⟩ : ∃ x, Fintype.card K * (pairs x).card ≤ A.card*B.card := by
    by_contra! no
    have gt := sum_lt_sum_of_nonempty (univ_nonempty (α:=K)) (fun x _ => no x)
    rw [sum_const,card_univ,nsmul_eq_mul,← Finset.mul_sum,sum] at gt
    simp at gt
  refine ⟨x, (Nat.mul_le_mul_left _ ?_).trans hx⟩
  apply card_le_card_of_injOn (fun y => (y,y-x))
  · intro y hy
    obtain ⟨ha, hb⟩ := mem_inter.mp hy
    obtain ⟨b,hb,eq⟩ := mem_image.mp hb
    subst y
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,by simpa using hb⟩,by simp⟩
  · exact fun _ _ _ _ eq => congrArg Prod.fst eq

end ToroidalPairPlacementBase

namespace ToroidalSmallColumns
open Finset
variable {K : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K]

def doubles (l : K → ℕ) := univ.filter (fun y => l y=2)
private def emptyRows (l : K → ℕ) := univ.filter (fun y => l y=0)

omit [AddCommGroup K] [DecidableEq K] in
private theorem counts (l : K → ℕ) (cap : ∀ y, l y≤2) :
    (∑ y, l y) + (emptyRows l).card = Fintype.card K + (doubles l).card := by
  classical
  simp only [emptyRows,doubles,card_filter]
  rw [←sum_add_distrib,←card_univ,card_eq_sum_ones,←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  have := cap y
  split <;> split <;> omega

omit [Fintype K] [DecidableEq K] in
private theorem source (E B : Finset K) (lt : B.card<E.card) (d : K) :
    ∃ x ∈ E, x+d∉B := by
  obtain ⟨y,mem,free⟩ := exists_mem_notMem_of_card_lt_card
    (show B.card < (E.map (Equiv.addRight d).toEmbedding).card by simpa)
  obtain ⟨x,hx,rfl⟩ := mem_map.mp mem
  exact ⟨x,hx,free⟩

private theorem choose_add (l : K → ℕ) (A : Finset K) (sm : A.card≤2)
    (cap : ∀ y, l y≤2) (room : (∑ y, l y)+A.card ≤ Fintype.card K)
    :
    ∃ v : K, let next (y : K) := l y + if y-v∈A then 1 else 0
      (∀ y, next y≤2) ∧ ((doubles next).card≤(doubles l).card ∨
        (A.card=2 ∧ (doubles next).card≤(doubles l).card+1 ∧
         Fintype.card K + 2*(doubles l).card ≤ 2*(∑ y,l y))) := by
  classical
  have eq := counts l cap
  by_cases zero : A.card=0
  · rw [card_eq_zero.mp zero]
    exact ⟨0,by simpa using cap⟩
  obtain ⟨a,b,sh⟩ : ∃ a b, A={a,b} := by
    by_cases one : A.card=1
    · obtain ⟨a,ha⟩ := card_eq_one.mp one
      exact ⟨a,a,by simpa using ha⟩
    · obtain ⟨a,b,_,hab⟩ := card_eq_two.mp (by omega : A.card=2)
      exact ⟨a,b,hab⟩
  let d := b-a
  have more : (doubles l).card < (emptyRows l).card := by omega
  obtain ⟨x,hx,hz,limit⟩ : ∃ x, l x=0 ∧ l (x+d)≤1 ∧
      (l (x+d)=0 ∨ (A.card=2 ∧ Fintype.card K + 2*(doubles l).card ≤ 2*(∑ y,l y))) := by
    by_cases same : a=b
    · obtain ⟨x,he,_⟩ := source _ _ more d
      have h0 := (mem_filter.mp he).2
      exact ⟨x,h0,by simp [d,same,h0],Or.inl (by simp [d,same,h0])⟩
    by_cases early : Fintype.card K < 2*(emptyRows l).card
    · have lt : (emptyRows l)ᶜ.card < (emptyRows l).card := by rw [card_compl]; omega
      obtain ⟨x,he,h⟩ := source _ _ lt d
      have h0 := (mem_filter.mp (not_not.mp (fun hn => h (mem_compl.mpr hn)))).2
      exact ⟨x,(mem_filter.mp he).2,by omega,Or.inl h0⟩
    · obtain ⟨x,he,h⟩ := source _ _ more d
      have hz' : l (x+d) ≠ 2 := fun eq => h (mem_filter.mpr ⟨mem_univ _,eq⟩)
      have := cap (x+d)
      exact ⟨x,(mem_filter.mp he).2,by omega, Or.inr ⟨by simp [sh,same],by omega⟩⟩
  let v := x-a
  let next (y : K) := l y + if y-v∈A then 1 else 0
  have hit (y : K) (hy : y-v∈A) : y=x ∨ y=x+d := by
    rw [sh,mem_insert,mem_singleton] at hy
    rcases hy with h|h
    · left; calc y = a+v := sub_eq_iff_eq_add.mp h
                 _ = x := by dsimp [v]; abel
    · right; calc y = b+v := sub_eq_iff_eq_add.mp h
                  _ = x+d := by dsimp [v,d]; abel
  have bound (y) : next y≤2 := by
    dsimp [next]
    split
    · rename_i hy
      rcases hit y hy with h|h <;> subst y <;> omega
    · simpa using cap y
  have old {y} (hy : y∈doubles next) : y∈doubles l ∨ (y=x+d ∧ l (x+d)=1) := by
    have val := (mem_filter.mp hy).2
    change l y + (if y-v∈A then 1 else 0)=2 at val
    split at val
    · rename_i moved
      rcases hit y moved with rfl|rfl
      · omega
      · exact Or.inr ⟨rfl,by omega⟩
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,by omega⟩)
  refine ⟨v,bound,?_⟩
  change (doubles next).card≤(doubles l).card ∨
    (A.card=2 ∧ (doubles next).card≤(doubles l).card+1 ∧ _)
  rcases limit with no|⟨two,late⟩
  · have sub : doubles next ⊆ doubles l := fun _ hy => (old hy).resolve_right (by omega)
    exact Or.inl (card_le_card sub)
  · have sub : doubles next ⊆ insert (x+d) (doubles l) := by
      intro y hy; rcases old hy with h|⟨rfl,_⟩
      · exact mem_insert_of_mem h
      · exact mem_insert_self _ _
    exact Or.inr ⟨two,(card_le_card sub).trans (card_insert_le _ _),late⟩


variable {I : Type*} [DecidableEq I]

/-- Starting row coordinates of a column, translated by its chosen offset. -/
def row (R : I → Finset K) (s : Finset I) (v : I → K) (y : K) :=
  s.filter (fun i => y-v i∈R i)

omit [DecidableEq I] in
theorem row_sum (R : I → Finset K) (s : Finset I) (v : I → K) :
    (∑ y, (row R s v y).card) = ∑ i∈s, (R i).card := by
  classical
  simp only [row,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  change (∑ y : K, (fun z => if z∈R i then 1 else 0) ((Equiv.subRight (v i)) y)) = _
  rw [(Equiv.subRight (v i)).sum_comp (fun z => if z∈R i then (1:ℕ) else 0)]
  simp

theorem vertical_extension (R : I → Finset K) (s t : Finset I) (disj : Disjoint s t)
    (small : ∀ i∈t, (R i).card≤2)
    (room : ∑ i∈s∪t, (R i).card ≤ Fintype.card K)
    (v₀ : I → K) (start : ∀ y, (row R s v₀ y).card≤2) :
    let B := (doubles (fun y => (row R s v₀ y).card)).card
    let M := ∑ i∈s, (R i).card
    ∃ v : I → K, (∀ i∈s,v i=v₀ i) ∧ (∀ y, (row R (s∪t) v y).card≤2) ∧
      let b := (doubles (fun y => (row R (s∪t) v y).card)).card
      (b≤B ∨ 4*b+Fintype.card K ≤ 2*(∑ i∈s∪t, (R i).card)+2*B) ∧
      2*b+M ≤ 2*B+(∑ i∈s∪t, (R i).card) := by
  classical
  let B := (doubles (fun y => (row R s v₀ y).card)).card
  let M := ∑ i∈s, (R i).card
  have run : ∀ u ⊆ t, ∃ v : I → K, (∀ i∈s,v i=v₀ i) ∧ (∀ y, (row R (s∪u) v y).card≤2) ∧
      let b := (doubles (fun y => (row R (s∪u) v y).card)).card
      (b≤B ∨ 4*b+Fintype.card K ≤ 2*(∑ i∈s∪u, (R i).card)+2*B) ∧
      2*b+M ≤ 2*B+(∑ i∈s∪u, (R i).card) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨v₀,by simp,by simpa using start,?_⟩
      simp [B,M]
    | @insert i u fresh ih =>
      intro incl
      have inc := insert_subset_iff.mp incl
      have hout : i∉s∪u := by
        simp only [mem_union,not_or]; exact ⟨fun h => disjoint_left.mp disj h inc.1,fresh⟩
      obtain ⟨v,agree,cap,inv,delta⟩ := ih inc.2
      let l := fun y => (row R (s∪u) v y).card
      have suml : (∑ y, l y)=∑ j∈s∪u, (R j).card := row_sum _ _ _
      have key : s∪insert i u = insert i (s∪u) := by ext; simp
      have cardSum : (∑ j∈s∪insert i u, (R j).card)=(∑ j∈s∪u, (R j).card)+(R i).card := by
        rw [key,sum_insert hout,Nat.add_comm]
      have room' := (sum_le_sum_of_subset_of_nonneg (union_subset_union_right incl) (by intros; omega)).trans room
      rw [cardSum] at room'
      obtain ⟨z,good,next⟩ := choose_add l (R i) (small i inc.1) cap
        (by rwa [suml])
      let w := Function.update v i z
      have hrow (y : K) : (row R (s∪insert i u) w y).card =
          l y + (if y-z∈R i then 1 else 0) := by
        have old : (s∪u).filter (fun j => y-w j∈R j) = row R (s∪u) v y := by
          apply filter_congr
          intro j hj
          have ne : j≠i := fun e => hout (e ▸ hj)
          simp [w,Function.update_of_ne ne]
        change ((s∪insert i u).filter (fun j => y-w j∈R j)).card = _
        rw [key,filter_insert,old]
        by_cases hy : y-z∈R i
        · have ni : i∉row R (s∪u) v y := fun h => hout (mem_filter.mp h).1
          change (if y-w i∈R i then insert i (row R (s∪u) v y) else row R (s∪u) v y).card=_
          simp [w,hy,ni,l]
        · simp [w,hy,l]
      refine ⟨w,fun j hj => by
        have ne : j≠i := fun e => hout (mem_union_left _ (e ▸ hj))
        simpa [w,Function.update_of_ne ne] using agree j hj,
        fun y => by rw [hrow]; exact good y,?_⟩
      simp only [hrow,cardSum]
      simp only [suml] at next
      change ((doubles l).card≤B ∨ 4*(doubles l).card+_≤_) at inv
      change 2*(doubles l).card+M≤_ at delta
      omega
  exact run t (by rfl)

private theorem extend (R : I → Finset K) (s t : Finset I) (disj : Disjoint s t)
    (small : ∀ i∈t, (R i).card≤2)
    (room : ∑ i∈s∪t, (R i).card ≤ Fintype.card K)
    (v₀ : I → K) (start : ∀ y, (row R s v₀ y).card≤1) :
    ∃ v : I → K, (∀ y, (row R (s∪t) v y).card≤2) ∧
      4*(doubles (fun y => (row R (s∪t) v y).card)).card ≤ Fintype.card K := by
  have no : doubles (fun y => (row R s v₀ y).card) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    have one := start y
    have err : (row R s v₀ y).card=2 := (mem_filter.mp hy).2
    omega
  obtain ⟨v,_,cap,h,_⟩ := vertical_extension R s t disj small room v₀
    (fun y => (start y).trans (by decide))
  rw [no,card_empty] at h
  exact ⟨v,cap,by omega⟩

private theorem pack_rows (R : K → Finset K) (cap : ∀ y, (R y).card≤2)
    (small : 4*(doubles (fun y => (R y).card)).card ≤ Fintype.card K)
    (mass : (∑ y, (R y).card) ≤ Fintype.card K) :
    ∃ h : K → K, ∀ i ∈ univ, ∀ j ∈ univ, i≠j →
      ∀ a∈R i, ∀ b∈R j, a+h i ≠ b+h j := by
  classical
  apply ToroidalPairPlacementBase.ordered_pack
  intro s hs i hi low
  have m := (sum_le_sum_of_subset_of_nonneg hs (by intros; omega)).trans mass
  have eq := s.sum_erase_add (fun j => (R j).card) hi
  have ci := cap i
  rcases (show (R i).card=0 ∨ (R i).card=1 ∨ (R i).card=2 by omega) with zero|one|two
  · simp [zero,Fintype.card_pos]
  · simp only [one,one_mul]; omega
  · have exactTwo (j) (hj : j∈s) : (R j).card=2 := by
      have := low j hj
      have := cap j
      omega
    have sub : s ⊆ doubles (fun y => (R y).card) :=
      fun j hj => mem_filter.mpr ⟨mem_univ _,exactTwo j hj⟩
    have count := card_le_card sub
    have eq4 : (∑ j∈s.erase i, (R i).card*(R j).card) = (s.erase i).card*4 := by
      calc
        _ = ∑ _j∈s.erase i, 4 := sum_congr rfl (fun j hj => by rw [two,exactTwo j (mem_of_mem_erase hj)])
        _ = _ := by simp
    have smaller := card_erase_lt_of_mem hi
    rw [eq4]; omega

/-- A vertical and a horizontal rotation suffice when all columns outside a
vertically disjoint family contain at most two marks. Coordinates are (row,column). -/
theorem families (R : K → Finset K) (large : Finset K)
    (light : ∀ i∉large, (R i).card≤2) (mass : (∑ i, (R i).card) ≤ Fintype.card K)
    (v₀ : K → K) (start : ∀ y, (row R large v₀ y).card≤1) :
    ∃ v h : K → K, ∀ a i b j : K, a∈R i → b∈R j →
      i+h (a+v i) = j+h (b+v j) → (a,i)=(b,j) := by
  classical
  have union : large∪largeᶜ = univ := sup_compl_eq_top
  obtain ⟨v,cap,small⟩ := extend R large largeᶜ disjoint_compl_right
    (fun i hi => light i (mem_compl.mp hi)) (by simpa only [union]) v₀ start
  rw [union] at cap small
  obtain ⟨h,separate⟩ := pack_rows (row R univ v) cap small (by rwa [row_sum])
  refine ⟨v,h,?_⟩
  intro a i b j ha hb eq
  have mem (r c : K) (hr : r∈R c) : c∈row R univ v (r+v c) := by simpa [row] using hr
  have same : a+v i=b+v j := by
    by_contra diff
    exact separate _ (mem_univ _) _ (mem_univ _) diff i (mem a i ha) j (mem b j hb) eq
  rw [same] at eq
  have ij := add_right_cancel eq
  subst j
  exact Prod.ext (add_right_cancel same) rfl

end ToroidalSmallColumns

namespace ToroidalSmallColumns
open Finset
variable {n : ℕ} [NeZero n]

/-- Original row indices of the marks in column i. -/
def column (S : Finset (Fin n × Fin n)) (i : Fin n) :=
  univ.filter (fun a => (a,i)∈S)

omit [NeZero n] in
theorem column_sum (S : Finset (Fin n × Fin n)) :
    (∑ i, (column S i).card) = S.card := by
  classical
  simp only [column,card_filter]
  rw [sum_comm,← Fintype.sum_prod_type (fun p : Fin n × Fin n => if p∈S then (1:ℕ) else 0)]
  simp

theorem board (S : Finset (Fin n × Fin n)) (size : S.card=n) (large : Finset (Fin n))
    (light : ∀ i∉large, (column S i).card≤2)
    (v₀ : Fin n → Fin n) (start : ∀ y, (row (column S) large v₀ y).card≤1) :
    ∃ v h : Fin n → Fin n, ∀ j : Fin n, ∃! p : Fin n × Fin n,
      p∈S ∧ p.2 + h (p.1 + v p.2) = j := by
  classical
  obtain ⟨v,h,place⟩ := families (column S) large light
    (by simp [column_sum,size]) v₀ start
  let target (p : S) := p.val.2+h (p.val.1+v p.val.2)
  have inj : Function.Injective target := by
    rintro ⟨⟨a,i⟩,ha⟩ ⟨⟨b,j⟩,hb⟩ eq
    exact Subtype.ext (place a i b j (by simpa [column] using ha) (by simpa [column] using hb) eq)
  have surj := (Fintype.bijective_iff_injective_and_card target).mpr
    ⟨inj,by simpa using size⟩
  refine ⟨v,h,fun j => ?_⟩
  obtain ⟨p,hp⟩ := surj.surjective j
  exact ⟨p,⟨p.property,hp⟩,fun q hq => congrArg Subtype.val
    (inj (a₁:=(⟨q,hq.1⟩:S)) (a₂:=p) (hq.2.trans hp.symm))⟩

/-- The exceptional column may contain arbitrarily many marks. -/
theorem one_large (S : Finset (Fin n × Fin n)) (size : S.card=n) (c : Fin n)
    (light : ∀ i, i≠c → (column S i).card≤2) :
    ∃ v h : Fin n → Fin n, ∀ j : Fin n, ∃! p : Fin n × Fin n,
      p∈S ∧ p.2 + h (p.1 + v p.2) = j := by
  apply board S size {c} (by simpa using light) 0
  intro y
  exact (card_le_card (filter_subset _ _)).trans (by simp)

end ToroidalSmallColumns

namespace ToroidalReservedPairs
open Finset
variable {K : Type*} [Fintype K] [DecidableEq K] [AddCommGroup K]

def shift (A : Finset K) (z : K) := A.map (Equiv.addRight z).toEmbedding
def edge (d z : K) : Finset K := {z,z+d}

omit [Fintype K] in
private theorem shape (a b x : K) : shift {a,b} (x-a) = edge (b-a) x := by
  have h1 : a + (x-a) = x := by abel
  have h2 : b + (x-a) = x+(b-a) := by abel
  simp [shift,edge,h1,h2]

theorem reserve (d : K) (m : ℕ) (bound : 3*m ≤ Fintype.card K) :
    ∃ Z : Finset K, Z.card=m ∧ ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge d z) (edge d w) := by
  classical
  induction m with
  | zero => exact ⟨∅,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨Z,cz,sep⟩ := ih (by omega)
    let bad := Z.biUnion (fun z => {z,z+d,z-d})
    have bc : bad.card ≤ 3*m := by
      calc
        _ ≤ ∑ z∈Z, ({z,z+d,z-d} : Finset K).card := card_biUnion_le
        _ ≤ ∑ _∈Z, 3 := sum_le_sum (fun z _ => by
          have := card_insert_le z ({z+d,z-d}:Finset K)
          have := card_insert_le (z+d) ({z-d}:Finset K)
          simp only [card_singleton] at *; omega)
        _ = _ := by simp [cz,Nat.mul_comm]
    obtain ⟨x,_,free⟩ := exists_mem_notMem_of_card_lt_card
      (show bad.card < (univ : Finset K).card by rw [card_univ]; omega)
    have clean (z) (hz : z∈Z) : x≠z ∧ x≠z+d ∧ x≠z-d := by
      have h : x∉({z,z+d,z-d} : Finset K) := fun h => free (mem_biUnion.mpr ⟨z,hz,h⟩)
      simpa using h
    have dis (z) (hz : z∈Z) : Disjoint (edge d x) (edge d z) := by
      apply disjoint_left.mpr
      intro y hy h
      have ex := clean z hz
      simp only [edge,mem_insert,mem_singleton] at hy h
      rcases hy with rfl|rfl <;> rcases h with h|h
      · exact ex.1 h
      · exact ex.2.1 h
      · exact ex.2.2 (eq_sub_of_add_eq h)
      · exact ex.1 (add_right_cancel h)
    refine ⟨insert x Z,by rw [card_insert_of_notMem (fun hx => (clean x hx).1 rfl),cz],?_⟩
    intro a ha b hb ne
    rcases mem_insert.mp ha with ha'|ha'
    · subst a
      exact dis _ ((mem_insert.mp hb).resolve_left (Ne.symm ne))
    · rcases mem_insert.mp hb with hb'|hb'
      · subst b; exact (dis _ ha').symm
      · exact sep _ ha' _ hb' ne

private theorem safe_pair (F Z : Finset K) (d a b : K)
    (sep : ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge d z) (edge d w))
    (present : Z.Nonempty) (space : 2*F.card+2*Z.card < Fintype.card K) :
    ∃ x : K, ∃ z ∈ Z, Disjoint (edge (b-a) x) F ∧
      ∀ w∈Z.erase z, Disjoint (edge d w) (edge (b-a) x) := by
  classical
  let used := Z.biUnion (edge d)
  let free := (F∪used)ᶜ
  have uc : used.card ≤ 2*Z.card := by
    calc
      _ ≤ ∑ z∈Z, (edge d z).card := card_biUnion_le
      _ ≤ ∑ _∈Z, 2 := sum_le_sum (fun z _ => by simpa [edge] using card_insert_le z ({z+d}:Finset K))
      _ = _ := by simp [Nat.mul_comm]
  have fc : F.card<free.card := by
    have := card_union_le F used
    dsimp [free]; rw [card_compl]; omega
  have moved : F.card < (free.map (Equiv.addRight (b-a)).toEmbedding).card := by simpa
  obtain ⟨y,hy,yf⟩ := exists_mem_notMem_of_card_lt_card moved
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  have xclear : x∉F ∧ x∉used := by simpa [free] using hx
  have ok : Disjoint (edge (b-a) x) F := by
    apply disjoint_left.mpr
    intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact xclear.1
    · exact mem_singleton.mp h ▸ yf
  have rem (z) (w) (hw : w∈Z.erase z) (skip : x+(b-a)∉edge d w) :
      Disjoint (edge d w) (edge (b-a) x) := by
    apply disjoint_left.mpr; intro p hp h
    rcases mem_insert.mp h with rfl|h
    · exact xclear.2 (mem_biUnion.mpr ⟨w,(mem_erase.mp hw).2,hp⟩)
    · exact skip (mem_singleton.mp h ▸ hp)
  by_cases hit : ∃ z∈Z, x+(b-a)∈edge d z
  · obtain ⟨z,hz,h⟩ := hit
    exact ⟨x,z,hz,ok,fun w hw => rem _ _ hw (fun clash =>
      disjoint_left.mp (sep w (mem_erase.mp hw).2 z hz (mem_erase.mp hw).1) clash h)⟩
  · obtain ⟨z,hz⟩ := present
    exact ⟨x,z,hz,ok,fun w hw => rem _ _ hw (fun clash => hit ⟨w,(mem_erase.mp hw).2,clash⟩)⟩



theorem replace_pairs (R : K → Finset K) (a b : K) (old todo : Finset K)
    (split : Disjoint old todo) (same : ∀ i∈old, R i={a,b})
    (pairs : ∀ i∈todo, (R i).card=2)
    (F Z : Finset K) (count : Z.card=old.card+todo.card)
    (separated : ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge (b-a) z) (edge (b-a) w))
    (avoid : ∀ z∈Z, Disjoint (edge (b-a) z) F)
    (space : 2*F.card+2*Z.card+2*todo.card ≤ Fintype.card K) :
    ∃ h : K → K, (∀ i∈old∪todo, Disjoint (shift (R i) (h i)) F) ∧
      ∀ i∈old∪todo, ∀ j∈old∪todo, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  induction todo using Finset.induction_on generalizing F Z with
  | empty =>
    simp only [union_empty,card_empty,Nat.add_zero] at *
    let e : old ≃ Z := Finset.equivOfCardEq count.symm
    let h (i : K) := if hi : i∈old then (e ⟨i,hi⟩).val-a else 0
    have sh (i) (hi : i∈old) : shift (R i) (h i)=edge (b-a) (e ⟨i,hi⟩) := by
      rw [same i hi]; simpa [h,hi] using shape a b (e ⟨i,hi⟩)
    refine ⟨h,fun i hi => ?_,fun i hi j hj ne => ?_⟩
    · rw [sh _ hi]; exact avoid _ (e ⟨i,hi⟩).property
    · rw [sh _ hi,sh _ hj]
      exact separated _ (e ⟨i,hi⟩).property _ (e ⟨j,hj⟩).property (fun h =>
        ne (congrArg Subtype.val (e.injective (Subtype.ext h))))
  | @insert i t fresh ih =>
    have nold : i∉old := fun hi => disjoint_left.mp split hi (mem_insert_self _ _)
    have notin : i∉old∪t := by simp [nold,fresh]
    have ct := card_insert_of_notMem fresh
    rw [ct] at count space
    obtain ⟨u,w,_,shape_i⟩ := card_eq_two.mp (pairs i (mem_insert_self _ _))
    have positive : Z.Nonempty := card_pos.mp (by omega)
    obtain ⟨x,z,hz,allowed,cover⟩ := safe_pair F Z (b-a) u w separated positive (by omega)
    let P := edge (w-u) x
    have pc : P.card≤2 := by simpa [P,edge] using card_insert_le x ({x+(w-u)}:Finset K)
    have remain : Disjoint old t := split.mono_right (subset_insert _ _)
    obtain ⟨v,hv,hsep⟩ := ih remain (fun j hj => pairs _ (mem_insert_of_mem hj))
      (F∪P) (Z.erase z) (by rw [card_erase_of_mem hz];omega)
      (fun z h w k ne => separated z (mem_of_mem_erase h) w (mem_of_mem_erase k) ne)
      (fun w hw => disjoint_union_right.mpr ⟨avoid w (mem_of_mem_erase hw), cover w hw⟩)
      (by have := card_union_le F P; rw [card_erase_of_mem hz]; omega)
    let h := Function.update v i (x-u)
    have thisShape : shift (R i) (h i) = P := by simpa [h,shape_i,P] using shape u w x
    have rest (j) (hj : j∈old∪t) : h j=v j :=
      Function.update_of_ne (fun (e : j=i) => notin (e ▸ hj)) _ _
    have eq : old∪insert i t = insert i (old∪t) := by ext; simp
    rw [eq]
    refine ⟨h,fun j hj => ?_,fun j hj l hl ne => ?_⟩
    · rcases mem_insert.mp hj with rfl|hr
      · rw [thisShape]; exact allowed
      · rw [rest _ hr]; exact (disjoint_union_right.mp (hv _ hr)).1
    · rcases mem_insert.mp hj with j'|j'
      · subst j
        have hl' := (mem_insert.mp hl).resolve_left (Ne.symm ne)
        rw [thisShape,rest _ hl']; exact (disjoint_union_right.mp (hv _ hl')).2.symm
      · rcases mem_insert.mp hl with l'|l'
        · subst l; rw [thisShape,rest _ j']; exact (disjoint_union_right.mp (hv _ j')).2
        · rw [rest _ j',rest _ l']; exact hsep _ j' _ l' ne

/-- Pack repeated copies of one pair together with pairs of arbitrary differences. -/
theorem mixed_pairs (R : K → Finset K) (a b : K) (old todo : Finset K)
    (split : Disjoint old todo) (same : ∀ i∈old, R i={a,b})
    (pairs : ∀ i∈todo, (R i).card=2)
    (length : 3*(old.card+todo.card)≤Fintype.card K)
    (space : 2*old.card+4*todo.card≤Fintype.card K) :
    ∃ h : K → K, ∀ i∈old∪todo, ∀ j∈old∪todo, i≠j →
      Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  obtain ⟨Z,cz,sep⟩ := reserve (b-a) _ length
  obtain ⟨h,_,works⟩ := replace_pairs R a b old todo split same pairs ∅ Z cz sep
    (by simp) (by simp only [card_empty,cz]; omega)
  exact ⟨h,works⟩

end ToroidalReservedPairs

namespace ToroidalThreeHorizontal
open Finset
variable {K : Type*} [Fintype K] [DecidableEq K] [AddCommGroup K]

def shift (A : Finset K) (z : K) := A.map (Equiv.addRight z).toEmbedding
private def edge (d z : K) : Finset K := {z,z+d}

omit [Fintype K] in
private theorem shape (a b x : K) : shift {a,b} (x-a) = edge (b-a) x := by
  have h1 : a + (x-a) = x := by abel
  have h2 : b + (x-a) = x+(b-a) := by abel
  simp [shift,edge,h1,h2]

private theorem safe_pair (F Z : Finset K) (d a b : K)
    (sep : ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge d z) (edge d w))
    (present : Z.Nonempty) (space : 2*F.card+2*Z.card < Fintype.card K) :
    ∃ x : K, ∃ z ∈ Z, Disjoint (edge (b-a) x) F ∧
      ∀ w∈Z.erase z, Disjoint (edge d w) (edge (b-a) x) := by
  classical
  let used := Z.biUnion (edge d)
  let free := (F∪used)ᶜ
  have uc : used.card ≤ 2*Z.card := by
    calc
      _ ≤ ∑ z∈Z, (edge d z).card := card_biUnion_le
      _ ≤ ∑ _∈Z, 2 := sum_le_sum (fun z _ => by simpa [edge] using card_insert_le z ({z+d}:Finset K))
      _ = _ := by simp [Nat.mul_comm]
  have fc : F.card<free.card := by
    have := card_union_le F used
    dsimp [free]; rw [card_compl]; omega
  have moved : F.card < (free.map (Equiv.addRight (b-a)).toEmbedding).card := by simpa
  obtain ⟨y,hy,yf⟩ := exists_mem_notMem_of_card_lt_card moved
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
  have xclear : x∉F ∧ x∉used := by simpa [free] using hx
  have ok : Disjoint (edge (b-a) x) F := by
    apply disjoint_left.mpr
    intro p hp
    rcases mem_insert.mp hp with rfl|h
    · exact xclear.1
    · exact mem_singleton.mp h ▸ yf
  have rem (z) (w) (hw : w∈Z.erase z) (skip : x+(b-a)∉edge d w) :
      Disjoint (edge d w) (edge (b-a) x) := by
    apply disjoint_left.mpr; intro p hp h
    rcases mem_insert.mp h with rfl|h
    · exact xclear.2 (mem_biUnion.mpr ⟨w,(mem_erase.mp hw).2,hp⟩)
    · exact skip (mem_singleton.mp h ▸ hp)
  by_cases hit : ∃ z∈Z, x+(b-a)∈edge d z
  · obtain ⟨z,hz,h⟩ := hit
    exact ⟨x,z,hz,ok,fun w hw => rem _ _ hw (fun clash =>
      disjoint_left.mp (sep w (mem_erase.mp hw).2 z hz (mem_erase.mp hw).1) clash h)⟩
  · obtain ⟨z,hz⟩ := present
    exact ⟨x,z,hz,ok,fun w hw => rem _ _ hw (fun clash => hit ⟨w,(mem_erase.mp hw).2,clash⟩)⟩



private theorem replace_pairs (R : K → Finset K) (a b : K) (old todo : Finset K)
    (split : Disjoint old todo) (same : ∀ i∈old, R i={a,b})
    (pairs : ∀ i∈todo, (R i).card=2)
    (F Z : Finset K) (count : Z.card=old.card+todo.card)
    (separated : ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (edge (b-a) z) (edge (b-a) w))
    (avoid : ∀ z∈Z, Disjoint (edge (b-a) z) F)
    (space : 2*F.card+2*Z.card+2*todo.card < Fintype.card K + 2) :
    ∃ h : K → K, (∀ i∈old∪todo, Disjoint (shift (R i) (h i)) F) ∧
      ∀ i∈old∪todo, ∀ j∈old∪todo, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  induction todo using Finset.induction_on generalizing F Z with
  | empty =>
    simp only [union_empty,card_empty,Nat.add_zero] at *
    let e : old ≃ Z := Finset.equivOfCardEq count.symm
    let h (i : K) := if hi : i∈old then (e ⟨i,hi⟩).val-a else 0
    have sh (i) (hi : i∈old) : shift (R i) (h i)=edge (b-a) (e ⟨i,hi⟩) := by
      rw [same i hi]; simpa [h,hi] using shape a b (e ⟨i,hi⟩)
    refine ⟨h,fun i hi => ?_,fun i hi j hj ne => ?_⟩
    · rw [sh _ hi]; exact avoid _ (e ⟨i,hi⟩).property
    · rw [sh _ hi,sh _ hj]
      exact separated _ (e ⟨i,hi⟩).property _ (e ⟨j,hj⟩).property (fun h =>
        ne (congrArg Subtype.val (e.injective (Subtype.ext h))))
  | @insert i t fresh ih =>
    have nold : i∉old := fun hi => disjoint_left.mp split hi (mem_insert_self _ _)
    have notin : i∉old∪t := by simp [nold,fresh]
    have ct := card_insert_of_notMem fresh
    rw [ct] at count space
    obtain ⟨u,w,_,shape_i⟩ := card_eq_two.mp (pairs i (mem_insert_self _ _))
    have positive : Z.Nonempty := card_pos.mp (by omega)
    obtain ⟨x,z,hz,allowed,cover⟩ := safe_pair F Z (b-a) u w separated positive (by omega)
    let P := edge (w-u) x
    have pc : P.card≤2 := by simpa [P,edge] using card_insert_le x ({x+(w-u)}:Finset K)
    have remain : Disjoint old t := split.mono_right (subset_insert _ _)
    obtain ⟨v,hv,hsep⟩ := ih remain (fun j hj => pairs _ (mem_insert_of_mem hj))
      (F∪P) (Z.erase z) (by rw [card_erase_of_mem hz];omega)
      (fun z h w k ne => separated z (mem_of_mem_erase h) w (mem_of_mem_erase k) ne)
      (fun w hw => disjoint_union_right.mpr ⟨avoid w (mem_of_mem_erase hw), cover w hw⟩)
      (by have := card_union_le F P; rw [card_erase_of_mem hz]; omega)
    let h := Function.update v i (x-u)
    have thisShape : shift (R i) (h i) = P := by simpa [h,shape_i,P] using shape u w x
    have rest (j) (hj : j∈old∪t) : h j=v j :=
      Function.update_of_ne (fun (e : j=i) => notin (e ▸ hj)) _ _
    have eq : old∪insert i t = insert i (old∪t) := by ext; simp
    rw [eq]
    refine ⟨h,fun j hj => ?_,fun j hj l hl ne => ?_⟩
    · rcases mem_insert.mp hj with rfl|hr
      · rw [thisShape]; exact allowed
      · rw [rest _ hr]; exact (disjoint_union_right.mp (hv _ hr)).1
    · rcases mem_insert.mp hj with j'|j'
      · subst j
        have hl' := (mem_insert.mp hl).resolve_left (Ne.symm ne)
        rw [thisShape,rest _ hl']; exact (disjoint_union_right.mp (hv _ hl')).2.symm
      · rcases mem_insert.mp hl with l'|l'
        · subst l; rw [thisShape,rest _ j']; exact (disjoint_union_right.mp (hv _ j')).2
        · rw [rest _ j',rest _ l']; exact hsep _ j' _ l' ne

theorem finish (T : K → Finset K) (s : Finset K) (light : ∀ i∉s, (T i).card≤1)
    (mass : (∑ y, (T y).card)≤Fintype.card K)
    (h₀ : K → K) (ok : ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (T i) (h₀ i)) (shift (T j) (h₀ j))) :
    ∃ h : K → K, ∀ i j : K, i≠j → Disjoint (shift (T i) (h i)) (shift (T j) (h j)) := by
  classical
  have run (u : Finset K) (dis : Disjoint u s) : ∃ h : K → K, ∀ i∈s∪u, ∀ j∈s∪u, i≠j →
      Disjoint (shift (T i) (h i)) (shift (T j) (h j)) := by
    induction u using Finset.induction_on with
    | empty => exact ⟨h₀,by simpa using ok⟩
    | @insert i u fresh ih =>
      obtain ⟨v,hv⟩ := ih (dis.mono_left (subset_insert _ _))
      have hs : i∉s := disjoint_left.mp dis (mem_insert_self _ _)
      have ni : i∉s∪u := by simp [hs,fresh]
      let used := (s∪u).biUnion (fun j => shift (T j) (v j))
      obtain ⟨z,hz⟩ : ∃ z : K, Disjoint (shift (T i) z) used := by
        by_cases zero : (T i).card=0
        · exact ⟨0,by simp [card_eq_zero.mp zero,shift]⟩
        have one : (T i).card=1 := by have := light i hs;omega
        obtain ⟨a,ha⟩ := card_eq_one.mp one
        have uc : used.card≤∑ j∈s∪u, (T j).card := by
          simpa [used,shift] using (card_biUnion_le (s:=s∪u) (t:=fun j => shift (T j) (v j)))
        have sz := (sum_le_sum_of_subset_of_nonneg (subset_univ (insert i (s∪u))) (by intros; omega)).trans mass
        rw [sum_insert ni,one] at sz
        obtain ⟨q,_,hq⟩ := exists_mem_notMem_of_card_lt_card
          (show used.card<(univ : Finset K).card by rw [card_univ];omega)
        have geom : a+(q-a)=q := by abel
        exact ⟨q-a,by simpa [ha,shift,geom] using hq⟩
      let h := Function.update v i z
      have new (j) (hj : j∈s∪u) : Disjoint (shift (T i) (h i)) (shift (T j) (h j)) := by
        have ne : j≠i := fun e => ni (e ▸ hj)
        have subset : shift (T j) (v j) ⊆ used := fun _ hy => mem_biUnion.mpr ⟨j,hj,hy⟩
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
  exact ⟨h,fun i j => works i (by simp) j (by simp)⟩

private def diffs (B A : Finset K) : Finset K :=
  (B ×ˢ A).image (fun p => p.1-p.2)

private def forbidden (B A Z : Finset K) : Finset K :=
  Z.biUnion (fun z => shift (diffs B A) z)

private theorem cost (B A Z : Finset K) :
    (forbidden B A Z).card ≤ Z.card*(diffs B A).card := by
  classical
  simpa [forbidden,shift] using
    (card_biUnion_le (s:=Z) (t:=fun z => shift (diffs B A) z))

private theorem avoids {A B Z : Finset K} {z w : K}
    (hz : z∉forbidden B A Z) (hw : w∈Z) :
    Disjoint (shift A z) (shift B w) := by
  classical
  apply disjoint_left.mpr
  intro y hy hy'
  obtain ⟨a,ha,ea⟩ := mem_map.mp hy
  obtain ⟨b,hb,eb⟩ := mem_map.mp hy'
  change a+z=y at ea
  change b+w=y at eb
  apply hz
  apply mem_biUnion.mpr
  refine ⟨w,hw,mem_map.mpr ⟨b-a,?_,?_⟩⟩
  · exact mem_image_of_mem _ (mem_product.mpr ⟨hb,ha⟩ : (b,a)∈B ×ˢ A)
  · change b-a+w=z
    calc
      b-a+w=(b+w)-a := by abel
      _=(a+z)-a := by rw [ea,eb]
      _=z := by abel

private theorem count_diffs (A B : Finset K) (xs : List K)
    (cover : ∀ b∈B, ∀ a∈A, b-a∈xs.toFinset) :
    (diffs B A).card ≤ xs.length := by
  apply (Finset.card_le_card (t:=xs.toFinset) ?_).trans
  · exact List.toFinset_card_le _
  · rintro x hx
    obtain ⟨⟨b,a⟩,hm,rfl⟩ := mem_image.mp hx
    exact cover b (mem_product.mp hm).1 a (mem_product.mp hm).2

private theorem tri_tri (a b c : K) :
    (diffs {a,b,c} {a,b,c}).card ≤ 7 := by
  apply count_diffs _ _ [0,a-b,a-c,b-a,b-c,c-a,c-b]
  intro x hx y hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;> simp

private theorem tri_pair (a b c : K) :
    (diffs {a,b,c} {a,b}).card ≤ 5 := by
  apply count_diffs _ _ [0,a-b,b-a,c-a,c-b]
  intro x hx y hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl <;> simp

private theorem pair_pair (a b : K) :
    (diffs {a,b} {a,b}).card ≤ 3 := by
  apply count_diffs _ _ [0,a-b,b-a]
  intro x hx y hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp

/-- Reserve translates of one shape while avoiding specified offsets. -/
private theorem reserve_shape (A X : Finset K) (nonempty : A.Nonempty) (k : ℕ)
    (budget : ∀ j<k, X.card + j*(diffs A A).card < Fintype.card K) :
    ∃ Z : Finset K, Z.card=k ∧ (∀ z∈Z,z∉X) ∧
      ∀ z∈Z, ∀ w∈Z, z≠w → Disjoint (shift A z) (shift A w) := by
  classical
  induction k with
  | zero => exact ⟨∅,by simp⟩
  | succ k ih =>
    obtain ⟨Z,cz,clear,sep⟩ := ih (fun j hj => budget j (by omega))
    let bad := X ∪ forbidden A A Z
    have ub : bad.card < Fintype.card K := by
      exact (card_union_le _ _).trans_lt ((Nat.add_le_add_left (cost A A Z) _).trans_lt
        (by simpa [cz] using budget k (Nat.lt_succ_self k)))
    obtain ⟨z,_,hz⟩ := exists_mem_notMem_of_card_lt_card
        (show bad.card < (univ : Finset K).card by simpa using ub)
    have hx : z∉X := fun mem => hz (mem_union_left _ mem)
    have hf : z∉forbidden A A Z := fun mem => hz (mem_union_right _ mem)
    have new (w) (hw : w∈Z) := avoids hf hw
    have fresh : z∉Z := by
      intro hold
      obtain ⟨a,ha⟩ := nonempty
      have hm : a+z∈shift A z := mem_map.mpr ⟨a,ha,rfl⟩
      exact disjoint_left.mp (new z hold) hm hm
    refine ⟨insert z Z,by rw [card_insert_of_notMem fresh,cz],?_,?_⟩
    · intro w hw
      rcases mem_insert.mp hw with rfl|h
      · exact hx
      · exact clear _ h
    · intro w hw u hu ne
      rcases mem_insert.mp hw with ew|hw0
      · subst w
        exact new _ ((mem_insert.mp hu).resolve_left ne.symm)
      · rcases mem_insert.mp hu with eu|hu0
        · subst u
          exact (new _ hw0).symm
        · exact sep _ hw0 _ hu0 ne

/-- The triple rows all use columns a,b,c. The preferred pairs all use a,b.
The remaining pairs may have any spacing. Every other row has at most one mark. -/
theorem pack (S : K → Finset K) (a b c : K) (tr old todo : Finset K)
    (dt : Disjoint tr (old∪todo)) (dp : Disjoint old todo)
    (triples : ∀ i∈tr, S i={a,b,c}) (same : ∀ i∈old, S i={a,b})
    (pairs : ∀ i∈todo, (S i).card=2)
    (light : ∀ i∉tr∪(old∪todo), (S i).card≤1)
    (mass : (∑ i, (S i).card)≤Fintype.card K)
    (tr_room : 7*tr.card < Fintype.card K+7)
    (reserve_room : 5*tr.card+3*(old.card+todo.card)<Fintype.card K+3)
    (replace_room : 6*tr.card+2*(old.card+todo.card)+2*todo.card<Fintype.card K+2) :
    ∃ h : K → K, ∀ i j : K, i≠j →
      Disjoint (shift (S i) (h i)) (shift (S j) (h j)) := by
  classical
  let C : Finset K := {a,b,c}
  let A : Finset K := {a,b}
  have hC : C.Nonempty := ⟨a,mem_insert_self _ _⟩
  have hA : A.Nonempty := ⟨a,mem_insert_self _ _⟩
  have cc : C.card≤3 := by
    have e := card_insert_le a ({b,c}:Finset K)
    have f := card_insert_le b ({c}:Finset K)
    simp only [card_singleton] at f
    change ({a,b,c}:Finset K).card≤3
    omega
  obtain ⟨Zt,nt,_,tri_sep⟩ := reserve_shape C ∅ hC tr.card (fun j hj => by
    have d := Nat.mul_le_mul_left j (tri_tri a b c)
    simp only [card_empty,zero_add]
    change j*(diffs {a,b,c} {a,b,c}).card < Fintype.card K
    omega)
  let F := Zt.biUnion (shift C)
  have fcard : F.card ≤ 3*tr.card := by
    have t := card_biUnion_le (s:=Zt) (t:=shift C)
    have sumEq : (∑ z∈Zt, (shift C z).card) = Zt.card*C.card := by simp [shift]
    rw [sumEq,nt] at t
    exact t.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left tr.card cc)
  let X := forbidden C A Zt
  have xc : X.card ≤ 5*tr.card := by
    have bound := (cost C A Zt).trans (Nat.mul_le_mul_left Zt.card (tri_pair a b c))
    simpa [X,nt,Nat.mul_comm] using bound
  obtain ⟨Zp,np,allowed,pair_sep⟩ := reserve_shape A X hA (old.card+todo.card) (fun j hj => by
    have d := Nat.mul_le_mul_left j (pair_pair a b)
    change X.card+j*(diffs {a,b} {a,b}).card<Fintype.card K
    omega)
  have outside (z : K) (hz : z∈Zp) : Disjoint (shift A z) F := by
    apply disjoint_left.mpr
    intro x hx hF
    obtain ⟨w,hw,hw'⟩ := mem_biUnion.mp hF
    exact disjoint_left.mp (avoids (allowed z hz) hw) hx hw'
  let E := Zp.map (Equiv.addRight a).toEmbedding
  have eq_edge (z : K) : edge (b-a) (z+a) = shift A z := by
    rw [← shape a b (z+a)]
    simp [A]
  have ecount : E.card=old.card+todo.card := by simpa [E] using np
  have esep : ∀ z∈E, ∀ w∈E, z≠w → Disjoint (edge (b-a) z) (edge (b-a) w) := by
    intro z hz w hw ne
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hw
    change Disjoint (edge _ (u+a)) (edge _ (v+a))
    rw [eq_edge,eq_edge]
    exact pair_sep _ hu _ hv (fun e => ne (e ▸ rfl))
  have eavoid : ∀ z∈E, Disjoint (edge (b-a) z) F := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hz
    change Disjoint (edge _ (u+a)) F
    rw [eq_edge]
    exact outside _ hu
  obtain ⟨hp,hpF,hpp⟩ := replace_pairs S a b old todo dp same pairs F E ecount esep eavoid
    (by omega)
  let e : tr ≃ Zt := Finset.equivOfCardEq nt.symm
  let ht (i : K) := if hi : i∈tr then (e ⟨i,hi⟩).val else 0
  have htz (i) (hi : i∈tr) : ht i∈Zt := by simpa [ht,hi] using (e ⟨i,hi⟩).property
  have subset (i) (hi : i∈tr) : shift (S i) (ht i) ⊆ F := by
    rw [triples i hi]
    exact fun x hx => mem_biUnion.mpr ⟨ht i,htz i hi,hx⟩
  let h (i : K) := if i∈tr then ht i else hp i
  apply finish S _ light mass h
  intro i hi j hj ne
  rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
  · simp only [h,if_pos hi,if_pos hj,triples i hi,triples j hj]
    apply tri_sep _ (htz _ hi) _ (htz _ hj)
    intro eq
    have ev : (e ⟨i,hi⟩).val=(e ⟨j,hj⟩).val := by simpa [ht,hi,hj] using eq
    exact ne (congrArg Subtype.val (e.injective (Subtype.ext ev)))
  · have notj : j∉tr := fun mem => disjoint_left.mp dt mem hj
    simpa [h,hi,notj] using (hpF j hj).symm.mono_left (subset _ hi)
  · have noti : i∉tr := fun mem => disjoint_left.mp dt mem hi
    simpa [h,noti,hj] using (hpF i hi).mono_right (subset _ hj)
  · have noti : i∉tr := fun mem => disjoint_left.mp dt mem hi
    have notj : j∉tr := fun mem => disjoint_left.mp dt mem hj
    simpa [h,noti,notj] using hpp _ hi _ hj ne

end ToroidalThreeHorizontal

namespace ToroidalSide35Difference
open Finset
variable {K : Type*} [AddCommGroup K] [DecidableEq K]

/-- All possible differences of a point of P and a point of Q. -/
def diff (P Q : Finset K) := (P ×ˢ Q).image (fun p => p.1-p.2)

private theorem mem_diff {P Q : Finset K} {d : K} : d∈diff P Q ↔ ∃ a∈P, ∃ b∈Q, a-b=d := by
  constructor
  · rintro h
    obtain ⟨⟨a,b⟩,hp,eq⟩ := mem_image.mp h
    exact ⟨a,(mem_product.mp hp).1,b,(mem_product.mp hp).2,eq⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact mem_image_of_mem _ (mem_product.mpr ⟨ha,hb⟩ : (a,b)∈P ×ˢ Q)

private theorem card_swap (P Q : Finset K) : (diff Q P).card = (diff P Q).card := by
  have inc (A B : Finset K) : (diff A B).card ≤ (diff B A).card := by
    apply card_le_card_of_injOn (fun d : K => -d) _ (fun a _ b _ e => neg_injective e)
    intro d hd
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_diff.mp hd
    exact mem_diff.mpr ⟨b,hb,a,ha,by abel⟩
  exact le_antisymm (inc Q P) (inc P Q)

private def agree (P : Finset K) (d : K) := P.filter (fun x => x-d∈P)

private theorem many {P Q : Finset K} {s t u : ℕ} (hp : P.card=s)
    (bound : u+t ≤ 2*s) (small : (diff P Q).card ≤ t) {d : K} (hd : d∈diff Q Q) : u ≤ (agree P d).card := by
  obtain ⟨b,hb,c,hc,rfl⟩ := mem_diff.mp hd
  let T (q : K) := P.map (Equiv.subRight q).toEmbedding
  have restricted (q : K) (hq : q∈Q) : T q ⊆ diff P Q := by
    intro p hu
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
    exact mem_diff.mpr ⟨x,hx,q,hq,rfl⟩
  have cap := (card_le_card (union_subset (restricted b hb) (restricted c hc))).trans small
  have count := card_inter_add_card_union (T b) (T c)
  have trans (q : K) : (T q).card=s := by simp [T,hp]
  rw [trans,trans] at count
  have inject : ((T b)∩(T c)).card ≤ (agree P (b-c)).card := by
    apply card_le_card_of_injOn (fun x : K => x+b) _ (fun a _ z _ e => add_right_cancel e)
    intro x hx
    obtain ⟨u,hu,eu⟩ := mem_map.mp (mem_inter.mp hx).1
    obtain ⟨z,hz,ez⟩ := mem_map.mp (mem_inter.mp hx).2
    change u-b=x at eu
    change z-c=x at ez
    have h1 : x+b=u := by rw [←eu]; abel
    have h2 : x+b-(b-c)=z := by rw [←ez]; abel
    change x+b∈agree P (b-c)
    exact mem_filter.mpr ⟨by rwa [h1],by rwa [h2]⟩
  omega

private theorem closes {P Q : Finset K} {s t u : ℕ} (hp : P.card=s) (hs : s<2*u)
    (bound : u+t ≤ 2*s) (small : (diff P Q).card ≤ t) {d e : K} (hd : d∈diff Q Q) (he : e∈diff Q Q) :
    d-e∈diff P P := by
  have h1 := many hp bound small hd
  have h2 := many hp bound small he
  have cap := card_le_card (union_subset (filter_subset _ _ : agree P d ⊆ P) (filter_subset _ _ : agree P e ⊆ P))
  change ((agree P d)∪(agree P e)).card ≤ P.card at cap
  have count := card_inter_add_card_union (agree P d) (agree P e)
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((agree P d)∩(agree P e)).card by omega)
  have a := (mem_filter.mp (mem_inter.mp hx).1).2
  have b := (mem_filter.mp (mem_inter.mp hx).2).2
  exact mem_diff.mpr ⟨x-e,b,x-d,a,by abel⟩

/-- If each self-difference has more than half of the available representations,
the self-difference set forms a subgroup with the stated energy bound. -/
theorem difference_subgroup_budget [Fintype K] {P Q : Finset K} {s t u : ℕ}
    (hp : P.card=s) (hq : Q.card=s) (hs : 0 < s) (majority : s<2*u)
    (bound : u+t ≤ 2*s) (small : (diff P Q).card ≤ t) :
    ∃ H : AddSubgroup K, (H : Set K)=(diff P P : Set K) ∧ s ≤ Nat.card H ∧ Nat.card H*u ≤ s*s := by
  classical
  have rev : (diff Q P).card ≤ t := (card_swap P Q).le.trans small
  have zero (A : Finset K) (sz : A.card=s) : (0:K) ∈ diff A A := by
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
    exact mem_diff.mpr ⟨a,ha,a,ha,sub_self _⟩
  have same : diff P P = diff Q Q := by
    apply Subset.antisymm
    · intro d hd
      simpa only [sub_zero] using closes hq majority bound rev hd (zero P hp)
    · intro d hd
      simpa only [sub_zero] using closes hp majority bound small hd (zero Q hq)
  let D := diff P P
  have sub {x y : K} (hx : x∈D) (hy : y∈D) : x-y∈D :=
    closes hp majority bound small (same ▸ hx) (same ▸ hy)
  let H : AddSubgroup K := {
    carrier := (D : Set K)
    zero_mem' := zero P hp
    neg_mem' := fun {x} hx => by
      change -x∈D; simpa only [zero_sub] using sub (zero P hp) hx
    add_mem' := fun {x y} hx hy => by
      change x+y∈D
      have h := sub hx (sub (zero P hp) hy)
      simpa only [zero_sub,sub_neg_eq_add] using h }
  have sizeH : Nat.card H=D.card := by
    change Nat.card (↥(D : Set K))=D.card
    simp
  have lower : s ≤ D.card := by
    obtain ⟨p,pr⟩ := card_pos.mp (show 0 < P.card by omega)
    rw [←hp]
    apply card_le_card_of_injOn (fun x : K => x-p) _ (fun a _ b _ e => sub_left_inj.mp e)
    exact fun a ha => mem_diff.mpr ⟨a,ha,p,pr,rfl⟩
  have energy (d : K) : (agree P d).card ≤ ((P×ˢP).filter (fun ab => ab.1-ab.2=d)).card := by
    apply card_le_card_of_injOn (fun x : K => (x,x-d)) _ (fun a _ b _ e => congrArg Prod.fst e)
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,by dsimp; abel⟩
  have total : D.card*u ≤ s*s := calc
    _ = ∑ _d∈D, u := by simp
    _ ≤ ∑ d∈D, ((P×ˢP).filter (fun ab => ab.1-ab.2=d)).card := by
      apply sum_le_sum
      intro d hd
      exact (many hp bound small (same ▸ hd)).trans (energy d)
    _ ≤ (P×ˢP).card := by
      rw [sum_card_fiberwise_eq_card_filter]
      exact card_filter_le _ _
    _ = _ := by simp [hp]
  exact ⟨H,rfl,by simpa only [sizeH] using lower,by simpa only [sizeH] using total⟩

/-- A difference set of size at most s+1 from two s-point sets, for s ≥ 3,
forces the ambient group to have a subgroup of order s or s+1. -/
theorem subgroup_order [Fintype K] {P Q : Finset K} {s : ℕ} (hp : P.card=s) (hq : Q.card=s)
    (hs : 3 ≤ s) (small : (diff P Q).card ≤ s+1) :
    ∃ h : ℕ, h ∣ Fintype.card K ∧ s ≤ h ∧ h ≤ s+1 := by
  obtain ⟨H,_,lower,total⟩ := difference_subgroup_budget (u:=s-1) hp hq (by omega) (by omega) (by omega) small
  have dvd := H.card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card (α:=K)] at dvd
  refine ⟨Nat.card H,dvd,lower,?_⟩
  by_contra! bad
  have upper := (Nat.mul_le_mul_right (s-1) (by omega : s+2 ≤ Nat.card H)).trans total
  have add := Nat.sub_add_cancel (show 1 ≤ s by omega)
  nlinarith only [upper,congrArg (fun a : ℕ => a*s) add,add,hs]

/-- The three growth cases used in the side-35 packing proof. -/
theorem growth (P Q : Finset (Fin 35)) (s : ℕ) (hp : P.card=s) (hq : Q.card=s)
    (cases : s=3 ∨ s=8 ∨ s=15) : s+1 < (diff P Q).card := by
  by_contra! small
  have low : 3 ≤ s := by rcases cases with h|h|h <;> omega
  obtain ⟨d,dvd,lo,hi⟩ := subgroup_order hp hq low small
  simp only [Fintype.card_fin] at dvd
  rcases cases with rfl|rfl|rfl <;> interval_cases d <;> norm_num at dvd

end ToroidalSide35Difference

namespace ToroidalSide35Empty

open Finset ToroidalSmallColumns
variable {K I : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K] [DecidableEq I]

/-- Bound on empty rows after processing an ordered list of column sizes. -/
def curve (n e : ℕ) (sizes : List ℕ) : ℕ :=
  sizes.foldl (fun empty size => empty*(n-size)/n) e

theorem curve_mono (n : ℕ) (sizes : List ℕ) {a b : ℕ} (ab : a ≤ b) :
    curve n a sizes ≤ curve n b sizes := by
  induction sizes generalizing a b with
  | nil => exact ab
  | cons s tail ih =>
    exact ih (Nat.div_le_div_right (Nat.mul_le_mul_right (n-s) ab))

/-- The empty rows in an initial set E after applying shifts to columns s. -/
noncomputable def emptyIn (R : I → Finset K) (E : Finset K) (s : Finset I) (v : I → K) : Finset K := by
  classical exact E.filter (fun y => ∀ i ∈ s, y-v i ∉ R i)

theorem one_step (E A : Finset K) :
    ∃ z : K, (E.filter (fun y => y-z∉A)).card ≤ E.card*(Fintype.card K-A.card)/(Fintype.card K) := by
  classical
  let f (z : K) := (E.filter (fun y => y-z∉A)).card
  have visit (y : K) : (∑ z : K, if y-z∉A then 1 else 0) = Fintype.card K-A.card := by
    change (∑ z : K, (fun x : K => if x∉A then (1:ℕ) else 0) ((Equiv.subLeft y) z)) = _
    rw [(Equiv.subLeft y).sum_comp (fun x : K => if x∉A then (1:ℕ) else 0)]
    rw [← Finset.card_filter]
    have off : univ.filter (fun x : K => x∉A) = Aᶜ := by ext; simp
    rw [off,Finset.card_compl]
  have total : (∑ z : K, f z) = E.card*(Fintype.card K-A.card) := by
    simp only [f,card_filter]
    rw [Finset.sum_comm]
    simp_rw [visit]
    simp
  obtain ⟨z,_,hz⟩ := univ.exists_min_image f (univ_nonempty (α:=K))
  refine ⟨z,(Nat.le_div_iff_mul_le Fintype.card_pos).mpr ?_⟩
  calc
    _ = ∑ _w : K, f z := by simp [f,Nat.mul_comm]
    _ ≤ ∑ w : K, f w := sum_le_sum (fun w hw => hz _ hw)
    _ = _ := total

/-- Process the actual column indices in the displayed order. No finiteness
assumption on the index type is needed. -/
theorem ordered (R : I → Finset K) (cols : List I) (nd : cols.Nodup) (E : Finset K) :
    ∃ v : I → K, (emptyIn R E cols.toFinset v).card ≤ curve (Fintype.card K) E.card (cols.map (fun i => (R i).card)) := by
  classical
  induction cols generalizing E with
  | nil => exact ⟨fun _ => 0, by simp [emptyIn,curve]⟩
  | cons i tail ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨z,hz⟩ := one_step E (R i)
    let E' := E.filter (fun y => y-z∉R i)
    obtain ⟨v,old⟩ := ih rest E'
    let w := Function.update v i z
    have keep (y : K) : (∀ j∈tail.toFinset, y-w j∉R j) ↔ (∀ j∈tail.toFinset, y-v j∉R j) := by
      constructor <;> intro F j hj
      · have ne : j ≠ i := fun h => fresh (h ▸ (List.mem_toFinset.mp hj))
        simpa [w,Function.update_of_ne ne] using F j hj
      · have ne : j ≠ i := fun h => fresh (h ▸ (List.mem_toFinset.mp hj))
        simpa [w,Function.update_of_ne ne] using F j hj
    have eq : emptyIn R E (i::tail).toFinset w = emptyIn R E' tail.toFinset v := by
      ext y
      simp only [emptyIn,E',mem_filter,List.toFinset_cons,Finset.forall_mem_insert,keep,
        show w i=z by simp [w],and_assoc]
    refine ⟨w,?_⟩
    rw [eq]
    exact old.trans (curve_mono (Fintype.card K) _ hz)

/-- A permutation of the size list lifts to a permutation of the corresponding
physical columns, even if different columns have the same size. -/
theorem of_size_order (R : I → Finset K) (s : Finset I) (sizes : List ℕ)
    (order : sizes.Perm (s.toList.map (fun i => (R i).card))) :
    ∃ v : I → K, (univ.filter (fun y => (row R s v y).card = 0)).card ≤ curve (Fintype.card K) (Fintype.card K) sizes := by
  classical
  let size := fun i => (R i).card
  have lift : Relation.Comp (fun sizes xs => sizes = List.map size xs) List.Perm sizes s.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨cols,ord,perm⟩ := lift
  obtain ⟨v,bound⟩ := ordered R cols (perm.nodup_iff.mpr s.nodup_toList) univ
  have same : cols.toFinset=s := (List.toFinset_eq_of_perm _ _ perm).trans s.toList_toFinset
  rw [same,card_univ] at bound
  have rows : emptyIn R univ s v = univ.filter (fun y => (row R s v y).card = 0) := by
    ext y
    simp [emptyIn,row,Finset.filter_eq_empty_iff]
  rw [rows] at bound
  exact ⟨v,ord ▸ bound⟩

/-- A list may omit empty columns. -/
theorem of_support_order [Fintype I] (R : I → Finset K) (s : Finset I) (sizes : List ℕ)
    (support : ∀ i, (R i).Nonempty → i∈s)
    (order : sizes.Perm (s.toList.map (fun i => (R i).card))) :
    ∃ v : I → K, (univ.filter (fun y => (row R univ v y).card = 0)).card ≤ curve (Fintype.card K) (Fintype.card K) sizes := by
  obtain ⟨v,bound⟩ := of_size_order R s sizes order
  have same (y : K) : row R univ v y = row R s v y := by
    ext i
    simp only [row,mem_filter,mem_univ,true_and]
    exact ⟨fun hy => ⟨support i ⟨y-v i,hy⟩,hy⟩, And.right⟩
  exact ⟨v,by simpa only [same] using bound⟩

end ToroidalSide35Empty

namespace ToroidalSharedRows
open Finset ToroidalSide35Difference

/-- All common labels give the same forbidden offset, zero. -/
theorem overlap_saving {n : ℕ} [NeZero n] (A B : Finset (Fin n)) :
    (diff A B).card + (A ∩ B).card ≤ A.card*B.card+1 := by
  classical
  let P := A ×ˢ B
  let D := (A ∩ B).image (fun x => (x,x))
  have ds : D ⊆ P := by
    rintro p hp
    obtain ⟨x,h,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr (mem_inter.mp h)
  have cd : D.card = (A∩B).card := card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)
  let T := (P \ D).image (fun p => p.1-p.2)
  have inc : diff A B ⊆ insert 0 T := by
    intro x hx
    obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hx
    by_cases ab : a=b
    · subst b; simp
    · apply mem_insert_of_mem
      apply mem_image_of_mem _ (a:=(a,b))
      apply mem_sdiff.mpr
      refine ⟨h,?_⟩
      rintro hh
      obtain ⟨z,_,e⟩ := mem_image.mp hh
      exact ab ((congrArg Prod.fst e).symm.trans (congrArg Prod.snd e))
  have hi := (card_le_card inc).trans (card_insert_le _ _)
  have left : T.card ≤ (P \ D).card := card_image_le
  have card := card_sdiff_add_card_eq_card ds
  have cp : P.card=A.card*B.card := card_product _ _
  omega

theorem pair_shift {n : ℕ} [NeZero n] (A B C : Finset (Fin n)) (ac : A ⊆ C) (bc : B ⊆ C) 
    (space : A.card*B.card + 1 + C.card < n + A.card + B.card) :
    ∃ z : Fin n, ∀ a∈A, ∀ b∈B, a ≠ b+z := by
  classical
  have hc := card_le_card (union_subset ac bc)
  have count := card_union_add_card_inter A B
  have save := overlap_saving A B
  have small : (diff A B).card < n := by omega
  obtain ⟨z,_,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (diff A B).card < (univ : Finset (Fin n)).card by simpa using small)
  refine ⟨z,fun a ha b hb eq => out ?_⟩
  have dz : a-b=z := by rw [eq]; abel
  rw [← dz]
  exact mem_image_of_mem _ (mem_product.mpr ⟨ha,hb⟩ : (a,b)∈A ×ˢ B)

end ToroidalSharedRows

namespace ToroidalSharedRows
open Finset ToroidalThreeHorizontal

/-- Place the two large body rows using their common set of at most nine column labels. -/
theorem of_size_order {n a b : ℕ} [NeZero n] {I : Type*} [DecidableEq I] (R : I → Finset (Fin n)) (s : Finset I)
    (sizes : List ℕ) (order : sizes.Perm (s.toList.map (fun i => (R i).card)))
    (shape : sizes=[a,b]) (C : Finset (Fin n)) (space : a*b+1+C.card < n+a+b)
    (inside : ∀ i∈s, R i⊆C) :
    ∃ h : I → Fin n, ∀ i∈s, ∀ j∈s, i≠j →
      Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  let size := fun i => (R i).card
  have lift : Relation.Comp (fun nums xs => nums=List.map size xs) List.Perm sizes s.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨ids,ord,perm⟩ := lift
  have len : ids.length=2 := by
    have hs : sizes.length=2 := by rw [shape]; rfl
    simpa only [List.length_map] using (congrArg List.length ord).symm.trans hs
  obtain ⟨i,j,rfl⟩ := List.length_eq_two.mp len
  have nd : [i,j].Nodup := perm.nodup_iff.mpr s.nodup_toList
  have ij : i≠j := by simpa using (List.nodup_cons.mp nd).1
  have same : [i,j].toFinset=s := (List.toFinset_eq_of_perm _ _ perm).trans s.toList_toFinset
  have member (l : I) : l∈s ↔ l=i ∨ l=j := by rw [←same]; simp
  have cards : (R i).card=a ∧ (R j).card=b := by simpa [size] using ord.symm.trans shape
  obtain ⟨z,avoid⟩ := pair_shift (R i) (R j) C (inside _ ((member i).mpr (Or.inl rfl)))
    (inside _ ((member j).mpr (Or.inr rfl))) (by simpa [cards.1,cards.2] using space)
  have sep : Disjoint (shift (R i) 0) (shift (R j) z) := by
    apply disjoint_left.mpr
    intro c ci cj
    obtain ⟨a,ha,ea⟩ := mem_map.mp ci
    obtain ⟨b,hb,eb⟩ := mem_map.mp cj
    change a+0=c at ea
    change b+z=c at eb
    exact avoid a ha b hb (by simpa using ea.trans eb.symm)
  let h (l : I) : Fin n := if l=i then 0 else z
  have hi : h i=0 := by simp [h]
  have hj : h j=z := by simp [h,ij.symm]
  refine ⟨h,?_⟩
  intro l hl k hk ne
  rcases (member l).mp hl with rfl|rfl <;> rcases (member k).mp hk with rfl|rfl
  · exact (ne rfl).elim
  · simpa only [hi,hj] using sep
  · simpa only [hi,hj] using sep.symm
  · exact (ne rfl).elim

end ToroidalSharedRows

namespace ToroidalProfilePacking
open Finset ToroidalSmallColumns

private theorem sum_list {I : Type*} (s : Finset I) (f : I → ℕ) :
    (s.toList.map f).sum = ∑ i∈s, f i :=
  (Multiset.sum_map_toList s.val f).trans (Finset.sum_map_val s f)

/-- The marks beyond the first one in occupied rows count the empty rows. -/
private theorem excess {n : ℕ} (t : Fin n → ℕ) (mass : (∑ i,t i) = n) :
    (∑ y ∈ univ.filter (fun i => 2 ≤ t i), (t y-1)) = (univ.filter (fun i => t i=0)).card := by
  have each (i : Fin n) :
      (if 2 ≤ t i then t i-1 else 0) + 1 = t i+(if t i=0 then 1 else 0) := by
    split <;> split <;> omega
  have counts := sum_congr (s₁:=(univ : Finset (Fin n))) rfl (fun i _ => each i)
  rw [sum_filter,card_filter]
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,mass] at counts
  norm_cast at counts
  omega

/-- The nonempty columns account for every mark exactly once. -/
theorem columns {n : ℕ} (A : Fin n → Finset (Fin n)) (total : (∑ i, (A i).card) = n)
    (paired : ∀ i, (A i).Nonempty → 2 ≤ (A i).card) :
    let s := univ.filter (fun i => (A i).Nonempty)
    let cols := s.toList.map (fun i => (A i).card)
    cols.sum = n ∧ ∀ k∈cols, 2 ≤ k := by
  classical
  let s := univ.filter (fun i => (A i).Nonempty)
  let cols := s.toList.map (fun i => (A i).card)
  have sum : cols.sum=n := by
    rw [show cols.sum = ∑ i ∈ s, (A i).card from sum_list _ _]
    simp only [s,sum_filter]
    convert total using 1
    apply sum_congr rfl
    intro i _
    by_cases nonempty : (A i).Nonempty
    · simp [nonempty]
    · simp [not_nonempty_iff_eq_empty.mp nonempty]
  have two : ∀ k∈cols, 2 ≤ k := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
    exact paired i (mem_filter.mp (Finset.mem_toList.mp hi)).2
  exact ⟨sum,two⟩

/-- Order the multiple rows and count their marks beyond the first in each row. -/
theorem summarize {n : ℕ} (t : Fin n → ℕ) (mt : (∑ y,t y) = n) :
    let active := univ.filter (fun y => 2 ≤ t y)
    ∃ sizes : List ℕ, sizes.Perm (active.toList.map t) ∧ (∀ k∈sizes, 2 ≤ k) ∧
      sizes.Pairwise (·≥·) ∧ (sizes.map (·-1)).sum = (univ.filter (fun i => t i=0)).card := by
  classical
  let E := (univ.filter (fun i => t i=0)).card
  let active := univ.filter (fun y => 2 ≤ t y)
  let original := active.toList.map t
  let sizes := original.mergeSort (fun a b => decide (a ≥ b))
  have sorted : sizes.Pairwise (·≥·) := List.pairwise_mergeSort' (·≥·) original
  have reord : sizes.Perm original := List.mergeSort_perm _ _
  have sp (k : ℕ) (hk : k ∈ sizes) : 2 ≤ k := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (reord.mem_iff.mp hk)
    exact (mem_filter.mp (Finset.mem_toList.mp hi)).2
  have ce : (sizes.map (·-1)).sum=E := by
    calc
      _ = (original.map (·-1)).sum := (reord.map (·-1)).sum_eq
      _ = (active.toList.map (fun i => t i-1)).sum := by simp [original,List.map_map,Function.comp_def]
      _ = ∑ i∈active, (t i-1) := sum_list _ _
      _ = E := excess t mt
  exact ⟨sizes,reord,sp,sorted,ce⟩

/-- A certificate on column sizes and a classification of row sizes determine
the configurations that need a separate horizontal placement. -/
theorem arrange {n emptyLimit supportLimit : ℕ} [NeZero n]
    (safe : List ℕ → Prop) (exceptional : List (List ℕ))
    (chooseOrder : ∀ cols : List ℕ, cols.sum = n → (∀ k∈cols, 2 ≤ k) →
      ∃ o : List ℕ, o.Perm cols ∧ ToroidalSide35Empty.curve n n o ≤ emptyLimit ∧
      (ToroidalSide35Empty.curve n n o = emptyLimit → o.length ≤ supportLimit))
    (classify : ∀ sizes : List ℕ, (∀ k∈sizes, 2 ≤ k) → sizes.Pairwise (·≥·) →
      (sizes.map (·-1)).sum ≤ emptyLimit →
      safe sizes ∨ ((sizes.map (·-1)).sum=emptyLimit ∧ sizes ∈ exceptional))
    (A : Fin n → Finset (Fin n)) (total : (∑ i, (A i).card) = n)
    (paired : ∀ i, (A i).Nonempty → 2 ≤ (A i).card) :
    ∃ v : Fin n → Fin n, ∃ sizes : List ℕ,
      let R := row A univ v
      let active := univ.filter (fun y => 2 ≤ (R y).card)
      sizes.Perm (active.toList.map (fun y => (R y).card)) ∧
      (safe sizes ∨ (sizes ∈ exceptional ∧
        ∃ C : Finset (Fin n), C.card ≤ supportLimit ∧ ∀ y, R y ⊆ C)) := by
  classical
  let s := univ.filter (fun i => (A i).Nonempty)
  let cols := s.toList.map (fun i => (A i).card)
  obtain ⟨sum,two⟩ := columns A total paired
  obtain ⟨ordered,perm,low,few⟩ := chooseOrder cols sum two
  obtain ⟨v,h⟩ := ToroidalSide35Empty.of_support_order A s ordered
    (fun i hi => mem_filter.mpr ⟨mem_univ _,hi⟩) perm
  let R := row A univ v
  let t (y) := (R y).card
  let E := (univ.filter (fun y => t y=0)).card
  have small : E ≤ ToroidalSide35Empty.curve n n ordered := by simpa [E,t,R] using h
  have mt : (∑ y,t y) = n := (row_sum A univ v).trans total
  obtain ⟨sizes,reord,sp,sorted,ce⟩ := summarize t mt
  refine ⟨v,sizes,reord,?_⟩
  rcases classify sizes sp sorted (by omega : (sizes.map (·-1)).sum ≤ emptyLimit) with ok | ⟨critical,ex⟩
  · exact Or.inl ok
  · have short := few (by omega)
    have equal := perm.length_eq
    have sc : s.card ≤ supportLimit := by simpa [cols] using (equal ▸ short : cols.length ≤ supportLimit)
    refine Or.inr ⟨ex,s,sc,?_⟩
    intro y i hi
    exact mem_filter.mpr ⟨mem_univ i,⟨_,(mem_filter.mp hi).2⟩⟩
end ToroidalProfilePacking

namespace ToroidalProfileBoard
open Finset ToroidalSmallColumns ToroidalThreeHorizontal 

/-- Convert a placement of all nonsingleton rows into the board's exact transversal. -/
theorem core {n : ℕ} [NeZero n]
    (prepare : ∀ A : Fin n → Finset (Fin n), (∑ i, (A i).card)=n →
      (∀ i, (A i).Nonempty → 2 ≤ (A i).card) →
      ∃ v h : Fin n → Fin n, ∀ i∈univ.filter (fun y => 2 ≤ (row A univ v y).card),
        ∀ j∈univ.filter (fun y => 2 ≤ (row A univ v y).card), i≠j →
        Disjoint (shift (row A univ v i) (h i)) (shift (row A univ v j) (h j)))
    (S : Finset (Fin n × Fin n)) (size : S.card = n)
    (paired : ∀ p∈S, ∃ q∈S, q.2=p.2 ∧ q≠p) :
    ∃ v h : Fin n → Fin n, ∀ j : Fin n, ∃! p : Fin n × Fin n,
      p ∈ S ∧ p.2+h (p.1+v p.2)=j := by
  classical
  let A := column S
  have total : (∑ i, (A i).card)=n := (column_sum S).trans size
  have cols (i : Fin n) (hi : (A i).Nonempty) : 2 ≤ (A i).card := by
    obtain ⟨a,ha⟩ := hi
    have mark : (a,i)∈S := (mem_filter.mp ha).2
    obtain ⟨⟨b,j⟩,hb,c,nq⟩ := paired (a,i) mark
    change j=i at c
    subst j
    have bmem : b∈A i := mem_filter.mpr ⟨mem_univ _,hb⟩
    have diff : b≠a := fun h => nq (Prod.ext h rfl)
    exact Finset.one_lt_card.mpr ⟨b,bmem,a,ha,diff⟩
  obtain ⟨v,h₀,apart₀⟩ := prepare A total cols
  let R := row A univ v
  let active := univ.filter (fun y => 2 ≤ (R y).card)
  have light (i : Fin n) (hi : i∉active) : (R i).card ≤ 1 := by
    by_contra! large
    exact hi (mem_filter.mpr ⟨mem_univ _,large⟩)
  have mass : (∑ i, (R i).card) ≤ Fintype.card (Fin n) := by simpa only [R,row_sum,Fintype.card_fin] using total.le
  obtain ⟨h,apart⟩ := ToroidalThreeHorizontal.finish R active light mass h₀ apart₀
  let dest (p : S) := p.val.2+h (p.val.1+v p.val.2)
  have inj : Function.Injective dest := by
    rintro ⟨⟨r,i⟩,hi⟩ ⟨⟨w,j⟩,hj⟩ eq
    change i+h (r+v i) = j+h (w+v j) at eq
    have mem (r i : Fin n) (hi : (r,i)∈S) : i+h (r+v i) ∈ shift (R (r+v i)) (h (r+v i)) := by
      apply mem_map.mpr
      exact ⟨i,by simpa [R,row,A,column] using hi,rfl⟩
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
end ToroidalProfileBoard

namespace ToroidalSide38Parity
open Finset ToroidalSide35Difference
variable {K : Type*} [AddCommGroup K] [DecidableEq K] [Fintype K]

/-- Number of representations of `d` as `a-b`. -/
def reps (A B : Finset K) (d : K) : ℕ := ((A ×ˢ B).filter (fun p => p.1-p.2=d)).card

omit [Fintype K] in
private theorem positive (A B : Finset K) (d : K) : 0 < reps A B d ↔ d∈diff A B := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := card_pos.mp h
    exact mem_image.mpr ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  · intro h
    obtain ⟨p,hp,eq⟩ := mem_image.mp h
    exact card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,eq⟩⟩

omit [Fintype K] in
private theorem expanded (A B : Finset K) (d : K) :
    reps A B d = ∑ a∈A, ∑ b∈B, if a-b=d then 1 else 0 := by
  rw [reps,card_filter,Finset.sum_product]

private theorem zero_count (A B : Finset K) : reps A B 0=(A∩B).card := by
  rw [expanded]
  simp_rw [sub_eq_zero]
  rw [show A∩B=A.filter (fun a => a∈B) by ext; simp,card_filter]
  exact sum_congr rfl (fun a _ => by simp)

theorem fiber (A B : Finset K) (w : K → ℕ) :
    (∑ d, reps A B d * w d) = ∑ a∈A, ∑ b∈B, w (a-b) := by
  simpa [reps,Finset.sum_product] using
    (Finset.sum_fiberwise' (A ×ˢ B) (fun p : K × K => p.1-p.2) w)

theorem mass (A B : Finset K) : (∑ d, reps A B d) = A.card * B.card := by
  simpa using fiber A B (fun _ => 1)

/-- Count the same quadruples by `a-c=b-d` and by `a-b=c-d`. -/
theorem correlation (A B C D : Finset K) :
    (∑ x, reps A C x * reps B D x) = ∑ x, reps A B x * reps C D x := by
  rw [fiber A C _,fiber A B _]
  apply sum_congr rfl
  intro a _
  simp_rw [expanded]
  rw [Finset.sum_comm (s:=C) (t:=B)]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro d _
  have same : b-d=a-c ↔ c-d=a-b := by
    rw [sub_eq_sub_iff_add_eq_add,sub_eq_sub_iff_add_eq_add,add_comm b c]
  simp only [same]

/-- Nineteen distinct differences use all twenty representations, with the extra one at zero. -/
private theorem nonzero_single (A C : Finset K) (ca : A.card=5) (cc : C.card=4)
    (ac : (A∩C).card=2) (dc : (diff A C).card=19) {x : K} (hx : x≠0) :
    reps A C x ≤ 1 := by
  classical
  let base (d : K) : ℕ := (if d∈diff A C then 1 else 0) + (if d=0 then 1 else 0)
  have low (d : K) : base d ≤ reps A C d := by
    by_cases z : d=0
    · subst d
      by_cases mem : (0:K)∈diff A C <;> simp [base,mem,zero_count,ac]
    · by_cases mem : d∈diff A C
      · have hd := (positive _ _ _).mpr mem
        simp [base,z,mem]; omega
      · simp [base,z,mem]
  have bs : (∑ d, base d)=20 := by
    simp [base,Finset.sum_add_distrib,dc]
  have ms : (∑ d, reps A C d)=20 := by rw [mass,ca,cc]
  by_contra! high
  have strict : base x < reps A C x := by
    by_cases mem : x∈diff A C <;> simp [base,hx,mem] <;> omega
  have := Finset.sum_lt_sum (s:=univ) (fun i _ => low i) ⟨x,mem_univ _,strict⟩
  omega

/-- In the tight five-five-four case some difference of the four-set separates the five-sets.
The proof works in every finite abelian group. -/
theorem missing (A B C : Finset K) (ca : A.card=5) (cb : B.card=5) (cc : C.card=4)
    (ac : (A∩C).card=2) (bc : (B∩C).card=2) (ab : 3≤(A∩B).card)
    (db : (diff B C).card=19) : ∃ d∈diff C C, d∉diff A B := by
  classical
  by_contra! cover
  have upper : (∑ d, reps A C d * reps B C d) ≤ 22 := by
    calc
      _ ≤ ∑ d, (reps A C d + if d=0 then 2 else 0) := by
        apply sum_le_sum
        intro d _
        by_cases z : d=0
        · subst d; simp [zero_count,ac,bc]
        · have thin := nonzero_single B C cb cc bc db z
          simpa [z] using (Nat.mul_le_mul_left (reps A C d) thin)
      _ = 22 := by simp [Finset.sum_add_distrib,mass,ca,cc]
  have lower : 24 ≤ ∑ d, reps A B d * reps C C d := by
    calc
      24 = ∑ d, (reps C C d + if d=0 then 8 else 0) := by
        simp [Finset.sum_add_distrib,mass,cc]
      _ ≤ _ := by
        apply sum_le_sum
        intro d _
        by_cases z : d=0
        · subst d; simp only [zero_count,inter_self,cc,ite_true]; omega
        · by_cases hd : 0 < reps C C d
          · have hab := (positive A B d).mpr (cover d ((positive C C d).mp hd))
            simpa [z] using Nat.mul_le_mul_right (reps C C d) hab
          · have no : reps C C d=0 := by omega
            simp [z,no]
  rw [correlation A B C C] at upper
  omega

end ToroidalSide38Parity

namespace ToroidalSide40Reshift
open Finset ToroidalSmallColumns
variable {K : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K]

/-- Rows in a given set hit by a single rotated column. -/
def hits (E A : Finset K) (t : K) : ℕ := (E.filter (fun y => y-t∈A)).card

theorem sum_hits (E A : Finset K) : (∑ t : K, hits E A t)=E.card*A.card := by
  classical
  have visits (y : K) : (∑ t : K, if y-t∈A then (1:ℕ) else 0)=A.card := by
    change (∑ t : K, (fun x : K => if x∈A then (1:ℕ) else 0) ((Equiv.subLeft y) t))=_
    rw [(Equiv.subLeft y).sum_comp (fun x : K => if x∈A then (1:ℕ) else 0),←Finset.card_filter]
    simp
  simp only [hits,card_filter]
  rw [sum_comm]
  simp_rw [visits]
  simp

/-- The empty-row reward minus the penalty on specified other rows attains its
mean for at least one actual column rotation. Both sides use natural numbers. -/
theorem choose_score (A E M : Finset K) (b : ℕ) :
    ∃ t : K, A.card*E.card + (Fintype.card K)*b*hits M A t ≤
      (Fintype.card K)*hits E A t + A.card*b*M.card := by
  classical
  by_contra! all
  have strict := sum_lt_sum_of_nonempty (s := (univ : Finset K)) univ_nonempty (fun t _ => all t)
  simp only [sum_add_distrib,←mul_sum,sum_hits,sum_const,card_univ,nsmul_eq_mul] at strict
  simp only [Nat.cast_id] at strict
  exact (Nat.lt_irrefl _) (by simpa only [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,
    Nat.add_comm] using strict)

/-- Row loads when the specified column is temporarily absent. -/
def base (A : K → Finset K) (v : K → K) (c y : K) : ℕ :=
  ((row A univ v y).erase c).card

/-- Updating a column's offset adds one precisely at its new marked rows. -/
theorem row_update (A : K → Finset K) (v : K → K) (c t y : K) :
    (row A univ (Function.update v c t) y).card =
      base A v c y + if y-t∈A c then 1 else 0 := by
  classical
  let R := (row A univ v y).erase c
  have other (d : K) (ne : d≠c) :
      d∈row A univ (Function.update v c t) y ↔ d∈R := by
    simp [R,row,ne]
  have self : c∈row A univ (Function.update v c t) y ↔ y-t∈A c := by simp [row]
  change _=R.card+_
  by_cases hit : y-t∈A c
  · have eq : row A univ (Function.update v c t) y = insert c R := by
      ext d
      by_cases dc : d=c
      · subst d; simp [self,hit]
      · simp [dc,other d dc]
    rw [eq,card_insert_of_notMem (show c∉R by simp [R]),if_pos hit]
  · have eq : row A univ (Function.update v c t) y = R := by
      ext d
      by_cases dc : d=c
      · subst d; simp [R,self,hit]
      · exact other d dc
    rw [eq,if_neg hit,Nat.add_zero]

/-- The set of rows of a specified load. -/
def level (load : K → ℕ) (k : ℕ) := univ.filter (fun y => load y=k)

def added (load : K → ℕ) (A : Finset K) (t y : K) :=
  load y + if y-t∈A then 1 else 0

/-- Empty rows separate into those still empty and those hit. -/
theorem zero_transition (load : K → ℕ) (A : Finset K) (t : K) :
    (level (added load A t) 0).card + hits (level load 0) A t = (level load 0).card := by
  classical
  simp only [hits,level,card_filter,sum_filter]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hy : y-t∈A <;> by_cases h : load y=0 <;> simp [added,hy,h]

/-- Each row of old size k+1 either stays or rises, while each hit on a
size-k row contributes a new row of size k+1. -/
theorem succ_transition (load : K → ℕ) (A : Finset K) (t : K) (k : ℕ) :
    (level (added load A t) (k+1)).card + hits (level load (k+1)) A t =
      (level load (k+1)).card + hits (level load k) A t := by
  classical
  simp only [hits,level,card_filter,sum_filter]
  rw [←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hy : y-t∈A
  · simp [added,hy,Nat.add_comm]
  · simp [added,hy]

/-- At an empty-row optimum, every replacement offset hits at most as many
temporarily empty rows as the original offset. -/
theorem optimal_hits (A : K → Finset K) (v : K → K) (c t : K)
    (optimal : ∀ w : K → K,
      (level (fun y => (row A univ v y).card) 0).card ≤
      (level (fun y => (row A univ w y).card) 0).card) :
    hits (level (base A v c) 0) (A c) t ≤ hits (level (base A v c) 0) (A c) (v c) := by
  classical
  have newer (u : K) : (fun y => (row A univ (Function.update v c u) y).card) =
      added (base A v c) (A c) u := funext (row_update A v c u)
  have orig : (fun y => (row A univ v y).card)=added (base A v c) (A c) (v c) := by
    simpa using newer (v c)
  have opt := optimal (Function.update v c t)
  rw [orig,newer] at opt
  have e := zero_transition (base A v c) (A c) t
  have f := zero_transition (base A v c) (A c) (v c)
  omega

end ToroidalSide40Reshift

namespace ToroidalSide40Incidence
open Finset ToroidalSmallColumns ToroidalSide40Reshift
variable {K : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K]

def load (A : K → Finset K) (v : K → K) (y : K) := (row A univ v y).card

/-- Number of original rows of size k containing the marked column. -/
def inc (A : K → Finset K) (v : K → K) (c : K) (k : ℕ) :=
  ((level (load A v) k).filter (fun y => c∈row A univ v y)).card

/-- The marks at the old offset join base rows of size k to give precisely
the old rows of size k+1 incident with the column. -/
theorem original_hits (A : K → Finset K) (v : K → K) (c : K) (k : ℕ) :
    hits (level (base A v c) k) (A c) (v c) = inc A v c (k+1) := by
  classical
  apply congrArg Finset.card
  ext y
  simp only [level,mem_filter,mem_univ,true_and]
  have mark : c∈row A univ v y ↔ y-v c∈A c := by simp [row]
  by_cases yes : c∈row A univ v y
  · have drop := card_erase_of_mem yes
    have pos := card_pos.mpr ⟨c,yes⟩
    simp only [yes,mark.mp yes,and_true,base,load,drop]
    omega
  · have absent : y-v c∉A c := fun h => yes (mark.mpr h)
    simp [yes,absent]

theorem inc_zero (A : K → Finset K) (v : K → K) (c : K) : inc A v c 0=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have z := (mem_filter.mp (mem_filter.mp hy).1).2
  have pos := card_pos.mpr ⟨c,(mem_filter.mp hy).2⟩
  change (row A univ v y).card=0 at z
  omega

theorem inc_le (A : K → Finset K) (v : K → K) (c : K) (k : ℕ) :
    inc A v c k ≤ (level (load A v) k).card := card_filter_le _ _

theorem base_count (A : K → Finset K) (v : K → K) (c : K) (k : ℕ) :
    (level (base A v c) k).card=(level (load A v) k).card-inc A v c k+inc A v c (k+1) := by
  have orig : load A v=added (base A v c) (A c) (v c) := by
    funext y
    simpa [load,added] using row_update A v c (v c) y
  cases k with
  | zero =>
    have h := zero_transition (base A v c) (A c) (v c)
    rw [←orig,original_hits] at h
    rw [inc_zero]
    omega
  | succ k =>
    have h := succ_transition (base A v c) (A c) (v c) k
    rw [←orig,original_hits,original_hits] at h
    have le := inc_le A v c (k+1)
    omega

/-- Sum the number of hit rows over a selected set of old loads. -/
theorem hits_levels (r : K → ℕ) (I : Finset ℕ) (A : Finset K) (t : K) :
    (∑ k∈I, hits (level r k) A t)=hits (univ.filter (fun y => r y∈I)) A t := by
  classical
  let Q := univ.filter (fun y : K => y-t∈A)
  have by_level (k : ℕ) : hits (level r k) A t=(Q.filter (fun y => r y=k)).card := by
    apply congrArg Finset.card
    ext y
    simp [Q,level,and_comm]
  have by_set : hits (univ.filter (fun y => r y∈I)) A t=(Q.filter (fun y => r y∈I)).card := by
    apply congrArg Finset.card
    ext y
    simp [Q,and_comm]
  simp_rw [by_level]
  rw [by_set,sum_card_fiberwise_eq_card_filter]

omit [AddCommGroup K] [DecidableEq K] in
/-- The same grouping without a marked column. -/
theorem card_levels (r : K → ℕ) (I : Finset ℕ) :
    (∑ k∈I,(level r k).card)=(univ.filter (fun y => r y∈I)).card := by
  apply sum_card_fiberwise_eq_card_filter

theorem hits_total (r : K → ℕ) (I : Finset ℕ) (A : Finset K) (t : K)
    (cover : ∀ y, r y∈I) : (∑ k∈I, hits (level r k) A t)=A.card := by
  rw [hits_levels,filter_true_of_mem (fun y _ => cover y)]
  change (univ.filter (fun y => y-t∈A)).card=A.card
  have eq : univ.filter (fun y => y-t∈A)=A.map (Equiv.addRight t).toEmbedding := by
      ext y
      simp only [mem_filter,mem_univ,true_and,mem_map,Equiv.toEmbedding_apply]
      change y-t∈A ↔ ∃x∈A,x+t=y
      constructor
      · intro h; exact ⟨y-t,h,sub_add_cancel y t⟩
      · rintro ⟨x,h,rfl⟩; simpa using h
  simp [eq]

/-- Counting physical incidences on one load level by columns or by rows. -/
theorem column_sum (A : K → Finset K) (v : K → K) (C : Finset K)
    (inside : ∀ y, row A univ v y ⊆ C) (k : ℕ) :
    (∑ c∈C, inc A v c k)=k*(level (load A v) k).card := by
  classical
  unfold inc
  simp only [card_filter]
  rw [sum_comm]
  calc
    _ = ∑ y∈level (load A v) k, k := by
      apply sum_congr rfl
      intro y hy
      rw [←card_filter]
      have eq : C.filter (fun c => c∈row A univ v y) = row A univ v y := by
        ext c
        exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨inside y h,h⟩⟩
      rw [eq]
      exact (mem_filter.mp hy).2
    _ = _ := by simp [Nat.mul_comm]

/-- The mean and optimality imply the arithmetic lower bound on singleton
incidences needed by the finite column certificate. -/
theorem singleton_capacity (A : K → Finset K) (v : K → K) (c : K)
    (opt : ∀ w : K → K, (level (load A v) 0).card ≤ (level (load A w) 0).card) :
    (A c).card*(level (load A v) 0).card ≤
      (Fintype.card K - (A c).card)*inc A v c 1 := by
  classical
  let E := level (base A v c) 0
  let s := (A c).card
  let f := (level (load A v) 0).card
  let u := inc A v c 1
  have cap : s ≤ Fintype.card K := card_le_univ _
  have es : E.card=f+u := by simpa [E,f,u,inc_zero] using base_count A v c 0
  have at_old : hits E (A c) (v c)=u := original_hits A v c 0
  have each (t : K) : hits E (A c) t ≤ u := (optimal_hits A v c t opt).trans at_old.le
  have b : (∑ t : K,hits E (A c) t)≤∑ _t : K,u := sum_le_sum (fun t _ => each t)
  rw [sum_hits,es] at b
  simp only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at b
  change (f+u)*s ≤ Fintype.card K*u at b
  change s*f≤(Fintype.card K-s)*u
  have eq := Nat.sub_add_cancel cap
  have prod := congrArg (fun x => x*u) eq
  simp only [Nat.add_mul] at prod
  nlinarith only [b,prod]

end ToroidalSide40Incidence

namespace ToroidalSide42Profiles

def cost (l : List ℕ) := (l.map (·-1)).sum

def safe (used : ℕ) : List ℕ → Bool
  | [] => true
  | k::xs => decide (k*used<42) && safe (used+k) xs

def eleven : List (List ℕ) := [[7,6]]

def twelve : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,2,2],[3,2,2,2,2,2,2,2,2,2,2],[7,6,2],[3,3,3,3,3,3],[5,3,3,3,3],[4,4,3,3,3],[4,4,4,4],[7,4,4],[6,5,4],[5,5,5],[9,5],[8,6],[7,7]]

private def good (l : List ℕ) := if l.Pairwise (·≥·) then
    safe 0 l || decide ((cost l=11 ∧ l∈eleven) ∨ (cost l=12 ∧ l∈twelve)) else true

/-- The next row spends `k+1` units of the remaining excess and has `k+2` marks. -/
private def audit : ℕ → ℕ → List ℕ → Bool
  | 0, _, acc => good acc.reverse
  | f+1, budget, acc => good acc.reverse && (List.range budget).all fun k =>
      audit f (budget-(k+1)) ((k+2)::acc)

private theorem audited : audit 12 12 []=true := by decide +kernel

private theorem complete (l acc : List ℕ) (fuel budget : ℕ) (len : l.length ≤ fuel)
    (small : ∀ x∈l, 2 ≤ x) (total : cost l ≤ budget) (ok : audit fuel budget acc=true) :
    good (acc.reverse++l)=true := by
  induction l generalizing acc fuel budget with
  | nil =>
    cases fuel with
    | zero => simpa [audit] using ok
    | succ f => simpa using (Bool.and_eq_true_iff.mp ok).1
  | cons a l ih =>
    cases fuel with
    | zero => simp at len
    | succ f =>
      have ha : 2 ≤ a := small a (by simp)
      change a-1+cost l ≤ budget at total
      have steps := (Bool.and_eq_true_iff.mp ok).2
      have next := List.all_eq_true.mp steps (a-2) (List.mem_range.mpr (by omega))
      rw [show a-2+2=a by omega] at next
      have result := ih (a::acc) f (budget-(a-2+1)) (by simpa using len)
        (fun x hx => small x (by simp [hx])) (by omega) next
      simpa [List.reverse_cons,List.append_assoc] using result

/-- List all failures of descending greedy placement through excess twelve. -/
theorem classify (l : List ℕ) (small : ∀ x∈l, 2 ≤ x) (sorted : l.Pairwise (·≥·))
    (total : cost l ≤ 12) : safe 0 l=true ∨ ((cost l=11 ∧ l∈eleven) ∨ (cost l=12 ∧ l∈twelve)) := by
  have pos (x : ℕ) (hx : x∈l.map (·-1)) : 1 ≤ x := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have := small a ha
    omega
  have len : l.length ≤ 12 := by
    have b := List.length_le_sum_of_one_le (l.map (·-1)) pos
    simp only [List.length_map] at b
    exact b.trans total
  have result := complete l [] 12 12 len small total audited
  change good l=true at result
  unfold good at result
  rw [if_pos sorted] at result
  exact (Bool.or_eq_true_iff.mp result).imp_right of_decide_eq_true

/-- Size of the forbidden difference set when both shapes come from w columns. -/
def bill (w a b : ℕ) := a*b-(a+b-w-1)

def shared (w : ℕ) (prior : List ℕ) : List ℕ → Bool
  | [] => true
  | k::ks => decide ((prior.map (bill w k)).sum<42) && shared w (k::prior) ks

/-- Pairs of minimum possible support size and remaining size-twelve profile. -/
def hard12 : List (ℕ×List ℕ) := [
  (3,[2,2,2,2,2,2,2,2,2,2,2,2]),
  (4,[3,2,2,2,2,2,2,2,2,2,2]),
  (5,[3,3,3,3,3,3]),
  (7,[5,3,3,3,3]),
  (6,[4,4,3,3,3]),
  (5,[4,4,4,4]),
  (8,[7,4,4]),
  (8,[6,5,4]),
  (5,[5,5,5]),
  (8,[8,6]),
  (7,[7,7])]

def listed (w : ℕ) (r : List ℕ) := hard12.any (fun e=> decide (e.1 ≤ w ∧ r=e.2))

private theorem by_width :
    ((List.range 15).all fun w => eleven.all (fun r =>
      decide (¬∀k∈r,k ≤ w) || shared w [] r || decide (r=[7,6] ∧ 12 ≤ w)))=true ∧
    ((List.range 10).all fun w => twelve.all (fun r =>
      decide (¬∀k∈r,k ≤ w) || shared w [] r || listed w r))=true := by decide +kernel

/-- After the geometric six-sevens improvement, descending greedy placement
leaves one eleven-excess list and eleven twelve-excess lists. -/
theorem classify_width (w : ℕ) (r : List ℕ) (small : ∀k∈r,2 ≤ k)
    (sort : r.Pairwise (·≥·)) (cap : ∀k∈r,k ≤ w) (total : cost r ≤ 12)
    (width11 : 11 ≤ cost r → w ≤ 14) (width12 : 12 ≤ cost r → w ≤ 9) :
    safe 0 r=true ∨ shared w [] r=true ∨
      (cost r=11 ∧ r=[7,6] ∧ 12 ≤ w) ∨ (cost r=12 ∧ listed w r=true) := by
  rcases classify r small sort total with ready | ⟨f,h⟩ | ⟨f,h⟩
  · exact Or.inl ready
  · have lim := width11 (by omega)
    have ok := List.all_eq_true.mp (List.all_eq_true.mp by_width.1 w (List.mem_range.mpr (by omega))) r h
    have no : decide (¬∀k∈r,k ≤ w)=false := decide_eq_false (fun h => h cap)
    have split : shared w [] r=true ∨ (r=[7,6] ∧ 12 ≤ w) := by simpa only [no,Bool.false_or,Bool.or_eq_true_iff,decide_eq_true_eq] using ok
    exact Or.inr (split.imp_right (fun b => Or.inl ⟨f,b⟩))
  · have lim := width12 (by omega)
    have ok := List.all_eq_true.mp (List.all_eq_true.mp by_width.2 w (List.mem_range.mpr (by omega))) r h
    have no : decide (¬∀k∈r,k ≤ w)=false := decide_eq_false (fun h => h cap)
    have split : shared w [] r=true ∨ listed w r=true := by simpa only [no,Bool.false_or,Bool.or_eq_true_iff] using ok
    exact Or.inr (split.imp_right (fun b => Or.inr ⟨f,b⟩))

end ToroidalSide42Profiles

namespace ToroidalSide42Hist
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide42Profiles
abbrev K := Fin 42

/-- Cardinalities encoded as a dense vector, with zero outside its range. -/
def tab (q : ℕ) (f : ℕ → ℕ) := (List.range q).map f

theorem tab_at (q : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    (tab q f).getD k 0=if k < q then f k else 0 := by
  by_cases h : k < q
  · rw [if_pos h,List.getD_eq_getElem _ _ (by simpa [tab] using h)]
    simp [tab]
  · rw [if_neg h,List.getD_eq_default _ _ (by simpa [tab] using Nat.le_of_not_gt h)]

theorem tab_total (q : ℕ) (f : ℕ → ℕ) : (tab q f).sum=∑ k∈range q, f k := by
  have eq : (List.range q).toFinset=range q := by ext k; simp
  simpa only [tab,eq] using (List.sum_toFinset f (List.nodup_range (n:=q))).symm

theorem body_count (t : K → ℕ) (r : List ℕ)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ t y)).toList.map t)) (k : ℕ) (hk : 2 ≤ k) :
    r.count k=(level t k).card := by
  classical
  let S := univ.filter (fun y => 2 ≤ t y)
  have eq : S.filter (fun y => t y=k) = level t k := by
    ext y
    simp only [S,level,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun h => ⟨h ▸ hk,h⟩⟩
  rw [←eq,←show ((S.toList.toFinset.filter (fun y => t y=k)).card)=(S.filter (fun y => t y=k)).card by simp,
    S.nodup_toList.card_eq_countP,order.count_eq]
  change (S.toList.map t).count k=_
  simp [List.count,List.countP_map,Function.comp_def,Bool.beq_eq_decide_eq]

theorem body_mass (t : K → ℕ) (r : List ℕ)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ t y)).toList.map t)) :
    r.sum=∑ y∈univ.filter (fun y=>2 ≤ t y),t y := by
  let S := univ.filter (fun y => 2 ≤ t y)
  exact order.sum_eq.trans ((Multiset.sum_map_toList S.val t).trans (Finset.sum_map_val S t))

theorem singles_count (t : K → ℕ) (r : List ℕ)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ t y)).toList.map t)) (total : (∑ y,t y)=42) :
    (level t 1).card=42-r.sum := by
  have split (y : K) : (if t y=1 then 1 else 0)+(if 2 ≤ t y then t y else 0)=t y := by
    split_ifs <;> omega
  have all := sum_congr (s₁ := (univ : Finset K)) rfl (fun y _ => split y)
  rw [sum_add_distrib,←card_filter,←sum_filter,←body_mass t r order,total] at all
  change (univ.filter (fun y=>t y=1)).card=42-r.sum
  omega

theorem point_upper (t : K → ℕ) (r : List ℕ)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ t y)).toList.map t))
    (sorted : r.Pairwise (·≥·)) (non : r≠[]) (y : K) : t y ≤ r.headD 0 := by
  obtain ⟨a,l,rfl⟩ := List.exists_cons_of_ne_nil non
  have head := order.mem_iff.mp (List.mem_cons_self : a∈a::l)
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp head
  have lower : 2 ≤ a := eq ▸ (mem_filter.mp (mem_toList.mp hz)).2
  change t y ≤ a
  by_cases body : 2 ≤ t y
  · have hy := order.mem_iff.mpr (List.mem_map.mpr ⟨y,mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,body⟩),rfl⟩)
    rcases List.mem_cons.mp hy with h|h
    · omega
    · exact (List.pairwise_cons.mp sorted).1 _ h
  · omega

/-- Distinct occupied rows of the same column contribute at most one incidence
per body row, and each body row contributes at least one unit of excess. -/
theorem body_inc_bound (t : K → ℕ) (r : List ℕ)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ t y)).toList.map t)) :
    (univ.filter (fun y => 2 ≤ t y)).card ≤ cost r := by
  let S := univ.filter (fun y => 2 ≤ t y)
  have amt := (order.map (·-1)).sum_eq
  have e : cost r=∑ y∈S,(t y-1) := by
    unfold cost
    rw [amt,List.map_map]
    exact (Multiset.sum_map_toList S.val _).trans (Finset.sum_map_val S _)
  change S.card ≤ _
  rw [e]
  calc
    _ = ∑ _y∈S, 1 := by simp
    _ ≤ _ := sum_le_sum (fun y hy => by have := (mem_filter.mp hy).2; omega)

end ToroidalSide42Hist

namespace ToroidalSide42Counts

/-- The bound on the number of empty rows after the listed column sizes. -/
def bound (sizes : List ℕ) : ℕ := sizes.foldl (fun e s => e*(42-s)/42) 42

private def lastFirst (k : ℕ) (l : List ℕ) :=
  l.drop (l.length-k) ++ l.take (l.length-k)

private theorem lastFirst_perm (k : ℕ) (l : List ℕ) : (lastFirst k l).Perm l := by
  simpa only [lastFirst,List.take_append_drop] using
    (List.perm_append_comm (l₁ := l.drop (l.length-k)) (l₂ := l.take (l.length-k)))

/-- The only wide lists that can require the eleven-row bound. -/
def wide11 : List (List ℕ) := [[2,2,2,4,4,4,4,4,4,4,4,4],[2,3,3,3,3,3,3,3,3,3,3,10],[3,3,3,3,3,3,3,3,3,3,3,3,3,3],[3,3,3,3,3,3,3,3,3,3,3,3,6],[3,3,3,3,3,3,3,3,3,3,3,9],[3,3,3,3,3,3,3,3,3,3,6,6],[3,3,3,3,3,3,3,3,3,5,5,5]]

/-- The only lists with at least eight columns that can require the twelve-row bound. -/
def wide12 : List (List ℕ) := [[2,5,5,5,5,5,5,5,5],[2,5,5,5,5,5,5,10],[3,3,6,6,6,6,6,6],[4,5,5,5,5,5,5,8],[5,5,5,5,5,5,5,7],[5,5,5,5,5,5,6,6]]

def peak := List.replicate 6 7

def ceiling (sorted : List ℕ) : ℕ :=
  if sorted=peak then 13 else if sorted.length ≤ 7 ∨ sorted ∈ wide12 then 12
  else if sorted.length ≤ 11 ∨ sorted ∈ wide11 then 11 else 10

private def rankOrders : ℕ → List (List ℕ)
  | 8 => [[6,3,5,1,2,7,4,0],[3,4,7,0,6,2,5,1],[7,1,4,5,0,2,3,6],[2,7,5,1,6,4,0,3],[3,4,1,7,0,5,2,6],[7,3,6,2,1,5,4,0],[5,6,4,3,7,2,0,1],[0,2,3,5,4,6,1,7]]
  | 9 => [[6,2,8,4,0,7,5,1,3],[7,4,0,8,1,5,3,6,2],[7,4,8,5,3,2,0,1,6]]
  | 10 => [[6,9,4,0,5,7,1,8,3,2]]
  | 12 => [[11,7,8,1,4,2,9,10,6,0,5,3],[8,10,7,1,0,4,5,11,9,6,3,2],[11,3,6,4,2,0,8,7,9,5,10,1],[11,10,2,1,3,6,9,8,4,5,0,7],[2,11,7,1,10,0,6,4,3,5,8,9],[4,3,9,7,8,10,0,2,6,1,5,11],[3,8,9,0,10,1,5,7,6,4,11,2],[5,2,8,9,7,11,6,3,4,10,1,0],[5,10,3,2,0,6,4,8,11,7,9,1],[0,6,1,8,7,11,2,3,9,4,5,10],[8,10,3,6,1,11,7,5,4,2,0,9]]
  | 13 => [[9,12,8,3,2,0,10,11,4,7,6,1,5],[7,12,6,9,1,0,8,2,10,4,11,5,3],[3,2,6,11,5,1,8,0,7,9,4,10,12],[6,9,10,3,7,12,4,1,8,5,2,0,11],[8,12,4,6,1,0,5,7,9,3,2,11,10]]
  | 14 => [[2,12,7,4,10,5,6,3,13,11,1,8,0,9],[10,12,2,9,11,1,7,0,6,4,3,8,5,13]]
  | _ => []

private def candidates (l : List ℕ) : List (List ℕ) :=
  (List.range l.length).flatMap (fun k => [lastFirst k l,lastFirst k l.reverse]) ++
    (rankOrders l.length).map (fun indices => indices.map (fun j => l[j]?.getD 0))

private def succeeds (l : List ℕ) :=
  let cap := ceiling l
  decide (bound (lastFirst 2 l) ≤ cap) || (decide (bound (lastFirst 1 l) ≤ cap) ||
    (candidates l).any (fun o => decide (bound o ≤ cap) && decide (o.Perm l)))

/-- Check sorted completions of a reversed prefix, keeping only parts at least `low`. -/
private def audit : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, total, acc => decide (total≠0) || succeeds acc.reverse
  | fuel+1, low, total, acc => (decide (total≠0) || succeeds acc.reverse) &&
      (List.range (total+1-low)).all fun k =>
        audit fuel (low+k) (total-(low+k)) ((low+k)::acc)

private theorem split_positive {f low total : ℕ} {acc : List ℕ} (positive : 0 < total)
    (children : ∀ c, low ≤ c → c ≤ total → audit f c (total-c) (c::acc)=true) :
    audit (f+1) low total acc=true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by simp [ne_of_gt positive],List.all_eq_true.mpr ?_⟩
  intro k hk
  have hi := List.mem_range.mp hk
  exact children (low+k) (by omega) (by omega)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222222222 : audit 32 2 22 [2,2,2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_222222222 : audit 33 2 24 [2,2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  · exact prefix_2222222222
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22222222 : audit 34 2 26 [2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  · exact prefix_222222222
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222222 : audit 35 2 28 [2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  · exact prefix_22222222
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222223 : audit 35 3 27 [3,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_222222 : audit 36 2 30 [2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  · exact prefix_2222222
  · exact prefix_2222223
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_222223 : audit 36 3 29 [3,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22222 : audit 37 2 32 [2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  · exact prefix_222222
  · exact prefix_222223
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_222233 : audit 36 3 28 [3,3,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22223 : audit 37 3 31 [3,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  · exact prefix_222233
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222 : audit 38 2 34 [2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  · exact prefix_22222
  · exact prefix_22223
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_222333 : audit 36 3 27 [3,3,3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22233 : audit 37 3 30 [3,3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  · exact prefix_222333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2223 : audit 38 3 33 [3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  · exact prefix_22233
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2224 : audit 38 4 32 [4,2,2,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_222 : audit 39 2 36 [2,2,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  · exact prefix_2222
  · exact prefix_2223
  · exact prefix_2224
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22333 : audit 37 3 29 [3,3,3,2,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2233 : audit 38 3 32 [3,3,2,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  · exact prefix_22333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_223 : audit 39 3 35 [3,2,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  · exact prefix_2233
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_224 : audit 39 4 34 [4,2,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22 : audit 40 2 38 [2,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  · exact prefix_222
  · exact prefix_223
  · exact prefix_224
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_23333 : audit 37 3 28 [3,3,3,3,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2333 : audit 38 3 31 [3,3,3,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  · exact prefix_23333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_233 : audit 39 3 34 [3,3,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  · exact prefix_2333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_234 : audit 39 4 33 [4,3,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_23 : audit 40 3 37 [3,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  · exact prefix_233
  · exact prefix_234
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_244 : audit 39 4 32 [4,4,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_24 : audit 40 4 36 [4,2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  · exact prefix_244
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2 : audit 41 2 40 [2]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  · exact prefix_22
  · exact prefix_23
  · exact prefix_24
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_33333 : audit 37 3 27 [3,3,3,3,3]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_3333 : audit 38 3 30 [3,3,3,3]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  · exact prefix_33333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_333 : audit 39 3 33 [3,3,3]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  · exact prefix_3333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_334 : audit 39 4 32 [4,3,3]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_33 : audit 40 3 36 [3,3]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  · exact prefix_333
  · exact prefix_334
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_34 : audit 40 4 35 [4,3]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_3 : audit 41 3 39 [3]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  · exact prefix_33
  · exact prefix_34
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_44 : audit 40 4 34 [4,4]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_4 : audit 41 4 38 [4]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  · exact prefix_44
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_5 : audit 41 5 37 [5]=true := by
  apply split_positive (by decide)
  intro c low high
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem branch (s : ℕ) (lo : 2 ≤ s) (hi : s ≤ 42) :
    audit 41 s (42-s) [s]=true := by
  interval_cases s
  · exact prefix_2
  · exact prefix_3
  · exact prefix_4
  · exact prefix_5
  all_goals decide +kernel

private theorem audited : audit 42 2 42 [] = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨rfl,List.all_eq_true.mpr ?_⟩
  intro k hk
  have lim := List.mem_range.mp hk
  exact branch (2+k) (by omega) (by omega)

private theorem audit_complete (l acc : List ℕ) (fuel low : ℕ) (len : l.length ≤ fuel)
    (pos : 0 < low) (parts : ∀ x∈l, low ≤ x) (sorted : l.Pairwise (·≤·))
    (ok : audit fuel low l.sum acc = true) : succeeds (acc.reverse++l) = true := by
  induction l generalizing acc fuel low with
  | nil =>
    cases fuel with
    | zero => simpa [audit] using ok
    | succ f => simpa using (Bool.and_eq_true_iff.mp ok).1
  | cons a l ih =>
    cases fuel with
    | zero => simp at len
    | succ f =>
      have ha : low ≤ a := parts a (by simp)
      have steps := (Bool.and_eq_true_iff.mp ok).2
      have reach : a-low∈List.range (a+l.sum+1-low) := List.mem_range.mpr (by omega)
      have next := List.all_eq_true.mp steps (a-low) reach
      change audit f (low+(a-low)) (a+l.sum-(low+(a-low))) ((low+(a-low))::acc)=true at next
      rw [show low+(a-low)=a by omega,Nat.add_sub_cancel_left] at next
      have hs := List.pairwise_cons.mp sorted
      have result := ih (a::acc) f a (by simpa using len) (by omega) hs.1 hs.2 next
      simpa [List.reverse_cons,List.append_assoc] using result

/-- The exceptional thirteen bound forces six seven-mark columns. A geometric
improvement to twelve in that case completes the vertical reduction. -/
theorem choose (l : List ℕ) (sum : l.sum=42) (parts : ∀ x∈l, 2 ≤ x) :
    ∃ o c : List ℕ, o.Perm l ∧ c.Perm l ∧ bound o ≤ 13 ∧
      (11 ≤ bound o → c.length ≤ 11 ∨ c∈wide11) ∧
      (12 ≤ bound o → c.length ≤ 7 ∨ c∈wide12) ∧ (13 ≤ bound o → c=peak) := by
  let sorted := l.mergeSort (fun a b => decide (a ≤ b))
  have perm : sorted.Perm l := List.mergeSort_perm _ _
  have ss : sorted.sum=42 := perm.sum_eq.trans sum
  have ps (x : ℕ) (hx : x∈sorted) : 2 ≤ x := parts x (perm.mem_iff.mp hx)
  have len : sorted.length ≤ 42 := (List.length_le_sum_of_one_le sorted
    (fun x hx => (by omega : 1 ≤ 2).trans (ps x hx))).trans_eq ss
  have order : sorted.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) l
  have check := audit_complete sorted [] 42 2 len (by decide) ps order (by simpa [ss] using audited)
  change succeeds sorted=true at check
  have plant : ∃ o, o.Perm sorted ∧ bound o ≤ ceiling sorted := by
    rcases Bool.or_eq_true_iff.mp check with yes|rest
    · exact ⟨_, lastFirst_perm 2 sorted, of_decide_eq_true yes⟩
    rcases Bool.or_eq_true_iff.mp rest with yes|other
    · exact ⟨_, lastFirst_perm 1 sorted, of_decide_eq_true yes⟩
    obtain ⟨o,_,yes⟩ := List.any_eq_true.mp other
    obtain ⟨fits,valid⟩ := Bool.and_eq_true_iff.mp yes
    exact ⟨o, of_decide_eq_true valid, of_decide_eq_true fits⟩
  obtain ⟨o,po,limit⟩ := plant
  refine ⟨o,sorted,po.trans perm,perm,?_⟩
  unfold ceiling at limit
  split at limit
  next h =>
    have size : sorted.length=6 := by simp [h,peak]
    exact ⟨limit,fun _ => Or.inl (by omega),fun _ => Or.inl (by omega),fun _ => h⟩
  next h =>
    split at limit
    next fits =>
      have short : sorted.length ≤ 11 := by
        rcases fits with little|listed
        · omega
        · have test : wide12.all (fun x => decide (x.length ≤ 11))=true := by decide
          exact of_decide_eq_true (List.all_eq_true.mp test sorted listed)
      exact ⟨by omega,fun _ => Or.inl short,fun _ => fits,by omega⟩
    next h12 =>
      split at limit
      next fits => exact ⟨by omega,fun _ => fits,by omega,by omega⟩
      next h11 => exact ⟨by omega,by omega,by omega,by omega⟩

end ToroidalSide42Counts

namespace ToroidalSide42Numeric
open ToroidalSide42Profiles

/-- Pack two equal final shapes after a shared-support greedy prefix.
Four and nine are not subgroup orders on a board of size 42. -/
def twoLast (w : ℕ) (r : List ℕ) :=
  match r.reverse with
  | k::j::others => decide (k=j ∧ ((k=2 ∧ others.sum ≤ 19) ∨ (k=3 ∧ others.sum ≤ 11))) &&
      shared w [] others.reverse
  | _ => false

def target (w : ℕ) (r : List ℕ) : Bool :=
  safe 0 r || decide (w < r.headD 0) || shared w [] r ||
  decide (r.length ≤ 12 ∧ r.all (·≤2)) ||
  decide (r=List.replicate 6 3) ||
  decide (w ≤ 5 ∧ r.length ≤ 4 ∧ r.all (·≤4)) || twoLast w r

structure Plan where
  id : ℕ
  width : ℕ
  rows : List ℕ
  watch : List ℕ
  limits : List (ℕ×ℕ)
  deriving DecidableEq, Repr

def Plan.sizes (p : Plan) := p.limits.map Prod.fst
def Plan.limit (p : Plan) (s : ℕ) := (p.limits.lookup s).getD 0
def Plan.demand (p : Plan) := (p.watch.map fun k => k*p.rows.count k).sum

def plans : List Plan := [
  ⟨0,7,[4,4,4,4],[4],[(2,0),(3,0),(4,0),(5,1),(6,1),(7,1),(8,2),(9,4),(10,4),(11,4),(12,4),(13,4),(14,4),(15,4),(16,4),(17,4),(18,4),(19,4),(20,4),(21,4),(22,4),(23,4),(24,4),(25,2),(26,2),(27,2),(28,2),(29,0),(30,0)]⟩,
  ⟨1,7,[5,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,1),(7,1),(8,1),(9,1),(10,3),(11,3),(12,3),(13,3),(14,3),(15,3),(16,3),(17,3),(18,3),(19,3),(20,3),(21,3),(22,3),(23,3),(24,3),(25,1),(26,1),(27,1),(28,1),(29,0),(30,0)]⟩,
  ⟨2,7,[7,7],[7],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,2),(11,2),(12,2),(13,2),(14,2),(15,2),(16,2),(17,2),(18,2),(19,2),(20,2),(21,2),(22,2),(23,2),(24,2),(25,0),(26,0),(27,0),(28,0),(29,0),(30,0)]⟩,
  ⟨3,6,[4,4,4,4],[4],[(2,0),(3,0),(4,0),(5,1),(6,1),(7,1),(8,2),(9,4),(10,4),(11,4),(12,4),(13,4),(14,4),(15,4),(16,4),(17,4),(18,4),(19,4),(20,4),(21,4),(22,4),(23,4),(24,4),(25,1),(26,1),(27,1),(28,0),(29,0),(30,0),(31,0),(32,0)]⟩,
  ⟨4,6,[5,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,1),(7,1),(8,1),(9,1),(10,3),(11,3),(12,3),(13,3),(14,3),(15,3),(16,3),(17,3),(18,3),(19,3),(20,3),(21,3),(22,3),(23,3),(24,3),(25,1),(26,1),(27,1),(28,1),(29,0),(30,0),(31,0),(32,0)]⟩,
  ⟨5,5,[5,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,1),(9,1),(10,3),(11,3),(12,3),(13,3),(14,3),(15,3),(16,3),(17,3),(18,3),(19,3),(20,3),(21,3),(22,3),(23,3),(24,3),(25,0),(26,0),(27,0),(28,0),(29,0),(30,0),(31,0),(32,0),(33,0),(34,0)]⟩,
  ⟨6,12,[7,6],[7],[(2,0),(3,0),(4,0),(5,0),(6,0),(9,1),(10,1)]⟩,
  ⟨7,9,[4,4,4,4],[4],[(2,0),(5,1)]⟩,
  ⟨8,9,[7,4,4],[7],[(2,0),(5,0)]⟩,
  ⟨9,9,[6,5,4],[6],[(2,0),(5,0)]⟩,
  ⟨10,9,[5,5,5],[5],[(2,0),(5,0)]⟩,
  ⟨11,9,[8,6],[8],[(2,0),(5,0)]⟩,
  ⟨12,9,[7,7],[7],[(2,0),(5,0)]⟩,
  ⟨13,8,[4,4,4,4],[4],[(2,0),(3,0),(4,0),(5,1),(6,1),(7,1),(8,2),(10,4)]⟩,
  ⟨14,8,[7,4,4],[7],[(2,0),(3,0),(4,0),(5,0),(6,1),(7,1),(8,1),(10,1)]⟩,
  ⟨15,8,[6,5,4],[5,6],[(2,0),(3,0),(4,0),(5,0),(6,1),(7,1),(8,1),(10,2)]⟩,
  ⟨16,8,[5,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,1),(7,1),(8,1),(10,3)]⟩,
  ⟨17,8,[8,6],[8],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,1),(10,1)]⟩,
  ⟨18,8,[7,7],[7],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,1),(10,2)]⟩,
  ⟨19,14,[7,6],[7],[(3,0)]⟩,
  ⟨20,13,[7,6],[7],[(3,0),(6,0)]⟩]

theorem plan_rows (p : Plan) (hp : p∈plans) : p.rows≠[] ∧ (∀k∈p.watch, 2 ≤ k) := by
  have all : plans.all (fun q => decide (q.rows≠[] ∧ ∀k∈q.watch,2 ≤ k))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all p hp)

private def hints : ℕ → List ((ℕ×ℕ)×List ℕ×ℕ)
  | 0 => [((2,1),[3],1),((3,1),[3,4],2),((3,2),[3],1),((4,1),[3,4],3),((4,2),[3],1),((5,2),[3],1),((5,3),[3],1),((6,2),[3],2),((6,3),[3],1),((6,4),[3],1),((7,2),[3],2),((7,3),[3],1),((7,4),[3],1),((8,3),[3],1),((8,4),[3],1),((25,3),[3],2),((25,4),[3],1),((26,3),[3],2),((26,4),[3],1),((27,3),[3],1),((27,4),[3],1),((28,3),[3],1),((28,4),[3],1)]
  | 1 => [((2,1),[4],1),((3,1),[4,5],2),((3,2),[4],1),((4,1),[4,5],3),((4,2),[4],1),((5,1),[4,5],4),((5,2),[4],1),((5,3),[4],1),((6,2),[4],2),((6,3),[4],1),((7,2),[4],2),((7,3),[4],1),((8,2),[4],2),((8,3),[4],1),((9,2),[4],2),((9,3),[4],1),((25,2),[4],3),((25,3),[4],2),((26,2),[4],3),((26,3),[4],2),((27,2),[4],2),((27,3),[4],1),((28,2),[4],2),((28,3),[4],1),((29,2),[4],1)]
  | 2 => [((2,1),[6],1),((3,1),[6],2),((3,2),[6],1),((4,1),[6],2),((4,2),[6],1),((5,1),[6],3),((5,2),[6],1),((6,1),[6],4),((6,2),[6],2),((7,1),[6],4),((7,2),[6],2),((8,1),[6],5),((8,2),[6],2),((9,1),[6],5),((9,2),[6],2),((25,1),[6],7),((25,2),[6],3),((26,1),[6],6),((26,2),[6],3),((27,1),[6],5),((27,2),[6],2),((28,1),[6],4),((28,2),[6],2),((29,1),[6],2),((29,2),[6],1)]
  | 3 => [((2,1),[3],1),((3,1),[3],2),((3,2),[3],1),((4,1),[3],2),((4,2),[3],1),((5,2),[3],1),((5,3),[3],1),((6,2),[3],2),((6,3),[3],1),((6,4),[3],1),((7,2),[3],2),((7,3),[3],1),((7,4),[3],1),((8,3),[3],1),((8,4),[3],1),((25,2),[3],3),((25,3),[3],2),((25,4),[3],1),((26,2),[3],3),((26,3),[3],2),((26,4),[3],1),((27,2),[3],2),((27,3),[3],1),((27,4),[3],1),((28,2),[3],2),((28,3),[3],1),((28,4),[3],1)]
  | 4 => [((2,1),[4],1),((3,1),[4,5],2),((3,2),[4],1),((4,1),[4,5],3),((4,2),[4],1),((5,1),[4,5],4),((5,2),[4],1),((5,3),[4],1),((6,2),[4],2),((6,3),[4],1),((7,2),[4],2),((7,3),[4],1),((8,2),[4],2),((8,3),[4],1),((9,2),[4],2),((9,3),[4],1),((25,2),[4],3),((25,3),[4],2),((26,2),[4],3),((26,3),[4],2),((27,2),[4],2),((27,3),[4],1),((28,2),[4],2),((28,3),[4],1),((29,2),[4],1)]
  | 5 => [((2,1),[4],1),((3,1),[4],2),((3,2),[4],1),((4,1),[4],2),((4,2),[4],1),((5,1),[4],3),((5,2),[4],1),((5,3),[4],1),((6,1),[4],4),((6,2),[4],2),((6,3),[4],1),((7,1),[4],4),((7,2),[4],2),((7,3),[4],1),((8,2),[4],2),((8,3),[4],1),((9,2),[4],2),((9,3),[4],1),((25,1),[4],7),((25,2),[4],3),((25,3),[4],2),((26,1),[4],6),((26,2),[4],3),((26,3),[4],2),((27,1),[4],5),((27,2),[4],2),((27,3),[4],1),((28,1),[4],4),((28,2),[4],2),((28,3),[4],1),((29,2),[4],1)]
  | 6 => [((2,1),[6],1),((3,1),[6],2),((3,9),[5],1),((4,1),[6],3),((4,9),[5],1),((5,1),[6],3),((5,9),[5],2),((6,1),[6],4),((6,9),[5],3)]
  | 7 => [((2,1),[3],1),((5,2),[3],1),((5,3),[3],1)]
  | 8 => [((2,1),[4,6],1),((5,1),[4,6],4),((5,513),[3],2),((5,1025),[3],1)]
  | 9 => [((2,1),[4,5],1),((5,1),[4,5],4),((5,9),[4],2),((5,65),[3],2),((5,73),[3],1)]
  | 10 => [((2,1),[4,5],1),((5,1),[4,5],4),((5,2),[4],2),((5,3),[4],1)]
  | 11 => [((2,1),[6,7],1),((5,1),[6,7],3),((5,65),[5],2)]
  | 12 => [((2,1),[6,7],1),((5,1),[6,7],3),((5,2),[6],1)]
  | 13 => [((2,1),[3],1),((3,1),[3,4],2),((3,2),[3],1),((4,1),[3,4],3),((4,2),[3],1),((5,2),[3],1),((5,3),[3],1),((6,2),[3],2),((6,3),[3],1),((6,4),[3],1),((7,2),[3],2),((7,3),[3],1),((7,4),[3],1),((8,3),[3],1),((8,4),[3],1)]
  | 14 => [((2,1),[4,6],1),((3,1),[4,6],2),((3,513),[3],1),((4,1),[4,6],3),((4,513),[3],1),((5,1),[4,6],4),((5,513),[3],2),((5,1025),[3],1)]
  | 15 => [((2,1),[4,5],1),((2,8),[4,6],1),((3,1),[4,5],2),((3,8),[4,6],2),((3,9),[4],1),((3,65),[3],1),((3,72),[3],1),((4,1),[4,5],3),((4,8),[4,6],3),((4,9),[4],1),((4,65),[3],1),((4,72),[3],1),((5,1),[4,5],4),((5,8),[4,6],4),((5,9),[4],2),((5,65),[3],2),((5,72),[3],2),((5,73),[3],1),((6,9),[4],3),((6,73),[3],2),((7,9),[4],4),((7,73),[3],2),((8,9),[4,5],2),((8,73),[3],3)]
  | 16 => [((2,1),[4,5],1),((3,1),[4,5],2),((3,2),[4],1),((4,1),[4,5],3),((4,2),[4],1),((5,1),[4,5],4),((5,2),[4],2),((5,3),[4],1),((6,2),[4],3),((6,3),[4],1),((7,2),[4],4),((7,3),[4],1),((8,2),[4,5],2),((8,3),[4],1)]
  | 17 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,65),[5],1),((4,1),[6,7],2),((4,65),[5],1),((5,1),[6,7],3),((5,65),[5],2),((6,1),[6,7],4),((6,65),[5],3),((7,1),[6,7],5),((7,65),[5],3)]
  | 18 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,2),[6],1),((4,1),[6,7],2),((4,2),[6],1),((5,1),[6,7],3),((5,2),[6],1),((6,1),[6,7],4),((6,2),[6],2),((7,1),[6,7],5),((7,2),[6],2),((8,2),[6],2)]
  | 19 => [((3,1),[6],2),((3,9),[5],1)]
  | 20 => [((3,1),[6],2),((3,9),[5],1),((6,1),[6],4),((6,9),[5],3)]
  | _ => []

/-- All bounded vectors, and bounded vectors with prescribed sum. -/
def box : List ℕ → List (List ℕ)
  | [] => [[]]
  | b::bs => (List.range (b+1)).flatMap (fun a => (box bs).map (a::·))

def vectors : List ℕ → ℕ → List (List ℕ)
  | [], t => if t=0 then [[]] else []
  | b::bs, t => (List.range (min b t+1)).flatMap (fun a =>
      (vectors bs (t-a)).map (a::·))

theorem mem_box_map {ι : Type*} (ks : List ι) (f g : ι → ℕ)
    (bounds : ∀ k∈ks, f k ≤ g k) : ks.map f ∈ box (ks.map g) := by
  induction ks with
  | nil => simp [box]
  | cons k ks ih =>
    simp only [List.map_cons,box,List.mem_flatMap,List.mem_range,List.mem_map]
    refine ⟨f k,by have := bounds k (by simp); omega,_,ih (fun j hj => bounds j (by simp [hj])),rfl⟩

theorem mem_vectors_map {ι : Type*} (ks : List ι) (f g : ι → ℕ)
    (bounds : ∀ k∈ks, f k ≤ g k) :
    ks.map f ∈ vectors (ks.map g) (ks.map f).sum := by
  induction ks with
  | nil => simp [vectors]
  | cons k ks ih =>
    simp only [List.map_cons,List.sum_cons,vectors,List.mem_flatMap,List.mem_range,List.mem_map]
    refine ⟨f k,by have := bounds k (by simp); omega,_,?_,rfl⟩
    simpa using ih (fun j hj => bounds j (by simp [hj]))

/-- Index 0 corresponds to old row size 2 in this list. -/
def body (r : List ℕ) := (List.range (r.headD 0-1)).map fun i => r.count (i+2)
def old (r : List ℕ) := [cost r,42-r.sum] ++ body r
def own (s : ℕ) (ix : List ℕ) := [0,s-ix.sum] ++ ix
def atLevels (ks v : List ℕ) := (ks.map (fun k => v.getD k 0)).sum

/-- The finite incidence conditions for one column in a placement with the most
occupied rows. The last two inequalities are the lower bounds on its singletons. -/
def eligible (p : Plan) (s : ℕ) (ix : List ℕ) : Prop :=
  ix.sum ≤ s ∧ s-ix.sum ≤ 42-p.rows.sum ∧ s-cost p.rows ≤ s-ix.sum ∧
  s*cost p.rows≤(42-s)*(s-ix.sum) ∧ p.limit s < atLevels p.watch (own s ix)
instance (p : Plan) (s : ℕ) (ix : List ℕ) : Decidable (eligible p s ix) := by unfold eligible; infer_instance

def base (r : List ℕ) (s : ℕ) (ix : List ℕ) :=
  let counts := old r
  let incident := own s ix
  (List.range counts.length).map fun k =>
    counts.getD k 0 - incident.getD k 0 + incident.getD (k+1) 0

def bounds (base : List ℕ) (sing : ℕ) := (List.range base.length).map fun k =>
  if k=0 then min sing (base.getD k 0) else base.getD k 0

def after (base h : List ℕ) := (List.range (base.length+1)).map fun k =>
  base.getD k 0 - h.getD k 0 + (if k=0 then 0 else h.getD (k-1) 0)

def shape (counts : List ℕ) := (List.range counts.length).reverse.flatMap fun k =>
  if 2 ≤ k then List.replicate (counts.getD k 0) k else []

def key (ix : List ℕ) := ix.foldl (fun a b => 8*a+b) 0
def witness (p : Plan) (s : ℕ) (ix : List ℕ) : List ℕ × ℕ :=
  let w := ((hints p.id).lookup (s,key ix)).getD ([],0)
  (w.1.dedup,w.2)

theorem witness_nodup (p : Plan) (s : ℕ) (ix : List ℕ) : (witness p s ix).1.Nodup :=
  List.nodup_dedup _

def score (s : ℕ) (B h M : List ℕ) (b : ℕ) : Prop :=
  s*(B.getD 0 0) + 42*b*atLevels M h ≤ 42*(h.getD 0 0) + s*b*atLevels M B
instance (s : ℕ) (B h M : List ℕ) (b : ℕ) : Decidable (score s B h M b) := by unfold score; infer_instance

private def localTest (p : Plan) (s : ℕ) := (box (body p.rows)).all fun ix =>
  if eligible p s ix then
    let B := base p.rows s ix
    let wb := witness p s ix
    (vectors (bounds B (s-ix.sum)) s).all fun h =>
      !decide (score s B h wb.1 wb.2) || target p.width (shape (after B h))
  else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_one (i : ℕ) (hi : i<21) :
    ((plans[i]?.getD ⟨0,0,[],[],[]⟩).sizes.all
      (localTest (plans[i]?.getD ⟨0,0,[],[],[]⟩)))=true := by
  interval_cases i <;> decide +kernel

private theorem local_checked : plans.all (fun p => p.sizes.all (localTest p))=true := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hp
  have h := check_one i (by simpa [plans] using hi)
  simpa [List.getElem?_eq_getElem hi,eq] using h

theorem local_shift (p : Plan) (hp : p∈plans) (s : ℕ) (hs : s∈p.sizes)
    (ix : List ℕ) (allowed : ix∈box (body p.rows)) (enough : eligible p s ix) :
    let B := base p.rows s ix
    let wb := witness p s ix
    ∀ h∈vectors (bounds B (s-ix.sum)) s,
      score s B h wb.1 wb.2 → target p.width (shape (after B h))=true := by
  have ok := List.all_eq_true.mp local_checked p hp
  have test := List.all_eq_true.mp ok s hs
  have step := List.all_eq_true.mp test ix allowed
  simp only [if_pos enough] at step
  dsimp only
  intro h hmem hscore
  have t := List.all_eq_true.mp step h hmem
  simpa [hscore] using t

end ToroidalSide42Numeric

namespace ToroidalSide42Vectors
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide42Hist
open ToroidalSide42Profiles ToroidalSide42Numeric
abbrev K := Fin 42

theorem level_vanish {t : K → ℕ} {k : ℕ} (small : ∀ y,t y < k) :
    (level t k).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have equ := (mem_filter.mp hy).2
  exact (small y).ne equ

theorem old_at (t : K → ℕ) (r : List ℕ)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ t y)).toList.map t))
    (total : (∑ y,t y)=42) (ex : cost r=(level t 0).card)
    (cap : ∀y,t y ≤ r.headD 0) (k : ℕ) :
    (old r).getD k 0=(level t k).card := by
  cases k with
  | zero => exact ex
  | succ k =>
    cases k with
    | zero => exact (singles_count t r order total).symm
    | succ k =>
      change (tab (r.headD 0-1) (fun i => r.count (i+2))).getD k 0=_
      rw [tab_at]
      split
      · exact body_count t r order _ (by omega)
      · exact (level_vanish (fun y => by have := cap y; omega)).symm

def ix (r : List ℕ) (A : K → Finset K) (v : K→K) (c : K) :=
  tab (r.headD 0-1) (fun j => inc A v c (j+2))

theorem ix_allowed (r : List ℕ) (A : K → Finset K) (v : K→K) (c : K)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ load A v y)).toList.map (load A v))) :
    ix r A v c ∈ box (body r) := by
  apply mem_box_map
  intro k _
  rw [body_count _ _ order _ (by omega)]
  exact inc_le A v c _

private theorem sum_range_offset (m : ℕ) (f : ℕ → ℕ) :
    (tab (m+2) f).sum=f 0 + f 1 + (tab m (fun j => f (j+2))).sum := by
  simp only [tab,List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons]
  simp [Function.comp_def,Nat.add_assoc]

theorem incidence_mass (r : List ℕ) (A : K → Finset K) (v : K→K) (c : K)
    (pos : 1 ≤ r.headD 0) (cap : ∀y,load A v y ≤ r.headD 0) :
    (A c).card = inc A v c 1+(ix r A v c).sum := by
  have val (y : K) : ToroidalSide40Reshift.base A v c y ≤ load A v y :=
    card_le_card (erase_subset _ _)
  let q := r.headD 0
  have full := hits_total (ToroidalSide40Reshift.base A v c) (range (q+1)) (A c) (v c)
    (fun y => mem_range.mpr (Nat.lt_succ_of_le ((val y).trans (cap y))))
  simp_rw [original_hits] at full
  have vanish : inc A v c (q+1)=0 := Nat.eq_zero_of_le_zero ((inc_le A v c _).trans
    (level_vanish (fun y => Nat.lt_succ_of_le (cap y))).le)
  rw [sum_range_succ,vanish,Nat.add_zero] at full
  have sq : (tab q (fun k => inc A v c (k+1))).sum=(A c).card := (tab_total _ _).trans full
  have succ : q=q-1+1 := by change r.headD 0=_; omega
  conv_lhs at sq => rw [succ]
  simp only [tab,List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map] at sq
  exact sq.symm

theorem own_at (r : List ℕ) (A : K → Finset K) (v : K→K) (c : K)
    (pos : 1 ≤ r.headD 0) (cap : ∀y,load A v y ≤ r.headD 0) (k : ℕ) :
    (own (A c).card (ix r A v c)).getD k 0=inc A v c k := by
  have full := incidence_mass r A v c pos cap
  cases k with
  | zero => exact (inc_zero A v c).symm
  | succ k =>
    cases k with
    | zero => change (A c).card-(ix r A v c).sum=inc A v c 1; omega
    | succ k =>
      change (tab _ _).getD k 0=inc A v c (k+2)
      rw [tab_at]
      split
      · rfl
      · exact (Nat.eq_zero_of_le_zero ((inc_le _ _ _ _).trans
          (level_vanish (fun y => by have := cap y; omega)).le)).symm

/-- The body incidences of one physical column never exceed the number of body rows. -/
theorem body_capacity (r : List ℕ) (A : K → Finset K) (v : K→K) (c : K)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ load A v y)).toList.map (load A v))) :
    (ix r A v c).sum ≤ cost r := by
  let q := r.headD 0-1
  let t := load A v
  let Src := (univ.filter (fun y=>2 ≤ t y)).filter (fun y=>c∈row A univ v y)
  have fibers (k : ℕ) : inc A v c (k+2)=(Src.filter (fun y=>t y-2=k)).card := by
    apply congrArg Finset.card
    ext y
    simp only [Src,inc,level,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨e,h⟩; exact ⟨⟨by change 2 ≤ load A v y; omega,h⟩,by change load A v y-2=k; omega⟩
    · rintro ⟨⟨b,h⟩,e⟩; exact ⟨by change t y=_; omega,h⟩
  calc
    _ = ∑ k∈range q, inc A v c (k+2) := tab_total _ _
    _ = (Src.filter (fun y=>t y-2∈range q)).card := by simp_rw [fibers]; apply sum_card_fiberwise_eq_card_filter
    _ ≤ Src.card := card_filter_le _ _
    _ ≤ _ := (card_filter_le _ _).trans (body_inc_bound t r order)

end ToroidalSide42Vectors

namespace ToroidalSide42Returned
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide42Hist ToroidalSide42Vectors
open ToroidalSide42Profiles
namespace N
export ToroidalSide42Numeric (body old own atLevels base after shape bounds score witness target Plan)
end N
abbrev K := Fin 42

def hitvec (q : ℕ) (f : K→ℕ) (S : Finset K) (t : K) :=
  tab q (fun k => hits (level f k) S t)

theorem base_at (r : List ℕ) (A : K → Finset K) (v : K→K) (c : K)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ load A v y)).toList.map (load A v)))
    (total : (∑y, load A v y)=42) (ex : cost r=(level (load A v) 0).card)
    (pos : 1 ≤ r.headD 0) (cap : ∀y,load A v y ≤ r.headD 0) (k : ℕ) :
    (N.base r (A c).card (ix r A v c)).getD k 0=(level (ToroidalSide40Reshift.base A v c) k).card := by
  have ol := old_at _ r order total ex cap
  have ow := own_at r A v c pos cap
  have size : (N.old r).length=r.headD 0+1 := by
    simp only [ToroidalSide42Numeric.old,ToroidalSide42Numeric.body,List.length_append,
      List.length_cons,List.length_nil,List.length_map,List.length_range]
    omega
  change (tab (N.old r).length _).getD k 0=_
  rw [tab_at]
  split
  · simp only [ol,ow]; exact (base_count A v c k).symm
  · apply Eq.symm
    apply level_vanish
    intro y
    have le : ToroidalSide40Reshift.base A v c y ≤ load A v y := card_le_card (erase_subset _ _)
    have := cap y
    omega

theorem actual_shift (f : K→ℕ) (S : Finset K) (B : List ℕ) (M : List ℕ) (b : ℕ)
    (nodup : M.Nodup) (cover : ∀y,f y < B.length)
    (base_ok : ∀k,B.getD k 0=(level f k).card) :
    ∃ t : K, N.score S.card B (hitvec B.length f S t) M b := by
  let E := level f 0
  let U := univ.filter (fun y => f y∈M.toFinset)
  obtain ⟨t,score⟩ := choose_score S E U b
  let h := hitvec B.length f S t
  have hv (k : ℕ) : h.getD k 0=hits (level f k) S t := by
    change (tab _ _).getD k 0=_
    rw [tab_at]
    split
    · rfl
    · have z : (level f k).card=0 := level_vanish (fun y => by have := cover y; omega)
      exact (Nat.eq_zero_of_le_zero ((card_filter_le _ _).trans z.le)).symm
  have hU : N.atLevels M h=hits U S t := by
    unfold ToroidalSide42Numeric.atLevels
    simp_rw [hv]
    rw [←List.sum_toFinset _ nodup]
    exact hits_levels _ _ _ _
  have bU : N.atLevels M B=U.card := by
    unfold ToroidalSide42Numeric.atLevels
    simp_rw [base_ok]
    rw [←List.sum_toFinset _ nodup]
    exact card_levels _ _
  refine ⟨t,?_⟩
  change S.card*B.getD 0 0+42*b*N.atLevels M h ≤ 42*h.getD 0 0+S.card*b*N.atLevels M B
  rw [base_ok,hv,hU,bU]
  simpa only [Fintype.card_fin] using score

theorem physical_hits (f : K→ℕ) (S : Finset K) (t : K) (B : List ℕ) (sing : ℕ)
    (cover : ∀y,f y < B.length) (base_ok : ∀k,B.getD k 0=(level f k).card)
    (empty_hits : hits (level f 0) S t ≤ sing) :
    hitvec B.length f S t∈ToroidalSide42Numeric.vectors (N.bounds B sing) S.card := by
  have h := ToroidalSide42Numeric.mem_vectors_map (List.range B.length) (fun k=>hits (level f k) S t)
    (fun k=>if k=0 then min sing (B.getD k 0) else B.getD k 0) (by
      intro k hk
      have less : hits (level f k) S t ≤ B.getD k 0 := (card_filter_le _ _).trans (base_ok k).ge
      split
      · next eq => subst k; exact Nat.le_min.mpr ⟨empty_hits,less⟩
      · exact less)
  have mass : (hitvec B.length f S t).sum=S.card := (tab_total _ _).trans
    (hits_total _ _ _ _ (fun y => mem_range.mpr (cover y)))
  change hitvec B.length f S t ∈ ToroidalSide42Numeric.vectors (N.bounds B sing) (hitvec B.length f S t).sum at h
  rwa [mass] at h

theorem after_at (f : K→ℕ) (S : Finset K) (t : K) (B : List ℕ)
    (cover : ∀ y,f y < B.length) (base_ok : ∀k,B.getD k 0=(level f k).card) (k : ℕ) :
    (N.after B (hitvec B.length f S t)).getD k 0=(level (added f S t) k).card := by
  let h := hitvec B.length f S t
  have hv (j : ℕ) : h.getD j 0=hits (level f j) S t := by
    change (tab _ _).getD j 0=_
    rw [tab_at]
    split
    · rfl
    · have z : (level f j).card=0 := level_vanish (fun y => by have := cover y; omega)
      exact (Nat.eq_zero_of_le_zero ((card_filter_le _ _).trans z.le)).symm
  change (tab (B.length+1) _).getD k 0=_
  rw [tab_at]
  split
  · next hk =>
    change B.getD k 0-h.getD k 0+(if k=0 then 0 else h.getD (k-1) 0)=_
    rw [base_ok,hv]
    cases k with
    | zero => have := zero_transition f S t; simp only [if_true,Nat.add_zero]; omega
    | succ k =>
      simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,hv]
      have := succ_transition f S t k
      have le : hits (level f (k+1)) S t ≤ (level f (k+1)).card := card_filter_le _ _
      omega
  · apply Eq.symm
    apply level_vanish
    intro y
    have := cover y
    unfold added
    split <;> omega

end ToroidalSide42Returned

namespace ToroidalSide42Reify
open Finset ToroidalSide40Reshift ToroidalSide42Hist
abbrev K := Fin 42

private def block (xs : List ℕ) (k : ℕ) := if 2 ≤ k then List.replicate (xs.getD k 0) k else []

private def expand (xs : List ℕ) (q : ℕ) := (List.range q).reverse.flatMap (block xs)

private theorem expand_succ (xs : List ℕ) (q : ℕ) :
    expand xs (q+1)=block xs q ++ expand xs q := by simp [expand,List.range_succ]

private theorem block_val (xs : List ℕ) {k a : ℕ} (ha : a∈block xs k) : a=k := by
  unfold block at ha
  split at ha
  · exact (List.mem_replicate.mp ha).2
  · simp at ha

private theorem in_expand (xs : List ℕ) {q a : ℕ} (ha : a∈expand xs q) : a < q := by
  obtain ⟨k,mem,hit⟩ := List.mem_flatMap.mp ha
  rw [block_val xs hit]
  exact List.mem_range.mp (List.mem_reverse.mp mem)

private theorem expand_sorted (xs : List ℕ) (q : ℕ) : (expand xs q).Pairwise (·≥·) := by
  induction q with
  | zero => simp [expand]
  | succ q ih =>
    rw [expand_succ,List.pairwise_append]
    refine ⟨?_,ih,?_⟩
    · unfold block; split <;> simp
    · intro a ha b hb
      rw [block_val xs ha]
      exact (in_expand xs hb).le

private theorem expand_count (xs : List ℕ) (q k : ℕ) :
    (expand xs q).count k=if 2 ≤ k ∧ k < q then xs.getD k 0 else 0 := by
  induction q with
  | zero => simp [expand]
  | succ q ih =>
    rw [expand_succ,List.count_append,ih]
    by_cases eq : q=k
    · subst q
      by_cases active : 2 ≤ k <;> simp [block,active]
    · have step : (2 ≤ k ∧ k < q+1) ↔ (2 ≤ k ∧ k < q) := by omega
      simp only [step]
      by_cases active : 2 ≤ q <;> simp [block,active,List.count_replicate,eq]

theorem shape_sorted (xs : List ℕ) : (ToroidalSide42Numeric.shape xs).Pairwise (·≥·) := expand_sorted xs _

theorem shape_order (xs : List ℕ) (t : K→ℕ) (ok : ∀k,xs.getD k 0=(level t k).card) :
    (ToroidalSide42Numeric.shape xs).Perm ((univ.filter (fun y=>2 ≤ t y)).toList.map t) := by
  let l := (univ.filter (fun y=>2 ≤ t y)).toList.map t
  change (expand xs xs.length).Perm l
  apply List.perm_iff_count.mpr
  intro k
  rw [expand_count]
  by_cases body : 2 ≤ k
  · rw [body_count t l (List.Perm.refl _) k body,←ok]
    by_cases inside : k < xs.length
    · simp [inside,body]
    · simp [inside]
  · have absent (h : k∈l) : False := by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      exact body (mem_filter.mp (mem_toList.mp hy)).2
    simp [body,List.count_eq_zero_of_not_mem absent]

end ToroidalSide42Reify

namespace ToroidalSide42Counts

/-- The six narrow lists for which the direct eleven-row bound is used
before choosing a new vertical shift. -/
def earlyLists : List (List ℕ) := [[2,2,2,9,9,9,9],[2,2,9,9,9,11],[2,2,9,9,10,10],[2,3,9,9,9,10],[2,4,9,9,9,9],[3,3,9,9,9,9]]

def early : Set (List ℕ) := { c | ∃p∈earlyLists, p.Perm c }

private def orders : List (List ℕ) := [[9,9,9,9,2,2,2],[9,9,2,11,9,2],[9,9,2,10,10,2],[9,9,9,3,10,2],[9,9,9,9,4,2],[9,9,9,3,3,9]]

private theorem low : earlyLists.all (fun p => orders.any fun u => decide (u.Perm p ∧ bound u ≤ 11))=true := by decide +kernel

theorem choose_refined (l : List ℕ) (sum : l.sum=42) (parts : ∀s∈l,2 ≤ s) :
    ∃ o c : List ℕ, o.Perm l ∧ c.Perm l ∧ bound o ≤ 13 ∧
      (11 ≤ bound o → c.length ≤ 11 ∨ c∈wide11) ∧
      (12 ≤ bound o → (c.length ≤ 7 ∨ c∈wide12) ∧ c∉early) ∧
      (13 ≤ bound o → c=peak) := by
  classical
  obtain ⟨o,c,po,pc,b,h11,h12,h13⟩ := choose l sum parts
  by_cases e : c∈early
  · obtain ⟨p,pm,dep⟩ := e
    obtain ⟨u,_,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp low p pm)
    obtain ⟨up,cap⟩ := of_decide_eq_true ok
    have len : earlyLists.all (fun t=>decide (t.length ≤ 11))=true := by decide
    have cp : c.length ≤ 11 := dep.length_eq ▸ of_decide_eq_true (List.all_eq_true.mp len p pm)
    exact ⟨u,c,up.trans (dep.trans pc),pc,by omega,fun _=>Or.inl cp,by omega,by omega⟩
  · exact ⟨o,c,po,pc,b,h11,fun h=>⟨h12 h,e⟩,h13⟩

end ToroidalSide42Counts

namespace ToroidalSide42Numeric
open ToroidalSide42Counts ToroidalSide42Profiles

def Plan.fits (p : Plan) (c r : List ℕ) : Prop :=
  p.width=c.length ∧ p.rows=r ∧ (∀s∈c,s∈p.sizes) ∧ (c.map p.limit).sum < p.demand
instance (p : Plan) (c r : List ℕ) : Decidable (p.fits c r) := by unfold Plan.fits; infer_instance

private def passes (c r : List ℕ) :=
  target c.length r || plans.any (fun p => decide (p.fits c r))

private theorem unpack {c r : List ℕ} (h : passes c r=true) :
    target c.length r=true ∨ ∃p∈plans,p.fits c r := by
  rcases Bool.or_eq_true_iff.mp h with yes|other
  · exact Or.inl yes
  obtain ⟨p,hp,ok⟩ := List.any_eq_true.mp other
  exact Or.inr ⟨p,hp,of_decide_eq_true ok⟩

private def narrowPlans := plans.take 6
private def narrowTest (p : Plan) (c : List ℕ) := decide (c∈earlyLists ∨
  ((∀s∈c,s∈p.sizes) ∧ (c.map p.limit).sum < p.demand))

/-- Fixed-length sorted partitions. The next part cannot exceed the
remaining sum divided by the number of remaining parts. -/
private def colLists : ℕ → ℕ → ℕ → List (List ℕ)
  | 0,_,total => if total=0 then [[]] else []
  | n+1,low,total => (List.range (total/(n+1)+1-low)).flatMap (fun k =>
      (colLists n (low+k) (total-(low+k))).map ((low+k)::·))

private theorem under (c : List ℕ) (a : ℕ) (le : ∀k∈c,a ≤ k) : a*c.length ≤ c.sum := by
  induction c with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun k h => le k (by simp [h]))
    have head := le x (by simp)
    simp only [List.length_cons,List.sum_cons,Nat.mul_succ]
    omega

private theorem col_mem (c : List ℕ) (low : ℕ) (order : c.Pairwise (·≤·))
    (parts : ∀s∈c,low ≤ s) : c∈colLists c.length low c.sum := by
  induction c generalizing low with
  | nil => simp [colLists]
  | cons x xs ih =>
    have lb := parts x (by simp)
    have ⟨gt,sorted⟩ := List.pairwise_cons.mp order
    have top : x≤(x+xs.sum)/(xs.length+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by
      have h:=under xs x gt
      simp only [Nat.mul_add,Nat.mul_one]
      omega)
    simp only [List.length_cons,List.sum_cons,colLists,List.mem_flatMap,List.mem_range,List.mem_map]
    refine ⟨x-low,by omega,xs,?_,by rw [show low+(x-low)=x by omega]⟩
    rw [show low+(x-low)=x by omega,Nat.add_sub_cancel_left]
    exact ih x sorted gt

private def planAt (i : ℕ) := plans[i]?.getD ⟨0,0,[],[],[]⟩

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem narrow0 (a : ℕ) (lo : 2 ≤ a) (hi : a ≤ 8) :
    ((colLists ((planAt 0).width-1) a (42-a)).all
      (fun t => narrowTest (planAt 0) (a::t)))=true := by
  interval_cases a <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem narrow1 (a : ℕ) (lo : 2 ≤ a) (hi : a ≤ 8) :
    ((colLists ((planAt 1).width-1) a (42-a)).all
      (fun t => narrowTest (planAt 1) (a::t)))=true := by
  interval_cases a <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem narrow2 (a : ℕ) (lo : 2 ≤ a) (hi : a ≤ 8) :
    ((colLists ((planAt 2).width-1) a (42-a)).all
      (fun t => narrowTest (planAt 2) (a::t)))=true := by
  interval_cases a <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem narrow3 (a : ℕ) (lo : 2 ≤ a) (hi : a ≤ 8) :
    ((colLists ((planAt 3).width-1) a (42-a)).all
      (fun t => narrowTest (planAt 3) (a::t)))=true := by
  interval_cases a <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem narrow4 (a : ℕ) (lo : 2 ≤ a) (hi : a ≤ 8) :
    ((colLists ((planAt 4).width-1) a (42-a)).all
      (fun t => narrowTest (planAt 4) (a::t)))=true := by
  interval_cases a <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem narrow5 (a : ℕ) (lo : 2 ≤ a) (hi : a ≤ 8) :
    ((colLists ((planAt 5).width-1) a (42-a)).all
      (fun t => narrowTest (planAt 5) (a::t)))=true := by
  interval_cases a <;> decide +kernel

private theorem narrow_first (i a : ℕ) (hi : i<6) (lo : 2 ≤ a) (up : a ≤ 8) :
    ((colLists ((planAt i).width-1) a (42-a)).all
      (fun t => narrowTest (planAt i) (a::t)))=true := by
  interval_cases i
  · exact narrow0 a lo up
  · exact narrow1 a lo up
  · exact narrow2 a lo up
  · exact narrow3 a lo up
  · exact narrow4 a lo up
  · exact narrow5 a lo up

private theorem narrow_bound (p : Plan) (hp : p∈narrowPlans) (c : List ℕ)
    (width : p.width=c.length) (sum : c.sum=42) (parts : ∀s∈c,2 ≤ s) (skip : c∉early) :
    (∀s∈c,s∈p.sizes) ∧ (c.map p.limit).sum < p.demand := by
  let s := c.mergeSort (fun a b => decide (a ≤ b))
  have sc : s.Perm c := List.mergeSort_perm _ _
  have order : s.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) c
  have mass : s.sum=42 := sc.sum_eq.trans sum
  have size : s.length=p.width := sc.length_eq.trans width.symm
  have all (x : ℕ) (hx : x∈s) : 2 ≤ x := parts x (sc.mem_iff.mp hx)
  have ge5 : 5 ≤ p.width := by
    have h : narrowPlans.all (fun z => decide (5 ≤ z.width))=true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp h p hp)
  have sorted_bound : narrowTest p s=true := by
    obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hp
    have ir : i<6 := by simpa [narrowPlans,plans] using hi
    have within : i < plans.length := ir.trans_le (by decide)
    have repr : planAt i=p := by simpa [planAt,narrowPlans,List.getElem?_eq_getElem within] using eq
    cases h : s with
    | nil => simp [h] at mass
    | cons a tail =>
      rw [h] at mass size order all
      have hh := List.pairwise_cons.mp order
      have aval := under tail a hh.1
      have len : tail.length+1=p.width := size
      have sum0 : a+tail.sum=42 := mass
      have prod : a*5 ≤ a*(tail.length+1) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ a tail.length] at prod
      have cand := narrow_first i a ir (all a (by simp)) (by omega)
      rw [repr] at cand
      have mem := col_mem tail a hh.2 hh.1
      have sublen : tail.length=p.width-1 := by omega
      have subsum : tail.sum=42-a := by omega
      rw [sublen,subsum] at mem
      exact List.all_eq_true.mp cand tail mem
  rcases of_decide_eq_true sorted_bound with excluded|good
  · exact (skip ⟨s,excluded,sc⟩).elim
  exact ⟨fun a ha=>good.1 a (sc.mem_iff.mpr ha),(sc.map p.limit).sum_eq ▸ good.2⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem tables :
    (wide11.all fun c => eleven.all (passes c))=true ∧
    (wide12.all fun c => twelve.all (passes c))=true ∧
    ((List.range 12).all fun w => eleven.all (target w))=true ∧
    ((List.range 8).all fun w => twelve.all fun r =>
      target w r || narrowPlans.any (fun p=>decide (p.width=w ∧ p.rows=r)))=true := by decide +kernel

theorem dispatch (c r : List ℕ) (cs : c.sum=42) (parts : ∀s∈c,2 ≤ s)
    (small : ∀k∈r,2 ≤ k) (sorted : r.Pairwise (·≥·)) (budget : cost r ≤ 12)
    (at11 : 11 ≤ cost r → c.length ≤ 11 ∨ c∈wide11)
    (at12 : 12 ≤ cost r → (c.length ≤ 7 ∨ c∈wide12) ∧ c∉early) :
    target c.length r=true ∨ ∃p∈plans,p.fits c r := by
  obtain ⟨w11,w12,n11,n12⟩ := tables
  rcases classify r small sorted budget with ready | ⟨ele,hr⟩ | ⟨twe,hr⟩
  · left; simp [target,ready]
  · rcases at11 (by omega) with lim|wide
    · exact Or.inl (List.all_eq_true.mp (List.all_eq_true.mp n11 c.length (List.mem_range.mpr (by omega))) r hr)
    · exact unpack (List.all_eq_true.mp (List.all_eq_true.mp w11 c wide) r hr)
  · obtain ⟨bound,exclude⟩ := at12 (by omega)
    rcases bound with lim|wide
    · have tab := List.all_eq_true.mp (List.all_eq_true.mp n12 c.length (List.mem_range.mpr (by omega))) r hr
      rcases Bool.or_eq_true_iff.mp tab with yes|other
      · exact Or.inl yes
      obtain ⟨p,mem,ok⟩ := List.any_eq_true.mp other
      obtain ⟨pw,pr⟩ := of_decide_eq_true ok
      have hp : p∈plans := List.mem_of_mem_take mem
      exact Or.inr ⟨p,hp,pw,pr,narrow_bound p mem c pw cs parts exclude⟩
    · exact unpack (List.all_eq_true.mp (List.all_eq_true.mp w12 c wide) r hr)

end ToroidalSide42Numeric

namespace ToroidalSide42Physical
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide42Hist
open ToroidalSide42Vectors ToroidalSide42Returned ToroidalSide42Reify ToroidalSide42Numeric
open ToroidalSide42Profiles
abbrev K := Fin 42

private theorem choose_column (p : Plan) (hp : p∈plans) (A : K → Finset K) (v : K→K)
    (C : Finset K) (inside : ∀y,row A univ v y⊆C)
    (cols : List ℕ) (cs : cols.Perm (C.toList.map (fun c=>(A c).card)))
    (order : p.rows.Perm ((univ.filter (fun y=>2 ≤ load A v y)).toList.map (load A v)))
    (demand : (cols.map p.limit).sum < p.demand) :
    ∃c∈C,p.limit (A c).card < (p.watch.map (inc A v c)).sum := by
  have lim : (cols.map p.limit).sum=∑ c∈C,p.limit (A c).card := by
    rw [(cs.map p.limit).sum_eq,List.map_map]
    exact (Multiset.sum_map_toList C.val _).trans (Finset.sum_map_val C _)
  have count (ks : List ℕ) (yes : ∀ k∈ks,2 ≤ k) :
      (∑ c∈C, (ks.map (inc A v c)).sum)=(ks.map (fun k=>k*p.rows.count k)).sum := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      simp only [List.map_cons,List.sum_cons,sum_add_distrib]
      rw [ih (fun j hj=>yes j (by simp [hj])),column_sum A v C inside k,
        body_count _ _ order k (yes k (by simp))]
  by_contra! fail
  have upper := sum_le_sum (s:=C) (fun i hi=>fail i hi)
  rw [count _ (plan_rows p hp).2,←lim] at upper
  exact demand.not_ge upper

/-- Apply the checked finite certificate to actual rows and a new shift of one column. -/
theorem of_plan (p : Plan) (hp : p∈plans) (A : K → Finset K) (v : K→K)
    (total : (∑y,load A v y)=42) (C : Finset K) (inside : ∀y,row A univ v y⊆C)
    (cols : List ℕ) (cs : cols.Perm (C.toList.map (fun c=>(A c).card)))
    (fit : p.fits cols p.rows)
    (order : p.rows.Perm ((univ.filter (fun y=>2 ≤ load A v y)).toList.map (load A v)))
    (sorted : p.rows.Pairwise (·≥·)) (ex : cost p.rows=(level (load A v) 0).card)
    (opt : ∀w:K→K,(level (load A v) 0).card≤(level (load A w) 0).card) :
    ∃ w : K→K, ∃ r : List ℕ, r.Perm ((univ.filter (fun y=>2 ≤ load A w y)).toList.map (load A w)) ∧
      r.Pairwise (·≥·) ∧ target cols.length r=true := by
  classical
  obtain ⟨c,hc,high⟩ := choose_column p hp A v C inside cols cs order fit.2.2.2
  have colmem : (A c).card∈p.sizes := fit.2.2.1 _ (cs.mem_iff.mpr
    (List.mem_map.mpr ⟨c,mem_toList.mpr hc,rfl⟩))
  let r := p.rows
  let s := (A c).card
  let a := ix r A v c
  let B := ToroidalSide42Numeric.base r s a
  let f := ToroidalSide40Reshift.base A v c
  have cap (y : K) : load A v y ≤ r.headD 0 := point_upper _ r order sorted (plan_rows p hp).1 _
  have pos : 1 ≤ r.headD 0 := by
    obtain ⟨a,l,e⟩ := List.exists_cons_of_ne_nil (plan_rows p hp).1
    have mem := order.mem_iff.mp (e ▸ List.mem_cons_self : a∈p.rows)
    obtain ⟨y,hy,h⟩ := List.mem_map.mp mem
    have := (mem_filter.mp (mem_toList.mp hy)).2
    change 1 ≤ p.rows.headD 0; rw [e]; change 1 ≤ a; omega
  have full : s=inc A v c 1+a.sum := incidence_mass r A v c pos cap
  have own (k : ℕ) : (ToroidalSide42Numeric.own s a).getD k 0=inc A v c k := own_at r A v c pos cap k
  have single : (level (load A v) 1).card=42-r.sum := singles_count _ r order total
  have lower := singleton_capacity A v c opt
  simp only [Fintype.card_fin] at lower
  have inc1 : inc A v c 1 ≤ 42-r.sum := (inc_le A v c 1).trans_eq single
  have body : a.sum ≤ cost r := body_capacity r A v c order
  have eligible : eligible p s a := by
    refine ⟨by omega,?_,?_,?_,?_⟩
    · change s-a.sum ≤ 42-r.sum; omega
    · change s-cost r ≤ s-a.sum; omega
    · rw [show s-a.sum=inc A v c 1 by omega,ex]; exact lower
    · change p.limit s < (p.watch.map (fun k => (ToroidalSide42Numeric.own s a).getD k 0)).sum
      simp only [own]; exact high
  have accepted := local_shift p hp s colmem a (ix_allowed r A v c order) eligible
  have B_at (k : ℕ) : B.getD k 0=(level f k).card := base_at r A v c order total ex pos cap k
  have Bwide : B.length=r.headD 0+1 := by
    simp only [B,ToroidalSide42Numeric.base,ToroidalSide42Numeric.old,ToroidalSide42Numeric.body,
      List.length_append,List.length_cons,List.length_nil,List.length_map,List.length_range]; omega
  have cover (y : K) : f y < B.length := by
    rw [Bwide]
    exact Nat.lt_succ_of_le ((card_le_card (erase_subset _ _)).trans (cap y))
  let wb := witness p s a
  obtain ⟨t,ht⟩ := actual_shift f (A c) B wb.1 wb.2 (witness_nodup p s a) cover B_at
  have h0 := (optimal_hits A v c t opt).trans (original_hits A v c 0).le
  change hits (level f 0) (A c) t ≤ inc A v c 1 at h0
  have hmem := physical_hits f (A c) t B (s-a.sum) cover B_at (by omega)
  let counts := after B (hitvec B.length f (A c) t)
  have yes := accepted _ hmem ht
  let w := Function.update v c t
  have loadw : load A w = added f (A c) t := funext (row_update A v c t)
  refine ⟨w,shape counts,shape_order counts _ ?_,shape_sorted counts,?_⟩
  · intro k
    rw [loadw]
    exact after_at _ _ _ _ cover B_at k
  · rw [←fit.1]
    exact yes

end ToroidalSide42Physical

namespace ToroidalSide42Anchors
open Finset ToroidalSide38Parity
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]

def bad (A B : Finset K) (h : ℕ) (d : K) : ℕ := if h < reps A B d then 1 else 0

/-- The anchor pairs attaining multiplicity above a uniform lower bound h. -/
theorem bad_count (A B : Finset K) (h : ℕ) (floor : ∀d, h ≤ reps A B d) :
    (∑ a∈A, ∑ b∈B, bad A B h (a-b)) ≤ (h+1)*(A.card*B.card-h*Fintype.card K) := by
  classical
  have point (d : K) : reps A B d*bad A B h d+(h+1)*h ≤ (h+1)*reps A B d := by
    have base := floor d
    by_cases big : h < reps A B d
    · simp only [bad,if_pos big,Nat.mul_one]
      have e := Nat.mul_le_mul_left h (show h+1 ≤ reps A B d by omega)
      nlinarith
    · simp only [bad,if_neg big,Nat.mul_zero,Nat.zero_add]
      exact Nat.mul_le_mul_left _ base
  have total := sum_le_sum (s:=(univ : Finset K)) (fun d _ => point d)
  rw [sum_add_distrib,ToroidalSide38Parity.fiber,←mul_sum,←mul_sum,ToroidalSide38Parity.mass] at total
  simp only [sum_const,card_univ,nsmul_eq_mul] at total
  have minSum := sum_le_sum (s:=(univ : Finset K)) (fun d _ => floor d)
  simp only [sum_const,card_univ,nsmul_eq_mul,ToroidalSide38Parity.mass] at minSum
  have rest : A.card*B.card-h*Fintype.card K+h*Fintype.card K=A.card*B.card := Nat.sub_add_cancel (by simpa [Nat.mul_comm] using minSum)
  nlinarith [congrArg (fun k : ℕ => (h+1)*k) rest]

/-- There are anchor marks in three columns whose three differences attain
all the prescribed pairwise lower multiplicities. -/
theorem anchors (A B C : Finset K) (p q r : ℕ)
    (fp : ∀d, p ≤ reps A B d) (fq : ∀d, q ≤ reps A C d) (fr : ∀d, r ≤ reps B C d)
    (budget : (p+1)*(A.card*B.card-p*Fintype.card K)*C.card +
      (q+1)*(A.card*C.card-q*Fintype.card K)*B.card +
      A.card*((r+1)*(B.card*C.card-r*Fintype.card K)) < A.card*B.card*C.card) :
    ∃a∈A, ∃b∈B, ∃c∈C, reps A B (a-b) ≤ p ∧ reps A C (a-c) ≤ q ∧ reps B C (b-c) ≤ r := by
  classical
  by_contra! missing
  have hit (a) (ha:a∈A) (b) (hb:b∈B) (c) (hc:c∈C) : 1 ≤ bad A B p (a-b)+bad A C q (a-c)+bad B C r (b-c) := by
    have fail := missing a ha b hb c hc
    unfold bad
    split <;> split <;> split <;> omega
  let S (f : K→K→K→ℕ) := ∑a∈A, ∑b∈B, ∑c∈C, f a b c
  have inc : S (fun _ _ _ => 1) ≤ S (fun a b c => bad A B p (a-b)+bad A C q (a-c)+bad B C r (b-c)) :=
    sum_le_sum (fun a ha => sum_le_sum (fun b hb => sum_le_sum (fun c hc => hit a ha b hb c hc)))
  have one : S (fun _ _ _ => 1)=A.card*B.card*C.card := by simp [S,Nat.mul_assoc]
  rw [one] at inc
  have sum_rule (f g : K→K→K→ℕ) : S (fun a b c=>f a b c+g a b c)=S f+S g := by simp [S,sum_add_distrib]
  rw [sum_rule (fun a b c => bad A B p (a-b)+bad A C q (a-c)) (fun _ b c => bad B C r (b-c)),
    sum_rule (fun a b _ => bad A B p (a-b)) (fun a _ c => bad A C q (a-c))] at inc
  have ab : S (fun a b _ => bad A B p (a-b))=(∑a∈A, ∑b∈B,bad A B p (a-b))*C.card := by
    simp [S,sum_mul,Nat.mul_comm]
  have ac : S (fun a _ c => bad A C q (a-c))=(∑a∈A, ∑c∈C,bad A C q (a-c))*B.card := by
    simp [S,sum_mul,mul_sum,Nat.mul_comm]
  have bc : S (fun _ b c => bad B C r (b-c))=A.card*(∑b∈B, ∑c∈C,bad B C r (b-c)) := by simp [S]
  rw [ab,ac,bc] at inc
  have limits := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right C.card (bad_count A B p fp))
    (Nat.mul_le_mul_right B.card (bad_count A C q fq))) (Nat.mul_le_mul_left A.card (bad_count B C r fr))
  exact (Nat.not_lt_of_ge (inc.trans limits)) budget

end ToroidalSide42Anchors

namespace ToroidalSide42Anchors
open Finset ToroidalThreeHorizontal ToroidalSide38Parity
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]

/-- The two columns can be translated into different rows at every mark. -/
def apart (A B : Finset K) := ∃u : K, Disjoint A (shift B u)

omit [Fintype K] in
private theorem full_of_touching (A B : Finset K) (forced : ¬apart A B) (d : K) : 1 ≤ reps A B d := by
  classical
  by_contra! none
  apply forced
  refine ⟨d,disjoint_left.mpr ?_⟩
  intro x hx hit
  obtain ⟨b,hb,e⟩ := mem_map.mp hit
  change b+d=x at e
  have pos : 0 < reps A B d := card_pos.mpr ⟨(x,b),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hb⟩,by change x-b=d; rw [←e]; abel⟩⟩
  omega

omit [Fintype K] [DecidableEq K] in
private theorem recover {A : Finset K} {a x : K} (hx : x∈shift A (-a)) : x+a∈A := by
  obtain ⟨v,hv,e⟩ := mem_map.mp hx
  change v+ -a=x at e
  simpa only [←e,add_assoc,neg_add_cancel,add_zero] using hv

theorem shared_card (A B : Finset K) (a b : K) :
    ((shift A (-a))∩(shift B (-b))).card ≤ reps A B (a-b) := by
  apply card_le_card_of_injOn (f:=fun x : K => (x+a,x+b))
  · intro x hx
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨recover ha,recover hb⟩,by change (x+a)-(x+b)=a-b; abel⟩
  · intro x _ y _ eq
    exact add_right_cancel (congrArg Prod.fst eq)

omit [Fintype K] [DecidableEq K] in
theorem through_zero (A : Finset K) (a : K) (ha : a∈A) : 0∈shift A (-a) :=
  mem_map.mpr ⟨a,ha,by change a+ -a=0; simp⟩

/-- Translate the three chosen anchors to zero. The three pair intersections
attain their respective lower bounds and the triple intersection contains zero. -/
theorem aligned (A B C : Finset K) (p q r : ℕ)
    (fp : ∀d, p ≤ reps A B d) (fq : ∀d, q ≤ reps A C d) (fr : ∀d, r ≤ reps B C d)
    (budget : (p+1)*(A.card*B.card-p*Fintype.card K)*C.card +
      (q+1)*(A.card*C.card-q*Fintype.card K)*B.card +
      A.card*((r+1)*(B.card*C.card-r*Fintype.card K)) < A.card*B.card*C.card) :
    ∃u v w : K, A.card+B.card+C.card+1≤((shift A u∪shift B v)∪shift C w).card+p+q+r := by
  classical
  obtain ⟨a,ha,b,hb,c,hc,pab,pac,pbc⟩ := anchors A B C p q r fp fq fr budget
  let U := shift A (-a)
  let V := shift B (-b)
  let W := shift C (-c)
  have ab : (U∩V).card ≤ p := (shared_card A B a b).trans pab
  have ac : (U∩W).card ≤ q := (shared_card A C a c).trans pac
  have bc : (V∩W).card ≤ r := (shared_card B C b c).trans pbc
  have meet : 0<((U∩W)∩(V∩W)).card := card_pos.mpr ⟨0,mem_inter.mpr
    ⟨mem_inter.mpr ⟨through_zero A a ha,through_zero C c hc⟩,mem_inter.mpr ⟨through_zero B b hb,through_zero C c hc⟩⟩⟩
  have first := card_union_add_card_inter U V
  have second := card_union_add_card_inter (U∪V) W
  have third := card_union_add_card_inter (U∩W) (V∩W)
  have eq : (U∩W)∪(V∩W)=(U∪V)∩W := by ext; simp; tauto
  rw [eq] at third
  have au : U.card=A.card := card_map _
  have bv : V.card=B.card := card_map _
  have cw : W.card=C.card := card_map _
  exact ⟨-a,-b,-c,by change A.card+B.card+C.card+1≤((U∪V)∪W).card+p+q+r; omega⟩

/-- For equal columns, either a pair can be separated or translating three
anchors together covers at least 3s−2 distinct rows. -/
theorem three_equal (A B C : Finset K) (s : ℕ) (hA : A.card=s) (hB : B.card=s) (hC : C.card=s)
    (budget : 6*(s*s-Fintype.card K) < s*s) : apart A B ∨ apart A C ∨ apart B C ∨
      ∃u v w : K, 3*s-2≤((shift A u∪shift B v)∪shift C w).card := by
  classical
  by_cases ab : apart A B
  · exact Or.inl ab
  by_cases ac : apart A C
  · exact Or.inr (Or.inl ac)
  by_cases bc : apart B C
  · exact Or.inr (Or.inr (Or.inl bc))
  have hs : 0 < s := by
    by_contra! z
    have eq : s=0 := by omega
    simp [eq] at budget
  obtain ⟨u,v,w,large⟩ := aligned A B C 1 1 1 (full_of_touching A B ab) (full_of_touching A C ac) (full_of_touching B C bc) (by
    rw [hA,hB,hC]
    simp only [one_mul]
    nlinarith [Nat.mul_lt_mul_of_pos_right budget hs])
  rw [hA,hB,hC] at large
  exact Or.inr (Or.inr (Or.inr ⟨u,v,w,by omega⟩))

end ToroidalSide42Anchors

namespace ToroidalSide42SixColumns
open Finset ToroidalSmallColumns ToroidalThreeHorizontal ToroidalSide35Empty

abbrev K := Fin 42
variable {I : Type*} [DecidableEq I] [Fintype I]

/-- Once three columns cover nineteen rows, averaging the three remaining
seven-mark columns reduces the empty counts through 23, 19, 15, and 12. -/
theorem finish_three (A : I→Finset K) (C H : Finset I) (six : C.card=6)
    (sub : H⊆C) (three : H.card=3) (sizes : ∀i∈C,(A i).card=7)
    (v : I→K) (W : Finset K) (covered : ∀y∈W,∃i∈H,y-v i∈A i)
    (many : 19 ≤ W.card) :
    ∃w : I→K, (univ.filter (fun y => (row A univ w y).card=0)).card ≤ 12 := by
  classical
  let E := Wᶜ
  let T := C\H
  have threeT : T.card=3 := by simp [T,card_sdiff_of_subset sub,six,three]
  have e : E.card ≤ 23 := by
    change Wᶜ.card ≤ 23
    rw [Finset.card_compl,Fintype.card_fin]
    omega
  have list_eq : T.toList.map (fun j=>(A j).card)=List.replicate 3 7 := by
    apply List.eq_replicate_iff.mpr
    refine ⟨by simpa using threeT,?_⟩
    intro k hk
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hk
    exact sizes j (mem_sdiff.mp (mem_toList.mp hj)).1
  obtain ⟨h,room⟩ := ordered A T.toList T.nodup_toList E
  rw [toList_toFinset,list_eq,Fintype.card_fin] at room
  have last := (room.trans (curve_mono 42 (List.replicate 3 7) e)).trans
    (by decide : curve 42 23 (List.replicate 3 7) ≤12)
  let w (i : I) := if i∈H then v i else h i
  refine ⟨w,?_⟩
  apply (card_le_card _).trans last
  intro y hy
  have avoid (i : I) : y-w i∉A i := by
    intro hit
    have m : i∈row A univ w y := mem_filter.mpr ⟨mem_univ _,hit⟩
    rw [card_eq_zero.mp (mem_filter.mp hy).2] at m
    exact notMem_empty _ m
  simp only [emptyIn,mem_filter]
  constructor
  · apply mem_compl.mpr
    intro membership
    obtain ⟨i,hi,mark⟩ := covered y membership
    exact avoid i (by simpa [w,hi] using mark)
  · intro i hi
    have out := (mem_sdiff.mp hi).2
    simpa [w,out] using avoid i

/-- A disjoint pair covers fourteen rows. One more arbitrary seven-mark
column has a rotation covering at least five of the twenty-eight vacant rows. -/
theorem extend_pair (A B C : Finset K) (aa : A.card=7) (bb : B.card=7) (cc : C.card=7)
    (v : K) (apart : Disjoint A (shift B v)) :
    ∃w : K, 19≤((A∪shift B v)∪shift C w).card := by
  classical
  let P := A∪shift B v
  have p : P.card=14 := by
    change (A∪shift B v).card=14
    rw [card_union_of_disjoint apart]
    simp [shift,aa,bb]
  obtain ⟨w,few⟩ := one_step Pᶜ C
  have eq : (Pᶜ.filter (fun y=>y-w∉C))=(P∪shift C w)ᶜ := by
    ext y
    have member : y∈shift C w ↔ y-w∈C := by
      constructor
      · intro h
        obtain ⟨i,hi,e⟩ := mem_map.mp h
        change i+w=y at e
        simpa [←e] using hi
      · intro h; exact mem_map.mpr ⟨y-w,h,sub_add_cancel _ _⟩
    simp [member]
  rw [eq,card_compl,card_compl,Fintype.card_fin,cc,p] at few
  exact ⟨w,by change 19≤(P∪shift C w).card; omega⟩

end ToroidalSide42SixColumns

namespace ToroidalSide42SixColumns
open Finset ToroidalSmallColumns ToroidalThreeHorizontal
variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem zero_shift (A : Finset K) : shift A 0=A := by
  ext y
  constructor
  · intro h
    obtain ⟨a,ha,e⟩ := mem_map.mp h
    change a+0=y at e
    simpa [←e] using ha
  · intro hy; exact mem_map.mpr ⟨y,hy,add_zero _⟩

/-- Any three seven-mark columns on forty-two rows have shifts whose union
has at least nineteen rows. -/
theorem cover_three (A B C : Finset K) (aa : A.card=7) (bb : B.card=7) (cc : C.card=7) :
    ∃u v w : K, 19≤((shift A u∪shift B v)∪shift C w).card := by
  have result := ToroidalSide42Anchors.three_equal A B C 7 aa bb cc
    (by decide : 6*(7*7-Fintype.card K)<7*7)
  rcases result with separate|separate|separate|many
  · obtain ⟨v,apart⟩ := separate
    obtain ⟨w,large⟩ := extend_pair A B C aa bb cc v apart
    exact ⟨0,v,w,by simpa only [zero_shift] using large⟩
  · obtain ⟨w,apart⟩ := separate
    obtain ⟨v,large⟩ := extend_pair A C B aa cc bb w apart
    exact ⟨0,v,w,by simpa only [zero_shift,union_comm,union_left_comm,union_assoc] using large⟩
  · obtain ⟨w,apart⟩ := separate
    obtain ⟨u,large⟩ := extend_pair B C A bb cc aa w apart
    exact ⟨u,0,w,by simpa only [zero_shift,union_comm,union_left_comm,union_assoc] using large⟩
  · exact many

/-- Choose three distinct physical source columns, cover nineteen rows, then
rotate the remaining columns. Other marks outside C can only help coverage. -/
theorem of_support (A : I→Finset K) (C : Finset I) (six : C.card=6)
    (sizes : ∀i∈C,(A i).card=7) :
    ∃v : I→K, (univ.filter (fun y => (row A univ v y).card=0)).card ≤ 12 := by
  classical
  let e := C.equivFinOfCardEq six
  let pick (i : Fin 6) : I := (e.symm i).val
  have inj : Function.Injective pick := Subtype.val_injective.comp e.symm.injective
  let i := pick 0
  let j := pick 1
  let k := pick 2
  have ij : i≠j := fun eq => (by decide : (0 : Fin 6)≠1) (inj eq)
  have ik : i≠k := fun eq => (by decide : (0 : Fin 6)≠2) (inj eq)
  have jk : j≠k := fun eq => (by decide : (1 : Fin 6)≠2) (inj eq)
  have in_i : i∈C := (e.symm 0).property
  have in_j : j∈C := (e.symm 1).property
  have in_k : k∈C := (e.symm 2).property
  let H : Finset I := {i,j,k}
  have sub : H⊆C := by
    intro l hl
    simp only [H,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl|rfl <;> assumption
  have cardH : H.card=3 := by simp [H,ij,ik,jk]
  obtain ⟨u,v,w,covered⟩ := cover_three (A i) (A j) (A k) (sizes i in_i) (sizes j in_j) (sizes k in_k)
  let start (l : I) := if l=i then u else if l=j then v else w
  apply finish_three A C H six sub cardH sizes start _ _ covered
  intro y hy
  have mark (l : I) (a : K) (h : y∈shift (A l) a) : y-a∈A l := by
    obtain ⟨x,hx,eq⟩ := mem_map.mp h
    change x+a=y at eq
    simpa [←eq] using hx
  rcases mem_union.mp hy with ab|hc
  · rcases mem_union.mp ab with ha|hb
    · exact ⟨i,by simp [H],by simpa [start] using mark i u ha⟩
    · exact ⟨j,by simp [H],by simpa [start,ij.symm] using mark j v hb⟩
  · exact ⟨k,by simp [H],by simpa [start,ik.symm,jk.symm] using mark k w hc⟩

/-- Six arbitrary seven-sets in Z/42 admit translates that leave at most twelve
points uncovered. The row of a given point lists its covering translates. -/
theorem six_sets (A : Fin 6→Finset K) (sizes : ∀i,(A i).card=7) :
    ∃v : Fin 6→K, (univ.filter (fun y => (row A univ v y).card=0)).card ≤ 12 :=
  of_support A univ (by decide) (fun i _ => sizes i)

theorem of_size_order (A : I→Finset K) (C : Finset I)
    (order : (List.replicate 6 7).Perm (C.toList.map (fun i=>(A i).card))) :
    ∃v : I→K, (univ.filter (fun y => (row A univ v y).card=0)).card ≤ 12 := by
  have len := order.length_eq
  have six : C.card=6 := by simpa using len.symm
  apply of_support A C six
  intro i hi
  have mem := order.mem_iff.mpr (List.mem_map.mpr ⟨i,mem_toList.mpr hi,rfl⟩)
  exact (List.mem_replicate.mp mem).2

end ToroidalSide42SixColumns

namespace ToroidalSide42Physical
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence
open ToroidalSide42Profiles ToroidalSide42Numeric ToroidalSide42Counts

/-- Every input has a vertical placement in one of the certified horizontal
cases. C is the set of nonempty physical input columns. -/
theorem arrange (A : K → Finset K) (mass : (∑ i,(A i).card)=42)
    (paired : ∀ i,(A i).Nonempty → 2≤(A i).card) :
    let C := univ.filter (fun i=>(A i).Nonempty)
    ∃ w : K→K, ∃ r : List ℕ,
      r.Perm ((univ.filter (fun y=>2 ≤ load A w y)).toList.map (load A w)) ∧
      r.Pairwise (·≥·) ∧ target C.card r=true ∧ ∀ y,row A univ w y⊆C := by
  classical
  let C := univ.filter (fun i=>(A i).Nonempty)
  let sizes := C.toList.map (fun i=>(A i).card)
  change ∃ w : K→K, ∃ r : List ℕ, _ ∧ _ ∧ target C.card r=true ∧ _
  obtain ⟨sum,two⟩ := ToroidalProfilePacking.columns A mass paired
  obtain ⟨o,c,op,cp,maxBound,at11,at12,at13⟩ := ToroidalSide42Counts.choose_refined sizes sum two
  let holes (w : K→K) := (level (load A w) 0).card
  let attained (k : ℕ) := ∃ w : K→K, holes w=k
  have someCount : ∃ k, attained k := ⟨holes (fun _=>0),fun _=>0,rfl⟩
  obtain ⟨v,minimum⟩ := Nat.find_spec someCount
  have optimal (w : K→K) : holes v ≤ holes w := by
    rw [minimum]; exact Nat.find_min' someCount ⟨w,rfl⟩
  obtain ⟨w,low⟩ := ToroidalSide35Empty.of_support_order A C o
    (fun i hi => mem_filter.mpr ⟨mem_univ _,hi⟩) op
  have fbound := (optimal w).trans low
  have inside (w : K→K) (y : K) : row A univ w y ⊆ C := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,⟨_,(mem_filter.mp hi).2⟩⟩
  have rowsum : (∑ y,load A v y)=42 := (row_sum A univ v).trans mass
  obtain ⟨r,order,small,sorted,ex⟩ := ToroidalProfilePacking.summarize (load A v) rowsum
  change cost r=holes v at ex
  change holes v ≤ bound o at fbound
  have width : c.length=C.card := by simpa [sizes] using cp.length_eq
  have finalBound : cost r ≤ 12 := by
    by_contra! high
    have special := at13 (by omega)
    have cols : (List.replicate 6 7).Perm (C.toList.map (fun i=>(A i).card)) := by
      rw [special] at cp
      exact cp
    obtain ⟨w,better⟩ := ToroidalSide42SixColumns.of_size_order A C cols
    change holes w ≤ 12 at better
    have best := optimal w
    omega
  have dispatch := dispatch c r (cp.sum_eq.trans sum)
    (fun k hk=>two k (cp.mem_iff.mp hk)) small sorted finalBound
    (fun h=>at11 (by omega)) (fun h=>at12 (by omega))
  rcases dispatch with direct | ⟨p,hp,fit⟩
  · exact ⟨v,r,order,sorted,width ▸ direct,inside v⟩
  · have same := fit.2.1
    obtain ⟨w,r',ord,pw,accept⟩ := of_plan p hp A v rowsum C (inside v) c cp
      (show p.fits c p.rows by rw [same]; exact fit) (same.symm ▸ order) (same.symm ▸ sorted) (same.symm ▸ ex) optimal
    exact ⟨w,r',ord,pw,width ▸ accept,inside w⟩

end ToroidalSide42Physical

namespace ToroidalLinkedPairs
open Finset ToroidalThreeHorizontal ToroidalSide35Difference
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
variable {I : Type*} [DecidableEq I]

def five (d : K) := Function.Injective (fun k : Fin 5 => k.val • d)
theorem diff_le (A B : Finset K) : (diff A B).card ≤ A.card*B.card := by
  simpa only [diff,card_product] using card_image_le (s:=A×ˢB) (f:=fun z => z.1-z.2)

theorem member {F A : Finset K} {d : K} : d∈diff F A ↔ ∃ f∈F, ∃ a∈A, f-a=d := by
  constructor
  · rintro h
    obtain ⟨⟨f,a⟩,mem,eq⟩ := mem_image.mp h
    exact ⟨f,(mem_product.mp mem).1,a,(mem_product.mp mem).2,eq⟩
  · rintro ⟨f,hf,a,ha,rfl⟩
    exact mem_image_of_mem _ (mem_product.mpr ⟨hf,ha⟩ : (f,a)∈F×ˢA)

theorem avoid {F A : Finset K} {u : K} (hu : u∉diff F A) : Disjoint F (shift A u) := by
  apply disjoint_left.mpr
  intro z hz hza
  obtain ⟨a,ha,eq⟩ := mem_map.mp hza
  change a+u=z at eq
  apply hu
  exact member.mpr ⟨z,hz,a,ha,by rw [←eq]; abel⟩

theorem any_shift (F A : Finset K) (bound : (diff F A).card < Fintype.card K) : ∃ u, Disjoint F (shift A u) := by
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card (by simpa using bound : (diff F A).card < (univ : Finset K).card)
  exact ⟨u,avoid hu⟩

def linked (F : Finset K) (d : K) := ∃ x∈F, x+d∈F

private theorem walk {S : Finset K} {d : K} (stable : ∀ x∈S, x+d∈S) {x : K}
    (hx : x∈S) (t : ℕ) : x+t • d∈S := by
  induction t with
  | zero => simpa using hx
  | succ t ih => simpa only [succ_nsmul,←add_assoc] using stable _ ih

private theorem link_of_boundary {F A : Finset K} {d : K}
    (boundary : ∃ x∈diff F A, x+d∉diff F A) :
    ∃ u, Disjoint F (shift A u) ∧ ∃ x∈F, x+d∈shift A u := by
  obtain ⟨z,hz,free⟩ := boundary
  obtain ⟨x,hx,a,ha,eq⟩ := member.mp hz
  refine ⟨z+d,avoid free,x,hx,mem_map.mpr ⟨a,ha,?_⟩⟩
  change a+(z+d)=x+d
  rw [←eq]; abel

/-- The first two pairs use a relative shift that forces their union to contain
one prescribed difference having at least five distinct multiples. -/
theorem link_two (A B : Finset K) (a : A.card=2) (b : B.card=2) (d : K) (big : five d) :
    ∃ u, Disjoint A (shift B u) ∧ ∃ x∈A, x+d∈shift B u := by
  apply link_of_boundary
  by_contra! stable
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < B.card by omega)
  have st := walk stable (member.mpr ⟨x,hx,y,hy,rfl⟩)
  let f (k : Fin 5) : diff A B := ⟨x-y+k.val • d,st k.val⟩
  have fi : Function.Injective f := by
    intro u v eq
    exact big (add_left_cancel (congrArg Subtype.val eq))
  have bound := Fintype.card_le_of_injective f fi
  simp only [Fintype.card_fin,Fintype.card_coe] at bound
  have size := diff_le A B
  rw [a,b] at size
  omega

theorem diff_union (F T C : Finset K) : diff (F∪T) C=diff F C∪diff T C := by

  ext z
  simp only [member,mem_union]
  constructor
  · rintro ⟨x,fx,y,cy,h⟩
    rcases fx with f|t
    · exact Or.inl ⟨x,f,y,cy,h⟩
    · exact Or.inr ⟨x,t,y,cy,h⟩
  · rintro (⟨x,fx,y,cy,h⟩|⟨x,tx,y,cy,h⟩)
    · exact ⟨x,Or.inl fx,y,cy,h⟩
    · exact ⟨x,Or.inr tx,y,cy,h⟩

theorem add_forbidden (F T C : Finset K) : (diff (F∪T) C).card ≤ (diff F C).card + (diff T C).card := by
  rw [diff_union]; exact card_union_le _ _

theorem already_linked (F C : Finset K) (a b d : K) (ha : a∈C) (hb : b∈C) (ne : a≠b)
    (dist : b-a=d) (linkedF : linked F d) : (diff F C).card < F.card*C.card := by
  obtain ⟨x,hx,hd⟩ := linkedF
  let f (p : K×K) := p.1-p.2
  have no : ¬ Set.InjOn f (F×ˢC : Finset (K×K)) := by
    intro inj
    have eq : x-a=x+d-b := by rw [←dist]; abel
    have same := inj (x₁:=(x,a)) (x₂:=(x+d,b)) (mem_product.mpr ⟨hx,ha⟩) (mem_product.mpr ⟨hd,hb⟩) eq
    exact ne (congrArg Prod.snd same)
  have lt := lt_of_le_of_ne (card_image_le (s:=F×ˢC) (f:=f)) (fun eq => no (card_image_iff.mp eq))
  simpa [diff,f] using lt

theorem shift_twice (A : Finset K) (v w : K) : shift (shift A v) w=shift A (v+w) := by
  ext x
  simp only [shift,mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y,⟨a,ha,rfl⟩,rfl⟩; exact ⟨a,ha,(add_assoc ..).symm⟩
  · rintro ⟨a,ha,rfl⟩; exact ⟨a+v,⟨a,ha,rfl⟩,add_assoc ..⟩

def joint (R : I → Finset K) (s : Finset I) := ∃ h : I → K, ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))

theorem restore (R : I → Finset K) (s : Finset I) (v : I→K) (ok : joint (fun i => shift (R i) (v i)) s) : joint R s := by
  obtain ⟨h,sep⟩ := ok
  exact ⟨fun i => v i+h i,fun i hi j hj ne => by simpa only [shift_twice] using sep i hi j hj ne⟩

/-- Reserve parallel disjoint edges and discard at most one for each preoccupied cell. -/
theorem repeated (R : K → Finset K) (s : Finset K) (d : K) (old : Finset K) (sub : old⊆s)
    (same : ∀ i∈old, R i={0,d}) (pairs : ∀i∈s, (R i).card=2) (F : Finset K)
    (slots : 3*(s.card+F.card) ≤ Fintype.card K) (space : 2*F.card+2*s.card+2*(s.card-old.card) ≤ Fintype.card K) :
    ∃ h : K → K, (∀ i∈s, Disjoint (shift (R i) (h i)) F) ∧
      ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  let todo := s\old
  have tc : todo.card=s.card-old.card := card_sdiff_of_subset sub
  have eq : old∪todo=s := by ext i; simp [todo]; tauto
  have split : Disjoint old todo := disjoint_left.mpr (fun _ ho ht => (mem_sdiff.mp ht).2 ho)
  obtain ⟨Z,count,edges⟩ := ToroidalReservedPairs.reserve (d-0) (s.card+F.card) (by simpa using slots)
  let dirty := Z.filter (fun z => ¬Disjoint (ToroidalReservedPairs.edge (d-0) z) F)
  have witness (z : dirty) : ∃ x∈(ToroidalReservedPairs.edge (d-0) z), x∈F := not_disjoint_iff.mp (mem_filter.mp z.property).2
  choose x in_edge in_F using witness
  let f (z : dirty) : F := ⟨x z,in_F z⟩
  have inj : Function.Injective f := by
    intro z w samePoint
    by_contra ne
    have neq : z.val≠w.val := fun h => ne (Subtype.ext h)
    have pt : x z=x w := congrArg Subtype.val samePoint
    exact disjoint_left.mp (edges _ (mem_filter.mp z.property).1 _ (mem_filter.mp w.property).1 neq) (in_edge z) (pt ▸ in_edge w)
  have dc := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe] at dc
  have ds : dirty⊆Z := filter_subset _ _
  have left := card_sdiff_of_subset ds
  obtain ⟨T,tz,tcard⟩ := exists_subset_card_eq (by omega : s.card≤(Z\dirty).card)
  have avoid (z) (hz:z∈T) : Disjoint (ToroidalReservedPairs.edge (d-0) z) F := by
    have e := mem_sdiff.mp (tz hz)
    by_contra bad
    exact e.2 (mem_filter.mpr ⟨e.1,bad⟩)
  have sum : old.card+todo.card=s.card := by rw [tc]; have := card_le_card sub; omega
  obtain ⟨h,clear,sep⟩ := ToroidalReservedPairs.replace_pairs R 0 d old todo split same
    (fun i hi => pairs i (mem_sdiff.mp hi).1) F T (tcard.trans sum.symm)
    (fun z hz w hw ne => edges z (mem_sdiff.mp (tz hz)).1 w (mem_sdiff.mp (tz hw)).1 ne) avoid (by simpa [tcard,tc] using space)
  rw [eq] at clear sep
  exact ⟨h,clear,sep⟩

structure Pack (R : I → Finset K) where
  rows : Finset I
  occupied : Finset K
  move : I → K
  kept : ∀ i∈rows, shift (R i) (move i) ⊆ occupied
  apart : ∀ i∈rows, ∀ j∈rows, i≠j → Disjoint (shift (R i) (move i)) (shift (R j) (move j))

protected def Pack.empty (R : I → Finset K) : Pack R where
  rows := ∅
  occupied := ∅
  move := fun _ => 0
  kept := by simp
  apart := by simp

def Pack.put (p : Pack R) (i : I) (fresh : i∉p.rows) (u : K) (free : Disjoint p.occupied (shift (R i) u)) : Pack R where
  rows := insert i p.rows
  occupied := p.occupied∪shift (R i) u
  move := Function.update p.move i u
  kept := by
    intro j hj
    rcases mem_insert.mp hj with rfl|old
    · simpa using (subset_union_right : shift (R i) u ⊆ p.occupied∪shift (R i) u)
    · have ne : j≠i := fun h => fresh (h ▸ old)
      simpa [Function.update_of_ne ne] using (p.kept j old).trans (subset_union_left (s₂:=shift (R i) u))
  apart := by
    intro j hj k hk ne
    rcases mem_insert.mp hj with rfl|oldJ <;> rcases mem_insert.mp hk with rfl|oldK
    · exact (ne rfl).elim
    · simpa [Function.update_of_ne ne.symm] using free.symm.mono_right (p.kept k oldK)
    · simpa [Function.update_of_ne ne] using free.mono_left (p.kept j oldJ)
    · have ji : j≠i := fun h => fresh (h ▸ oldJ)
      have ki : k≠i := fun h => fresh (h ▸ oldK)
      simpa [Function.update_of_ne ji,Function.update_of_ne ki] using p.apart _ oldJ _ oldK ne

end ToroidalLinkedPairs

namespace ToroidalLinkedPairs
open Finset ToroidalThreeHorizontal ToroidalSide35Difference
variable {K I : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K] [DecidableEq I]
variable {R : I → Finset K}

private theorem two_new (p : Pack R) (pool : Finset I) (room : p.rows.card+2 ≤ pool.card) :
    ∃ i∈pool, i∉p.rows ∧ ∃j∈pool, j∉insert i p.rows := by
  obtain ⟨i,hi,fi⟩ := exists_mem_notMem_of_card_lt_card (by omega : p.rows.card < pool.card)
  have more : (insert i p.rows).card < pool.card := by rw [card_insert_of_notMem fi]; omega
  obtain ⟨j,hj,fj⟩ := exists_mem_notMem_of_card_lt_card more
  exact ⟨i,hi,fi,j,hj,fj⟩

/-- Place two fresh pairs as a four-point block. A link internal to the block
saves one forbidden translation of the final pair. -/
theorem linked_block (p : Pack R) (pool : Finset I) (sub : p.rows ⊆ pool)
    (pairs : ∀i∈pool, (R i).card=2) (room : p.rows.card+2 ≤ pool.card)
    (space : p.occupied.card*4 < Fintype.card K) (C : Finset K) (cc : C.card=2)
    (a b : K) (ha : a∈C) (hb : b∈C) (ne : a≠b) (large : five (b-a)) :
    ∃ q : Pack R, q.rows ⊆ pool ∧ q.rows.card=p.rows.card+2 ∧
      q.occupied.card=p.occupied.card+4 ∧ (diff q.occupied C).card ≤ (diff p.occupied C).card+7 := by
  classical
  obtain ⟨i,hi,fi,j,hj,fj⟩ := two_new p pool room
  obtain ⟨u,sep,x,hx,hxu⟩ := link_two (R i) (R j) (pairs i hi) (pairs j hj) (b-a) large
  let T := R i ∪ shift (R j) u
  have four : T.card=4 := by
    rw [show T=R i∪shift (R j) u from rfl,card_union_of_disjoint sep]
    simp [shift,pairs i hi,pairs j hj]
  obtain ⟨v,free⟩ := any_shift p.occupied T ((diff_le _ _).trans_lt (by simpa only [four] using space))
  have split : shift T v=shift (R i) v ∪ shift (R j) (u+v) := by
    rw [←shift_twice]; exact map_union _ _
  rw [split] at free
  obtain ⟨freeI,freeJ⟩ := disjoint_union_right.mp free
  have sep' : Disjoint (shift (R i) v) (shift (R j) (u+v)) := by
    rw [←shift_twice]; exact (disjoint_map _).mpr sep
  let mid := p.put i fi v freeI
  have placeJ : Disjoint mid.occupied (shift (R j) (u+v)) := disjoint_union_left.mpr ⟨freeJ,sep'⟩
  let q := mid.put j fj (u+v) placeJ
  have shiftedLink : linked (shift T v) (b-a) := by
    refine ⟨x+v,mem_map.mpr ⟨x,mem_union_left _ hx,rfl⟩,?_⟩
    refine mem_map.mpr ⟨x+(b-a),mem_union_right _ hxu,?_⟩
    change x+(b-a)+v=x+v+(b-a)
    abel
  have bill := already_linked (shift T v) C a b (b-a) ha hb ne rfl shiftedLink
  rw [show (shift T v).card=4 by simpa only [shift,card_map] using four,cc] at bill
  have occ : q.occupied=p.occupied∪shift T v := by rw [split,←Finset.union_assoc]; rfl
  have cost := add_forbidden p.occupied (shift T v) C
  refine ⟨q, insert_subset hj (insert_subset hi sub),?_,?_,?_⟩
  · change (insert j (insert i p.rows)).card=_
    rw [card_insert_of_notMem fj,card_insert_of_notMem fi]
  · rw [occ,card_union_of_disjoint (split.symm ▸ free)]; simp [shift,four]
  · rw [occ]; omega

theorem plain_pair (p : Pack R) (pool : Finset I) (sub : p.rows ⊆ pool)
    (pairs : ∀i∈pool, (R i).card=2) (room : p.rows.card < pool.card)
    (space : p.occupied.card*2 < Fintype.card K) (C : Finset K) (cc : C.card=2) :
    ∃ q : Pack R, q.rows ⊆ pool ∧ q.rows.card=p.rows.card+1 ∧
      q.occupied.card=p.occupied.card+2 ∧ (diff q.occupied C).card ≤ (diff p.occupied C).card+4 := by
  obtain ⟨i,hi,fresh⟩ := exists_mem_notMem_of_card_lt_card room
  obtain ⟨u,free⟩ := any_shift p.occupied (R i)
    ((diff_le _ _).trans_lt (by simpa only [pairs i hi] using space))
  let q := p.put i fresh u free
  have delta := diff_le (shift (R i) u) C
  rw [show (shift (R i) u).card=2 by simp [shift,pairs i hi],cc] at delta
  have est := add_forbidden p.occupied (shift (R i) u) C
  refine ⟨q, insert_subset hi sub, card_insert_of_notMem fresh,?_,?_⟩
  · change (p.occupied∪shift (R i) u).card=_
    rw [card_union_of_disjoint free]; simp [shift,pairs i hi]
  · change (diff (p.occupied∪shift (R i) u) C).card ≤ _
    omega

end ToroidalLinkedPairs

namespace ToroidalLinkedPairs
open Finset ToroidalThreeHorizontal ToroidalSide35Difference
variable {K I : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K] [DecidableEq I]

/-- Reserve a final pair, place b linked blocks of two rows apiece, and add
t further rows singly. Count the number of shifts forbidden to the final row. -/
theorem reserve_last (R : I → Finset K) (s : Finset I) (c : I) (hc : c∈s)
    (b t : ℕ) (count : s.card=2*b+t+1) (pairs : ∀i∈s, (R i).card=2)
    (largeBlocks : ∀j < b, 4*j*4 < Fintype.card K)
    (largeSingles : ∀j < t, (4*b+2*j)*2 < Fintype.card K)
    (lastRoom : 7*b+4*t < Fintype.card K) (x y : K) (hx : x∈R c) (hy : y∈R c)
    (ne : x≠y) (order : five (y-x)) : joint R s := by
  classical
  let pool := s.erase c
  have pc : pool.card=2*b+t := by simp [pool,card_erase_of_mem hc,count]
  have pair (i) (hi:i∈pool) := pairs i (mem_of_mem_erase hi)
  have blocks (j : ℕ) (limit : j ≤ b) : ∃ p : Pack R, p.rows ⊆ pool ∧
      p.rows.card=2*j ∧ p.occupied.card=4*j ∧ (diff p.occupied (R c)).card ≤ 7*j := by
    induction j with
    | zero =>
      refine ⟨Pack.empty R,by simp [Pack.empty],by simp [Pack.empty],by simp [Pack.empty],?_⟩
      simp [Pack.empty,diff]
    | succ j ih =>
      obtain ⟨p,sub,rows,used,charge⟩ := ih (by omega)
      obtain ⟨q,qs,qr,qo,qc⟩ := linked_block p pool sub pair (by omega)
        (by simpa only [used] using largeBlocks j (by omega)) (R c) (pairs c hc) x y hx hy ne order
      exact ⟨q,qs,by omega,by omega,by omega⟩
  have singles (j : ℕ) (limit : j ≤ t) : ∃ p : Pack R, p.rows ⊆ pool ∧
      p.rows.card=2*b+j ∧ p.occupied.card=4*b+2*j ∧ (diff p.occupied (R c)).card ≤ 7*b+4*j := by
    induction j with
    | zero => simpa using blocks b le_rfl
    | succ j ih =>
      obtain ⟨p,sub,rows,used,charge⟩ := ih (by omega)
      obtain ⟨q,qs,qr,qo,qc⟩ := plain_pair p pool sub pair (by omega)
        (by simpa only [used] using largeSingles j (by omega)) (R c) (pairs c hc)
      exact ⟨q,qs,by omega,by omega,by omega⟩
  obtain ⟨p,sub,rows,_,charge⟩ := singles t le_rfl
  have full := eq_of_subset_of_card_le sub (by omega)
  obtain ⟨v,free⟩ := any_shift p.occupied (R c) (charge.trans_lt lastRoom)
  have fresh : c∉p.rows := by rw [full]; exact notMem_erase c s
  let q := p.put c fresh v free
  have all : q.rows=s := by
    change insert c p.rows=s
    rw [full,insert_erase hc]
  exact ⟨q.move,fun i hi j hj ne => q.apart i (all.symm ▸ hi) j (all.symm ▸ hj) ne⟩

end ToroidalLinkedPairs

namespace ToroidalLinkedPairs
open Finset ToroidalThreeHorizontal Fin.NatCast

private theorem small_multiple {K : Type*} [AddCommGroup K] (d : K) (low : ¬five d) :
    ∃t : ℕ, 0 < t ∧ t ≤ 4 ∧ t • d=0 := by
  by_contra! none
  apply low
  have clash (i j : Fin 5) (lt : i.val < j.val) (eq : i.val • d=j.val • d) : False := by
    have bounds := j.isLt
    have sum : i.val+(j.val-i.val)=j.val := by omega
    have zero : (j.val-i.val) • d=0 := by
      apply add_left_cancel (a:=i.val • d)
      rw [←add_nsmul,sum,add_zero,eq]
    exact none (j.val-i.val) (by omega) (by omega) zero
  intro i j eq
  apply Fin.ext
  by_contra diff
  rcases lt_or_gt_of_ne diff with h|h
  · exact clash i j h eq
  · exact clash j i h eq.symm

/-- An unoriented pair of additive order at most four has one of three possible
positive distances around a cycle. -/
private theorem short_distances {n : ℕ} [NeZero n] (d : Fin n) (ne : d≠0)
    (short : d.val ≤ n/2) (low : ¬five d) :
    d.val=n/2 ∨ d.val=n/3 ∨ d.val=n/4 := by
  obtain ⟨t,pos,size,zero⟩ := small_multiple d low
  have scalar (a : ℕ) : (a • d).val=(a*d.val)%n := by
    induction a with
    | zero => simp
    | succ a ih => rw [succ_nsmul,Fin.val_add,ih,Nat.mod_add_mod,Nat.succ_mul]
  have z : (t*d.val)%n=0 := by rw [←scalar,zero]; rfl
  obtain ⟨q,eq⟩ := Nat.dvd_of_mod_eq_zero z
  have nd : 0 < d.val := Nat.pos_of_ne_zero (fun h => ne (Fin.ext h))
  have nn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have bound : t*d.val ≤ 4*d.val := Nat.mul_le_mul_right _ size
  have upper : q ≤ 2 := by
    by_contra! gt
    have more : n*3 ≤ n*q := Nat.mul_le_mul_left _ gt
    omega
  interval_cases q <;> interval_cases t <;> (try simp at eq) <;> omega

private theorem normalize_short {n : ℕ} [NeZero n] (A : Finset (Fin n)) (pair : A.card=2) :
    ∃d v : Fin n, d≠0 ∧ d.val ≤ n/2 ∧ shift A v={0,d} := by
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp pair
  have nz : y-x≠0 := sub_ne_zero.mpr ne.symm
  by_cases short : (y-x).val ≤ n/2
  · exact ⟨y-x,-x,nz,short,by simp [eq,shift,sub_eq_add_neg]⟩
  have dpos : 0<(y-x).val := Nat.pos_of_ne_zero (fun h => nz (Fin.ext h))
  have back : (x-y).val=n-(y-x).val := by
    rw [←neg_sub y x,Fin.val_neg',Nat.mod_eq_of_lt (by have := (y-x).isLt; omega)]
  exact ⟨x-y,-y,sub_ne_zero.mpr ne,by omega,by simp [eq,shift,sub_eq_add_neg,pair_comm]⟩

/-- If the final pair has at least five distinct multiples, use the linked
blocks. Otherwise a common distance occurs on enough rows to use disjoint
parallel edges. -/
theorem cyclic_inventory {n : ℕ} [NeZero n] (R : Fin n → Finset (Fin n)) (s : Finset (Fin n))
    (pairs : ∀i∈s,(R i).card=2) (b t copies : ℕ) (count : s.card=2*b+t+1)
    (blocks : ∀j < b,4*j*4 < n) (singles : ∀j < t,(4*b+2*j)*2 < n) (last : 7*b+4*t < n)
    (freq : 3*(copies-1) < s.card) (slots : 3*s.card ≤ n)
    (room : 2*s.card+2*(s.card-copies) ≤ n) : joint R s := by
  classical
  have each (i : Fin n) : ∃d v : Fin n,
      i∈s → d≠0 ∧ d.val ≤ n/2 ∧ shift (R i) v={0,d} := by
    by_cases hi : i∈s
    · obtain ⟨d,v,h⟩ := normalize_short _ (pairs i hi)
      exact ⟨d,v,fun _ => h⟩
    · exact ⟨0,0,fun h => (hi h).elim⟩
  choose d v hs using each
  let N (i : Fin n) := shift (R i) (v i)
  apply restore R s v
  have shapes (i) (hi : i∈s) : N i={0,d i} := (hs i hi).2.2
  have sizes (i) (hi : i∈s) : (N i).card=2 := by simp [N,shift,pairs i hi]
  by_cases high : ∃i∈s,five (d i)
  · obtain ⟨i,hi,order⟩ := high
    exact reserve_last N s i hi b t count sizes
      (by simpa using blocks) (by simpa using singles) (by simpa using last)
      0 (d i) (by simp [shapes i hi]) (by simp [shapes i hi]) (hs i hi).1.symm (by simpa using order)
  push Not at high
  let S (m : ℕ) := s.filter (fun i => (d i).val=m)
  have cover : s⊆S (n/2)∪S (n/3)∪S (n/4) := by
    intro i hi
    rcases short_distances (d i) (hs i hi).1 (hs i hi).2.1 (high i hi) with h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,h⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
  have bound := (card_le_card cover).trans (card_union_le _ _)
  have inner := card_union_le (S (n/2)) (S (n/3))
  have many : ∃m : ℕ, copies≤(S m).card := by
    by_cases h2 : copies≤(S (n/2)).card
    · exact ⟨_,h2⟩
    by_cases h3 : copies≤(S (n/3)).card
    · exact ⟨_,h3⟩
    exact ⟨n/4,by omega⟩
  obtain ⟨m,hm⟩ := many
  have ident (i : Fin n) (hi : i∈S m) : N i={0,(m : Fin n)} := by
    obtain ⟨ins,e⟩ := mem_filter.mp hi
    rw [shapes i ins,←e,Fin.cast_val_eq_self]
  obtain ⟨h,_,sep⟩ := repeated N s (m : Fin n) (S m) (filter_subset _ _) ident sizes ∅
    (by simpa using slots) (by simp only [card_empty,Fintype.card_fin,Nat.mul_zero,Nat.zero_add]; omega)
  exact ⟨h,sep⟩

/-- A board of side 4k+2 admits any k+2 pairs as soon as k ≥ 8. -/
theorem four_mul_add_two (k : ℕ) (hk : 8 ≤ k) (R : Fin (4*k+2)→Finset (Fin (4*k+2)))
    (s : Finset (Fin (4*k+2))) (count : s.card=k+2) (pairs : ∀i∈s,(R i).card=2) :
    joint R s := by
  apply cyclic_inventory R s pairs 3 (k-5) 3
  all_goals omega

/-- On side 4k+3 two linked blocks suffice. -/
theorem four_mul_add_three (k : ℕ) (hk : 5 ≤ k) (R : Fin (4*k+3)→Finset (Fin (4*k+3)))
    (s : Finset (Fin (4*k+3))) (count : s.card=k+2) (pairs : ∀i∈s,(R i).card=2) :
    joint R s := by
  apply cyclic_inventory R s pairs 2 (k-3) 3
  all_goals omega

/-- On side 4k+1 four linked blocks suffice. -/
theorem four_mul_add_one (k : ℕ) (hk : 12 ≤ k) (R : Fin (4*k+1)→Finset (Fin (4*k+1)))
    (s : Finset (Fin (4*k+1))) (count : s.card=k+2) (pairs : ∀i∈s,(R i).card=2) :
    joint R s := by
  apply cyclic_inventory R s pairs 4 (k-7) 4
  all_goals omega

end ToroidalLinkedPairs

namespace ToroidalSide42Pairs
open ToroidalLinkedPairs
abbrev K := Fin 42

/-- Apply the general linked-block bound with k=10 on the 42-cycle. -/
theorem twelve (R : K → Finset K) (s : Finset K) (count : s.card=12)
    (pairs : ∀ i∈s, (R i).card=2) : joint R s :=
  four_mul_add_two 10 (by decide) R s count pairs

end ToroidalSide42Pairs

namespace ToroidalSide42Pad
open Finset ToroidalThreeHorizontal ToroidalLinkedPairs
abbrev K := Fin 42

private theorem shrink (R Q : K→Finset K) (s t : Finset K)
    (included : s⊆t) (small : ∀i∈s,R i⊆Q i) (ok : joint Q t) : joint R s := by
  obtain ⟨h,sep⟩ := ok
  refine ⟨h,fun i hi j hj ne => (sep i (included hi) j (included hj) ne).mono ?_ ?_⟩
  · exact map_subset_map.mpr (small i hi)
  · exact map_subset_map.mpr (small j hj)

private theorem extend (R : K→Finset K) (s U : Finset K) (sz : K→ℕ)
    (inside : ∀i∈s, R i⊆U) (lo : ∀i∈s,(R i).card ≤ sz i) (hi : ∀i,sz i ≤ U.card) :
    ∃ Q : K→Finset K,(∀ i∈s,R i⊆Q i) ∧ (∀i,Q i⊆U) ∧ ∀i,(Q i).card=sz i := by
  classical
  let L (i : K) := if i∈s then R i else ∅
  have fit (i : K) : L i⊆U ∧ (L i).card ≤ sz i := by
    by_cases h : i∈s
    · simpa [L,h] using And.intro (inside i h) (lo i h)
    · simp [L,h]
  choose Q cover sub size using fun i=>exists_subsuperset_card_eq (fit i).1 (fit i).2 (hi i)
  exact ⟨Q,fun i h=>by simpa [L,h] using cover i,sub,size⟩

private theorem partial_pairs (R : K→Finset K) (s : Finset K) (size : s.card ≤ 12)
    (small : ∀i∈s,(R i).card ≤ 2) : joint R s := by
  obtain ⟨T,sub,_,card⟩ := exists_subsuperset_card_eq (subset_univ s) size
    (by decide : 12≤(univ : Finset K).card)
  obtain ⟨Q,incl,_,sizes⟩ := extend R s univ (fun _=>2) (fun i _=>subset_univ _) small (fun _=>by decide)
  exact shrink R Q s T sub incl (ToroidalSide42Pairs.twelve Q T card (fun i _=>sizes i))

theorem pairs_profile (R : K→Finset K) (s : Finset K) (r : List ℕ)
    (order : r.Perm (s.toList.map (fun i=>(R i).card)))
    (cap : r.length ≤ 12) (small : r.all (·≤2)) : joint R s := by
  have len := order.length_eq
  simp only [List.length_map,length_toList] at len
  apply partial_pairs R s (by omega)
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp small _ (order.mem_iff.mpr
    (List.mem_map.mpr ⟨i,mem_toList.mpr hi,rfl⟩)))

end ToroidalSide42Pad

namespace ToroidalSide42Horizontal
open Finset ToroidalSide35Difference ToroidalThreeHorizontal ToroidalSide42Profiles
abbrev K := Fin 42
variable {I : Type*} [DecidableEq I]
def Placed (R : I → Finset K) (s : Finset I) := ∃ h : I → K,
  ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))

theorem difference_cost (A B C : Finset K) (ac : A⊆C) (bc : B⊆C) {w : ℕ} (width : C.card ≤ w) :
    (diff B A).card ≤ bill w A.card B.card := by
  have basic : (diff B A).card ≤ B.card*A.card := by
    simpa only [diff,card_product] using card_image_le (s:=B×ˢA) (f:=fun z => z.1-z.2)
  have lim := (card_le_card (union_subset bc ac)).trans width
  have eq := card_union_add_card_inter B A
  have saving := ToroidalSharedRows.overlap_saving B A
  rw [Nat.mul_comm B.card] at saving basic
  unfold bill
  omega

/-- Forbidden shifts for one extra row after placing an indexed set of rows. -/
def blocked (R : I → Finset K) (h : I → K) (s : Finset I) (X : Finset K) :=
  s.biUnion (fun j => shift (diff (R j) X) (h j))

theorem blocked_bound (R : I → Finset K) (h : I → K) (s : Finset I) (X C : Finset K)
    {w : ℕ} (width : C.card ≤ w) (xc : X⊆C) (inside : ∀ j∈s,R j⊆C) :
    (blocked R h s X).card ≤ ∑ j∈s,bill w X.card (R j).card := by
  apply (card_biUnion_le (s:=s) (t:=fun j => shift (diff (R j) X) (h j))).trans
  apply sum_le_sum
  intro j hj
  simpa only [shift,card_map] using difference_cost X (R j) C xc (inside j hj) width

theorem disjoint_of_free (R : I → Finset K) (h : I → K) (s : Finset I) (X : Finset K)
    (z : K) (free : z∉blocked R h s X) (j : I) (hj : j∈s) : Disjoint (shift X z) (shift (R j) (h j)) := by
  apply disjoint_left.mpr
  intro y ay by'
  obtain ⟨a,ha,ae⟩ := mem_map.mp ay
  obtain ⟨b,hb,be⟩ := mem_map.mp by'
  change a+z=y at ae
  change b+h j=y at be
  apply free
  refine mem_biUnion.mpr ⟨j,hj,mem_map.mpr ⟨b-a,?_,?_⟩⟩
  · exact mem_image.mpr ⟨(b,a),mem_product.mpr ⟨hb,ha⟩,rfl⟩
  · change b-a+h j=z
    calc b-a+h j = b+h j-a := by abel
         _ = z := by rw [be,←ae]; abel

theorem run (R : I → Finset K) (C : Finset K) (w : ℕ) (width : C.card ≤ w)
    (todo prev : List I) (nd : (prev++todo).Nodup)
    (inside : ∀ i∈prev++todo,R i⊆C)
    (budget : shared w (prev.map (fun i => (R i).card)) (todo.map (fun i => (R i).card))=true)
    (initial : Placed R prev.toFinset) : Placed R (prev++todo).toFinset := by
  classical
  induction todo generalizing prev with
  | nil => simpa using initial
  | cons i rest ih =>
    let s := prev.toFinset
    have perm : (prev++i::rest).Perm ((i::prev)++rest) := List.perm_middle
    have next := perm.nodup_iff.mp nd
    have fresh : i∉s := by
      intro hi
      exact (List.nodup_cons.mp next).1 (List.mem_append_left _ (List.mem_toFinset.mp hi))
    have old (j) (hj:j∈s) := inside j (List.mem_append_left _ (List.mem_toFinset.mp hj))
    have xc := inside i (List.mem_append_right _ (List.mem_cons_self ..))
    obtain ⟨h,prevOk⟩ := initial
    obtain ⟨step,tail⟩ := Bool.and_eq_true_iff.mp budget
    have amount := of_decide_eq_true step
    have estimate := blocked_bound R h s (R i) C width xc old
    have nodup := (List.nodup_append.mp nd).1
    rw [List.sum_toFinset _ nodup] at estimate
    simp only [List.map_map,Function.comp_def] at amount
    obtain ⟨z,_,free⟩ := exists_mem_notMem_of_card_lt_card
      (show (blocked R h s (R i)).card < (univ : Finset K).card by
        rw [card_univ,Fintype.card_fin]; exact estimate.trans_lt amount)
    let v := Function.update h i z
    have atOld (j) (hj:j∈s) : v j=h j := Function.update_of_ne (fun (e:j=i) => fresh (e ▸ hj)) _ _
    have atI : v i=z := by simp [v]
    have built : Placed R (i::prev).toFinset := by
      rw [List.toFinset_cons]
      refine ⟨v,fun a ha b hb ne => ?_⟩
      rcases mem_insert.mp ha with id|ao
      · subst a
        have bo := (mem_insert.mp hb).resolve_left ne.symm
        simpa only [atI,atOld _ bo] using disjoint_of_free R h s (R i) z free b bo
      rcases mem_insert.mp hb with id|bo
      · subst b
        simpa only [atOld _ ao,atI] using (disjoint_of_free R h s (R i) z free a ao).symm
      · simpa only [atOld _ ao,atOld _ bo] using prevOk a ao b bo ne
    have result := ih (i::prev) next (fun j hj => inside j (perm.mem_iff.mpr hj)) tail built
    simpa only [List.toFinset_eq_of_perm _ _ perm] using result

theorem from_shared (R : I → Finset K) (C : Finset K) (w : ℕ) (width : C.card ≤ w) (ids : List I)
    (nd : ids.Nodup) (inside : ∀ i∈ids,R i⊆C)
    (budget : shared w [] (ids.map (fun i => (R i).card))=true) : Placed R ids.toFinset := by
  simpa using run R C w width ids [] (by simpa using nd) (by simpa using inside) budget
    ⟨fun _ => 0,by simp⟩

theorem safe_implies_shared (w : ℕ) (prior todo : List ℕ)
    (safe : ToroidalSide42Profiles.safe prior.sum todo=true) : shared w prior todo=true := by
  induction todo generalizing prior with
  | nil => rfl
  | cons k xs ih =>
    obtain ⟨cost,tail⟩ := Bool.and_eq_true_iff.mp safe
    have aux (p : List ℕ) : (p.map (bill w k)).sum ≤ k*p.sum := by
      induction p with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons,List.sum_cons,Nat.mul_add]
        exact Nat.add_le_add (Nat.sub_le _ _) ih
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true ((aux prior).trans_lt (of_decide_eq_true cost)),ih (k::prior) ?_⟩
    simpa only [List.sum_cons,Nat.add_comm k] using tail

end ToroidalSide42Horizontal

namespace ToroidalSide42Horizontal
open Finset ToroidalThreeHorizontal ToroidalSide35Difference ToroidalSide42Profiles
variable {I : Type*} [DecidableEq I]

/-- Equal allowed sets of size k² grow under subtraction when k² does
not divide 42. This leaves some relative shift outside the k-by-k differences. -/
private theorem offsets (k : ℕ) (positive : 0 < k*k) (ndvd : ¬ k*k ∣ 42)
    (A B P Q : Finset K) (a : A.card=k) (b : B.card=k)
    (p : P.card=k*k) (q : Q.card=k*k) :
    ∃ u∈P, ∃ v∈Q, Disjoint (shift A u) (shift B v) := by
  let m := k*k
  have small : (diff B A).card ≤ m := by
    simpa only [m,diff,card_product,b,a] using card_image_le (s:=B×ˢA) (f:=fun z => z.1-z.2)
  have pos : 0 < m := positive
  have large : m < (diff P Q).card := by
    by_contra! le
    obtain ⟨H,_,lo,hi⟩ := difference_subgroup_budget (u:=m) (s:=m) p q pos
      (by omega) (by omega) le
    have card : Nat.card H=m := le_antisymm (Nat.le_of_mul_le_mul_right hi pos) lo
    have dvd := H.card_addSubgroup_dvd_card
    rw [card,Nat.card_eq_fintype_card (α:=K),Fintype.card_fin] at dvd
    exact ndvd dvd
  obtain ⟨d,hit,miss⟩ := exists_mem_notMem_of_card_lt_card (small.trans_lt large)
  obtain ⟨⟨u,v⟩,pair,eq⟩ := mem_image.mp hit
  change u-v=d at eq
  refine ⟨u,(mem_product.mp pair).1,v,(mem_product.mp pair).2,disjoint_left.mpr ?_⟩
  intro z hz bz
  obtain ⟨x,hx,xe⟩ := mem_map.mp hz
  obtain ⟨y,hy,ye⟩ := mem_map.mp bz
  change x+u=z at xe
  change y+v=z at ye
  apply miss
  refine mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,?_⟩
  change y-x=d
  rw [←eq]
  apply sub_eq_sub_iff_add_eq_add.mpr
  simpa [add_comm] using ye.trans xe.symm

private theorem append_two (k : ℕ) (pos : 0 < k*k) (ndvd : ¬ k*k ∣ 42) (R : I → Finset K) (s : Finset I) (i j : I)
    (fi : i∉s) (fj : j∉s) (ne : i≠j) (a : (R i).card=k) (b : (R j).card=k)
    (C : Finset K) (width : C.card ≤ 42) (ci : R i⊆C) (cj : R j⊆C) (inside : ∀ x∈s,R x⊆C)
    (bound : (∑ x∈s,bill 42 k (R x).card)+k*k ≤ 42) (initial : Placed R s) :
    Placed R (insert i (insert j s)) := by
  classical
  obtain ⟨h,apart⟩ := initial
  let allow (x : I) := (blocked R h s (R x))ᶜ
  have enough (x) (card : (R x).card=k) (xc : R x⊆C) : k*k ≤ (allow x).card := by
    have le := blocked_bound R h s (R x) C width xc inside
    rw [card] at le
    simp only [allow,card_compl,Fintype.card_fin]
    omega
  obtain ⟨P,pc,p⟩ := exists_subset_card_eq (enough i a ci)
  obtain ⟨Q,qc,q⟩ := exists_subset_card_eq (enough j b cj)
  obtain ⟨u,hu,v,hv,uv⟩ := offsets k pos ndvd (R i) (R j) P Q a b p q
  let g (x : I) := if x=i then u else if x=j then v else h x
  have ai : g i=u := by simp [g]
  have aj : g j=v := by simp [g,ne.symm]
  have old (x) (hx:x∈s) : g x=h x := by
    have ni : x≠i := fun e => fi (e ▸ hx)
    have nj : x≠j := fun e => fj (e ▸ hx)
    simp [g,ni,nj]
  refine ⟨g,?_⟩
  intro x hx y hy xy
  simp only [mem_insert] at hx hy
  rcases hx with rfl|rfl|hx <;> rcases hy with rfl|rfl|hy
  · exact (xy rfl).elim
  · simpa only [ai,aj] using uv
  · rw [ai,old _ hy]; exact disjoint_of_free R h s _ u (mem_compl.mp (pc hu)) y hy
  · simpa only [ai,aj] using uv.symm
  · exact (xy rfl).elim
  · rw [aj,old _ hy]; exact disjoint_of_free R h s _ v (mem_compl.mp (qc hv)) y hy
  · rw [ai,old _ hx]; exact (disjoint_of_free R h s _ u (mem_compl.mp (pc hu)) x hx).symm
  · rw [aj,old _ hx]; exact (disjoint_of_free R h s _ v (mem_compl.mp (qc hv)) x hx).symm
  · rw [old _ hx,old _ hy]; exact apart x hx y hy xy

theorem tail_two (R : I → Finset K) (C : Finset K) (ids : List I) (nd : ids.Nodup)
    (inside : ∀i∈ids, R i⊆C) (k : ℕ) (pos : 0 < k*k) (ndvd : ¬ k*k ∣ 42) (preSizes : List ℕ)
    (eq : ids.map (fun i => (R i).card)=preSizes++[k,k])
    (good : shared C.card [] preSizes=true) (small : (preSizes.map (bill 42 k)).sum+k*k ≤ 42) :
    Placed R ids.toFinset := by
  classical
  obtain ⟨pre,tail,rfl,sizes,rest⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨i,tail,rfl,ci,rest⟩ := List.map_eq_cons_iff.mp rest
  obtain ⟨j,tail,rfl,cj,rest⟩ := List.map_eq_cons_iff.mp rest
  have nil := List.map_eq_nil_iff.mp rest
  subst tail
  obtain ⟨ndPre,ndLast,dis⟩ := List.nodup_append.mp nd
  have placed := from_shared R C C.card le_rfl pre ndPre (fun x hx => inside x (List.mem_append_left _ hx))
    (sizes ▸ good)
  have fi : i∉pre.toFinset := fun h => dis i (List.mem_toFinset.mp h) i (by simp) rfl
  have fj : j∉pre.toFinset := fun h => dis j (List.mem_toFinset.mp h) j (by simp) rfl
  have ne : i≠j := by simpa using ndLast
  have bound : (∑ x∈pre.toFinset,bill 42 k (R x).card)+k*k ≤ 42 := by
    rw [←sizes,List.map_map] at small
    simpa only [List.sum_toFinset _ ndPre,Function.comp_def] using small
  have result := append_two k pos ndvd R pre.toFinset i j fi fj ne ci cj univ (by decide)
    (subset_univ _) (subset_univ _) (fun _ _ => subset_univ _) bound placed
  have same : (pre++[i,j]).toFinset=insert i (insert j pre.toFinset) := by ext; simp
  rwa [same]
end ToroidalSide42Horizontal

namespace ToroidalSide42Horizontal
open Finset ToroidalSide42Profiles ToroidalSide42Numeric
variable {I : Type*} [DecidableEq I]

private theorem bill_sum (k : ℕ) (l : List ℕ) : (l.map (bill 42 k)).sum ≤ k*l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add (Nat.sub_le _ _) ih

theorem from_two_last (R : I → Finset K) (C : Finset K) (ids : List I) (nd : ids.Nodup)
    (inside : ∀i∈ids,R i⊆C) (r : List ℕ) (shape : r=ids.map (fun i => (R i).card))
    (ready : twoLast C.card r=true) : Placed R ids.toFinset := by
  unfold twoLast at ready
  generalize rev : r.reverse=xs at ready
  rcases xs with _|⟨k,xs⟩
  · contradiction
  rcases xs with _|⟨j,others⟩
  · contradiction
  obtain ⟨card,good⟩ := Bool.and_eq_true_iff.mp ready
  obtain ⟨ne,lim⟩ := of_decide_eq_true card
  subst j
  have eq : ids.map (fun i => (R i).card)=others.reverse++[k,k] := by
    rw [←shape]; simpa [List.append_assoc] using congrArg List.reverse rev
  rcases lim with ⟨rfl,small⟩|⟨rfl,small⟩
  · apply tail_two R C ids nd inside 2 (by decide) (by decide) others.reverse eq good
    have h := bill_sum 2 others.reverse
    rw [List.sum_reverse] at h
    omega
  · apply tail_two R C ids nd inside 3 (by decide) (by decide) others.reverse eq good
    have h := bill_sum 3 others.reverse
    rw [List.sum_reverse] at h
    omega
end ToroidalSide42Horizontal

namespace ToroidalSide42Parity
open Finset ToroidalThreeHorizontal ToroidalSide35Difference
abbrev K := Fin 42

def parity (x : K) : Fin 2 := ⟨x.val%2,Nat.mod_lt _ (by decide)⟩
def part (F : Finset K) (r : Fin 2) := F.filter (fun x => parity x=r)
def even (F : Finset K) := (part F 0).card
def odd (F : Finset K) := (part F 1).card
def mono (n : ℕ) : Bool := n==0 || n==3

private theorem padd : ∀x y : K, parity (x+y)=parity x+parity y := by decide +kernel
private theorem psub : ∀x y : K, parity (x-y)=parity x-parity y := by decide +kernel
private theorem all_even : even univ=21 := by decide +kernel

private theorem sizes (F : Finset K) : even F+odd F=F.card := by
  have other : part F 1=F.filter (fun x => ¬parity x=0) := by
    ext x
    simp only [part,mem_filter,and_congr_right_iff]
    intro _
    generalize parity x=j; fin_cases j <;> decide
  change (part F 0).card+(part F 1).card=F.card
  rw [other]; exact card_filter_add_card_filter_not _

private theorem after_shift (F : Finset K) (u : K) (r : Fin 2) :
    part (shift F u) r=shift (part F (r-parity u)) u := by
  ext x
  constructor
  · intro hx
    obtain ⟨mf,rx⟩ := mem_filter.mp hx
    obtain ⟨z,mz,ze⟩ := mem_map.mp mf
    change z+u=x at ze
    rw [←ze,padd] at rx
    exact mem_map.mpr ⟨z,mem_filter.mpr ⟨mz,eq_sub_of_add_eq rx⟩,ze⟩
  · intro hx
    obtain ⟨z,hz,ze⟩ := mem_map.mp hx
    obtain ⟨mz,rz⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_map.mpr ⟨z,mz,ze⟩,?_⟩
    change z+u=x at ze
    rw [←ze,padd,rz,sub_add_cancel]

private theorem even_shift (F : Finset K) (u : K) (h : parity u=0) : even (shift F u)=even F := by
  change (part _ _).card=_; rw [after_shift,h,sub_zero]; exact card_map _

private theorem flip (F : Finset K) : even (shift F 1)=odd F := by
  change (part _ _).card=_; rw [after_shift]; exact card_map _

private theorem twice (A : Finset K) (v u : K) : shift (shift A v) u=shift A (v+u) := by
  ext z
  simp only [shift,mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y,⟨a,ha,rfl⟩,rfl⟩; exact ⟨a,ha,(add_assoc ..).symm⟩
  · rintro ⟨a,ha,rfl⟩; exact ⟨a+v,⟨a,ha,rfl⟩,add_assoc ..⟩

private theorem zero_shift (A : Finset K) : shift A 0=A := by
  ext z
  constructor
  · intro hz; obtain ⟨x,hx,eq⟩ := mem_map.mp hz; change x+0=z at eq; simpa only [←eq,add_zero] using hx
  · intro hz; exact mem_map.mpr ⟨z,hz,by change z+0=z; simp⟩

private theorem maxdiff (A B : Finset K) : (diff A B).card ≤ A.card*B.card := by
  simpa only [diff,card_product] using card_image_le (s:=A×ˢB) (f:=fun p=>p.1-p.2)

/-- For an even shift of A into F, only even-even and odd-odd source pairs can collide. -/
private theorem even_free (F A : Finset K) (room : even F*even A+odd F*odd A<21) :
    ∃u : K, parity u=0 ∧ Disjoint F (shift A u) := by
  let bad := diff (part F 0) (part A 0)∪diff (part F 1) (part A 1)
  have cap : bad.card < (part univ 0).card := by
    change bad.card < even univ; rw [all_even]
    exact ((card_union_le _ _).trans (Nat.add_le_add (maxdiff _ _) (maxdiff _ _))).trans_lt room
  obtain ⟨u,hu,ok⟩ := exists_mem_notMem_of_card_lt_card cap
  have up := (mem_filter.mp hu).2
  refine ⟨u,up,disjoint_left.mpr ?_⟩
  intro y hy hb
  obtain ⟨x,hx,eq⟩ := mem_map.mp hb
  change x+u=y at eq
  have same : parity x=parity y := by rw [←eq,padd,up,add_zero]
  have make (r : Fin 2) (rp : parity y=r) : u∈diff (part F r) (part A r) := by
    refine mem_image.mpr ⟨(y,x),mem_product.mpr ⟨mem_filter.mpr ⟨hy,rp⟩,mem_filter.mpr ⟨hx,same.trans rp⟩⟩,?_⟩
    change y-x=u; rw [←eq]; abel
  apply ok
  have split : parity y=0 ∨ parity y=1 := by generalize parity y=t; fin_cases t <;> decide
  rcases split with h|h
  · exact mem_union_left _ (make 0 h)
  · exact mem_union_right _ (make 1 h)

/-- Place one row with the requested number of marks in even columns. -/
theorem put (F A : Finset K) (n : ℕ) (size : A.card=3) (limit : n ≤ 3)
    (kind : mono (even A)=mono n) (room : n*even F+(3-n)*odd F<21) :
    ∃u : K, Disjoint F (shift A u) ∧ even (shift A u)=n ∧ odd (shift A u)=3-n := by
  have sum := sizes A
  have choose : even A=n ∨ odd A=n := by
    have small : even A ≤ 3 := by omega
    interval_cases n <;> interval_cases h : even A <;> simp [mono] at kind <;> omega
  have orientation : ∃v : K, even (shift A v)=n := by
    rcases choose with e|e
    · exact ⟨0,by rw [zero_shift,e]⟩
    · exact ⟨1,(flip A).trans e⟩
  obtain ⟨v,ev⟩ := orientation
  have total := sizes (shift A v)
  have cc : (shift A v).card=3 := (card_map _).trans size
  have od : odd (shift A v)=3-n := by omega
  obtain ⟨u,eu,free⟩ := even_free F (shift A v) (by rw [ev,od]; simpa [Nat.mul_comm] using room)
  have es := (even_shift (shift A v) u eu).trans ev
  rw [twice] at free es
  have both := sizes (shift A (v+u))
  have actual : (shift A (v+u)).card=3 := (card_map _).trans size
  exact ⟨v+u,free,es,by omega⟩

theorem add_parts (F A : Finset K) (free : Disjoint F A) (r : Fin 2) :
    (part (F∪A) r).card=(part F r).card+(part A r).card := by
  have eq : part (F∪A) r=part F r∪part A r := by ext; simp [part]; tauto
  rw [eq]; exact card_union_of_disjoint (free.mono (filter_subset _ _) (filter_subset _ _))

end ToroidalSide42Parity

namespace ToroidalSide42Parity
open Finset ToroidalThreeHorizontal
variable {I : Type*} [DecidableEq I]

def plan : Fin 7→List ℕ := fun m => match m.val with
  | 0 => [1,1,1,1,1,2]
  | 1 => [0,1,1,1,2,2]
  | 2 => [0,0,1,1,2,2]
  | 3 => [0,0,0,1,2,2]
  | 4 => [0,0,0,3,2,2]
  | 5 => [0,0,0,3,2,3]
  | _ => [0,0,0,3,3,3]

def valid (e o : ℕ) : List ℕ → Bool
  | [] => true
  | a::rest => decide (a ≤ 3 ∧ a*e+(3-a)*o<21) && valid (e+a) (o+(3-a)) rest

private theorem verified : ∀m : Fin 7, valid 0 0 (plan m)=true ∧ ∀t : Bool,
    ((plan m).filter (fun a => mono a==t)).length=(if t then m.val else 6-m.val) := by decide +kernel

/-- Carry out a sequence of requested even-row counts while avoiding F. -/
theorem place_plan (R : I→Finset K) (s : Finset I) (three : ∀i∈s,(R i).card=3)
    (F : Finset K) (steps : List ℕ) (ok : valid (even F) (odd F) steps=true)
    (counts : ∀t : Bool, (s.filter (fun i => mono (even (R i))=t)).card=(steps.filter (fun a => mono a==t)).length) :
    ∃h : I→K, (∀i∈s,Disjoint F (shift (R i) (h i))) ∧
      ∀i∈s,∀j∈s,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  induction steps generalizing F s with
  | nil =>
    have empty : s=∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => by
      have pos : 0<(s.filter (fun j => mono (even (R j))=mono (even (R i)))).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
      have eq := counts (mono (even (R i)))
      simp only [List.filter_nil,List.length_nil] at eq
      exact (by omega : False))
    exact ⟨fun _ => 0,by simp [empty],by simp [empty]⟩
  | cons a steps ih =>
    obtain ⟨bound,next⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨lim,room⟩ := of_decide_eq_true bound
    have n := counts (mono a)
    simp at n
    obtain ⟨i,mem⟩ := card_pos.mp (by omega : 0<(s.filter (fun i => mono (even (R i))=mono a)).card)
    obtain ⟨hi,kind⟩ := mem_filter.mp mem
    obtain ⟨u,fit,ue,uo⟩ := put F (R i) a (three i hi) lim kind room
    let W := shift (R i) u
    have e : even (F∪W)=even F+a := (add_parts F W fit 0).trans (congrArg (fun n => even F+n) ue)
    have o : odd (F∪W)=odd F+(3-a) := (add_parts F W fit 1).trans (congrArg (fun n => odd F+n) uo)
    have rest (t : Bool) : ((s.erase i).filter (fun j => mono (even (R j))=t)).card=(steps.filter (fun b => mono b==t)).length := by
      let bin := s.filter (fun j => mono (even (R j))=t)
      have eq : (s.erase i).filter (fun j => mono (even (R j))=t)=bin.erase i := by ext; simp [bin]; tauto
      rw [eq]
      have all := counts t
      by_cases same : mono a=t
      · have has : i∈bin := mem_filter.mpr ⟨hi,kind.trans same⟩
        rw [card_erase_of_mem has]; simp [same] at all; change bin.card=_ at all; omega
      · have absent : i∉bin := fun h => same (kind.symm.trans (mem_filter.mp h).2)
        rw [erase_eq_of_notMem absent]; simpa [bin,same] using all
    obtain ⟨h,clear,apart⟩ := ih (s.erase i) (fun j hj => three j (mem_of_mem_erase hj)) (F∪W) (by simpa [e,o] using next) rest
    let v := Function.update h i u
    have old (j) (hj:j≠i) : v j=h j := Function.update_of_ne hj _ _
    have atI : v i=u := by simp [v]
    refine ⟨v,?_,?_⟩
    · intro j hj
      by_cases same : j=i
      · subst j; simpa only [atI] using fit
      · rw [old _ same]; exact (disjoint_union_left.mp (clear j (mem_erase.mpr ⟨same,hj⟩))).1
    · intro j hj l hl ne
      by_cases same : j=i
      · subst j; rw [atI,old _ ne.symm]; exact (disjoint_union_left.mp (clear l (mem_erase.mpr ⟨ne.symm,hl⟩))).2
      by_cases eq : l=i
      · subst l; rw [atI,old _ ne]; exact (disjoint_union_left.mp (clear j (mem_erase.mpr ⟨ne,hj⟩))).2.symm
      rw [old _ same,old _ eq]; exact apart j (mem_erase.mpr ⟨same,hj⟩) l (mem_erase.mpr ⟨eq,hl⟩) ne

/-- Every six triple rows pack on side 42, at arbitrary column positions. -/
theorem of_six (R : I→Finset K) (s : Finset I) (count : s.card=6) (three : ∀i∈s,(R i).card=3) :
    ∃h : I→K, ∀i∈s,∀j∈s,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  let m0 := (s.filter (fun i => mono (even (R i))=true)).card
  have cap := card_filter_le s (fun i => mono (even (R i))=true)
  let m : Fin 7 := ⟨m0,by change (s.filter _).card<7; omega⟩
  have shape := verified m
  have counts (t : Bool) : (s.filter (fun i => mono (even (R i))=t)).card=((plan m).filter (fun a => mono a==t)).length := by
    rw [shape.2 t]
    cases t with
    | true => rfl
    | false =>
      have split := card_filter_add_card_filter_not (s:=s) (fun i => mono (even (R i))=true)
      have eq : s.filter (fun i => ¬mono (even (R i))=true)=s.filter (fun i => mono (even (R i))=false) := by ext; simp
      rw [eq,count] at split
      change (s.filter (fun i => mono (even (R i))=false)).card=6-(s.filter (fun i => mono (even (R i))=true)).card
      omega
  obtain ⟨h,_,apart⟩ := place_plan R s three ∅ (plan m) (by simpa [even,odd,part] using shape.1) counts
  exact ⟨h,apart⟩

theorem triples (R : Fin 6→Finset K) (three : ∀i,(R i).card=3) :
    ∃h : Fin 6→K, ∀i j,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  obtain ⟨h,apart⟩ := of_six R univ (by simp) (fun i _ => three i)
  exact ⟨h,fun i j => apart i (mem_univ _) j (mem_univ _)⟩

end ToroidalSide42Parity

namespace ToroidalSide42Four

/-- Four of the five possible source columns, listed in lexicographic order. -/
def tri : ℕ → List ℕ
  | 0 => [0,1,2,3]
  | 1 => [0,1,2,4]
  | 2 => [0,1,3,4]
  | 3 => [0,2,3,4]
  | 4 => [1,2,3,4]
  | _ => []

def labels (q : ℕ) (X : Fin 5 → Fin 42) := List.ofFn (fun i : Fin 5 => (X i-X 0).val%q)

def residue (q a b : ℕ) := (a+q-b)%q

def pairCount (q : ℕ) (L : List ℕ) (a b d : ℕ) :=
  ((tri a).map fun i => ((tri b).filter fun j =>
      decide (residue q (L.getD i 0) (L.getD j 0)=d)).length).sum

def common (a b : ℕ) := ((tri a).filter (fun i => decide (i∈tri b))).length

/-- At residue zero all pairs of equal source labels forbid the same shift. -/
def fee (q : ℕ) (L : List ℕ) (a b d : ℕ) :=
  pairCount q L a b d - (if d=0 then common a b-1 else 0)

def charge (q : ℕ) (L : List ℕ) (earlier later : ℕ×ℕ) :=
  fee q L earlier.1 later.1 (residue q later.2 earlier.2)

def advance (q : ℕ) (L : List ℕ) (prior : List (ℕ×ℕ)) : List (ℕ×ℕ) → Bool
  | [] => true
  | p::ps => decide ((prior.map (fun a => charge q L a p)).sum < 42/q) &&
      advance q L (p::prior) ps

end ToroidalSide42Four

namespace ToroidalSide42Four
open Finset

def parity (x : Fin 42) : Fin 2 := ⟨x.val%2,Nat.mod_lt _ (by decide)⟩

private theorem parity_sub : ∀x y : Fin 42, (x-y).val%2=(parity x-parity y).val := by decide +kernel

private def norm (m : ℕ) : List ℕ := if m=0 then [0,0,0,0,0]
  else List.replicate m 0 ++ List.replicate (5-m) 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem minority : ∀p : Fin 5→Fin 2, ∃o : Fin 5→Fin 5, Function.Bijective o ∧
    ∃m : Fin 3, List.ofFn (fun i : Fin 5 => (p (o i)-p (o 0)).val)=norm m.val := by decide +kernel

private theorem padded : ∀J : Finset (Fin 5), J.card ≤ 4 →
    ∃a : Fin 5, ∀j∈J,j.val∈tri a.val := by decide +kernel

/-- Enlarge the support to five columns and each row to a labelled four-set,
ordering the columns so the parity minority occurs first. -/
theorem label_rows (S : Finset (Fin 42)) (R : Fin 4 → Finset (Fin 42)) (width : S.card ≤ 5)
    (inside : ∀i,R i⊆S) (small : ∀i,(R i).card ≤ 4) :
    ∃X : Fin 5→Fin 42, Function.Injective X ∧ ∃m : Fin 3,
      labels 2 X=(if m.val=0 then [0,0,0,0,0] else List.replicate m.val 0 ++ List.replicate (5-m.val) 1) ∧
      ∃tag : Fin 4→ℕ, (∀i,tag i<5) ∧ ∀i, ∀x∈R i, ∃j : Fin 5,j.val∈tri (tag i) ∧ X j=x := by
  classical
  obtain ⟨D,SD,five⟩ := exists_superset_card_eq width (by decide : 5 ≤ Fintype.card (Fin 42))
  let e := D.equivFinOfCardEq five
  let V : Fin 5→Fin 42 := fun i => (e.symm i).val
  obtain ⟨o,bij,m,ordered⟩ := minority (fun i => parity (V i))
  let X := V ∘ o
  have xi : Function.Injective X := (Subtype.val_injective.comp e.symm.injective).comp bij.1
  have sur (x : Fin 42) (hx : x∈D) : ∃j, X j=x := by
    obtain ⟨j,hj⟩ := bij.2 (e ⟨x,hx⟩)
    refine ⟨j,?_⟩
    simp [X,V,hj]
  have ol : labels 2 X=norm m.val := by
    calc
      labels 2 X = List.ofFn (fun i : Fin 5 => (parity (V (o i))-parity (V (o 0))).val) := by
        unfold labels
        apply congrArg List.ofFn
        funext i
        exact parity_sub _ _
      _ = _ := ordered
  have each (i : Fin 4) : ∃a : Fin 5, ∀x∈R i,∃j : Fin 5,j.val∈tri a.val ∧ X j=x := by
    let J := (univ : Finset (Fin 5)).filter (fun j => X j∈R i)
    have sub : J.image X ⊆ R i := by
      intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hj).2
    have hs := card_le_card sub
    rw [card_image_of_injective _ xi] at hs
    obtain ⟨a,cover⟩ := padded J (hs.trans (small i))
    refine ⟨a,?_⟩
    intro x hx
    obtain ⟨j,rfl⟩ := sur x (SD (inside i hx))
    exact ⟨j,cover j (mem_filter.mpr ⟨mem_univ _,hx⟩),rfl⟩
  choose a ha using each
  exact ⟨X,xi,m,ol,fun i => (a i).val,fun i => (a i).isLt,ha⟩

end ToroidalSide42Four

namespace ToroidalSide42Four

def colors (m : ℕ) : List ℕ := if m=0 then [0,0,0,0,0] else List.replicate m 0 ++ List.replicate (5-m) 1

private def templates : ℕ → List (List (ℕ×ℕ))
  | 0 => [[(0,0),(1,0),(2,1),(3,1)]]
  | 1 => [[(0,0),(1,0),(2,0),(3,1)],[(0,0),(1,0),(2,1),(3,1)]]
  | 2 => [[(0,0),(1,0),(2,0),(3,0)],[(0,0),(1,0),(2,0),(3,1)]]
  | _ => []

def actual (r : List ℕ) (t : List (ℕ×ℕ)) :=
  t.map fun p => (r.getD p.1 5,p.2)

def passes (q m : ℕ) (L rows : List ℕ) := (templates m).any fun t =>
  let mv := actual rows t
  advance q L [] mv && decide ((mv.map Prod.fst).Perm rows ∧ ∀p∈mv, p.2 < q)

theorem unpack {q m : ℕ} {L rows : List ℕ} (h : passes q m L rows=true) :
    ∃ mv : List (ℕ×ℕ), (mv.map Prod.fst).Perm rows ∧ (∀p∈mv,p.2 < q) ∧
      advance q L [] mv=true := by
  obtain ⟨t,_,ok⟩ := List.any_eq_true.mp h
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨v,res⟩ := of_decide_eq_true b
  exact ⟨_,v,res,a⟩

def multis : ℕ → ℕ → List (List ℕ)
  | 0,_ => [[]]
  | n+1,low => (List.range (5-low)).flatMap fun j =>
      (multis n (low+j)).map ((low+j)::·)

theorem mem_multis (l : List ℕ) (low : ℕ) (sorted : l.Pairwise (·≤·))
    (range : ∀k∈l, low ≤ k ∧ k<5) : l∈multis l.length low := by
  induction l generalizing low with
  | nil => simp [multis]
  | cons a l ih =>
    have ha := range a (by simp)
    obtain ⟨hl,hs⟩ := List.pairwise_cons.mp sorted
    simp only [List.length_cons,multis,List.mem_flatMap,List.mem_range,List.mem_map]
    refine ⟨a-low,by omega,l,?_,by rw [show low+(a-low)=a by omega]⟩
    rw [show low+(a-low)=a by omega]
    exact ih a hs (fun k hk => ⟨hl k hk,(range k (by simp [hk])).2⟩)


set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem checked (m : ℕ) (hm : m ≤ 2) :
    (multis 4 0).all (passes 2 m (colors m))=true := by
  interval_cases m <;> decide +kernel

theorem choose_order (X : Fin 5 → Fin 42) (_inj : Function.Injective X) (m : ℕ) (hm : m ≤ 2)
    (par : labels 2 X=colors m) (row : List ℕ) (ln : row.length=4) (tags : ∀t∈row,t<5) :
    ∃ mv : List (ℕ×ℕ), (mv.map Prod.fst).Perm row ∧ (∀p∈mv,p.2<2) ∧
      advance 2 (labels 2 X) [] mv=true := by
  let r := row.mergeSort (fun a b => decide (a ≤ b))
  have perm : r.Perm row := List.mergeSort_perm _ _
  have ordered : r.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) row
  have rc := mem_multis r 0 ordered (fun k hk => ⟨Nat.zero_le _,tags k (perm.mem_iff.mp hk)⟩)
  rw [perm.length_eq.trans ln] at rc
  obtain ⟨mv,pr,hr,cert⟩ := unpack (List.all_eq_true.mp (checked m hm) r rc)
  exact ⟨mv,pr.trans perm,hr,par.symm ▸ cert⟩

end ToroidalSide42Four

namespace ToroidalSide42Four
open Finset ToroidalThreeHorizontal ToroidalSide35Difference
abbrev K := Fin 42

def bucket (q r : ℕ) : Finset K := univ.filter (fun x : K => x.val%q=r)

theorem bucket_card (q r : ℕ) (hq : q=2) (hr : r < q) : (bucket q r).card=42/q := by
  subst q
  exact (by decide +kernel : ∀i : Fin 2, (bucket 2 i.val).card=42/2) ⟨r,hr⟩

private theorem res_sub (q : ℕ) (hq : q=2) : ∀x y : K,
    (x-y).val%q=residue q (x.val%q) (y.val%q) := by subst q; decide +kernel

private theorem member {A B : Finset K} {d : K} :
    d∈diff A B ↔ ∃a∈A,∃b∈B,a-b=d := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,hp,e⟩ := mem_image.mp h
    exact ⟨a,(mem_product.mp hp).1,b,(mem_product.mp hp).2,e⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact mem_image_of_mem _ (mem_product.mpr ⟨ha,hb⟩ : (a,b)∈A×ˢB)

def denied (q r : ℕ) (A B : Finset K) (u : K) := bucket q r ∩ shift (diff A B) u

theorem free_shift {q r : ℕ} {A B : Finset K} (w u : K) (mw : w∈bucket q r)
    (free : w∉denied q r A B u) : Disjoint (shift A u) (shift B w) := by
  apply disjoint_left.mpr
  intro z left right
  obtain ⟨a,ha,ea⟩ := mem_map.mp left
  obtain ⟨b,hb,eb⟩ := mem_map.mp right
  change a+u=z at ea; change b+w=z at eb
  apply free
  refine mem_inter.mpr ⟨mw,mem_map.mpr ⟨a-b,member.mpr ⟨a,ha,b,hb,rfl⟩,?_⟩⟩
  change a-b+u=w
  calc a-b+u = a+u-b := by abel
       _ = w := by rw [ea,←eb]; abel

private def pairs (q : ℕ) (L : List ℕ) (a b d : ℕ) : List (ℕ×ℕ) :=
  (tri a).flatMap (fun i => (((tri b).filter (fun j => decide (residue q (L.getD i 0) (L.getD j 0)=d))).map (fun j => (i,j))))

private theorem pairs_length (q : ℕ) (L : List ℕ) (a b d : ℕ) :
    (pairs q L a b d).length=pairCount q L a b d := by
  simp [pairs,pairCount,List.length_flatMap]

private theorem in_pairs {q a b d i j : ℕ} {L : List ℕ} (hi : i∈tri a) (hj : j∈tri b)
    (valid : residue q (L.getD i 0) (L.getD j 0)=d) : (i,j)∈(pairs q L a b d).toFinset := by
  apply List.mem_toFinset.mpr
  exact List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨hj,decide_eq_true valid⟩,rfl⟩⟩

private theorem tri_nd (a : ℕ) : (tri a).Nodup := by unfold tri; split <;> decide

private theorem actual_label (q : ℕ) (X : Fin 5→K) (i : Fin 5) :
    (labels q X).getD i.val 0=(X i-X 0).val%q := by
  fin_cases i <;> simp [labels,List.getD]

/-- Every earlier physical row forbids at most its computed charge in the
specified residue class of candidate shifts for the later row. -/
theorem fee_bound (q : ℕ) (hq : q=2) (X : Fin 5→K)
    (before after : ℕ×ℕ) (A B : Finset K) (u : K) (ub : u.val%q=before.2)
    (_br : before.2 < q) (_ar : after.2 < q)
    (ca : ∀x∈A,∃j : Fin 5, j.val∈tri before.1 ∧ X j=x)
    (cb : ∀x∈B,∃j : Fin 5, j.val∈tri after.1 ∧ X j=x) :
    (denied q after.2 A B u).card ≤ charge q (labels q X) before after := by
  classical
  let L := labels q X
  let d := residue q after.2 before.2
  let src := (pairs q L before.1 after.1 d).toFinset
  let point (i : ℕ) : K := if h : i<5 then X ⟨i,h⟩ else 0
  let pos (p : ℕ×ℕ) := point p.1-point p.2+u
  have atPoint (i : Fin 5) : point i.val=X i := by simp [point,i.isLt]
  have cover : denied q after.2 A B u⊆src.image pos := by
    intro z hz
    obtain ⟨inClass,collision⟩ := mem_inter.mp hz
    have rz := (mem_filter.mp inClass).2
    obtain ⟨l,hl,move⟩ := mem_map.mp collision
    change l+u=z at move
    obtain ⟨x,hx,y,hy,offset⟩ := member.mp hl
    obtain ⟨i,hi,rfl⟩ := ca x hx
    obtain ⟨j,hj,rfl⟩ := cb y hy
    have eq : (X i-X 0)-(X j-X 0)=z-u := by rw [←move,←offset]; abel
    have comp := congrArg (fun v : K => v.val%q) eq
    simp only [res_sub q hq] at comp
    have allowed : residue q (L.getD i.val 0) (L.getD j.val 0)=d := by
      change residue q ((labels q X).getD _ 0) ((labels q X).getD _ 0)=residue q after.2 before.2
      rw [actual_label,actual_label,←rz,←ub]
      simpa only [res_sub q hq] using comp
    refine mem_image.mpr ⟨(i.val,j.val),in_pairs hi hj allowed,?_⟩
    change point i.val-point j.val+u=z
    rw [atPoint,atPoint,offset,move]
  have cap : src.card ≤ pairCount q L before.1 after.1 d := (List.toFinset_card_le _).trans_eq (pairs_length ..)
  have simple := ((card_le_card cover).trans (card_image_le : (src.image pos).card ≤ src.card)).trans cap
  change (denied q after.2 A B u).card ≤ pairCount q L before.1 after.1 d-(if d=0 then common before.1 after.1-1 else 0)
  by_cases dz : d=0
  · simp only [dz,if_true] at cap simple ⊢
    by_cases has : common before.1 after.1=0
    · simpa [has] using simple
    let keys := ((tri before.1).filter (fun i => decide (i∈tri after.1))).toFinset
    let diag := keys.image (fun i : ℕ => (i,i))
    have size : diag.card=common before.1 after.1 := by
      rw [show diag.card=keys.card from card_image_of_injective _ (fun _ _ e => congrArg Prod.fst e)]
      exact List.toFinset_card_of_nodup ((tri_nd _).filter _)
    have ds : diag⊆src := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
      obtain ⟨ha,hb⟩ := List.mem_filter.mp (List.mem_toFinset.mp hi)
      apply in_pairs ha (of_decide_eq_true hb)
      simp [dz,residue,Nat.add_comm]
    have limit : src.image pos ⊆ (src\diag).image pos ∪ {u} := by
      intro z hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
      by_cases shared : p∈diag
      · obtain ⟨i,_,rfl⟩ := mem_image.mp shared
        exact mem_union_right _ (by simp [pos])
      · exact mem_union_left _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨hp,shared⟩))
    have bound := (card_le_card (cover.trans limit)).trans (card_union_le _ _)
    have sc := card_sdiff_of_subset ds
    have uc : ((src\diag).image pos).card≤(src\diag).card := card_image_le
    simp only [card_singleton] at bound
    have diag_le := card_le_card ds
    omega
  · simpa [dz] using simple

end ToroidalSide42Four

namespace ToroidalSide42Four
open Finset ToroidalThreeHorizontal
abbrev I := Fin 4
private abbrev Step := I×ℕ
private def desc (tag : I→ℕ) (p : Step) : ℕ×ℕ := (tag p.1,p.2)
private def ids (l : List Step) := (l.map Prod.fst).toFinset

/-- A repeated shape can label distinct physical rows. Preserve the given order
while pairing each occurrence with its own physical row identifier. -/
private theorem attach_rows (tag : I→ℕ) (l : List I) (moves : List (ℕ×ℕ))
    (eq : l.map tag=moves.map Prod.fst) :
    ∃ steps : List Step, steps.map (desc tag)=moves ∧ steps.map Prod.fst=l := by
  induction l generalizing moves with
  | nil =>
    simp only [List.map_nil,List.nil_eq,List.map_eq_nil_iff] at eq
    exact ⟨[],by simp [eq],rfl⟩
  | cons i l ih =>
    cases moves with
    | nil => simp at eq
    | cons m ms =>
      obtain ⟨h,rest⟩ := List.cons.inj eq
      obtain ⟨steps,sm,sl⟩ := ih ms rest
      exact ⟨(i,m.2)::steps,by simp [desc,h,sm],by simp [sl]⟩

private def combined (f : Step→Finset K) : List Step→Finset K
  | [] => ∅
  | p::l => f p∪combined f l

private theorem combined_bound (f : Step→Finset K) (fee : Step→ℕ) (l : List Step)
    (each : ∀p∈l,(f p).card ≤ fee p) : (combined f l).card≤(l.map fee).sum := by
  induction l with
  | nil => simp [combined]
  | cons p l ih =>
    exact (card_union_le _ _).trans (Nat.add_le_add (each _ (by simp)) (ih (fun a ha=>each a (by simp [ha]))))

private theorem sub_combined (f : Step→Finset K) (l : List Step) (p : Step) (mem : p∈l) :
    f p⊆combined f l := by
  induction l with
  | nil => simp at mem
  | cons a l ih =>
    rcases List.mem_cons.mp mem with rfl|tail
    · exact subset_union_left
    · exact (ih tail).trans subset_union_right

private def apart (R : I→Finset K) (s : Finset I) (h : I→K) :=
  ∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))

/-- Advance through the certificate, choosing an actual shift in the assigned
residue class and retaining the shifts already chosen for earlier rows. -/
private theorem follow (q : ℕ) (hq : q=2) (X : Fin 5→K)
    (R : I→Finset K) (tag : I→ℕ)
    (inside : ∀i,∀x∈R i,∃j:Fin 5,j.val∈tri (tag i) ∧ X j=x)
    (todo prev : List Step) (h : I→K)
    (nd : (todo.map Prod.fst).Nodup) (fresh : Disjoint (ids todo) (ids prev))
    (bounds : ∀p∈todo++prev, p.2 < q) (stay : ∀p∈prev,(h p.1).val%q=p.2)
    (sep : apart R (ids prev) h) (ok : advance q (labels q X) (prev.map (desc tag)) (todo.map (desc tag))=true) :
    ∃ w, apart R (ids todo∪ids prev) w := by
  classical
  induction todo generalizing prev h with
  | nil => simpa [ids] using (show ∃w,apart R (ids prev) w from ⟨h,sep⟩)
  | cons p tail ih =>
    have ids_cons (a : Step) (t : List Step) : ids (a::t)=insert a.1 (ids t) := by simp [ids]
    obtain ⟨budget,remains⟩ := Bool.and_eq_true_iff.mp ok
    have cur := bounds p (by simp)
    let F (a : Step) := denied q p.2 (R a.1) (R p.1) (h a.1)
    let fee (a : Step) := charge q (labels q X) (desc tag a) (desc tag p)
    have billed (a : Step) (ha : a∈prev) : (F a).card ≤ fee a :=
      fee_bound q hq X (desc tag a) (desc tag p) _ _ _ (stay a ha)
        (bounds a (by simp [ha])) cur (inside a.1) (inside p.1)
    have strict : (prev.map fee).sum<42/q := by simpa only [List.map_map,Function.comp_def,fee] using of_decide_eq_true budget
    obtain ⟨w,allow,out⟩ := exists_mem_notMem_of_card_lt_card ((combined_bound F fee prev billed).trans_lt
      (strict.trans_eq (bucket_card q p.2 hq cur).symm))
    have against (i : I) (hi : i∈ids prev) :
        Disjoint (shift (R i) (h i)) (shift (R p.1) w) := by
      obtain ⟨a,ha,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      subst i
      exact free_shift w _ allow (fun h' => out (sub_combined F prev a ha h'))
    have new : p.1∉ids prev := by
      apply disjoint_left.mp fresh
      rw [ids_cons]; exact mem_insert_self _ _
    let g := Function.update h p.1 w
    have after : apart R (ids (p::prev)) g := by
      rw [ids_cons]
      intro i hi j hj ne
      rcases mem_insert.mp hi with rfl|oldI <;> rcases mem_insert.mp hj with rfl|oldJ
      · exact (ne rfl).elim
      · simpa [g,Function.update_of_ne ne.symm] using (against j oldJ).symm
      · simpa [g,Function.update_of_ne ne] using against i oldI
      · have ni : i≠p.1 := fun e=>new (e ▸ oldI)
        have nj : j≠p.1 := fun e=>new (e ▸ oldJ)
        simpa [g,Function.update_of_ne ni,Function.update_of_ne nj] using sep i oldI j oldJ ne
    have survivor : Disjoint (ids tail) (ids (p::prev)) := by
      rw [ids_cons]
      apply disjoint_left.mpr
      intro i hi hi'
      rcases mem_insert.mp hi' with rfl|orig
      · exact (List.nodup_cons.mp nd).1 (List.mem_toFinset.mp hi)
      · apply disjoint_left.mp fresh _ orig
        rw [ids_cons]; exact mem_insert_of_mem hi
    obtain ⟨u,sol⟩ := ih (p::prev) g (List.nodup_cons.mp nd).2 survivor (by
      intro a ha
      apply bounds a
      simpa [or_left_comm,or_comm,or_assoc] using ha) (by
      intro a ha
      rcases List.mem_cons.mp ha with rfl|old
      · simpa [g] using (mem_filter.mp allow).2
      · have ni : a.1≠p.1 := fun e=>new (e ▸ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,old,rfl⟩)))
        simpa [g,Function.update_of_ne ni] using stay a old) after remains
    refine ⟨u,?_⟩
    simpa [ids_cons,union_insert,insert_union] using sol

/-- Convert a certified order of shape labels and residues into four physical
row rotations. Equal labels remain distinct rows throughout the placement. -/
theorem place_order (q : ℕ) (hq : q=2) (X : Fin 5→K) (_inj : Function.Injective X)
    (R : Fin 4→Finset K) (tag : Fin 4→ℕ) (_ht : ∀i,tag i<5)
    (inside : ∀i,∀x∈R i,∃j:Fin 5,j.val∈tri (tag i) ∧ X j=x)
    (moves : List (ℕ×ℕ)) (perm : (moves.map Prod.fst).Perm (List.ofFn tag))
    (range : ∀p∈moves,p.2 < q) (ok : advance q (labels q X) [] moves=true) :
    ∃h : Fin 4→K, ∀i j,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  have lift : Relation.Comp (fun codes rows=>codes=List.map tag rows) List.Perm (moves.map Prod.fst) (List.finRange 4) := by
    rw [List.eq_map_comp_perm]
    simpa [List.finRange,List.map_ofFn] using perm
  obtain ⟨rows,eq,per⟩ := lift
  obtain ⟨steps,matchMoves,matchIds⟩ := attach_rows tag rows moves eq.symm
  have nodup := per.nodup_iff.mpr (List.nodup_finRange 4)
  have full (i : I) : i∈ids steps := List.mem_toFinset.mpr (matchIds ▸ per.mem_iff.mpr (List.mem_finRange i))
  obtain ⟨h,valid⟩ := follow q hq X R tag inside steps [] (fun _=>0) (matchIds ▸ nodup) (by simp [ids])
    (by intro a ha; apply range (desc tag a); rw [←matchMoves]; exact List.mem_map.mpr ⟨a,by simpa using ha,rfl⟩)
    (by simp) (by simp [apart,ids]) (by simpa [matchMoves] using ok)
  exact ⟨h,fun i j ne=>valid i (mem_union_left _ (full i)) j (mem_union_left _ (full j)) ne⟩

end ToroidalSide42Four

namespace ToroidalSide42Four
open Finset ToroidalThreeHorizontal

/-- Any four rows of at most four marks each, supported on the same five
physical columns, admit pairwise disjoint translates on the side-42 board. -/
theorem place (S : Finset (Fin 42)) (R : Fin 4 → Finset (Fin 42)) (width : S.card ≤ 5)
    (inside : ∀i,R i⊆S) (small : ∀i,(R i).card ≤ 4) :
    ∃h : Fin 4→Fin 42, ∀i j,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  obtain ⟨X,xi,m,colorsOK,tag,ht,contains⟩ := label_rows S R width inside small
  obtain ⟨mv,perm,range,ok⟩ := choose_order X xi m.val (by have := m.isLt; omega)
      colorsOK (List.ofFn tag) (by simp) (by
        intro t h
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
        exact ht i)
  exact place_order 2 rfl X xi R tag ht contains mv perm range ok

/-- Reindex up to four physical rows into the four slots of the common-support theorem. -/
theorem of_size_order
    (R : K→Finset K) (s C : Finset K) (r : List ℕ)
    (order : r.Perm (s.toList.map (fun i=>(R i).card)))
    (inside : ∀i∈s,R i⊆C) (width : C.card ≤ 5) (cap : r.length ≤ 4) (small : r.all (·≤4)) :
    ∃ h : K→K, ∀i∈s, ∀j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  have len := order.length_eq
  simp only [List.length_map,length_toList] at len
  obtain ⟨T,sub,_,four⟩ := exists_subsuperset_card_eq (subset_univ s) (by omega : s.card ≤ 4)
    (by decide : 4≤(univ : Finset K).card)
  let e := T.equivFinOfCardEq four
  let Q (j : Fin 4) := if (e.symm j).val∈s then R (e.symm j).val else ∅
  have properties (j : Fin 4) : Q j⊆C ∧ (Q j).card ≤ 4 := by
    by_cases yes : (e.symm j).val∈s
    · have size := of_decide_eq_true (List.all_eq_true.mp small _ (order.mem_iff.mpr
        (List.mem_map.mpr ⟨_,mem_toList.mpr yes,rfl⟩)))
      simpa [Q,yes] using And.intro (inside _ yes) size
    · simp [Q,yes]
  obtain ⟨h,sep⟩ := place C Q width (fun j=>(properties j).1) (fun j=>(properties j).2)
  let w (i : K) := if hi : i∈T then h (e ⟨i,hi⟩) else 0
  refine ⟨w,?_⟩
  intro i hi j hj ne
  let a : T := ⟨i,sub hi⟩
  let b : T := ⟨j,sub hj⟩
  have apart := sep (e a) (e b) (fun eq=>ne (congrArg Subtype.val (e.injective eq)))
  simpa [Q,w,a,b,hi,hj,sub hi,sub hj] using apart

end ToroidalSide42Four

namespace ToroidalSide42
open Finset ToroidalThreeHorizontal ToroidalSmallColumns ToroidalSide42Numeric
open ToroidalSide40Incidence ToroidalSide42Horizontal
open ToroidalSide42Profiles

theorem horizontal (R : K → Finset K) (s C : Finset K) (r : List ℕ)
    (order : r.Perm (s.toList.map (fun i => (R i).card))) (sorted : r.Pairwise (·≥·))
    (small : ∀ x∈r, 2 ≤ x) (ok : target C.card r=true) (inside : ∀ i∈s,R i⊆C) : Placed R s := by
  classical
  let size := fun i => (R i).card
  have lift : Relation.Comp (fun shape ids => shape=List.map size ids) List.Perm r s.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨ids,shape,perm⟩ := lift
  have nd := perm.nodup_iff.mpr s.nodup_toList
  have setEq := (List.toFinset_eq_of_perm _ _ perm).trans s.toList_toFinset
  have support (i) (hi:i∈ids) := inside i (Finset.mem_toList.mp (perm.mem_iff.mp hi))
  have place (h : Placed R ids.toFinset) : Placed R s := setEq ▸ h
  have cap (k : ℕ) (hk:k∈r) : k ≤ C.card := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (order.mem_iff.mp hk)
    exact card_le_card (inside i (Finset.mem_toList.mp hi))
  have head : r.headD 0 ≤ C.card := by
    cases r with
    | nil => simp
    | cons a tail => exact cap a (List.mem_cons_self ..)
  simp only [target,Bool.or_eq_true,decide_eq_true_eq,or_assoc] at ok
  rcases ok with safe|long|greedy|pair|triple|quads|tail
  · apply place
    apply from_shared R C C.card le_rfl ids nd support
    rw [←shape]
    exact safe_implies_shared C.card [] r safe
  · omega
  · exact place (from_shared R C C.card le_rfl ids nd support (shape ▸ greedy))
  · exact ToroidalSide42Pad.pairs_profile R s r order pair.1 pair.2
  · rw [triple] at order
    have len := order.length_eq
    simp only [List.length_replicate,List.length_map,length_toList] at len
    apply ToroidalSide42Parity.of_six R s len.symm
    intro i hi
    exact (List.mem_replicate.mp (order.mem_iff.mpr (List.mem_map.mpr ⟨i,mem_toList.mpr hi,rfl⟩))).2
  · exact ToroidalSide42Four.of_size_order R s C r order inside quads.1 quads.2.1 quads.2.2
  · exact place (from_two_last R C ids nd support r shape tail)

theorem core (S : Finset (K × K)) (size : S.card=42)
    (paired : ∀ p∈S, ∃ q∈S, q.2=p.2 ∧ q≠p) :
    ∃ v h : K → K, ∀ j : K, ∃! p : K × K, p∈S ∧ p.2+h (p.1+v p.2)=j := by
  classical
  apply ToroidalProfileBoard.core _ S size paired
  intro A total cols
  let C := univ.filter (fun i => (A i).Nonempty)
  obtain ⟨w,r,order,sorted,target,inside⟩ := ToroidalSide42Physical.arrange A total cols
  let R := row A univ w
  let s := univ.filter (fun y => 2≤(R y).card)
  have small (x) (hx:x∈r) : 2 ≤ x := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (order.mem_iff.mp hx)
    exact (mem_filter.mp (Finset.mem_toList.mp hi)).2
  exact ⟨w,horizontal R s C r order sorted small target (fun i _ => inside i)⟩
end ToroidalSide42

/-- One vertical and one horizontal rotation per line suffice on the side-42 board. -/
theorem ToroidalSide42.transversal_42 : OMA.S_mo_271115.hasColumnTransversal 42 := by
  apply OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1.restore_from_core
  exact ToroidalSide42.core

namespace ToroidalSide44Profiles

def cost (l : List ℕ) := (l.map (·-1)).sum

def safe (used : ℕ) : List ℕ → Bool
  | [] => true
  | k::xs => decide (k*used<44) && safe (used+k) xs

def twelve : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,2,2],[3,3,3,3,3,3],[4,4,4,4],[7,4,4],[6,5,4],[5,5,5],[9,5],[8,6],[7,7]]

def thirteen : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,2,2,2],[3,2,2,2,2,2,2,2,2,2,2,2],[4,2,2,2,2,2,2,2,2,2,2],[3,3,2,2,2,2,2,2,2,2,2],[3,3,3,3,3,3,2],[4,4,4,4,2],[7,4,4,2],[6,5,4,2],[5,5,5,2],[9,5,2],[8,6,2],[7,7,2],[4,3,3,3,3,3],[6,3,3,3,3],[5,4,3,3,3],[4,4,4,3,3],[5,4,4,4],[8,4,4],[7,5,4],[6,6,4],[11,4],[6,5,5],[10,5],[9,6],[8,7]]

private def good (l : List ℕ) := if l.Pairwise (·≥·) then
    safe 0 l || decide ((cost l=12 ∧ l∈twelve) ∨ (cost l=13 ∧ l∈thirteen)) else true

/-- The next row spends `k+1` units of the remaining excess and has `k+2` marks. -/
private def audit : ℕ → ℕ → List ℕ → Bool
  | 0, _, acc => good acc.reverse
  | f+1, budget, acc => good acc.reverse && (List.range budget).all fun k =>
      audit f (budget-(k+1)) ((k+2)::acc)

private theorem audited : audit 13 13 []=true := by decide +kernel

private theorem complete (l acc : List ℕ) (fuel budget : ℕ) (len : l.length ≤ fuel)
    (small : ∀ x∈l, 2 ≤ x) (total : cost l ≤ budget) (ok : audit fuel budget acc=true) :
    good (acc.reverse++l)=true := by
  induction l generalizing acc fuel budget with
  | nil =>
    cases fuel with
    | zero => simpa [audit] using ok
    | succ f => simpa using (Bool.and_eq_true_iff.mp ok).1
  | cons a l ih =>
    cases fuel with
    | zero => simp at len
    | succ f =>
      have ha : 2 ≤ a := small a (by simp)
      change a-1+cost l ≤ budget at total
      have steps := (Bool.and_eq_true_iff.mp ok).2
      have next := List.all_eq_true.mp steps (a-2) (List.mem_range.mpr (by omega))
      rw [show a-2+2=a by omega] at next
      have result := ih (a::acc) f (budget-(a-2+1)) (by simpa using len)
        (fun x hx => small x (by simp [hx])) (by omega) next
      simpa [List.reverse_cons,List.append_assoc] using result

/-- List all failures of descending greedy placement through excess thirteen. -/
theorem classify (l : List ℕ) (small : ∀ x∈l, 2 ≤ x) (sorted : l.Pairwise (·≥·))
    (total : cost l ≤ 13) : safe 0 l=true ∨ ((cost l=12 ∧ l∈twelve) ∨ (cost l=13 ∧ l∈thirteen)) := by
  have pos (x : ℕ) (hx : x∈l.map (·-1)) : 1 ≤ x := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have := small a ha
    omega
  have len : l.length ≤ 13 := by
    have b := List.length_le_sum_of_one_le (l.map (·-1)) pos
    simp only [List.length_map] at b
    exact b.trans total
  have result := complete l [] 13 13 len small total audited
  change good l=true at result
  unfold good at result
  rw [if_pos sorted] at result
  exact (Bool.or_eq_true_iff.mp result).imp_right of_decide_eq_true

/-- Size of the forbidden difference set when both shapes come from w columns. -/
def bill (w a b : ℕ) := a*b-(a+b-w-1)

def shared (w : ℕ) (prior : List ℕ) : List ℕ → Bool
  | [] => true
  | k::ks => decide ((prior.map (bill w k)).sum<44) && shared w (k::prior) ks

end ToroidalSide44Profiles

namespace ToroidalSide44Hist
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide44Profiles
abbrev K := Fin 44

/-- Cardinalities encoded as a dense vector, with zero outside its range. -/
def tab (q : ℕ) (f : ℕ → ℕ) := (List.range q).map f

theorem tab_at (q : ℕ) (f : ℕ → ℕ) (k : ℕ) :
    (tab q f).getD k 0=if k < q then f k else 0 := by
  by_cases h : k < q
  · rw [if_pos h,List.getD_eq_getElem _ _ (by simpa [tab] using h)]
    simp [tab]
  · rw [if_neg h,List.getD_eq_default _ _ (by simpa [tab] using Nat.le_of_not_gt h)]

theorem tab_total (q : ℕ) (f : ℕ → ℕ) : (tab q f).sum=∑ k∈range q, f k := by
  have eq : (List.range q).toFinset=range q := by ext k; simp
  simpa only [tab,eq] using (List.sum_toFinset f (List.nodup_range (n:=q))).symm

theorem body_count (t : K → ℕ) (r : List ℕ)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ t y)).toList.map t)) (k : ℕ) (hk : 2 ≤ k) :
    r.count k=(level t k).card := by
  classical
  let S := univ.filter (fun y => 2 ≤ t y)
  have eq : S.filter (fun y => t y=k) = level t k := by
    ext y
    simp only [S,level,mem_filter,mem_univ,true_and]
    exact ⟨And.right,fun h => ⟨h ▸ hk,h⟩⟩
  rw [←eq,←show ((S.toList.toFinset.filter (fun y => t y=k)).card)=(S.filter (fun y => t y=k)).card by simp,
    S.nodup_toList.card_eq_countP,order.count_eq]
  change (S.toList.map t).count k=_
  simp [List.count,List.countP_map,Function.comp_def,Bool.beq_eq_decide_eq]

theorem body_mass (t : K → ℕ) (r : List ℕ)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ t y)).toList.map t)) :
    r.sum=∑ y∈univ.filter (fun y=>2 ≤ t y),t y := by
  let S := univ.filter (fun y => 2 ≤ t y)
  exact order.sum_eq.trans ((Multiset.sum_map_toList S.val t).trans (Finset.sum_map_val S t))

theorem singles_count (t : K → ℕ) (r : List ℕ)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ t y)).toList.map t)) (total : (∑ y,t y)=44) :
    (level t 1).card=44-r.sum := by
  have split (y : K) : (if t y=1 then 1 else 0)+(if 2 ≤ t y then t y else 0)=t y := by
    split_ifs <;> omega
  have all := sum_congr (s₁ := (univ : Finset K)) rfl (fun y _ => split y)
  rw [sum_add_distrib,←card_filter,←sum_filter,←body_mass t r order,total] at all
  change (univ.filter (fun y=>t y=1)).card=44-r.sum
  omega

theorem point_upper (t : K → ℕ) (r : List ℕ)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ t y)).toList.map t))
    (sorted : r.Pairwise (·≥·)) (non : r≠[]) (y : K) : t y ≤ r.headD 0 := by
  obtain ⟨a,l,rfl⟩ := List.exists_cons_of_ne_nil non
  have head := order.mem_iff.mp (List.mem_cons_self : a∈a::l)
  obtain ⟨z,hz,eq⟩ := List.mem_map.mp head
  have lower : 2 ≤ a := eq ▸ (mem_filter.mp (mem_toList.mp hz)).2
  change t y ≤ a
  by_cases body : 2 ≤ t y
  · have hy := order.mem_iff.mpr (List.mem_map.mpr ⟨y,mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,body⟩),rfl⟩)
    rcases List.mem_cons.mp hy with h|h
    · omega
    · exact (List.pairwise_cons.mp sorted).1 _ h
  · omega

/-- Distinct occupied rows of the same column contribute at most one incidence
per body row, and each body row contributes at least one unit of excess. -/
theorem body_inc_bound (t : K → ℕ) (r : List ℕ)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ t y)).toList.map t)) :
    (univ.filter (fun y => 2 ≤ t y)).card ≤ cost r := by
  let S := univ.filter (fun y => 2 ≤ t y)
  have amt := (order.map (·-1)).sum_eq
  have e : cost r=∑ y∈S,(t y-1) := by
    unfold cost
    rw [amt,List.map_map]
    exact (Multiset.sum_map_toList S.val _).trans (Finset.sum_map_val S _)
  change S.card ≤ _
  rw [e]
  calc
    _ = ∑ _y∈S, 1 := by simp
    _ ≤ _ := sum_le_sum (fun y hy => by have := (mem_filter.mp hy).2; omega)

end ToroidalSide44Hist

namespace ToroidalSide44Profiles
/-- Horizontally packable cases that descending greedy placement can miss. -/
def specials : List (ℕ × List ℕ) := [(44,[2,2,2,2,2,2,2,2,2,2,2,2]),
  (44,[3,3,3,3,3,3]),
  (44,[4,4,4,4]),
  (44,[7,4,4]),
  (44,[2,2,2,2,2,2,2,2,2,2,2,2,2]),
  (44,[3,2,2,2,2,2,2,2,2,2,2,2]),
  (44,[4,2,2,2,2,2,2,2,2,2,2]),
  (44,[3,3,2,2,2,2,2,2,2,2,2]),
  (44,[3,3,3,3,3,3,2]),
  (44,[4,4,4,4,2]),
  (44,[7,4,4,2]),
  (5,[4,3,3,3,3,3]),
  (44,[6,3,3,3,3]),
  (44,[5,4,3,3,3]),
  (44,[4,4,4,3,3]),
  (5,[5,4,4,4]),
  (44,[8,4,4])]
def packed (w : ℕ) (r : List ℕ) : Bool :=
  specials.any fun p => decide (w ≤ p.1 ∧ r=p.2)
end ToroidalSide44Profiles

namespace ToroidalSide44Numeric
open ToroidalSide44Profiles

def target (w : ℕ) (r : List ℕ) : Bool :=
  safe 0 r || decide (w < r.headD 0) || shared w [] r || packed w r

structure Plan where
  id : ℕ
  width : ℕ
  rows : List ℕ
  watch : List ℕ
  limits : List (ℕ×ℕ)
  deriving DecidableEq, Repr

def Plan.sizes (p : Plan) := p.limits.map Prod.fst
def Plan.limit (p : Plan) (s : ℕ) := (p.limits.lookup s).getD 0
def Plan.demand (p : Plan) := (p.watch.map fun k => k*p.rows.count k).sum

def plans : List Plan := [
  ⟨0,6,[5,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,1),(9,1),(10,3),(11,3),(12,3),(13,3),(14,3),(15,3),(16,3),(17,3),(18,3),(19,3)]⟩,
  ⟨1,7,[5,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,1),(7,1),(8,1),(9,1),(10,3),(11,3),(12,3),(13,3),(14,3),(15,3),(16,3)]⟩,
  ⟨2,8,[5,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,1),(7,1),(8,1),(9,1),(10,3),(11,3),(12,3),(13,3),(14,3),(16,3)]⟩,
  ⟨3,8,[7,7],[7],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,0),(10,2),(11,2),(12,2),(13,2),(14,2),(16,2)]⟩,
  ⟨4,9,[5,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,1),(7,1),(8,1),(10,3),(11,3),(12,3),(13,3),(14,3)]⟩,
  ⟨5,9,[6,5,4],[6],[(2,0),(3,0),(4,0),(5,0),(6,1),(7,1),(8,1),(10,1),(11,1),(12,1),(13,1),(14,1)]⟩,
  ⟨6,9,[7,7],[7],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,1),(10,2),(11,2),(12,2),(13,2),(14,2)]⟩,
  ⟨7,9,[8,6],[8],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,1),(10,1),(11,1),(12,1),(13,1),(14,1)]⟩,
  ⟨8,10,[5,5,5],[5],[(2,0),(4,0),(5,0),(6,1),(8,1),(10,3),(12,3)]⟩,
  ⟨9,10,[6,5,4],[6],[(2,0),(4,0),(5,0),(6,1),(8,1),(10,1),(12,1)]⟩,
  ⟨10,10,[7,7],[7],[(2,0),(4,0),(5,0),(6,0),(8,1),(10,2),(12,2)]⟩,
  ⟨11,10,[8,6],[8],[(2,0),(4,0),(5,0),(6,0),(8,1),(10,1),(12,1)]⟩,
  ⟨12,11,[5,5,5],[5],[(2,0),(4,0),(6,1),(8,1)]⟩,
  ⟨13,11,[6,5,4],[6],[(2,0),(4,0),(6,1),(8,1)]⟩,
  ⟨14,11,[7,7],[7],[(2,0),(4,0),(6,0),(8,1)]⟩,
  ⟨15,11,[8,6],[8],[(2,0),(4,0),(6,0),(8,1)]⟩,
  ⟨16,12,[5,5,5],[5],[(2,0),(4,0)]⟩,
  ⟨17,12,[6,5,4],[6],[(2,0),(4,0)]⟩,
  ⟨18,12,[7,7],[7],[(2,0),(4,0)]⟩,
  ⟨19,12,[8,6],[8],[(2,0),(4,0)]⟩,
  ⟨20,12,[9,5],[9],[(2,0),(4,0)]⟩,
  ⟨21,6,[4,3,3,3,3,3],[3,4],[(4,1),(5,1),(9,5),(10,5),(12,6),(14,6)]⟩,
  ⟨22,6,[5,4,4,4],[4,5],[(4,1),(5,1),(9,3),(10,4),(12,4),(14,4)]⟩,
  ⟨23,6,[5,5,5,2],[5],[(4,0),(5,0),(9,3),(10,3),(12,3),(14,3)]⟩,
  ⟨24,6,[6,5,5],[5],[(4,0),(5,0),(9,1),(10,2),(12,2),(14,2)]⟩,
  ⟨25,7,[4,3,3,3,3,3],[3,4],[(4,1),(5,1),(9,5),(10,5),(14,6)]⟩,
  ⟨26,7,[5,4,4,4],[4],[(4,0),(5,1),(9,3),(10,3),(14,3)]⟩,
  ⟨27,7,[5,5,5,2],[5],[(4,0),(5,1),(9,3),(10,3),(14,3)]⟩,
  ⟨28,7,[6,5,5],[5],[(4,0),(5,0),(9,2),(10,2),(14,2)]⟩,
  ⟨29,7,[6,6,4],[6],[(4,0),(5,0),(9,2),(10,2),(14,2)]⟩,
  ⟨30,7,[7,5,4],[7],[(4,0),(5,0),(9,1),(10,1),(14,1)]⟩,
  ⟨31,8,[4,3,3,3,3,3],[3],[(4,1),(5,1),(9,5),(10,5)]⟩,
  ⟨32,8,[5,4,4,4],[4],[(4,0),(5,1),(9,3),(10,3)]⟩,
  ⟨33,8,[5,5,5,2],[5],[(4,0),(5,1),(9,3),(10,3)]⟩,
  ⟨34,8,[6,5,5],[5],[(4,0),(5,0),(9,2),(10,2)]⟩,
  ⟨35,8,[6,6,4],[6],[(4,0),(5,0),(9,2),(10,2)]⟩,
  ⟨36,8,[7,5,4],[7],[(4,0),(5,0),(9,1),(10,1)]⟩,
  ⟨37,8,[7,7,2],[7],[(4,0),(5,0),(9,2),(10,2)]⟩,
  ⟨38,8,[8,7],[7],[(4,0),(5,0),(9,0),(10,1)]⟩,
  ⟨39,9,[4,3,3,3,3,3],[3],[(4,1),(5,1)]⟩,
  ⟨40,9,[5,4,4,4],[4],[(4,0),(5,1)]⟩,
  ⟨41,9,[5,5,5,2],[5],[(4,0),(5,1)]⟩,
  ⟨42,9,[6,5,4,2],[5,6],[(4,0),(5,1)]⟩,
  ⟨43,9,[6,5,5],[5],[(4,1),(5,1)]⟩,
  ⟨44,9,[6,6,4],[6],[(4,1),(5,1)]⟩,
  ⟨45,9,[7,5,4],[5],[(4,0),(5,0)]⟩,
  ⟨46,9,[7,7,2],[7],[(4,0),(5,0)]⟩,
  ⟨47,9,[8,6,2],[8],[(4,0),(5,0)]⟩,
  ⟨48,9,[8,7],[7,8],[(4,1),(5,1)]⟩,
  ⟨49,9,[9,6],[6],[(4,0),(5,0)]⟩]

theorem plan_rows (p : Plan) (hp : p∈plans) : p.rows≠[] ∧ (∀k∈p.watch, 2 ≤ k) := by
  have all : plans.all (fun q => decide (q.rows≠[] ∧ ∀k∈q.watch,2 ≤ k))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all p hp)

private def hints : ℕ → List ((ℕ×ℕ)×List ℕ×ℕ)
  | 0 => [((2,1),[4],1),((3,1),[4],2),((3,2),[4],1),((4,1),[4],2),((4,2),[4],1),((5,1),[4],3),((5,2),[4],1),((5,3),[4],1),((6,1),[4],4),((6,2),[4],2),((6,3),[4],1),((7,1),[4],4),((7,2),[4],2),((7,3),[4],1),((8,2),[4],2),((8,3),[4],1),((9,2),[4],2),((9,3),[4],1)]
  | 1 => [((2,1),[4],1),((3,1),[4,5],2),((3,2),[4],1),((4,1),[4,5],3),((4,2),[4],1),((5,1),[4,5],4),((5,2),[4],1),((5,3),[4],1),((6,2),[4],2),((6,3),[4],1),((7,2),[4],2),((7,3),[4],1),((8,2),[4],2),((8,3),[4],1),((9,2),[4],2),((9,3),[4],1)]
  | 2 => [((2,1),[4],1),((3,1),[4,5],2),((3,2),[4],1),((4,1),[4,5],3),((4,2),[4],1),((5,1),[4,5],4),((5,2),[4],1),((5,3),[4],1),((6,2),[4],2),((6,3),[4],1),((7,2),[4],2),((7,3),[4],1),((8,2),[4],2),((8,3),[4],1),((9,2),[4],2),((9,3),[4],1)]
  | 3 => [((2,1),[6],1),((3,1),[6],2),((3,2),[6],1),((4,1),[6],2),((4,2),[6],1),((5,1),[6],3),((5,2),[6],1),((6,1),[6],4),((6,2),[6],2),((7,1),[6],4),((7,2),[6],2),((8,1),[6],5),((8,2),[6],2),((9,1),[6],5),((9,2),[6],2)]
  | 4 => [((2,1),[4,5],1),((3,1),[4,5],2),((3,2),[4],1),((4,1),[4,5],3),((4,2),[4],1),((5,1),[4,5],4),((5,2),[4],2),((5,3),[4],1),((6,2),[4],3),((6,3),[4],1),((7,2),[4],4),((7,3),[4],1),((8,2),[4,5],2),((8,3),[4],1)]
  | 5 => [((2,1),[4,5],1),((3,1),[4,5],2),((3,17),[4],1),((3,257),[3],1),((4,1),[4,5],3),((4,17),[4],1),((4,257),[3],1),((5,1),[4,5],4),((5,17),[4],2),((5,257),[3],2),((5,273),[3],1)]
  | 6 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,2),[6],1),((4,1),[6,7],3),((4,2),[6],1),((5,1),[6,7],3),((5,2),[6],1),((6,1),[6,7],4),((6,2),[6],2),((7,1),[6,7],5),((7,2),[6],2),((8,2),[6],2)]
  | 7 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,257),[5],1),((4,1),[6,7],3),((4,257),[5],1),((5,1),[6,7],3),((5,257),[5],2),((6,1),[6,7],4),((6,257),[5],3),((7,1),[6,7],5),((7,257),[5],3)]
  | 8 => [((2,1),[4,5],1),((4,1),[4,5],3),((4,2),[4],1),((5,1),[4,5],4),((5,2),[4],2),((5,3),[4],1),((6,2),[4],3),((6,3),[4],1),((8,2),[4,5],2),((8,3),[4],1)]
  | 9 => [((2,1),[4,5],1),((4,1),[4,5],3),((4,17),[4],1),((4,257),[3],1),((5,1),[4,5],4),((5,17),[4],2),((5,257),[3],2),((5,273),[3],1)]
  | 10 => [((2,1),[6,7],1),((4,1),[6,7],3),((4,2),[6],1),((5,1),[6,7],3),((5,2),[6],1),((6,1),[6,7],4),((6,2),[6],2),((8,2),[6],2)]
  | 11 => [((2,1),[6,7],1),((4,1),[6,7],3),((4,257),[5],1),((5,1),[6,7],3),((5,257),[5],2),((6,1),[6,7],4),((6,257),[5],3)]
  | 12 => [((2,1),[4,5],1),((4,1),[4,5],3),((4,2),[4],1),((6,2),[4],3),((6,3),[4],1),((8,2),[4,5],2),((8,3),[4],1)]
  | 13 => [((2,1),[4,5],1),((4,1),[4,5],3),((4,17),[4],1),((4,257),[3],1)]
  | 14 => [((2,1),[6,7],1),((4,1),[6,7],3),((4,2),[6],1),((6,1),[6,7],4),((6,2),[6],2),((8,2),[6],2)]
  | 15 => [((2,1),[6,7],1),((4,1),[6,7],3),((4,257),[5],1),((6,1),[6,7],4),((6,257),[5],3)]
  | 16 => [((2,1),[4,5],1),((4,1),[4,5],3),((4,2),[4],1)]
  | 17 => [((2,1),[4,5],1),((4,1),[4,5],3),((4,17),[4],1),((4,257),[3],1)]
  | 18 => [((2,1),[6,7],1),((4,1),[6,7],3),((4,2),[6],1)]
  | 19 => [((2,1),[6,7],1),((4,1),[6,7],3),((4,257),[5],1)]
  | 20 => [((2,1),[5,8],1),((4,1),[5,8],3),((4,65537),[4],1)]
  | 21 => [((4,17),[2],1),((4,32),[2],1),((5,17),[2,3],1),((5,32),[2,3],1),((5,33),[2],1),((5,48),[2],1),((10,81),[3],1)]
  | 22 => [((4,17),[3],1),((4,32),[3],1),((5,17),[3,4],1),((5,32),[3],1),((5,33),[3],1),((5,48),[3],1),((9,49),[3],1)]
  | 23 => [((4,1),[4],2),((4,2),[4],1),((4,4097),[4],1),((5,1),[2,4],3),((5,2),[4],1),((5,3),[4],1),((5,4097),[4],2),((5,4098),[4],1)]
  | 24 => [((4,16),[4],2),((4,17),[4],1),((4,32),[4],1),((5,16),[4],3),((5,17),[4],2),((5,32),[4],1),((5,33),[4],1),((9,32),[4],2),((9,33),[4],2)]
  | 25 => [((4,17),[2],1),((4,32),[2],1),((5,17),[2,3],1),((5,32),[2,3],1),((5,33),[2],1),((5,48),[2],1),((10,81),[3],1)]
  | 26 => [((4,16),[3,4],3),((4,17),[3],1),((4,32),[3],1),((5,32),[3],1),((5,33),[3],1),((5,48),[3],1)]
  | 27 => [((4,1),[4,5],3),((4,2),[4],1),((4,4097),[4,5],1),((5,2),[4],1),((5,3),[4],1),((5,4098),[4],1)]
  | 28 => [((4,16),[4,5,6],3),((4,17),[4,5],1),((4,32),[4],1),((5,16),[4,5,6],4),((5,17),[4,5],2),((5,32),[4],2),((5,33),[4],1)]
  | 29 => [((4,1),[4,5,6],3),((4,2),[4,5],1),((4,257),[3],1),((5,1),[4,5,6],4),((5,2),[4,5],2),((5,257),[3],2),((5,258),[3],1)]
  | 30 => [((4,1),[4,5,6],3),((4,257),[4],1),((4,4097),[3],1),((5,1),[4,5,6],4),((5,257),[4],2),((5,4097),[3],2),((5,4353),[3],1)]
  | 31 => [((4,32),[2],1),((5,32),[2,3],1),((5,33),[2],1),((5,48),[2],1)]
  | 32 => [((4,16),[3,4],3),((4,17),[3],1),((4,32),[3],1),((5,32),[3],1),((5,33),[3],1),((5,48),[3],1)]
  | 33 => [((4,1),[4,5],3),((4,2),[4],1),((4,4097),[4,5],1),((5,2),[4],1),((5,3),[4],1),((5,4098),[4],1)]
  | 34 => [((4,16),[4,5,6],3),((4,17),[4,5],1),((4,32),[4],1),((5,16),[4,5,6],4),((5,17),[4,5],2),((5,32),[4],2),((5,33),[4],1)]
  | 35 => [((4,1),[4,5,6],3),((4,2),[4,5],1),((4,257),[3],1),((5,1),[4,5,6],4),((5,2),[4,5],2),((5,257),[3],2),((5,258),[3],1)]
  | 36 => [((4,1),[4,5,6],3),((4,257),[4],1),((4,4097),[3],1),((5,1),[4,5,6],4),((5,257),[4],2),((5,4097),[3],2),((5,4353),[3],1)]
  | 37 => [((4,1),[6],2),((4,2),[6],1),((4,1048577),[6],1),((5,1),[6],3),((5,2),[6],1),((5,1048577),[6],2),((5,1048578),[6],1)]
  | 38 => [((4,16),[6],2),((4,17),[6],1),((5,16),[6],3),((5,17),[6],2),((9,16),[6],5),((9,17),[6],4)]
  | 39 => [((4,32),[2],1),((5,32),[2,3],1),((5,33),[2],1),((5,48),[2],1)]
  | 40 => [((4,16),[3,4],3),((4,17),[3],1),((4,32),[3],1),((5,32),[3],1),((5,33),[3],1),((5,48),[3],1)]
  | 41 => [((4,1),[4,5],3),((4,2),[4],1),((4,4097),[4,5],1),((5,2),[4],2),((5,3),[4],1),((5,4098),[4],1)]
  | 42 => [((4,1),[4,5],3),((4,16),[2,4],3),((4,17),[4],1),((4,257),[3],1),((4,272),[3],1),((4,65537),[4,5],1),((4,65552),[4],1),((5,17),[4],2),((5,273),[3],1),((5,65553),[4],1)]
  | 43 => [((4,32),[4],1),((5,32),[4],2),((5,33),[4],1)]
  | 44 => [((4,2),[4,5],1),((5,2),[4,5],2),((5,258),[3],1)]
  | 45 => [((4,256),[4,7],3),((4,257),[4],1),((4,4352),[3],1),((5,256),[4,7],4),((5,257),[4],2),((5,4352),[3],2),((5,4353),[3],1)]
  | 46 => [((4,1),[6,7],2),((4,2),[6],1),((4,1048577),[6,7],1),((5,1),[6,7],3),((5,2),[6],1),((5,1048577),[6,7],2),((5,1048578),[6],1)]
  | 47 => [((4,1),[6,7],2),((4,257),[5],1),((4,16777217),[6,7],1),((5,1),[6,7],3),((5,257),[5],2),((5,16777217),[6,7],2),((5,16777473),[5],1)]
  | 48 => [((4,17),[6,7],1),((5,17),[6,7],2)]
  | 49 => [((4,4096),[5],2),((4,4097),[5],1),((5,4096),[5],3),((5,4097),[5],2)]
  | _ => []

/-- All bounded vectors, and bounded vectors with prescribed sum. -/
def box : List ℕ → List (List ℕ)
  | [] => [[]]
  | b::bs => (List.range (b+1)).flatMap (fun a => (box bs).map (a::·))

def vectors : List ℕ → ℕ → List (List ℕ)
  | [], t => if t=0 then [[]] else []
  | b::bs, t => (List.range (min b t+1)).flatMap (fun a =>
      (vectors bs (t-a)).map (a::·))

theorem mem_box_map {ι : Type*} (ks : List ι) (f g : ι → ℕ)
    (bounds : ∀ k∈ks, f k ≤ g k) : ks.map f ∈ box (ks.map g) := by
  induction ks with
  | nil => simp [box]
  | cons k ks ih =>
    simp only [List.map_cons,box,List.mem_flatMap,List.mem_range,List.mem_map]
    refine ⟨f k,by have := bounds k (by simp); omega,_,ih (fun j hj => bounds j (by simp [hj])),rfl⟩

theorem mem_vectors_map {ι : Type*} (ks : List ι) (f g : ι → ℕ)
    (bounds : ∀ k∈ks, f k ≤ g k) :
    ks.map f ∈ vectors (ks.map g) (ks.map f).sum := by
  induction ks with
  | nil => simp [vectors]
  | cons k ks ih =>
    simp only [List.map_cons,List.sum_cons,vectors,List.mem_flatMap,List.mem_range,List.mem_map]
    refine ⟨f k,by have := bounds k (by simp); omega,_,?_,rfl⟩
    simpa using ih (fun j hj => bounds j (by simp [hj]))

/-- Index 0 corresponds to old row size 2 in this list. -/
def body (r : List ℕ) := (List.range (r.headD 0-1)).map fun i => r.count (i+2)
def old (r : List ℕ) := [cost r,44-r.sum] ++ body r
def own (s : ℕ) (ix : List ℕ) := [0,s-ix.sum] ++ ix
def atLevels (ks v : List ℕ) := (ks.map (fun k => v.getD k 0)).sum

/-- The finite incidence conditions for one column in a placement with the most
occupied rows. The last two inequalities are the lower bounds on its singletons. -/
def eligible (p : Plan) (s : ℕ) (ix : List ℕ) : Prop :=
  ix.sum ≤ s ∧ s-ix.sum ≤ 44-p.rows.sum ∧ s-cost p.rows ≤ s-ix.sum ∧
  s*cost p.rows≤(44-s)*(s-ix.sum) ∧ p.limit s < atLevels p.watch (own s ix)
instance (p : Plan) (s : ℕ) (ix : List ℕ) : Decidable (eligible p s ix) := by unfold eligible; infer_instance

def base (r : List ℕ) (s : ℕ) (ix : List ℕ) :=
  let counts := old r
  let incident := own s ix
  (List.range counts.length).map fun k =>
    counts.getD k 0 - incident.getD k 0 + incident.getD (k+1) 0

def bounds (base : List ℕ) (sing : ℕ) := (List.range base.length).map fun k =>
  if k=0 then min sing (base.getD k 0) else base.getD k 0

def after (base h : List ℕ) := (List.range (base.length+1)).map fun k =>
  base.getD k 0 - h.getD k 0 + (if k=0 then 0 else h.getD (k-1) 0)

def shape (counts : List ℕ) := (List.range counts.length).reverse.flatMap fun k =>
  if 2 ≤ k then List.replicate (counts.getD k 0) k else []

def key (ix : List ℕ) := ix.foldl (fun a b => 16*a+b) 0
def witness (p : Plan) (s : ℕ) (ix : List ℕ) : List ℕ × ℕ :=
  let w := ((hints p.id).lookup (s,key ix)).getD ([],0)
  (w.1.dedup,w.2)

theorem witness_nodup (p : Plan) (s : ℕ) (ix : List ℕ) : (witness p s ix).1.Nodup :=
  List.nodup_dedup _

def score (s : ℕ) (B h M : List ℕ) (b : ℕ) : Prop :=
  s*(B.getD 0 0) + 44*b*atLevels M h ≤ 44*(h.getD 0 0) + s*b*atLevels M B
instance (s : ℕ) (B h M : List ℕ) (b : ℕ) : Decidable (score s B h M b) := by unfold score; infer_instance

private def localTest (p : Plan) (s : ℕ) := (box (body p.rows)).all fun ix =>
  if eligible p s ix then
    let B := base p.rows s ix
    let wb := witness p s ix
    (vectors (bounds B (s-ix.sum)) s).all fun h =>
      !decide (score s B h wb.1 wb.2) || target p.width (shape (after B h))
  else true

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem check_one (i : ℕ) (hi : i<50) :
    ((plans[i]?.getD ⟨0,0,[],[],[]⟩).sizes.all
      (localTest (plans[i]?.getD ⟨0,0,[],[],[]⟩)))=true := by
  interval_cases i <;> decide +kernel

private theorem local_checked : plans.all (fun p => p.sizes.all (localTest p))=true := by
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨i,hi,eq⟩ := List.getElem_of_mem hp
  have h := check_one i (by simpa [plans] using hi)
  simpa [List.getElem?_eq_getElem hi,eq] using h

theorem local_shift (p : Plan) (hp : p∈plans) (s : ℕ) (hs : s∈p.sizes)
    (ix : List ℕ) (allowed : ix∈box (body p.rows)) (enough : eligible p s ix) :
    let B := base p.rows s ix
    let wb := witness p s ix
    ∀ h∈vectors (bounds B (s-ix.sum)) s,
      score s B h wb.1 wb.2 → target p.width (shape (after B h))=true := by
  have ok := List.all_eq_true.mp local_checked p hp
  have test := List.all_eq_true.mp ok s hs
  have step := List.all_eq_true.mp test ix allowed
  simp only [if_pos enough] at step
  dsimp only
  intro h hmem hscore
  have t := List.all_eq_true.mp step h hmem
  simpa [hscore] using t

end ToroidalSide44Numeric

namespace ToroidalSide44Vectors
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide44Hist
open ToroidalSide44Profiles ToroidalSide44Numeric
abbrev K := Fin 44

theorem level_vanish {t : K → ℕ} {k : ℕ} (small : ∀ y,t y < k) :
    (level t k).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have equ := (mem_filter.mp hy).2
  exact (small y).ne equ

theorem old_at (t : K → ℕ) (r : List ℕ)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ t y)).toList.map t))
    (total : (∑ y,t y)=44) (ex : cost r=(level t 0).card)
    (cap : ∀y,t y ≤ r.headD 0) (k : ℕ) :
    (old r).getD k 0=(level t k).card := by
  cases k with
  | zero => exact ex
  | succ k =>
    cases k with
    | zero => exact (singles_count t r order total).symm
    | succ k =>
      change (tab (r.headD 0-1) (fun i => r.count (i+2))).getD k 0=_
      rw [tab_at]
      split
      · exact body_count t r order _ (by omega)
      · exact (level_vanish (fun y => by have := cap y; omega)).symm

def ix (r : List ℕ) (A : K → Finset K) (v : K→K) (c : K) :=
  tab (r.headD 0-1) (fun j => inc A v c (j+2))

theorem ix_allowed (r : List ℕ) (A : K → Finset K) (v : K→K) (c : K)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ load A v y)).toList.map (load A v))) :
    ix r A v c ∈ box (body r) := by
  apply mem_box_map
  intro k _
  rw [body_count _ _ order _ (by omega)]
  exact inc_le A v c _

private theorem sum_range_offset (m : ℕ) (f : ℕ → ℕ) :
    (tab (m+2) f).sum=f 0 + f 1 + (tab m (fun j => f (j+2))).sum := by
  simp only [tab,List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons]
  simp [Function.comp_def,Nat.add_assoc]

theorem incidence_mass (r : List ℕ) (A : K → Finset K) (v : K→K) (c : K)
    (pos : 1 ≤ r.headD 0) (cap : ∀y,load A v y ≤ r.headD 0) :
    (A c).card = inc A v c 1+(ix r A v c).sum := by
  have val (y : K) : ToroidalSide40Reshift.base A v c y ≤ load A v y :=
    card_le_card (erase_subset _ _)
  let q := r.headD 0
  have full := hits_total (ToroidalSide40Reshift.base A v c) (range (q+1)) (A c) (v c)
    (fun y => mem_range.mpr (Nat.lt_succ_of_le ((val y).trans (cap y))))
  simp_rw [original_hits] at full
  have vanish : inc A v c (q+1)=0 := Nat.eq_zero_of_le_zero ((inc_le A v c _).trans
    (level_vanish (fun y => Nat.lt_succ_of_le (cap y))).le)
  rw [sum_range_succ,vanish,Nat.add_zero] at full
  have sq : (tab q (fun k => inc A v c (k+1))).sum=(A c).card := (tab_total _ _).trans full
  have succ : q=q-1+1 := by change r.headD 0=_; omega
  conv_lhs at sq => rw [succ]
  simp only [tab,List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map] at sq
  exact sq.symm

theorem own_at (r : List ℕ) (A : K → Finset K) (v : K→K) (c : K)
    (pos : 1 ≤ r.headD 0) (cap : ∀y,load A v y ≤ r.headD 0) (k : ℕ) :
    (own (A c).card (ix r A v c)).getD k 0=inc A v c k := by
  have full := incidence_mass r A v c pos cap
  cases k with
  | zero => exact (inc_zero A v c).symm
  | succ k =>
    cases k with
    | zero => change (A c).card-(ix r A v c).sum=inc A v c 1; omega
    | succ k =>
      change (tab _ _).getD k 0=inc A v c (k+2)
      rw [tab_at]
      split
      · rfl
      · exact (Nat.eq_zero_of_le_zero ((inc_le _ _ _ _).trans
          (level_vanish (fun y => by have := cap y; omega)).le)).symm

/-- The body incidences of one physical column never exceed the number of body rows. -/
theorem body_capacity (r : List ℕ) (A : K → Finset K) (v : K→K) (c : K)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ load A v y)).toList.map (load A v))) :
    (ix r A v c).sum ≤ cost r := by
  let q := r.headD 0-1
  let t := load A v
  let Src := (univ.filter (fun y=>2 ≤ t y)).filter (fun y=>c∈row A univ v y)
  have fibers (k : ℕ) : inc A v c (k+2)=(Src.filter (fun y=>t y-2=k)).card := by
    apply congrArg Finset.card
    ext y
    simp only [Src,inc,level,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨e,h⟩; exact ⟨⟨by change 2 ≤ load A v y; omega,h⟩,by change load A v y-2=k; omega⟩
    · rintro ⟨⟨b,h⟩,e⟩; exact ⟨by change t y=_; omega,h⟩
  calc
    _ = ∑ k∈range q, inc A v c (k+2) := tab_total _ _
    _ = (Src.filter (fun y=>t y-2∈range q)).card := by simp_rw [fibers]; apply sum_card_fiberwise_eq_card_filter
    _ ≤ Src.card := card_filter_le _ _
    _ ≤ _ := (card_filter_le _ _).trans (body_inc_bound t r order)

end ToroidalSide44Vectors

namespace ToroidalSide44Returned
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide44Hist ToroidalSide44Vectors
open ToroidalSide44Profiles
namespace N
export ToroidalSide44Numeric (body old own atLevels base after shape bounds score witness target Plan)
end N
abbrev K := Fin 44

def hitvec (q : ℕ) (f : K→ℕ) (S : Finset K) (t : K) :=
  tab q (fun k => hits (level f k) S t)

theorem base_at (r : List ℕ) (A : K → Finset K) (v : K→K) (c : K)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ load A v y)).toList.map (load A v)))
    (total : (∑y, load A v y)=44) (ex : cost r=(level (load A v) 0).card)
    (pos : 1 ≤ r.headD 0) (cap : ∀y,load A v y ≤ r.headD 0) (k : ℕ) :
    (N.base r (A c).card (ix r A v c)).getD k 0=(level (ToroidalSide40Reshift.base A v c) k).card := by
  have ol := old_at _ r order total ex cap
  have ow := own_at r A v c pos cap
  have size : (N.old r).length=r.headD 0+1 := by
    simp only [ToroidalSide44Numeric.old,ToroidalSide44Numeric.body,List.length_append,
      List.length_cons,List.length_nil,List.length_map,List.length_range]
    omega
  change (tab (N.old r).length _).getD k 0=_
  rw [tab_at]
  split
  · simp only [ol,ow]; exact (base_count A v c k).symm
  · apply Eq.symm
    apply level_vanish
    intro y
    have le : ToroidalSide40Reshift.base A v c y ≤ load A v y := card_le_card (erase_subset _ _)
    have := cap y
    omega

theorem actual_shift (f : K→ℕ) (S : Finset K) (B : List ℕ) (M : List ℕ) (b : ℕ)
    (nodup : M.Nodup) (cover : ∀y,f y < B.length)
    (base_ok : ∀k,B.getD k 0=(level f k).card) :
    ∃ t : K, N.score S.card B (hitvec B.length f S t) M b := by
  let E := level f 0
  let U := univ.filter (fun y => f y∈M.toFinset)
  obtain ⟨t,score⟩ := choose_score S E U b
  let h := hitvec B.length f S t
  have hv (k : ℕ) : h.getD k 0=hits (level f k) S t := by
    change (tab _ _).getD k 0=_
    rw [tab_at]
    split
    · rfl
    · have z : (level f k).card=0 := level_vanish (fun y => by have := cover y; omega)
      exact (Nat.eq_zero_of_le_zero ((card_filter_le _ _).trans z.le)).symm
  have hU : N.atLevels M h=hits U S t := by
    unfold ToroidalSide44Numeric.atLevels
    simp_rw [hv]
    rw [←List.sum_toFinset _ nodup]
    exact hits_levels _ _ _ _
  have bU : N.atLevels M B=U.card := by
    unfold ToroidalSide44Numeric.atLevels
    simp_rw [base_ok]
    rw [←List.sum_toFinset _ nodup]
    exact card_levels _ _
  refine ⟨t,?_⟩
  change S.card*B.getD 0 0+44*b*N.atLevels M h ≤ 44*h.getD 0 0+S.card*b*N.atLevels M B
  rw [base_ok,hv,hU,bU]
  simpa only [Fintype.card_fin] using score

theorem physical_hits (f : K→ℕ) (S : Finset K) (t : K) (B : List ℕ) (sing : ℕ)
    (cover : ∀y,f y < B.length) (base_ok : ∀k,B.getD k 0=(level f k).card)
    (empty_hits : hits (level f 0) S t ≤ sing) :
    hitvec B.length f S t∈ToroidalSide44Numeric.vectors (N.bounds B sing) S.card := by
  have h := ToroidalSide44Numeric.mem_vectors_map (List.range B.length) (fun k=>hits (level f k) S t)
    (fun k=>if k=0 then min sing (B.getD k 0) else B.getD k 0) (by
      intro k hk
      have less : hits (level f k) S t ≤ B.getD k 0 := (card_filter_le _ _).trans (base_ok k).ge
      split
      · next eq => subst k; exact Nat.le_min.mpr ⟨empty_hits,less⟩
      · exact less)
  have mass : (hitvec B.length f S t).sum=S.card := (tab_total _ _).trans
    (hits_total _ _ _ _ (fun y => mem_range.mpr (cover y)))
  change hitvec B.length f S t ∈ ToroidalSide44Numeric.vectors (N.bounds B sing) (hitvec B.length f S t).sum at h
  rwa [mass] at h

theorem after_at (f : K→ℕ) (S : Finset K) (t : K) (B : List ℕ)
    (cover : ∀ y,f y < B.length) (base_ok : ∀k,B.getD k 0=(level f k).card) (k : ℕ) :
    (N.after B (hitvec B.length f S t)).getD k 0=(level (added f S t) k).card := by
  let h := hitvec B.length f S t
  have hv (j : ℕ) : h.getD j 0=hits (level f j) S t := by
    change (tab _ _).getD j 0=_
    rw [tab_at]
    split
    · rfl
    · have z : (level f j).card=0 := level_vanish (fun y => by have := cover y; omega)
      exact (Nat.eq_zero_of_le_zero ((card_filter_le _ _).trans z.le)).symm
  change (tab (B.length+1) _).getD k 0=_
  rw [tab_at]
  split
  · next hk =>
    change B.getD k 0-h.getD k 0+(if k=0 then 0 else h.getD (k-1) 0)=_
    rw [base_ok,hv]
    cases k with
    | zero => have := zero_transition f S t; simp only [if_true,Nat.add_zero]; omega
    | succ k =>
      simp only [Nat.succ_ne_zero,if_false,Nat.add_one_sub_one,hv]
      have := succ_transition f S t k
      have le : hits (level f (k+1)) S t ≤ (level f (k+1)).card := card_filter_le _ _
      omega
  · apply Eq.symm
    apply level_vanish
    intro y
    have := cover y
    unfold added
    split <;> omega

end ToroidalSide44Returned

namespace ToroidalSide44Reify
open Finset ToroidalSide40Reshift ToroidalSide44Hist
abbrev K := Fin 44

private def block (xs : List ℕ) (k : ℕ) := if 2 ≤ k then List.replicate (xs.getD k 0) k else []

private def expand (xs : List ℕ) (q : ℕ) := (List.range q).reverse.flatMap (block xs)

private theorem expand_succ (xs : List ℕ) (q : ℕ) :
    expand xs (q+1)=block xs q ++ expand xs q := by simp [expand,List.range_succ]

private theorem block_val (xs : List ℕ) {k a : ℕ} (ha : a∈block xs k) : a=k := by
  unfold block at ha
  split at ha
  · exact (List.mem_replicate.mp ha).2
  · simp at ha

private theorem in_expand (xs : List ℕ) {q a : ℕ} (ha : a∈expand xs q) : a < q := by
  obtain ⟨k,mem,hit⟩ := List.mem_flatMap.mp ha
  rw [block_val xs hit]
  exact List.mem_range.mp (List.mem_reverse.mp mem)

private theorem expand_sorted (xs : List ℕ) (q : ℕ) : (expand xs q).Pairwise (·≥·) := by
  induction q with
  | zero => simp [expand]
  | succ q ih =>
    rw [expand_succ,List.pairwise_append]
    refine ⟨?_,ih,?_⟩
    · unfold block; split <;> simp
    · intro a ha b hb
      rw [block_val xs ha]
      exact (in_expand xs hb).le

private theorem expand_count (xs : List ℕ) (q k : ℕ) :
    (expand xs q).count k=if 2 ≤ k ∧ k < q then xs.getD k 0 else 0 := by
  induction q with
  | zero => simp [expand]
  | succ q ih =>
    rw [expand_succ,List.count_append,ih]
    by_cases eq : q=k
    · subst q
      by_cases active : 2 ≤ k <;> simp [block,active]
    · have step : (2 ≤ k ∧ k < q+1) ↔ (2 ≤ k ∧ k < q) := by omega
      simp only [step]
      by_cases active : 2 ≤ q <;> simp [block,active,List.count_replicate,eq]

theorem shape_sorted (xs : List ℕ) : (ToroidalSide44Numeric.shape xs).Pairwise (·≥·) := expand_sorted xs _

theorem shape_order (xs : List ℕ) (t : K→ℕ) (ok : ∀k,xs.getD k 0=(level t k).card) :
    (ToroidalSide44Numeric.shape xs).Perm ((univ.filter (fun y=>2 ≤ t y)).toList.map t) := by
  let l := (univ.filter (fun y=>2 ≤ t y)).toList.map t
  change (expand xs xs.length).Perm l
  apply List.perm_iff_count.mpr
  intro k
  rw [expand_count]
  by_cases body : 2 ≤ k
  · rw [body_count t l (List.Perm.refl _) k body,←ok]
    by_cases inside : k < xs.length
    · simp [inside,body]
    · simp [inside]
  · have absent (h : k∈l) : False := by
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
      exact body (mem_filter.mp (mem_toList.mp hy)).2
    simp [body,List.count_eq_zero_of_not_mem absent]

end ToroidalSide44Reify

namespace ToroidalSide44Counts

/-- The bound on the number of empty rows after the listed column sizes. -/
def bound (sizes : List ℕ) : ℕ := sizes.foldl (fun e s => e*(44-s)/44) 44

private def lastFirst (k : ℕ) (l : List ℕ) :=
  l.drop (l.length-k) ++ l.take (l.length-k)

private theorem lastFirst_perm (k : ℕ) (l : List ℕ) : (lastFirst k l).Perm l := by
  simpa only [lastFirst,List.take_append_drop] using
    (List.perm_append_comm (l₁ := l.drop (l.length-k)) (l₂ := l.take (l.length-k)))

/-- The 39 sorted column lists for which the thirteen-row bound is used. -/
def peaks : List (List ℕ) := [
  [2,7,7,7,7,7,7],
  [4,5,5,5,5,5,5,5,5],
  [4,5,5,5,5,5,5,10],
  [4,5,5,5,5,10,10],
  [4,5,5,10,10,10],
  [4,10,10,10,10],
  [5,5,5,5,5,5,5,9],
  [5,5,5,5,5,5,14],
  [5,5,5,5,5,9,10],
  [5,5,5,5,10,14],
  [5,5,5,5,12,12],
  [5,5,5,9,10,10],
  [5,5,10,10,14],
  [5,5,10,12,12],
  [5,5,11,11,12],
  [5,8,8,11,12],
  [5,9,10,10,10],
  [5,12,12,15],
  [7,7,7,7,7,9],
  [7,7,7,7,8,8],
  [7,7,10,10,10],
  [7,8,8,8,13],
  [7,8,8,9,12],
  [7,8,8,10,11],
  [7,8,9,9,11],
  [8,8,8,8,12],
  [8,8,8,9,11],
  [8,8,8,10,10],
  [8,8,9,9,10],
  [8,8,12,16],
  [8,9,9,9,9],
  [8,11,12,13],
  [8,12,12,12],
  [9,10,10,15],
  [9,11,12,12],
  [10,10,10,14],
  [10,10,12,12],
  [10,11,11,12],
  [11,11,11,11]]

/-- The only lists with at least ten columns for which the twelve-row bound is used. -/
def wide12 : List (List ℕ) := [
  [2,2,4,4,4,4,4,4,4,4,4,4],
  [2,2,4,4,4,4,4,4,4,4,8],
  [2,2,4,4,4,4,4,4,4,12],
  [2,2,4,4,4,4,4,4,8,8],
  [2,2,5,5,5,5,5,5,5,5],
  [2,4,4,4,4,4,4,4,4,4,6],
  [2,4,4,4,4,4,4,4,4,10],
  [2,4,4,4,4,4,4,4,6,8],
  [4,4,4,4,4,4,4,4,4,4,4],
  [4,4,4,4,4,4,4,4,4,8],
  [4,4,4,4,4,4,4,4,6,6]]

def ceiling (sorted : List ℕ) : ℕ :=
  if sorted ∈ peaks then 13 else if sorted.length ≤ 9 ∨ sorted∈wide12 then 12 else 11

private def rankOrders : ℕ → List (List ℕ)
  | 5 => [[0,2,4,1,3],[3,4,1,0,2],[2,3,4,1,0],[0,3,2,1,4],[1,3,4,0,2]]
  | 6 => [[5,2,1,4,3,0],[3,2,5,4,0,1],[3,2,4,0,5,1]]
  | 7 => [[6,3,1,0,4,2,5]]
  | 10 => [[8,6,7,0,1,9,5,4,2,3],[8,9,2,0,1,3,5,7,6,4],[8,7,1,3,2,0,6,9,5,4],[3,9,1,4,5,0,7,6,8,2],[2,5,6,9,7,3,0,8,1,4],[6,8,2,7,0,9,4,3,1,5],[3,5,9,0,1,2,8,6,4,7],[8,5,3,0,9,6,4,2,1,7],[0,7,2,5,6,4,8,9,1,3]]
  | 11 => [[6,10,4,7,3,2,8,9,5,0,1],[10,4,2,1,6,0,5,9,8,7,3],[6,10,1,9,2,0,7,3,5,8,4]]
  | 12 => [[7,10,8,0,3,5,1,6,9,11,4,2]]
  | 13 => [[9,11,1,6,4,0,8,3,10,12,2,7,5]]
  | 14 => [[4,11,7,6,9,1,8,2,12,13,0,10,3,5]]
  | _ => []

private def candidates (l : List ℕ) : List (List ℕ) :=
  (List.range l.length).flatMap (fun k => [lastFirst k l,lastFirst k l.reverse]) ++
    (rankOrders l.length).map (fun indices => indices.map (fun j => l[j]?.getD 0))

private def succeeds (l : List ℕ) :=
  let cap := ceiling l
  decide (bound (lastFirst 2 l) ≤ cap) || (decide (bound (lastFirst 1 l) ≤ cap) ||
    (candidates l).any (fun o => decide (bound o ≤ cap) && decide (o.Perm l)))

/-- Check sorted completions of a reversed prefix, keeping only parts at least `low`. -/
private def audit : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, total, acc => decide (total≠0) || succeeds acc.reverse
  | fuel+1, low, total, acc => (decide (total≠0) || succeeds acc.reverse) &&
      (List.range (total+1-low)).all fun k =>
        audit fuel (low+k) (total-(low+k)) ((low+k)::acc)

private theorem split_positive {f low total : ℕ} {acc : List ℕ} (positive : 0 < total)
    (children : ∀ c, low ≤ c → c ≤ total → audit f c (total-c) (c::acc)=true) :
    audit (f+1) low total acc=true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by simp [ne_of_gt positive],List.all_eq_true.mpr ?_⟩
  intro k hk
  have hi := List.mem_range.mp hk
  exact children (low+k) (by omega) (by omega)

/- Each direct kernel reduction covers at most 160 full partitions. -/
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22222222222 : audit 33 2 22 [2,2,2,2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222222222 : audit 34 2 24 [2,2,2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22222222222
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_222222222 : audit 35 2 26 [2,2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2222222222
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22222222 : audit 36 2 28 [2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222222222
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22222223 : audit 36 3 27 [3,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222222 : audit 37 2 30 [2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22222222
  · exact prefix_22222223
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222223 : audit 37 3 29 [3,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_222222 : audit 38 2 32 [2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2222222
  · exact prefix_2222223
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222233 : audit 37 3 28 [3,3,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_222223 : audit 38 3 31 [3,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2222233
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22222 : audit 39 2 34 [2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222222
  · exact prefix_222223
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222333 : audit 37 3 27 [3,3,3,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_222233 : audit 38 3 30 [3,3,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2222333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22223 : audit 39 3 33 [3,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222233
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22224 : audit 39 4 32 [4,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222 : audit 40 2 36 [2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22222
  · exact prefix_22223
  · exact prefix_22224
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_222333 : audit 38 3 29 [3,3,3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22233 : audit 39 3 32 [3,3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22234 : audit 39 4 31 [4,3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2223 : audit 40 3 35 [3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22233
  · exact prefix_22234
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2224 : audit 40 4 34 [4,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_222 : audit 41 2 38 [2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2222
  · exact prefix_2223
  · exact prefix_2224
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_223333 : audit 38 3 28 [3,3,3,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22333 : audit 39 3 31 [3,3,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_223333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2233 : audit 40 3 34 [3,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2234 : audit 40 4 33 [4,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_223 : audit 41 3 37 [3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2233
  · exact prefix_2234
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2244 : audit 40 4 32 [4,4,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_224 : audit 41 4 36 [4,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2244
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22 : audit 42 2 40 [2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222
  · exact prefix_223
  · exact prefix_224
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_233333 : audit 38 3 27 [3,3,3,3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_23333 : audit 39 3 30 [3,3,3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_233333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2333 : audit 40 3 33 [3,3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_23333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2334 : audit 40 4 32 [4,3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_233 : audit 41 3 36 [3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2333
  · exact prefix_2334
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2344 : audit 40 4 31 [4,4,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_234 : audit 41 4 35 [4,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2344
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_23 : audit 42 3 39 [3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_233
  · exact prefix_234
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_244 : audit 41 4 34 [4,4,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_24 : audit 42 4 38 [4,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_244
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_25 : audit 42 5 37 [5,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2 : audit 43 2 42 [2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22
  · exact prefix_23
  · exact prefix_24
  · exact prefix_25
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_33333 : audit 39 3 29 [3,3,3,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_3333 : audit 40 3 32 [3,3,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_33333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_3334 : audit 40 4 31 [4,3,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_333 : audit 41 3 35 [3,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_3333
  · exact prefix_3334
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_334 : audit 41 4 34 [4,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_33 : audit 42 3 38 [3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_333
  · exact prefix_334
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_344 : audit 41 4 33 [4,4,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_34 : audit 42 4 37 [4,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_344
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_35 : audit 42 5 36 [5,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_3 : audit 43 3 41 [3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_33
  · exact prefix_34
  · exact prefix_35
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_444 : audit 41 4 32 [4,4,4]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_44 : audit 42 4 36 [4,4]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_444
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_4 : audit 43 4 40 [4]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_44
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_5 : audit 43 5 39 [5]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem branch (s : ℕ) (lo : 2 ≤ s) (hi : s ≤ 44) :
    audit 43 s (44-s) [s]=true := by
  interval_cases s
  · exact prefix_2
  · exact prefix_3
  · exact prefix_4
  · exact prefix_5
  all_goals decide +kernel

private theorem audited : audit 44 2 44 [] = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨rfl,List.all_eq_true.mpr ?_⟩
  intro k hk
  have lim := List.mem_range.mp hk
  exact branch (2+k) (by omega) (by omega)

private theorem audit_complete (l acc : List ℕ) (fuel low : ℕ) (len : l.length ≤ fuel)
    (pos : 0 < low) (parts : ∀ x∈l, low ≤ x) (sorted : l.Pairwise (·≤·))
    (ok : audit fuel low l.sum acc = true) : succeeds (acc.reverse++l) = true := by
  induction l generalizing acc fuel low with
  | nil =>
    cases fuel with
    | zero => simpa [audit] using ok
    | succ f => simpa using (Bool.and_eq_true_iff.mp ok).1
  | cons a l ih =>
    cases fuel with
    | zero => simp at len
    | succ f =>
      have ha : low ≤ a := parts a (by simp)
      have steps := (Bool.and_eq_true_iff.mp ok).2
      have reach : a-low∈List.range (a+l.sum+1-low) := List.mem_range.mpr (by omega)
      have next := List.all_eq_true.mp steps (a-low) reach
      change audit f (low+(a-low)) (a+l.sum-(low+(a-low))) ((low+(a-low))::acc)=true at next
      rw [show low+(a-low)=a by omega,Nat.add_sub_cancel_left] at next
      have hs := List.pairwise_cons.mp sorted
      have result := ih (a::acc) f a (by simpa using len) (by omega) hs.1 hs.2 next
      simpa [List.reverse_cons,List.append_assoc] using result

/-- At side 44, some ordering leaves at most thirteen rows empty. Thirteen
can occur only on one of 39 listed partitions. Twelve or more empty rows
requires at most nine columns or one of the eleven listed wider partitions. -/
theorem choose (l : List ℕ) (sum : l.sum=44) (parts : ∀ x∈l, 2 ≤ x) :
    ∃ o c : List ℕ, o.Perm l ∧ c.Perm l ∧ bound o ≤ 13 ∧
      (12 ≤ bound o → c.length ≤ 9 ∨ c∈wide12) ∧ (13 ≤ bound o → c∈peaks) := by
  let sorted := l.mergeSort (fun a b => decide (a ≤ b))
  have perm : sorted.Perm l := List.mergeSort_perm _ _
  have ss : sorted.sum=44 := perm.sum_eq.trans sum
  have ps (x : ℕ) (hx : x∈sorted) : 2 ≤ x := parts x (perm.mem_iff.mp hx)
  have len : sorted.length ≤ 44 := (List.length_le_sum_of_one_le sorted
    (fun x hx => (by omega : 1 ≤ 2).trans (ps x hx))).trans_eq ss
  have order : sorted.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) l
  have check := audit_complete sorted [] 44 2 len (by decide) ps order (by simpa [ss] using audited)
  change succeeds sorted=true at check
  have plant : ∃ o, o.Perm sorted ∧ bound o ≤ ceiling sorted := by
    rcases Bool.or_eq_true_iff.mp check with yes|rest
    · exact ⟨_, lastFirst_perm 2 sorted, of_decide_eq_true yes⟩
    rcases Bool.or_eq_true_iff.mp rest with yes|other
    · exact ⟨_, lastFirst_perm 1 sorted, of_decide_eq_true yes⟩
    obtain ⟨o,_,yes⟩ := List.any_eq_true.mp other
    obtain ⟨fits,valid⟩ := Bool.and_eq_true_iff.mp yes
    exact ⟨o, of_decide_eq_true valid, of_decide_eq_true fits⟩
  obtain ⟨o,po,limit⟩ := plant
  refine ⟨o,sorted,po.trans perm,perm,?_⟩
  unfold ceiling at limit
  split at limit
  next p =>
    have widths : peaks.all (fun c => decide (c.length ≤ 9))=true := by decide
    have small : sorted.length ≤ 9 := of_decide_eq_true (List.all_eq_true.mp widths sorted p)
    exact ⟨limit,fun _ => Or.inl small,fun _ => p⟩
  next p =>
    split at limit
    next h => exact ⟨by omega,fun _ => h,by omega⟩
    next h => exact ⟨by omega,by omega,by omega⟩

end ToroidalSide44Counts

namespace ToroidalSide44Numeric
open ToroidalSide44Counts ToroidalSide44Profiles

def Plan.fits (p : Plan) (c r : List ℕ) : Prop :=
  p.width=c.length ∧ p.rows=r ∧ (∀s∈c,s∈p.sizes) ∧ (c.map p.limit).sum < p.demand
instance (p : Plan) (c r : List ℕ) : Decidable (p.fits c r) := by unfold Plan.fits; infer_instance

private def passes (c r : List ℕ) :=
  target c.length r || plans.any (fun p => decide (p.fits c r))

private theorem unpack {c r : List ℕ} (h : passes c r=true) :
    target c.length r=true ∨ ∃p∈plans,p.fits c r := by
  rcases Bool.or_eq_true_iff.mp h with yes|other
  · exact Or.inl yes
  obtain ⟨p,hp,ok⟩ := List.any_eq_true.mp other
  exact Or.inr ⟨p,hp,of_decide_eq_true ok⟩


/-- These three column lists have a separate vertical construction with at most twelve holes. -/
def exceptions : List (List ℕ) := [[2,7,7,7,7,7,7],[7,7,7,7,7,9],[7,7,7,7,8,8]]

private def narrowPlans (w : ℕ) := (plans.take 8).filter (fun p => p.width=w)

private def accepts (p : Plan) (c : List ℕ) :=
  decide ((∀s∈c, s∈p.sizes) ∧ (c.map p.limit).sum < p.demand)
/-- Fixed-length sorted partitions. The next part cannot exceed the
remaining sum divided by the number of remaining parts. -/
private def colLists : ℕ → ℕ → ℕ → List (List ℕ)
  | 0,_,total => if total=0 then [[]] else []
  | n+1,low,total => (List.range (total/(n+1)+1-low)).flatMap (fun k =>
      (colLists n (low+k) (total-(low+k))).map ((low+k)::·))

private theorem under (c : List ℕ) (a : ℕ) (le : ∀k∈c,a ≤ k) : a*c.length ≤ c.sum := by
  induction c with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun k h => le k (by simp [h]))
    have head := le x (by simp)
    simp only [List.length_cons,List.sum_cons,Nat.mul_succ]
    omega

private theorem col_mem (c : List ℕ) (low : ℕ) (order : c.Pairwise (·≤·))
    (parts : ∀s∈c,low ≤ s) : c∈colLists c.length low c.sum := by
  induction c generalizing low with
  | nil => simp [colLists]
  | cons x xs ih =>
    have lb := parts x (by simp)
    have ⟨gt,sorted⟩ := List.pairwise_cons.mp order
    have top : x≤(x+xs.sum)/(xs.length+1) := (Nat.le_div_iff_mul_le (by omega)).mpr (by
      have h:=under xs x gt
      simp only [Nat.mul_add,Nat.mul_one]
      omega)
    simp only [List.length_cons,List.sum_cons,colLists,List.mem_flatMap,List.mem_range,List.mem_map]
    refine ⟨x-low,by omega,xs,?_,by rw [show low+(x-low)=x by omega]⟩
    rw [show low+(x-low)=x by omega,Nat.add_sub_cancel_left]
    exact ih x sorted gt


private def orderHints : ℕ → List (List ℕ)
  | 6 => [[4,5,3,1,0,2],[5,0,4,2,3,1]]
  | 7 => [[6,0,5,4,2,1,3],[6,1,2,5,3,4,0],[6,5,3,4,1,0,2],[6,3,5,0,1,2,4],[6,3,0,2,5,4,1],[4,5,6,2,1,3,0]]
  | 8 => [[7,1,4,2,6,3,5,0],[7,5,0,6,3,1,2,4],[7,6,3,5,4,1,0,2],[7,4,0,1,5,6,2,3],[7,0,6,4,1,2,3,5],[7,6,5,0,2,3,1,4],[7,2,5,6,4,3,0,1],[7,0,1,2,3,6,5,4]]
  | 9 => [[8,6,0,1,7,5,4,2,3],[7,8,0,1,2,4,5,3,6],[8,5,0,7,6,1,2,3,4],[7,4,6,0,1,8,3,5,2],[8,4,5,6,2,7,0,1,3],[8,0,7,6,1,2,3,4,5],[7,6,0,1,2,5,8,3,4],[6,7,0,8,5,4,1,2,3],[8,2,3,4,0,5,6,7,1],[5,6,8,7,4,3,2,0,1],[8,3,5,0,1,7,4,6,2],[8,4,5,1,0,6,7,2,3],[7,6,0,1,2,8,5,3,4],[6,7,8,3,4,1,2,5,0],[8,3,7,0,5,6,2,4,1],[8,5,0,6,1,2,3,4,7],[7,8,0,5,6,1,2,3,4],[7,3,8,4,0,5,6,1,2],[8,4,5,6,7,3,2,0,1],[8,2,7,3,4,5,6,0,1],[7,2,8,3,0,4,5,6,1],[0,1,2,7,3,6,8,4,5],[7,4,0,8,5,1,2,6,3]]
  | _ => []

private def orderByRanks (cols js : List ℕ) : List ℕ := js.map (fun j => cols.getD j 0)
private def better (c : List ℕ) := (orderHints c.length).any (fun js =>
  let o := orderByRanks c js
  decide (bound o ≤ 11) && decide (o.Perm c))
private def narrowOK (w : ℕ) (c : List ℕ) :=
  (narrowPlans w).all (fun p => accepts p c) || better c

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem narrow6 (a : ℕ) (lo : 2 ≤ a) (hi : a ≤ 7) :
    ((colLists 5 a (44-a)).all fun tail => narrowOK 6 (a::tail))=true := by
  interval_cases a <;> decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem narrow7 (a : ℕ) (lo : 2 ≤ a) (hi : a ≤ 7) :
    ((colLists 6 a (44-a)).all fun tail => narrowOK 7 (a::tail))=true := by
  interval_cases a <;> decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem narrow8 (a : ℕ) (lo : 2 ≤ a) (hi : a ≤ 7) :
    ((colLists 7 a (44-a)).all fun tail => narrowOK 8 (a::tail))=true := by
  interval_cases a <;> decide +kernel

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
private theorem narrow9 (a : ℕ) (lo : 2 ≤ a) (hi : a ≤ 7) :
    ((colLists 8 a (44-a)).all fun tail => narrowOK 9 (a::tail))=true := by
  interval_cases a <;> decide +kernel

private theorem certificate (w a : ℕ) (hw : 6 ≤ w) (up : w ≤ 9) (lo : 2 ≤ a) (hi : a ≤ 7) :
    ((colLists (w-1) a (44-a)).all fun tail => narrowOK w (a::tail))=true := by
  interval_cases w
  · exact narrow6 a lo hi
  · exact narrow7 a lo hi
  · exact narrow8 a lo hi
  · exact narrow9 a lo hi

private theorem narrow_case (c r : List ℕ) (cs : c.sum=44) (parts : ∀s∈c,2 ≤ s)
    (width : c.length ≤ 9) (p : Plan) (hp : p∈narrowPlans c.length) (pr : p.rows=r) :
    (∃q∈plans, q.fits c r) ∨ ∃o : List ℕ, o.Perm c ∧ bound o ≤ 11 := by
  obtain ⟨mem,wmatch⟩ := List.mem_filter.mp hp
  have pw : p.width=c.length := of_decide_eq_true wmatch
  have low : 6 ≤ c.length := by
    have widths : (plans.take 8).all (fun z => decide (6 ≤ z.width))=true := by decide
    rw [←pw]
    exact of_decide_eq_true (List.all_eq_true.mp widths p mem)
  let sorted := c.mergeSort (fun a b => decide (a ≤ b))
  have sc : sorted.Perm c := List.mergeSort_perm _ _
  have asc : sorted.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) c
  have mass : sorted.sum=44 := sc.sum_eq.trans cs
  have all (x : ℕ) (hx:x∈sorted) : 2 ≤ x := parts x (sc.mem_iff.mp hx)
  have size := sc.length_eq
  have checked : narrowOK c.length sorted=true := by
    cases eq : sorted with
    | nil => simp [eq] at mass
    | cons a tail =>
      rw [eq] at size mass all asc
      obtain ⟨gt,sortedTail⟩ := List.pairwise_cons.mp asc
      have len : tail.length+1=c.length := size
      have total : a+tail.sum=44 := mass
      have prod : a*6 ≤ a*(tail.length+1) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.mul_succ a tail.length] at prod
      have val := under tail a gt
      have table := certificate c.length a low width (all a (by simp)) (by omega)
      have cand := col_mem tail a sortedTail gt
      rw [show tail.length=c.length-1 by omega, show tail.sum=44-a by omega] at cand
      exact List.all_eq_true.mp table tail cand
  rcases Bool.or_eq_true_iff.mp checked with ok|order
  · obtain ⟨domain,limit⟩ := of_decide_eq_true (List.all_eq_true.mp ok p hp)
    exact Or.inl ⟨p,List.mem_of_mem_take mem,pw,pr,fun x hx => domain x (sc.mem_iff.mpr hx),(sc.map p.limit).sum_eq ▸ limit⟩
  · obtain ⟨js,_,ok⟩ := List.any_eq_true.mp order
    obtain ⟨bound,perm⟩ := Bool.and_eq_true_iff.mp ok
    exact Or.inr ⟨orderByRanks sorted js,(of_decide_eq_true perm).trans sc,of_decide_eq_true bound⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem narrowRows :
    ((List.range 10).all fun w => twelve.all fun r =>
       target w r || (narrowPlans w).any (fun p => decide (p.rows=r)))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem wideRows : (wide12.all fun c => twelve.all (passes c))=true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
private theorem peakRows : (peaks.all fun c => decide (c∈exceptions) || thirteen.all (passes c))=true := by decide +kernel

/-- A minimum-hole arrangement either has a certified packing or a certified
single-column move. The last branch gives a vertical order with fewer holes. -/
theorem dispatch (c r : List ℕ) (cs : c.sum=44) (parts : ∀s∈c,2 ≤ s)
    (small : ∀k∈r,2 ≤ k) (sorted : r.Pairwise (·≥·)) (budget : cost r ≤ 13)
    (at12 : 12 ≤ cost r → c.length ≤ 9 ∨ c∈wide12)
    (at13 : 13 ≤ cost r → c∈peaks ∧ c∉exceptions) :
    target c.length r=true ∨ (∃p∈plans,p.fits c r) ∨ ∃o : List ℕ,o.Perm c ∧ bound o < cost r := by
  rcases classify r small sorted budget with ready|⟨f,hr⟩|⟨f,hr⟩
  · exact Or.inl (by simp [target,ready])
  · rcases at12 (by omega) with narrow|wide
    · have options := List.all_eq_true.mp (List.all_eq_true.mp narrowRows c.length (List.mem_range.mpr (by omega))) r hr
      rcases Bool.or_eq_true_iff.mp options with direct|plan
      · exact Or.inl direct
      obtain ⟨p,hp,h⟩ := List.any_eq_true.mp plan
      rcases narrow_case c r cs parts narrow p hp (of_decide_eq_true h) with found|⟨o,oc,better⟩
      · exact Or.inr (Or.inl found)
      · exact Or.inr (Or.inr ⟨o,oc,by omega⟩)
    · exact (unpack (List.all_eq_true.mp (List.all_eq_true.mp wideRows c wide) r hr)).imp_right Or.inl
  · obtain ⟨peak,clear⟩ := at13 (by omega)
    have ok := Bool.or_eq_true_iff.mp (List.all_eq_true.mp peakRows c peak)
    have all := ok.resolve_left (fun h => clear (of_decide_eq_true h))
    exact (unpack (List.all_eq_true.mp all r hr)).imp_right Or.inl

end ToroidalSide44Numeric

namespace ToroidalSide44Physical
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide44Hist
open ToroidalSide44Vectors ToroidalSide44Returned ToroidalSide44Reify ToroidalSide44Numeric
open ToroidalSide44Profiles
abbrev K := Fin 44

private theorem choose_column (p : Plan) (hp : p∈plans) (A : K → Finset K) (v : K→K)
    (C : Finset K) (inside : ∀y,row A univ v y⊆C)
    (cols : List ℕ) (cs : cols.Perm (C.toList.map (fun c=>(A c).card)))
    (order : p.rows.Perm ((univ.filter (fun y=>2 ≤ load A v y)).toList.map (load A v)))
    (demand : (cols.map p.limit).sum < p.demand) :
    ∃c∈C,p.limit (A c).card < (p.watch.map (inc A v c)).sum := by
  have lim : (cols.map p.limit).sum=∑ c∈C,p.limit (A c).card := by
    rw [(cs.map p.limit).sum_eq,List.map_map]
    exact (Multiset.sum_map_toList C.val _).trans (Finset.sum_map_val C _)
  have count (ks : List ℕ) (yes : ∀ k∈ks,2 ≤ k) :
      (∑ c∈C, (ks.map (inc A v c)).sum)=(ks.map (fun k=>k*p.rows.count k)).sum := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      simp only [List.map_cons,List.sum_cons,sum_add_distrib]
      rw [ih (fun j hj=>yes j (by simp [hj])),column_sum A v C inside k,
        body_count _ _ order k (yes k (by simp))]
  by_contra! fail
  have upper := sum_le_sum (s:=C) (fun i hi=>fail i hi)
  rw [count _ (plan_rows p hp).2,←lim] at upper
  exact demand.not_ge upper

/-- Apply the checked finite certificate to actual rows and a new shift of one column. -/
theorem of_plan (p : Plan) (hp : p∈plans) (A : K → Finset K) (v : K→K)
    (total : (∑y,load A v y)=44) (C : Finset K) (inside : ∀y,row A univ v y⊆C)
    (cols : List ℕ) (cs : cols.Perm (C.toList.map (fun c=>(A c).card)))
    (fit : p.fits cols p.rows)
    (order : p.rows.Perm ((univ.filter (fun y=>2 ≤ load A v y)).toList.map (load A v)))
    (sorted : p.rows.Pairwise (·≥·)) (ex : cost p.rows=(level (load A v) 0).card)
    (opt : ∀w:K→K,(level (load A v) 0).card≤(level (load A w) 0).card) :
    ∃ w : K→K, ∃ r : List ℕ, r.Perm ((univ.filter (fun y=>2 ≤ load A w y)).toList.map (load A w)) ∧
      r.Pairwise (·≥·) ∧ target cols.length r=true := by
  classical
  obtain ⟨c,hc,high⟩ := choose_column p hp A v C inside cols cs order fit.2.2.2
  have colmem : (A c).card∈p.sizes := fit.2.2.1 _ (cs.mem_iff.mpr
    (List.mem_map.mpr ⟨c,mem_toList.mpr hc,rfl⟩))
  let r := p.rows
  let s := (A c).card
  let a := ix r A v c
  let B := ToroidalSide44Numeric.base r s a
  let f := ToroidalSide40Reshift.base A v c
  have cap (y : K) : load A v y ≤ r.headD 0 := point_upper _ r order sorted (plan_rows p hp).1 _
  have pos : 1 ≤ r.headD 0 := by
    obtain ⟨a,l,e⟩ := List.exists_cons_of_ne_nil (plan_rows p hp).1
    have mem := order.mem_iff.mp (e ▸ List.mem_cons_self : a∈p.rows)
    obtain ⟨y,hy,h⟩ := List.mem_map.mp mem
    have := (mem_filter.mp (mem_toList.mp hy)).2
    change 1 ≤ p.rows.headD 0; rw [e]; change 1 ≤ a; omega
  have full : s=inc A v c 1+a.sum := incidence_mass r A v c pos cap
  have own (k : ℕ) : (ToroidalSide44Numeric.own s a).getD k 0=inc A v c k := own_at r A v c pos cap k
  have single : (level (load A v) 1).card=44-r.sum := singles_count _ r order total
  have lower := singleton_capacity A v c opt
  simp only [Fintype.card_fin] at lower
  have inc1 : inc A v c 1 ≤ 44-r.sum := (inc_le A v c 1).trans_eq single
  have body : a.sum ≤ cost r := body_capacity r A v c order
  have eligible : eligible p s a := by
    refine ⟨by omega,?_,?_,?_,?_⟩
    · change s-a.sum ≤ 44-r.sum; omega
    · change s-cost r ≤ s-a.sum; omega
    · rw [show s-a.sum=inc A v c 1 by omega,ex]; exact lower
    · change p.limit s < (p.watch.map (fun k => (ToroidalSide44Numeric.own s a).getD k 0)).sum
      simp only [own]; exact high
  have accepted := local_shift p hp s colmem a (ix_allowed r A v c order) eligible
  have B_at (k : ℕ) : B.getD k 0=(level f k).card := base_at r A v c order total ex pos cap k
  have Bwide : B.length=r.headD 0+1 := by
    simp only [B,ToroidalSide44Numeric.base,ToroidalSide44Numeric.old,ToroidalSide44Numeric.body,
      List.length_append,List.length_cons,List.length_nil,List.length_map,List.length_range]; omega
  have cover (y : K) : f y < B.length := by
    rw [Bwide]
    exact Nat.lt_succ_of_le ((card_le_card (erase_subset _ _)).trans (cap y))
  let wb := witness p s a
  obtain ⟨t,ht⟩ := actual_shift f (A c) B wb.1 wb.2 (witness_nodup p s a) cover B_at
  have h0 := (optimal_hits A v c t opt).trans (original_hits A v c 0).le
  change hits (level f 0) (A c) t ≤ inc A v c 1 at h0
  have hmem := physical_hits f (A c) t B (s-a.sum) cover B_at (by omega)
  let counts := after B (hitvec B.length f (A c) t)
  have yes := accepted _ hmem ht
  let w := Function.update v c t
  have loadw : load A w = added f (A c) t := funext (row_update A v c t)
  refine ⟨w,shape counts,shape_order counts _ ?_,shape_sorted counts,?_⟩
  · intro k
    rw [loadw]
    exact after_at _ _ _ _ cover B_at k
  · rw [←fit.1]
    exact yes

end ToroidalSide44Physical

namespace ToroidalSide44Bound
open Finset ToroidalSmallColumns ToroidalSide44Counts

abbrev K := Fin 44

/-- The number of uncovered rows after the specified vertical shifts. -/
def holes (A : K → Finset K) (v : K → K) : ℕ :=
  (univ.filter (fun y => (row A univ v y).card=0)).card

/-- A minimum-hole arrangement has at most thirteen empty rows. At the two
largest counts its physical column sizes satisfy the finite restrictions. -/
theorem arrange (A : K → Finset K) (total : (∑ i,(A i).card)=44)
    (paired : ∀ i,(A i).Nonempty → 2≤(A i).card) :
    let C := univ.filter (fun i=>(A i).Nonempty)
    ∃ v : K→K, ∃ c : List ℕ,
      c.Perm (C.toList.map (fun i=>(A i).card)) ∧
      (∀ w, holes A v ≤ holes A w) ∧ holes A v ≤ 13 ∧
      (12 ≤ holes A v → c.length ≤ 9 ∨ c ∈ wide12) ∧
      (13 ≤ holes A v → c ∈ peaks) := by
  classical
  let C := univ.filter (fun i=>(A i).Nonempty)
  let sizes := C.toList.map (fun i=>(A i).card)
  obtain ⟨sum,two⟩ := ToroidalProfilePacking.columns A total paired
  obtain ⟨o,c,op,cp,cap,at12,at13⟩ := ToroidalSide44Counts.choose sizes sum two
  obtain ⟨w,low⟩ := ToroidalSide35Empty.of_support_order A C o
    (fun i hi => mem_filter.mpr ⟨mem_univ _,hi⟩) op
  change holes A w ≤ bound o at low
  let attained (k : ℕ) := ∃ z : K→K, holes A z=k
  have someCount : ∃ k, attained k := ⟨holes A w,w,rfl⟩
  obtain ⟨v,minimal⟩ := Nat.find_spec someCount
  have opt (z : K→K) : holes A v ≤ holes A z := by
    rw [minimal]
    exact Nat.find_min' someCount ⟨z,rfl⟩
  have best := (opt w).trans low
  exact ⟨v,c,cp,opt,best.trans cap,fun h=>at12 (h.trans best),fun h=>at13 (h.trans best)⟩

end ToroidalSide44Bound

namespace ToroidalSide44Anchors
open Finset ToroidalThreeHorizontal ToroidalSide35Empty ToroidalSide38Parity
abbrev K := Fin 44

theorem rare (A B C : Finset K) (p cap : ℕ) (absent : ¬∀d,p ≤ reps A B d)
    (budget : (44+p-1-(A.card+B.card))*(44-C.card)/44 ≤ cap) :
    ∃u v w : K, (((shift A u ∪ shift B v) ∪ shift C w)ᶜ).card ≤ cap := by
  classical
  push Not at absent
  obtain ⟨d,low⟩ := absent
  let P := shift A (-d) ∪ shift B (-(0:K))
  have cross := ToroidalSide42Anchors.shared_card A B d 0
  rw [sub_zero] at cross
  have size := card_union_add_card_inter (shift A (-d)) (shift B (-(0:K)))
  have equalA : (shift A (-d)).card=A.card := card_map _
  have equalB : (shift B (-(0:K))).card=B.card := card_map _
  have vacancies : Pᶜ.card ≤ 44+p-1-(A.card+B.card) := by
    rw [card_compl,Fintype.card_fin]
    dsimp only [P]
    omega
  obtain ⟨w,more⟩ := one_step Pᶜ C
  have mem_shift (y : K) : y∈shift C w ↔ y-w∈C := by
    constructor
    · intro hy
      obtain ⟨a,ha,h⟩ := mem_map.mp hy
      change a+w=y at h
      simpa [←h] using ha
    · intro hy
      exact mem_map.mpr ⟨y-w,hy,sub_add_cancel _ _⟩
  have eq : (Pᶜ.filter (fun y=>y-w∉C))=(P∪shift C w)ᶜ := by
    ext y
    simp [mem_shift]
  rw [eq,Fintype.card_fin] at more
  exact ⟨-d,-(0:K),w,more.trans ((Nat.div_le_div_right (Nat.mul_le_mul_right _ vacancies)).trans budget)⟩

/-- If some pair of columns has a small intersection, start with that pair.
Otherwise anchor all three at one mark and apply the three-pair count. -/
theorem cover (A B C : Finset K) (p q r cap : ℕ)
    (ab : (44+p-1-(A.card+B.card))*(44-C.card)/44 ≤ cap)
    (ac : (44+q-1-(A.card+C.card))*(44-B.card)/44 ≤ cap)
    (bc : (44+r-1-(B.card+C.card))*(44-A.card)/44 ≤ cap)
    (last : 44+p+q+r-(A.card+B.card+C.card+1) ≤ cap)
    (budget : (p+1)*(A.card*B.card-p*44)*C.card +
      (q+1)*(A.card*C.card-q*44)*B.card +
      A.card*((r+1)*(B.card*C.card-r*44)) < A.card*B.card*C.card) :
    ∃u v w : K, (((shift A u∪shift B v)∪shift C w)ᶜ).card ≤ cap := by
  classical
  by_cases pab : ∀d,p ≤ reps A B d
  · by_cases pac : ∀d,q ≤ reps A C d
    · by_cases pbc : ∀d,r ≤ reps B C d
      · obtain ⟨u,v,w,floor⟩ := ToroidalSide42Anchors.aligned A B C p q r pab pac pbc budget
        exact ⟨u,v,w,by rw [card_compl,Fintype.card_fin]; omega⟩
      · obtain ⟨v,w,u,small⟩ := rare B C A r cap pbc bc
        exact ⟨u,v,w,by simpa only [union_comm,union_assoc,union_left_comm] using small⟩
    · obtain ⟨u,w,v,small⟩ := rare A C B q cap pac ac
      exact ⟨u,v,w,by simpa only [union_comm,union_assoc,union_left_comm] using small⟩
  · exact rare A B C p cap pab ab

end ToroidalSide44Anchors

namespace ToroidalSide44Bound
open Finset ToroidalSide35Empty ToroidalSmallColumns ToroidalThreeHorizontal

/-- Prescribe the first three column sizes and their joint coverage. Their
remaining physical columns can be processed in any specified size order. -/
theorem three_then_tail (A : K → Finset K) (C : Finset K) (a b c e : ℕ) (tail : List ℕ)
    (order : (a::b::c::tail).Perm (C.toList.map (fun i=>(A i).card)))
    (cover : ∀ X Y Z : Finset K, X.card=a → Y.card=b → Z.card=c →
      ∃u v w : K, (((shift X u∪shift Y v)∪shift Z w)ᶜ).card ≤ e) :
    ∃v : K→K, holes A v ≤ curve 44 e tail := by
  classical
  let size := fun i => (A i).card
  have lift : Relation.Comp (fun xs is => xs = List.map size is) List.Perm (a::b::c::tail) C.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨ids,mapEq,perm⟩ := lift
  have nd := perm.nodup_iff.mpr C.nodup_toList
  obtain ⟨i,ids,rfl,ci,rest⟩ := List.map_eq_cons_iff.mp mapEq.symm
  obtain ⟨j,ids,rfl,cj,rest⟩ := List.map_eq_cons_iff.mp rest
  obtain ⟨k,ids,rfl,ck,rest⟩ := List.map_eq_cons_iff.mp rest
  obtain ⟨fi,nd⟩ := List.nodup_cons.mp nd
  obtain ⟨fj,nd⟩ := List.nodup_cons.mp nd
  obtain ⟨fk,nd⟩ := List.nodup_cons.mp nd
  have ij : i≠j := fun eq=>fi (by simp [eq])
  have ik : i≠k := fun eq=>fi (by simp [eq])
  have jk : j≠k := fun eq=>fj (by simp [eq])
  obtain ⟨u,v,w,low⟩ := cover (A i) (A j) (A k) ci cj ck
  let E := ((shift (A i) u∪shift (A j) v)∪shift (A k) w)ᶜ
  obtain ⟨d,room⟩ := ordered A ids nd E
  change (emptyIn A E ids.toFinset d).card ≤ curve 44 E.card (ids.map size) at room
  rw [rest] at room
  have lim := room.trans (curve_mono 44 tail low)
  let final (h : K) := if h=i then u else if h=j then v else if h=k then w else d h
  refine ⟨final,(card_le_card ?_).trans lim⟩
  intro y hy
  have avoid (l : K) : y-final l∉A l := by
    intro hit
    have mem : l∈row A univ final y := mem_filter.mpr ⟨mem_univ _,hit⟩
    rw [card_eq_zero.mp (mem_filter.mp hy).2] at mem
    exact notMem_empty _ mem
  have mark (h : K) (t : K) (ht : final h=t) : y∉shift (A h) t := by
    intro hy
    obtain ⟨x,hx,eq⟩ := mem_map.mp hy
    change x+t=y at eq
    exact avoid h (by simpa [ht,←eq] using hx)
  simp only [emptyIn,mem_filter]
  constructor
  · apply mem_compl.mpr
    simp only [mem_union,not_or]
    exact ⟨⟨mark i u (by simp [final]),mark j v (by simp [final,ij.symm])⟩,
      mark k w (by simp [final,ik.symm,jk.symm])⟩
  · intro l hl
    have mem := List.mem_toFinset.mp hl
    have ni : l≠i := fun eq => fi (by simp [←eq,mem])
    have nj : l≠j := fun eq => fj (by simp [←eq,mem])
    have nk : l≠k := fun eq => fk (eq ▸ mem)
    simpa [final,ni,nj,nk] using avoid l

def anchorPeaks : List (List ℕ) := [
  [2,7,7,7,7,7,7],[4,5,5,5,5,10,10],[4,5,5,10,10,10],
  [5,5,5,9,10,10],[5,5,10,10,14],[5,5,11,11,12],[7,7,7,7,7,9]]

private theorem with_anchor (A : K→Finset K) (C : Finset K) (original : List ℕ)
    (p q r a b c e : ℕ) (tail : List ℕ)
    (physical : original.Perm (C.toList.map (fun i=>(A i).card)))
    (order : (a::b::c::tail).Perm original)
    (ab : (44+p-1-(a+b))*(44-c)/44 ≤ e)
    (ac : (44+q-1-(a+c))*(44-b)/44 ≤ e)
    (bc : (44+r-1-(b+c))*(44-a)/44 ≤ e)
    (last : 44+p+q+r-(a+b+c+1) ≤ e)
    (pay : (p+1)*(a*b-p*44)*c + (q+1)*(a*c-q*44)*b +
       a*((r+1)*(b*c-r*44)) < a*b*c)
    (endcap : curve 44 e tail ≤ 12) :
    ∃ v : K→K, holes A v ≤ 12 := by
  obtain ⟨v,hv⟩ := three_then_tail A C a b c e tail (order.trans physical) (by
    intro X Y Z x y z
    apply ToroidalSide44Anchors.cover X Y Z p q r e <;> simp only [x,y,z] <;> assumption)
  exact ⟨v,hv.trans endcap⟩

/-- Seven of the thirty-nine numerical peaks save one more empty row by
placing three columns together before continuing the ordinary recurrence. -/
theorem improve (A : K → Finset K) (C : Finset K) (c : List ℕ)
    (physical : c.Perm (C.toList.map (fun i=>(A i).card))) (peak : c∈anchorPeaks) :
    ∃v : K→K, holes A v ≤12 := by
  simp only [anchorPeaks,List.mem_cons,List.not_mem_nil,or_false] at peak
  rcases peak with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply with_anchor A C _ 1 1 1 7 7 7 25 [2,7,7,7] physical <;> decide
  · apply with_anchor A C _ 1 1 2 5 10 10 22 [5,5,5,4] physical <;> decide
  · apply with_anchor A C _ 1 1 2 5 10 10 22 [5,10,4] physical <;> decide
  · apply with_anchor A C _ 1 1 2 5 10 10 22 [5,5,9] physical <;> decide
  · apply with_anchor A C _ 1 1 2 5 10 10 22 [5,14] physical <;> decide
  · apply with_anchor A C _ 1 1 3 5 11 12 20 [5,11] physical <;> decide
  · apply with_anchor A C _ 1 1 1 7 7 7 25 [9,7,7] physical <;> decide

/-- At the maximum value thirteen, only thirty-two input column profiles
remain. The physical shifts minimize the number of empty rows. -/
theorem arrange_refined (A : K → Finset K) (total : (∑i,(A i).card)=44)
    (paired : ∀ i,(A i).Nonempty → 2≤(A i).card) :
    let C := univ.filter (fun i=>(A i).Nonempty)
    ∃ v : K→K, ∃ c : List ℕ, c.Perm (C.toList.map (fun i=>(A i).card)) ∧
      (∀ w, holes A v ≤ holes A w) ∧ holes A v ≤ 13 ∧
      (12 ≤ holes A v → c.length ≤ 9 ∨ c∈ToroidalSide44Counts.wide12) ∧
      (13 ≤ holes A v → c∈ToroidalSide44Counts.peaks ∧ c∉anchorPeaks) := by
  obtain ⟨v,c,cp,best,cap,h12,h13⟩ := arrange A total paired
  refine ⟨v,c,cp,best,cap,h12,fun large => ⟨h13 large,?_⟩⟩
  intro peak
  obtain ⟨w,hw⟩ := improve A _ c cp peak
  have le := best w
  omega

end ToroidalSide44Bound

namespace ToroidalSide44Anchors
open Finset ToroidalSide42Anchors ToroidalSide38Parity ToroidalThreeHorizontal

private def broken (A B : Finset K) := (A ×ˢ B).filter (fun p=>1 < reps A B (p.1-p.2))

private theorem broken_card (A B : Finset K) (floor : ∀d,1 ≤ reps A B d) :
    (broken A B).card ≤ 2*(A.card*B.card-44) := by
  have result := bad_count A B 1 floor
  simpa only [broken,card_filter,Finset.sum_product,bad,one_mul,Fintype.card_fin] using result

private def neighbors (A B : Finset K) (z : K) := A.filter (fun a=>reps A B (a-z) ≤ 1)

private theorem degrees (A C : Finset K) (ha : A.card=7) (hc : C.card=8) (floor : ∀d,1 ≤ reps A C d) :
    32 ≤ ∑z∈C,(neighbors A C z).card := by
  have result := bad_count A C 1 floor
  rw [ha,hc,Fintype.card_fin] at result
  have pair (z : K) : (neighbors A C z).card + (∑a∈A,bad A C 1 (a-z))=7 := by
    rw [←ha]
    simpa only [neighbors,bad,←card_filter,not_le] using
      (card_filter_add_card_filter_not (s:=A) (fun a=>reps A C (a-z) ≤ 1))
  have total := sum_congr (s₁:=C) rfl (fun z _ => pair z)
  rw [sum_add_distrib,Finset.sum_comm (s:=C) (t:=A)] at total
  simp only [sum_const,nsmul_eq_mul,hc] at total
  omega

private theorem get_type (C : Finset K) (hc : C.card=8) (f g : K→ℕ) (big : 32≤∑z∈C,f z)
    (types : ∀z∈C,(f z=7 ∧ g z=1) ∨ (f z=1 ∧ g z=7)) :
    ∃z∈C,f z=7 ∧ g z=1 := by
  by_contra! missing
  have all1 (z : K) (hz : z∈C) : f z=1 := by
    rcases types z hz with both|both
    · exact False.elim (missing z hz both.1 both.2)
    · exact both.1
  have equal : (∑z∈C,f z)=8 := calc
    _ = ∑_z∈C, (1:ℕ) := sum_congr rfl all1
    _ = 8 := by simp [hc]
  rw [equal] at big
  omega

/-- The three difference multiplicities can simultaneously equal one. -/
private theorem triangle (A B C : Finset K) (ha : A.card=7) (hb : B.card=7) (hc : C.card=8)
    (ab : ∀d,1 ≤ reps A B d) (ac : ∀d,1 ≤ reps A C d) (bc : ∀d,1 ≤ reps B C d) :
    ∃a∈A,∃b∈B,∃c∈C,reps A B (a-b) ≤ 1 ∧ reps A C (a-c) ≤ 1 ∧ reps B C (b-c) ≤ 1 := by
  classical
  by_contra! missing
  let L := neighbors A C
  let R := neighbors B C
  let F := broken A B
  have lf := degrees A C ha hc ac
  have rf := degrees B C hb hc bc
  change 32≤∑z∈C,(L z).card at lf
  change 32≤∑z∈C,(R z).card at rf
  have cap : F.card ≤ 10 := by simpa [F,ha,hb] using broken_card A B ab
  have rect (z : K) (hz : z∈C) : L z ×ˢ R z ⊆ F := by
    intro p hp
    obtain ⟨hl,hr⟩ := mem_product.mp hp
    obtain ⟨hA,hac⟩ := mem_filter.mp hl
    obtain ⟨hB,hbc⟩ := mem_filter.mp hr
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨hA,hB⟩,?_⟩
    by_contra! good
    have fail := missing p.1 hA p.2 hB z hz
    omega
  have small (z : K) (hz : z∈C) : (L z).card*(R z).card ≤ 10 := by
    rw [←card_product]
    exact (card_le_card (rect z hz)).trans cap
  have arithmetic (a b : ℕ) (la : a ≤ 7) (lb : b ≤ 7) (product : a*b ≤ 10) :
      a+b ≤ 8 ∧ (a+b=8 → (a=7 ∧ b=1) ∨ (a=1 ∧ b=7)) := by
    interval_cases a <;> omega
  have shape (z : K) (hz : z∈C) := arithmetic (L z).card (R z).card
    ((card_le_card (filter_subset _ _)).trans ha.le)
    ((card_le_card (filter_subset _ _)).trans hb.le) (small z hz)
  have tight (z : K) (hz : z∈C) : (L z).card+(R z).card=8 := by
    by_contra! different
    have hlt := sum_lt_sum (s:=C) (fun w hw=>(shape w hw).1)
      ⟨z,hz,lt_of_le_of_ne (shape z hz).1 different⟩
    rw [sum_add_distrib] at hlt
    simp only [sum_const,nsmul_eq_mul,hc] at hlt
    omega
  have types (z : K) (hz : z∈C) := (shape z hz).2 (tight z hz)
  obtain ⟨z,hz,lseven,rone⟩ := get_type C hc _ _ lf types
  obtain ⟨w,hw,rseven,lone⟩ := get_type C hc _ _ rf (fun t ht => (types t ht).elim
    (fun h => Or.inr h.symm) (fun h => Or.inl h.symm))
  have lz : L z=A := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  have rw' : R w=B := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
  obtain ⟨b,hb'⟩ := card_pos.mp (by omega : 0<(R z).card)
  obtain ⟨a,ha'⟩ := card_pos.mp (by omega : 0<(L w).card)
  have inA : a∈A := (mem_filter.mp ha').1
  let X := A.erase a ×ˢ {b}
  let Y := {a} ×ˢ B
  have dis : Disjoint X Y := by
    apply disjoint_left.mpr
    intro p hx hy
    have ne := (mem_erase.mp (mem_product.mp hx).1).1
    exact ne (mem_singleton.mp (mem_product.mp hy).1)
  have unionSub : X∪Y⊆F := by
    intro p hp
    rcases mem_union.mp hp with left|right
    · obtain ⟨h1,h2⟩ := mem_product.mp left
      apply rect z hz
      exact mem_product.mpr ⟨lz ▸ (mem_erase.mp h1).2,(mem_singleton.mp h2).symm ▸ hb'⟩
    · obtain ⟨h1,h2⟩ := mem_product.mp right
      apply rect w hw
      exact mem_product.mpr ⟨(mem_singleton.mp h1).symm ▸ ha',rw' ▸ h2⟩
  have bound := (card_le_card unionSub).trans cap
  rw [card_union_of_disjoint dis] at bound
  simp only [X,Y,card_product,card_singleton,card_erase_of_mem inA,ha,hb] at bound
  omega

/-- Three columns of sizes seven, seven, and eight cover at least twenty rows. -/
theorem seven_seven_eight (A B C : Finset K) (ha : A.card=7) (hb : B.card=7) (hc : C.card=8) :
    ∃u v w : K, (((shift A u∪shift B v)∪shift C w)ᶜ).card ≤ 24 := by
  classical
  by_cases ab : ∀d,1 ≤ reps A B d
  · by_cases ac : ∀d,1 ≤ reps A C d
    · by_cases bc : ∀d,1 ≤ reps B C d
      · obtain ⟨a,ina,b,inb,c,inc,pab,pac,pbc⟩ := triangle A B C ha hb hc ab ac bc
        let U := shift A (-a)
        let V := shift B (-b)
        let W := shift C (-c)
        have x : (U∩V).card ≤ 1 := (ToroidalSide42Anchors.shared_card A B a b).trans pab
        have y : (U∩W).card ≤ 1 := (ToroidalSide42Anchors.shared_card A C a c).trans pac
        have z : (V∩W).card ≤ 1 := (ToroidalSide42Anchors.shared_card B C b c).trans pbc
        have meet : 0<((U∩W)∩(V∩W)).card := card_pos.mpr ⟨0,mem_inter.mpr
          ⟨mem_inter.mpr ⟨ToroidalSide42Anchors.through_zero A a ina,ToroidalSide42Anchors.through_zero C c inc⟩,
           mem_inter.mpr ⟨ToroidalSide42Anchors.through_zero B b inb,ToroidalSide42Anchors.through_zero C c inc⟩⟩⟩
        have first := card_union_add_card_inter U V
        have second := card_union_add_card_inter (U∪V) W
        have third := card_union_add_card_inter (U∩W) (V∩W)
        have eq : (U∩W)∪(V∩W)=(U∪V)∩W := by ext; simp; tauto
        rw [eq] at third
        have uc : U.card=7 := (card_map _).trans ha
        have vc : V.card=7 := (card_map _).trans hb
        have wc : W.card=8 := (card_map _).trans hc
        exact ⟨-a,-b,-c,by change (((U∪V)∪W)ᶜ).card ≤ 24; rw [card_compl,Fintype.card_fin]; omega⟩
      · obtain ⟨v,w,u,low⟩ := ToroidalSide44Anchors.rare B C A 1 24 bc (by simp [ha,hb,hc])
        exact ⟨u,v,w,by simpa only [union_comm,union_left_comm,union_assoc] using low⟩
    · obtain ⟨u,w,v,low⟩ := ToroidalSide44Anchors.rare A C B 1 24 ac (by simp [ha,hb,hc])
      exact ⟨u,v,w,by simpa only [union_comm,union_left_comm,union_assoc] using low⟩
  · exact ToroidalSide44Anchors.rare A B C 1 24 ab (by simp [ha,hb,hc])

/-- This is the last width-six peak needed by the side-44 horizontal cases. -/
theorem four_sevens_two_eights (A : K→Finset K) (C : Finset K)
    (order : ([7,7,7,7,8,8] : List ℕ).Perm (C.toList.map (fun i=>(A i).card))) :
    ∃v : K→K, ToroidalSide44Bound.holes A v ≤ 12 := by
  have reorder : ([7,7,8,8,7,7] : List ℕ).Perm [7,7,7,7,8,8] := by decide
  obtain ⟨v,hv⟩ := ToroidalSide44Bound.three_then_tail A C 7 7 8 24 [8,7,7]
    (reorder.trans order) seven_seven_eight
  exact ⟨v,hv.trans (by decide)⟩

end ToroidalSide44Anchors

namespace ToroidalSide44Physical
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence
open ToroidalSide44Profiles ToroidalSide44Numeric ToroidalSide44Counts

/-- Rotate the columns so that the multiple rows have a certified horizontal placement. -/
theorem arrange (A : K → Finset K) (mass : (∑i,(A i).card)=44)
    (paired : ∀ i,(A i).Nonempty → 2≤(A i).card) :
    let C := univ.filter (fun i=>(A i).Nonempty)
    ∃ w : K→K, ∃ r : List ℕ,
      r.Perm ((univ.filter (fun y=>2 ≤ load A w y)).toList.map (load A w)) ∧
      r.Pairwise (·≥·) ∧ target C.card r=true ∧ ∀ y,row A univ w y⊆C := by
  classical
  let C := univ.filter (fun i=>(A i).Nonempty)
  change ∃ w : K→K, ∃ r : List ℕ, _ ∧ _ ∧ target C.card r=true ∧ _
  obtain ⟨sum,two⟩ := ToroidalProfilePacking.columns A mass paired
  obtain ⟨v,c,cp,opt,cap,at12,at13⟩ := ToroidalSide44Bound.arrange_refined A mass paired
  have inside (w : K→K) (y : K) : row A univ w y ⊆ C := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,⟨_,(mem_filter.mp hi).2⟩⟩
  have rowsum : (∑ y,load A v y)=44 := (row_sum A univ v).trans mass
  obtain ⟨r,order,small,sorted,ex⟩ := ToroidalProfilePacking.summarize (load A v) rowsum
  change cost r=ToroidalSide44Bound.holes A v at ex
  have width : c.length=C.card := by simpa [C] using cp.length_eq
  have final13 (h : 13 ≤ cost r) : c∈peaks ∧ c∉exceptions := by
    have high := at13 (h.trans ex.le)
    refine ⟨high.1,?_⟩
    intro bad
    have closed : exceptions.all (fun q => decide (q∈ToroidalSide44Bound.anchorPeaks ∨ q=[7,7,7,7,8,8]))=true := by decide
    rcases of_decide_eq_true (List.all_eq_true.mp closed c bad) with anchor|seven
    · exact high.2 anchor
    · obtain ⟨w,hw⟩ := ToroidalSide44Anchors.four_sevens_two_eights A C (seven ▸ cp)
      have best := opt w
      omega
  rcases dispatch c r (cp.sum_eq.trans sum) (fun k hk=>two k (cp.mem_iff.mp hk))
      small sorted (ex.le.trans cap) (fun h=>at12 (h.trans ex.le)) final13 with direct | ⟨p,hp,fit⟩ | ⟨o,op,better⟩
  · exact ⟨v,r,order,sorted,width ▸ direct,inside v⟩
  · have same := fit.2.1
    obtain ⟨w,r',ord,pw,accept⟩ := of_plan p hp A v rowsum C (inside v) c cp
      (show p.fits c p.rows by rw [same]; exact fit) (same.symm ▸ order) (same.symm ▸ sorted) (same.symm ▸ ex) opt
    exact ⟨w,r',ord,pw,width ▸ accept,inside w⟩
  · obtain ⟨w,low⟩ := ToroidalSide35Empty.of_support_order A C o
      (fun i hi => mem_filter.mpr ⟨mem_univ _,hi⟩) (op.trans cp)
    change ToroidalSide44Bound.holes A w ≤ bound o at low
    have best := opt w
    omega

end ToroidalSide44Physical

namespace ToroidalSide44Horizontal
open Finset ToroidalSide35Difference ToroidalThreeHorizontal ToroidalSide44Profiles
abbrev K := Fin 44
variable {I : Type*} [DecidableEq I]
def Placed (R : I → Finset K) (s : Finset I) := ∃ h : I → K,
  ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))

theorem difference_cost (A B C : Finset K) (ac : A⊆C) (bc : B⊆C) {w : ℕ} (width : C.card ≤ w) :
    (diff B A).card ≤ bill w A.card B.card := by
  have basic : (diff B A).card ≤ B.card*A.card := by
    simpa only [diff,card_product] using card_image_le (s:=B×ˢA) (f:=fun z => z.1-z.2)
  have lim := (card_le_card (union_subset bc ac)).trans width
  have eq := card_union_add_card_inter B A
  have saving := ToroidalSharedRows.overlap_saving B A
  rw [Nat.mul_comm B.card] at saving basic
  unfold bill
  omega

/-- Forbidden shifts for one extra row after placing an indexed set of rows. -/
def blocked (R : I → Finset K) (h : I → K) (s : Finset I) (X : Finset K) :=
  s.biUnion (fun j => shift (diff (R j) X) (h j))

theorem blocked_bound (R : I → Finset K) (h : I → K) (s : Finset I) (X C : Finset K)
    {w : ℕ} (width : C.card ≤ w) (xc : X⊆C) (inside : ∀ j∈s,R j⊆C) :
    (blocked R h s X).card ≤ ∑ j∈s,bill w X.card (R j).card := by
  apply (card_biUnion_le (s:=s) (t:=fun j => shift (diff (R j) X) (h j))).trans
  apply sum_le_sum
  intro j hj
  simpa only [shift,card_map] using difference_cost X (R j) C xc (inside j hj) width

theorem disjoint_of_free (R : I → Finset K) (h : I → K) (s : Finset I) (X : Finset K)
    (z : K) (free : z∉blocked R h s X) (j : I) (hj : j∈s) : Disjoint (shift X z) (shift (R j) (h j)) := by
  apply disjoint_left.mpr
  intro y ay by'
  obtain ⟨a,ha,ae⟩ := mem_map.mp ay
  obtain ⟨b,hb,be⟩ := mem_map.mp by'
  change a+z=y at ae
  change b+h j=y at be
  apply free
  refine mem_biUnion.mpr ⟨j,hj,mem_map.mpr ⟨b-a,?_,?_⟩⟩
  · exact mem_image.mpr ⟨(b,a),mem_product.mpr ⟨hb,ha⟩,rfl⟩
  · change b-a+h j=z
    calc b-a+h j = b+h j-a := by abel
         _ = z := by rw [be,←ae]; abel

theorem run (R : I → Finset K) (C : Finset K) (w : ℕ) (width : C.card ≤ w)
    (todo prev : List I) (nd : (prev++todo).Nodup)
    (inside : ∀ i∈prev++todo,R i⊆C)
    (budget : shared w (prev.map (fun i => (R i).card)) (todo.map (fun i => (R i).card))=true)
    (initial : Placed R prev.toFinset) : Placed R (prev++todo).toFinset := by
  classical
  induction todo generalizing prev with
  | nil => simpa using initial
  | cons i rest ih =>
    let s := prev.toFinset
    have perm : (prev++i::rest).Perm ((i::prev)++rest) := List.perm_middle
    have next := perm.nodup_iff.mp nd
    have fresh : i∉s := by
      intro hi
      exact (List.nodup_cons.mp next).1 (List.mem_append_left _ (List.mem_toFinset.mp hi))
    have old (j) (hj:j∈s) := inside j (List.mem_append_left _ (List.mem_toFinset.mp hj))
    have xc := inside i (List.mem_append_right _ (List.mem_cons_self ..))
    obtain ⟨h,prevOk⟩ := initial
    obtain ⟨step,tail⟩ := Bool.and_eq_true_iff.mp budget
    have amount := of_decide_eq_true step
    have estimate := blocked_bound R h s (R i) C width xc old
    have nodup := (List.nodup_append.mp nd).1
    rw [List.sum_toFinset _ nodup] at estimate
    simp only [List.map_map,Function.comp_def] at amount
    obtain ⟨z,_,free⟩ := exists_mem_notMem_of_card_lt_card
      (show (blocked R h s (R i)).card < (univ : Finset K).card by
        rw [card_univ,Fintype.card_fin]; exact estimate.trans_lt amount)
    let v := Function.update h i z
    have atOld (j) (hj:j∈s) : v j=h j := Function.update_of_ne (fun (e:j=i) => fresh (e ▸ hj)) _ _
    have atI : v i=z := by simp [v]
    have built : Placed R (i::prev).toFinset := by
      rw [List.toFinset_cons]
      refine ⟨v,fun a ha b hb ne => ?_⟩
      rcases mem_insert.mp ha with id|ao
      · subst a
        have bo := (mem_insert.mp hb).resolve_left ne.symm
        simpa only [atI,atOld _ bo] using disjoint_of_free R h s (R i) z free b bo
      rcases mem_insert.mp hb with id|bo
      · subst b
        simpa only [atOld _ ao,atI] using (disjoint_of_free R h s (R i) z free a ao).symm
      · simpa only [atOld _ ao,atOld _ bo] using prevOk a ao b bo ne
    have result := ih (i::prev) next (fun j hj => inside j (perm.mem_iff.mpr hj)) tail built
    simpa only [List.toFinset_eq_of_perm _ _ perm] using result

theorem from_shared (R : I → Finset K) (C : Finset K) (w : ℕ) (width : C.card ≤ w) (ids : List I)
    (nd : ids.Nodup) (inside : ∀ i∈ids,R i⊆C)
    (budget : shared w [] (ids.map (fun i => (R i).card))=true) : Placed R ids.toFinset := by
  simpa using run R C w width ids [] (by simpa using nd) (by simpa using inside) budget
    ⟨fun _ => 0,by simp⟩

theorem safe_implies_shared (w : ℕ) (prior todo : List ℕ)
    (safe : ToroidalSide44Profiles.safe prior.sum todo=true) : shared w prior todo=true := by
  induction todo generalizing prior with
  | nil => rfl
  | cons k xs ih =>
    obtain ⟨cost,tail⟩ := Bool.and_eq_true_iff.mp safe
    have aux (p : List ℕ) : (p.map (bill w k)).sum ≤ k*p.sum := by
      induction p with
      | nil => simp
      | cons t ts ih =>
        simp only [List.map_cons,List.sum_cons,Nat.mul_add]
        exact Nat.add_le_add (Nat.sub_le _ _) ih
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true ((aux prior).trans_lt (of_decide_eq_true cost)),ih (k::prior) ?_⟩
    simpa only [List.sum_cons,Nat.add_comm k] using tail

end ToroidalSide44Horizontal

namespace ToroidalSide44Horizontal
open Finset ToroidalThreeHorizontal ToroidalSide35Difference ToroidalSide44Profiles
variable {I : Type*} [DecidableEq I]

/-- For any two allowable sets of shifts of size s, a collision budget t is too
small if the subgroup forced by its difference energy cannot exist. -/
def growthTest (s t : ℕ) : Bool :=
  let u := 2*s-t
  decide (t < s) || (decide (0 < s ∧ s<2*u ∧ u+t ≤ 2*s) &&
    (List.range 45).all fun h => decide (¬ (h ∣ 44 ∧ s ≤ h ∧ h*u ≤ s*s)))

private theorem offsets_budget (s t : ℕ) (test : growthTest s t=true)
    (A B P Q : Finset K) (small : (diff B A).card ≤ t) (p : P.card=s) (q : Q.card=s) :
    ∃ u∈P, ∃ v∈Q, Disjoint (shift A u) (shift B v) := by
  let m := s
  have large : t < (diff P Q).card := by
    by_contra! le
    unfold growthTest at test
    rcases Bool.or_eq_true_iff.mp test with trivial|subgroup
    · have lt := of_decide_eq_true trivial
      obtain ⟨v,hv⟩ := card_pos.mp (show 0 < Q.card by omega)
      have sub : P.map (Equiv.subRight v).toEmbedding ⊆ diff P Q := by
        intro y hy
        obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
        exact mem_image.mpr ⟨(x,v),mem_product.mpr ⟨hx,hv⟩,rfl⟩
      have upper := card_le_card sub
      rw [card_map,p] at upper
      omega
    · obtain ⟨ineq,nodiv⟩ := Bool.and_eq_true_iff.mp subgroup
      obtain ⟨pos,maj,lim⟩ := of_decide_eq_true ineq
      obtain ⟨H,_,lo,energy⟩ := difference_subgroup_budget (u:=2*s-t) p q pos maj lim le
      have dvd := H.card_addSubgroup_dvd_card
      rw [Nat.card_eq_fintype_card (α:=K),Fintype.card_fin] at dvd
      have bound := Nat.le_of_dvd (by decide : 0<44) dvd
      exact (of_decide_eq_true (List.all_eq_true.mp nodiv (Nat.card H) (List.mem_range.mpr (by omega)))) ⟨dvd,lo,energy⟩
  obtain ⟨d,hit,miss⟩ := exists_mem_notMem_of_card_lt_card (small.trans_lt large)
  obtain ⟨⟨u,v⟩,pair,eq⟩ := mem_image.mp hit
  change u-v=d at eq
  refine ⟨u,(mem_product.mp pair).1,v,(mem_product.mp pair).2,disjoint_left.mpr ?_⟩
  intro z hz bz
  obtain ⟨x,hx,xe⟩ := mem_map.mp hz
  obtain ⟨y,hy,ye⟩ := mem_map.mp bz
  change x+u=z at xe
  change y+v=z at ye
  apply miss
  refine mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,?_⟩
  change y-x=d
  rw [←eq]
  apply sub_eq_sub_iff_add_eq_add.mpr
  simpa [add_comm] using ye.trans xe.symm

theorem append_budget (a b w z t : ℕ) (test : growthTest z t=true) (R : I → Finset K) (s : Finset I) (i j : I)
    (fi : i∉s) (fj : j∉s) (ne : i≠j) (aa : (R i).card=a) (bb : (R j).card=b) (pairBound : (diff (R j) (R i)).card ≤ t)
    (C : Finset K) (width : C.card ≤ w) (ci : R i⊆C) (cj : R j⊆C) (inside : ∀ x∈s,R x⊆C)
    (roomA : (∑ x∈s,bill w a (R x).card)+z ≤ 44) (roomB : (∑ x∈s,bill w b (R x).card)+z ≤ 44) (initial : Placed R s) :
    Placed R (insert i (insert j s)) := by
  classical
  obtain ⟨h,apart⟩ := initial
  let allow (x : I) := (blocked R h s (R x))ᶜ
  have enough (x k) (card : (R x).card=k) (xc : R x⊆C) (room : (∑ j∈s,bill w k (R j).card)+z ≤ 44) : z ≤ (allow x).card := by
    have le := blocked_bound R h s (R x) C width xc inside
    rw [card] at le
    simp only [allow,card_compl,Fintype.card_fin]
    omega
  obtain ⟨P,pc,p⟩ := exists_subset_card_eq (enough i a aa ci roomA)
  obtain ⟨Q,qc,q⟩ := exists_subset_card_eq (enough j b bb cj roomB)
  obtain ⟨u,hu,v,hv,uv⟩ := offsets_budget z t test (R i) (R j) P Q pairBound p q
  let g (x : I) := if x=i then u else if x=j then v else h x
  have ai : g i=u := by simp [g]
  have aj : g j=v := by simp [g,ne.symm]
  have old (x) (hx:x∈s) : g x=h x := by
    have ni : x≠i := fun e => fi (e ▸ hx)
    have nj : x≠j := fun e => fj (e ▸ hx)
    simp [g,ni,nj]
  refine ⟨g,?_⟩
  intro x hx y hy xy
  simp only [mem_insert] at hx hy
  rcases hx with rfl|rfl|hx <;> rcases hy with rfl|rfl|hy
  · exact (xy rfl).elim
  · simpa only [ai,aj] using uv
  · rw [ai,old _ hy]; exact disjoint_of_free R h s _ u (mem_compl.mp (pc hu)) y hy
  · simpa only [ai,aj] using uv.symm
  · exact (xy rfl).elim
  · rw [aj,old _ hy]; exact disjoint_of_free R h s _ v (mem_compl.mp (qc hv)) y hy
  · rw [ai,old _ hx]; exact (disjoint_of_free R h s _ u (mem_compl.mp (pc hu)) x hx).symm
  · rw [aj,old _ hx]; exact (disjoint_of_free R h s _ v (mem_compl.mp (qc hv)) x hx).symm
  · rw [old _ hx,old _ hy]; exact apart x hx y hy xy

theorem tail_budget (R : I → Finset K) (C : Finset K) (ids : List I) (nd : ids.Nodup)
    (inside : ∀i∈ids, R i⊆C) (a b z : ℕ) (test : growthTest z (bill C.card a b)=true) (preSizes : List ℕ)
    (eq : ids.map (fun i => (R i).card)=preSizes++[a,b])
    (good : shared C.card [] preSizes=true) (roomA : (preSizes.map (bill C.card a)).sum+z ≤ 44) (roomB : (preSizes.map (bill C.card b)).sum+z ≤ 44) :
    Placed R ids.toFinset := by
  classical
  obtain ⟨pre,tail,rfl,sizes,rest⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨i,tail,rfl,ci,rest⟩ := List.map_eq_cons_iff.mp rest
  obtain ⟨j,tail,rfl,cj,rest⟩ := List.map_eq_cons_iff.mp rest
  have nil := List.map_eq_nil_iff.mp rest
  subst tail
  obtain ⟨ndPre,ndLast,dis⟩ := List.nodup_append.mp nd
  have placed := from_shared R C C.card le_rfl pre ndPre (fun x hx => inside x (List.mem_append_left _ hx))
    (sizes ▸ good)
  have fi : i∉pre.toFinset := fun h => dis i (List.mem_toFinset.mp h) i (by simp) rfl
  have fj : j∉pre.toFinset := fun h => dis j (List.mem_toFinset.mp h) j (by simp) rfl
  have ne : i≠j := by simpa using ndLast
  have sum_bound (k : ℕ) (enough : (preSizes.map (bill C.card k)).sum+z ≤ 44) :
      (∑ x∈pre.toFinset,bill C.card k (R x).card)+z ≤ 44 := by
    rw [←sizes,List.map_map] at enough
    simpa only [List.sum_toFinset _ ndPre,Function.comp_def] using enough
  have result := append_budget a b C.card z (bill C.card a b) test R pre.toFinset i j fi fj ne ci cj (by
    simpa only [ci,cj] using difference_cost (R i) (R j) C (inside i (by simp)) (inside j (by simp)) le_rfl) C le_rfl
    (inside i (by simp)) (inside j (by simp)) (fun x hx => inside x (List.mem_append_left _ (List.mem_toFinset.mp hx)))
    (sum_bound a roomA) (sum_bound b roomB) placed
  have same : (pre++[i,j]).toFinset=insert i (insert j pre.toFinset) := by ext; simp
  rwa [same]
end ToroidalSide44Horizontal

namespace ToroidalSide44Parity
open Finset ToroidalThreeHorizontal ToroidalSide35Difference
abbrev K := Fin 44

def parity (x : K) : Fin 2 := ⟨x.val%2,Nat.mod_lt _ (by decide)⟩
def part (F : Finset K) (r : Fin 2) := F.filter (fun x => parity x=r)
def even (F : Finset K) := (part F 0).card
def odd (F : Finset K) := (part F 1).card
def mono (n : ℕ) : Bool := n==0 || n==3

private theorem padd : ∀x y : K, parity (x+y)=parity x+parity y := by decide +kernel
private theorem psub : ∀x y : K, parity (x-y)=parity x-parity y := by decide +kernel
private theorem all_even : even univ=22 := by decide +kernel

private theorem sizes (F : Finset K) : even F+odd F=F.card := by
  have other : part F 1=F.filter (fun x => ¬parity x=0) := by
    ext x
    simp only [part,mem_filter,and_congr_right_iff]
    intro _
    generalize parity x=j; fin_cases j <;> decide
  change (part F 0).card+(part F 1).card=F.card
  rw [other]; exact card_filter_add_card_filter_not _

private theorem after_shift (F : Finset K) (u : K) (r : Fin 2) :
    part (shift F u) r=shift (part F (r-parity u)) u := by
  ext x
  constructor
  · intro hx
    obtain ⟨mf,rx⟩ := mem_filter.mp hx
    obtain ⟨z,mz,ze⟩ := mem_map.mp mf
    change z+u=x at ze
    rw [←ze,padd] at rx
    exact mem_map.mpr ⟨z,mem_filter.mpr ⟨mz,eq_sub_of_add_eq rx⟩,ze⟩
  · intro hx
    obtain ⟨z,hz,ze⟩ := mem_map.mp hx
    obtain ⟨mz,rz⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_map.mpr ⟨z,mz,ze⟩,?_⟩
    change z+u=x at ze
    rw [←ze,padd,rz,sub_add_cancel]

private theorem even_shift (F : Finset K) (u : K) (h : parity u=0) : even (shift F u)=even F := by
  change (part _ _).card=_; rw [after_shift,h,sub_zero]; exact card_map _

private theorem flip (F : Finset K) : even (shift F 1)=odd F := by
  change (part _ _).card=_; rw [after_shift]; exact card_map _

private theorem twice (A : Finset K) (v u : K) : shift (shift A v) u=shift A (v+u) := by
  ext z
  simp only [shift,mem_map,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y,⟨a,ha,rfl⟩,rfl⟩; exact ⟨a,ha,(add_assoc ..).symm⟩
  · rintro ⟨a,ha,rfl⟩; exact ⟨a+v,⟨a,ha,rfl⟩,add_assoc ..⟩

private theorem zero_shift (A : Finset K) : shift A 0=A := by
  ext z
  constructor
  · intro hz; obtain ⟨x,hx,eq⟩ := mem_map.mp hz; change x+0=z at eq; simpa only [←eq,add_zero] using hx
  · intro hz; exact mem_map.mpr ⟨z,hz,by change z+0=z; simp⟩

private theorem maxdiff (A B : Finset K) : (diff A B).card ≤ A.card*B.card := by
  simpa only [diff,card_product] using card_image_le (s:=A×ˢB) (f:=fun p=>p.1-p.2)

/-- For an even shift of A into F, only even-even and odd-odd source pairs can collide. -/
private theorem even_free (F A : Finset K) (room : even F*even A+odd F*odd A<22) :
    ∃u : K, parity u=0 ∧ Disjoint F (shift A u) := by
  let bad := diff (part F 0) (part A 0)∪diff (part F 1) (part A 1)
  have cap : bad.card < (part univ 0).card := by
    change bad.card < even univ; rw [all_even]
    exact ((card_union_le _ _).trans (Nat.add_le_add (maxdiff _ _) (maxdiff _ _))).trans_lt room
  obtain ⟨u,hu,ok⟩ := exists_mem_notMem_of_card_lt_card cap
  have up := (mem_filter.mp hu).2
  refine ⟨u,up,disjoint_left.mpr ?_⟩
  intro y hy hb
  obtain ⟨x,hx,eq⟩ := mem_map.mp hb
  change x+u=y at eq
  have same : parity x=parity y := by rw [←eq,padd,up,add_zero]
  have make (r : Fin 2) (rp : parity y=r) : u∈diff (part F r) (part A r) := by
    refine mem_image.mpr ⟨(y,x),mem_product.mpr ⟨mem_filter.mpr ⟨hy,rp⟩,mem_filter.mpr ⟨hx,same.trans rp⟩⟩,?_⟩
    change y-x=u; rw [←eq]; abel
  apply ok
  have split : parity y=0 ∨ parity y=1 := by generalize parity y=t; fin_cases t <;> decide
  rcases split with h|h
  · exact mem_union_left _ (make 0 h)
  · exact mem_union_right _ (make 1 h)

/-- Place one row with the requested number of marks in even columns. -/
theorem put (F A : Finset K) (n : ℕ) (size : A.card=3) (limit : n ≤ 3)
    (kind : mono (even A)=mono n) (room : n*even F+(3-n)*odd F<22) :
    ∃u : K, Disjoint F (shift A u) ∧ even (shift A u)=n ∧ odd (shift A u)=3-n := by
  have sum := sizes A
  have choose : even A=n ∨ odd A=n := by
    have small : even A ≤ 3 := by omega
    interval_cases n <;> interval_cases h : even A <;> simp [mono] at kind <;> omega
  have orientation : ∃v : K, even (shift A v)=n := by
    rcases choose with e|e
    · exact ⟨0,by rw [zero_shift,e]⟩
    · exact ⟨1,(flip A).trans e⟩
  obtain ⟨v,ev⟩ := orientation
  have total := sizes (shift A v)
  have cc : (shift A v).card=3 := (card_map _).trans size
  have od : odd (shift A v)=3-n := by omega
  obtain ⟨u,eu,free⟩ := even_free F (shift A v) (by rw [ev,od]; simpa [Nat.mul_comm] using room)
  have es := (even_shift (shift A v) u eu).trans ev
  rw [twice] at free es
  have both := sizes (shift A (v+u))
  have actual : (shift A (v+u)).card=3 := (card_map _).trans size
  exact ⟨v+u,free,es,by omega⟩

theorem add_parts (F A : Finset K) (free : Disjoint F A) (r : Fin 2) :
    (part (F∪A) r).card=(part F r).card+(part A r).card := by
  have eq : part (F∪A) r=part F r∪part A r := by ext; simp [part]; tauto
  rw [eq]; exact card_union_of_disjoint (free.mono (filter_subset _ _) (filter_subset _ _))

end ToroidalSide44Parity

namespace ToroidalSide44Parity
open Finset ToroidalThreeHorizontal
variable {I : Type*} [DecidableEq I]

def plan : Fin 7→List ℕ := fun m => match m.val with
  | 0 => [1,1,1,1,1,2]
  | 1 => [0,1,1,1,2,2]
  | 2 => [0,0,1,1,2,2]
  | 3 => [0,0,0,1,2,2]
  | 4 => [0,0,0,3,2,2]
  | 5 => [0,0,0,3,2,3]
  | _ => [0,0,0,3,3,3]

def valid (e o : ℕ) : List ℕ → Bool
  | [] => true
  | a::rest => decide (a ≤ 3 ∧ a*e+(3-a)*o<22) && valid (e+a) (o+(3-a)) rest

private theorem verified : ∀m : Fin 7, valid 0 0 (plan m)=true ∧ ∀t : Bool,
    ((plan m).filter (fun a => mono a==t)).length=(if t then m.val else 6-m.val) := by decide +kernel

/-- Carry out a sequence of requested even-row counts while avoiding F. -/
theorem place_plan (R : I→Finset K) (s : Finset I) (three : ∀i∈s,(R i).card=3)
    (F : Finset K) (steps : List ℕ) (ok : valid (even F) (odd F) steps=true)
    (counts : ∀t : Bool, (s.filter (fun i => mono (even (R i))=t)).card=(steps.filter (fun a => mono a==t)).length) :
    ∃h : I→K, (∀i∈s,Disjoint F (shift (R i) (h i))) ∧
      ∀i∈s,∀j∈s,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  induction steps generalizing F s with
  | nil =>
    have empty : s=∅ := eq_empty_iff_forall_notMem.mpr (fun i hi => by
      have pos : 0<(s.filter (fun j => mono (even (R j))=mono (even (R i)))).card := card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
      have eq := counts (mono (even (R i)))
      simp only [List.filter_nil,List.length_nil] at eq
      exact (by omega : False))
    exact ⟨fun _ => 0,by simp [empty],by simp [empty]⟩
  | cons a steps ih =>
    obtain ⟨bound,next⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨lim,room⟩ := of_decide_eq_true bound
    have n := counts (mono a)
    simp at n
    obtain ⟨i,mem⟩ := card_pos.mp (by omega : 0<(s.filter (fun i => mono (even (R i))=mono a)).card)
    obtain ⟨hi,kind⟩ := mem_filter.mp mem
    obtain ⟨u,fit,ue,uo⟩ := put F (R i) a (three i hi) lim kind room
    let W := shift (R i) u
    have e : even (F∪W)=even F+a := (add_parts F W fit 0).trans (congrArg (fun n => even F+n) ue)
    have o : odd (F∪W)=odd F+(3-a) := (add_parts F W fit 1).trans (congrArg (fun n => odd F+n) uo)
    have rest (t : Bool) : ((s.erase i).filter (fun j => mono (even (R j))=t)).card=(steps.filter (fun b => mono b==t)).length := by
      let bin := s.filter (fun j => mono (even (R j))=t)
      have eq : (s.erase i).filter (fun j => mono (even (R j))=t)=bin.erase i := by ext; simp [bin]; tauto
      rw [eq]
      have all := counts t
      by_cases same : mono a=t
      · have has : i∈bin := mem_filter.mpr ⟨hi,kind.trans same⟩
        rw [card_erase_of_mem has]; simp [same] at all; change bin.card=_ at all; omega
      · have absent : i∉bin := fun h => same (kind.symm.trans (mem_filter.mp h).2)
        rw [erase_eq_of_notMem absent]; simpa [bin,same] using all
    obtain ⟨h,clear,apart⟩ := ih (s.erase i) (fun j hj => three j (mem_of_mem_erase hj)) (F∪W) (by simpa [e,o] using next) rest
    let v := Function.update h i u
    have old (j) (hj:j≠i) : v j=h j := Function.update_of_ne hj _ _
    have atI : v i=u := by simp [v]
    refine ⟨v,?_,?_⟩
    · intro j hj
      by_cases same : j=i
      · subst j; simpa only [atI] using fit
      · rw [old _ same]; exact (disjoint_union_left.mp (clear j (mem_erase.mpr ⟨same,hj⟩))).1
    · intro j hj l hl ne
      by_cases same : j=i
      · subst j; rw [atI,old _ ne.symm]; exact (disjoint_union_left.mp (clear l (mem_erase.mpr ⟨ne.symm,hl⟩))).2
      by_cases eq : l=i
      · subst l; rw [atI,old _ ne]; exact (disjoint_union_left.mp (clear j (mem_erase.mpr ⟨ne,hj⟩))).2.symm
      rw [old _ same,old _ eq]; exact apart j (mem_erase.mpr ⟨same,hj⟩) l (mem_erase.mpr ⟨eq,hl⟩) ne

/-- Every six triple rows pack on side 44, at arbitrary column positions. -/
theorem of_six (R : I→Finset K) (s : Finset I) (count : s.card=6) (three : ∀i∈s,(R i).card=3) :
    ∃h : I→K, ∀i∈s,∀j∈s,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  let m0 := (s.filter (fun i => mono (even (R i))=true)).card
  have cap := card_filter_le s (fun i => mono (even (R i))=true)
  let m : Fin 7 := ⟨m0,by change (s.filter _).card<7; omega⟩
  have shape := verified m
  have counts (t : Bool) : (s.filter (fun i => mono (even (R i))=t)).card=((plan m).filter (fun a => mono a==t)).length := by
    rw [shape.2 t]
    cases t with
    | true => rfl
    | false =>
      have split := card_filter_add_card_filter_not (s:=s) (fun i => mono (even (R i))=true)
      have eq : s.filter (fun i => ¬mono (even (R i))=true)=s.filter (fun i => mono (even (R i))=false) := by ext; simp
      rw [eq,count] at split
      change (s.filter (fun i => mono (even (R i))=false)).card=6-(s.filter (fun i => mono (even (R i))=true)).card
      omega
  obtain ⟨h,_,apart⟩ := place_plan R s three ∅ (plan m) (by simpa [even,odd,part] using shape.1) counts
  exact ⟨h,apart⟩

theorem triples (R : Fin 6→Finset K) (three : ∀i,(R i).card=3) :
    ∃h : Fin 6→K, ∀i j,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  obtain ⟨h,apart⟩ := of_six R univ (by simp) (fun i _ => three i)
  exact ⟨h,fun i j => apart i (mem_univ _) j (mem_univ _)⟩

end ToroidalSide44Parity

namespace ToroidalSide44Pairs
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal ToroidalSide35Difference Fin.NatCast
abbrev K := Fin 44

def res (a : K) : Fin 4 := ⟨a.val%4,Nat.mod_lt _ (by decide)⟩
def high (d : K) := ∃ k : K, k*d=4
def hits (F : Finset K) (a : Fin 4) := ∃x∈F, res x=a

private theorem res_add : ∀ a b : K, res (a+b)=res a+res b := by decide +kernel
private theorem res_sub : ∀ a b : K, res (a-b)=res a-res b := by decide +kernel
private theorem same_res : ∀ x y : K, res x=res y → ∃ k : K, y=x+k*4 := by decide +kernel
private theorem class_card : ∀ a : Fin 4, (univ.filter (fun x : K => res x=a)).card=11 := by decide +kernel

theorem any_shift44 (F A : Finset K) (bound : (diff F A).card<44) : ∃u, Disjoint F (shift A u) :=
  any_shift F A (by simpa using bound)

private theorem walk {S : Finset K} {d : K} (stable : ∀ x∈S, x+d∈S) {x : K} (hx : x∈S) (k : K) :
    x+k*d∈S := by
  have go (t : ℕ) : x+(t:K)*d∈S := by
    induction t with
    | zero => simpa using hx
    | succ t ih => simpa only [Nat.cast_succ,add_mul,one_mul,←add_assoc] using stable _ ih
  simpa only [Fin.cast_val_eq_self] using go k.val

private theorem link_of_boundary {F A : Finset K} {d : K}
    (boundary : ∃ x∈diff F A, x+d∉diff F A) :
    ∃ u, Disjoint F (shift A u) ∧ ∃ x∈F, x+d∈shift A u := by
  obtain ⟨z,hz,free⟩ := boundary
  obtain ⟨x,hx,a,ha,eq⟩ := member.mp hz
  refine ⟨z+d,avoid free,x,hx,mem_map.mpr ⟨a,ha,?_⟩⟩
  change a+(z+d)=x+d
  rw [←eq]; abel

/-- An occupied set touching every residue class mod four can acquire another
pair touching it at distance d whenever d generates the subgroup of multiples
of four (possibly together with other points). -/
theorem link_into (F A : Finset K) (ha : A.card=2) (room : F.card ≤ 21) (all : ∀ a, hits F a)
    (d : K) (hd : high d) : ∃ u, Disjoint F (shift A u) ∧ ∃ x∈F, x+d∈shift A u := by
  apply link_of_boundary
  by_contra! stable
  obtain ⟨step,eq⟩ := hd
  obtain ⟨a,ma⟩ := card_pos.mp (show 0 < A.card by omega)
  have every (y : K) : y∈diff F A := by
    obtain ⟨v,mv,ry⟩ := all (res (y+a))
    have vv : res (v-a)=res y := by rw [res_sub,ry,res_add]; abel
    obtain ⟨k,hy⟩ := same_res (v-a) y vv
    have mem := walk stable (member.mpr ⟨v,mv,a,ma,rfl⟩) (k*step)
    rw [mul_assoc,eq,←hy] at mem
    exact mem
  have bound := card_le_card (show (univ : Finset K)⊆diff F A from fun y _ => every y)
  have small := diff_le F A
  rw [ha] at small
  simp only [card_univ,Fintype.card_fin] at bound
  omega

/-- Add a pair while filling a requested residue class modulo four. -/
theorem hit_class (F A : Finset K) (ha : A.card=2) (room : F.card ≤ 8) (r : Fin 4) :
    ∃ u, Disjoint F (shift A u) ∧ hits (F∪shift A u) r := by
  classical
  by_cases met : hits F r
  · obtain ⟨u,hu⟩ := any_shift44 F A (by have := diff_le F A; rw [ha] at this; omega)
    obtain ⟨x,hx,hr⟩ := met
    exact ⟨u,hu,x,mem_union_left _ hx,hr⟩
  · obtain ⟨a,b,ne,shape⟩ := card_eq_two.mp ha
    let bucket := univ.filter (fun x : K => res x=r)
    let bad := F.map (Equiv.addRight (a-b)).toEmbedding
    have less : bad.card < bucket.card := by simp only [bad,bucket,card_map,class_card]; omega
    obtain ⟨x,hx,clear⟩ := exists_mem_notMem_of_card_lt_card less
    have rx := (mem_filter.mp hx).2
    have left : x∉F := fun h => met ⟨x,h,rx⟩
    have right : b+(x-a)∉F := by
      intro h
      exact clear (mem_map.mpr ⟨_,h,by change b+(x-a)+(a-b)=x; abel⟩)
    have aa : a+(x-a)=x := by abel
    have packed : Disjoint F (shift A (x-a)) := by
      apply disjoint_left.mpr
      intro y hy placed
      obtain ⟨v,mv,e⟩ := mem_map.mp placed
      change v+(x-a)=y at e
      rw [shape] at mv
      rcases mem_insert.mp mv with vA|vB
      · subst v; exact left ((aa.symm.trans e) ▸ hy)
      · obtain rfl := mem_singleton.mp vB; exact right (e ▸ hy)
    refine ⟨x-a,packed,x,mem_union_right _ (mem_map.mpr ⟨a,by simp [shape],aa⟩),rx⟩

/-- Count the forbidden shifts saved by an actual link across two disjoint pieces. -/
theorem save_one (F T C : Finset K) (a b d : K) (ha : a∈C) (hb : b∈C) (distance : b-a=d)
    (edge : ∃ x∈F, x+d∈T) : (diff (F∪T) C).card + 1 ≤ (diff F C).card+(diff T C).card := by
  classical
  have eq := diff_union F T C
  obtain ⟨x,hx,xd⟩ := edge
  have meet : x-a∈(diff F C)∩(diff T C) := mem_inter.mpr
    ⟨member.mpr ⟨x,hx,a,ha,rfl⟩,member.mpr ⟨x+d,xd,b,hb,by rw [←distance]; abel⟩⟩
  have pos := card_pos.mpr ⟨_,meet⟩
  have sum := card_inter_add_card_union (diff F C) (diff T C)
  rw [eq]; omega

end ToroidalSide44Pairs

namespace ToroidalSide44Pairs
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal ToroidalSide35Difference
variable {I : Type*} [DecidableEq I] {R : I → Finset K}

/-- Incrementally cover residues 1,2,3. Each of the three required moves fits
beside the currently used cells, even when it has to enter a specified residue. -/
theorem fill_three (p : Pack R) (pool : Finset I) (sub : p.rows⊆pool)
    (pairs : ∀ i∈pool, i∉p.rows → (R i).card=2) (room : p.rows.card+3 ≤ pool.card)
    (small : p.occupied.card ≤ 4) (zero : hits p.occupied 0) :
    ∃ q : Pack R, p.rows⊆q.rows ∧ q.rows⊆pool ∧ q.rows.card=p.rows.card+3 ∧
      p.occupied⊆q.occupied ∧ q.occupied.card=p.occupied.card+6 ∧ ∀ r, hits q.occupied r := by
  classical
  have go (l : ℕ) (hl : l ≤ 3) : ∃ q : Pack R,
      p.rows⊆q.rows ∧ q.rows⊆pool ∧ q.rows.card=p.rows.card+l ∧ p.occupied⊆q.occupied ∧
      q.occupied.card=p.occupied.card+2*l ∧ ∀ r : Fin 4, r.val ≤ l → hits q.occupied r := by
    induction l with
    | zero =>
      refine ⟨p,Subset.rfl,sub,by simp,Subset.rfl,by simp,?_⟩
      intro r hr
      have e : r=0 := Fin.ext (by simpa using hr)
      exact e ▸ zero
    | succ l ih =>
      obtain ⟨q,old,lim,count,used,mass,covered⟩ := ih (by omega)
      obtain ⟨i,hi,fresh⟩ := exists_mem_notMem_of_card_lt_card (by omega : q.rows.card < pool.card)
      have size := pairs i hi (fun h => fresh (old h))
      let r : Fin 4 := ⟨l+1,by omega⟩
      obtain ⟨u,free,hit⟩ := hit_class q.occupied (R i) size (by omega) r
      let after := q.put i fresh u free
      have more : q.rows⊆after.rows := subset_insert _ _
      have ext : q.occupied⊆after.occupied := subset_union_left
      refine ⟨after,old.trans more,insert_subset hi lim,?_,used.trans ext,?_,?_⟩
      · change (insert i q.rows).card=_
        rw [card_insert_of_notMem fresh]; omega
      · change (q.occupied∪shift (R i) u).card=_
        rw [card_union_of_disjoint free]; simp only [shift,card_map,size]; omega
      · intro v hv
        by_cases eq : v=r
        · exact eq ▸ hit
        · have skip : v.val≠l+1 := fun h => eq (Fin.ext h)
          obtain ⟨y,hy,rr⟩ := covered v (by omega)
          exact ⟨y,ext hy,rr⟩
  obtain ⟨q,old,lim,num,used,mass,covered⟩ := go 3 (by decide)
  exact ⟨q,old,lim,num,used,mass,fun r => covered r (by have := r.isLt; omega)⟩

/-- Add L further pairs, saving a forbidden shift of C at each placement. -/
theorem grow (p : Pack R) (pool : Finset I) (sub : p.rows⊆pool)
    (pairs : ∀ i∈pool, i∉p.rows → (R i).card=2) (L : ℕ) (room : p.rows.card+L ≤ pool.card)
    (small : p.occupied.card+2*L ≤ 23) (all : ∀ r, hits p.occupied r)
    (C : Finset K) (cc : C.card=2) (a b d : K) (ha : a∈C) (hb : b∈C) (dist : b-a=d) (large : high d) :
    ∃ q : Pack R, p.rows⊆q.rows ∧ q.rows⊆pool ∧ q.rows.card=p.rows.card+L ∧ p.occupied⊆q.occupied ∧
      q.occupied.card=p.occupied.card+2*L ∧ (diff q.occupied C).card≤(diff p.occupied C).card+3*L := by
  classical
  induction L with
  | zero => exact ⟨p,Subset.rfl,sub,by simp,Subset.rfl,by simp,by simp⟩
  | succ L ih =>
    obtain ⟨q,old,lim,count,used,mass,bound⟩ := ih (by omega) (by omega)
    obtain ⟨i,hi,fresh⟩ := exists_mem_notMem_of_card_lt_card (by omega : q.rows.card < pool.card)
    have size := pairs i hi (fun h => fresh (old h))
    have cover (r) : hits q.occupied r := by obtain ⟨x,hx,hr⟩ := all r; exact ⟨x,used hx,hr⟩
    obtain ⟨u,free,edge⟩ := link_into q.occupied (R i) size (by omega) cover d large
    let after := q.put i fresh u free
    have extend : q.occupied⊆after.occupied := subset_union_left
    refine ⟨after,old.trans (subset_insert _ _),insert_subset hi lim,?_,used.trans extend,?_,?_⟩
    · change (insert i q.rows).card=_
      rw [card_insert_of_notMem fresh]; omega
    · change (q.occupied∪shift (R i) u).card=_
      rw [card_union_of_disjoint free]; simp only [shift,card_map,size]; omega
    · have eq := save_one q.occupied (shift (R i) u) C a b d ha hb dist edge
      have delta := diff_le (shift (R i) u) C
      have delta2 : (diff (shift (R i) u) C).card ≤ 4 := delta.trans_eq (by simp [shift,size,cc])
      change (diff (q.occupied∪shift (R i) u) C).card ≤ _
      omega

def first (R : I → Finset K) (i : I) (a : K) : Pack R :=
  (Pack.empty R).put i (by simp [Pack.empty]) (-a) (by simp [Pack.empty])

private theorem first_hits (i : I) (a : K) (ha : a∈R i) : hits (first R i a).occupied 0 := by
  refine ⟨0,?_,rfl⟩
  change 0∈∅∪shift (R i) (-a)
  exact mem_union_right _ (mem_map.mpr ⟨a,ha,by change a+ -a=0; simp⟩)

private theorem first_card (i : I) (a : K) : (first R i a).occupied.card=(R i).card := by
  simp [first,Pack.put,Pack.empty,shift]

private theorem exists_out (p : Pack R) (pool : Finset I) (sz : p.rows.card < pool.card) :
    ∃ i∈pool, i∉p.rows := exists_mem_notMem_of_card_lt_card sz

private theorem close_pack (p : Pack R) (s : Finset I) (sub : p.rows⊆s) (eq : s.card ≤ p.rows.card) :
    ∃ h : I → K, ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  have all := eq_of_subset_of_card_le sub eq
  exact ⟨p.move,all ▸ p.apart⟩

/-- Thirteen pairs pack when two distinct rows have differences generating four
and having at least five different multiples, respectively. -/
theorem pairs_high (R : I → Finset K) (s : Finset I) (c d : I) (hc : c∈s) (hd : d∈s) (cd : c≠d)
    (ct : s.card=13) (pairs : ∀i∈s, (R i).card=2)
    (a b e f : K) (ha : a∈R c) (hb : b∈R c) (he : e∈R d) (hf : f∈R d) (ef : e≠f)
    (large : high (b-a)) (largeD : five (f-e)) :
    ∃ h : I → K, ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  let pool := (s.erase c).erase d
  have ds : d∈s.erase c := mem_erase.mpr ⟨cd.symm,hd⟩
  have pc : pool.card=11 := by simp [pool,ds,ct,hc]
  have in_s : pool⊆s := (erase_subset _ _).trans (erase_subset _ _)
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < pool.card)
  obtain ⟨v,hv⟩ := card_pos.mp (by rw [pairs i (in_s hi)]; decide : 0<(R i).card)
  let p := first R i v
  have pr : p.rows={i} := rfl
  have pm : p.occupied.card=2 := (first_card _ _).trans (pairs i (in_s hi))
  have one : p.rows.card=1 := by simp [pr]
  obtain ⟨j,hj,fresh⟩ := exists_out p pool (by omega)
  obtain ⟨u,free,x,hx,xf⟩ := link_two p.occupied (R j) pm (pairs j (in_s hj)) (f-e) largeD
  let q := p.put j fresh u free
  have ij : p.rows⊆pool := by simpa [pr] using hi
  have sub : q.rows⊆pool := insert_subset hj ij
  have num : q.rows.card=2 := by change (insert j p.rows).card=_; rw [card_insert_of_notMem fresh,one]
  have mass : q.occupied.card=4 := by change (p.occupied∪shift (R j) u).card=_; rw [card_union_of_disjoint free,pm]; simp [shift,pairs j (in_s hj)]
  obtain ⟨z,hz,rz⟩ := first_hits i v hv
  have zero : hits q.occupied 0 := ⟨z,mem_union_left _ hz,rz⟩
  have pair (k) (hk:k∈pool) := pairs k (in_s hk)
  obtain ⟨w,_,ws,wn,wold,wm,full⟩ := fill_three q pool sub (fun k h _ => pair k h) (by omega) (by omega) zero
  obtain ⟨y,_,ys,yn,yold,ym,bound⟩ := grow w pool ws (fun k h _ => pair k h) 6 (by omega) (by omega) full (R c) (pairs c hc) a b (b-a) ha hb rfl large
  have link : linked y.occupied (f-e) := ⟨x,yold (wold (mem_union_left _ hx)),yold (wold (mem_union_right _ xf))⟩
  have available := already_linked y.occupied (R d) e f (f-e) he hf ef rfl link
  rw [pairs d hd] at available
  obtain ⟨uD,okD⟩ := any_shift44 y.occupied (R d) (by omega)
  have newD : d∉y.rows := fun h => (mem_erase.mp (ys h)).1 rfl
  let before := y.put d newD uD okD
  have prior := diff_le w.occupied (R c)
  rw [pairs c hc] at prior
  have delta : (diff (shift (R d) uD) (R c)).card ≤ 4 := (diff_le _ _).trans_eq (by simp [shift,pairs _ hc,pairs _ hd])
  have lastBound := add_forbidden y.occupied (shift (R d) uD) (R c)
  obtain ⟨uC,okC⟩ := any_shift44 before.occupied (R c) (by change (diff (y.occupied∪shift (R d) uD) (R c)).card<44; omega)
  have bs : before.rows⊆s.erase c := insert_subset ds (ys.trans (erase_subset _ _))
  have newC : c∉before.rows := fun h => (mem_erase.mp (bs h)).1 rfl
  let last := before.put c newC uC okC
  apply close_pack last s (insert_subset hc (bs.trans (erase_subset _ _)))
  change s.card ≤ (insert c before.rows).card
  rw [card_insert_of_notMem newC]
  change s.card ≤ (insert d y.rows).card+1
  rw [card_insert_of_notMem newD]; omega

end ToroidalSide44Pairs

namespace ToroidalSide44Pairs
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal Fin.NatCast
variable {I : Type*} [DecidableEq I]

private theorem orient : ∀ x y : K, x≠y → (y-x).val ≤ 22 ∨ (x-y).val ≤ 22 := by decide +kernel

theorem normalize_one (A : Finset K) (pair : A.card=2) : ∃ d v : K, d≠0 ∧ d.val ≤ 22 ∧ shift A v={0,d} := by
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp pair
  rcases orient x y ne with up|down
  · exact ⟨y-x,-x,sub_ne_zero.mpr ne.symm,up,by simp [eq,shift,sub_eq_add_neg]⟩
  · exact ⟨x-y,-y,sub_ne_zero.mpr ne,down,by simp [eq,shift,sub_eq_add_neg,pair_comm]⟩

theorem normalize (R : I → Finset K) (s : Finset I) (pair : ∀i∈s, (R i).card=2) :
    ∃ d v : I → K, (∀i∈s, d i≠0 ∧ (d i).val ≤ 22 ∧ shift (R i) (v i)={0,d i}) ∧ ∀i∉s, v i=0 := by
  classical
  have each (i : I) : ∃ d v : K, (i∈s → d≠0 ∧ d.val ≤ 22 ∧ shift (R i) v={0,d}) ∧ (i∉s → v=0) := by
    by_cases hi : i∈s
    · obtain ⟨d,v,ok⟩ := normalize_one _ (pair i hi)
      exact ⟨d,v,fun _ => ok,fun e => (e hi).elim⟩
    · exact ⟨0,0,fun h => (hi h).elim,fun _ => rfl⟩
  choose d v valid using each
  exact ⟨d,v,fun i h => (valid i).1 h,fun i h => (valid i).2 h⟩

private theorem classification : ∀ d : K, d≠0 → d.val ≤ 22 → (high d ∧ five d) ∨ d=11 ∨ d=22 := by
  unfold high five
  decide +kernel

/-- Thirteen arbitrary two-point rows on the cyclic 44-board have disjoint translates. -/
theorem of_pairs (R : K→Finset K) (s : Finset K) (cs : s.card=13) (pairs : ∀i∈s, (R i).card=2) : joint R s := by
  classical
  obtain ⟨d,v,normal,_⟩ := normalize R s pairs
  let N i := shift (R i) (v i)
  apply restore R s v
  change joint N s
  have norm (i) (hi:i∈s) : N i={0,d i} := (normal i hi).2.2
  have pairN (i) (hi:i∈s) : (N i).card=2 := by simp [N,shift,pairs i hi]
  by_cases freq : ∃x : K, 4≤(s.filter (fun i => d i=x)).card
  · obtain ⟨x,many⟩ := freq
    let old := s.filter (fun i => d i=x)
    obtain ⟨h,_,ok⟩ := repeated N s x old (filter_subset _ _) (fun i hi => (norm i (mem_filter.mp hi).1).trans (by rw [(mem_filter.mp hi).2])) pairN ∅
      (by simp [cs]) (by simp only [card_empty,Fintype.card_fin,cs]; change 4 ≤ old.card at many; omega)
    exact ⟨h,ok⟩
  push Not at freq
  have good (T : Finset K) (sub : T⊆s) (many : 6 < T.card) : ∃i∈T, high (d i) ∧ five (d i) := by
    by_contra! no
    have cover : T ⊆ (s.filter (fun i => d i=11))∪(s.filter (fun i => d i=22)) := by
      intro i hi
      have orig := sub hi
      rcases classification (d i) (normal i orig).1 (normal i orig).2.1 with both|a|b
      · exact (no i hi both.1 both.2).elim
      · exact mem_union_left _ (mem_filter.mpr ⟨orig,a⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨orig,b⟩)
    have cut := (card_le_card cover).trans (card_union_le _ _)
    have x := freq 11; have y := freq 22; omega
  obtain ⟨c,hc,cLarge,_⟩ := good s Subset.rfl (by omega)
  obtain ⟨j,hj,_,jLarge⟩ := good (s.erase c) (erase_subset _ _) (by rw [card_erase_of_mem hc,cs]; decide)
  have hs := mem_of_mem_erase hj
  exact pairs_high N s c j hc hs (mem_erase.mp hj).1.symm cs pairN 0 (d c) 0 (d j)
    (by simp [norm c hc]) (by simp [norm c hc]) (by simp [norm j hs]) (by simp [norm j hs])
    (normal j hs).1.symm (by simpa using cLarge) (by simpa using jLarge)

end ToroidalSide44Pairs

namespace ToroidalSide44Mixed
open Finset ToroidalLinkedPairs ToroidalSide44Pairs ToroidalThreeHorizontal ToroidalSide35Difference
variable {I : Type*} [DecidableEq I] {R : I → Finset K}

private theorem first_hits (i : I) (a : K) (ha : a∈R i) : hits (first R i a).occupied 0 := by
  refine ⟨0,?_,rfl⟩
  change 0∈∅∪shift (R i) (-a)
  exact mem_union_right _ (mem_map.mpr ⟨a,ha,by change a+ -a=0; simp⟩)

private theorem first_card (i : I) (a : K) : (first R i a).occupied.card=(R i).card := by
  simp [first,Pack.put,Pack.empty,shift]

private theorem close_pack (p : Pack R) (s : Finset I) (sub : p.rows⊆s) (eq : s.card ≤ p.rows.card) :
    ∃ h : I → K, ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  have all := eq_of_subset_of_card_le sub eq
  exact ⟨p.move,all ▸ p.apart⟩

theorem triple_high (R : I → Finset K) (s : Finset I) (t c : I) (ht : t∈s) (hc : c∈s) (ne : t≠c)
    (ct : s.card=12) (ts : (R t).card=3) (pairs : ∀i∈s, i≠t → (R i).card=2)
    (a b : K) (ha : a∈R c) (hb : b∈R c) (large : high (b-a)) :
    ∃ h : I → K, ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  let pool := s.erase c
  have pc : pool.card=11 := by simp [pool,hc,ct]
  have tpool : t∈pool := mem_erase.mpr ⟨ne,ht⟩
  obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0<(R t).card)
  let p := first R t v
  have pr : p.rows={t} := rfl
  have pm : p.occupied.card=3 := (first_card _ _).trans ts
  have pt : t∈p.rows := by simp [pr]
  have orig : p.rows⊆pool := by simpa only [pr,singleton_subset_iff] using tpool
  have pair (i) (hi:i∈pool) (fresh:i∉p.rows) := pairs i (mem_of_mem_erase hi) (fun e => fresh (e ▸ pt))
  have one : p.rows.card=1 := by simp [pr]
  obtain ⟨q,old,sub,count,_,mass,full⟩ := fill_three p pool orig pair (by omega) (by omega) (first_hits _ _ hv)
  have pair' (i) (hi:i∈pool) (fresh:i∉q.rows) := pair i hi (fun h => fresh (old h))
  have cc := pairs c hc ne.symm
  obtain ⟨w,_,lim,num,_,_,bound⟩ := grow q pool sub pair' 7 (by omega) (by omega) full (R c) cc a b (b-a) ha hb rfl large
  have prior := diff_le q.occupied (R c)
  rw [cc] at prior
  obtain ⟨u,ok⟩ := any_shift44 w.occupied (R c) (by omega)
  have fresh : c∉w.rows := fun h => (mem_erase.mp (lim h)).1 rfl
  let last := w.put c fresh u ok
  apply close_pack last s (insert_subset hc (lim.trans (erase_subset _ _)))
  change s.card ≤ (insert c w.rows).card
  rw [card_insert_of_notMem fresh]; omega

private theorem add_one {I : Type*} [DecidableEq I] (R : I→Finset K) (s : Finset I) (t : I) (ht : t∈s)
    (u : K) (h : I→K) (outside : ∀i∈s.erase t, Disjoint (shift (R i) (h i)) (shift (R t) u))
    (sep : ∀i∈s.erase t,∀j∈s.erase t, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))) : joint R s := by
  refine ⟨Function.update h t u,?_⟩
  intro i hi j hj ne
  by_cases it : i=t
  · subst i; simpa [Function.update_of_ne ne.symm] using (outside j (mem_erase.mpr ⟨ne.symm,hj⟩)).symm
  by_cases jt : j=t
  · subst j; simpa [Function.update_of_ne ne] using outside i (mem_erase.mpr ⟨ne,hi⟩)
  simpa [Function.update_of_ne it,Function.update_of_ne jt] using sep i (mem_erase.mpr ⟨it,hi⟩) j (mem_erase.mpr ⟨jt,hj⟩) ne

/-- A triple and eleven pair rows on 44 columns admit disjoint translations. -/
theorem of_triple_pairs (R : K→Finset K) (s : Finset K) (t : K) (ht : t∈s) (cs : s.card=12) (tc : (R t).card=3)
    (pairs : ∀i∈s, i≠t → (R i).card=2) : joint R s := by
  classical
  let pool := s.erase t
  have pc : pool.card=11 := by simp [pool,ht,cs]
  have ps (i) (hi:i∈pool) := pairs i (mem_erase.mp hi).2 (mem_erase.mp hi).1
  obtain ⟨d,v,normal,_⟩ := normalize R pool ps
  let N i := shift (R i) (v i)
  apply restore R s v
  change joint N s
  have norm (i) (hi:i∈pool) : N i={0,d i} := (normal i hi).2.2
  have pairN (i) (hi:i∈pool) : (N i).card=2 := by simp [N,shift,ps i hi]
  have tN : (N t).card=3 := by simp [N,shift,tc]
  by_cases freq : ∃x : K, 3≤(pool.filter (fun i => d i=x)).card
  · obtain ⟨x,many⟩ := freq
    let old := pool.filter (fun i => d i=x)
    obtain ⟨h,clear,sep⟩ := repeated N pool x old (filter_subset _ _) (fun i hi => (norm i (mem_filter.mp hi).1).trans (by rw [(mem_filter.mp hi).2])) pairN (N t) (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; change 3 ≤ old.card at many; omega)
    apply add_one N s t ht 0 h _ sep
    have z0 : shift (N t) 0=N t := by
      ext a
      constructor
      · intro h
        obtain ⟨b,hb,e⟩ := mem_map.mp h
        change b+0=a at e
        simp only [add_zero] at e
        exact e ▸ hb
      · intro h; exact mem_map.mpr ⟨a,h,by change a+0=a; simp⟩
    intro i hi; simpa only [z0] using clear i hi
  push Not at freq
  by_cases big : ∃c∈pool, high (d c)
  · obtain ⟨c,hc,hbig⟩ := big
    exact triple_high N s t c ht (mem_erase.mp hc).2 (mem_erase.mp hc).1.symm cs tN (fun i hi ne => pairN i (mem_erase.mpr ⟨ne,hi⟩)) 0 (d c) (by simp [norm c hc]) (by simp [norm c hc]) (by simpa using hbig)
  · push Not at big
    have low : ∀e : K, e≠0 → e.val ≤ 22 → ¬high e → e=11 ∨ e=22 := by unfold high; decide +kernel
    have cover : pool ⊆ (pool.filter (fun i => d i=11))∪(pool.filter (fun i => d i=22)) := by
      intro i hi
      rcases low (d i) (normal i hi).1 (normal i hi).2.1 (big i hi) with left|right
      · exact mem_union_left _ (mem_filter.mpr ⟨hi,left⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,right⟩)
    have size := (card_le_card cover).trans (card_union_le _ _)
    have l := freq 11
    have r := freq 22
    omega

end ToroidalSide44Mixed

namespace ToroidalSide44Horizontal
open Finset ToroidalSide44Profiles
variable {I : Type*} [DecidableEq I]

/-- Six triples may be placed before any suffix affordable by the shared-support bound. -/
theorem six_prefix (R : I→Finset K) (C : Finset K) (w : ℕ) (width : C.card ≤ w) (ids : List I)
    (nd : ids.Nodup) (inside : ∀i∈ids,R i⊆C) (todo : List ℕ)
    (eq : ids.map (fun i => (R i).card)=List.replicate 6 3++todo)
    (ok : shared w (List.replicate 6 3) todo=true) : Placed R ids.toFinset := by
  classical
  obtain ⟨pre,post,rfl,sizes,rest⟩ := List.map_eq_append_iff.mp eq
  have len := congrArg List.length sizes
  simp only [List.length_map,List.length_replicate] at len
  have count : pre.toFinset.card=6 := (List.toFinset_card_of_nodup (List.nodup_append.mp nd).1).trans len
  have three (i) (hi:i∈pre.toFinset) : (R i).card=3 := by
    have mem : (R i).card∈pre.map (fun x => (R x).card) := List.mem_map.mpr ⟨i,List.mem_toFinset.mp hi,rfl⟩
    rw [sizes] at mem
    simpa using mem
  exact run R C w width post pre nd inside (by rwa [sizes,rest])
    (ToroidalSide44Parity.of_six R pre.toFinset count three)

/-- One triple and eleven pairs, supplied in descending order. -/
theorem triple_pairs (R : K→Finset K) (ids : List K) (nd : ids.Nodup)
    (eq : ids.map (fun i => (R i).card)=3::List.replicate 11 2) : Placed R ids.toFinset := by
  classical
  obtain ⟨t,tail,rfl,three,pairs⟩ := List.map_eq_cons_iff.mp eq
  have len := congrArg List.length pairs
  simp only [List.length_map,List.length_replicate] at len
  apply ToroidalSide44Mixed.of_triple_pairs R _ t (by simp)
    (by rw [List.toFinset_card_of_nodup nd]; simpa [len]) three
  intro i hi ne
  have m := List.mem_toFinset.mp hi
  have rest := (List.mem_cons.mp m).resolve_left ne
  have mem : (R i).card ∈ tail.map (fun j => (R j).card) := List.mem_map.mpr ⟨i,rest,rfl⟩
  rw [pairs] at mem
  simpa using mem
end ToroidalSide44Horizontal

namespace ToroidalSide44Pad
open Finset ToroidalThreeHorizontal ToroidalLinkedPairs
abbrev K := Fin 44

private theorem shrink (R Q : K→Finset K) (s t : Finset K)
    (included : s⊆t) (small : ∀i∈s,R i⊆Q i) (ok : joint Q t) : joint R s := by
  obtain ⟨h,sep⟩ := ok
  refine ⟨h,fun i hi j hj ne => (sep i (included hi) j (included hj) ne).mono ?_ ?_⟩
  · exact map_subset_map.mpr (small i hi)
  · exact map_subset_map.mpr (small j hj)

private theorem extend (R : K→Finset K) (s U : Finset K) (sz : K→ℕ)
    (inside : ∀i∈s, R i⊆U) (lo : ∀i∈s,(R i).card ≤ sz i) (hi : ∀i,sz i ≤ U.card) :
    ∃ Q : K→Finset K,(∀ i∈s,R i⊆Q i) ∧ (∀i,Q i⊆U) ∧ ∀i,(Q i).card=sz i := by
  classical
  let L (i : K) := if i∈s then R i else ∅
  have fit (i : K) : L i⊆U ∧ (L i).card ≤ sz i := by
    by_cases h : i∈s
    · simpa [L,h] using And.intro (inside i h) (lo i h)
    · simp [L,h]
  choose Q cover sub size using fun i=>exists_subsuperset_card_eq (fit i).1 (fit i).2 (hi i)
  exact ⟨Q,fun i h=>by simpa [L,h] using cover i,sub,size⟩

theorem partial_pairs (R : K→Finset K) (s : Finset K) (size : s.card ≤ 13)
    (small : ∀i∈s,(R i).card ≤ 2) : joint R s := by
  obtain ⟨T,sub,_,card⟩ := exists_subsuperset_card_eq (subset_univ s) size
    (by decide : 13≤(univ : Finset K).card)
  obtain ⟨Q,incl,_,sizes⟩ := extend R s univ (fun _=>2) (fun i _=>subset_univ _) small (fun _=>by decide)
  exact shrink R Q s T sub incl (ToroidalSide44Pairs.of_pairs Q T card (fun i _=>sizes i))

theorem pairs_profile (R : K→Finset K) (s : Finset K) (r : List ℕ)
    (order : r.Perm (s.toList.map (fun i=>(R i).card)))
    (cap : r.length ≤ 13) (small : r.all (·≤2)) : joint R s := by
  have len := order.length_eq
  simp only [List.length_map,length_toList] at len
  apply partial_pairs R s (by omega)
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp small _ (order.mem_iff.mpr
    (List.mem_map.mpr ⟨i,mem_toList.mpr hi,rfl⟩)))

end ToroidalSide44Pad

namespace ToroidalSide44Tail
open Finset ToroidalLinkedPairs ToroidalSide44Pairs ToroidalThreeHorizontal ToroidalSide35Difference Fin.NatCast

private theorem small_class : ∀d : K, d≠0 → d.val ≤ 22 → ¬five d → d=11 ∨ d=22 := by
  unfold five
  decide +kernel

/-- If the last pair has a difference of order above four, it and an arbitrary
pair can still be placed when at most twenty positions are occupied. -/
theorem two_five (F A B : Finset K) (fa : F.card ≤ 20) (ca : A.card=2) (cb : B.card=2)
    (x y : K) (hx : x∈A) (hy : y∈A) (big : five (y-x)) :
    ∃u v : K, Disjoint F (shift A u) ∧ Disjoint F (shift B v) ∧ Disjoint (shift A u) (shift B v) := by
  classical
  have enough (T : Finset K) (ht : T.card=2) : 4≤((diff F T)ᶜ).card := by
    have bound := diff_le F T; rw [ht] at bound
    rw [card_compl,Fintype.card_fin]; omega
  obtain ⟨P,pA,cp⟩ := exists_subset_card_eq (enough A ca)
  obtain ⟨Q,qB,cq⟩ := exists_subset_card_eq (enough B cb)
  have escape : ¬diff P Q⊆diff B A := by
    intro incl
    have tiny := diff_le B A; rw [ca,cb] at tiny
    obtain ⟨H,carrier,lower,upper⟩ := difference_subgroup_budget (u:=4) cp cq (by decide) (by decide) (by decide) ((card_le_card incl).trans tiny)
    obtain ⟨q,hq⟩ := card_pos.mp (by omega : 0 < Q.card)
    have sub : shift P (-q) ⊆ diff B A := by
      intro t ht
      obtain ⟨a,ma,eq⟩ := mem_map.mp ht
      exact incl (member.mpr ⟨a,ma,q,hq,by simpa [sub_eq_add_neg] using eq⟩)
    have whole := eq_of_subset_of_card_le sub (by simpa only [shift,card_map,cp] using tiny)
    obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < B.card)
    have same_coset (w : K) (hw:w∈A) : ∃p∈P, p-q=z-w := by
      have h : z-w∈shift P (-q) := whole ▸ member.mpr ⟨z,hz,w,hw,rfl⟩
      obtain ⟨p,hp,e⟩ := mem_map.mp h
      exact ⟨p,hp,by simpa [sub_eq_add_neg] using e⟩
    obtain ⟨p,hp,e⟩ := same_coset x hx
    obtain ⟨r,hr,f⟩ := same_coset y hy
    have rel : p-r=y-x := by calc
      p-r=(p-q)-(r-q) := by abel
      _=(z-x)-(z-y) := by rw [e,f]
      _=y-x := by abel
    have inside : y-x∈H := by
      change y-x∈(H : Set K); rw [carrier,←rel]; exact member.mpr ⟨p,hp,r,hr,rfl⟩
    let h (k : Fin 5) : H := ⟨k.val • (y-x), H.nsmul_mem inside k.val⟩
    have inject : Function.Injective h := fun _ _ eq => big (congrArg Subtype.val eq)
    have tall := Fintype.card_le_of_injective h inject
    rw [←Nat.card_eq_fintype_card (α:=H),Fintype.card_fin] at tall
    omega
  obtain ⟨t,has,miss⟩ := not_subset.mp escape
  obtain ⟨u,hu,v,hv,eq⟩ := member.mp has
  refine ⟨u,v,avoid (mem_compl.mp (pA hu)),avoid (mem_compl.mp (qB hv)),disjoint_left.mpr ?_⟩
  intro z mz nz
  obtain ⟨a,ma,ea⟩ := mem_map.mp mz
  obtain ⟨b,mb,eb⟩ := mem_map.mp nz
  change a+u=z at ea; change b+v=z at eb
  apply miss
  exact member.mpr ⟨b,mb,a,ma,by rw [←eq]; apply sub_eq_sub_iff_add_eq_add.mpr; simpa [add_comm] using eb.trans ea.symm⟩

def threeFit (F A B C : Finset K) := ∃ u v w : K,
    Disjoint F (shift A u) ∧ Disjoint F (shift B v) ∧ Disjoint F (shift C w) ∧
    Disjoint (shift A u) (shift B v) ∧ Disjoint (shift A u) (shift C w) ∧ Disjoint (shift B v) (shift C w)

private theorem rotate {F A B C : Finset K} (h : threeFit F A B C) : threeFit F B C A := by
  obtain ⟨u,v,w,a,b,c,ab,ac,bc⟩ := h
  exact ⟨v,w,u,b,c,a,bc,ab.symm,ac.symm⟩

private theorem three_mixed (F A B C : Finset K) (room : F.card ≤ 18) (a : A.card=2) (b : B.card=2) (c : C.card=2)
    (d : K) (shape : C={0,d}) (big : five d) : threeFit F A B C := by
  obtain ⟨u,au⟩ := any_shift44 F A (by have := diff_le F A; rw [a] at this; omega)
  let G := F∪shift A u
  have cap : G.card ≤ 20 := by
    change (F∪shift A u).card ≤ 20
    rw [card_union_of_disjoint au]
    have sz : (shift A u).card=2 := by simp [shift,a]
    omega
  obtain ⟨w,v,cg,bg,apart⟩ := two_five G C B cap c b 0 d (by simp [shape]) (by simp [shape]) (by simpa using big)
  obtain ⟨fc,ac⟩ := disjoint_union_left.mp cg
  obtain ⟨fb,ab⟩ := disjoint_union_left.mp bg
  exact ⟨u,v,w,au,fb,fc,ab,ac,apart.symm⟩

private theorem three_equal (F A B C : Finset K) (room : F.card ≤ 18) (a : A.card=2) (b : B.card=2) (c : C.card=2)
    (d : K) (ne : d≠0) (shapeA : A={0,d}) (shapeC : C={0,d}) : threeFit F A B C := by
  obtain ⟨u,au⟩ := any_shift44 F A (by have := diff_le F A; rw [a] at this; omega)
  let G := F∪shift A u
  have cap : G.card ≤ 20 := by
    change (F∪shift A u).card ≤ 20
    rw [card_union_of_disjoint au]
    have sz : (shift A u).card=2 := by simp [shift,a]
    omega
  obtain ⟨v,bv⟩ := any_shift44 G B (by have := diff_le G B; rw [b] at this; omega)
  let H := G∪shift B v
  have size : H.card ≤ 22 := by
    change (G∪shift B v).card ≤ 22
    rw [card_union_of_disjoint bv]
    have sz : (shift B v).card=2 := by simp [shift,b]
    omega
  have contain : shift A u⊆H := (subset_union_right (s₁:=F)).trans (subset_union_left (s₂:=shift B v))
  have link : linked H d := by
    refine ⟨u,contain (mem_map.mpr ⟨0,by simp [shapeA],by change 0+u=u; simp⟩),contain (mem_map.mpr ⟨d,by simp [shapeA],?_⟩)⟩
    change d+u=u+d; exact add_comm ..
  have tight := already_linked H C 0 d d (by simp [shapeC]) (by simp [shapeC]) ne.symm (by simp) link
  rw [c] at tight
  obtain ⟨w,cw⟩ := any_shift44 H C (by omega)
  obtain ⟨cg,bc⟩ := disjoint_union_left.mp cw
  obtain ⟨fc,ac⟩ := disjoint_union_left.mp cg
  obtain ⟨fb,ab⟩ := disjoint_union_left.mp bv
  exact ⟨u,v,w,au,fb,fc,ab,ac,bc⟩

/-- Three pairs fit around any eighteen preoccupied cells. -/
theorem last_three (F A B C : Finset K) (room : F.card ≤ 18) (a : A.card=2) (b : B.card=2) (c : C.card=2) : threeFit F A B C := by
  obtain ⟨da,u,na,ba,ha⟩ := normalize_one A a
  obtain ⟨db,v,nb,bb,hb⟩ := normalize_one B b
  obtain ⟨dc,w,nc,bc,hc⟩ := normalize_one C c
  let X := shift A u; let Y := shift B v; let Z := shift C w
  have ax : X.card=2 := by simp [X,shift,a]
  have by' : Y.card=2 := by simp [Y,shift,b]
  have cz : Z.card=2 := by simp [Z,shift,c]
  have fit : threeFit F X Y Z := by
    by_cases aa : five da
    · exact rotate (rotate (three_mixed F Y Z X room by' cz ax da ha aa))
    by_cases ab : five db
    · exact rotate (three_mixed F Z X Y room cz ax by' db hb ab)
    by_cases ac : five dc
    · exact three_mixed F X Y Z room ax by' cz dc hc ac
    have p := small_class da na ba aa
    have q := small_class db nb bb ab
    have r := small_class dc nc bc ac
    have choice : da=dc ∨ db=da ∨ dc=db := by rcases p with h|h <;> rcases q with j|j <;> rcases r with k|k <;> simp [h,j,k]
    rcases choice with e|e|e
    · exact three_equal F X Y Z room ax by' cz dc nc (e ▸ ha) hc
    · exact rotate (rotate (three_equal F Y Z X room by' cz ax da na (e ▸ hb) ha))
    · exact rotate (three_equal F Z X Y room cz ax by' db nb (e ▸ hc) hb)
  obtain ⟨l,m,n,f1,f2,f3,f4,f5,f6⟩ := fit
  refine ⟨u+l,v+m,w+n,?_⟩
  simp only [X,Y,Z,shift_twice] at f1 f2 f3 f4 f5 f6
  exact ⟨f1,f2,f3,f4,f5,f6⟩

/-- Append three pair rows to any disjoint placement using at most eighteen cells. -/
theorem append_three {I : Type*} [DecidableEq I] (R : I→Finset K) (old : Finset I) (i j k : I)
    (fi : i∉old) (fj : j∉old) (fk : k∉old) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (ci : (R i).card=2) (cj : (R j).card=2) (ck : (R k).card=2)
    (cap : (∑a∈old, (R a).card) ≤ 18) (prev : joint R old) : joint R (insert i (insert j (insert k old))) := by
  classical
  obtain ⟨h,apart⟩ := prev
  let F := old.biUnion (fun a => shift (R a) (h a))
  let p : Pack R := ⟨old,F,h,fun a ha _ hx => mem_biUnion.mpr ⟨a,ha,hx⟩,apart⟩
  have size : F.card ≤ 18 := (by simpa [F,shift] using (card_biUnion_le (s:=old) (t:=fun a => shift (R a) (h a))) : F.card≤∑a∈old,(R a).card).trans cap
  obtain ⟨u,v,w,fc,fb,fa,cb,ca,ba⟩ := last_three F (R k) (R j) (R i) size ck cj ci
  let p₁ := p.put k fk u fc
  have freshJ : j∉p₁.rows := by change j∉insert k old; simp [jk,fj]
  let p₂ := p₁.put j freshJ v (disjoint_union_left.mpr ⟨fb,cb⟩)
  have freshI : i∉p₂.rows := by change i∉insert j (insert k old); simp [ij,ik,fi]
  let p₃ := p₂.put i freshI w (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨fa,ca⟩,ba⟩)
  exact ⟨p₃.move,p₃.apart⟩

end ToroidalSide44Tail

namespace ToroidalSide44Horizontal
open Finset ToroidalSide44Profiles

theorem from_tail (R : K→Finset K) (C : Finset K) (w : ℕ) (width : C.card ≤ w)
    (ids : List K) (r : List ℕ) (sizes : r=ids.map (fun i => (R i).card)) (nd : ids.Nodup)
    (inside : ∀i∈ids, R i⊆C) (sorted : r.Pairwise (· ≥ ·)) (small : ∀x∈r,2 ≤ x)
    (count : 3 ≤ r.count 2) (mass : r.sum ≤ 24) (budget : shared w [] (r.take (r.length-2))=true) : Placed R ids.toFinset := by
  classical
  let f (i : K) := (R i).card
  have cnt := List.count_le_length (a:=2) (l:=r)
  have length : 3 ≤ ids.reverse.length := by
    have e : r.length = ids.length := by simp [sizes]
    rw [List.length_reverse]
    omega
  generalize rev : ids.reverse=xs at length
  rcases xs with _|⟨k,xs⟩
  · simp at length
  rcases xs with _|⟨j,xs⟩
  · simp at length
  rcases xs with _|⟨i,xs⟩
  · simp at length
  let pre := xs.reverse
  have full : ids=pre++[i,j,k] := by simpa [pre,List.append_assoc] using congrArg List.reverse rev
  have rows : r=pre.map f++[f i,f j,f k] := by simp [sizes,full,f]
  have order := List.pairwise_append.mp (rows ▸ sorted)
  have a : f i=2 := by
    have lo : 2 ≤ f i := small _ (by simp [rows])
    by_cases e : 2∈pre.map f
    · have up := order.2.2 _ e (f i) (by simp); omega
    · have none : (pre.map f).count 2=0 := List.count_eq_zero.mpr e
      by_contra ne
      by_cases j2 : f j=2 <;> by_cases k2 : f k=2 <;> simp [rows,none,ne,j2,k2] at count
  have b : f j=2 := by
    have le := (List.pairwise_cons.mp order.2.1).1 (f j) (by simp)
    have ge := small (f j) (by simp [rows])
    omega
  have c : f k=2 := by
    have le := (List.pairwise_cons.mp order.2.1).1 (f k) (by simp)
    have ge := small (f k) (by simp [rows])
    omega
  have full_nd : (pre++[i,j,k]).Nodup := full ▸ nd
  obtain ⟨np,nn,cross⟩ := List.nodup_append.mp full_nd
  have pref : (pre++[i]).Nodup := List.nodup_append.mpr ⟨np,by simp,fun x hx y hy => cross x hx y (by simpa using (List.mem_append_left [j,k] hy))⟩
  have inside1 (x) (hx:x∈pre++[i]) : R x⊆C := inside x (by rw [full]; simpa [List.append_assoc] using (List.mem_append_left [j,k] hx))
  have take : r.take (r.length-2)=(pre++[i]).map f := by
    rw [rows]; simp [List.take_append]
  rw [take] at budget
  obtain ⟨h,ok⟩ := from_shared R C w width (pre++[i]) pref inside1 budget
  have placedPrefix : ToroidalLinkedPairs.joint R pre.toFinset := ⟨h,fun x hx y hy n => ok x (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx))) y (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hy))) n⟩
  have fresh (x) (hx:x∈[i,j,k]) : x∉pre.toFinset := fun h => cross _ (List.mem_toFinset.mp h) _ hx rfl
  have caps : (∑x∈pre.toFinset,(R x).card) ≤ 18 := by
    rw [List.sum_toFinset _ np]; change (pre.map f).sum ≤ 18
    rw [rows] at mass; simp [a,b,c] at mass; omega
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nn
  have packed := ToroidalSide44Tail.append_three R pre.toFinset i j k (fresh i (by simp)) (fresh j (by simp)) (fresh k (by simp)) nn.1.1 nn.1.2 nn.2.1 a b c caps placedPrefix
  have eq : ids.toFinset=insert i (insert j (insert k pre.toFinset)) := by ext z; simp [full]
  rw [eq]
  exact packed

end ToroidalSide44Horizontal

namespace ToroidalSide44Horizontal
open Finset ToroidalSide44Profiles ToroidalSide35Difference
variable {I : Type*} [DecidableEq I]

private theorem overlap_three (A B D C : Finset K) (a : A.card=3) (b : B.card=3) (d : D.card=3)
    (ac : A⊆C) (bc : B⊆C) (dc : D⊆C) (width : C.card ≤ 5) :
    2≤(A∩B).card ∨ 2≤(A∩D).card ∨ 2≤(B∩D).card := by
  by_contra! tiny
  have ab := card_union_add_card_inter A B
  have all := card_union_add_card_inter (A∪B) D
  have inter : ((A∪B)∩D).card≤(A∩D).card+(B∩D).card := by
    rw [union_inter_distrib_right]
    exact card_union_le _ _
  have size := (card_le_card (union_subset (union_subset ac bc) dc)).trans width
  omega

private theorem place_overlapping (R : I→Finset K) (C : Finset K) (width : C.card ≤ 5)
    (pre : List I) (i j : I) (nd : (pre++[i,j]).Nodup)
    (inside : ∀x∈pre++[i,j],R x⊆C)
    (sizes : pre.map (fun x => (R x).card)=[4,3,3,3])
    (ci : (R i).card=3) (cj : (R j).card=3) (overlap : 2≤(R i∩R j).card) :
    Placed R (pre++[i,j]).toFinset := by
  obtain ⟨np,nt,cross⟩ := List.nodup_append.mp nd
  have orig (x) (hx : x∈pre) := inside x (List.mem_append_left _ hx)
  have placed := from_shared R C 5 width pre np orig (by rw [sizes]; decide)
  have fi : i∉pre.toFinset := fun h => cross i (List.mem_toFinset.mp h) i (by simp) rfl
  have fj : j∉pre.toFinset := fun h => cross j (List.mem_toFinset.mp h) j (by simp) rfl
  have ne : i≠j := by simpa using nt
  have room : (∑x∈pre.toFinset,bill 5 3 (R x).card)+6 ≤ 44 := by
    rw [List.sum_toFinset _ np]
    have exactSizes := congrArg (fun l : List ℕ => (l.map (bill 5 3)).sum) sizes
    simp only [List.map_map,Function.comp_def] at exactSizes
    rw [exactSizes]; decide
  have pairBound := ToroidalSharedRows.overlap_saving (R j) (R i)
  rw [ci,cj,inter_comm] at pairBound
  have packed := append_budget 3 3 5 6 8 (by decide) R pre.toFinset i j fi fj ne ci cj (by omega)
    C width (inside i (by simp)) (inside j (by simp)) (fun x hx => orig x (List.mem_toFinset.mp hx)) room room placed
  have eq : (pre++[i,j]).toFinset=insert i (insert j pre.toFinset) := by ext; simp
  rwa [eq]

/-- A four-point row and five triples supported on at most five labels have disjoint translates. -/
theorem five_triples (R : I→Finset K) (C : Finset K) (width : C.card ≤ 5) (ids : List I)
    (nd : ids.Nodup) (inside : ∀x∈ids,R x⊆C)
    (eq : ids.map (fun i => (R i).card)=[4,3,3,3,3,3]) : Placed R ids.toFinset := by
  obtain ⟨q,l,rfl,hq,eq⟩ := List.map_eq_cons_iff.mp eq
  obtain ⟨d,l,rfl,hd,eq⟩ := List.map_eq_cons_iff.mp eq
  obtain ⟨e,l,rfl,he,eq⟩ := List.map_eq_cons_iff.mp eq
  obtain ⟨a,l,rfl,ha,eq⟩ := List.map_eq_cons_iff.mp eq
  obtain ⟨b,l,rfl,hb,eq⟩ := List.map_eq_cons_iff.mp eq
  obtain ⟨c,l,rfl,hc,eq⟩ := List.map_eq_cons_iff.mp eq
  have empty := List.map_eq_nil_iff.mp eq
  subst l
  have place (x y z : I) (hx : (R x).card=3) (hy : (R y).card=3) (hz : (R z).card=3)
      (ord : [x,y,z].Perm [a,b,c]) (overlap : 2≤(R y∩R z).card) :
      Placed R [q,d,e,a,b,c].toFinset := by
    have perm : ([q,d,e,x]++[y,z]).Perm [q,d,e,a,b,c] := ord.cons e |>.cons d |>.cons q
    have built := place_overlapping R C width [q,d,e,x] y z (perm.nodup_iff.mpr nd)
      (fun k h => inside k (perm.mem_iff.mp h)) (by simp [hq,hd,he,hx]) hy hz overlap
    rwa [List.toFinset_eq_of_perm _ _ perm] at built
  rcases overlap_three (R a) (R b) (R c) C ha hb hc (inside a (by simp)) (inside b (by simp)) (inside c (by simp)) width with ab|ac|bc
  · exact place c a b hc ha hb (List.Perm.symm (List.perm_middle (l₁:=[a,b]) (l₂:=[]) (a:=c))) ab
  · exact place b a c hb ha hc (List.Perm.swap a b [c]) ac
  · exact place a b c ha hb hc (List.Perm.refl _) bc
end ToroidalSide44Horizontal

namespace ToroidalSide44Horizontal
open Finset ToroidalSide44Profiles

private theorem with_post (R : K → Finset K) (C : Finset K) (w : ℕ) (width : C.card ≤ w)
    (ids : List K) (nd : ids.Nodup) (inside : ∀i∈ids,R i⊆C) (pre post : List ℕ)
    (eq : ids.map (fun i => (R i).card)=pre++post) (cost : shared w pre post=true)
    (start : ∀ us : List K, us.Nodup → (∀i∈us,R i⊆C) → us.map (fun i=>(R i).card)=pre → Placed R us.toFinset) :
    Placed R ids.toFinset := by
  obtain ⟨a,b,rfl,sa,sb⟩ := List.map_eq_append_iff.mp eq
  exact run R C w width b a nd inside (by rwa [sa,sb]) (start a (List.nodup_append.mp nd).1 (fun i hi=>inside i (List.mem_append_left _ hi)) sa)

private theorem sized_pairs (R : K→Finset K) (ids : List K) (nd : ids.Nodup) (r : List ℕ)
    (eq : ids.map (fun i=>(R i).card)=r) (num : r.length ≤ 13) (all : r.all (·≤2)) : Placed R ids.toFinset := by
  apply ToroidalSide44Pad.partial_pairs
  · rw [List.toFinset_card_of_nodup nd]
    simpa [←eq] using num
  · intro i hi
    have h : (R i).card∈ids.map (fun j=>(R j).card) := List.mem_map.mpr ⟨i,List.mem_toFinset.mp hi,rfl⟩
    exact of_decide_eq_true (List.all_eq_true.mp all _ (eq ▸ h))

private theorem listed_pack (R : K → Finset K) (C : Finset K) (ids : List K)
    (nd : ids.Nodup) (inside : ∀i∈ids,R i⊆C) (p : ℕ × List ℕ) (listed : p∈specials)
    (width : C.card ≤ p.1) (eq : ids.map (fun i=>(R i).card)=p.2) : Placed R ids.toFinset := by
  classical
  simp only [specials,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact sized_pairs R ids nd _ eq (by decide) (by decide)
  · exact six_prefix R C 44 width ids nd inside [] eq (by decide)
  · obtain ⟨U,sub,_,uc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 44≤(univ : Finset K).card)
    have inU (i) (hi:i∈ids) := (inside i hi).trans sub
    apply tail_budget R U ids nd inU 4 4 12 (by rw [uc]; decide) [4,4] eq <;> rw [uc] <;> decide
  · obtain ⟨U,sub,_,uc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 44≤(univ : Finset K).card)
    have inU (i) (hi:i∈ids) := (inside i hi).trans sub
    apply tail_budget R U ids nd inU 4 4 16 (by rw [uc]; decide) [7] eq <;> rw [uc] <;> decide
  · exact sized_pairs R ids nd _ eq (by decide) (by decide)
  · exact triple_pairs R ids nd eq
  · exact from_tail R C 44 width ids [4,2,2,2,2,2,2,2,2,2,2] eq.symm nd inside (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact from_tail R C 44 width ids [3,3,2,2,2,2,2,2,2,2,2] eq.symm nd inside (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact six_prefix R C 44 width ids nd inside [2] eq (by decide)
  · obtain ⟨U,sub,_,uc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 44≤(univ : Finset K).card)
    have inU (i) (hi:i∈ids) := (inside i hi).trans sub
    apply with_post R U 44 uc.le ids nd inU [4,4,4,4] [2] eq (by decide)
    intro ids nd inU eq
    apply tail_budget R U ids nd inU 4 4 12 (by rw [uc]; decide) [4,4] eq <;> rw [uc] <;> decide
  · obtain ⟨U,sub,_,uc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 44≤(univ : Finset K).card)
    have inU (i) (hi:i∈ids) := (inside i hi).trans sub
    apply with_post R U 44 uc.le ids nd inU [7,4,4] [2] eq (by decide)
    intro ids nd inU eq
    apply tail_budget R U ids nd inU 4 4 16 (by rw [uc]; decide) [7] eq <;> rw [uc] <;> decide
  · exact five_triples R C width ids nd inside eq
  · obtain ⟨U,sub,_,uc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 44≤(univ : Finset K).card)
    have inU (i) (hi:i∈ids) := (inside i hi).trans sub
    apply tail_budget R U ids nd inU 3 3 8 (by rw [uc]; decide) [6,3,3] eq <;> rw [uc] <;> decide
  · obtain ⟨U,sub,_,uc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 44≤(univ : Finset K).card)
    have inU (i) (hi:i∈ids) := (inside i hi).trans sub
    apply tail_budget R U ids nd inU 3 3 8 (by rw [uc]; decide) [5,4,3] eq <;> rw [uc] <;> decide
  · obtain ⟨U,sub,_,uc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 44≤(univ : Finset K).card)
    have inU (i) (hi:i∈ids) := (inside i hi).trans sub
    apply tail_budget R U ids nd inU 3 3 8 (by rw [uc]; decide) [4,4,4] eq <;> rw [uc] <;> decide
  · obtain ⟨U,sub,_,uc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 5≤(univ : Finset K).card)
    have inU (i) (hi:i∈ids) := (inside i hi).trans sub
    apply tail_budget R U ids nd inU 4 4 13 (by rw [uc]; decide) [5,4] eq <;> rw [uc] <;> decide
  · obtain ⟨U,sub,_,uc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 44≤(univ : Finset K).card)
    have inU (i) (hi:i∈ids) := (inside i hi).trans sub
    apply tail_budget R U ids nd inU 4 4 12 (by rw [uc]; decide) [8] eq <;> rw [uc] <;> decide

theorem from_packed (R : K→Finset K) (C : Finset K) (ids : List K) (r : List ℕ)
    (nd : ids.Nodup) (inside : ∀i∈ids,R i⊆C) (eq : ids.map (fun i=>(R i).card)=r)
    (ok : packed C.card r=true) : Placed R ids.toFinset := by
  obtain ⟨p,hp,good⟩ := List.any_eq_true.mp ok
  obtain ⟨width,rows⟩ := of_decide_eq_true good
  exact listed_pack R C ids nd inside p hp width (eq.trans rows)
end ToroidalSide44Horizontal

namespace ToroidalSide44
open Finset ToroidalThreeHorizontal ToroidalSmallColumns ToroidalSide44Numeric
open ToroidalSide40Incidence ToroidalSide44Horizontal
open ToroidalSide44Profiles

theorem horizontal (R : K → Finset K) (s C : Finset K) (r : List ℕ)
    (order : r.Perm (s.toList.map (fun i => (R i).card)))
    (ok : target C.card r=true) (inside : ∀ i∈s,R i⊆C) : Placed R s := by
  classical
  let size := fun i => (R i).card
  have lift : Relation.Comp (fun shape ids => shape=List.map size ids) List.Perm r s.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨ids,shape,perm⟩ := lift
  have nd := perm.nodup_iff.mpr s.nodup_toList
  have setEq := (List.toFinset_eq_of_perm _ _ perm).trans s.toList_toFinset
  have support (i) (hi:i∈ids) := inside i (Finset.mem_toList.mp (perm.mem_iff.mp hi))
  have place (h : Placed R ids.toFinset) : Placed R s := setEq ▸ h
  have cap (k : ℕ) (hk:k∈r) : k ≤ C.card := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (order.mem_iff.mp hk)
    exact card_le_card (inside i (Finset.mem_toList.mp hi))
  have head : r.headD 0 ≤ C.card := by
    cases r with
    | nil => simp
    | cons a tail => exact cap a (List.mem_cons_self ..)
  simp only [target,Bool.or_eq_true,decide_eq_true_eq,or_assoc] at ok
  rcases ok with safe|long|greedy|packed
  · apply place
    apply from_shared R C C.card le_rfl ids nd support
    rw [←shape]
    exact safe_implies_shared C.card [] r safe
  · omega
  · exact place (from_shared R C C.card le_rfl ids nd support (shape ▸ greedy))
  · exact place (from_packed R C ids r nd support shape.symm packed)

theorem core (S : Finset (K × K)) (size : S.card=44)
    (paired : ∀ p∈S, ∃ q∈S, q.2=p.2 ∧ q≠p) :
    ∃ v h : K → K, ∀ j : K, ∃! p : K × K, p∈S ∧ p.2+h (p.1+v p.2)=j := by
  classical
  apply ToroidalProfileBoard.core _ S size paired
  intro A total cols
  let C := univ.filter (fun i => (A i).Nonempty)
  obtain ⟨w,r,order,_,target,inside⟩ := ToroidalSide44Physical.arrange A total cols
  let R := row A univ w
  let s := univ.filter (fun y => 2≤(R y).card)
  exact ⟨w,horizontal R s C r order target (fun i _ => inside i)⟩
end ToroidalSide44

/-- One shuffle puts exactly one mark in every column on side 44. -/
theorem ToroidalSide44.transversal_44 : OMA.S_mo_271115.hasColumnTransversal 44 := by
  apply OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1.restore_from_core
  exact ToroidalSide44.core

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1.H2 :=
  ⟨ToroidalSide42.transversal_42, ToroidalSide44.transversal_44⟩
