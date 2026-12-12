import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1
import Mathlib

/-! One-shuffle transversals for side 45. Credit: @Katsurado -/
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
theorem expanded (A B : Finset K) (d : K) :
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

theorem walk {S : Finset K} {d : K} (stable : ∀ x∈S, x+d∈S) {x : K}
    (hx : x∈S) (t : ℕ) : x+t • d∈S := by
  induction t with
  | zero => simpa using hx
  | succ t ih => simpa only [succ_nsmul,←add_assoc] using stable _ ih

theorem link_of_boundary {F A : Finset K} {d : K}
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

namespace ToroidalSide45Profiles

def cost (l : List ℕ) := (l.map (·-1)).sum

def safe (used : ℕ) : List ℕ → Bool
  | [] => true
  | k::xs => decide (k*used<45) && safe (used+k) xs

def twelve : List (List ℕ) := [[3,3,3,3,3,3],[4,4,4,4],[5,5,5],[9,5],[8,6],[7,7]]

def thirteen : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,2,2,2],[3,2,2,2,2,2,2,2,2,2,2,2],[3,3,3,3,3,3,2],[4,4,4,4,2],[5,5,5,2],[9,5,2],[8,6,2],[7,7,2],[4,3,3,3,3,3],[6,3,3,3,3],[5,4,3,3,3],[4,4,4,3,3],[5,4,4,4],[8,4,4],[7,5,4],[6,6,4],[6,5,5],[10,5],[9,6],[8,7]]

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
  | k::ks => decide ((prior.map (bill w k)).sum<45) && shared w (k::prior) ks

end ToroidalSide45Profiles

namespace ToroidalSide45Hist
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide45Profiles
abbrev K := Fin 45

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
    (order : r.Perm ((univ.filter (fun y => 2 ≤ t y)).toList.map t)) (total : (∑ y,t y)=45) :
    (level t 1).card=45-r.sum := by
  have split (y : K) : (if t y=1 then 1 else 0)+(if 2 ≤ t y then t y else 0)=t y := by
    split_ifs <;> omega
  have all := sum_congr (s₁ := (univ : Finset K)) rfl (fun y _ => split y)
  rw [sum_add_distrib,←card_filter,←sum_filter,←body_mass t r order,total] at all
  change (univ.filter (fun y=>t y=1)).card=45-r.sum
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

end ToroidalSide45Hist

namespace ToroidalSide45Profiles
/-- Horizontally packable cases that descending greedy placement can miss. -/
def specials : List (ℕ × List ℕ) := [(45,[3,3,3,3,3,3]),
  (6,[4,4,4,4]),
  (45,[5,5,5]),
  (45,[2,2,2,2,2,2,2,2,2,2,2,2,2]),
  (45,[3,2,2,2,2,2,2,2,2,2,2,2]),
  (45,[3,3,3,3,3,3,2]),
  (6,[4,4,4,4,2]),
  (45,[5,5,5,2]),
  (45,[4,3,3,3,3,3]),
  (7,[4,4,4,3,3]),
  (6,[5,4,4,4]),
  (8,[8,4,4]),
  (8,[6,5,5])]
def packed (w : ℕ) (r : List ℕ) : Bool :=
  specials.any fun p => decide (w ≤ p.1 ∧ r=p.2)
end ToroidalSide45Profiles

namespace ToroidalSide45Numeric
open ToroidalSide45Profiles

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
  ⟨0,7,[4,4,4,4],[4],[(2,0),(3,0),(4,0),(5,1),(6,1),(7,1),(8,1),(9,3),(10,3),(11,4),(12,4),(13,4),(14,4),(15,4),(16,4),(17,4),(18,4),(19,4)]⟩,
  ⟨1,8,[4,4,4,4],[4],[(2,0),(3,0),(4,0),(5,1),(6,1),(7,1),(8,1),(9,3),(10,3),(11,4),(12,4),(13,4),(14,4),(15,4),(16,4),(17,4),(18,4)]⟩,
  ⟨2,9,[4,4,4,4],[4],[(2,0),(3,0),(4,0),(5,1),(6,1),(7,1),(8,1),(9,3),(10,3),(11,4),(12,4),(13,4),(14,4),(15,4),(16,4),(18,4)]⟩,
  ⟨3,9,[7,7],[7],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,1),(10,1),(11,2),(12,2),(13,2),(14,2),(15,2),(16,2),(18,2)]⟩,
  ⟨4,10,[4,4,4,4],[4],[(2,0),(3,0),(4,0),(5,1),(6,1),(7,1),(8,1),(9,3),(10,3),(11,4),(12,4),(13,4),(15,4),(16,4),(18,4)]⟩,
  ⟨5,10,[7,7],[7],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,1),(9,1),(10,1),(11,2),(12,2),(13,2),(15,2),(16,2),(18,2)]⟩,
  ⟨6,10,[8,6],[8],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,1),(9,1),(10,1),(11,1),(12,1),(13,1),(15,1),(16,1),(18,1)]⟩,
  ⟨7,11,[4,4,4,4],[4],[(2,0),(3,0),(4,0),(5,1),(6,1),(7,1),(8,1),(9,3),(10,3),(12,4),(13,4),(15,4),(16,4)]⟩,
  ⟨8,11,[7,7],[7],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,1),(9,1),(10,1),(12,2),(13,2),(15,2),(16,2)]⟩,
  ⟨9,11,[8,6],[8],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,1),(9,1),(10,1),(12,1),(13,1),(15,1),(16,1)]⟩,
  ⟨10,12,[4,4,4,4],[4],[(2,0),(3,0),(4,0),(5,1),(6,1),(9,3),(10,3),(12,4),(13,4)]⟩,
  ⟨11,12,[7,7],[7],[(2,0),(3,0),(4,0),(5,0),(6,0),(9,1),(10,1),(12,2),(13,2)]⟩,
  ⟨12,12,[8,6],[8],[(2,0),(3,0),(4,0),(5,0),(6,0),(9,1),(10,1),(12,1),(13,1)]⟩,
  ⟨13,13,[4,4,4,4],[4],[(2,0),(3,0),(6,1),(9,3),(10,3)]⟩,
  ⟨14,13,[7,7],[7],[(2,0),(3,0),(6,0),(9,1),(10,1)]⟩,
  ⟨15,13,[8,6],[8],[(2,0),(3,0),(6,0),(9,1),(10,1)]⟩,
  ⟨16,13,[9,5],[9],[(2,0),(3,0),(6,0),(9,1),(10,1)]⟩,
  ⟨17,14,[4,4,4,4],[4],[(3,0),(6,1)]⟩,
  ⟨18,14,[7,7],[7],[(3,0),(6,0)]⟩,
  ⟨19,14,[8,6],[8],[(3,0),(6,0)]⟩,
  ⟨20,14,[9,5],[9],[(3,0),(6,0)]⟩,
  ⟨21,15,[4,4,4,4],[4],[(3,0)]⟩,
  ⟨22,15,[7,7],[7],[(3,0)]⟩,
  ⟨23,15,[8,6],[8],[(3,0)]⟩,
  ⟨24,15,[9,5],[9],[(3,0)]⟩,
  ⟨25,7,[4,4,4,4,2],[4],[(2,0),(3,0),(4,0),(5,1),(6,1),(7,2),(8,3),(9,4),(10,4),(11,4),(12,4),(13,4),(14,4),(15,4)]⟩,
  ⟨26,7,[5,4,3,3,3],[3,4,5],[(2,0),(3,0),(4,0),(5,1),(6,2),(7,2),(8,3),(9,4),(10,5),(11,5),(12,5),(13,5),(14,5),(15,5)]⟩,
  ⟨27,7,[5,4,4,4],[4],[(2,0),(3,0),(4,0),(5,0),(6,1),(7,1),(8,2),(9,3),(10,3),(11,3),(12,3),(13,3),(14,3),(15,3)]⟩,
  ⟨28,8,[4,4,4,3,3],[3,4],[(2,0),(3,0),(4,0),(5,1),(6,2),(7,3),(8,3),(9,5),(10,5),(11,5)]⟩,
  ⟨29,8,[4,4,4,4,2],[4],[(2,0),(3,0),(4,0),(5,1),(6,1),(7,2),(8,3),(9,4),(10,4),(11,4)]⟩,
  ⟨30,8,[5,4,3,3,3],[3,5],[(2,0),(3,0),(4,0),(5,1),(6,1),(7,2),(8,3),(9,4),(10,4),(11,4)]⟩,
  ⟨31,8,[5,4,4,4],[4],[(2,0),(3,0),(4,0),(5,0),(6,1),(7,1),(8,2),(9,3),(10,3),(11,3)]⟩,
  ⟨32,8,[6,3,3,3,3],[3],[(2,0),(3,0),(4,0),(5,1),(6,1),(7,1),(8,3),(9,4),(10,4),(11,4)]⟩,
  ⟨33,8,[6,6,4],[6],[(2,0),(3,0),(4,0),(5,0),(6,1),(7,1),(8,2),(9,2),(10,2),(11,2)]⟩,
  ⟨34,8,[7,5,4],[5,7],[(2,0),(3,0),(4,0),(5,0),(6,1),(7,1),(8,1),(9,2),(10,2),(11,2)]⟩,
  ⟨35,8,[8,7],[8],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,1),(9,1),(10,1),(11,1)]⟩,
  ⟨36,9,[4,4,4,3,3],[4],[(4,0),(5,1),(6,2)]⟩,
  ⟨37,9,[4,4,4,4,2],[4],[(4,0),(5,1),(6,1)]⟩,
  ⟨38,9,[5,4,3,3,3],[3,5],[(4,0),(5,1),(6,1)]⟩,
  ⟨39,9,[5,4,4,4],[4],[(4,0),(5,0),(6,1)]⟩,
  ⟨40,9,[6,3,3,3,3],[3],[(4,0),(5,1),(6,1)]⟩,
  ⟨41,9,[6,5,5],[5],[(4,0),(5,0),(6,1)]⟩,
  ⟨42,9,[6,6,4],[6],[(4,0),(5,0),(6,1)]⟩,
  ⟨43,9,[7,5,4],[7],[(4,0),(5,0),(6,1)]⟩,
  ⟨44,9,[7,7,2],[7],[(4,0),(5,0),(6,0)]⟩,
  ⟨45,9,[8,4,4],[8],[(4,0),(5,0),(6,1)]⟩,
  ⟨46,9,[8,7],[7],[(4,0),(5,0),(6,0)]⟩,
  ⟨47,9,[9,6],[9],[(4,0),(5,0),(6,0)]⟩]

theorem plan_rows (p : Plan) (hp : p∈plans) : p.rows≠[] ∧ (∀k∈p.watch, 2 ≤ k) := by
  have all : plans.all (fun q => decide (q.rows≠[] ∧ ∀k∈q.watch,2 ≤ k))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all p hp)

private def hints : ℕ → List ((ℕ×ℕ)×List ℕ×ℕ)
  | 0 => [((2,1),[3],1),((3,1),[3],2),((3,2),[3],1),((4,1),[3],2),((4,2),[3],1),((5,2),[3],1),((5,3),[3],1),((6,2),[3],2),((6,3),[3],1),((6,4),[3],1),((7,2),[3],2),((7,3),[3],1),((7,4),[3],1),((8,2),[3],2),((8,3),[3],1),((8,4),[3],1),((9,4),[3],1),((10,4),[3],1)]
  | 1 => [((2,1),[3],1),((3,1),[3],2),((3,2),[3],1),((4,1),[3],2),((4,2),[3],1),((5,2),[3],1),((5,3),[3],1),((6,2),[3],2),((6,3),[3],1),((6,4),[3],1),((7,2),[3],2),((7,3),[3],1),((7,4),[3],1),((8,2),[3],2),((8,3),[3],1),((8,4),[3],1),((9,4),[3],1),((10,4),[3],1)]
  | 2 => [((2,1),[3],1),((3,1),[3],2),((3,2),[3],1),((4,1),[3],2),((4,2),[3],1),((5,2),[3],1),((5,3),[3],1),((6,2),[3],2),((6,3),[3],1),((6,4),[3],1),((7,2),[3],2),((7,3),[3],1),((7,4),[3],1),((8,2),[3],2),((8,3),[3],1),((8,4),[3],1),((9,4),[3],1),((10,4),[3],1)]
  | 3 => [((2,1),[6],1),((3,1),[6],2),((3,2),[6],1),((4,1),[6],2),((4,2),[6],1),((5,1),[6],3),((5,2),[6],1),((6,1),[6],4),((6,2),[6],2),((7,1),[6],4),((7,2),[6],2),((8,1),[6],5),((8,2),[6],2),((9,2),[6],3),((10,2),[6],3)]
  | 4 => [((2,1),[3],1),((3,1),[3],2),((3,2),[3],1),((4,1),[3],2),((4,2),[3],1),((5,2),[3],1),((5,3),[3],1),((6,2),[3],2),((6,3),[3],1),((6,4),[3],1),((7,2),[3],2),((7,3),[3],1),((7,4),[3],1),((8,2),[3],2),((8,3),[3],1),((8,4),[3],1),((9,4),[3],1),((10,4),[3],1)]
  | 5 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,2),[6],1),((4,1),[6,7],3),((4,2),[6],1),((5,1),[6,7],3),((5,2),[6],1),((6,1),[6,7],4),((6,2),[6],2),((7,1),[6,7],5),((7,2),[6],2),((8,2),[6],2),((9,2),[6],3),((10,2),[6],3)]
  | 6 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,257),[5],1),((4,1),[6,7],3),((4,257),[5],1),((5,1),[6,7],3),((5,257),[5],2),((6,1),[6,7],4),((6,257),[5],3),((7,1),[6,7],5),((7,257),[5],3)]
  | 7 => [((2,1),[3],1),((3,1),[3],2),((3,2),[3],1),((4,1),[3],2),((4,2),[3],1),((5,2),[3],1),((5,3),[3],1),((6,2),[3],2),((6,3),[3],1),((6,4),[3],1),((7,2),[3],2),((7,3),[3],1),((7,4),[3],1),((8,2),[3],2),((8,3),[3],1),((8,4),[3],1),((9,4),[3],1),((10,4),[3],1)]
  | 8 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,2),[6],1),((4,1),[6,7],3),((4,2),[6],1),((5,1),[6,7],3),((5,2),[6],1),((6,1),[6,7],4),((6,2),[6],2),((7,1),[6,7],5),((7,2),[6],2),((8,2),[6],2),((9,2),[6],3),((10,2),[6],3)]
  | 9 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,257),[5],1),((4,1),[6,7],3),((4,257),[5],1),((5,1),[6,7],3),((5,257),[5],2),((6,1),[6,7],4),((6,257),[5],3),((7,1),[6,7],5),((7,257),[5],3)]
  | 10 => [((2,1),[3],1),((3,1),[3],2),((3,2),[3],1),((4,1),[3],2),((4,2),[3],1),((5,2),[3],1),((5,3),[3],1),((6,2),[3],2),((6,3),[3],1),((6,4),[3],1),((9,4),[3],1),((10,4),[3],1)]
  | 11 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,2),[6],1),((4,1),[6,7],3),((4,2),[6],1),((5,1),[6,7],3),((5,2),[6],1),((6,1),[6,7],4),((6,2),[6],2),((9,2),[6],3),((10,2),[6],3)]
  | 12 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,257),[5],1),((4,1),[6,7],3),((4,257),[5],1),((5,1),[6,7],3),((5,257),[5],2),((6,1),[6,7],4),((6,257),[5],3)]
  | 13 => [((2,1),[3],1),((3,1),[3],2),((3,2),[3],1),((6,2),[3],2),((6,3),[3],1),((6,4),[3],1),((9,4),[3],1),((10,4),[3],1)]
  | 14 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,2),[6],1),((6,1),[6,7],4),((6,2),[6],2),((9,2),[6],3),((10,2),[6],3)]
  | 15 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,257),[5],1),((6,1),[6,7],4),((6,257),[5],3)]
  | 16 => [((2,1),[5,8],1),((3,1),[5,8],2),((3,65537),[4],1),((6,1),[5,8],4),((6,65537),[4],3)]
  | 17 => [((3,1),[3],2),((3,2),[3],1),((6,2),[3],2),((6,3),[3],1),((6,4),[3],1)]
  | 18 => [((3,1),[6,7],2),((3,2),[6],1),((6,1),[6,7],4),((6,2),[6],2)]
  | 19 => [((3,1),[6,7],2),((3,257),[5],1),((6,1),[6,7],4),((6,257),[5],3)]
  | 20 => [((3,1),[5,8],2),((3,65537),[4],1),((6,1),[5,8],4),((6,65537),[4],3)]
  | 21 => [((3,1),[3],2),((3,2),[3],1)]
  | 22 => [((3,1),[6,7],2),((3,2),[6],1)]
  | 23 => [((3,1),[6,7],2),((3,257),[5],1)]
  | 24 => [((3,1),[5,8],2),((3,65537),[4],1)]
  | 25 => [((2,1),[3],1),((3,1),[2,3],2),((3,2),[2,3],1),((3,257),[3],1),((4,1),[2,3],2),((4,2),[2,3],1),((4,257),[3],1),((5,2),[2,3],2),((5,3),[3],1),((5,258),[3],1),((6,2),[2,3],3),((6,3),[3],2),((6,4),[3],1),((6,258),[3],1),((6,259),[3],1),((7,3),[2,3],1),((7,4),[3],1),((7,259),[3],1),((8,4),[3],1),((8,260),[3],1)]
  | 26 => [((2,1),[4],1),((2,16),[3],1),((2,256),[2],1),((3,1),[3,4],2),((3,16),[3],2),((3,17),[3],1),((3,256),[2,3],2),((3,257),[2,3],1),((3,272),[2],1),((3,512),[2],1),((4,1),[3,4],3),((4,16),[3],3),((4,17),[3],2),((4,256),[2,3],3),((4,257),[2,3],1),((4,272),[2],1),((4,512),[2],1),((5,17),[3],3),((5,257),[2,3],2),((5,272),[3],2),((5,273),[3],1),((5,512),[2],1),((5,513),[2],1),((5,528),[2],1),((5,768),[2],1),((6,273),[3],2),((6,513),[2],1),((6,528),[2],1),((6,529),[2],1),((6,768),[2],1),((6,769),[2],1),((6,784),[2],1),((7,273),[2,3],1),((7,513),[2],1),((7,528),[2],1),((7,529),[2],1),((7,768),[2],1),((7,769),[2],1),((7,784),[2],1),((8,529),[2],1),((8,769),[2],1),((8,784),[2],1),((8,785),[2],1),((9,785),[3],1)]
  | 27 => [((2,16),[3],1),((3,16),[3,4],2),((3,17),[3],1),((3,32),[3],1),((4,16),[3,4],3),((4,17),[3],1),((4,32),[3],1),((5,16),[3,4],4),((5,17),[3,4],3),((5,32),[3],1),((5,33),[3],1),((5,48),[3],1),((6,32),[3],2),((6,33),[3],1),((6,48),[3],1),((6,49),[3],1),((7,32),[3],2),((7,33),[3],1),((7,48),[3],1),((7,49),[3],1),((8,48),[3],1),((8,49),[3],1)]
  | 28 => [((2,1),[3,4],1),((2,16),[2,3],1),((3,1),[3,4],2),((3,2),[3],1),((3,16),[2,3],2),((3,17),[2,3],1),((3,32),[2],1),((4,1),[3,4],3),((4,2),[3],2),((4,16),[2,3],2),((4,17),[2,3],1),((4,32),[2],1),((5,2),[3],3),((5,3),[3],1),((5,17),[2,3],2),((5,18),[3],1),((5,32),[2,4],1),((5,33),[2],1),((6,3),[3],1),((6,18),[3],2),((6,19),[3],1),((6,33),[2],1),((6,34),[2],1),((7,19),[3],1),((7,34),[2],1),((8,19),[3],1),((8,34),[2],1),((8,35),[2],1)]
  | 29 => [((2,1),[2,3],1),((3,1),[2,3],2),((3,2),[2,3],1),((3,257),[3],1),((4,1),[2,3],2),((4,2),[2,3],1),((4,257),[3],1),((5,2),[2,3],2),((5,3),[3],1),((5,258),[3],1),((6,2),[2,3],3),((6,3),[3],2),((6,4),[3],1),((6,258),[3],1),((6,259),[3],1),((7,3),[2,3],1),((7,4),[3],1),((7,259),[3],1),((8,4),[3],1),((8,260),[3],1)]
  | 30 => [((2,1),[3,4],1),((2,256),[2],1),((3,1),[3,4],2),((3,17),[3],1),((3,256),[2,3],2),((3,257),[2,3],1),((3,272),[2],1),((3,512),[2],1),((4,1),[3,4],3),((4,17),[3],2),((4,256),[2,3],3),((4,257),[2,3],1),((4,272),[2],1),((4,512),[2],1),((5,257),[2,3],2),((5,273),[3],1),((5,512),[2],1),((5,513),[2],1),((5,528),[2],1),((5,768),[2],1),((6,257),[2,3],3),((6,273),[3],2),((6,512),[2],2),((6,513),[2],1),((6,528),[2],1),((6,529),[2],1),((6,768),[2],1),((6,769),[2],1),((6,784),[2],1),((7,513),[2],1),((7,529),[2],1),((7,768),[2],1),((7,769),[2],1),((7,784),[2],1),((8,769),[2],1),((8,785),[2],1)]
  | 31 => [((2,16),[3],1),((3,16),[3,4],2),((3,17),[3],1),((3,32),[3],1),((4,16),[3,4],3),((4,17),[3],1),((4,32),[3],1),((5,16),[3,4],4),((5,17),[3,4],3),((5,32),[3],1),((5,33),[3],1),((5,48),[3],1),((6,32),[3],2),((6,33),[3],1),((6,48),[3],1),((6,49),[3],1),((7,32),[3],2),((7,33),[3],1),((7,48),[3],1),((7,49),[3],1),((8,48),[3],1),((8,49),[3],1)]
  | 32 => [((2,4096),[2],1),((3,4096),[2],2),((3,4097),[2],1),((3,8192),[2],1),((4,4096),[2],2),((4,4097),[2],1),((4,8192),[2],1),((5,8192),[2],1),((5,8193),[2],1),((5,12288),[2],1),((6,8192),[2],2),((6,8193),[2],1),((6,12288),[2],1),((6,12289),[2],1),((6,16384),[2],1),((7,8192),[2],2),((7,8193),[2],1),((7,12288),[2],1),((7,12289),[2],1),((7,16384),[2],1),((8,16384),[2],1),((8,16385),[2],1)]
  | 33 => [((2,1),[5,6],1),((3,1),[4,5,6],2),((3,2),[5],1),((3,257),[3],1),((4,1),[4,5,6],3),((4,2),[5],1),((4,257),[3],1),((5,1),[4,5,6],4),((5,2),[4,5],1),((5,257),[3],2),((5,258),[3],1),((6,2),[4,5],2),((6,258),[3],2),((7,2),[4,5],3),((7,258),[3],2)]
  | 34 => [((2,1),[5,6],1),((2,256),[4],1),((3,1),[4,5,6],2),((3,256),[4,7],2),((3,257),[4],1),((3,4097),[3],1),((3,4352),[3],1),((4,1),[4,5,6],3),((4,256),[4,7],3),((4,257),[4],1),((4,4097),[3],1),((4,4352),[3],1),((5,1),[4,5,6],4),((5,256),[4,7],4),((5,257),[4],2),((5,4097),[3],2),((5,4352),[3],2),((5,4353),[3],1),((6,257),[4],3),((6,4353),[3],2),((7,257),[4],4),((7,4353),[3],2),((8,257),[4,6],2),((8,4353),[3],3)]
  | 35 => [((2,1),[7],1),((3,1),[7],2),((3,17),[6],1),((4,1),[7],2),((4,17),[6],1),((5,1),[7],3),((5,17),[6],2),((6,1),[7],4),((6,17),[6],3),((7,1),[7],5),((7,17),[6],3)]
  | 36 => [((4,1),[3,4],3),((4,2),[3],2),((4,17),[2,3],1),((5,2),[3],3),((5,3),[3],1),((5,18),[3],1),((6,3),[3],1),((6,19),[3],1)]
  | 37 => [((4,1),[2,3],2),((4,2),[2,3],1),((4,257),[3],1),((5,2),[2,3],2),((5,3),[3],1),((5,258),[3],1),((6,2),[2,3],3),((6,3),[3],2),((6,4),[3],1),((6,258),[3],1),((6,259),[3],1)]
  | 38 => [((4,1),[3,4],3),((4,17),[3],2),((4,256),[2,3],3),((4,257),[2,3],1),((4,272),[2],1),((4,512),[2],1),((5,257),[2,3],2),((5,273),[3],1),((5,512),[2],1),((5,513),[2],1),((5,528),[2],1),((5,768),[2],1),((6,257),[2,3],3),((6,273),[3],2),((6,512),[2],2),((6,513),[2],1),((6,528),[2],1),((6,529),[2],1),((6,768),[2],1),((6,769),[2],1),((6,784),[2],1)]
  | 39 => [((4,16),[3,4],3),((4,17),[3],1),((4,32),[3],1),((5,16),[3,4],4),((5,17),[3,4],3),((5,32),[3],1),((5,33),[3],1),((5,48),[3],1),((6,32),[3],2),((6,33),[3],1),((6,48),[3],1),((6,49),[3],1)]
  | 40 => [((4,4096),[2],2),((4,4097),[2],1),((4,8192),[2],1),((5,8192),[2],1),((5,8193),[2],1),((5,12288),[2],1),((6,8192),[2],2),((6,8193),[2],1),((6,12288),[2],1),((6,12289),[2],1),((6,16384),[2],1)]
  | 41 => [((4,16),[4,5,6],3),((4,17),[5],1),((4,32),[4],1),((5,16),[4,5,6],4),((5,17),[4,5],1),((5,32),[4],2),((5,33),[4],1),((6,32),[4],3),((6,33),[4],1)]
  | 42 => [((4,1),[4,5,6],3),((4,2),[5],1),((4,257),[3],1),((5,1),[4,5,6],4),((5,2),[4,5],1),((5,257),[3],2),((5,258),[3],1),((6,2),[4,5],2),((6,258),[3],2)]
  | 43 => [((4,1),[4,5,6],3),((4,257),[4],1),((4,4097),[3],1),((5,1),[4,5,6],4),((5,257),[4],2),((5,4097),[3],2),((5,4353),[3],1)]
  | 44 => [((4,1),[6],2),((4,2),[6],1),((4,1048577),[6],1),((5,1),[6],3),((5,2),[6],1),((5,1048577),[6],2),((5,1048578),[6],1),((6,1),[6],4),((6,2),[6],2),((6,1048577),[6],3),((6,1048578),[6],1)]
  | 45 => [((4,1),[4,7],3),((4,65537),[3],1),((5,1),[4,7],4),((5,65537),[3],2),((5,131073),[3],1)]
  | 46 => [((4,16),[6,8],2),((4,17),[6],1),((5,16),[6,8],3),((5,17),[6],2),((6,16),[6,8],4),((6,17),[6],3)]
  | 47 => [((4,1),[6,8],2),((4,4097),[5],1),((5,1),[6,8],3),((5,4097),[5],2),((6,1),[6,8],4),((6,4097),[5],3)]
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
def old (r : List ℕ) := [cost r,45-r.sum] ++ body r
def own (s : ℕ) (ix : List ℕ) := [0,s-ix.sum] ++ ix
def atLevels (ks v : List ℕ) := (ks.map (fun k => v.getD k 0)).sum

/-- The finite incidence conditions for one column in a placement with the most
occupied rows. The last two inequalities are the lower bounds on its singletons. -/
def eligible (p : Plan) (s : ℕ) (ix : List ℕ) : Prop :=
  ix.sum ≤ s ∧ s-ix.sum ≤ 45-p.rows.sum ∧ s-cost p.rows ≤ s-ix.sum ∧
  s*cost p.rows≤(45-s)*(s-ix.sum) ∧ p.limit s < atLevels p.watch (own s ix)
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
  s*(B.getD 0 0) + 45*b*atLevels M h ≤ 45*(h.getD 0 0) + s*b*atLevels M B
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
private theorem check_one (i : ℕ) (hi : i<48) :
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

end ToroidalSide45Numeric

namespace ToroidalSide45Vectors
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide45Hist
open ToroidalSide45Profiles ToroidalSide45Numeric
abbrev K := Fin 45

theorem level_vanish {t : K → ℕ} {k : ℕ} (small : ∀ y,t y < k) :
    (level t k).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have equ := (mem_filter.mp hy).2
  exact (small y).ne equ

theorem old_at (t : K → ℕ) (r : List ℕ)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ t y)).toList.map t))
    (total : (∑ y,t y)=45) (ex : cost r=(level t 0).card)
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

end ToroidalSide45Vectors

namespace ToroidalSide45Returned
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide45Hist ToroidalSide45Vectors
open ToroidalSide45Profiles
namespace N
export ToroidalSide45Numeric (body old own atLevels base after shape bounds score witness target Plan)
end N
abbrev K := Fin 45

def hitvec (q : ℕ) (f : K→ℕ) (S : Finset K) (t : K) :=
  tab q (fun k => hits (level f k) S t)

theorem base_at (r : List ℕ) (A : K → Finset K) (v : K→K) (c : K)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ load A v y)).toList.map (load A v)))
    (total : (∑y, load A v y)=45) (ex : cost r=(level (load A v) 0).card)
    (pos : 1 ≤ r.headD 0) (cap : ∀y,load A v y ≤ r.headD 0) (k : ℕ) :
    (N.base r (A c).card (ix r A v c)).getD k 0=(level (ToroidalSide40Reshift.base A v c) k).card := by
  have ol := old_at _ r order total ex cap
  have ow := own_at r A v c pos cap
  have size : (N.old r).length=r.headD 0+1 := by
    simp only [ToroidalSide45Numeric.old,ToroidalSide45Numeric.body,List.length_append,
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
    unfold ToroidalSide45Numeric.atLevels
    simp_rw [hv]
    rw [←List.sum_toFinset _ nodup]
    exact hits_levels _ _ _ _
  have bU : N.atLevels M B=U.card := by
    unfold ToroidalSide45Numeric.atLevels
    simp_rw [base_ok]
    rw [←List.sum_toFinset _ nodup]
    exact card_levels _ _
  refine ⟨t,?_⟩
  change S.card*B.getD 0 0+45*b*N.atLevels M h ≤ 45*h.getD 0 0+S.card*b*N.atLevels M B
  rw [base_ok,hv,hU,bU]
  simpa only [Fintype.card_fin] using score

theorem physical_hits (f : K→ℕ) (S : Finset K) (t : K) (B : List ℕ) (sing : ℕ)
    (cover : ∀y,f y < B.length) (base_ok : ∀k,B.getD k 0=(level f k).card)
    (empty_hits : hits (level f 0) S t ≤ sing) :
    hitvec B.length f S t∈ToroidalSide45Numeric.vectors (N.bounds B sing) S.card := by
  have h := ToroidalSide45Numeric.mem_vectors_map (List.range B.length) (fun k=>hits (level f k) S t)
    (fun k=>if k=0 then min sing (B.getD k 0) else B.getD k 0) (by
      intro k hk
      have less : hits (level f k) S t ≤ B.getD k 0 := (card_filter_le _ _).trans (base_ok k).ge
      split
      · next eq => subst k; exact Nat.le_min.mpr ⟨empty_hits,less⟩
      · exact less)
  have mass : (hitvec B.length f S t).sum=S.card := (tab_total _ _).trans
    (hits_total _ _ _ _ (fun y => mem_range.mpr (cover y)))
  change hitvec B.length f S t ∈ ToroidalSide45Numeric.vectors (N.bounds B sing) (hitvec B.length f S t).sum at h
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

end ToroidalSide45Returned

namespace ToroidalSide45Reify
open Finset ToroidalSide40Reshift ToroidalSide45Hist
abbrev K := Fin 45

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

theorem shape_sorted (xs : List ℕ) : (ToroidalSide45Numeric.shape xs).Pairwise (·≥·) := expand_sorted xs _

theorem shape_order (xs : List ℕ) (t : K→ℕ) (ok : ∀k,xs.getD k 0=(level t k).card) :
    (ToroidalSide45Numeric.shape xs).Perm ((univ.filter (fun y=>2 ≤ t y)).toList.map t) := by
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

end ToroidalSide45Reify

namespace ToroidalSide45Counts

/-- The bound on the number of empty rows after the listed column sizes. -/
def bound (sizes : List ℕ) : ℕ := sizes.foldl (fun e s => e*(45-s)/45) 45

private def lastFirst (k : ℕ) (l : List ℕ) :=
  l.drop (l.length-k) ++ l.take (l.length-k)

private theorem lastFirst_perm (k : ℕ) (l : List ℕ) : (lastFirst k l).Perm l := by
  simpa only [lastFirst,List.take_append_drop] using
    (List.perm_append_comm (l₁ := l.drop (l.length-k)) (l₂ := l.take (l.length-k)))

/-- These five partitions require a geometric first step. -/
def exceptional : List (List ℕ) := [
  [5,5,5,5,5,5,5,5,5],[5,5,5,5,5,5,5,10],[5,5,5,5,5,10,10],
  [5,5,5,10,10,10],[5,10,10,10,10]]

private def succeeds (l : List ℕ) :=
  decide (bound l.reverse ≤ 13) || decide (bound (lastFirst 3 l.reverse) ≤ 13) ||
    decide (bound (lastFirst 4 l) ≤ 13) || decide (bound (lastFirst 6 l) ≤ 13) ||
    decide (l∈exceptional)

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

/- Each direct kernel reduction covers at most 250 full partitions. -/
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22222222222 : audit 34 2 23 [2,2,2,2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222222222 : audit 35 2 25 [2,2,2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22222222222
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_222222222 : audit 36 2 27 [2,2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2222222222
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22222222 : audit 37 2 29 [2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222222222
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222222 : audit 38 2 31 [2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22222222
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222223 : audit 38 3 30 [3,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_222222 : audit 39 2 33 [2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2222222
  · exact prefix_2222223
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222233 : audit 38 3 29 [3,3,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_222223 : audit 39 3 32 [3,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2222233
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22222 : audit 40 2 35 [2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222222
  · exact prefix_222223
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_222233 : audit 39 3 31 [3,3,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22223 : audit 40 3 34 [3,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222233
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222 : audit 41 2 37 [2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22222
  · exact prefix_22223
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_222333 : audit 39 3 30 [3,3,3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22233 : audit 40 3 33 [3,3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2223 : audit 41 3 36 [3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22233
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2224 : audit 41 4 35 [4,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_222 : audit 42 2 39 [2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2222
  · exact prefix_2223
  · exact prefix_2224
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_223333 : audit 39 3 29 [3,3,3,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22333 : audit 40 3 32 [3,3,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_223333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2233 : audit 41 3 35 [3,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2234 : audit 41 4 34 [4,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_223 : audit 42 3 38 [3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2233
  · exact prefix_2234
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_224 : audit 42 4 37 [4,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22 : audit 43 2 41 [2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222
  · exact prefix_223
  · exact prefix_224
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_23333 : audit 40 3 31 [3,3,3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2333 : audit 41 3 34 [3,3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_23333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_233 : audit 42 3 37 [3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_234 : audit 42 4 36 [4,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_23 : audit 43 3 40 [3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_233
  · exact prefix_234
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_244 : audit 42 4 35 [4,4,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_24 : audit 43 4 39 [4,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_244
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2 : audit 44 2 43 [2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22
  · exact prefix_23
  · exact prefix_24
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_33333 : audit 40 3 30 [3,3,3,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_3333 : audit 41 3 33 [3,3,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_33333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_333 : audit 42 3 36 [3,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_3333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_334 : audit 42 4 35 [4,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_33 : audit 43 3 39 [3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_333
  · exact prefix_334
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_344 : audit 42 4 34 [4,4,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_34 : audit 43 4 38 [4,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_344
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_3 : audit 44 3 42 [3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_33
  · exact prefix_34
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_44 : audit 43 4 37 [4,4]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_4 : audit 44 4 41 [4]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_44
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_5 : audit 44 5 40 [5]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem branch (s : ℕ) (lo : 2 ≤ s) (hi : s ≤ 45) :
    audit 44 s (45-s) [s]=true := by
  interval_cases s
  · exact prefix_2
  · exact prefix_3
  · exact prefix_4
  · exact prefix_5
  all_goals decide +kernel

private theorem audited : audit 45 2 45 [] = true := by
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

/-- Four explicit orders cover every partition apart from five lists containing only fives and tens. -/
theorem choose (l : List ℕ) (sum : l.sum=45) (parts : ∀ x∈l, 2 ≤ x) :
    ∃ o : List ℕ, o.Perm l ∧ (bound o ≤ 13 ∨ o∈exceptional) := by
  let sorted := l.mergeSort (fun a b => decide (a ≤ b))
  have perm : sorted.Perm l := List.mergeSort_perm _ _
  have ss : sorted.sum=45 := perm.sum_eq.trans sum
  have ps (x : ℕ) (hx : x∈sorted) : 2 ≤ x := parts x (perm.mem_iff.mp hx)
  have len : sorted.length ≤ 45 := (List.length_le_sum_of_one_le sorted
    (fun x hx => (by omega : 1 ≤ 2).trans (ps x hx))).trans_eq ss
  have order : sorted.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) l
  have check := audit_complete sorted [] 45 2 len (by decide) ps order (by simpa [ss] using audited)
  change succeeds sorted=true at check
  simp only [succeeds,Bool.or_eq_true,decide_eq_true_eq,or_assoc] at check
  rcases check with h|h|h|h|h
  · exact ⟨_,(List.reverse_perm _).trans perm,Or.inl h⟩
  · exact ⟨_,((lastFirst_perm 3 _).trans (List.reverse_perm _)).trans perm,Or.inl h⟩
  · exact ⟨_,(lastFirst_perm 4 _).trans perm,Or.inl h⟩
  · exact ⟨_,(lastFirst_perm 6 _).trans perm,Or.inl h⟩
  · exact ⟨_,perm,Or.inr h⟩

end ToroidalSide45Counts

namespace ToroidalSide45Numeric
open ToroidalSide45Counts ToroidalSide45Profiles

def Plan.fits (p : Plan) (c r : List ℕ) : Prop :=
  p.width=c.length ∧ p.rows=r ∧ (∀s∈c,s∈p.sizes) ∧ (c.map p.limit).sum < p.demand
instance (p : Plan) (c r : List ℕ) : Decidable (p.fits c r) := by unfold Plan.fits; infer_instance

end ToroidalSide45Numeric

namespace ToroidalSide45Physical
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide45Hist
open ToroidalSide45Vectors ToroidalSide45Returned ToroidalSide45Reify ToroidalSide45Numeric
open ToroidalSide45Profiles
abbrev K := Fin 45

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
    (total : (∑y,load A v y)=45) (C : Finset K) (inside : ∀y,row A univ v y⊆C)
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
  let B := ToroidalSide45Numeric.base r s a
  let f := ToroidalSide40Reshift.base A v c
  have cap (y : K) : load A v y ≤ r.headD 0 := point_upper _ r order sorted (plan_rows p hp).1 _
  have pos : 1 ≤ r.headD 0 := by
    obtain ⟨a,l,e⟩ := List.exists_cons_of_ne_nil (plan_rows p hp).1
    have mem := order.mem_iff.mp (e ▸ List.mem_cons_self : a∈p.rows)
    obtain ⟨y,hy,h⟩ := List.mem_map.mp mem
    have := (mem_filter.mp (mem_toList.mp hy)).2
    change 1 ≤ p.rows.headD 0; rw [e]; change 1 ≤ a; omega
  have full : s=inc A v c 1+a.sum := incidence_mass r A v c pos cap
  have own (k : ℕ) : (ToroidalSide45Numeric.own s a).getD k 0=inc A v c k := own_at r A v c pos cap k
  have single : (level (load A v) 1).card=45-r.sum := singles_count _ r order total
  have lower := singleton_capacity A v c opt
  simp only [Fintype.card_fin] at lower
  have inc1 : inc A v c 1 ≤ 45-r.sum := (inc_le A v c 1).trans_eq single
  have body : a.sum ≤ cost r := body_capacity r A v c order
  have eligible : eligible p s a := by
    refine ⟨by omega,?_,?_,?_,?_⟩
    · change s-a.sum ≤ 45-r.sum; omega
    · change s-cost r ≤ s-a.sum; omega
    · rw [show s-a.sum=inc A v c 1 by omega,ex]; exact lower
    · change p.limit s < (p.watch.map (fun k => (ToroidalSide45Numeric.own s a).getD k 0)).sum
      simp only [own]; exact high
  have accepted := local_shift p hp s colmem a (ix_allowed r A v c order) eligible
  have B_at (k : ℕ) : B.getD k 0=(level f k).card := base_at r A v c order total ex pos cap k
  have Bwide : B.length=r.headD 0+1 := by
    simp only [B,ToroidalSide45Numeric.base,ToroidalSide45Numeric.old,ToroidalSide45Numeric.body,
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

end ToroidalSide45Physical

namespace ToroidalSide45Numeric
open ToroidalSide45Counts ToroidalSide45Profiles

def groupPlans (f w : ℕ) := plans.filter (fun p => decide (p.width=w ∧ cost p.rows=f))

def accepts (p : Plan) (c : List ℕ) :=
  decide ((∀s∈c, s∈p.sizes) ∧ (c.map p.limit).sum < p.demand)

def capable (f w : ℕ) : Bool :=
  decide ((f=12 ∧ w ≤ 15) ∨ (f=13 ∧ w ≤ 9))

def shapes (f : ℕ) := if f=12 then twelve else thirteen

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
theorem rowTable :
    ([12,13].all fun f => (List.range 23).all fun w => !capable f w ||
      (shapes f).all fun r => target w r || (groupPlans f w).any (fun p => decide (p.rows=r)))=true := by
  decide +kernel

/-- Fixed-length sorted partitions. The next part cannot exceed the
remaining sum divided by the number of remaining parts. -/
def colLists : ℕ → ℕ → ℕ → List (List ℕ)
  | 0,_,total => if total=0 then [[]] else []
  | n+1,low,total => (List.range (total/(n+1)+1-low)).flatMap (fun k =>
      (colLists n (low+k) (total-(low+k))).map ((low+k)::·))

theorem under (c : List ℕ) (a : ℕ) (le : ∀k∈c,a ≤ k) : a*c.length ≤ c.sum := by
  induction c with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun k h => le k (by simp [h]))
    have head := le x (by simp)
    simp only [List.length_cons,List.sum_cons,Nat.mul_succ]
    omega

theorem col_mem (c : List ℕ) (low : ℕ) (order : c.Pairwise (·≤·))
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


def orderHints : ℕ → ℕ → List (List ℕ)
  | 12,7 => [[6,0,5,3,4,1,2],[6,0,4,1,2,5,3],[5,6,0,1,2,3,4],[6,2,3,4,1,5,0],[0,6,5,4,3,2,1],[6,0,1,2,3,4,5]]
  | 12,8 => [[7,0,6,4,3,5,1,2],[7,6,5,1,2,3,4,0],[7,0,1,4,5,2,6,3],[6,7,0,1,2,3,4,5],[7,0,1,2,3,4,5,6]]
  | 12,9 => [[8,4,0,5,7,3,6,1,2],[8,0,1,2,3,4,5,7,6],[7,8,0,1,2,3,4,5,6],[0,8,7,6,5,4,3,2,1],[8,0,1,2,3,4,5,6,7]]
  | 12,10 => [[9,4,0,1,8,5,6,7,2,3],[9,1,7,0,2,3,4,5,8,6],[9,0,1,2,3,4,8,5,6,7],[0,9,8,7,6,5,4,3,2,1],[9,1,2,3,0,4,5,6,7,8],[9,3,4,0,5,6,7,2,8,1],[8,9,0,1,2,3,4,5,6,7]]
  | 12,11 => [[10,5,6,0,1,7,9,4,8,2,3],[10,9,0,1,7,8,6,2,3,4,5],[10,1,2,8,0,3,4,5,6,9,7],[10,2,9,3,4,5,6,7,8,0,1],[10,5,0,1,2,3,7,8,9,6,4],[10,1,2,3,4,0,5,6,7,8,9],[10,0,9,1,2,3,4,5,6,8,7],[8,9,10,0,1,2,3,4,5,6,7]]
  | 12,12 => [[11,5,10,0,1,2,8,6,7,9,3,4],[11,8,0,1,2,3,4,9,10,5,6,7],[11,5,6,7,0,1,8,2,3,4,9,10],[11,9,1,10,2,0,3,4,5,6,7,8],[9,10,1,2,3,4,0,5,6,7,8,11],[8,7,6,5,4,3,2,1,0,11,10,9],[11,0,1,2,9,3,4,5,6,7,10,8],[11,0,1,10,2,3,4,5,6,7,9,8]]
  | 12,13 => [[10,11,5,0,1,2,3,6,12,7,8,9,4],[12,9,3,4,10,0,5,6,7,8,11,1,2],[12,11,0,1,2,3,10,9,4,5,6,7,8],[12,8,7,9,0,1,10,11,6,2,3,4,5],[11,0,1,2,3,12,4,5,6,7,8,9,10],[11,1,2,3,4,5,6,0,7,8,9,10,12],[12,1,2,3,4,5,6,7,8,9,10,11,0],[9,10,11,12,0,1,2,3,4,5,6,7,8],[9,8,7,6,5,4,3,2,1,0,12,11,10],[12,10,1,2,11,3,4,5,6,7,8,9,0]]
  | 12,14 => [[13,11,7,0,1,2,3,12,8,9,10,4,5,6],[12,13,9,4,0,1,2,5,6,7,8,10,11,3],[11,12,0,1,2,3,4,5,10,13,6,7,8,9],[13,1,2,3,4,5,6,7,8,9,10,11,12,0],[10,11,1,2,3,4,5,0,6,7,8,9,12,13]]
  | 12,15 => [[13,14,8,9,0,1,2,10,11,12,3,4,5,6,7],[11,12,4,5,6,0,1,2,7,8,9,10,13,14,3],[0,14,13,12,11,10,9,8,7,6,5,4,3,2,1]]
  | 12,16 => [[15,13,7,8,0,1,2,3,9,10,11,12,14,4,5,6],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,0,1]]
  | 12,17 => [[15,16,8,9,10,0,1,2,11,12,13,14,3,4,5,6,7]]
  | 12,18 => [[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,0,1]]
  | 12,19 => [[2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,0,1]]
  | 12,20 => [[0,1,2,3,4,5,6,7,8,9,10,11,19,17,18,12,13,14,15,16]]
  | 12,21 => [[0,1,2,3,4,5,6,7,8,9,10,11,18,19,20,12,13,14,15,16,17]]
  | 12,22 => [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]]
  | 13,7 => [[6,5,4,2,1,3,0],[6,3,0,5,4,1,2],[5,6,0,1,2,3,4],[4,5,0,6,2,3,1],[4,5,6,0,1,2,3]]
  | 13,8 => [[7,5,3,0,6,2,4,1],[7,0,5,6,4,1,2,3],[6,7,2,0,3,4,5,1],[5,6,7,0,1,2,3,4],[5,6,7,4,3,0,1,2],[6,5,4,3,2,1,0,7],[6,7,0,1,2,3,4,5],[6,7,2,0,3,4,1,5],[4,5,6,7,0,1,2,3],[7,1,2,3,4,5,0,6]]
  | 13,9 => [[8,3,1,4,0,5,6,2,7],[8,7,0,1,2,4,5,6,3],[8,4,7,5,6,3,0,1,2],[8,4,5,6,0,1,2,7,3],[8,2,3,4,0,5,6,7,1],[7,6,5,4,3,2,1,0,8],[6,7,1,2,3,4,5,8,0],[7,8,1,2,3,4,5,0,6],[0,8,7,6,5,4,3,2,1]]
  | 13,10 => [[9,8,0,1,6,7,5,2,3,4],[7,6,2,9,5,8,3,4,0,1],[8,6,9,2,3,7,4,1,5,0],[0,9,8,7,6,5,4,3,2,1],[2,3,4,5,6,0,7,8,1,9],[1,2,3,4,5,6,7,8,9,0],[5,6,7,0,1,2,8,9,3,4]]
  | 13,11 => [[10,7,2,8,0,4,9,3,5,6,1],[10,7,8,0,1,9,6,5,2,3,4],[6,7,3,1,8,0,9,10,2,4,5],[0,10,9,8,7,6,5,4,3,2,1]]
  | 13,12 => [[11,9,0,1,2,3,10,8,4,5,6,7],[0,11,10,9,8,7,6,5,4,3,2,1],[3,2,1,0,11,10,9,8,7,6,5,4]]
  | 13,13 => [[11,12,0,1,2,3,9,10,8,4,5,6,7],[0,12,11,10,9,8,7,6,5,4,3,2,1]]
  | 13,14 => [[11,12,8,0,1,2,3,4,13,6,7,9,10,5]]
  | 13,15 => [[11,12,13,0,1,2,3,4,5,14,6,7,8,9,10]]
  | 13,16 => [[4,5,6,7,8,9,10,0,1,11,12,13,14,15,2,3]]
  | 13,17 => [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]]
  | 13,18 => [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]]
  | 13,19 => [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]]
  | 13,20 => [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]]
  | 13,21 => [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]]
  | 13,22 => [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]]
  | _,_ => []

def orderByRanks (cols js : List ℕ) := js.map (fun j => cols.getD j 0)
def better (f : ℕ) (c : List ℕ) := (orderHints f c.length).any (fun js =>
  let o := orderByRanks c js
  decide (bound o < f) && decide (o.Perm c))

def which : ℕ → ℕ → List ℕ
  | 12,7 => [0]
  | 12,8 => [1]
  | 12,9 => [2,3]
  | 12,10 => [4,5,6]
  | 12,11 => [7,8,9]
  | 12,12 => [10,11,12]
  | 12,13 => [13,14,15,16]
  | 12,14 => [17,18,19,20]
  | 12,15 => [21,22,23,24]
  | 13,7 => [25,26,27]
  | 13,8 => [28,29,30,31,32,33,34,35]
  | 13,9 => [36,37,38,39,40,41,42,43,44,45,46,47]
  | _,_ => []

def demandOf : ℕ → ℕ
  | 0 => 16
  | 1 => 16
  | 2 => 16
  | 3 => 14
  | 4 => 16
  | 5 => 14
  | 6 => 8
  | 7 => 16
  | 8 => 14
  | 9 => 8
  | 10 => 16
  | 11 => 14
  | 12 => 8
  | 13 => 16
  | 14 => 14
  | 15 => 8
  | 16 => 9
  | 17 => 16
  | 18 => 14
  | 19 => 8
  | 20 => 9
  | 21 => 16
  | 22 => 14
  | 23 => 8
  | 24 => 9
  | 25 => 16
  | 26 => 18
  | 27 => 12
  | 28 => 18
  | 29 => 16
  | 30 => 14
  | 31 => 12
  | 32 => 12
  | 33 => 12
  | 34 => 12
  | 35 => 8
  | 36 => 12
  | 37 => 16
  | 38 => 14
  | 39 => 12
  | 40 => 12
  | 41 => 10
  | 42 => 12
  | 43 => 7
  | 44 => 14
  | 45 => 8
  | 46 => 7
  | 47 => 9
  | _ => 0

def charge : ℕ → ℕ → ℕ
  | 0,x => if x<2 then 16 else if x<5 then 0 else if x<9 then 1 else if x<11 then 3 else if x<20 then 4 else 16
  | 1,x => if x<2 then 16 else if x<5 then 0 else if x<9 then 1 else if x<11 then 3 else if x<19 then 4 else 16
  | 2,x => if x<2 then 16 else if x<5 then 0 else if x<9 then 1 else if x<11 then 3 else if x<17 then 4 else if x<18 then 16 else if x<19 then 4 else 16
  | 3,x => if x<2 then 14 else if x<9 then 0 else if x<11 then 1 else if x<17 then 2 else if x<18 then 14 else if x<19 then 2 else 14
  | 4,x => if x<2 then 16 else if x<5 then 0 else if x<9 then 1 else if x<11 then 3 else if x<14 then 4 else if x<15 then 16 else if x<17 then 4 else if x<18 then 16 else if x<19 then 4 else 16
  | 5,x => if x<2 then 14 else if x<8 then 0 else if x<11 then 1 else if x<14 then 2 else if x<15 then 14 else if x<17 then 2 else if x<18 then 14 else if x<19 then 2 else 14
  | 6,x => if x<2 then 8 else if x<8 then 0 else if x<14 then 1 else if x<15 then 8 else if x<17 then 1 else if x<18 then 8 else if x<19 then 1 else 8
  | 7,x => if x<2 then 16 else if x<5 then 0 else if x<9 then 1 else if x<11 then 3 else if x<12 then 16 else if x<14 then 4 else if x<15 then 16 else if x<17 then 4 else 16
  | 8,x => if x<2 then 14 else if x<8 then 0 else if x<11 then 1 else if x<12 then 14 else if x<14 then 2 else if x<15 then 14 else if x<17 then 2 else 14
  | 9,x => if x<2 then 8 else if x<8 then 0 else if x<11 then 1 else if x<12 then 8 else if x<14 then 1 else if x<15 then 8 else if x<17 then 1 else 8
  | 10,x => if x<2 then 16 else if x<5 then 0 else if x<7 then 1 else if x<9 then 16 else if x<11 then 3 else if x<12 then 16 else if x<14 then 4 else 16
  | 11,x => if x<2 then 14 else if x<7 then 0 else if x<9 then 14 else if x<11 then 1 else if x<12 then 14 else if x<14 then 2 else 14
  | 12,x => if x<2 then 8 else if x<7 then 0 else if x<9 then 8 else if x<11 then 1 else if x<12 then 8 else if x<14 then 1 else 8
  | 13,x => if x<2 then 16 else if x<4 then 0 else if x<6 then 16 else if x<7 then 1 else if x<9 then 16 else if x<11 then 3 else 16
  | 14,x => if x<2 then 14 else if x<4 then 0 else if x<6 then 14 else if x<7 then 0 else if x<9 then 14 else if x<11 then 1 else 14
  | 15,x => if x<2 then 8 else if x<4 then 0 else if x<6 then 8 else if x<7 then 0 else if x<9 then 8 else if x<11 then 1 else 8
  | 16,x => if x<2 then 9 else if x<4 then 0 else if x<6 then 9 else if x<7 then 0 else if x<9 then 9 else if x<11 then 1 else 9
  | 17,x => if x<3 then 16 else if x<4 then 0 else if x<6 then 16 else if x<7 then 1 else 16
  | 18,x => if x<3 then 14 else if x<4 then 0 else if x<6 then 14 else if x<7 then 0 else 14
  | 19,x => if x<3 then 8 else if x<4 then 0 else if x<6 then 8 else if x<7 then 0 else 8
  | 20,x => if x<3 then 9 else if x<4 then 0 else if x<6 then 9 else if x<7 then 0 else 9
  | 21,x => if x<3 then 16 else if x<4 then 0 else 16
  | 22,x => if x<3 then 14 else if x<4 then 0 else 14
  | 23,x => if x<3 then 8 else if x<4 then 0 else 8
  | 24,x => if x<3 then 9 else if x<4 then 0 else 9
  | 25,x => if x<2 then 16 else if x<5 then 0 else if x<7 then 1 else if x<8 then 2 else if x<9 then 3 else if x<16 then 4 else 16
  | 26,x => if x<2 then 18 else if x<5 then 0 else if x<6 then 1 else if x<8 then 2 else if x<9 then 3 else if x<10 then 4 else if x<16 then 5 else 18
  | 27,x => if x<2 then 12 else if x<6 then 0 else if x<8 then 1 else if x<9 then 2 else if x<16 then 3 else 12
  | 28,x => if x<2 then 18 else if x<5 then 0 else if x<6 then 1 else if x<7 then 2 else if x<9 then 3 else if x<12 then 5 else 18
  | 29,x => if x<2 then 16 else if x<5 then 0 else if x<7 then 1 else if x<8 then 2 else if x<9 then 3 else if x<12 then 4 else 16
  | 30,x => if x<2 then 14 else if x<5 then 0 else if x<7 then 1 else if x<8 then 2 else if x<9 then 3 else if x<12 then 4 else 14
  | 31,x => if x<2 then 12 else if x<6 then 0 else if x<8 then 1 else if x<9 then 2 else if x<12 then 3 else 12
  | 32,x => if x<2 then 12 else if x<5 then 0 else if x<8 then 1 else if x<9 then 3 else if x<12 then 4 else 12
  | 33,x => if x<2 then 12 else if x<6 then 0 else if x<8 then 1 else if x<12 then 2 else 12
  | 34,x => if x<2 then 12 else if x<6 then 0 else if x<9 then 1 else if x<12 then 2 else 12
  | 35,x => if x<2 then 8 else if x<8 then 0 else if x<12 then 1 else 8
  | 36,x => if x<4 then 12 else if x<5 then 0 else if x<6 then 1 else if x<7 then 2 else 12
  | 37,x => if x<4 then 16 else if x<5 then 0 else if x<7 then 1 else 16
  | 38,x => if x<4 then 14 else if x<5 then 0 else if x<7 then 1 else 14
  | 39,x => if x<4 then 12 else if x<6 then 0 else if x<7 then 1 else 12
  | 40,x => if x<4 then 12 else if x<5 then 0 else if x<7 then 1 else 12
  | 41,x => if x<4 then 10 else if x<6 then 0 else if x<7 then 1 else 10
  | 42,x => if x<4 then 12 else if x<6 then 0 else if x<7 then 1 else 12
  | 43,x => if x<4 then 7 else if x<6 then 0 else if x<7 then 1 else 7
  | 44,x => if x<4 then 14 else if x<7 then 0 else 14
  | 45,x => if x<4 then 8 else if x<6 then 0 else if x<7 then 1 else 8
  | 46,x => if x<4 then 7 else if x<7 then 0 else 7
  | 47,x => if x<4 then 9 else if x<7 then 0 else 9
  | _,_ => 0

def fast (f w : ℕ) (c : List ℕ) := (which f w).all fun i =>
  decide ((c.map (charge i)).sum < demandOf i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem tariffTable : ([12,13].all fun f => (List.range 23).all fun w =>
  (groupPlans f w).all fun p => decide (p.id∈which f w ∧ demandOf p.id=p.demand) &&
    (List.range 46).all fun a => decide (charge p.id a=if a∈p.sizes then p.limit a else p.demand))=true := by
  decide +kernel

theorem fast_sound {f w : ℕ} (hf : f∈[12,13]) (hw : w<23) (c : List ℕ) (mass : c.sum=45)
    (passed : fast f w c=true) (p : Plan) (mem : p∈groupPlans f w) : accepts p c=true := by
  have table := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp tariffTable f hf) w (List.mem_range.mpr hw)) p mem
  obtain ⟨head,legs⟩ := Bool.and_eq_true_iff.mp table
  obtain ⟨idx,demand⟩ := of_decide_eq_true head
  have sum := of_decide_eq_true (List.all_eq_true.mp passed p.id idx)
  rw [demand] at sum
  have values (a : ℕ) (ha : a∈c) : charge p.id a=if a∈p.sizes then p.limit a else p.demand := by
    have hi := List.le_sum_of_mem ha
    exact of_decide_eq_true (List.all_eq_true.mp legs a (List.mem_range.mpr (by omega)))
  have domain (a : ℕ) (ha : a∈c) : a∈p.sizes := by
    by_contra fail
    have hm : charge p.id a ∈ c.map (charge p.id) := List.mem_map.mpr ⟨a,ha,rfl⟩
    have le := List.le_sum_of_mem
       (show charge p.id a∈c.map (charge p.id) from hm)
    rw [values a ha,if_neg fail] at le
    omega
  have eq : c.map (charge p.id)=c.map p.limit :=
    List.map_congr_left (fun a ha => (values a ha).trans (if_pos (domain a ha)))
  exact decide_eq_true ⟨domain,eq ▸ sum⟩

def valid (f : ℕ) (c : List ℕ) :=
  better f c || (capable f c.length && fast f c.length c)

def both (c : List ℕ) := valid 12 c && valid 13 c

theorem splitColumn {n low total : ℕ} {p : List ℕ → Bool}
    (ok : ∀k, k < total/(n+1)+1-low →
      ((colLists n (low+k) (total-(low+k))).all (fun tail => p ((low+k)::tail)))=true) :
    ((colLists (n+1) low total).all p)=true := by
  rw [colLists]
  simp only [List.all_flatMap,List.all_map,Function.comp_def]
  exact List.all_eq_true.mpr (fun k hk => ok k (List.mem_range.mp hk))

end ToroidalSide45Numeric

namespace ToroidalSide45Numeric
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2 : ((colLists 4 2 39).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_3 : ((colLists 4 3 38).all (fun tail => both (2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_4 : ((colLists 4 4 37).all (fun tail => both (2::2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2 : ((colLists 5 2 41).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact coverage7_2_2_2
  · exact coverage7_2_2_3
  · exact coverage7_2_2_4
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_3 : ((colLists 4 3 37).all (fun tail => both (2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_4 : ((colLists 4 4 36).all (fun tail => both (2::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3 : ((colLists 5 3 40).all (fun tail => both (2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact coverage7_2_3_3
  · exact coverage7_2_3_4
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_4 : ((colLists 5 4 39).all (fun tail => both (2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2 : ((colLists 6 2 43).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact coverage7_2_2
  · exact coverage7_2_3
  · exact coverage7_2_4
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3_3 : ((colLists 4 3 36).all (fun tail => both (3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3 : ((colLists 5 3 39).all (fun tail => both (3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage7_3_3_3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_4 : ((colLists 5 4 38).all (fun tail => both (3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3 : ((colLists 6 3 42).all (fun tail => both (3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage7_3_3
  · exact coverage7_3_4
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_4_4 : ((colLists 5 4 37).all (fun tail => both (4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_4 : ((colLists 6 4 41).all (fun tail => both (4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage7_4_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage7 : ((colLists 7 2 45).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage7_2
  · exact coverage7_3
  · exact coverage7_4
  · decide +kernel
  · decide +kernel

end ToroidalSide45Numeric

namespace ToroidalSide45Numeric
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_2 : ((colLists 4 2 37).all (fun tail => both (2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_3 : ((colLists 4 3 36).all (fun tail => both (2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2 : ((colLists 5 2 39).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact coverage8_2_2_2_2
  · exact coverage8_2_2_2_3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_3_3 : ((colLists 4 3 35).all (fun tail => both (2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_3 : ((colLists 5 3 38).all (fun tail => both (2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage8_2_2_3_3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_4 : ((colLists 5 4 37).all (fun tail => both (2::2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2 : ((colLists 6 2 41).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage8_2_2_2
  · exact coverage8_2_2_3
  · exact coverage8_2_2_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_3_3 : ((colLists 4 3 34).all (fun tail => both (2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_3 : ((colLists 5 3 37).all (fun tail => both (2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage8_2_3_3_3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_4 : ((colLists 5 4 36).all (fun tail => both (2::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3 : ((colLists 6 3 40).all (fun tail => both (2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage8_2_3_3
  · exact coverage8_2_3_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_4 : ((colLists 6 4 39).all (fun tail => both (2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2 : ((colLists 7 2 43).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage8_2_2
  · exact coverage8_2_3
  · exact coverage8_2_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3_3_3 : ((colLists 4 3 33).all (fun tail => both (3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3_3 : ((colLists 5 3 36).all (fun tail => both (3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage8_3_3_3_3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3 : ((colLists 6 3 39).all (fun tail => both (3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage8_3_3_3
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3 : ((colLists 7 3 42).all (fun tail => both (3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage8_3_3
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage8 : ((colLists 8 2 45).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage8_2
  · exact coverage8_3
  · decide +kernel
  · decide +kernel

end ToroidalSide45Numeric

namespace ToroidalSide45Numeric
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_2 : ((colLists 4 2 35).all (fun tail => both (2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_3 : ((colLists 4 3 34).all (fun tail => both (2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2 : ((colLists 5 2 37).all (fun tail => both (2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact coverage9_2_2_2_2_2
  · exact coverage9_2_2_2_2_3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_3_3 : ((colLists 4 3 33).all (fun tail => both (2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_3 : ((colLists 5 3 36).all (fun tail => both (2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage9_2_2_2_3_3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2 : ((colLists 6 2 39).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage9_2_2_2_2
  · exact coverage9_2_2_2_3
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_3_3_3 : ((colLists 4 3 32).all (fun tail => both (2::2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_3_3 : ((colLists 5 3 35).all (fun tail => both (2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage9_2_2_3_3_3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_3 : ((colLists 6 3 38).all (fun tail => both (2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage9_2_2_3_3
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2 : ((colLists 7 2 41).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage9_2_2_2
  · exact coverage9_2_2_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_3_3_3 : ((colLists 5 3 34).all (fun tail => both (2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_3_3 : ((colLists 6 3 37).all (fun tail => both (2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage9_2_3_3_3
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_3 : ((colLists 7 3 40).all (fun tail => both (2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage9_2_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2 : ((colLists 8 2 43).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage9_2_2
  · exact coverage9_2_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3_3_3_3 : ((colLists 5 3 33).all (fun tail => both (3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3_3_3 : ((colLists 6 3 36).all (fun tail => both (3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage9_3_3_3_3
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3_3 : ((colLists 7 3 39).all (fun tail => both (3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage9_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3 : ((colLists 8 3 42).all (fun tail => both (3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage9_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage9 : ((colLists 9 2 45).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage9_2
  · exact coverage9_3
  · decide +kernel
  · decide +kernel

end ToroidalSide45Numeric

namespace ToroidalSide45Numeric
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_2 : ((colLists 4 2 33).all (fun tail => both (2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_3 : ((colLists 4 3 32).all (fun tail => both (2::2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2 : ((colLists 5 2 35).all (fun tail => both (2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact coverage10_2_2_2_2_2_2
  · exact coverage10_2_2_2_2_2_3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_3 : ((colLists 5 3 34).all (fun tail => both (2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2 : ((colLists 6 2 37).all (fun tail => both (2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage10_2_2_2_2_2
  · exact coverage10_2_2_2_2_3
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_3_3 : ((colLists 5 3 33).all (fun tail => both (2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_3 : ((colLists 6 3 36).all (fun tail => both (2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage10_2_2_2_3_3
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2 : ((colLists 7 2 39).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage10_2_2_2_2
  · exact coverage10_2_2_2_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_3_3_3 : ((colLists 5 3 32).all (fun tail => both (2::2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_3_3 : ((colLists 6 3 35).all (fun tail => both (2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage10_2_2_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_3 : ((colLists 7 3 38).all (fun tail => both (2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage10_2_2_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2 : ((colLists 8 2 41).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage10_2_2_2
  · exact coverage10_2_2_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_3_3_3_3 : ((colLists 5 3 31).all (fun tail => both (2::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_3_3_3 : ((colLists 6 3 34).all (fun tail => both (2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage10_2_3_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_3_3 : ((colLists 7 3 37).all (fun tail => both (2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage10_2_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_3 : ((colLists 8 3 40).all (fun tail => both (2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage10_2_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2 : ((colLists 9 2 43).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage10_2_2
  · exact coverage10_2_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_3_3_3_3 : ((colLists 6 3 33).all (fun tail => both (3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_3_3_3 : ((colLists 7 3 36).all (fun tail => both (3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage10_3_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_3_3 : ((colLists 8 3 39).all (fun tail => both (3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage10_3_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_3 : ((colLists 9 3 42).all (fun tail => both (3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage10_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage10 : ((colLists 10 2 45).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage10_2
  · exact coverage10_3
  · decide +kernel

end ToroidalSide45Numeric

namespace ToroidalSide45Numeric
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_2_2 : ((colLists 4 2 31).all (fun tail => both (2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_2 : ((colLists 5 2 33).all (fun tail => both (2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage11_2_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_3 : ((colLists 5 3 32).all (fun tail => both (2::2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2 : ((colLists 6 2 35).all (fun tail => both (2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage11_2_2_2_2_2_2
  · exact coverage11_2_2_2_2_2_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_3_3 : ((colLists 5 3 31).all (fun tail => both (2::2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_3 : ((colLists 6 3 34).all (fun tail => both (2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage11_2_2_2_2_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2 : ((colLists 7 2 37).all (fun tail => both (2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage11_2_2_2_2_2
  · exact coverage11_2_2_2_2_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_3_3 : ((colLists 6 3 33).all (fun tail => both (2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_3 : ((colLists 7 3 36).all (fun tail => both (2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage11_2_2_2_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2 : ((colLists 8 2 39).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage11_2_2_2_2
  · exact coverage11_2_2_2_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_3_3 : ((colLists 7 3 35).all (fun tail => both (2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_3 : ((colLists 8 3 38).all (fun tail => both (2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage11_2_2_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2 : ((colLists 9 2 41).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage11_2_2_2
  · exact coverage11_2_2_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2 : ((colLists 10 2 43).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage11_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage11 : ((colLists 11 2 45).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage11_2
  · decide +kernel
  · decide +kernel

end ToroidalSide45Numeric

namespace ToroidalSide45Numeric
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2_2_2 : ((colLists 4 2 29).all (fun tail => both (2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2_2 : ((colLists 5 2 31).all (fun tail => both (2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage12_2_2_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2 : ((colLists 6 2 33).all (fun tail => both (2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage12_2_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2 : ((colLists 7 2 35).all (fun tail => both (2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage12_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2 : ((colLists 8 2 37).all (fun tail => both (2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage12_2_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2 : ((colLists 9 2 39).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage12_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2 : ((colLists 10 2 41).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage12_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2 : ((colLists 11 2 43).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage12_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage12 : ((colLists 12 2 45).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage12_2
  · decide +kernel

end ToroidalSide45Numeric

namespace ToroidalSide45Numeric
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_2_2_2 : ((colLists 5 2 29).all (fun tail => both (2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_2_2 : ((colLists 6 2 31).all (fun tail => both (2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage13_2_2_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_2 : ((colLists 7 2 33).all (fun tail => both (2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage13_2_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2 : ((colLists 8 2 35).all (fun tail => both (2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage13_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2 : ((colLists 9 2 37).all (fun tail => both (2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage13_2_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2 : ((colLists 10 2 39).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage13_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2 : ((colLists 11 2 41).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage13_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2 : ((colLists 12 2 43).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage13_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage13 : ((colLists 13 2 45).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage13_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2_2_2_2 : ((colLists 5 2 27).all (fun tail => both (2::2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2_2_2 : ((colLists 6 2 29).all (fun tail => both (2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage14_2_2_2_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2_2 : ((colLists 7 2 31).all (fun tail => both (2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage14_2_2_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2 : ((colLists 8 2 33).all (fun tail => both (2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage14_2_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2 : ((colLists 9 2 35).all (fun tail => both (2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage14_2_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2 : ((colLists 10 2 37).all (fun tail => both (2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage14_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2 : ((colLists 11 2 39).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage14_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2 : ((colLists 12 2 41).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage14_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2 : ((colLists 13 2 43).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage14_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage14 : ((colLists 14 2 45).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage14_2
  · decide +kernel

end ToroidalSide45Numeric

namespace ToroidalSide45Numeric
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2_2_2_2_2_2_2 : ((colLists 6 2 27).all (fun tail => both (2::2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2_2_2_2_2_2 : ((colLists 7 2 29).all (fun tail => both (2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage15_2_2_2_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2_2_2_2_2 : ((colLists 8 2 31).all (fun tail => both (2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage15_2_2_2_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2_2_2_2 : ((colLists 9 2 33).all (fun tail => both (2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage15_2_2_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2_2_2 : ((colLists 10 2 35).all (fun tail => both (2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage15_2_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2_2 : ((colLists 11 2 37).all (fun tail => both (2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage15_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2 : ((colLists 12 2 39).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage15_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2 : ((colLists 13 2 41).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage15_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2 : ((colLists 14 2 43).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage15_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage15 : ((colLists 15 2 45).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage15_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage16_2_2_2 : ((colLists 13 2 39).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage16_2_2 : ((colLists 14 2 41).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<1 at hk
  interval_cases k
  · exact coverage16_2_2_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage16_2 : ((colLists 15 2 43).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<1 at hk
  interval_cases k
  · exact coverage16_2_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage16 : ((colLists 16 2 45).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<1 at hk
  interval_cases k
  · exact coverage16_2

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem coverage17 : ((colLists 17 2 45).all (fun tail => both (tail)))=true := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem coverage18 : ((colLists 18 2 45).all (fun tail => both (tail)))=true := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem coverage19 : ((colLists 19 2 45).all (fun tail => both (tail)))=true := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem coverage20 : ((colLists 20 2 45).all (fun tail => both (tail)))=true := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem coverage21 : ((colLists 21 2 45).all (fun tail => both (tail)))=true := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem coverage22 : ((colLists 22 2 45).all (fun tail => both (tail)))=true := by decide +kernel

end ToroidalSide45Numeric

namespace ToroidalSide45Numeric
open ToroidalSide45Counts ToroidalSide45Profiles
private theorem all_widths (w : ℕ) (lo : 7 ≤ w) (hi : w ≤ 22) :
    ((colLists w 2 45).all both)=true := by
  interval_cases w
  · exact coverage7
  · exact coverage8
  · exact coverage9
  · exact coverage10
  · exact coverage11
  · exact coverage12
  · exact coverage13
  · exact coverage14
  · exact coverage15
  · exact coverage16
  · exact coverage17
  · exact coverage18
  · exact coverage19
  · exact coverage20
  · exact coverage21
  · exact coverage22

private theorem cover (c r : List ℕ) (mass : c.sum=45) (parts : ∀a∈c,2 ≤ a)
    (f : ℕ) (hf : f∈[12,13]) (row : r∈shapes f) :
    target c.length r=true ∨ (∃p∈plans,p.fits c r) ∨ ∃o : List ℕ,o.Perm c ∧ bound o < f := by
  let d := c.mergeSort (fun x y => decide (x ≤ y))
  have perm : d.Perm c := List.mergeSort_perm _ _
  have sorted : d.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) c
  have dm := perm.sum_eq.trans mass
  have dp (a : ℕ) (ha : a∈d) := parts a (perm.mem_iff.mp ha)
  have size := under d 2 dp
  have nz : d.length≠0 := by
    intro h
    have e := List.length_eq_zero_iff.mp h
    simp [e] at dm
  have domain : d∈colLists d.length 2 45 := dm ▸ col_mem d 2 sorted dp
  have pair : both d=true := by
    by_cases low : d.length ≤ 6
    · unfold both valid better fast
      generalize e : d.length=w at *
      interval_cases w <;> rfl
    · exact List.all_eq_true.mp (all_widths d.length (by omega) (by omega)) d domain
  obtain ⟨h12,h13⟩ := Bool.and_eq_true_iff.mp pair
  have step : valid f d=true := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl
    · exact h12
    · exact h13
  rcases Bool.or_eq_true_iff.mp step with order|plan
  · obtain ⟨js,_,ok⟩ := List.any_eq_true.mp order
    obtain ⟨bound,per⟩ := Bool.and_eq_true_iff.mp ok
    exact Or.inr (Or.inr ⟨_,(of_decide_eq_true per).trans perm,of_decide_eq_true bound⟩)
  · obtain ⟨cap,all⟩ := Bool.and_eq_true_iff.mp plan
    have t := List.all_eq_true.mp (List.all_eq_true.mp rowTable f hf) d.length (List.mem_range.mpr (by omega))
    simp only [cap,Bool.not_true,Bool.false_or] at t
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp t r row) with yes|used
    · exact Or.inl (perm.length_eq ▸ yes)
    · obtain ⟨p,hp,pr⟩ := List.any_eq_true.mp used
      obtain ⟨mem,matchWidth⟩ := List.mem_filter.mp hp
      obtain ⟨dom,limit⟩ := of_decide_eq_true (fast_sound hf (by omega) d dm all p hp)
      exact Or.inr (Or.inl ⟨p,mem,(of_decide_eq_true matchWidth).1.trans perm.length_eq,
        of_decide_eq_true pr,fun a ha => dom a (perm.mem_iff.mpr ha),(perm.map p.limit).sum_eq ▸ limit⟩)

/-- A minimum-hole arrangement either admits one of the horizontal packings,
a certified change of one column, or a column order with strictly fewer holes. -/
theorem dispatch (c r : List ℕ) (mass : c.sum=45) (parts : ∀a∈c,2 ≤ a)
    (small : ∀a∈r,2 ≤ a) (sorted : r.Pairwise (·≥·)) (budget : cost r ≤ 13) :
    target c.length r=true ∨ (∃p∈plans,p.fits c r) ∨ ∃o : List ℕ,o.Perm c ∧ bound o < cost r := by
  rcases classify r small sorted budget with direct|⟨value,row⟩|⟨value,row⟩
  · exact Or.inl (by simp [target,direct])
  · rw [value]
    exact cover c r mass parts 12 (by decide) row
  · rw [value]
    exact cover c r mass parts 13 (by decide) row

end ToroidalSide45Numeric

namespace ToroidalCoverPrefix
open Finset ToroidalThreeHorizontal ToroidalSide35Empty ToroidalSide38Parity
variable {n : ℕ} [NeZero n]


private theorem rare (A B C : Finset (Fin n)) (p cap : ℕ) (absent : ¬∀d,p ≤ reps A B d)
    (budget : (n+p-1-(A.card+B.card))*(n-C.card)/n ≤ cap) :
    ∃u v w : (Fin n), (((shift A u ∪ shift B v) ∪ shift C w)ᶜ).card ≤ cap := by
  classical
  push Not at absent
  obtain ⟨d,low⟩ := absent
  let P := shift A (-d) ∪ shift B (-(0:(Fin n)))
  have cross := ToroidalSide42Anchors.shared_card A B d 0
  rw [sub_zero] at cross
  have size := card_union_add_card_inter (shift A (-d)) (shift B (-(0:(Fin n))))
  have equalA : (shift A (-d)).card=A.card := card_map _
  have equalB : (shift B (-(0:(Fin n)))).card=B.card := card_map _
  have vacancies : Pᶜ.card ≤ n+p-1-(A.card+B.card) := by
    rw [card_compl,Fintype.card_fin]
    dsimp only [P]
    omega
  obtain ⟨w,more⟩ := one_step Pᶜ C
  have mem_shift (y : (Fin n)) : y∈shift C w ↔ y-w∈C := by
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
  exact ⟨-d,-(0:(Fin n)),w,more.trans ((Nat.div_le_div_right (Nat.mul_le_mul_right _ vacancies)).trans budget)⟩

/-- If some pair of columns has a small intersection, start with that pair.
Otherwise anchor all three at one mark and apply the three-pair count. -/
theorem cover (A B C : Finset (Fin n)) (p q r cap : ℕ)
    (ab : (n+p-1-(A.card+B.card))*(n-C.card)/n ≤ cap)
    (ac : (n+q-1-(A.card+C.card))*(n-B.card)/n ≤ cap)
    (bc : (n+r-1-(B.card+C.card))*(n-A.card)/n ≤ cap)
    (last : n+p+q+r-(A.card+B.card+C.card+1) ≤ cap)
    (budget : (p+1)*(A.card*B.card-p*n)*C.card +
      (q+1)*(A.card*C.card-q*n)*B.card +
      A.card*((r+1)*(B.card*C.card-r*n)) < A.card*B.card*C.card) :
    ∃u v w : (Fin n), (((shift A u∪shift B v)∪shift C w)ᶜ).card ≤ cap := by
  classical
  by_cases pab : ∀d,p ≤ reps A B d
  · by_cases pac : ∀d,q ≤ reps A C d
    · by_cases pbc : ∀d,r ≤ reps B C d
      · obtain ⟨u,v,w,floor⟩ := ToroidalSide42Anchors.aligned A B C p q r pab pac pbc (by simpa only [Fintype.card_fin] using budget)
        exact ⟨u,v,w,by rw [card_compl,Fintype.card_fin]; omega⟩
      · obtain ⟨v,w,u,small⟩ := rare B C A r cap pbc bc
        exact ⟨u,v,w,by simpa only [union_comm,union_assoc,union_left_comm] using small⟩
    · obtain ⟨u,w,v,small⟩ := rare A C B q cap pac ac
      exact ⟨u,v,w,by simpa only [union_comm,union_assoc,union_left_comm] using small⟩
  · exact rare A B C p cap pab ab


open ToroidalSmallColumns
def holes (A : (Fin n) → Finset (Fin n)) (v : (Fin n) → (Fin n)) : ℕ :=
  (univ.filter (fun y => (row A univ v y).card=0)).card

/-- Prescribe the first three column sizes and their joint coverage. Their
remaining physical columns can be processed in any specified size order. -/
theorem three_then_tail (A : (Fin n) → Finset (Fin n)) (C : Finset (Fin n)) (a b c e : ℕ) (tail : List ℕ)
    (order : (a::b::c::tail).Perm (C.toList.map (fun i=>(A i).card)))
    (cover : ∀ X Y Z : Finset (Fin n), X.card=a → Y.card=b → Z.card=c →
      ∃u v w : (Fin n), (((shift X u∪shift Y v)∪shift Z w)ᶜ).card ≤ e) :
    ∃v : (Fin n)→(Fin n), holes A v ≤ curve n e tail := by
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
  rw [Fintype.card_fin] at room
  change (emptyIn A E ids.toFinset d).card ≤ curve n E.card (ids.map size) at room
  rw [rest] at room
  have lim := room.trans (curve_mono n tail low)
  let final (h : (Fin n)) := if h=i then u else if h=j then v else if h=k then w else d h
  refine ⟨final,(card_le_card ?_).trans lim⟩
  intro y hy
  have avoid (l : (Fin n)) : y-final l∉A l := by
    intro hit
    have mem : l∈row A univ final y := mem_filter.mpr ⟨mem_univ _,hit⟩
    rw [card_eq_zero.mp (mem_filter.mp hy).2] at mem
    exact notMem_empty _ mem
  have mark (h : (Fin n)) (t : (Fin n)) (ht : final h=t) : y∉shift (A h) t := by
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

end ToroidalCoverPrefix

namespace ToroidalSide45Fives
open Finset ToroidalThreeHorizontal ToroidalSide35Difference
abbrev K := Fin 45

private theorem differences_le (A B : Finset K) : (diff A B).card ≤ A.card*B.card := by
  simpa only [diff,card_product] using (card_image_le (s:=A×ˢB) (f:=fun p => p.1-p.2))

private theorem certified (F A : Finset K) (u : K) (hu : u∈(diff F A)ᶜ) :
    Disjoint (shift A u) F := by
  apply disjoint_left.mpr
  intro x hx hit
  obtain ⟨a,ha,eq⟩ := mem_map.mp hx
  change a+u=x at eq
  apply mem_compl.mp hu
  exact mem_image.mpr ⟨(x,a),mem_product.mpr ⟨hit,ha⟩,by change x-a=u; rw [←eq]; abel⟩

/-- Twenty allowed shifts on either side have more than twenty-five distinct differences. -/
private theorem grows (P Q : Finset K) (hp : P.card=20) (hq : Q.card=20) : 25<(diff P Q).card := by
  by_contra! small
  obtain ⟨H,_,lo,hi⟩ := difference_subgroup_budget (u:=15) hp hq (by decide) (by decide) (by decide) small
  have dvd : Nat.card H ∣ 45 := by simpa using H.card_addSubgroup_dvd_card
  have le := Nat.le_of_dvd (by decide : 0<45) dvd
  have impossible : ∀k: Fin 46, k.val∣45 → 20 ≤ k.val → k.val*15 ≤ 20*20 → False := by decide
  exact impossible ⟨Nat.card H,by omega⟩ dvd lo hi

/-- Three arbitrary five-mark columns admit pairwise disjoint translates. -/
theorem three (A B C : Finset K) (ha : A.card=5) (hb : B.card=5) (hc : C.card=5) :
    ∃u v w : K, (((shift A u∪shift B v)∪shift C w)ᶜ).card ≤ 30 := by
  classical
  let F := shift A 0
  have hf : F.card=5 := (card_map _).trans ha
  have allow (X : Finset K) (hx : X.card=5) : 20≤((diff F X)ᶜ).card := by
    have cap := differences_le F X
    rw [hf,hx] at cap
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨P,hP,pc⟩ := exists_subset_card_eq (allow B hb)
  obtain ⟨Q,hQ,qc⟩ := exists_subset_card_eq (allow C hc)
  have lim := differences_le C B
  rw [hb,hc] at lim
  obtain ⟨d,hit,miss⟩ := exists_mem_notMem_of_card_lt_card (lim.trans_lt (grows P Q pc qc))
  obtain ⟨⟨u,v⟩,pair,eq⟩ := mem_image.mp hit
  change u-v=d at eq
  have ab := certified F B u (hP (mem_product.mp pair).1)
  have ac := certified F C v (hQ (mem_product.mp pair).2)
  have bc : Disjoint (shift B u) (shift C v) := by
    apply disjoint_left.mpr
    intro z za zb
    obtain ⟨a,ma,ea⟩ := mem_map.mp za
    obtain ⟨b,mb,eb⟩ := mem_map.mp zb
    change a+u=z at ea
    change b+v=z at eb
    apply miss
    refine mem_image.mpr ⟨(b,a),mem_product.mpr ⟨mb,ma⟩,?_⟩
    change b-a=d
    rw [←eq]
    apply sub_eq_sub_iff_add_eq_add.mpr
    simpa [add_comm] using eb.trans ea.symm
  have apart : Disjoint (F∪shift B u) (shift C v) := disjoint_union_left.mpr ⟨ac.symm,bc⟩
  refine ⟨0,u,v,?_⟩
  change (((F∪shift B u)∪shift C v)ᶜ).card ≤ 30
  rw [card_compl,Fintype.card_fin,card_union_of_disjoint apart,card_union_of_disjoint ab.symm,hf]
  simp [shift,hb,hc]

end ToroidalSide45Fives

namespace ToroidalSide45Ceiling
open Finset ToroidalSmallColumns ToroidalCoverPrefix ToroidalSide45Counts
abbrev K := Fin 45

private theorem five_ten_ten (A B C : Finset K) (ha : A.card=5) (hb : B.card=10) (hc : C.card=10) :
    ∃u v w : K, (((ToroidalThreeHorizontal.shift A u∪ToroidalThreeHorizontal.shift B v)∪
      ToroidalThreeHorizontal.shift C w)ᶜ).card ≤ 23 := by
  apply cover A B C 1 1 2 23 <;> simp only [ha,hb,hc] <;> decide

private theorem from_three (A : K→Finset K) (C : Finset K) (a b c e : ℕ) (tail : List ℕ)
    (order : (a::b::c::tail).Perm (C.toList.map (fun i=>(A i).card)))
    (triple : ∀ X Y Z : Finset K, X.card=a → Y.card=b → Z.card=c →
      ∃u v w : K, (((ToroidalThreeHorizontal.shift X u∪ToroidalThreeHorizontal.shift Y v)∪
        ToroidalThreeHorizontal.shift Z w)ᶜ).card ≤ e)
    (budget : ToroidalSide35Empty.curve 45 e tail ≤ 13) : ∃ v : K→K,holes A v ≤ 13 := by
  obtain ⟨v,low⟩ := three_then_tail A C a b c e tail order triple
  exact ⟨v,low.trans budget⟩

/-- On a board with forty-five marks, all occupied columns containing at least
two marks, the columns can be shifted to leave at most thirteen empty rows. -/
theorem arrange (A : K → Finset K) (mass : (∑ i,(A i).card)=45)
    (paired : ∀i,(A i).Nonempty → 2≤(A i).card) : ∃v : K→K, holes A v ≤ 13 := by
  classical
  let C := univ.filter (fun i=>(A i).Nonempty)
  let sizes := C.toList.map (fun i=>(A i).card)
  obtain ⟨sum,two⟩ := ToroidalProfilePacking.columns A mass paired
  obtain ⟨o,op,ordinary|exception⟩ := choose sizes sum two
  · obtain ⟨v,low⟩ := ToroidalSide35Empty.of_support_order A C o
      (fun i hi=>mem_filter.mpr ⟨mem_univ _,hi⟩) op
    change holes A v ≤ bound o at low
    exact ⟨v,low.trans ordinary⟩
  · simp only [exceptional,List.mem_cons,List.not_mem_nil,or_false] at exception
    rcases exception with rfl|rfl|rfl|rfl|rfl
    · exact from_three A C 5 5 5 30 [5,5,5,5,5,5] op ToroidalSide45Fives.three (by decide)
    · exact from_three A C 5 5 5 30 [5,5,5,5,10] op ToroidalSide45Fives.three (by decide)
    · exact from_three A C 5 5 5 30 [5,5,10,10] op ToroidalSide45Fives.three (by decide)
    · exact from_three A C 5 5 5 30 [10,10,10] op ToroidalSide45Fives.three (by decide)
    · exact from_three A C 5 10 10 23 [10,10] op five_ten_ten (by decide)

end ToroidalSide45Ceiling

namespace ToroidalSide45Physical
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence
open ToroidalSide45Profiles ToroidalSide45Numeric ToroidalSide45Counts

/-- Rotate the columns so that the multiple rows have a certified horizontal placement. -/
theorem arrange (A : K → Finset K) (mass : (∑i,(A i).card)=45)
    (paired : ∀ i,(A i).Nonempty → 2≤(A i).card) :
    let C := univ.filter (fun i=>(A i).Nonempty)
    ∃ w : K→K, ∃ r : List ℕ,
      r.Perm ((univ.filter (fun y=>2 ≤ load A w y)).toList.map (load A w)) ∧
      r.Pairwise (·≥·) ∧ target C.card r=true ∧ ∀ y,row A univ w y⊆C := by
  classical
  let C := univ.filter (fun i=>(A i).Nonempty)
  change ∃ w : K→K, ∃ r : List ℕ, _ ∧ _ ∧ target C.card r=true ∧ _
  obtain ⟨sum,two⟩ := ToroidalProfilePacking.columns A mass paired
  let c := C.toList.map (fun i=>(A i).card)
  have cp : c.Perm (C.toList.map (fun i=>(A i).card)) := List.Perm.refl _
  let holes (w : K→K) := (level (load A w) 0).card
  obtain ⟨initial,ceiling⟩ := ToroidalSide45Ceiling.arrange A mass paired
  change holes initial ≤ 13 at ceiling
  let attained (k : ℕ) := ∃z : K→K, holes z=k
  have existsCount : ∃k,attained k := ⟨holes initial,initial,rfl⟩
  obtain ⟨v,mine⟩ := Nat.find_spec existsCount
  have opt (w : K→K) : holes v ≤ holes w := mine.trans_le (Nat.find_min' existsCount ⟨w,rfl⟩)
  have cap := (opt initial).trans ceiling
  have inside (w : K→K) (y : K) : row A univ w y ⊆ C := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,⟨_,(mem_filter.mp hi).2⟩⟩
  have rowsum : (∑ y,load A v y)=45 := (row_sum A univ v).trans mass
  obtain ⟨r,order,small,sorted,ex⟩ := ToroidalProfilePacking.summarize (load A v) rowsum
  change cost r=holes v at ex
  have width : c.length=C.card := by simpa [C] using cp.length_eq
  rcases dispatch c r (cp.sum_eq.trans sum) (fun k hk=>two k (cp.mem_iff.mp hk))
      small sorted (ex.le.trans cap) with direct | ⟨p,hp,fit⟩ | ⟨o,op,better⟩
  · exact ⟨v,r,order,sorted,width ▸ direct,inside v⟩
  · have same := fit.2.1
    obtain ⟨w,r',ord,pw,accept⟩ := of_plan p hp A v rowsum C (inside v) c cp
      (show p.fits c p.rows by rw [same]; exact fit) (same.symm ▸ order) (same.symm ▸ sorted) (same.symm ▸ ex) opt
    exact ⟨w,r',ord,pw,width ▸ accept,inside w⟩
  · obtain ⟨w,low⟩ := ToroidalSide35Empty.of_support_order A C o
      (fun i hi => mem_filter.mpr ⟨mem_univ _,hi⟩) (op.trans cp)
    change holes w ≤ bound o at low
    have best := opt w
    omega

end ToroidalSide45Physical

namespace ToroidalSide45Horizontal
open Finset ToroidalSide35Difference ToroidalThreeHorizontal ToroidalSide45Profiles
abbrev K := Fin 45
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
    (safe : ToroidalSide45Profiles.safe prior.sum todo=true) : shared w prior todo=true := by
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

end ToroidalSide45Horizontal

namespace ToroidalSide45Horizontal
open Finset ToroidalThreeHorizontal ToroidalSide35Difference ToroidalSide45Profiles
variable {I : Type*} [DecidableEq I]

/-- For any two allowable sets of shifts of size s, a collision budget t is too
small if the subgroup forced by its difference energy cannot exist. -/
def growthTest (s t : ℕ) : Bool :=
  let u := 2*s-t
  decide (t < s) || (decide (0 < s ∧ s<2*u ∧ u+t ≤ 2*s) &&
    (List.range 46).all fun h => decide (¬ (h ∣ 45 ∧ s ≤ h ∧ h*u ≤ s*s)))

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
      have bound := Nat.le_of_dvd (by decide : 0<45) dvd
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
    (roomA : (∑ x∈s,bill w a (R x).card)+z ≤ 45) (roomB : (∑ x∈s,bill w b (R x).card)+z ≤ 45) (initial : Placed R s) :
    Placed R (insert i (insert j s)) := by
  classical
  obtain ⟨h,apart⟩ := initial
  let allow (x : I) := (blocked R h s (R x))ᶜ
  have enough (x k) (card : (R x).card=k) (xc : R x⊆C) (room : (∑ j∈s,bill w k (R j).card)+z ≤ 45) : z ≤ (allow x).card := by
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
    (good : shared C.card [] preSizes=true) (roomA : (preSizes.map (bill C.card a)).sum+z ≤ 45) (roomB : (preSizes.map (bill C.card b)).sum+z ≤ 45) :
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
  have sum_bound (k : ℕ) (enough : (preSizes.map (bill C.card k)).sum+z ≤ 45) :
      (∑ x∈pre.toFinset,bill C.card k (R x).card)+z ≤ 45 := by
    rw [←sizes,List.map_map] at enough
    simpa only [List.sum_toFinset _ ndPre,Function.comp_def] using enough
  have result := append_budget a b C.card z (bill C.card a b) test R pre.toFinset i j fi fj ne ci cj (by
    simpa only [ci,cj] using difference_cost (R i) (R j) C (inside i (by simp)) (inside j (by simp)) le_rfl) C le_rfl
    (inside i (by simp)) (inside j (by simp)) (fun x hx => inside x (List.mem_append_left _ (List.mem_toFinset.mp hx)))
    (sum_bound a roomA) (sum_bound b roomB) placed
  have same : (pre++[i,j]).toFinset=insert i (insert j pre.toFinset) := by ext; simp
  rwa [same]
end ToroidalSide45Horizontal

namespace ToroidalSide45Triples
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal ToroidalSide35Difference
abbrev K := Fin 45

def long (d : K) : Bool := !([0,5,9,10,15,18,20,25,27,30,35,36,40] : List K).contains d

private def short : Finset K := {5,10,15,20,9}

private theorem nonzero_long (d : K) (hd : long d=true) : d≠0 := by
  intro h
  subst d
  contradiction

private theorem ten : ∀ d : K, long d=true → ∀ i j : Fin 10, i.val • d=j.val • d → i=j := by decide +kernel

/-- Every three-point row has either a step visiting ten points, or one of
five named short steps. Normalize the first point to zero in this finite test. -/
private theorem directions (T : Finset K) (card : T.card=3) :
    ∃d∈diff T T,long d=true ∨ d∈short := by
  obtain ⟨a,b,c,ab,ac,bc,shape⟩ := card_eq_three.mp card
  let x := b-a
  let y := c-a
  have good : ∀x y : K, x≠0 → y≠0 → x≠y →
      [x,-x,y,-y,y-x,x-y].any (fun d => long d || decide (d∈short))=true := by decide +kernel
  have vx : x≠0 := fun h=>ab (sub_eq_zero.mp h).symm
  have vy : y≠0 := fun h=>ac (sub_eq_zero.mp h).symm
  have xy : x≠y := fun h=>bc (sub_left_inj.mp h)
  obtain ⟨d,hd,valid⟩ := List.any_eq_true.mp (good x y vx vy xy)
  have aa : a∈T := by simp [shape]
  have bb : b∈T := by simp [shape]
  have cc : c∈T := by simp [shape]
  refine ⟨d,?_,(Bool.or_eq_true_iff.mp valid).imp_right of_decide_eq_true⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl
  · exact member.mpr ⟨b,bb,a,aa,rfl⟩
  · exact member.mpr ⟨a,aa,b,bb,by dsimp [x]; abel⟩
  · exact member.mpr ⟨c,cc,a,aa,rfl⟩
  · exact member.mpr ⟨a,aa,c,cc,by dsimp [y]; abel⟩
  · exact member.mpr ⟨c,cc,b,bb,by dsimp [x,y]; abel⟩
  · exact member.mpr ⟨b,bb,c,cc,by dsimp [x,y]; abel⟩

theorem direction_of_six {I : Type*} [DecidableEq I] (R : I→Finset K) (s : Finset I)
    (six : s.card=6) (sizes : ∀ i∈s,(R i).card=3) :
    (∃c∈s,∃d∈diff (R c) (R c), long d=true) ∨
    (∃c∈s,∃i∈s,c≠i ∧ (diff (R i) (R c)).card<9) := by
  classical
  by_cases high : ∃c∈s,∃d∈diff (R c) (R c),long d=true
  · exact Or.inl high
  right
  have choice (i : s) : ∃d : short,d.val∈diff (R i.val) (R i.val) := by
    obtain ⟨d,mem,either⟩ := directions (R i.val) (sizes _ i.property)
    exact ⟨⟨d,either.resolve_left (fun h=>high ⟨i.val,i.property,d,mem,h⟩)⟩,mem⟩
  choose f valid using choice
  have fewer : Fintype.card short < Fintype.card s := by
    rw [Fintype.card_coe,Fintype.card_coe,six]
    decide
  obtain ⟨i,c,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt f fewer
  have ic := valid i
  rw [same] at ic
  obtain ⟨b,hb,a,ha,dist⟩ := member.mp (valid c)
  obtain ⟨w,hw,u,hu,eq⟩ := member.mp ic
  have dpos : (f c).val≠0 := fun z=> (by decide : (0:K)∉short) (z ▸ (f c).property)
  have ab : a≠b := fun e=>dpos (by rw [←dist,e,sub_self])
  have link : linked (R i.val) (f c).val := ⟨u,hu,by rw [←eq]; simpa [add_comm] using hw⟩
  have saved := already_linked (R i.val) (R c.val) a b (f c).val ha hb ab dist link
  rw [sizes _ i.property,sizes _ c.property] at saved
  exact ⟨c.val,c.property,i.val,i.property,fun h=>ne (Subtype.ext h.symm),saved⟩

/-- Place two triples disjointly so their occupied positions contain a given
long step. -/
theorem join_long (A B : Finset K) (ha : A.card=3) (hb : B.card=3) (d : K)
    (high : long d=true) : ∃u, Disjoint A (shift B u) ∧ linked (A∪shift B u) d := by
  classical
  have escape : ∃x∈diff A B,x+d∉diff A B := by
    by_contra! stable
    obtain ⟨a,aa⟩ := card_pos.mp (by omega : 0 < A.card)
    obtain ⟨b,bb⟩ := card_pos.mp (by omega : 0 < B.card)
    have mem := ToroidalLinkedPairs.walk stable (member.mpr ⟨a,aa,b,bb,rfl⟩)
    let f (i : Fin 10) := a-b+i.val • d
    have inj : Function.Injective f := fun i j h=>ten d high i j (add_left_cancel h)
    have sub : univ.image f⊆diff A B := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact mem i.val
    have large := (card_le_card sub).trans (diff_le A B)
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,ha,hb] at large
    omega
  obtain ⟨u,free,x,hx,edge⟩ := ToroidalLinkedPairs.link_of_boundary escape
  exact ⟨u,free,x,mem_union_left _ hx,mem_union_right _ edge⟩

theorem long_pos (d : K) (high : long d=true) : d≠0 := nonzero_long d high
end ToroidalSide45Triples

namespace ToroidalSide45Horizontal
open Finset ToroidalThreeHorizontal ToroidalLinkedPairs ToroidalSide35Difference
open ToroidalSide45Triples
variable {I : Type*} [DecidableEq I] {R : I→Finset (Fin 45)}

private theorem zero_shift (A : Finset (Fin 45)) : shift A 0=A := by
  ext y
  constructor
  · intro hy
    obtain ⟨x,hx,e⟩ := mem_map.mp hy
    change x+0=y at e
    simpa [←e] using hx
  · intro hy
    exact mem_map.mpr ⟨y,hy,add_zero _⟩

private def first (R : I→Finset (Fin 45)) (i : I) : Pack R where
  rows := {i}
  occupied := R i
  move := fun _=>0
  kept := by intro j hj; rw [mem_singleton.mp hj,zero_shift]
  apart := by intro j hj k hk ne; exact (ne ((mem_singleton.mp hj).trans (mem_singleton.mp hk).symm)).elim

private theorem finish (s : Finset I) (c : I) (hc : c∈s) (count : s.card=6)
    (sizes : ∀i∈s,(R i).card=3) (p : Pack R) (sub : p.rows⊆s.erase c)
    (start : p.occupied.card=3*p.rows.card)
    (saved : (diff p.occupied (R c)).card < 9*p.rows.card) : Placed R s := by
  classical
  let pool := s.erase c
  have pc : pool.card=5 := by simp [pool,card_erase_of_mem hc,count]
  have go (j : ℕ) (room : p.rows.card+j ≤ 5) : ∃q : Pack R,q.rows⊆pool ∧ q.rows.card=p.rows.card+j ∧
      q.occupied.card=3*q.rows.card ∧ (diff q.occupied (R c)).card < 9*q.rows.card := by
    induction j with
    | zero => exact ⟨p,sub,by omega,start,saved⟩
    | succ j ih =>
      obtain ⟨q,inside,num,mass,cost⟩ := ih (by omega)
      obtain ⟨i,hi,fresh⟩ := exists_mem_notMem_of_card_lt_card (by omega : q.rows.card < pool.card)
      have norm := sizes i (mem_of_mem_erase hi)
      obtain ⟨u,free⟩ := any_shift q.occupied (R i)
        ((diff_le _ _).trans_lt (by rw [norm,Fintype.card_fin]; omega))
      let after := q.put i fresh u free
      have nrows : after.rows.card=q.rows.card+1 := card_insert_of_notMem fresh
      have delta := diff_le (shift (R i) u) (R c)
      rw [show (shift (R i) u).card=(R i).card from card_map _,norm,sizes c hc] at delta
      have total := add_forbidden q.occupied (shift (R i) u) (R c)
      refine ⟨after,insert_subset hi inside,by omega,?_,?_⟩
      · change (q.occupied∪shift (R i) u).card=_
        rw [card_union_of_disjoint free,show (shift (R i) u).card=3 from (card_map _).trans norm,nrows]
        omega
      · change (diff (q.occupied∪shift (R i) u) (R c)).card<_
        omega
  have n := card_le_card sub
  change p.rows.card ≤ pool.card at n
  obtain ⟨q,lim,how,_,bill⟩ := go (5-p.rows.card) (by omega)
  have full : q.rows=pool := eq_of_subset_of_card_le lim (by omega)
  obtain ⟨u,free⟩ := any_shift q.occupied (R c) (by rw [Fintype.card_fin]; omega)
  have fresh : c∉q.rows := by rw [full]; exact notMem_erase _ _
  let last := q.put c fresh u free
  have all : last.rows=s := by change insert c q.rows=s; rw [full,insert_erase hc]
  exact ⟨last.move,all ▸ last.apart⟩

/-- Any six three-point rows on the forty-five-cycle have disjoint translates. -/
theorem six_triples (R : I→Finset (Fin 45)) (s : Finset I) (count : s.card=6)
    (sizes : ∀i∈s,(R i).card=3) : Placed R s := by
  classical
  rcases direction_of_six R s count sizes with ⟨c,hc,d,mem,high⟩|⟨c,hc,i,hi,ci,save⟩
  · let pool := s.erase c
    have pc : pool.card=5 := by simp [pool,card_erase_of_mem hc,count]
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < pool.card by omega)
    obtain ⟨j,hj,fresh⟩ := exists_mem_notMem_of_card_lt_card (by simp [pc] : ({i}:Finset I).card < pool.card)
    let p := first R i
    have ci := sizes i (mem_of_mem_erase hi)
    have cj := sizes j (mem_of_mem_erase hj)
    obtain ⟨u,free,link⟩ := join_long (R i) (R j) ci cj d high
    let q := p.put j fresh u free
    have oq : q.occupied=R i∪shift (R j) u := rfl
    have qr : q.rows.card=2 := by change (insert j ({i}:Finset I)).card=2; simp [card_insert_of_notMem fresh]
    have occ : q.occupied.card=6 := by rw [oq,card_union_of_disjoint free,ci,show (shift (R j) u).card=3 from (card_map _).trans cj]
    obtain ⟨b,hb,a,ha,diffEq⟩ := member.mp mem
    have ne : a≠b := fun e => long_pos d high (by rw [←diffEq,e,sub_self])
    have saved := already_linked q.occupied (R c) a b d ha hb ne diffEq (oq.symm ▸ link)
    rw [occ,sizes c hc] at saved
    exact finish s c hc count sizes q (insert_subset hj (singleton_subset_iff.mpr hi)) (by omega) (by omega)
  · let p := first R i
    exact finish s c hc count sizes p (singleton_subset_iff.mpr (mem_erase.mpr ⟨ci.symm,hi⟩))
      (by change (R i).card=3*({i}:Finset I).card; simp [sizes i hi])
      (by change (diff (R i) (R c)).card<9*({i}:Finset I).card; simpa using save)

/-- Append any suffix whose forbidden-shift count fits after the six triples. -/
theorem six_prefix (R : I→Finset (Fin 45)) (C : Finset (Fin 45)) (w : ℕ) (width : C.card ≤ w) (ids : List I)
    (nd : ids.Nodup) (inside : ∀i∈ids,R i⊆C) (todo : List ℕ)
    (eq : ids.map (fun i => (R i).card)=List.replicate 6 3++todo)
    (ok : ToroidalSide45Profiles.shared w (List.replicate 6 3) todo=true) : Placed R ids.toFinset := by
  classical
  obtain ⟨pre,post,rfl,sizes,rest⟩ := List.map_eq_append_iff.mp eq
  have len := congrArg List.length sizes
  simp only [List.length_map,List.length_replicate] at len
  have count : pre.toFinset.card=6 := (List.toFinset_card_of_nodup (List.nodup_append.mp nd).1).trans len
  have three (i) (hi:i∈pre.toFinset) : (R i).card=3 := by
    have mem : (R i).card∈pre.map (fun x => (R x).card) := List.mem_map.mpr ⟨i,List.mem_toFinset.mp hi,rfl⟩
    rw [sizes] at mem
    simpa using mem
  exact run R C w width post pre nd inside (by rwa [sizes,rest]) (six_triples R _ count three)
end ToroidalSide45Horizontal

namespace ToroidalSide45Four
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal ToroidalSide35Difference
abbrev K := Fin 45
variable {I : Type*} [DecidableEq I]

/-- The forbidden shifts of the last row are bounded by the sum of its
difference-set cardinalities with the rows already placed. -/
theorem insert_row (R : I → Finset K) (s : Finset I) (i : I) (fresh : i∉s)
    (placed : joint R s) (bound : (∑j∈s,(diff (R j) (R i)).card)<45) :
    joint R (insert i s) := by
  classical
  obtain ⟨h,sep⟩ := placed
  let bad := s.biUnion (fun j=>shift (diff (R j) (R i)) (h j))
  have size : bad.card≤∑j∈s,(diff (R j) (R i)).card := by
    apply (card_biUnion_le (s:=s) (t:=fun j=>shift (diff (R j) (R i)) (h j))).trans
    simp only [shift,card_map,le_refl]
  obtain ⟨z,_,clear⟩ := exists_mem_notMem_of_card_lt_card
    (show bad.card<(univ : Finset K).card by simpa using size.trans_lt bound)
  have apart (j : I) (hj : j∈s) : Disjoint (shift (R i) z) (shift (R j) (h j)) := by
    apply disjoint_left.mpr
    intro v v₁ v₂
    obtain ⟨a,ha,ea⟩ := mem_map.mp v₁
    obtain ⟨b,hb,eb⟩ := mem_map.mp v₂
    change a+z=v at ea; change b+h j=v at eb
    apply clear
    apply mem_biUnion.mpr
    refine ⟨j,hj,mem_map.mpr ⟨b-a,member.mpr ⟨b,hb,a,ha,rfl⟩,?_⟩⟩
    change b-a+h j=z
    calc b-a+h j=b+h j-a := by abel
         _=z := by rw [eb,←ea]; abel
  let g:=Function.update h i z
  have hi : g i=z := by simp [g]
  have hj (j) (mem : j∈s) : g j=h j :=
    Function.update_of_ne (fun (eq:j=i)=>fresh (eq ▸ mem)) _ _
  refine ⟨g,?_⟩
  intro a ha b hb ne
  rcases mem_insert.mp ha with ea|oldA
  · subst a
    have oldB := (mem_insert.mp hb).resolve_left ne.symm
    simpa only [hi,hj _ oldB] using apart b oldB
  · rcases mem_insert.mp hb with eb|oldB
    · subst b
      simpa only [hi,hj _ oldA] using (apart a oldA).symm
    · simpa only [hj _ oldA,hj _ oldB] using sep a oldA b oldB ne

theorem three (R : I→Finset K) (s : Finset I) (few : s.card ≤ 3)
    (small : ∀i∈s,(R i).card ≤ 4) : joint R s := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _=>0,by simp⟩
  | @insert i s fresh ih =>
    have cnt := card_insert_of_notMem fresh
    have old := small i (mem_insert_self ..)
    have new (a) (ha:a∈s) := small a (mem_insert_of_mem ha)
    apply insert_row R s i fresh (ih (by omega) new)
    calc (∑j∈s,(diff (R j) (R i)).card) ≤ ∑ _j∈s,16 := by
          apply sum_le_sum; intro j hj
          exact (diff_le ..).trans (Nat.mul_le_mul (new j hj) old)
         _ < 45 := by simp; omega

/-- Among four quadruples in six positions, two share at least three labels. -/
private theorem overlap (R : I→Finset K) (s : Finset I) (four : s.card=4)
    (C : Finset K) (six : C.card=6) (sub : ∀i∈s,R i⊆C) (sz : ∀i∈s,(R i).card=4) :
    ∃i∈s,∃j∈s,i≠j ∧ 3≤(R i∩R j).card := by
  classical
  by_contra! no
  let E (i : I) := C \ R i
  have pairs : (s : Set I).PairwiseDisjoint E := by
    intro i hi j hj ne
    change i∈s at hi; change j∈s at hj
    have two := no i hi j hj ne
    have card := card_union_add_card_inter (R i) (R j)
    rw [sz i hi,sz j hj] at card
    have all := eq_of_subset_of_card_le (union_subset (sub i hi) (sub j hj)) (by omega : C.card≤(R i∪R j).card)
    apply disjoint_left.mpr
    intro a ha hb
    have ac := (mem_sdiff.mp ha).1
    rw [←all] at ac
    exact (mem_union.mp ac).elim (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).2
  have total := card_biUnion pairs
  have cap := card_le_card (show s.biUnion E⊆C from fun a ha => by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp ha
    exact (mem_sdiff.mp hi).1)
  have es (i) (hi:i∈s) : (E i).card=2 := by
    change (C \ R i).card=2
    rw [card_sdiff_of_subset (sub i hi),six,sz i hi]
  rw [total,sum_congr rfl es] at cap
  simp [four,six] at cap

private theorem exact_four (R : I→Finset K) (s : Finset I) (four : s.card=4)
    (C : Finset K) (six : C.card=6) (sub : ∀i∈s,R i⊆C) (sz : ∀i∈s,(R i).card=4) : joint R s := by
  classical
  obtain ⟨i,hi,j,hj,ne,strong⟩ := overlap R s four C six sub sz
  let f (a : I) := (diff (R a) (R i)).card
  have saving (a) (ha : a∈s) : f a+(R a∩R i).card ≤ 17 := by
    simpa [f,sz a ha,sz i hi] using ToroidalSharedRows.overlap_saving (R a) (R i)
  have each (a) (ha:a∈s) : f a ≤ 15 := by
    have un := card_le_card (union_subset (sub a ha) (sub i hi))
    have eq := card_union_add_card_inter (R a) (R i)
    rw [sz a ha,sz i hi] at eq
    have := saving a ha; omega
  have better := saving j hj
  rw [inter_comm (R j) (R i)] at better
  have hj' := mem_erase.mpr ⟨ne.symm,hj⟩
  have c1 := card_erase_of_mem hi
  have c2 := card_erase_of_mem hj'
  have tail : ∑a∈(s.erase i).erase j,f a ≤ ∑ _a∈(s.erase i).erase j,15 := by
    exact sum_le_sum (fun a ha => each a (mem_of_mem_erase (mem_of_mem_erase ha)))
  have size2 : ((s.erase i).erase j).card=2 := by rw [c2,c1,four]
  simp [size2] at tail
  have add := sum_erase_add (s.erase i) f hj'
  have budget : (∑a∈s.erase i, (diff (R a) (R i)).card)<45 := by change ∑a∈s.erase i,f a < 45; omega
  rw [←insert_erase hi]
  apply insert_row R (s.erase i) i (notMem_erase i s) _ budget
  apply three R _ (by omega)
  exact fun a ha => (sz a (mem_of_mem_erase ha)).le

/-- Up to four rows of size at most four on any common six column labels. -/
theorem common_six (R : I → Finset K) (s : Finset I) (C : Finset K) (width : C.card ≤ 6)
    (few : s.card ≤ 4) (inside : ∀i∈s,R i⊆C) (small : ∀i∈s,(R i).card ≤ 4) : joint R s := by
  classical
  by_cases low : s.card ≤ 3
  · exact three R s low small
  obtain ⟨D,cd,_,dc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 6≤(univ : Finset K).card)
  have extend (i : s) : ∃Q : Finset K, R i.val⊆Q ∧ Q⊆D ∧ Q.card=4 :=
    exists_subsuperset_card_eq ((inside _ i.property).trans cd) (small _ i.property) (by omega)
  choose Q sub stay count using extend
  let P (i : I) := if hi:i∈s then Q ⟨i,hi⟩ else ∅
  have atP (i : I) (hi : i∈s) : P i=Q ⟨i,hi⟩ := by simp [P,hi]
  obtain ⟨h,sep⟩ := exact_four P s (by omega) D dc (fun i hi=>by rw [atP i hi]; exact stay _)
    (fun i hi=>by rw [atP i hi]; exact count _)
  have inc (i : I) (hi : i∈s) : R i⊆P i := by rw [atP i hi]; exact sub ⟨i,hi⟩
  exact ⟨h,fun i hi j hj ne=>(sep i hi j hj ne).mono
    (map_subset_map.mpr (inc _ hi)) (map_subset_map.mpr (inc _ hj))⟩

end ToroidalSide45Four

namespace ToroidalSide45Layers
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal ToroidalSide35Difference Fin.NatCast
abbrev K := Fin 45

def res (q : ℕ) (a : K) := a.val%q
def high (d : K) := ∃ q : ℕ,(q=3 ∨ q=5) ∧ ∃ k : K, k*d=(q:K)
def hits (q : ℕ) (F : Finset K) (r : Fin 5) := ∃ x∈F,res q x=r.val%q

private theorem same_res (q : ℕ) (hq : q=3 ∨ q=5) :
    ∀ x y : K,res q x=res q y → ∃ k : K,y=x+k*(q:K) := by
  rcases hq with rfl|rfl <;> decide +kernel
private theorem class_card (q : ℕ) (hq : q=3 ∨ q=5) :
    ∀r : Fin 5,9≤(univ.filter (fun x : K => res q x=r.val%q)).card := by
  rcases hq with rfl|rfl <;> decide +kernel

theorem any_shift45 (F A : Finset K) (bound : (diff F A).card<45) : ∃u, Disjoint F (shift A u) :=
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

/-- Add a pair while creating a repeated forbidden difference for the reserved pair. -/
theorem link_into (F A : Finset K) (ha : A.card=2) (room : F.card ≤ 22)
    (q : ℕ) (hq : q=3 ∨ q=5) (all : ∀ r, hits q F r)
    (d : K) (step : K) (eq : step*d=(q:K)) : ∃ u, Disjoint F (shift A u) ∧ ∃ x∈F, x+d∈shift A u := by
  apply link_of_boundary
  by_contra! stable
  obtain ⟨a,ma⟩ := card_pos.mp (show 0 < A.card by omega)
  have every (y : K) : y∈diff F A := by
    let r : Fin 5 := ⟨res q (y+a),by unfold res; rcases hq with rfl|rfl <;> omega⟩
    obtain ⟨v,mv,ry⟩ := all r
    have same : res q v=res q (y+a) := by simpa [r,res,Nat.mod_mod] using ry
    obtain ⟨k,hy⟩ := same_res q hq v (y+a) same
    have mem := walk stable (member.mpr ⟨v,mv,a,ma,rfl⟩) (k*step)
    rw [mul_assoc,eq] at mem
    have close : v-a+k*(q:K)=y := by calc
      _=(v+k*(q:K))-a := by abel
      _=y := by rw [←hy]; abel
    exact close ▸ mem
  have bound := card_le_card (show (univ : Finset K)⊆diff F A from fun y _ => every y)
  have small := diff_le F A
  rw [ha] at small
  simp only [card_univ,Fintype.card_fin] at bound
  omega

/-- Occupy the requested class with one additional pair. -/
theorem hit_class (F A : Finset K) (ha : A.card=2) (room : F.card ≤ 8) (q : ℕ) (hq : q=3 ∨ q=5) (r : Fin 5) :
    ∃ u, Disjoint F (shift A u) ∧ hits q (F∪shift A u) r := by
  classical
  by_cases met : hits q F r
  · obtain ⟨u,hu⟩ := any_shift45 F A (by have := diff_le F A; rw [ha] at this; omega)
    obtain ⟨x,hx,hr⟩ := met
    exact ⟨u,hu,x,mem_union_left _ hx,hr⟩
  · obtain ⟨a,b,ne,shape⟩ := card_eq_two.mp ha
    let bucket := univ.filter (fun x : K => res q x=r.val%q)
    let bad := F.map (Equiv.addRight (a-b)).toEmbedding
    have less : bad.card < bucket.card := by have n := class_card q hq r; simpa only [bad,card_map] using (room.trans_lt (Nat.lt_of_succ_le n))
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

end ToroidalSide45Layers

namespace ToroidalSide45Layers
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal ToroidalSide35Difference Fin.NatCast
variable {I : Type*} [DecidableEq I] {R : I→Finset K}

/-- Five initial pairs meet all cosets modulo three or five. -/
theorem start (R : I→Finset K) (pool : Finset I) (pairs : ∀i∈pool,(R i).card=2)
    (many : 5 ≤ pool.card) (m : ℕ) (hm : m=3 ∨ m=5) :
    ∃p : Pack R,p.rows⊆pool ∧ p.rows.card=5 ∧ p.occupied.card=10 ∧ ∀r,hits m p.occupied r := by
  classical
  have go (l : ℕ) (hl : l ≤ 5) : ∃p : Pack R,p.rows⊆pool ∧ p.rows.card=l ∧
      p.occupied.card=2*l ∧ ∀r : Fin 5,r.val < l → hits m p.occupied r := by
    induction l with
    | zero => exact ⟨Pack.empty R,by simp [Pack.empty],rfl,rfl,fun r h => by omega⟩
    | succ l ih =>
      obtain ⟨p,sub,num,mass,old⟩ := ih (by omega)
      obtain ⟨i,hi,fresh⟩ := exists_mem_notMem_of_card_lt_card (by omega : p.rows.card < pool.card)
      let r : Fin 5 := ⟨l,by omega⟩
      obtain ⟨u,free,hit⟩ := hit_class p.occupied (R i) (pairs i hi) (by omega) m hm r
      let q := p.put i fresh u free
      refine ⟨q,insert_subset hi sub,?_,?_,?_⟩
      · change (insert i p.rows).card=_
        rw [card_insert_of_notMem fresh,num]
      · change (p.occupied∪shift (R i) u).card=_
        rw [card_union_of_disjoint free]; simp only [shift,card_map,pairs i hi]; omega
      · intro k hk
        by_cases eq : k=r
        · exact eq ▸ hit
        · have skip : k.val≠l := fun h => eq (Fin.ext h)
          obtain ⟨x,hx,rr⟩ := old k (by omega)
          exact ⟨x,mem_union_left _ hx,rr⟩
  obtain ⟨p,h1,h2,h3,h4⟩ := go 5 (by decide)
  exact ⟨p,h1,h2,h3,fun r=>h4 r r.isLt⟩

/-- Add L further pairs, saving a forbidden shift of C at each placement. -/
theorem grow (p : Pack R) (pool : Finset I) (sub : p.rows⊆pool)
    (pairs : ∀ i∈pool, i∉p.rows → (R i).card=2) (L : ℕ) (room : p.rows.card+L ≤ pool.card)
    (small : p.occupied.card+2*L ≤ 24) (m : ℕ) (hmod : m=3 ∨ m=5) (all : ∀ r, hits m p.occupied r)
    (C : Finset K) (cc : C.card=2) (a b d : K) (ha : a∈C) (hb : b∈C) (dist : b-a=d) (step : K) (large : step*d=(m:K)) :
    ∃ q : Pack R, p.rows⊆q.rows ∧ q.rows⊆pool ∧ q.rows.card=p.rows.card+L ∧ p.occupied⊆q.occupied ∧
      q.occupied.card=p.occupied.card+2*L ∧ (diff q.occupied C).card≤(diff p.occupied C).card+3*L := by
  classical
  induction L with
  | zero => exact ⟨p,Subset.rfl,sub,by simp,Subset.rfl,by simp,by simp⟩
  | succ L ih =>
    obtain ⟨q,old,lim,count,used,mass,bound⟩ := ih (by omega) (by omega)
    obtain ⟨i,hi,fresh⟩ := exists_mem_notMem_of_card_lt_card (by omega : q.rows.card < pool.card)
    have size := pairs i hi (fun h => fresh (old h))
    have cover (r) : hits m q.occupied r := by obtain ⟨x,hx,hr⟩ := all r; exact ⟨x,used hx,hr⟩
    obtain ⟨u,free,edge⟩ := link_into q.occupied (R i) size (by omega) m hmod cover d step large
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


/-- Reserve one high-order pair and insert the distinguished row after the first five pairs. -/
theorem with_high (R : I→Finset K) (s : Finset I) (t c : I) (ht : t∈s) (hc : c∈s) (ct : c≠t)
    (parameters : (s.card=13 ∧ (R t).card=2) ∨ (s.card=12 ∧ (R t).card ≤ 4))
    (pairs : ∀i∈s, i≠t → (R i).card=2) (a b : K) (ha : a∈R c) (hb : b∈R c)
    (large : high (b-a)) : joint R s := by
  classical
  obtain ⟨m,hm,step,distance⟩ := large
  let pool := s.erase c
  have tp : t∈pool := mem_erase.mpr ⟨ct.symm,ht⟩
  let seed := pool.erase t
  have pc : pool.card=s.card-1 := card_erase_of_mem hc
  have sc : seed.card=pool.card-1 := card_erase_of_mem tp
  have ins (i) (hi:i∈seed) := pairs i (mem_of_mem_erase (mem_of_mem_erase hi)) (mem_erase.mp hi).1
  obtain ⟨p,pSeed,pn,pm,full⟩ := start R seed ins (by omega) m hm
  have firstRoom := diff_le p.occupied (R t)
  rw [pm] at firstRoom
  obtain ⟨ut,free⟩ := any_shift45 p.occupied (R t) (by omega)
  have fresh : t∉p.rows := fun h => (mem_erase.mp (pSeed h)).1 rfl
  let q := p.put t fresh ut free
  have sub : q.rows⊆pool := insert_subset tp (pSeed.trans (erase_subset _ _))
  have num : q.rows.card=6 := by change (insert t p.rows).card=_; rw [card_insert_of_notMem fresh,pn]
  have mass : q.occupied.card=10+(R t).card := by
    change (p.occupied∪shift (R t) ut).card=_
    rw [card_union_of_disjoint free,pm]; simp [shift]
  have covered (r) : hits m q.occupied r := by
    obtain ⟨x,hx,rr⟩ := full r
    exact ⟨x,mem_union_left _ hx,rr⟩
  have more (i) (hi:i∈pool) (fr:i∉q.rows) := pairs i (mem_of_mem_erase hi)
    (fun eq => fr (eq ▸ mem_insert_self t p.rows))
  have cc := pairs c hc ct
  obtain ⟨z,_,lim,znum,_,_,estimate⟩ := grow q pool sub more (pool.card-6) (by omega) (by omega)
    m hm covered (R c) cc a b (b-a) ha hb rfl step distance
  have prior := diff_le q.occupied (R c)
  rw [cc,mass] at prior
  obtain ⟨uc,ok⟩ := any_shift45 z.occupied (R c) (by omega)
  have fc : c∉z.rows := fun h => (mem_erase.mp (lim h)).1 rfl
  let finalPack := z.put c fc uc ok
  have eq : finalPack.rows=s := by
    apply eq_of_subset_of_card_le (insert_subset hc (lim.trans (erase_subset _ _)))
    change s.card≤(insert c z.rows).card
    rw [card_insert_of_notMem fc]; omega
  exact ⟨finalPack.move,eq ▸ finalPack.apart⟩

end ToroidalSide45Layers

namespace ToroidalSide45Layers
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


private theorem short (x : K) (ne : x≠0) (oriented : x.val ≤ 22) (small : ¬high x) :
    x=9 ∨ x=15 ∨ x=18 := by
  have types : ∀d : K,d≠0 → d.val ≤ 22 → (∃k : K,k*d=3) ∨ (∃k : K,k*d=5) ∨ d=9 ∨ d=15 ∨ d=18 := by decide +kernel
  rcases types x ne oriented with ⟨k,h⟩|⟨k,h⟩|rest
  · exact (small ⟨3,Or.inl rfl,k,h⟩).elim
  · exact (small ⟨5,Or.inr rfl,k,h⟩).elim
  · exact rest

/-- Twelve pairs and one pair, or eleven pairs and one row of up to four marks. -/
theorem mixed (R : K→Finset K) (s : Finset K) (t : K) (ht : t∈s)
    (parameters : (s.card=13 ∧ (R t).card=2) ∨ (s.card=12 ∧ (R t).card ≤ 4))
    (pairs : ∀i∈s,i≠t → (R i).card=2) : joint R s := by
  classical
  let pool := s.erase t
  have pc : pool.card=s.card-1 := card_erase_of_mem ht
  have ps (i) (hi:i∈pool) := pairs i (mem_erase.mp hi).2 (mem_erase.mp hi).1
  obtain ⟨d,v,normal,_⟩ := normalize R pool ps
  let N i := shift (R i) (v i)
  apply restore R s v
  change joint N s
  have norm (i) (hi:i∈pool) : N i={0,d i} := (normal i hi).2.2
  have pairN (i) (hi:i∈pool) : (N i).card=2 := by simp [N,shift,ps i hi]
  have tsize : (N t).card=(R t).card := card_map _
  by_cases big : ∃i∈pool,high (d i)
  · obtain ⟨c,hc,distance⟩ := big
    apply with_high N s t c ht (mem_of_mem_erase hc) (mem_erase.mp hc).1
      (by rwa [tsize]) (fun i hi ne => pairN i (mem_erase.mpr ⟨ne,hi⟩)) 0 (d c)
      (by simp [norm c hc]) (by simp [norm c hc])
    simpa using distance
  push Not at big
  have many : ∃z : K, 4≤(pool.filter (fun i => d i=z)).card := by
    by_contra! few
    have cover : pool⊆((pool.filter (fun i => d i=9))∪(pool.filter (fun i => d i=15)))∪(pool.filter (fun i=>d i=18)) := by
      intro i hi
      rcases short (d i) (normal i hi).1 (normal i hi).2.1 (big i hi) with a|b|c
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,a⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,b⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hi,c⟩)
    have size := (card_le_card cover).trans (card_union_le _ _)
    have also := card_union_le (pool.filter (fun i=>d i=9)) (pool.filter (fun i=>d i=15))
    have l := few 9
    have m := few 15
    have r := few 18
    omega
  obtain ⟨z,bigClass⟩ := many
  let old := pool.filter (fun i=>d i=z)
  obtain ⟨h,clear,sep⟩ := repeated N pool z old (filter_subset _ _)
    (fun i hi => (norm i (mem_filter.mp hi).1).trans (by rw [(mem_filter.mp hi).2]))
    pairN (N t) (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; change 4 ≤ old.card at bigClass; omega)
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
  intro i hi
  simpa only [z0] using clear i hi

theorem thirteen_pairs (R : K→Finset K) (s : Finset K) (count : s.card=13)
    (pairs : ∀i∈s,(R i).card=2) : joint R s := by
  obtain ⟨t,ht⟩ := card_pos.mp (by omega : 0 < s.card)
  exact mixed R s t ht (Or.inl ⟨count,pairs t ht⟩) (fun i hi _ => pairs i hi)

end ToroidalSide45Layers

namespace ToroidalSide45Horizontal
open Finset

/-- Thirteen pair rows, given in a list of physical row identifiers. -/
theorem thirteen_pairs (R : K→Finset K) (ids : List K) (nd : ids.Nodup)
    (eq : ids.map (fun i=>(R i).card)=List.replicate 13 2) : Placed R ids.toFinset := by
  have len := congrArg List.length eq
  simp only [List.length_map,List.length_replicate] at len
  apply ToroidalSide45Layers.thirteen_pairs R _ ((List.toFinset_card_of_nodup nd).trans len)
  intro i hi
  have mem : (R i).card∈ids.map (fun x=>(R x).card) := List.mem_map.mpr ⟨i,List.mem_toFinset.mp hi,rfl⟩
  rw [eq] at mem
  simpa using mem

/-- Eleven arbitrary pairs plus a row of at most four marks. -/
theorem eleven_pairs (R : K→Finset K) (ids : List K) (nd : ids.Nodup) (k : ℕ) (cap : k ≤ 4)
    (eq : ids.map (fun i=>(R i).card)=k::List.replicate 11 2) : Placed R ids.toFinset := by
  obtain ⟨t,l,rfl,sz,tail⟩ := List.map_eq_cons_iff.mp eq
  have len := congrArg List.length tail
  simp only [List.length_map,List.length_replicate] at len
  apply ToroidalSide45Layers.mixed R _ t (by simp)
    (Or.inr ⟨by rw [List.toFinset_card_of_nodup nd]; simp [len],sz.le.trans cap⟩)
  intro i hi ne
  have mem := (List.mem_cons.mp (List.mem_toFinset.mp hi)).resolve_left ne
  have size : (R i).card∈l.map (fun x=>(R x).card) := List.mem_map.mpr ⟨i,mem,rfl⟩
  rw [tail] at size
  simpa using size

/-- A quad with ten pairs, and two triples with nine pairs, fit by the
ordinary descending greedy bound: the last row forbids at most 44 shifts. -/
theorem mixed_greedy (R : K→Finset K) (ids : List K) (nd : ids.Nodup)
    (sizes : ids.map (fun i=>(R i).card)=4::List.replicate 10 2 ∨
      ids.map (fun i=>(R i).card)=3::3::List.replicate 9 2) : Placed R ids.toFinset := by
  apply from_shared R univ 45 (by decide) ids nd (fun i _ => subset_univ _)
  rcases sizes with a|b <;> first | (rw [a]; decide) | (rw [b]; decide)

end ToroidalSide45Horizontal

namespace ToroidalSide45Horizontal
open Finset ToroidalSide45Profiles

private theorem with_post (R : K → Finset K) (C : Finset K) (w : ℕ) (width : C.card ≤ w)
    (ids : List K) (nd : ids.Nodup) (inside : ∀i∈ids,R i⊆C) (pre post : List ℕ)
    (eq : ids.map (fun i => (R i).card)=pre++post) (cost : shared w pre post=true)
    (start : ∀ us : List K, us.Nodup → (∀i∈us,R i⊆C) → us.map (fun i=>(R i).card)=pre → Placed R us.toFinset) :
    Placed R ids.toFinset := by
  obtain ⟨a,b,rfl,sa,sb⟩ := List.map_eq_append_iff.mp eq
  exact run R C w width b a nd inside (by rwa [sa,sb]) (start a (List.nodup_append.mp nd).1 (fun i hi=>inside i (List.mem_append_left _ hi)) sa)

/-- The three remaining horizontal shapes in the finite reduction. -/
structure ResidualPacking : Prop where
  quad_triples : ∀ (R : K → Finset K) (C : Finset K) (ids : List K), ids.Nodup →
    (∀i∈ids,R i⊆C) → C.card ≤ 45 → ids.map (fun i=>(R i).card)=[4,3,3,3,3,3] → Placed R ids.toFinset
  quads_triples : ∀ (R : K → Finset K) (C : Finset K) (ids : List K), ids.Nodup →
    (∀i∈ids,R i⊆C) → C.card ≤ 7 → ids.map (fun i=>(R i).card)=[4,4,4,3,3] → Placed R ids.toFinset
  five_quads : ∀ (R : K → Finset K) (C : Finset K) (ids : List K), ids.Nodup →
    (∀i∈ids,R i⊆C) → C.card ≤ 6 → ids.map (fun i=>(R i).card)=[5,4,4,4] → Placed R ids.toFinset


private theorem four (R : K → Finset K) (C : Finset K) (ids : List K) (nd : ids.Nodup)
    (inside : ∀i∈ids,R i⊆C) (width : C.card ≤ 6) (eq : ids.map (fun i=>(R i).card)=[4,4,4,4]) : Placed R ids.toFinset := by
  apply ToroidalSide45Four.common_six R _ C width
  · have size := congrArg List.length eq
    simpa [List.toFinset_card_of_nodup nd] using (show ids.length ≤ 4 by simpa using (le_of_eq size))
  · exact fun i hi => inside i (List.mem_toFinset.mp hi)
  · intro i hi
    have h := List.mem_map_of_mem (f:=fun i=>(R i).card) (List.mem_toFinset.mp hi)
    rw [eq] at h
    simpa using (le_of_eq (show (R i).card=4 by simpa using h))

private theorem listed_pack (res : ResidualPacking) (R : K → Finset K) (C : Finset K) (ids : List K)
    (nd : ids.Nodup) (inside : ∀i∈ids,R i⊆C) (p : ℕ × List ℕ) (listed : p∈specials)
    (width : C.card ≤ p.1) (eq : ids.map (fun i=>(R i).card)=p.2) : Placed R ids.toFinset := by
  classical
  simp only [specials,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact six_prefix R C 45 width ids nd inside [] eq (by decide)
  · exact four R C ids nd inside width eq
  · obtain ⟨U,sub,_,uc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 45≤(univ : Finset K).card)
    have inU (i) (hi:i∈ids) := (inside i hi).trans sub
    apply tail_budget R U ids nd inU 5 5 20 (by rw [uc]; decide) [5] eq <;> rw [uc] <;> decide
  · exact thirteen_pairs R ids nd eq
  · exact eleven_pairs R ids nd 3 (by decide) eq
  · exact six_prefix R C 45 width ids nd inside [2] eq (by decide)
  · apply with_post R C 6 width ids nd inside [4,4,4,4] [2] eq (by decide)
    intro ids nd inside eq
    exact four R C ids nd inside width eq
  · apply with_post R C 45 width ids nd inside [5,5,5] [2] eq (by decide)
    intro ids nd inside eq
    obtain ⟨U,sub,_,uc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 45≤(univ : Finset K).card)
    have inU (i) (hi:i∈ids) := (inside i hi).trans sub
    apply tail_budget R U ids nd inU 5 5 20 (by rw [uc]; decide) [5] eq <;> rw [uc] <;> decide
  · exact res.quad_triples R C ids nd inside width eq
  · exact res.quads_triples R C ids nd inside width eq
  · exact res.five_quads R C ids nd inside width eq
  · obtain ⟨U,sub,_,uc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 8≤(univ : Finset K).card)
    have inU (i) (hi:i∈ids) := (inside i hi).trans sub
    apply tail_budget R U ids nd inU 4 4 16 (by rw [uc]; decide) [8] eq <;> rw [uc] <;> decide
  · obtain ⟨U,sub,_,uc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 8≤(univ : Finset K).card)
    have inU (i) (hi:i∈ids) := (inside i hi).trans sub
    apply tail_budget R U ids nd inU 5 5 17 (by rw [uc]; decide) [6] eq <;> rw [uc] <;> decide
theorem from_packed (res : ResidualPacking) (R : K→Finset K) (C : Finset K) (ids : List K) (r : List ℕ)
    (nd : ids.Nodup) (inside : ∀i∈ids,R i⊆C) (eq : ids.map (fun i=>(R i).card)=r)
    (ok : packed C.card r=true) : Placed R ids.toFinset := by
  obtain ⟨p,hp,good⟩ := List.any_eq_true.mp ok
  obtain ⟨width,rows⟩ := of_decide_eq_true good
  exact listed_pack res R C ids nd inside p hp width (eq.trans rows)
end ToroidalSide45Horizontal

namespace ToroidalSide45
open Finset ToroidalThreeHorizontal ToroidalSmallColumns ToroidalSide45Numeric
open ToroidalSide40Incidence ToroidalSide45Horizontal
open ToroidalSide45Profiles

theorem horizontal (res : ResidualPacking) (R : K → Finset K) (s C : Finset K) (r : List ℕ)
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
  · exact place (from_packed res R C ids r nd support shape.symm packed)

theorem core (res : ResidualPacking) (S : Finset (K × K)) (size : S.card=45)
    (paired : ∀ p∈S, ∃ q∈S, q.2=p.2 ∧ q≠p) :
    ∃ v h : K → K, ∀ j : K, ∃! p : K × K, p∈S ∧ p.2+h (p.1+v p.2)=j := by
  classical
  apply ToroidalProfileBoard.core _ S size paired
  intro A total cols
  let C := univ.filter (fun i => (A i).Nonempty)
  obtain ⟨w,r,order,_,target,inside⟩ := ToroidalSide45Physical.arrange A total cols
  let R := row A univ w
  let s := univ.filter (fun y => 2≤(R y).card)
  exact ⟨w,horizontal res R s C r order target (fun i _ => inside i)⟩
end ToroidalSide45

namespace ToroidalSide45TripleGroup
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal ToroidalSide35Difference
abbrev K := Fin 45
variable {I : Type*} [DecidableEq I]

private theorem difference_translate (A C : Finset K) (v : K) :
    diff (shift A v) C=shift (diff A C) v := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,c,hc,e⟩ := member.mp hx
    obtain ⟨a,ha,t⟩ := mem_map.mp hy
    change a+v=y at t
    refine mem_map.mpr ⟨a-c,member.mpr ⟨a,ha,c,hc,rfl⟩,?_⟩
    change a-c+v=x
    rw [←e,←t]; abel
  · intro hx
    obtain ⟨y,hy,t⟩ := mem_map.mp hx
    obtain ⟨a,ha,c,hc,e⟩ := member.mp hy
    change y+v=x at t
    exact member.mpr ⟨a+v,mem_map.mpr ⟨a,ha,rfl⟩,c,hc,by rw [←t,←e]; abel⟩

private theorem by_moves (R : I→Finset K) (l : List (I×K)) (nd : (l.map Prod.fst).Nodup)
    (apart : l.Pairwise (fun p q => Disjoint (shift (R p.1) p.2) (shift (R q.1) q.2))) :
    ∃h : I→K,(∀p∈l,h p.1=p.2) ∧
      ∀i∈(l.map Prod.fst).toFinset, ∀j∈(l.map Prod.fst).toFinset, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  induction l with
  | nil => exact ⟨fun _=>0,by simp,by simp⟩
  | cons p l ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨step,rest⟩ := List.pairwise_cons.mp apart
    obtain ⟨h,chosen,sep⟩ := ih tail rest
    let g := Function.update h p.1 p.2
    have hp : g p.1=p.2 := by simp [g]
    have old (i) (hi:i∈l.map Prod.fst) : g i=h i := Function.update_of_ne (fun (e:i=p.1) => fresh (e ▸ hi)) _ _
    have compatible (i) (hi : i∈(l.map Prod.fst).toFinset) : Disjoint (shift (R p.1) p.2) (shift (R i) (g i)) := by
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      simpa only [old _ (List.mem_toFinset.mp hi),chosen q hq] using step q hq
    refine ⟨g,?_,?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact hp
      · exact (old _ (List.mem_map.mpr ⟨q,hq,rfl⟩)).trans (chosen q hq)
    · intro i hi j hj ne
      simp only [List.map_cons,List.toFinset_cons,mem_insert] at hi hj
      rcases hi with rfl|hi <;> rcases hj with rfl|hj
      · exact (ne rfl).elim
      · simpa only [hp] using compatible _ hj
      · simpa only [hp] using (compatible _ hi).symm
      · simpa only [old _ (List.mem_toFinset.mp hi),old _ (List.mem_toFinset.mp hj)] using sep _ hi _ hj ne

private theorem zeroShift (A : Finset K) : shift A 0=A := by
  ext x
  constructor
  · intro h
    obtain ⟨a,ha,e⟩ := mem_map.mp h
    change a+0=x at e
    simpa only [←e,add_zero] using ha
  · exact fun hx => mem_map.mpr ⟨x,hx,by change x+0=x; simp⟩

/-- Place a quad and five triples once the first two pairs of rows save at
least two forbidden shifts each for the reserved triple. -/
theorem grouped (R : I→Finset K) (q a b d e c : I) (nd : [q,a,b,d,e,c].Nodup)
    (sq : (R q).card=4) (sa : (R a).card=3) (sb : (R b).card=3) (sd : (R d).card=3)
    (se : (R e).card=3) (sc : (R c).card=3)
    (first : ∃u, Disjoint (R q) (shift (R a) u) ∧ (diff (R q∪shift (R a) u) (R c)).card ≤ 19)
    (second : ∃u, Disjoint (R b) (shift (R d) u) ∧ (diff (R b∪shift (R d) u) (R c)).card ≤ 16) :
    joint R [q,a,b,d,e,c].toFinset := by
  classical
  obtain ⟨u,qu,savedX⟩ := first
  obtain ⟨w,bw,savedY⟩ := second
  let X := R q∪shift (R a) u
  let Y := R b∪shift (R d) w
  have cx : X.card=7 := by unfold X; rw [card_union_of_disjoint qu]; simp [shift,sq,sa]
  have cy : Y.card=6 := by unfold Y; rw [card_union_of_disjoint bw]; simp [shift,sb,sd]
  obtain ⟨v,xy⟩ := any_shift X Y (by have := diff_le X Y; rw [cx,cy] at this; rw [Fintype.card_fin]; omega)
  let Z := X∪shift Y v
  have cz : Z.card=13 := by unfold Z; rw [card_union_of_disjoint xy]; simp [shift,cx,cy]
  obtain ⟨l,clear⟩ := any_shift Z (R e) (by have := diff_le Z (R e); rw [cz,se] at this; rw [Fintype.card_fin]; omega)
  have costY : (diff (shift Y v) (R c)).card ≤ 16 := by rw [difference_translate]; simpa only [shift,card_map] using (show (diff Y (R c)).card ≤ 16 from savedY)
  have costX : (diff X (R c)).card ≤ 19 := savedX
  have costZ := add_forbidden X (shift Y v) (R c)
  have costE : (diff (shift (R e) l) (R c)).card ≤ 9 := (diff_le _ _).trans_eq (by simp [shift,se,sc])
  have cost := add_forbidden Z (shift (R e) l) (R c)
  obtain ⟨j,endOk⟩ := any_shift (Z∪shift (R e) l) (R c) (by change (diff Z (R c)).card ≤ _ at costZ; rw [Fintype.card_fin]; omega)
  have splitY : shift Y v=shift (R b) v∪shift (R d) (w+v) := by
    change (R b∪shift (R d) w).map _=_
    rw [map_union]; exact congrArg₂ (·∪·) rfl (shift_twice ..)
  have inner : Disjoint (shift (R b) v) (shift (R d) (w+v)) := by
    rw [←shift_twice]
    exact (disjoint_map _).mpr bw
  let moves : List (I×K) := [(q,0),(a,u),(b,v),(d,w+v),(e,l),(c,j)]
  have all : moves.Pairwise (fun p r => Disjoint (shift (R p.1) p.2) (shift (R r.1) r.2)) := by
    simp only [Z,X,splitY,disjoint_union_left,disjoint_union_right] at xy clear endOk
    simp [moves,List.pairwise_cons,zeroShift,qu,inner] <;> tauto
  obtain ⟨h,_,ok⟩ := by_moves R moves nd all
  exact ⟨h,ok⟩

end ToroidalSide45TripleGroup

namespace ToroidalSide45Triples
open Finset
/-- Each nonzero ordered difference of C gives a labelled route from a point
of X to its translate. If two labels reach a point it is in X. -/
def closed (X C : Finset K) : Prop :=
  ∀ {u x y a b c e : K}, x∈X → y∈X → a∈C → b∈C → c∈C → e∈C →
    a≠b → c≠e → (a,b)≠(c,e) → x+(b-a)=u → y+(e-c)=u → u∈X

/-- A closed set containing an internal edge contains translates of a whole
triangle, and then of every iterate of each of its steps. -/
theorem from_edge (X C : Finset K) (hc : C.card=3) (cl : closed X C)
    (seed : ∃x∈X,∃a∈C,∃b∈C,a≠b ∧ x+(b-a)∈X)
    (p q : K) (hp : p∈C) (hq : q∈C) (pq : p≠q) :
    ∃v : K,∀k : ℕ,v+k • (q-p)∈X := by
  have fill (t a b : K) (ha : a∈C) (hb : b∈C) (ne : a≠b)
      (atA : t+a∈X) (atB : t+b∈X) (z : K) (hz : z∈C) : t+z∈X := by
    by_cases za : z=a
    · exact za ▸ atA
    by_cases zb : z=b
    · exact zb ▸ atB
    exact cl atA atB ha hz hb hz (Ne.symm za) (Ne.symm zb) (fun h=>ne (congrArg Prod.fst h)) (by abel) (by abel)
  have third : ∃z∈C,z≠p ∧ z≠q := by
    obtain ⟨z,hz,miss⟩ := exists_mem_notMem_of_card_lt_card (by simp [hc,pq] : ({p,q}:Finset K).card < C.card)
    simp only [mem_insert,mem_singleton,not_or] at miss
    exact ⟨z,hz,miss⟩
  obtain ⟨r,hr,rp,rq⟩ := third
  have move (t : K) (all : ∀z∈C,t+z∈X) : ∀z∈C,t+(q-p)+z∈X := by
    have one : t+(q-p)+p∈X := by rw [show t+(q-p)+p=t+q by abel]; exact all q hq
    have two : t+(q-p)+r∈X :=
      cl (all q hq) (all r hr) hp hr hp hq rp.symm pq (fun h=>rq (congrArg Prod.snd h))
        (by abel) (by abel)
    exact fill _ p r hp hr rp.symm one two
  obtain ⟨x,hx,a,ha,b,hb,ne,edge⟩ := seed
  let t := x-a
  have all := fill t a b ha hb ne (by simpa [t] using hx)
    (by convert edge using 1 <;> dsimp [t] <;> abel)
  have every (k : ℕ) : ∀z∈C,(t+k • (q-p))+z∈X := by
    induction k with
    | zero => simpa using all
    | succ k ih => simpa only [succ_nsmul,←add_assoc] using move (t+k • (q-p)) ih
  exact ⟨t+p,fun k => by simpa only [add_right_comm] using every k p hp⟩

end ToroidalSide45Triples

namespace ToroidalSide45Triples
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal ToroidalSide35Difference

private theorem thirteen : ∀d : K, long d=true → ∀i j : Fin 13,i.val • d=j.val • d → i=j := by decide +kernel

private theorem in_orbit {X : Finset K} {d : K} (hd : long d=true) (range : ∃v : K,∀k : ℕ,v+k • d∈X) :
    13 ≤ X.card := by
  obtain ⟨v,hv⟩ := range
  let f (i : Fin 13) := v+i.val • d
  have inj : Function.Injective f := fun i j h=>thirteen d hd i j (add_left_cancel h)
  have lower : univ.image f⊆X := by intro y hy; obtain ⟨i,_,rfl⟩ := mem_image.mp hy; exact hv i.val
  simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_fin] using card_le_card lower

private theorem translated_diff (A C : Finset K) (u : K) : diff (shift A u) C=shift (diff A C) u := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,c,hc,rfl⟩ := member.mp h
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hy
    exact mem_map.mpr ⟨a-c,member.mpr ⟨a,ha,c,hc,rfl⟩,by change a-c+u=a+u-c; abel⟩
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_map.mp h
    obtain ⟨a,ha,c,hc,rfl⟩ := member.mp hz
    exact member.mpr ⟨a+u,mem_map.mpr ⟨a,ha,rfl⟩,c,hc,by change a+u-c=a-c+u; abel⟩

private def key (t : (K×K)×(K×K)) := t.1.1-t.2.1
private def offset (t : (K×K)×(K×K)) := t.1.1-t.1.2+(t.2.2-t.2.1)

private theorem collision {A B C : Finset K} {t : (K×K)×(K×K)}
    (valid : t∈(A×ˢB)×ˢ(C×ˢC)) :
    key t∈diff A C ∩ shift (diff B C) (offset t) := by
  obtain ⟨ab,ce⟩ := mem_product.mp valid
  obtain ⟨aa,bb⟩ := mem_product.mp ab
  obtain ⟨cc,ee⟩ := mem_product.mp ce
  exact mem_inter.mpr ⟨member.mpr ⟨_,aa,_,cc,rfl⟩,
    mem_map.mpr ⟨_,member.mpr ⟨_,bb,_,ee,rfl⟩,by change t.1.2-t.2.2+offset t=key t; unfold offset key; abel⟩⟩

/-- Two placements gain two forbidden shifts against a reserved triple whose
difference subgroup has an element of order at least fifteen. -/
theorem double (A B C : Finset K) (ha : A.card=3 ∨ A.card=4) (hb : B.card=3) (hc : C.card=3)
    (wide : ∃d∈diff C C,long d=true) :
    ∃u : K, Disjoint A (shift B u) ∧ (diff (A∪shift B u) C).card + 2 ≤ (A.card+B.card)*3 := by
  classical
  by_contra! fail
  obtain ⟨d,dd,hd⟩ := wide
  obtain ⟨q,hq,p,hp,dist⟩ := member.mp dd
  have pq : p≠q := fun e=>long_pos d hd (by rw [←dist,e,sub_self])
  let X := diff A B
  have xcap : X.card ≤ 12 := by have bound := diff_le A B; rcases ha with h|h <;> rw [h,hb] at bound <;> exact bound.trans (by decide)
  let AC := diff A C
  let BC := diff B C
  let meet (u : K) := AC∩shift BC u
  have budget (u : K) (legal : u∉X) :
      ((A.card+B.card)*3 : ℕ)+(meet u).card < AC.card+BC.card+2 := by
    have excessBound := fail u (avoid legal)
    rw [diff_union,translated_diff] at excessBound
    have eq := card_union_add_card_inter AC (shift BC u)
    rw [show (shift BC u).card=BC.card from card_map _] at eq
    change (A.card+B.card)*3 < (AC∪shift BC u).card+2 at excessBound
    change (A.card+B.card)*3+(AC∩shift BC u).card<_
    omega
  have ba : AC.card ≤ A.card*3 := (diff_le A C).trans_eq (by rw [hc])
  have bb : BC.card ≤ B.card*3 := (diff_le B C).trans_eq (by rw [hc])
  have tiny (u : K) (hu : u∉X) : (meet u).card ≤ 1 := by have := budget u hu; omega
  have escape : ∃z∈X,z+d∉X := by
    by_contra! stable
    obtain ⟨a,aa⟩ := card_pos.mp (by rcases ha with h|h <;> omega : 0 < A.card)
    obtain ⟨b,bb'⟩ := card_pos.mp (by omega : 0 < B.card)
    have mem : a-b∈X := member.mpr ⟨a,aa,b,bb',rfl⟩
    have plenty := in_orbit hd ⟨a-b,ToroidalLinkedPairs.walk stable mem⟩
    omega
  obtain ⟨z,hz,free⟩ := escape
  obtain ⟨a,ina,b,inb,eq⟩ := member.mp hz
  let t : (K×K)×(K×K) := ((a,b),(p,q))
  have matchOff : offset t=z+d := by change a-b+(q-p)=z+d; rw [eq,dist]
  have hit := collision (t:=t) (mem_product.mpr ⟨mem_product.mpr ⟨ina,inb⟩,mem_product.mpr ⟨hp,hq⟩⟩)
  rw [matchOff] at hit
  have pos : 0<(meet (z+d)).card := card_pos.mpr ⟨_,hit⟩
  have use := budget (z+d) free
  have fa : AC.card=(A×ˢC).card := by rw [card_product,hc]; omega
  have fb : BC.card=(B×ˢC).card := by rw [card_product,hc]; omega
  have injA : Set.InjOn (fun z : K×K=>z.1-z.2) (A×ˢC : Finset _) := card_image_iff.mp fa
  have injB : Set.InjOn (fun z : K×K=>z.1-z.2) (B×ˢC : Finset _) := card_image_iff.mp fb
  let src := (A×ˢB)×ˢ(C×ˢC)
  have unique {t v : (K×K)×(K×K)} (ht : t∈src) (hv : v∈src) (eq : offset t=offset v)
      (off : offset t∉X) : t=v := by
    have one := tiny (offset t) off
    have sameKey := Finset.card_le_one.mp one _ (collision ht) _ (eq.symm ▸ collision hv)
    have get {x : (K×K)×(K×K)} (h : x∈src) :
        (x.1.1,x.2.1)∈A×ˢC ∧ (x.1.2,x.2.2)∈B×ˢC := by
      obtain ⟨m,n⟩ := mem_product.mp h
      exact ⟨mem_product.mpr ⟨(mem_product.mp m).1,(mem_product.mp n).1⟩,
        mem_product.mpr ⟨(mem_product.mp m).2,(mem_product.mp n).2⟩⟩
    have first := injA (get ht).1 (get hv).1 sameKey
    have sub : t.1.2-t.2.2=v.1.2-v.2.2 := by
      calc _ = key t-offset t := by unfold key offset; abel
           _ = key v-offset v := by rw [sameKey,eq]
           _ = _ := by unfold key offset; abel
    have second := injB (get ht).2 (get hv).2 sub
    have h1 := congrArg (fun z : K×K=>z.1) first
    have h2 := congrArg (fun z : K×K=>z.1) second
    have h3 := congrArg (fun z : K×K=>z.2) first
    have h4 := congrArg (fun z : K×K=>z.2) second
    exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)
  have cl : closed X C := by
    intro u x y a b c e hx hy aa bb' cc ee _ _ ne ex ey
    by_contra miss
    obtain ⟨f,hf,g,hg,fx⟩ := member.mp hx
    obtain ⟨j,hj,k,hk,jy⟩ := member.mp hy
    have off₁ : offset ((f,g),(a,b))=u := by change f-g+(b-a)=u; rw [fx,ex]
    have off₂ : offset ((j,k),(c,e))=u := by change j-k+(e-c)=u; rw [jy,ey]
    have same := unique (t:=((f,g),(a,b))) (v:=((j,k),(c,e)))
      (mem_product.mpr ⟨mem_product.mpr ⟨hf,hg⟩,mem_product.mpr ⟨aa,bb'⟩⟩)
      (mem_product.mpr ⟨mem_product.mpr ⟨hj,hk⟩,mem_product.mpr ⟨cc,ee⟩⟩)
      (off₁.trans off₂.symm) (off₁ ▸ miss)
    exact ne (congrArg Prod.snd same)
  have seed : ∃x∈X,∃a∈C,∃b∈C,a≠b ∧ x+(b-a)∈X := by
    by_contra! separated
    let T := (A×ˢB)×ˢC.offDiag
    have sub : T⊆src := by
      intro t ht
      obtain ⟨m,n⟩ := mem_product.mp ht
      have h := mem_offDiag.mp n
      exact mem_product.mpr ⟨m,mem_product.mpr ⟨h.1,h.2.1⟩⟩
    have inject : Set.InjOn offset (T : Set _) := by
      intro t ht v hv eq
      apply unique (sub ht) (sub hv) eq
      obtain ⟨m,n⟩ := mem_product.mp ht
      have h := mem_offDiag.mp n
      exact separated (t.1.1-t.1.2) (mem_image_of_mem _ m) t.2.1 h.1 t.2.2 h.2.1 h.2.2
    have cap := card_le_univ (T.image offset)
    rw [card_image_of_injOn inject,Fintype.card_fin] at cap
    simp only [T,card_product,offDiag_card,hb,hc] at cap
    rcases ha with h|h <;> omega
  have big := in_orbit hd (dist ▸ from_edge X C hc cl seed p q hp hq pq)
  omega
end ToroidalSide45Triples

namespace ToroidalSide45Triples
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal ToroidalSide35Difference
private def templates : Array (Finset K) := #[
  {0,5,10},
  {0,5,15},
  {0,5,20},
  {0,5,25},
  {0,5,30},
  {0,5,35},
  {0,9,18},
  {0,9,27},
  {0,10,20},
  {0,10,25},
  {0,10,30},
  {0,15,30}]
private def model (i : Fin 12) := templates[i.val]?.getD ∅

/-- Tabulate the actual difference-set sizes of the normalized short triples. -/
private def matrix : Array (Array ℕ) := #[
  #[5,6,7,7,7,6,9,9,7,8,8,9],
  #[6,7,7,8,7,6,9,9,7,7,7,6],
  #[7,7,7,6,6,7,9,9,8,7,7,6],
  #[7,8,6,5,6,8,9,9,7,7,7,9],
  #[7,7,6,6,7,7,9,9,8,7,7,6],
  #[6,6,7,8,7,7,9,9,7,7,7,6],
  #[9,9,9,9,9,9,5,5,9,9,9,9],
  #[9,9,9,9,9,9,5,5,9,9,9,9],
  #[7,7,8,7,8,7,9,9,5,6,6,9],
  #[8,7,7,7,7,7,9,9,6,7,6,6],
  #[8,7,7,7,7,7,9,9,6,6,7,6],
  #[9,6,6,9,6,6,9,9,9,6,6,3]]
private def fee (i j : Fin 12) := ((matrix[i.val]?).getD #[])[j.val]?.getD 0
private theorem table : ∀i j : Fin 12,(diff (model i) (model j)).card=fee i j := by decide +kernel

private def test (x y : K) := (List.finRange 12).any (fun i =>
  [0,x,y].any (fun u=>decide (({0,x,y}:Finset K)=shift (model i) u)))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem normalized (x : K) : ∀y : K,x≠0 → y≠0 → x≠y →
    long x=false → long y=false → long (y-x)=false → test x y=true := by
  fin_cases x <;> decide +kernel

private theorem describe (A : Finset K) (ca : A.card=3) (small : ¬∃d∈diff A A,long d=true) :
    ∃i : Fin 12,∃u : K,A=shift (model i) u := by
  obtain ⟨a,b,c,ab,ac,bc,shape⟩ := card_eq_three.mp ca
  have aa : a∈A := by simp [shape]
  have bb : b∈A := by simp [shape]
  have cc : c∈A := by simp [shape]
  have low (j k : K) (hj:j∈A) (hk:k∈A) : long (j-k)=false :=
    Bool.eq_false_iff.mpr (fun h=>small ⟨j-k,member.mpr ⟨j,hj,k,hk,rfl⟩,h⟩)
  let x := b-a
  let y := c-a
  have xy : x≠y := fun h=>bc (sub_left_inj.mp h)
  have good := normalized x y (fun h=>ab (sub_eq_zero.mp h).symm) (fun h=>ac (sub_eq_zero.mp h).symm) xy
    (low _ _ bb aa) (low _ _ cc aa) (by
      have eq : y-x=c-b := by dsimp [x,y]; abel
      rw [eq]; exact low _ _ cc bb)
  obtain ⟨i,_,pass⟩ := List.any_eq_true.mp good
  obtain ⟨u,_,same⟩ := List.any_eq_true.mp pass
  have norm := of_decide_eq_true same
  have first : shift ({0,x,y}:Finset K) a=A := by
    ext z
    constructor
    · intro h
      obtain ⟨t,ht,e⟩ := mem_map.mp h
      change t+a=z at e
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl|rfl
      · simpa [←e] using aa
      · simpa [←e,x] using bb
      · simpa [←e,y] using cc
    · intro h
      rw [shape] at h
      simp only [mem_insert,mem_singleton] at h
      rcases h with h|h|h <;> subst z
      · exact mem_map.mpr ⟨0,by simp,by change 0+a=a; simp⟩
      · exact mem_map.mpr ⟨x,by simp,by change b-a+a=b; simp⟩
      · exact mem_map.mpr ⟨y,by simp,by change c-a+a=c; simp⟩
  exact ⟨i,u+a,by rw [←shift_twice,←norm,first]⟩

private theorem fee_shift (A B : Finset K) (u v : K) :
    (diff (shift A u) (shift B v)).card=(diff A B).card := by
  have eq : diff (shift A u) (shift B v)=shift (diff A B) (u-v) := by
    ext z
    constructor
    · intro h
      obtain ⟨x,hx,y,hy,rfl⟩ := member.mp h
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
      exact mem_map.mpr ⟨a-b,member.mpr ⟨a,ha,b,hb,rfl⟩,by change a-b+(u-v)=a+u-(b+v); abel⟩
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_map.mp h
      obtain ⟨a,ha,b,hb,rfl⟩ := member.mp hx
      exact member.mpr ⟨a+u,mem_map.mpr ⟨a,ha,rfl⟩,b+v,mem_map.mpr ⟨b,hb,rfl⟩,by change a+u-(b+v)=a-b+(u-v); abel⟩
  rw [eq,shift,card_map]

private def fits (l : List (Fin 12)) := l.any (fun c=>decide ((l.map (fun j=>fee j c)).sum ≤ 32+fee c c))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem computation (a : Fin 12) : ∀b : Fin 12,a ≤ b → ∀c : Fin 12,b ≤ c →
    ∀d : Fin 12,c ≤ d → ∀e : Fin 12,d ≤ e → fits [a,b,c,d,e]=true := by
  fin_cases a <;> decide +kernel

private theorem five (l : List (Fin 12)) (len : l.length=5) : ∃c∈l,(l.map (fun j=>fee j c)).sum ≤ 32+fee c c := by
  let sorted := l.mergeSort (fun a b=>decide (a ≤ b))
  have perm : sorted.Perm l := List.mergeSort_perm _ _
  have sort : sorted.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) l
  have long := perm.length_eq.trans len
  have check (s : List (Fin 12)) (n : s.length=5) (sorted : s.Pairwise (·≤·)) : fits s=true := by
    rcases s with _|⟨a,l⟩; · simp at n
    rcases l with _|⟨b,l⟩; · simp at n
    rcases l with _|⟨c,l⟩; · simp at n
    rcases l with _|⟨d,l⟩; · simp at n
    rcases l with _|⟨e,l⟩; · simp at n
    rcases l with _|⟨f,l⟩
    · have p := List.pairwise_cons.mp sorted
      have q := List.pairwise_cons.mp p.2
      have r := List.pairwise_cons.mp q.2
      have t := List.pairwise_cons.mp r.2
      exact computation a b (p.1 b (by simp)) c (q.1 c (by simp)) d (r.1 d (by simp)) e (t.1 e (by simp))
    · simp at n
  obtain ⟨c,hc,pass⟩ := List.any_eq_true.mp (check sorted long sort)
  exact ⟨c,perm.mem_iff.mp hc,((perm.map (fun j=>fee j c)).sum_eq) ▸ of_decide_eq_true pass⟩

/-- Five short triples have a row for which the other four forbid at most
thirty-two shifts in total. An arbitrary four-point row adds at most twelve. -/
theorem short_budget {I : Type*} [DecidableEq I] (R : I→Finset K) (s : Finset I) (count : s.card=5)
    (three : ∀i∈s,(R i).card=3) (short : ∀i∈s,¬∃d∈diff (R i) (R i),long d=true) :
    ∃c∈s,(∑j∈s.erase c,(diff (R j) (R c)).card) ≤ 32 := by
  classical
  have has (i : I) (hi : i∈s) := describe (R i) (three i hi) (short i hi)
  let tag (i : I) := if h:i∈s then (has i h).choose else (0:Fin 12)
  have actual (i : I) (hi:i∈s) : ∃u,R i=shift (model (tag i)) u := by
    simpa only [tag,dif_pos hi] using (has i hi).choose_spec
  have charge (i j : I) (hi:i∈s) (hj:j∈s) : (diff (R i) (R j)).card=fee (tag i) (tag j) := by
    obtain ⟨u,hu⟩ := actual i hi
    obtain ⟨v,hv⟩ := actual j hj
    rw [hu,hv,fee_shift,table]
  obtain ⟨k,mem,budget⟩ := five (s.toList.map tag) (by simpa using count)
  obtain ⟨c,hc,eq⟩ := List.mem_map.mp mem
  obtain rfl := eq
  have all : ((s.toList.map tag).map (fun j=>fee j (tag c))).sum=∑i∈s,fee (tag i) (tag c) := by
    rw [List.map_map]
    exact (Multiset.sum_map_toList s.val _).trans (Finset.sum_map_val s _)
  rw [all] at budget
  have own := sum_erase_add (f:=fun j=>fee (tag j) (tag c)) s (mem_toList.mp hc)
  refine ⟨c,mem_toList.mp hc,?_⟩
  have eq := sum_congr (s₁:=s.erase c) rfl (fun i hi => charge i c (mem_of_mem_erase hi) (mem_toList.mp hc))
  omega
end ToroidalSide45Triples

namespace ToroidalSide45Triples
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal ToroidalSide35Difference
variable {I : Type*} [DecidableEq I]

set_option maxHeartbeats 1400000 in
/-- A quad and five triples on the 45-cycle admit disjoint translates.
Choose a triple to place last, then use its long or short internal differences. -/
theorem quad_five_triples (R : I→Finset K) (ids : List I) (nd : ids.Nodup)
    (eq : ids.map (fun i=>(R i).card)=[4,3,3,3,3,3]) :
    ToroidalSide45Horizontal.Placed R ids.toFinset := by
  classical
  obtain ⟨q,l,rfl,hq,tail⟩ := List.map_eq_cons_iff.mp eq
  have len := congrArg List.length tail
  simp only [List.length_map] at len
  change l.length=5 at len
  let s := l.toFinset
  have count : s.card=5 := (List.toFinset_card_of_nodup (List.nodup_cons.mp nd).2).trans len
  have three (i) (hi:i∈s) : (R i).card=3 := by
    have h : (R i).card∈l.map (fun x=>(R x).card) := List.mem_map.mpr ⟨i,List.mem_toFinset.mp hi,rfl⟩
    rw [tail] at h
    simpa using h
  have choice : ∃c∈s, (∃z∈diff (R c) (R c),long z=true) ∨
      (∑j∈s.erase c,(diff (R j) (R c)).card) ≤ 32 := by
    by_cases high : ∃c∈s, ∃z∈diff (R c) (R c),long z=true
    · obtain ⟨c,hc,h⟩ := high; exact ⟨c,hc,Or.inl h⟩
    · obtain ⟨c,hc,h⟩ := short_budget R s count three (fun i hi h => high ⟨i,hi,h⟩)
      exact ⟨c,hc,Or.inr h⟩
  obtain ⟨c,hc,choice⟩ := choice
  have ml : c∈l := List.mem_toFinset.mp hc
  have move := List.perm_cons_erase ml
  have four : (l.erase c).length=4 := by have h := move.length_eq; simp only [List.length_cons] at h; omega
  obtain ⟨a,b,d,e,shape⟩ := List.length_eq_four.mp four
  rw [shape] at move
  have perm : (q::l).Perm [q,a,b,d,e,c] := (move.trans (by simpa using (List.perm_middle (l₁:=[a,b,d,e]) (l₂:=[]) (a:=c)).symm)).cons q
  have nodig := perm.nodup_iff.mp nd
  have all : (q::l).toFinset=[q,a,b,d,e,c].toFinset := List.toFinset_eq_of_perm _ _ perm
  rw [all]
  have sz (i) (hi:i∈[a,b,d,e]) : (R i).card=3 := three i (List.mem_toFinset.mpr (move.mem_iff.mpr (List.mem_cons_of_mem c hi)))
  have sa := sz a (by simp)
  have sb := sz b (by simp)
  have sd := sz d (by simp)
  have se := sz e (by simp)
  have sc := three c hc
  rcases choice with wide|cheap
  · obtain ⟨u,free,bound⟩ := double (R q) (R a) (R c) (Or.inr hq) sa sc wide
    obtain ⟨v,other,limit⟩ := double (R b) (R d) (R c) (Or.inl sb) sd sc wide
    rw [hq,sa] at bound
    rw [sb,sd] at limit
    exact ToroidalSide45TripleGroup.grouped R q a b d e c nodig hq sa sb sd se sc
      ⟨u,free,by omega⟩ ⟨v,other,by omega⟩
  · have er : s=insert c [a,b,d,e].toFinset := by simpa [s] using List.toFinset_eq_of_perm _ _ move
    have last : c∉[q,a,b,d,e].toFinset := by
      have cross := (List.nodup_append.mp (show ([q,a,b,d,e]++[c]).Nodup from nodig)).2.2
      exact fun h => cross _ (List.mem_toFinset.mp h) _ (by simp) rfl
    have fresh : c∉[a,b,d,e].toFinset := fun h=>last (by simp only [List.toFinset_cons,mem_insert] at *; tauto)
    have qfresh : q∉[a,b,d,e].toFinset := by
      intro h
      exact (List.nodup_cons.mp nodig).1 ((List.mem_append_left [c] (List.mem_toFinset.mp h)))
    rw [er,erase_insert fresh] at cheap
    have pre := (List.nodup_append.mp (show ([q,a,b,d,e]++[c]).Nodup from nodig)).1
    have prior := ToroidalSide45Horizontal.from_shared R univ 45 (by decide) [q,a,b,d,e] pre (fun i _=>subset_univ _)
      (by simp only [List.map_cons,List.map_nil,hq,sa,sb,sd,se]; decide)
    have cut := diff_le (R q) (R c)
    rw [hq,sc] at cut
    have room : (∑j∈[q,a,b,d,e].toFinset,(diff (R j) (R c)).card)<45 := by
      rw [List.toFinset_cons,sum_insert qfresh]; omega
    have placed := ToroidalSide45Four.insert_row R [q,a,b,d,e].toFinset c last prior room
    have sets : [q,a,b,d,e,c].toFinset=insert c [q,a,b,d,e].toFinset := by ext; simp; tauto
    rwa [sets]

end ToroidalSide45Triples

namespace ToroidalSide45QuadTriple
structure Hist where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  deriving DecidableEq

def mass (x : Hist) := x.a+x.b+x.c+x.d+x.e
def plus (x y : Hist) : Hist := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d,x.e+y.e⟩
def dot (x y : Hist) := x.a*y.a+x.b*y.b+x.c*y.c+x.d*y.d+x.e*y.e
def turn (x : Hist) (k : Fin 5) : Hist := match k.val with
  | 0 => x
  | 1 => ⟨x.e,x.a,x.b,x.c,x.d⟩
  | 2 => ⟨x.d,x.e,x.a,x.b,x.c⟩
  | 3 => ⟨x.c,x.d,x.e,x.a,x.b⟩
  | _ => ⟨x.b,x.c,x.d,x.e,x.a⟩

def good (x : Hist) : Prop :=
  (0 < x.a ∧ 0 < x.b ∧ 0 < x.c ∧ 0 < x.d ∧ 0 < x.e) ∨ 4 ≤ x.a ∨ 4 ≤ x.b ∨ 4 ≤ x.c ∨ 4 ≤ x.d ∨ 4 ≤ x.e
instance (x : Hist) : Decidable (good x) := by unfold good; infer_instance

private def tails (n a : ℕ) : List Hist :=
  (List.range (n-a+1)).flatMap fun b => (List.range (n-a-b+1)).flatMap fun c =>
    (List.range (n-a-b-c+1)).map fun d => ⟨a,b,c,d,n-a-b-c-d⟩
private def shapes (n : ℕ) := (List.range (n+1)).flatMap (tails n)

private theorem in_tails (x : Hist) (n : ℕ) (size : mass x=n) : x∈tails n x.a := by
  obtain ⟨a,b,c,d,e⟩ := x
  change a+b+c+d+e=n at size
  change (Hist.mk a b c d e)∈tails n a
  apply List.mem_flatMap.mpr
  refine ⟨b,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ?_⟩
  refine ⟨c,List.mem_range.mpr (by omega),List.mem_map.mpr ?_⟩
  exact ⟨d,List.mem_range.mpr (by omega),by congr 1; omega⟩

private theorem in_shapes (x : Hist) (n : ℕ) (size : mass x=n) : x∈shapes n :=
  List.mem_flatMap.mpr ⟨x.a,List.mem_range.mpr (by unfold mass at size; omega),in_tails x n size⟩

def flat : Hist := ⟨3,3,3,3,3⟩

private def ok (stage : ℕ) (x y : Hist) : Bool :=
  decide (∃k : Fin 5,dot x (turn y k)<9 ∧
    (stage=0 → good (plus x (turn y k))) ∧ (stage=1 → plus x (turn y k)≠flat))
private def audit (stage n m a : ℕ) :=
  (tails n a).all fun x => decide (stage=1 ∧ ¬good x) || decide (stage=2 ∧ x=flat) ||
    (shapes m).all (ok stage x)

private theorem recover (stage n m : ℕ) (x y : Hist) (xm : mass x=n) (ym : mass y=m)
    (pre : stage=1 → good x) (non : stage=2 → x≠flat) (pass : audit stage n m x.a=true) :
    ∃k : Fin 5,dot x (turn y k)<9 ∧
    (stage=0 → good (plus x (turn y k))) ∧ (stage=1 → plus x (turn y k)≠flat) := by
  have run := List.all_eq_true.mp pass x (in_tails x n xm)
  simp only [Bool.or_eq_true_iff,decide_eq_true_eq] at run
  rcases run with (⟨e,h⟩|⟨e,h⟩)|all
  · exact (h (pre e)).elim
  · exact (non e h).elim
  · exact of_decide_eq_true (List.all_eq_true.mp all y (in_shapes y m ym))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem tab0 (a : ℕ) (hi : a ≤ 4) : audit 0 4 4 a=true := by interval_cases a <;> decide +kernel
theorem quad_quad (x y : Hist) (xm : mass x=4) (ym : mass y=4) :
    ∃k : Fin 5,dot x (turn y k)<9 ∧ good (plus x (turn y k)) := by
  obtain ⟨k,space,next,_⟩ := recover 0 4 4 x y xm ym (by intro h; omega) (by intro h; omega)
    (tab0 x.a (by unfold mass at xm; omega))
  exact ⟨k,space,next rfl⟩

theorem third (x y : Hist) (xm : mass x=8) (ym : mass y=4) (before : good x) :
    ∃k : Fin 5,dot x (turn y k)<9 ∧ good (plus x (turn y k)) := by
  have total : dot x (turn y 0)+dot x (turn y 1)+dot x (turn y 2)+dot x (turn y 3)+dot x (turn y 4)=mass x*mass y := by
    simp [dot,turn,mass]; ring
  rw [xm,ym] at total
  have enough : ∃k : Fin 5,dot x (turn y k)<9 := by
    by_contra! no
    have := no 0; have := no 1; have := no 2; have := no 3; have := no 4; omega
  obtain ⟨k,hk⟩ := enough
  exact ⟨k,hk,by unfold good plus at *; simp only at *; omega⟩


private theorem sum_turns (x y : Hist) :
    dot x (turn y 0)+dot x (turn y 1)+dot x (turn y 2)+dot x (turn y 3)+dot x (turn y 4)=mass x*mass y := by
  simp [dot,turn,mass]; ring

private theorem rotation_unique (y : Hist) (ym : mass y=3) : Function.Injective (turn y) := by
  have checked : (shapes 3).all (fun z=>decide (Function.Injective (turn z)))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked y (in_shapes y 3 ym))

private theorem plus_cancel (x : Hist) : Function.Injective (plus x) := by
  rintro ⟨a,b,c,d,e⟩ ⟨f,g,h,i,j⟩ eq
  simpa [plus] using eq

private theorem positive_dot (x y : Hist)
    (pos : 0 < x.a ∧ 0 < x.b ∧ 0 < x.c ∧ 0 < x.d ∧ 0 < x.e) : mass y ≤ dot x y := by
  obtain ⟨a,b,c,d,e⟩ := pos
  have h1 := Nat.mul_le_mul_right y.a a
  have h2 := Nat.mul_le_mul_right y.b b
  have h3 := Nat.mul_le_mul_right y.c c
  have h4 := Nat.mul_le_mul_right y.d d
  have h5 := Nat.mul_le_mul_right y.e e
  simp only [Nat.one_mul] at h1 h2 h3 h4 h5
  unfold mass dot; omega

/-- The five collision counts sum to 36. If a cheap rotation makes all
five occupancies three, every class already contains a mark. Four other
rotations cannot each cost nine, since the cheap rotation costs at least three. -/
theorem penultimate (x y : Hist) (xm : mass x=12) (ym : mass y=3) (before : good x) :
    ∃k : Fin 5,dot x (turn y k)<9 ∧ plus x (turn y k)≠flat := by
  have total := sum_turns x y
  rw [xm,ym] at total
  have existsCheap : ∃k : Fin 5, dot x (turn y k)<9 := by
    by_contra! none
    have := none 0; have := none 1; have := none 2; have := none 3; have := none 4; omega
  obtain ⟨k,cheap⟩ := existsCheap
  by_cases uniform : plus x (turn y k)=flat
  · have pos : 0 < x.a ∧ 0 < x.b ∧ 0 < x.c ∧ 0 < x.d ∧ 0 < x.e := by
      simp only [plus,flat,Hist.mk.injEq] at uniform
      unfold good at before
      omega
    have floorCost (j : Fin 5) : 3 ≤ dot x (turn y j) := by
      have value := positive_dot x (turn y j) pos
      have unchanged : mass (turn y j)=mass y := by fin_cases j <;> simp [mass,turn] <;> omega
      rwa [unchanged,ym] at value
    have f0 := floorCost 0; have f1 := floorCost 1; have f2 := floorCost 2; have f3 := floorCost 3; have f4 := floorCost 4
    have other : ∃j : Fin 5, j≠k ∧ dot x (turn y j)<9 := by
      by_contra! no
      have sep (j : Fin 5) : j=k ∨ 9 ≤ dot x (turn y j) := or_iff_not_imp_left.mpr (no j)
      have h0 := sep 0; have h1 := sep 1; have h2 := sep 2; have h3 := sep 3; have h4 := sep 4
      fin_cases k <;> norm_num at h0 h1 h2 h3 h4 <;> omega
    obtain ⟨j,ne,room⟩ := other
    refine ⟨j,room,fun eq => ne (rotation_unique y ym (plus_cancel x (eq.trans uniform.symm)))⟩
  · exact ⟨k,cheap,uniform⟩

set_option maxHeartbeats 2000000 in
/-- If all five possible shifts cost at least nine, their sum 45 forces
all five costs to equal nine. The 35 possible triples yield small linear
systems; in each system the only solution has all occupancies equal to three. -/
theorem last (x y : Hist) (xm : mass x=15) (ym : mass y=3) (before : x≠flat) :
    ∃k : Fin 5,dot x (turn y k)<9 := by
  by_contra! no
  have h0 := no 0; have h1 := no 1; have h2 := no 2; have h3 := no 3; have h4 := no 4
  have total := sum_turns x y
  rw [xm,ym] at total
  have k0 : dot x (turn y 0)=9 := by omega
  have k1 : dot x (turn y 1)=9 := by omega
  have k2 : dot x (turn y 2)=9 := by omega
  have k3 : dot x (turn y 3)=9 := by omega
  have k4 : dot x (turn y 4)=9 := by omega
  apply before
  clear total no h0 h1 h2 h3 h4 before
  obtain ⟨a,b,c,d,e⟩ := x
  change a+b+c+d+e=15 at xm
  change (Hist.mk a b c d e)=(Hist.mk 3 3 3 3 3)
  have possible := in_shapes y 3 ym
  change y∈[⟨0,0,0,0,3⟩,⟨0,0,0,1,2⟩,⟨0,0,0,2,1⟩,⟨0,0,0,3,0⟩,⟨0,0,1,0,2⟩,⟨0,0,1,1,1⟩,⟨0,0,1,2,0⟩,⟨0,0,2,0,1⟩,⟨0,0,2,1,0⟩,⟨0,0,3,0,0⟩,⟨0,1,0,0,2⟩,⟨0,1,0,1,1⟩,⟨0,1,0,2,0⟩,⟨0,1,1,0,1⟩,⟨0,1,1,1,0⟩,⟨0,1,2,0,0⟩,⟨0,2,0,0,1⟩,⟨0,2,0,1,0⟩,⟨0,2,1,0,0⟩,⟨0,3,0,0,0⟩,⟨1,0,0,0,2⟩,⟨1,0,0,1,1⟩,⟨1,0,0,2,0⟩,⟨1,0,1,0,1⟩,⟨1,0,1,1,0⟩,⟨1,0,2,0,0⟩,⟨1,1,0,0,1⟩,⟨1,1,0,1,0⟩,⟨1,1,1,0,0⟩,⟨1,2,0,0,0⟩,⟨2,0,0,0,1⟩,⟨2,0,0,1,0⟩,⟨2,0,1,0,0⟩,⟨2,1,0,0,0⟩,⟨3,0,0,0,0⟩] at possible
  simp only [List.mem_cons,List.not_mem_nil,or_false] at possible
  rcases possible with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [dot,turn] at k0 k1 k2 k3 k4 <;>
    simp only [Hist.mk.injEq] <;> omega

end ToroidalSide45QuadTriple

namespace ToroidalSide45QuadTriple
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal ToroidalSide35Difference
abbrev K := Fin 45
def residue (x : K) : Fin 5 := ⟨x.val%5,by omega⟩
def part (F : Finset K) (r : Fin 5) := F.filter (fun x=>residue x=r)
def hist (F : Finset K) : Hist :=
  ⟨(part F 0).card,(part F 1).card,(part F 2).card,(part F 3).card,(part F 4).card⟩

private theorem res_add : ∀x y : K,residue (x+y)=residue x+residue y := by decide +kernel

theorem size (A : Finset K) : mass (hist A)=A.card := by
  have h := card_eq_sum_card_fiberwise (s:=A) (t:=univ) (f:=residue) (fun x _=>mem_univ _)
  simpa [mass,hist,part,Fin.sum_univ_succ,Nat.add_assoc] using h.symm

private theorem part_shift (A : Finset K) (u : K) (r : Fin 5) :
    part (shift A u) r = shift (part A (r-residue u)) u := by
  ext x
  constructor
  · intro hx
    obtain ⟨mf,rx⟩ := mem_filter.mp hx
    obtain ⟨z,mz,ze⟩ := mem_map.mp mf
    change z+u=x at ze
    rw [←ze,res_add] at rx
    exact mem_map.mpr ⟨z,mem_filter.mpr ⟨mz,eq_sub_of_add_eq rx⟩,ze⟩
  · intro hx
    obtain ⟨z,hz,ze⟩ := mem_map.mp hx
    obtain ⟨mz,rz⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨mem_map.mpr ⟨z,mz,ze⟩,?_⟩
    change z+u=x at ze
    rw [←ze,res_add,rz,sub_add_cancel]

theorem hist_shift (A : Finset K) (u : K) (k : Fin 5) (eq : residue u=k) :
    hist (shift A u)=turn (hist A) k := by
  have each (r : Fin 5) : (part (shift A u) r).card=(part A (r-k)).card := by
    rw [part_shift,eq]; exact card_map _
  unfold hist
  simp only [each]
  fin_cases k <;> rfl

private theorem plus_hist (F A : Finset K) (free : Disjoint F A) : hist (F∪A)=plus (hist F) (hist A) := by
  have each (r : Fin 5) : (part (F∪A) r).card=(part F r).card+(part A r).card := by
    have eq : part (F∪A) r=part F r∪part A r := by ext x; simp [part]; tauto
    rw [eq]; exact card_union_of_disjoint (free.mono (filter_subset _ _) (filter_subset _ _))
  simp [hist,plus,each]

/-- Realize one rotation of the five residue counts. For a fixed residue
of the shift, nine offsets are available. -/
theorem physical (F A : Finset K) (k : Fin 5) (room : dot (hist F) (turn (hist A) k)<9) :
    ∃ u : K, Disjoint F (shift A u) ∧ hist (F∪shift A u)=plus (hist F) (turn (hist A) k) := by
  classical
  let v : K := ⟨k.val,by have := k.isLt; omega⟩
  have spec : residue v=k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
  let B := shift A v
  have bh : hist B=turn (hist A) k := hist_shift A v k spec
  let bad := univ.biUnion (fun r : Fin 5=>diff (part F r) (part B r))
  have bound : bad.card ≤ dot (hist F) (hist B) := by
    apply (card_biUnion_le ..).trans
    have h := Finset.sum_le_sum (s:= (univ : Finset (Fin 5))) (fun r _ => diff_le (part F r) (part B r))
    simpa [dot,hist,Fin.sum_univ_succ,Nat.add_assoc] using h
  have nine : (part univ 0).card=9 := by decide +kernel
  obtain ⟨z,hz,miss⟩ := exists_mem_notMem_of_card_lt_card (by rw [nine]; exact bound.trans_lt (bh ▸ room) : bad.card<(part univ 0).card)
  have zero := (mem_filter.mp hz).2
  have clear : Disjoint F (shift B z) := by
    apply disjoint_left.mpr
    intro y hy hzy
    obtain ⟨x,hx,eq⟩ := mem_map.mp hzy
    change x+z=y at eq
    have same : residue x=residue y := by rw [←eq,res_add,zero,add_zero]
    exact miss (mem_biUnion.mpr ⟨residue y,mem_univ _,member.mpr ⟨y,mem_filter.mpr ⟨hy,rfl⟩,x,mem_filter.mpr ⟨hx,same⟩,by rw [←eq]; abel⟩⟩)
  have keep : hist (shift B z)=hist B := hist_shift B z 0 zero
  have final : hist (F∪shift B z)=plus (hist F) (turn (hist A) k) :=
    (plus_hist F (shift B z) clear).trans (congrArg (plus (hist F)) (keep.trans bh))
  change Disjoint F (shift (shift A v) z) at clear
  change hist (F∪shift (shift A v) z)=_ at final
  rw [shift_twice] at clear final
  exact ⟨v+z,clear,final⟩

end ToroidalSide45QuadTriple

namespace ToroidalSide45QuadTriple
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal
variable {I : Type*} [DecidableEq I]

private theorem attach (R : I→Finset K) (p : Pack R) (i : I) (fresh : i∉p.rows)
    (k : Fin 5) (room : dot (hist p.occupied) (turn (hist (R i)) k)<9) :
    ∃q : Pack R,q.rows=insert i p.rows ∧ hist q.occupied=plus (hist p.occupied) (turn (hist (R i)) k)
      ∧ q.occupied.card=p.occupied.card+(R i).card := by
  obtain ⟨u,free,counts⟩ := physical p.occupied (R i) k room
  refine ⟨p.put i fresh u free,rfl,counts,?_⟩
  change (p.occupied∪shift (R i) u).card=_
  rw [card_union_of_disjoint free]; simp [shift]

private theorem start (R : I→Finset K) (i : I) :
    ∃p : Pack R,p.rows={i} ∧ p.occupied.card=(R i).card := by
  let p := (Pack.empty R).put i (by simp [Pack.empty]) 0 (by simp [Pack.empty])
  exact ⟨p,rfl,by simp [p,Pack.put,Pack.empty,shift]⟩

/-- On the 45-cycle, three arbitrary four-point rows and two arbitrary
three-point rows have pairwise disjoint translates. -/
theorem place (R : I→Finset K) (ids : List I) (nd : ids.Nodup)
    (eq : ids.map (fun i=>(R i).card)=[4,4,4,3,3]) :
    ToroidalSide45Horizontal.Placed R ids.toFinset := by
  classical
  obtain ⟨a,l,rfl,ha,eq⟩ := List.map_eq_cons_iff.mp eq
  obtain ⟨b,l,rfl,hb,eq⟩ := List.map_eq_cons_iff.mp eq
  obtain ⟨c,l,rfl,hc,eq⟩ := List.map_eq_cons_iff.mp eq
  obtain ⟨d,l,rfl,hd,eq⟩ := List.map_eq_cons_iff.mp eq
  obtain ⟨e,l,rfl,he,eq⟩ := List.map_eq_cons_iff.mp eq
  have empty := List.map_eq_nil_iff.mp eq
  subst l
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or,List.nodup_nil,and_true] at nd
  obtain ⟨p,hp,cp⟩ := start R a
  obtain ⟨kb,sb,gb⟩ := quad_quad (hist p.occupied) (hist (R b)) (by rw [size,cp,ha]) (by rw [size,hb])
  obtain ⟨q,hq,cq,mq⟩ := attach R p b (by simp [hp]; grind) kb sb
  obtain ⟨kc,sc,gc⟩ := third (hist q.occupied) (hist (R c)) (by rw [size,mq,cp,ha,hb])
    (by rw [size,hc]) (cq ▸ gb)
  obtain ⟨z,hz,cz,mz⟩ := attach R q c (by simp [hq,hp]; grind) kc sc
  obtain ⟨kd,sd,gd⟩ := penultimate (hist z.occupied) (hist (R d)) (by rw [size,mz,mq,cp,ha,hb,hc])
    (by rw [size,hd]) (cz ▸ gc)
  obtain ⟨t,ht,ct,mt⟩ := attach R z d (by simp [hz,hq,hp]; grind) kd sd
  obtain ⟨ke,se⟩ := last (hist t.occupied) (hist (R e)) (by rw [size,mt,mz,mq,cp,ha,hb,hc,hd])
    (by rw [size,he]) (ct ▸ gd)
  obtain ⟨u,hu,_,_⟩ := attach R t e (by simp [ht,hz,hq,hp]; grind) ke se
  have all : u.rows=[a,b,c,d,e].toFinset := by ext; simp [hu,ht,hz,hq,hp]; tauto
  exact ⟨u.move,all ▸ u.apart⟩

end ToroidalSide45QuadTriple

namespace ToroidalSide45Four
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal ToroidalSide35Difference

/-- A row has a single residue precisely when this scalar map is constant on it. -/
def Mono (m : ℕ) (A : Finset K) := ∃ r : K, ∀a∈A,m•a=r
def fiber (m : ℕ) (r : K) := (univ : Finset K).filter (fun a=>m•a=r)

private theorem fiber_card (m : ℕ) (hm : m=9 ∨ m=15) : ∀a : K,(fiber m (m•a)).card=m := by
  rcases hm with rfl|rfl <;> decide +kernel

private theorem slice (m : ℕ) (A B : Finset K) (mixed : ¬Mono m A) (r : K) :
    ((diff B A)∩fiber m r).card ≤ B.card*(A.card-1) := by
  classical
  let T (b : K) := A.filter (fun a=>m•(b-a)=r)
  have small (b) : (T b).card ≤ A.card-1 := by
    have le : T b⊆A := filter_subset _ _
    have ne : T b≠A := by
      intro eq
      apply mixed
      refine ⟨m•b-r,fun a ha=>?_⟩
      have S : a∈T b := eq ▸ ha
      have h := (mem_filter.mp S).2
      rw [nsmul_sub] at h
      rw [←h]; abel
    have lt := card_lt_card (ssubset_of_subset_of_ne le ne)
    omega
  let D (b : K) := (T b).image (fun a=>b-a)
  have inc : (diff B A)∩fiber m r ⊆ B.biUnion D := by
    intro z hz
    obtain ⟨hd,hc⟩ := mem_inter.mp hz
    obtain ⟨b,hb,a,ha,rfl⟩ := member.mp hd
    exact mem_biUnion.mpr ⟨b,hb,mem_image_of_mem _ (mem_filter.mpr ⟨ha,(mem_filter.mp hc).2⟩)⟩
  calc _ ≤ (B.biUnion D).card := card_le_card inc
       _ ≤ ∑b∈B,(D b).card := card_biUnion_le
       _ ≤ ∑_b∈B,(A.card-1) := sum_le_sum (fun b _=>card_image_le.trans (small b))
       _ = _ := by simp

private theorem swap (P Q : Finset K) : (diff Q P).card=(diff P Q).card := by
  have le (A B : Finset K) : (diff A B).card≤(diff B A).card := by
    apply card_le_card_of_injOn (fun d : K => -d) _ (fun _ _ _ _ e=>neg_injective e)
    intro d hd
    obtain ⟨a,ha,b,hb,rfl⟩ := member.mp hd
    exact member.mpr ⟨b,hb,a,ha,by abel⟩
  exact le_antisymm (le Q P) (le P Q)

private theorem constant_of_growth (P Q : Finset K) (m s t u : ℕ)
    (p : P.card=s) (q : Q.card=s) (pos : 0 < s) (maj : s<2*u) (energy : u+t ≤ 2*s)
    (small : (diff P Q).card ≤ t)
    (forced : ∀ h : ℕ,h∣45 → s ≤ h → h*u ≤ s*s → h=m) :
    ∀a∈P,∀b∈P,m•a=m•b := by
  obtain ⟨H,set,lo,hi⟩ := difference_subgroup_budget p q pos maj energy small
  have size := forced (Nat.card H) (by simpa using H.card_addSubgroup_dvd_card) lo hi
  intro a ha b hb
  have inH : a-b∈H := by
    change a-b∈(H : Set K)
    rw [set]
    exact member.mpr ⟨a,ha,b,hb,rfl⟩
  have zero : Nat.card H • (⟨a-b,inH⟩ : H)=0 := card_nsmul_eq_zero'
  have z := congrArg (fun h:H=>(h:K)) zero
  change Nat.card H • (a-b) = 0 at z
  rw [size,nsmul_sub] at z
  exact sub_eq_zero.mp z

private theorem covers (m : ℕ) (hm : m=9 ∨ m=15) (P Q : Finset K) (p q : K) (_hp:p∈P) (_hq:q∈Q)
    (pc : ∀a∈P, m•a=m•p) (qc : ∀b∈Q,m•b=m•q) (large : m < P.card+Q.card) :
    fiber m (m•(p-q)) ⊆ diff P Q := by
  intro z hz
  have zc := (mem_filter.mp hz).2
  let G := fiber m (m•p)
  have pG : P⊆G := fun a ha=>mem_filter.mpr ⟨mem_univ _,pc a ha⟩
  have qG : shift Q z⊆G := by
    intro a ha
    obtain ⟨b,hb,eq⟩ := mem_map.mp ha
    change b+z=a at eq; subst a
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [nsmul_add,qc b hb,zc,nsmul_sub]; abel
  have cap := card_le_card (union_subset pG qG)
  have sum := card_union_add_card_inter P (shift Q z)
  have fg : G.card=m := fiber_card m hm p
  have cq : (shift Q z).card=Q.card := card_map _
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0<(P∩shift Q z).card)
  obtain ⟨b,hb,eq⟩ := mem_map.mp (mem_inter.mp ha).2
  change b+z=a at eq
  exact member.mpr ⟨a,(mem_inter.mp ha).1,b,hb,by rw [←eq]; abel⟩

/-- When size forces both shift sets into the same type of coset, a mixed
last row excludes a full coset of forbidden differences. -/
theorem mixed_offsets (m s t u : ℕ) (hm : m=9 ∨ m=15) (A B P Q : Finset K)
    (a : P.card=s) (b : Q.card=s) (mixed : ¬Mono m A)
    (cost : (diff B A).card ≤ t) (cheap : B.card*(A.card-1) < m)
    (pos : 0 < s) (maj : s<2*u) (energy : u+t ≤ 2*s) (crowd : m<2*s)
    (forced : ∀ h : ℕ,h∣45 → s ≤ h → h*u ≤ s*s → h=m) :
    ∃x∈P,∃y∈Q,Disjoint (shift A x) (shift B y) := by
  classical
  by_contra! fail
  have sub : diff P Q ⊆ diff B A := by
    intro d hd
    obtain ⟨x,hx,y,hy,rfl⟩ := member.mp hd
    obtain ⟨z,za,zb⟩ := not_disjoint_iff.mp (fail x hx y hy)
    obtain ⟨i,hi,ei⟩ := mem_map.mp za
    obtain ⟨j,hj,ej⟩ := mem_map.mp zb
    change i+x=z at ei; change j+y=z at ej
    exact member.mpr ⟨j,hj,i,hi,sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm] using ej.trans ei.symm)⟩
  have lim := (card_le_card sub).trans cost
  have cp := constant_of_growth P Q m s t u a b pos maj energy lim forced
  have cq := constant_of_growth Q P m s t u b a pos maj energy (by rw [swap]; exact lim) forced
  obtain ⟨p,hp⟩ := card_pos.mp (pos.trans_eq a.symm)
  obtain ⟨q,hq⟩ := card_pos.mp (pos.trans_eq b.symm)
  have full := (covers m hm P Q p q hp hq (fun k hk=>cp k hk p hp) (fun k hk=>cq k hk q hq)
    (by omega)).trans sub
  have cap := (card_le_card (subset_inter full (Subset.rfl))).trans (slice m A B mixed (m•(p-q)))
  rw [fiber_card m hm] at cap
  omega

end ToroidalSide45Four

namespace ToroidalSide45Fifteen
open Finset ToroidalLinkedPairs ToroidalThreeHorizontal ToroidalSide35Difference ToroidalSide38Parity
abbrev L := Fin 15

def fits (A B : Finset L) := ∃t,Disjoint A (shift B t)

/-- A pair covering all fifteen differences has a unique doubled difference. -/
private theorem spike (A B : Finset L) (ca : A.card=4) (cb : B.card=4) (stuck : ¬fits A B) :
    ∃e : L,∀d,reps A B d=1+(if d=e then 1 else 0) := by
  classical
  have all (d : L) : 1 ≤ reps A B d := by
    have hd : d∈diff A B := by by_contra no; exact stuck ⟨d,avoid no⟩
    obtain ⟨a,ha,b,hb,eq⟩ := member.mp hd
    exact card_pos.mpr ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,eq⟩⟩
  have sum : (∑d,reps A B d)=16 := by rw [ToroidalSide38Parity.mass,ca,cb]
  have extra : ∃e,2 ≤ reps A B e := by
    by_contra! h
    have le : (∑d,reps A B d) ≤ ∑_d : L,1 := by
      exact sum_le_sum (fun d _ => by have := h d; omega)
    simp [sum] at le
  obtain ⟨e,he⟩ := extra
  let f (d : L) : ℕ := 1+(if d=e then 1 else 0)
  have lower (d) : f d ≤ reps A B d := by by_cases eq:d=e <;> simp [f,eq,he,all]
  have fs : (∑d,f d)=16 := by simp [f,sum_add_distrib]
  refine ⟨e,fun d =>?_⟩
  change _=f d
  by_contra ne
  have lt := lt_of_le_of_ne (lower d) (fun h=>ne h.symm)
  have := sum_lt_sum (s:=univ) (fun k _=>lower k) ⟨d,mem_univ _,lt⟩
  omega

private theorem count_twice (A B C : Finset L) (z : L) :
    (∑c∈C,reps A B (z+c))=∑b∈B,reps A C (z+b) := by
  simp_rw [ToroidalSide38Parity.expanded]
  rw [sum_comm (s:=C) (t:=A),sum_comm (s:=B) (t:=A)]
  apply sum_congr rfl
  intro a _
  rw [sum_comm (s:=C) (t:=B)]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  have eq : a-b=z+c ↔ a-c=z+b := by
    rw [sub_eq_iff_eq_add,sub_eq_iff_eq_add]
    rw [add_right_comm]
  simp only [eq]

private theorem value (C : Finset L) (z e : L) :
    (∑c∈C,(1+(if z+c=e then 1 else 0):ℕ))=C.card+(if e-z∈C then 1 else 0) := by
  have eq (c : L) : z+c=e ↔ c=e-z := by rw [eq_sub_iff_add_eq,add_comm]
  simp [eq,sum_add_distrib]

/-- Among any three four-point subsets of a 15-cycle, some two can share
the cycle after translation. -/
theorem some_pair (A B C : Finset L) (ca : A.card=4) (cb : B.card=4) (cc : C.card=4) :
    fits A B ∨ fits A C ∨ fits B C := by
  classical
  by_cases ab : fits A B
  · exact Or.inl ab
  by_cases ac : fits A C
  · exact Or.inr (Or.inl ac)
  obtain ⟨e,pe⟩ := spike A B ca cb ab
  obtain ⟨f,pf⟩ := spike A C ca cc ac
  let t := f-e
  have sub : shift C t⊆B := by
    intro y hy
    obtain ⟨c,hc,h⟩ := mem_map.mp hy
    change c+t=y at h
    subst y
    let z:=e-c
    have eq := count_twice A B C z
    simp only [pe,pf,value,cb,cc] at eq
    have one : e-z=c := by dsimp only [z]; abel
    have two : f-z=c+t := by dsimp only [z,t]; abel
    rw [one,two,if_pos hc] at eq
    by_contra no
    simp [no] at eq
  have same : shift C t=B := eq_of_subset_of_card_le sub (by simp [shift,cc,cb])
  have bound := ToroidalSharedRows.overlap_saving B B
  rw [inter_self,cb] at bound
  obtain ⟨v,free⟩ := any_shift B B (by rw [Fintype.card_fin]; omega)
  refine Or.inr (Or.inr ⟨t+v,?_⟩)
  rw [←shift_twice,same]; exact free

end ToroidalSide45Fifteen

namespace ToroidalSide45Four
open Finset ToroidalThreeHorizontal ToroidalLinkedPairs
abbrev L := Fin 15
abbrev J := Fin 3

def residue (x : K) : J := ⟨x.val%3,Nat.mod_lt _ (by decide)⟩
def down (x : K) : L := ⟨x.val/3,by have := x.isLt; omega⟩
def up (x : L) : K := ⟨3*x.val,by have := x.isLt; omega⟩
def rep (r : J) : K := ⟨r.val,by have := r.isLt; omega⟩
def liftMove (r s : J) (u : L) : K := up u+rep s-rep r
def layer (A : Finset K) (r : J) := A.filter (fun x=>residue x=r)

private theorem coords : ∀x : K,up (down x)+rep (residue x)=x := by decide +kernel
private theorem residue_test : ∀x y : K,(15:ℕ)•x=(15:ℕ)•y → residue x=residue y := by decide +kernel
private theorem up_add : ∀x y : L,up (x+y)=up x+up y := by decide +kernel
private theorem at_rep : ∀x : L,∀r : J,residue (up x+rep r)=r ∧ down (up x+rep r)=x := by decide +kernel

private theorem moved (x : K) (r s : J) (u : L) (h : residue x=r) :
    residue (x+liftMove r s u)=s ∧ down (x+liftMove r s u)=down x+u := by
  have repr := coords x
  rw [h] at repr
  have eq : x+liftMove r s u=up (down x+u)+rep s := by
    calc x+liftMove r s u = (up (down x)+rep r)+liftMove r s u := congrArg (·+liftMove r s u) repr.symm
         _ = _ := by unfold liftMove; rw [up_add]; abel
  rw [eq]; exact at_rep .. 

private theorem classes (F : Finset K) (few : F.card ≤ 5) :
    ∃r t : J,r≠t ∧ (layer F r).card ≤ 1 ∧ (layer F t).card ≤ 3 := by
  have mass : (∑r : J, (layer F r).card)=F.card := by
    simpa [layer] using (sum_card_fiberwise_eq_card_filter (s:=F) (t:=(univ:Finset J)) (g:=residue))
  rw [Fin.sum_univ_three] at mass
  by_cases a : (layer F 0).card ≤ 1
  · by_cases b : (layer F 1).card ≤ 3
    · exact ⟨0,1,by decide,a,b⟩
    · exact ⟨0,2,by decide,a,by omega⟩
  · by_cases b : (layer F 1).card ≤ 1
    · by_cases c : (layer F 0).card ≤ 3
      · exact ⟨1,0,by decide,b,c⟩
      · exact ⟨1,2,by decide,b,by omega⟩
    · exact ⟨2,0,by decide,by omega,by omega⟩

/-- Translate one union of shapes inside the chosen residue class, avoiding
the fixed row. Only points of that fixed row in this class can forbid shifts. -/
private theorem avoid_layer (F : Finset K) (r : J) (U : Finset L) (cost : (layer F r).card*U.card<15) :
    ∃u : L, Disjoint ((layer F r).image down) (shift U u) := by
  apply any_shift
  rw [Fintype.card_fin]
  exact ((diff_le ..).trans (Nat.mul_le_mul_right _ card_image_le)).trans_lt cost

private theorem project (A : Finset K) (four : A.card=4) (mono : Mono 15 A) :
    ∃r : J, (∀a∈A,residue a=r) ∧ (A.image down).card=4 := by
  obtain ⟨v,one⟩ := mono
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < A.card)
  have same (x) (hx:x∈A) : residue x=residue a := residue_test x a ((one x hx).trans (one a ha).symm)
  refine ⟨_,same,?_⟩
  rw [card_image_of_injOn, four]
  intro x hx y hy eq
  rw [←coords x, ←coords y, same x hx,same y hy,eq]

/-- Place three monochromatic quads around any fixed row of at most five
marks. The pair of compatible quads and the third use distinct classes. -/
theorem mono_three (F : Finset K) (few : F.card ≤ 5) (R : J → Finset K)
    (four : ∀i,(R i).card=4) (mono : ∀i,Mono 15 (R i)) :
    ∃h : J→K, (∀i,Disjoint F (shift (R i) (h i))) ∧
      ∀i j,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  choose original same size using fun i => project (R i) (four i) (mono i)
  let A (i : J) := (R i).image down
  obtain ⟨r,s,rs,light,other⟩ := classes F few
  have ordered (a b c : J) (distinct : a≠b ∧ a≠c ∧ b≠c)
      (ex : ∀i : J,i=a ∨ i=b ∨ i=c) (compatible : ToroidalSide45Fifteen.fits (A a) (A b)) :
      ∃h : J→K, (∀i,Disjoint F (shift (R i) (h i))) ∧
        ∀i j,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
    obtain ⟨d,sep⟩ := compatible
    let U:=A a ∪ shift (A b) d
    have count : U.card=8 := by
      change (A a∪shift (A b) d).card=8
      rw [card_union_of_disjoint sep,show (shift (A b) d).card=(A b).card from card_map _,size a,size b]
    obtain ⟨u,avoid⟩ := avoid_layer F r U (by rw [count]; omega)
    obtain ⟨v,free⟩ := avoid_layer F s (A c) (by rw [size c]; omega)
    let dest (i : J) := if i=c then s else r
    let drift (i : J) := if i=a then u else if i=b then d+u else v
    have tg (i : J) : Disjoint ((layer F (dest i)).image down) (shift (A i) (drift i)) := by
      rcases ex i with eq|eq|eq
      · subst i
        have sub : shift (A a) u⊆shift U u := map_subset_map.mpr (subset_union_left : A a⊆U)
        simpa [dest,drift,distinct.2.1] using avoid.mono_right sub
      · subst i
        have sub : shift (shift (A b) d) u⊆shift U u :=
          map_subset_map.mpr (subset_union_right : shift (A b) d⊆U)
        simpa [dest,drift,distinct.1.symm,distinct.2.2,shift_twice] using avoid.mono_right sub
      · subst i
        simpa [dest,drift,distinct.2.1.symm,distinct.2.2.symm] using free
    have sep' : Disjoint (shift (A a) u) (shift (A b) (d+u)) := by
      rw [←shift_twice]
      exact (Finset.disjoint_map _).mpr sep
    have pair (i j : J) (ne:i≠j) (eq : dest i=dest j) :
        Disjoint (shift (A i) (drift i)) (shift (A j) (drift j)) := by
      have ba:=distinct.1.symm
      have ca:=distinct.2.1.symm
      have cb:=distinct.2.2.symm
      have sr:=rs.symm
      have rev:=sep'.symm
      rcases ex i with hi|hi|hi <;> rcases ex j with hj|hj|hj <;> subst i <;> subst j <;>
        simp_all [dest,drift]
    let h (i : J) := liftMove (original i) (dest i) (drift i)
    have atPoint (i : J) (z : K) (hz : z∈shift (R i) (h i)) :
        residue z=dest i ∧ down z∈shift (A i) (drift i) := by
      obtain ⟨x,hx,e⟩ := mem_map.mp hz
      change x+h i=z at e; subst z
      obtain ⟨rr,dd⟩ := moved x (original i) (dest i) (drift i) (same i x hx)
      exact ⟨rr,mem_map.mpr ⟨down x,mem_image_of_mem _ hx,dd.symm⟩⟩
    refine ⟨h,?_,?_⟩
    · intro i
      refine disjoint_left.mpr (fun z hz placed=>?_ )
      have p := atPoint i z placed
      exact disjoint_left.mp (tg i) (mem_image_of_mem _ (mem_filter.mpr ⟨hz,p.1⟩)) p.2
    · intro i j ne
      refine disjoint_left.mpr (fun z hi hj=>?_ )
      have pi := atPoint i z hi
      have pj := atPoint j z hj
      exact disjoint_left.mp (pair i j ne (pi.1.symm.trans pj.1)) pi.2 pj.2
  rcases ToroidalSide45Fifteen.some_pair (A 0) (A 1) (A 2) (size 0) (size 1) (size 2) with ab|ac|bc
  · exact ordered 0 1 2 (by decide) (by decide) ab
  · exact ordered 0 2 1 (by decide) (by decide) ac
  · exact ordered 1 2 0 (by decide) (by decide) bc

end ToroidalSide45Four

namespace ToroidalSide45Four
open Finset ToroidalThreeHorizontal ToroidalSide35Difference ToroidalSide45Profiles ToroidalSide45Horizontal
variable {I : Type*} [DecidableEq I]

private theorem append_compatible (a b w z : ℕ) (R : I → Finset K) (s : Finset I) (i j : I)
    (fi : i∉s) (fj : j∉s) (ne : i≠j) (aa : (R i).card=a) (bb : (R j).card=b) (compatible : ∀P Q : Finset K, P.card=z → Q.card=z → ∃u∈P,∃v∈Q,Disjoint (shift (R i) u) (shift (R j) v))
    (C : Finset K) (width : C.card ≤ w) (ci : R i⊆C) (cj : R j⊆C) (inside : ∀ x∈s,R x⊆C)
    (roomA : (∑ x∈s,bill w a (R x).card)+z ≤ 45) (roomB : (∑ x∈s,bill w b (R x).card)+z ≤ 45) (initial : Placed R s) :
    Placed R (insert i (insert j s)) := by
  classical
  obtain ⟨h,apart⟩ := initial
  let allow (x : I) := (blocked R h s (R x))ᶜ
  have enough (x k) (card : (R x).card=k) (xc : R x⊆C) (room : (∑ j∈s,bill w k (R j).card)+z ≤ 45) : z ≤ (allow x).card := by
    have le := blocked_bound R h s (R x) C width xc inside
    rw [card] at le
    simp only [allow,card_compl,Fintype.card_fin]
    omega
  obtain ⟨P,pc,p⟩ := exists_subset_card_eq (enough i a aa ci roomA)
  obtain ⟨Q,qc,q⟩ := exists_subset_card_eq (enough j b bb cj roomB)
  obtain ⟨u,hu,v,hv,uv⟩ := compatible P Q p q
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

/-- Reserve a mixed quad and a second quad. The first two rows exclude at
most 33 shifts on six labels, or 32 shifts when all four rows are quads. -/
private theorem mixed_last (R : I→Finset K) (C : Finset K) (f g a b : I) (k w z t u : ℕ)
    (regime : (k=5 ∧ w=6 ∧ z=12 ∧ t=15 ∧ u=9) ∨ (k=4 ∧ w=45 ∧ z=13 ∧ t=16 ∧ u=10))
    (nd : [f,g,a,b].Nodup) (ins : ∀i∈[f,g,a,b],R i⊆C) (width : C.card ≤ w)
    (cf : (R f).card=k) (cg : (R g).card=4) (ca : (R a).card=4) (cb : (R b).card=4)
    (mixed : ¬Mono 15 (R a)) : Placed R [f,g,a,b].toFinset := by
  classical
  have fg : f≠g := by intro e; exact (List.nodup_cons.mp nd).1 (by simp [e])
  have oldInside (i) (hi:i∈[f,g]) := ins i (by simp at hi ⊢; tauto)
  have pre : Placed R [f,g].toFinset := from_shared R C w width [f,g] (by simpa using fg) oldInside (by
    simp only [List.map_cons,List.map_nil,cf,cg]
    rcases regime with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> decide)
  have room : (∑x∈[f,g].toFinset,bill w 4 (R x).card)+z ≤ 45 := by
    simp [fg,cf,cg]
    rcases regime with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩ <;> decide
  have cost := difference_cost (R a) (R b) C (ins a (by simp)) (ins b (by simp)) width
  rw [ca,cb] at cost
  have compatibility (P Q : Finset K) (p:P.card=z) (q:Q.card=z) :
      ∃x∈P,∃y∈Q,Disjoint (shift (R a) x) (shift (R b) y) := by
    apply mixed_offsets 15 z t u (Or.inr rfl) _ _ P Q p q mixed (cost.trans ?_) (by rw [ca,cb]; decide)
    all_goals rcases regime with ⟨rfl,rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl,rfl⟩
    all_goals try decide
    all_goals
      intro h hd lo en
      have floor : 12 ≤ h := by omega
      have ceil : h ≤ 16 := by omega
      interval_cases h <;> norm_num at *
  have distinct := nd
  simp only [List.nodup_cons,List.mem_cons,List.nodup_nil,List.not_mem_nil,
    not_false_eq_true,and_true,not_or] at distinct
  have result := append_compatible 4 4 w z R [f,g].toFinset a b
    (by simp; grind)
    (by simp; grind)
    (by grind) ca cb compatibility C width (ins a (by simp)) (ins b (by simp))
    (fun i hi => oldInside i (List.mem_toFinset.mp hi)) room room pre
  convert result using 1
  ext i; simp [or_comm,or_left_comm]

private theorem from_mono (R : I→Finset K) (f a b c : I) (nd : [f,a,b,c].Nodup)
    (cf : (R f).card ≤ 5) (ca : (R a).card=4) (cb : (R b).card=4) (cc : (R c).card=4)
    (ma : Mono 15 (R a)) (mb : Mono 15 (R b)) (mc : Mono 15 (R c)) :
    Placed R [f,a,b,c].toFinset := by
  classical
  let rows : Fin 3→Finset K := ![R a,R b,R c]
  obtain ⟨h,away,sep⟩ := mono_three (R f) cf rows
    (by intro i; fin_cases i <;> simp_all [rows]) (by intro i; fin_cases i <;> simp_all [rows])
  let g (i : I) := if i=f then 0 else if i=a then h 0 else if i=b then h 1 else h 2
  have D := nd
  simp at D
  have zero : shift (R f) 0=R f := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,eq⟩ := mem_map.mp hx
      change y+0=x at eq
      rwa [←eq,add_zero]
    · intro hx
      exact mem_map.mpr ⟨x,hx,add_zero _⟩
  have ga : g a=h 0 := by simp [g]; grind
  have gb : g b=h 1 := by simp [g]; grind
  have gc : g c=h 2 := by simp [g]; grind
  have gf : g f=0 := by simp [g]
  have s01 : Disjoint (shift (R a) (h 0)) (shift (R b) (h 1)) := sep 0 1 (by decide)
  have s02 : Disjoint (shift (R a) (h 0)) (shift (R c) (h 2)) := sep 0 2 (by decide)
  have s12 : Disjoint (shift (R b) (h 1)) (shift (R c) (h 2)) := sep 1 2 (by decide)
  have fa : Disjoint (R f) (shift (R a) (h 0)) := away 0
  have fb : Disjoint (R f) (shift (R b) (h 1)) := away 1
  have fc : Disjoint (R f) (shift (R c) (h 2)) := away 2
  refine ⟨g,fun i hi j hj ne=>?_⟩
  simp at hi hj
  rcases hi with rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl <;>
    first | exact (ne rfl).elim | (simp only [gf,ga,gb,gc,zero]; first | assumption | (apply Disjoint.symm; assumption))

private theorem four_placement (R : I→Finset K) (C : Finset K) (ids : List I) (nd : ids.Nodup)
    (inside : ∀i∈ids,R i⊆C) (k w z t u : ℕ)
    (regime : (k=5 ∧ w=6 ∧ z=12 ∧ t=15 ∧ u=9) ∨ (k=4 ∧ w=45 ∧ z=13 ∧ t=16 ∧ u=10))
    (width : C.card ≤ w) (sizes : ids.map (fun i=>(R i).card)=[k,4,4,4]) :
    Placed R ids.toFinset := by
  classical
  obtain ⟨f,ids,rfl,cf,rest⟩ := List.map_eq_cons_iff.mp sizes
  obtain ⟨a,ids,rfl,ca,rest⟩ := List.map_eq_cons_iff.mp rest
  obtain ⟨b,ids,rfl,cb,rest⟩ := List.map_eq_cons_iff.mp rest
  obtain ⟨c,tail,rfl,cc,rest⟩ := List.map_eq_cons_iff.mp rest
  have nil := List.map_eq_nil_iff.mp rest
  subst tail
  by_cases ma : Mono 15 (R a)
  · by_cases mb : Mono 15 (R b)
    · by_cases mc : Mono 15 (R c)
      · exact from_mono R f a b c nd (by rcases regime with h|h <;> omega) ca cb cc ma mb mc
      · have perm : [f,a,b,c].Perm [f,a,c,b] := .cons _ (.cons _ (.swap ..))
        have res := mixed_last R C f a c b k w z t u regime (perm.nodup_iff.mp nd)
          (fun i hi=>inside i (perm.mem_iff.mpr hi)) width cf ca cc cb mc
        simpa only [List.toFinset_eq_of_perm _ _ perm] using res
    · exact mixed_last R C f a b c k w z t u regime nd inside width cf ca cb cc mb
  · have perm : [f,a,b,c].Perm [f,b,a,c] := .cons _ (.swap ..)
    have res := mixed_last R C f b a c k w z t u regime (perm.nodup_iff.mp nd)
      (fun i hi=>inside i (perm.mem_iff.mpr hi)) width cf cb ca cc ma
    simpa only [List.toFinset_eq_of_perm _ _ perm] using res

/-- A five-set and three quads on at most six common labels have disjoint translates. -/
theorem five_quads (R : Fin 45→Finset K) (C : Finset K) (ids : List (Fin 45)) (nd : ids.Nodup)
    (inside : ∀i∈ids,R i⊆C) (width : C.card ≤ 6) (sizes : ids.map (fun i=>(R i).card)=[5,4,4,4]) :
    Placed R ids.toFinset :=
  four_placement R C ids nd inside 5 6 12 15 9 (Or.inl (by decide)) width sizes

/-- Four arbitrary quads on the 45-cycle have disjoint translates. -/
theorem four_quads (R : I→Finset K) (ids : List I) (nd : ids.Nodup)
    (sizes : ids.map (fun i=>(R i).card)=[4,4,4,4]) : Placed R ids.toFinset :=
  four_placement R univ ids nd (fun i _=>subset_univ (R i)) 4 45 13 16 10
    (Or.inr (by decide)) (by simp) sizes
end ToroidalSide45Four

namespace ToroidalSide45
open ToroidalSide45Horizontal

/-- The special horizontal placements needed by the board reduction. -/
theorem remaining : ResidualPacking where
  quad_triples R _ ids nd _ _ eq := ToroidalSide45Triples.quad_five_triples R ids nd eq
  quads_triples R _ ids nd _ _ eq := ToroidalSide45QuadTriple.place R ids nd eq
  five_quads := ToroidalSide45Four.five_quads

/-- Any 45 marks having a second mark in each occupied column have a transversal. -/
theorem all_paired (S : Finset (Fin 45 × Fin 45)) (size : S.card=45)
    (paired : ∀ p∈S, ∃ q∈S, q.2=p.2 ∧ q≠p) :
    ∃ v h : Fin 45 → Fin 45, ∀ j : Fin 45, ∃! p : Fin 45 × Fin 45,
      p∈S ∧ p.2+h (p.1+v p.2)=j := core remaining S size paired
end ToroidalSide45

/-- A vertical rotation of each column, followed by a horizontal rotation of
each row, sends exactly one mark to each of the forty-five columns. -/
theorem ToroidalSide45.transversal_45 : OMA.S_mo_271115.hasColumnTransversal 45 := by
  apply OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1.restore_from_core
  exact ToroidalSide45.all_paired

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1.H3 :=
  ToroidalSide45.transversal_45
