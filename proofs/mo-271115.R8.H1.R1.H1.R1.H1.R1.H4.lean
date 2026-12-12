import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1
import Mathlib

/-! One-shuffle transversals for side 46. Credit: @Katsurado -/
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

namespace ToroidalSide46Profiles

def cost (l : List ℕ) := (l.map (·-1)).sum

def safe (used : ℕ) : List ℕ → Bool
  | [] => true
  | k::xs => decide (k*used<46) && safe (used+k) xs

def twelve : List (List ℕ) := [[4,4,4,4],[5,5,5],[8,6],[7,7]]

def thirteen : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,2,2,2],[3,2,2,2,2,2,2,2,2,2,2,2],[4,4,4,4,2],[5,5,5,2],[8,6,2],[7,7,2],[4,3,3,3,3,3],[5,4,4,4],[8,4,4],[7,5,4],[6,6,4],[6,5,5],[10,5],[9,6],[8,7]]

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
  | k::ks => decide ((prior.map (bill w k)).sum<46) && shared w (k::prior) ks

end ToroidalSide46Profiles

namespace ToroidalSide46Hist
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide46Profiles
abbrev K := Fin 46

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
    (order : r.Perm ((univ.filter (fun y => 2 ≤ t y)).toList.map t)) (total : (∑ y,t y)=46) :
    (level t 1).card=46-r.sum := by
  have split (y : K) : (if t y=1 then 1 else 0)+(if 2 ≤ t y then t y else 0)=t y := by
    split_ifs <;> omega
  have all := sum_congr (s₁ := (univ : Finset K)) rfl (fun y _ => split y)
  rw [sum_add_distrib,←card_filter,←sum_filter,←body_mass t r order,total] at all
  change (univ.filter (fun y=>t y=1)).card=46-r.sum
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

end ToroidalSide46Hist

namespace ToroidalSide46Profiles
/-- Horizontally packable cases that descending greedy placement can miss. -/
def specials : List (ℕ × List ℕ) := [(46,[4,4,4,4]),
  (46,[2,2,2,2,2,2,2,2,2,2,2,2,2]),
  (46,[3,2,2,2,2,2,2,2,2,2,2,2]),
  (46,[4,4,4,4,2]),
  (46,[4,3,3,3,3,3]),
  (7,[5,4,4,4]),
  (46,[8,4,4]),
  (6,[6,5,5])]
def packed (w : ℕ) (r : List ℕ) : Bool :=
  specials.any fun p => decide (w ≤ p.1 ∧ r=p.2)
end ToroidalSide46Profiles

namespace ToroidalSide46Numeric
open ToroidalSide46Profiles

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
  ⟨0,7,[5,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,2),(10,3),(11,3),(12,3),(13,3),(14,3),(15,3),(16,3),(17,3),(18,3),(19,3),(20,3)]⟩,
  ⟨1,8,[5,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,1),(8,1),(9,2),(10,3),(11,3),(12,3),(13,3),(14,3),(15,3),(16,3),(17,3),(18,3),(19,3)]⟩,
  ⟨2,9,[5,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,1),(8,1),(9,2),(10,3),(11,3),(12,3),(13,3),(14,3),(15,3),(16,3),(17,3),(19,3)]⟩,
  ⟨3,10,[5,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,1),(8,1),(9,2),(10,3),(11,3),(12,3),(13,3),(14,3),(16,3),(17,3),(19,3)]⟩,
  ⟨4,10,[7,7],[7],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,0),(9,1),(10,1),(11,2),(12,2),(13,2),(14,2),(16,2),(17,2),(19,2)]⟩,
  ⟨5,11,[5,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,1),(8,1),(9,2),(10,3),(11,3),(12,3),(13,3),(14,3),(16,3),(17,3)]⟩,
  ⟨6,11,[7,7],[7],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,1),(9,1),(10,1),(11,2),(12,2),(13,2),(14,2),(16,2),(17,2)]⟩,
  ⟨7,11,[8,6],[8],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,1),(9,1),(10,1),(11,1),(12,1),(13,1),(14,1),(16,1),(17,1)]⟩,
  ⟨8,12,[5,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,1),(8,1),(9,2),(10,3),(11,3),(13,3),(14,3)]⟩,
  ⟨9,12,[7,7],[7],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,1),(9,1),(10,1),(11,2),(13,2),(14,2)]⟩,
  ⟨10,12,[8,6],[8],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,1),(9,1),(10,1),(11,1),(13,1),(14,1)]⟩,
  ⟨11,13,[5,5,5],[5],[(2,0),(3,0),(4,0),(7,1),(10,3),(11,3)]⟩,
  ⟨12,13,[7,7],[7],[(2,0),(3,0),(4,0),(7,0),(10,1),(11,2)]⟩,
  ⟨13,13,[8,6],[8],[(2,0),(3,0),(4,0),(7,0),(10,1),(11,1)]⟩,
  ⟨14,7,[5,5,5,2],[5],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,1),(8,2),(9,2),(10,3),(11,3),(12,3),(13,3),(14,3),(15,3),(16,3)]⟩,
  ⟨15,7,[6,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,1),(8,1),(9,2),(10,2),(11,2),(12,2),(13,2),(14,2),(15,2),(16,2)]⟩,
  ⟨16,8,[5,4,4,4],[4],[(2,0),(3,0),(4,0),(5,0),(6,1),(7,1),(8,2),(9,3),(10,3),(11,3),(12,3),(14,3)]⟩,
  ⟨17,8,[5,5,5,2],[5],[(2,0),(3,0),(4,0),(5,0),(6,1),(7,1),(8,2),(9,2),(10,3),(11,3),(12,3),(14,3)]⟩,
  ⟨18,8,[6,5,5],[5],[(2,0),(3,0),(4,0),(5,0),(6,1),(7,1),(8,1),(9,2),(10,2),(11,2),(12,2),(14,2)]⟩,
  ⟨19,8,[6,6,4],[4,6],[(2,0),(3,0),(4,0),(5,0),(6,1),(7,2),(8,2),(9,2),(10,3),(11,3),(12,3),(14,3)]⟩,
  ⟨20,8,[7,5,4],[5,7],[(2,0),(3,0),(4,0),(5,0),(6,1),(7,1),(8,1),(9,2),(10,2),(11,2),(12,2),(14,2)]⟩,
  ⟨21,8,[8,7],[8],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,0),(8,1),(9,1),(10,1),(11,1),(12,1),(14,1)]⟩,
  ⟨22,9,[5,4,4,4],[4],[(2,0),(4,0),(5,0),(6,1),(7,1),(8,2),(10,3),(12,3),(14,3)]⟩,
  ⟨23,9,[5,5,5,2],[5],[(2,0),(4,0),(5,0),(6,1),(7,1),(8,2),(10,3),(12,3),(14,3)]⟩,
  ⟨24,9,[6,5,5],[5],[(2,0),(4,0),(5,0),(6,1),(7,1),(8,1),(10,2),(12,2),(14,2)]⟩,
  ⟨25,9,[6,6,4],[6],[(2,0),(4,0),(5,0),(6,1),(7,2),(8,2),(10,2),(12,2),(14,2)]⟩,
  ⟨26,9,[7,5,4],[5,7],[(2,0),(4,0),(5,0),(6,1),(7,1),(8,1),(10,2),(12,2),(14,2)]⟩,
  ⟨27,9,[8,7],[8],[(2,0),(4,0),(5,0),(6,0),(7,0),(8,1),(10,1),(12,1),(14,1)]⟩,
  ⟨28,9,[9,6],[9],[(2,0),(4,0),(5,0),(6,0),(7,0),(8,1),(10,1),(12,1),(14,1)]⟩,
  ⟨29,10,[5,4,4,4],[4],[(2,0),(4,0),(6,1),(8,2),(10,3),(12,3)]⟩,
  ⟨30,10,[5,5,5,2],[5],[(2,0),(4,0),(6,1),(8,2),(10,3),(12,3)]⟩,
  ⟨31,10,[6,5,5],[5],[(2,0),(4,0),(6,1),(8,1),(10,2),(12,2)]⟩,
  ⟨32,10,[6,6,4],[6],[(2,0),(4,0),(6,1),(8,2),(10,2),(12,2)]⟩,
  ⟨33,10,[7,5,4],[7],[(2,0),(4,0),(6,1),(8,1),(10,1),(12,1)]⟩,
  ⟨34,10,[7,7,2],[7],[(2,0),(4,0),(6,0),(8,1),(10,2),(12,2)]⟩,
  ⟨35,10,[8,7],[7],[(2,0),(4,0),(6,0),(8,1),(10,1),(12,1)]⟩,
  ⟨36,10,[9,6],[9],[(2,0),(4,0),(6,0),(8,1),(10,1),(12,1)]⟩,
  ⟨37,10,[10,5],[10],[(2,0),(4,0),(6,0),(8,1),(10,1),(12,1)]⟩,
  ⟨38,11,[5,4,4,4],[4],[(2,0),(4,0),(6,1),(8,2)]⟩,
  ⟨39,11,[5,5,5,2],[5],[(2,0),(4,0),(6,1),(8,2)]⟩,
  ⟨40,11,[6,5,5],[5],[(2,0),(4,0),(6,1),(8,1)]⟩,
  ⟨41,11,[6,6,4],[6],[(2,0),(4,0),(6,1),(8,2)]⟩,
  ⟨42,11,[7,5,4],[7],[(2,0),(4,0),(6,1),(8,1)]⟩,
  ⟨43,11,[7,7,2],[7],[(2,0),(4,0),(6,0),(8,1)]⟩,
  ⟨44,11,[8,6,2],[8],[(2,0),(4,0),(6,0),(8,1)]⟩,
  ⟨45,11,[8,7],[7,8],[(2,1),(4,1),(6,1),(8,2)]⟩,
  ⟨46,11,[9,6],[6],[(2,0),(4,0),(6,0),(8,1)]⟩,
  ⟨47,11,[10,5],[10],[(2,0),(4,0),(6,0),(8,1)]⟩,
  ⟨48,12,[5,4,4,4],[4],[(2,0),(4,0)]⟩,
  ⟨49,12,[5,5,5,2],[5],[(2,0),(4,0)]⟩,
  ⟨50,12,[6,5,5],[5],[(2,0),(4,0)]⟩,
  ⟨51,12,[6,6,4],[6],[(2,0),(4,0)]⟩,
  ⟨52,12,[7,5,4],[7],[(2,0),(4,0)]⟩,
  ⟨53,12,[7,7,2],[7],[(2,0),(4,0)]⟩,
  ⟨54,12,[8,6,2],[8],[(2,0),(4,0)]⟩,
  ⟨55,12,[8,7],[7,8],[(2,1),(4,1)]⟩,
  ⟨56,12,[9,6],[6],[(2,0),(4,0)]⟩,
  ⟨57,12,[10,5],[10],[(2,0),(4,0)]⟩]

theorem plan_rows (p : Plan) (hp : p∈plans) : p.rows≠[] ∧ (∀k∈p.watch, 2 ≤ k) := by
  have all : plans.all (fun q => decide (q.rows≠[] ∧ ∀k∈q.watch,2 ≤ k))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all p hp)

private def hints : ℕ → List ((ℕ×ℕ)×List ℕ×ℕ)
  | 0 => [((2,1),[4],1),((3,1),[4],2),((3,2),[4],1),((4,1),[4],2),((4,2),[4],1),((5,1),[4],3),((5,2),[4],1),((5,3),[4],1),((6,1),[4],4),((6,2),[4],2),((6,3),[4],1),((7,1),[4],4),((7,2),[4],2),((7,3),[4],1),((8,1),[4],5),((8,2),[4],2),((8,3),[4],1),((9,3),[4],2)]
  | 1 => [((2,1),[4],1),((3,1),[4,5],2),((3,2),[4],1),((4,1),[4,5],3),((4,2),[4],1),((5,1),[4,5],4),((5,2),[4],1),((5,3),[4],1),((6,1),[4,5],5),((6,2),[4],2),((6,3),[4],1),((7,2),[4],2),((7,3),[4],1),((8,2),[4],2),((8,3),[4],1),((9,3),[4],2)]
  | 2 => [((2,1),[4],1),((3,1),[4,5],2),((3,2),[4],1),((4,1),[4,5],3),((4,2),[4],1),((5,1),[4,5],4),((5,2),[4],1),((5,3),[4],1),((6,1),[4,5],5),((6,2),[4],2),((6,3),[4],1),((7,2),[4],2),((7,3),[4],1),((8,2),[4],2),((8,3),[4],1),((9,3),[4],2)]
  | 3 => [((2,1),[4],1),((3,1),[4,5],2),((3,2),[4],1),((4,1),[4,5],3),((4,2),[4],1),((5,1),[4,5],4),((5,2),[4],1),((5,3),[4],1),((6,1),[4,5],5),((6,2),[4],2),((6,3),[4],1),((7,2),[4],2),((7,3),[4],1),((8,2),[4],2),((8,3),[4],1),((9,3),[4],2)]
  | 4 => [((2,1),[6],1),((3,1),[6],2),((3,2),[6],1),((4,1),[6],2),((4,2),[6],1),((5,1),[6],3),((5,2),[6],1),((6,1),[6],4),((6,2),[6],2),((7,1),[6],4),((7,2),[6],2),((8,1),[6],5),((8,2),[6],2),((9,2),[6],3),((10,2),[6],3)]
  | 5 => [((2,1),[4],1),((3,1),[4,5],2),((3,2),[4],1),((4,1),[4,5],3),((4,2),[4],1),((5,1),[4,5],4),((5,2),[4],1),((5,3),[4],1),((6,1),[4,5],5),((6,2),[4],2),((6,3),[4],1),((7,2),[4],2),((7,3),[4],1),((8,2),[4],2),((8,3),[4],1),((9,3),[4],2)]
  | 6 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,2),[6],1),((4,1),[6,7],3),((4,2),[6],1),((5,1),[6,7],3),((5,2),[6],1),((6,1),[6,7],4),((6,2),[6],2),((7,1),[6,7],5),((7,2),[6],2),((8,2),[6],2),((9,2),[6],3),((10,2),[6],3)]
  | 7 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,257),[5],1),((4,1),[6,7],3),((4,257),[5],1),((5,1),[6,7],3),((5,257),[5],2),((6,1),[6,7],4),((6,257),[5],3),((7,1),[6,7],5),((7,257),[5],3)]
  | 8 => [((2,1),[4],1),((3,1),[4,5],2),((3,2),[4],1),((4,1),[4,5],3),((4,2),[4],1),((5,1),[4,5],4),((5,2),[4],1),((5,3),[4],1),((6,1),[4,5],5),((6,2),[4],2),((6,3),[4],1),((7,2),[4],2),((7,3),[4],1),((8,2),[4],2),((8,3),[4],1),((9,3),[4],2)]
  | 9 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,2),[6],1),((4,1),[6,7],3),((4,2),[6],1),((5,1),[6,7],3),((5,2),[6],1),((6,1),[6,7],4),((6,2),[6],2),((7,1),[6,7],5),((7,2),[6],2),((8,2),[6],2),((9,2),[6],3),((10,2),[6],3)]
  | 10 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,257),[5],1),((4,1),[6,7],3),((4,257),[5],1),((5,1),[6,7],3),((5,257),[5],2),((6,1),[6,7],4),((6,257),[5],3),((7,1),[6,7],5),((7,257),[5],3)]
  | 11 => [((2,1),[4],1),((3,1),[4,5],2),((3,2),[4],1),((4,1),[4,5],3),((4,2),[4],1),((7,2),[4],2),((7,3),[4],1)]
  | 12 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,2),[6],1),((4,1),[6,7],3),((4,2),[6],1),((7,1),[6,7],5),((7,2),[6],2),((10,2),[6],3)]
  | 13 => [((2,1),[6,7],1),((3,1),[6,7],2),((3,257),[5],1),((4,1),[6,7],3),((4,257),[5],1),((7,1),[6,7],5),((7,257),[5],3)]
  | 14 => [((2,1),[4],1),((3,1),[4],2),((3,2),[4],1),((3,4097),[4],1),((4,1),[4],2),((4,2),[4],1),((4,4097),[4],1),((5,1),[2,4],3),((5,2),[4],1),((5,3),[4],1),((5,4097),[4],2),((5,4098),[4],1),((6,1),[2,4],4),((6,2),[4],2),((6,3),[4],1),((6,4097),[4],3),((6,4098),[4],1),((6,4099),[4],1),((7,2),[4],2),((7,3),[4],1),((7,4098),[4],1),((7,4099),[4],1),((8,3),[4],1),((8,4099),[4],1),((9,3),[4],1),((9,4099),[4],1)]
  | 15 => [((2,16),[4],1),((3,16),[4,5],2),((3,17),[4],1),((3,32),[4],1),((4,16),[4,5],2),((4,17),[4],1),((4,32),[4],1),((5,16),[4,5],3),((5,17),[4],2),((5,32),[4],1),((5,33),[4],1),((6,16),[4,5],4),((6,17),[4],3),((6,32),[4],2),((6,33),[4],1),((7,32),[4],2),((7,33),[4],1),((8,32),[4],2),((8,33),[4],2)]
  | 16 => [((2,16),[3],1),((3,16),[3,4],2),((3,17),[3],1),((3,32),[3],1),((4,16),[3,4],3),((4,17),[3],1),((4,32),[3],1),((5,16),[3,4],4),((5,17),[3,4],1),((5,32),[3],1),((5,33),[3],1),((5,48),[3],1),((6,32),[3],2),((6,33),[3],1),((6,48),[3],1),((6,49),[3],1),((7,32),[3],2),((7,33),[3],1),((7,48),[3],1),((7,49),[3],1),((8,48),[3],1),((8,49),[3],1)]
  | 17 => [((2,1),[4],1),((3,1),[4,5],2),((3,2),[4],1),((3,4097),[4,5],1),((4,1),[4,5],3),((4,2),[4],1),((4,4097),[4,5],1),((5,1),[4,5],4),((5,2),[4],1),((5,3),[4],1),((5,4097),[4,5],2),((5,4098),[4],1),((6,2),[4],2),((6,3),[4],1),((6,4098),[4],1),((6,4099),[4],1),((7,2),[4],2),((7,3),[4],1),((7,4098),[4],1),((7,4099),[4],1),((8,3),[4],1),((8,4099),[4],1),((9,3),[4],1),((9,4099),[4],1)]
  | 18 => [((2,16),[4,5,6],1),((3,16),[4,5,6],2),((3,17),[4,5],1),((3,32),[4],1),((4,16),[4,5,6],3),((4,17),[4,5],1),((4,32),[4],1),((5,16),[4,5,6],4),((5,17),[4,5],2),((5,32),[4],2),((5,33),[4],1),((6,32),[4],3),((6,33),[4],1),((7,32),[4],4),((7,33),[4],1),((8,32),[4,6],2),((8,33),[4],2)]
  | 19 => [((2,1),[4,5,6],1),((2,256),[3],1),((3,1),[4,5,6],2),((3,2),[4,5],1),((3,256),[3],2),((3,257),[3],1),((4,1),[4,5,6],3),((4,2),[4,5],1),((4,256),[3],2),((4,257),[3],1),((5,1),[4,5,6],4),((5,2),[4,5],2),((5,256),[3],3),((5,257),[3],2),((5,258),[3],1),((6,2),[4,5],3),((6,257),[3],3),((6,258),[3],2),((7,258),[3],2),((8,258),[3],3),((9,258),[3],3)]
  | 20 => [((2,1),[4,5,6],1),((2,256),[4],1),((3,1),[4,5,6],2),((3,256),[4],2),((3,257),[4],1),((3,4097),[3],1),((3,4352),[3],1),((4,1),[4,5,6],3),((4,256),[4],2),((4,257),[4],1),((4,4097),[3],1),((4,4352),[3],1),((5,1),[4,5,6],4),((5,256),[4],3),((5,257),[4],2),((5,4097),[3],2),((5,4352),[3],2),((5,4353),[3],1),((6,257),[4],3),((6,4353),[3],2),((7,257),[4],4),((7,4353),[3],2),((8,257),[4,6],2),((8,4353),[3],3)]
  | 21 => [((2,1),[7],1),((3,1),[7],2),((3,17),[6],1),((4,1),[7],2),((4,17),[6],1),((5,1),[7],3),((5,17),[6],2),((6,1),[7],4),((6,17),[6],3),((7,1),[7],5),((7,17),[6],3)]
  | 22 => [((2,16),[3],1),((4,16),[3,4],3),((4,17),[3],1),((4,32),[3],1),((5,16),[3,4],4),((5,17),[3,4],1),((5,32),[3],1),((5,33),[3],1),((5,48),[3],1),((6,32),[3],2),((6,33),[3],1),((6,48),[3],1),((6,49),[3],1),((7,32),[3],2),((7,33),[3],1),((7,48),[3],1),((7,49),[3],1),((8,48),[3],1),((8,49),[3],1)]
  | 23 => [((2,1),[4],1),((4,1),[4,5],3),((4,2),[4],1),((4,4097),[4,5],1),((5,1),[4,5],4),((5,2),[4],1),((5,3),[4],1),((5,4097),[4,5],2),((5,4098),[4],1),((6,2),[4],2),((6,3),[4],1),((6,4098),[4],1),((6,4099),[4],1),((7,2),[4],2),((7,3),[4],1),((7,4098),[4],1),((7,4099),[4],1),((8,3),[4],1),((8,4099),[4],1)]
  | 24 => [((2,16),[4,5,6],1),((4,16),[4,5,6],3),((4,17),[4,5],1),((4,32),[4],1),((5,16),[4,5,6],4),((5,17),[4,5],2),((5,32),[4],2),((5,33),[4],1),((6,32),[4],3),((6,33),[4],1),((7,32),[4],4),((7,33),[4],1),((8,32),[4,6],2),((8,33),[4],2)]
  | 25 => [((2,1),[4,5,6],1),((4,1),[4,5,6],3),((4,2),[4,5],1),((4,257),[3],1),((5,1),[4,5,6],4),((5,2),[4,5],2),((5,257),[3],2),((5,258),[3],1),((6,2),[4,5],3),((6,258),[3],2)]
  | 26 => [((2,1),[4,5,6],1),((2,256),[4],1),((4,1),[4,5,6],3),((4,256),[4,7],3),((4,257),[4],1),((4,4097),[3],1),((4,4352),[3],1),((5,1),[4,5,6],4),((5,256),[4,7],4),((5,257),[4],2),((5,4097),[3],2),((5,4352),[3],2),((5,4353),[3],1),((6,257),[4],3),((6,4353),[3],2),((7,257),[4],4),((7,4353),[3],2),((8,257),[4,6],2),((8,4353),[3],3)]
  | 27 => [((2,1),[7],1),((4,1),[7],2),((4,17),[6],1),((5,1),[7],3),((5,17),[6],2),((6,1),[7],4),((6,17),[6],3),((7,1),[7],5),((7,17),[6],3)]
  | 28 => [((2,1),[6,8],1),((4,1),[6,8],2),((4,4097),[5],1),((5,1),[6,8],3),((5,4097),[5],2),((6,1),[6,8],4),((6,4097),[5],3),((7,1),[6,8],5),((7,4097),[5],3)]
  | 29 => [((2,16),[3],1),((4,16),[3,4],3),((4,17),[3],1),((4,32),[3],1),((6,32),[3],2),((6,33),[3],1),((6,48),[3],1),((6,49),[3],1),((8,48),[3],1),((8,49),[3],1)]
  | 30 => [((2,1),[4],1),((4,1),[4,5],3),((4,2),[4],1),((4,4097),[4,5],1),((6,2),[4],2),((6,3),[4],1),((6,4098),[4],1),((6,4099),[4],1),((8,3),[4],1),((8,4099),[4],1)]
  | 31 => [((2,16),[4,5,6],1),((4,16),[4,5,6],3),((4,17),[4,5],1),((4,32),[4],1),((6,32),[4],3),((6,33),[4],1),((8,32),[4,6],2),((8,33),[4],2)]
  | 32 => [((2,1),[4,5,6],1),((4,1),[4,5,6],3),((4,2),[4,5],1),((4,257),[3],1),((6,2),[4,5],3),((6,258),[3],2)]
  | 33 => [((2,1),[4,5,6],1),((4,1),[4,5,6],3),((4,257),[4],1),((4,4097),[3],1)]
  | 34 => [((2,1),[6],1),((4,1),[6],2),((4,2),[6],1),((4,1048577),[6],1),((6,1),[6],4),((6,2),[6],2),((6,1048577),[6],3),((6,1048578),[6],1),((8,2),[6],2),((8,1048578),[6],2)]
  | 35 => [((2,16),[6,8],1),((4,16),[6,8],2),((4,17),[6],1),((6,16),[6,8],4),((6,17),[6],3)]
  | 36 => [((2,1),[6,8],1),((4,1),[6,8],2),((4,4097),[5],1),((6,1),[6,8],4),((6,4097),[5],3)]
  | 37 => [((2,1),[5,9],1),((4,1),[5,9],2),((4,1048577),[4],1),((6,1),[5,9],4),((6,1048577),[4],3)]
  | 38 => [((2,16),[3],1),((4,16),[3,4],3),((4,17),[3],1),((4,32),[3],1),((6,32),[3],2),((6,33),[3],1),((6,48),[3],1),((6,49),[3],1),((8,48),[3],1),((8,49),[3],1)]
  | 39 => [((2,1),[4],1),((4,1),[4,5],3),((4,2),[4],1),((4,4097),[4,5],1),((6,2),[4],2),((6,3),[4],1),((6,4098),[4],1),((6,4099),[4],1),((8,3),[4],1),((8,4099),[4],1)]
  | 40 => [((2,16),[4,5,6],1),((4,16),[4,5,6],3),((4,17),[4,5],1),((4,32),[4],1),((6,32),[4],3),((6,33),[4],1),((8,32),[4,6],2),((8,33),[4],2)]
  | 41 => [((2,1),[4,5,6],1),((4,1),[4,5,6],3),((4,2),[4,5],1),((4,257),[3],1),((6,2),[4,5],3),((6,258),[3],2)]
  | 42 => [((2,1),[4,5,6],1),((4,1),[4,5,6],3),((4,257),[4],1),((4,4097),[3],1)]
  | 43 => [((2,1),[6,7],1),((4,1),[6,7],2),((4,2),[6],1),((4,1048577),[6,7],1),((6,1),[6,7],4),((6,2),[6],2),((6,1048577),[6,7],3),((6,1048578),[6],1),((8,2),[6],2),((8,1048578),[6],2)]
  | 44 => [((2,1),[6,7],1),((4,1),[6,7],2),((4,257),[5],1),((4,16777217),[6,7],1),((6,1),[6,7],4),((6,257),[5],3),((6,16777217),[6,7],3),((6,16777473),[5],2)]
  | 45 => [((4,17),[6,7],1),((6,17),[6,7],3)]
  | 46 => [((2,4096),[5,9],1),((4,4096),[5,9],2),((4,4097),[5],1),((6,4096),[5,9],4),((6,4097),[5],3)]
  | 47 => [((2,1),[5,9],1),((4,1),[5,9],2),((4,1048577),[4],1),((6,1),[5,9],4),((6,1048577),[4],3)]
  | 48 => [((2,16),[3],1),((4,16),[3,4],3),((4,17),[3],1),((4,32),[3],1)]
  | 49 => [((2,1),[4],1),((4,1),[4,5],3),((4,2),[4],1),((4,4097),[4,5],1)]
  | 50 => [((2,16),[4,5,6],1),((4,16),[4,5,6],3),((4,17),[4,5],1),((4,32),[4],1)]
  | 51 => [((2,1),[4,5,6],1),((4,1),[4,5,6],3),((4,2),[4,5],1),((4,257),[3],1)]
  | 52 => [((2,1),[4,5,6],1),((4,1),[4,5,6],3),((4,257),[4],1),((4,4097),[3],1)]
  | 53 => [((2,1),[6,7],1),((4,1),[6,7],2),((4,2),[6],1),((4,1048577),[6,7],1)]
  | 54 => [((2,1),[6,7],1),((4,1),[6,7],2),((4,257),[5],1),((4,16777217),[6,7],1)]
  | 55 => [((4,17),[6,7],1)]
  | 56 => [((2,4096),[5,9],1),((4,4096),[5,9],2),((4,4097),[5],1)]
  | 57 => [((2,1),[5,9],1),((4,1),[5,9],2),((4,1048577),[4],1)]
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
def old (r : List ℕ) := [cost r,46-r.sum] ++ body r
def own (s : ℕ) (ix : List ℕ) := [0,s-ix.sum] ++ ix
def atLevels (ks v : List ℕ) := (ks.map (fun k => v.getD k 0)).sum

/-- The finite incidence conditions for one column in a placement with the most
occupied rows. The last two inequalities are the lower bounds on its singletons. -/
def eligible (p : Plan) (s : ℕ) (ix : List ℕ) : Prop :=
  ix.sum ≤ s ∧ s-ix.sum ≤ 46-p.rows.sum ∧ s-cost p.rows ≤ s-ix.sum ∧
  s*cost p.rows≤(46-s)*(s-ix.sum) ∧ p.limit s < atLevels p.watch (own s ix)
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
  s*(B.getD 0 0) + 46*b*atLevels M h ≤ 46*(h.getD 0 0) + s*b*atLevels M B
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
private theorem check_one (i : ℕ) (hi : i<58) :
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

end ToroidalSide46Numeric

namespace ToroidalSide46Vectors
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide46Hist
open ToroidalSide46Profiles ToroidalSide46Numeric
abbrev K := Fin 46

theorem level_vanish {t : K → ℕ} {k : ℕ} (small : ∀ y,t y < k) :
    (level t k).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have equ := (mem_filter.mp hy).2
  exact (small y).ne equ

theorem old_at (t : K → ℕ) (r : List ℕ)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ t y)).toList.map t))
    (total : (∑ y,t y)=46) (ex : cost r=(level t 0).card)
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

end ToroidalSide46Vectors

namespace ToroidalSide46Returned
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide46Hist ToroidalSide46Vectors
open ToroidalSide46Profiles
namespace N
export ToroidalSide46Numeric (body old own atLevels base after shape bounds score witness target Plan)
end N
abbrev K := Fin 46

def hitvec (q : ℕ) (f : K→ℕ) (S : Finset K) (t : K) :=
  tab q (fun k => hits (level f k) S t)

theorem base_at (r : List ℕ) (A : K → Finset K) (v : K→K) (c : K)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ load A v y)).toList.map (load A v)))
    (total : (∑y, load A v y)=46) (ex : cost r=(level (load A v) 0).card)
    (pos : 1 ≤ r.headD 0) (cap : ∀y,load A v y ≤ r.headD 0) (k : ℕ) :
    (N.base r (A c).card (ix r A v c)).getD k 0=(level (ToroidalSide40Reshift.base A v c) k).card := by
  have ol := old_at _ r order total ex cap
  have ow := own_at r A v c pos cap
  have size : (N.old r).length=r.headD 0+1 := by
    simp only [ToroidalSide46Numeric.old,ToroidalSide46Numeric.body,List.length_append,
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
    unfold ToroidalSide46Numeric.atLevels
    simp_rw [hv]
    rw [←List.sum_toFinset _ nodup]
    exact hits_levels _ _ _ _
  have bU : N.atLevels M B=U.card := by
    unfold ToroidalSide46Numeric.atLevels
    simp_rw [base_ok]
    rw [←List.sum_toFinset _ nodup]
    exact card_levels _ _
  refine ⟨t,?_⟩
  change S.card*B.getD 0 0+46*b*N.atLevels M h ≤ 46*h.getD 0 0+S.card*b*N.atLevels M B
  rw [base_ok,hv,hU,bU]
  simpa only [Fintype.card_fin] using score

theorem physical_hits (f : K→ℕ) (S : Finset K) (t : K) (B : List ℕ) (sing : ℕ)
    (cover : ∀y,f y < B.length) (base_ok : ∀k,B.getD k 0=(level f k).card)
    (empty_hits : hits (level f 0) S t ≤ sing) :
    hitvec B.length f S t∈ToroidalSide46Numeric.vectors (N.bounds B sing) S.card := by
  have h := ToroidalSide46Numeric.mem_vectors_map (List.range B.length) (fun k=>hits (level f k) S t)
    (fun k=>if k=0 then min sing (B.getD k 0) else B.getD k 0) (by
      intro k hk
      have less : hits (level f k) S t ≤ B.getD k 0 := (card_filter_le _ _).trans (base_ok k).ge
      split
      · next eq => subst k; exact Nat.le_min.mpr ⟨empty_hits,less⟩
      · exact less)
  have mass : (hitvec B.length f S t).sum=S.card := (tab_total _ _).trans
    (hits_total _ _ _ _ (fun y => mem_range.mpr (cover y)))
  change hitvec B.length f S t ∈ ToroidalSide46Numeric.vectors (N.bounds B sing) (hitvec B.length f S t).sum at h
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

end ToroidalSide46Returned

namespace ToroidalSide46Reify
open Finset ToroidalSide40Reshift ToroidalSide46Hist
abbrev K := Fin 46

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

theorem shape_sorted (xs : List ℕ) : (ToroidalSide46Numeric.shape xs).Pairwise (·≥·) := expand_sorted xs _

theorem shape_order (xs : List ℕ) (t : K→ℕ) (ok : ∀k,xs.getD k 0=(level t k).card) :
    (ToroidalSide46Numeric.shape xs).Perm ((univ.filter (fun y=>2 ≤ t y)).toList.map t) := by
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

end ToroidalSide46Reify

namespace ToroidalSide46Counts

/-- The bound on the number of empty rows after the listed column sizes. -/
def bound (sizes : List ℕ) : ℕ := sizes.foldl (fun e s => e*(46-s)/46) 46

private def lastFirst (k : ℕ) (l : List ℕ) :=
  l.drop (l.length-k) ++ l.take (l.length-k)

private theorem lastFirst_perm (k : ℕ) (l : List ℕ) : (lastFirst k l).Perm l := by
  simpa only [lastFirst,List.take_append_drop] using
    (List.perm_append_comm (l₁ := l.drop (l.length-k)) (l₂ := l.take (l.length-k)))

/-- The five column partitions for which an order can leave fourteen holes. -/
def exceptional : List (List ℕ) := [
  [5,5,12,12,12],
  [8,8,8,10,12],
  [8,8,8,11,11],
  [8,8,10,10,10],
  [10,12,12,12]]

theorem exceptional_bound (x : List ℕ) (hx : x∈exceptional) : bound x=14 := by
  simp only [exceptional,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl <;> decide

private def succeeds (l : List ℕ) :=
  decide (bound (l.reverse) ≤ 13) ||
  decide (bound (lastFirst 1 l.reverse) ≤ 13) ||
  decide (bound (lastFirst 3 l) ≤ 13) ||
  decide (bound (l) ≤ 13) ||
  decide (bound (lastFirst 4 l) ≤ 13) ||
  decide (bound (lastFirst 5 l) ≤ 13) ||
  decide (bound (lastFirst 1 l) ≤ 13) ||
  decide (bound (lastFirst 3 l.reverse) ≤ 13) ||
  decide (bound (lastFirst 2 l) ≤ 13) ||
  decide (bound (lastFirst 5 l.reverse) ≤ 13) || decide (l∈exceptional)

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

/- Each direct kernel calculation covers at most 220 sorted completions. -/
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22222222222 : audit 35 2 24 [2,2,2,2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222222222 : audit 36 2 26 [2,2,2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22222222222
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_222222222 : audit 37 2 28 [2,2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2222222222
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22222222 : audit 38 2 30 [2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222222222
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22222223 : audit 38 3 29 [3,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222222 : audit 39 2 32 [2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22222222
  · exact prefix_22222223
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22222233 : audit 38 3 28 [3,3,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222223 : audit 39 3 31 [3,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22222233
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_222222 : audit 40 2 34 [2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2222222
  · exact prefix_2222223
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222233 : audit 39 3 30 [3,3,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_222223 : audit 40 3 33 [3,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2222233
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22222 : audit 41 2 36 [2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222222
  · exact prefix_222223
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222333 : audit 39 3 29 [3,3,3,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_222233 : audit 40 3 32 [3,3,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2222333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22223 : audit 41 3 35 [3,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222233
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22224 : audit 41 4 34 [4,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222 : audit 42 2 38 [2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22222
  · exact prefix_22223
  · exact prefix_22224
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2223333 : audit 39 3 28 [3,3,3,3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_222333 : audit 40 3 31 [3,3,3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2223333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22233 : audit 41 3 34 [3,3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22234 : audit 41 4 33 [4,3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2223 : audit 42 3 37 [3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22233
  · exact prefix_22234
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2224 : audit 42 4 36 [4,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_222 : audit 43 2 40 [2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2222
  · exact prefix_2223
  · exact prefix_2224
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_223333 : audit 40 3 30 [3,3,3,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22333 : audit 41 3 33 [3,3,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_223333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2233 : audit 42 3 36 [3,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2234 : audit 42 4 35 [4,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_223 : audit 43 3 39 [3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2233
  · exact prefix_2234
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2244 : audit 42 4 34 [4,4,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_224 : audit 43 4 38 [4,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2244
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22 : audit 44 2 42 [2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222
  · exact prefix_223
  · exact prefix_224
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_233333 : audit 40 3 29 [3,3,3,3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_23333 : audit 41 3 32 [3,3,3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_233333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2333 : audit 42 3 35 [3,3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_23333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2334 : audit 42 4 34 [4,3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_233 : audit 43 3 38 [3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2333
  · exact prefix_2334
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2344 : audit 42 4 33 [4,4,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_234 : audit 43 4 37 [4,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2344
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_23 : audit 44 3 41 [3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_233
  · exact prefix_234
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_244 : audit 43 4 36 [4,4,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_24 : audit 44 4 40 [4,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_244
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_25 : audit 44 5 39 [5,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2 : audit 45 2 44 [2]=true := by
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
private theorem prefix_333333 : audit 40 3 28 [3,3,3,3,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_33333 : audit 41 3 31 [3,3,3,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_333333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_3333 : audit 42 3 34 [3,3,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_33333
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_3334 : audit 42 4 33 [4,3,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_333 : audit 43 3 37 [3,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_3333
  · exact prefix_3334
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_334 : audit 43 4 36 [4,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_33 : audit 44 3 40 [3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_333
  · exact prefix_334
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_344 : audit 43 4 35 [4,4,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_34 : audit 44 4 39 [4,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_344
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_35 : audit 44 5 38 [5,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_3 : audit 45 3 43 [3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_33
  · exact prefix_34
  · exact prefix_35
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_444 : audit 43 4 34 [4,4,4]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_44 : audit 44 4 38 [4,4]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_444
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_4 : audit 45 4 42 [4]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_44
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_5 : audit 45 5 41 [5]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem branch (s : ℕ) (lo : 2 ≤ s) (hi : s ≤ 46) :
    audit 45 s (46-s) [s]=true := by
  interval_cases s
  · exact prefix_2
  · exact prefix_3
  · exact prefix_4
  · exact prefix_5
  all_goals decide +kernel

private theorem audited : audit 46 2 46 [] = true := by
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

/-- Some order leaves at most thirteen holes, except for five specified column partitions. -/
theorem choose (l : List ℕ) (sum : l.sum=46) (parts : ∀ x∈l, 2 ≤ x) :
    ∃ o : List ℕ, o.Perm l ∧ (bound o ≤ 13 ∨ o∈exceptional) := by
  let sorted := l.mergeSort (fun a b => decide (a ≤ b))
  have perm : sorted.Perm l := List.mergeSort_perm _ _
  have ss : sorted.sum=46 := perm.sum_eq.trans sum
  have ps (x : ℕ) (hx : x∈sorted) : 2 ≤ x := parts x (perm.mem_iff.mp hx)
  have len : sorted.length ≤ 46 := (List.length_le_sum_of_one_le sorted
    (fun x hx => (by omega : 1 ≤ 2).trans (ps x hx))).trans_eq ss
  have order : sorted.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) l
  have check := audit_complete sorted [] 46 2 len (by decide) ps order (by simpa [ss] using audited)
  change succeeds sorted=true at check
  simp only [succeeds,Bool.or_eq_true,decide_eq_true_eq,or_assoc] at check
  rcases check with h|h|h|h|h|h|h|h|h|h|h
  · exact ⟨_,(List.reverse_perm _).trans perm,Or.inl h⟩
  · exact ⟨_,((lastFirst_perm 1 _).trans (List.reverse_perm _)).trans perm,Or.inl h⟩
  · exact ⟨_,(lastFirst_perm 3 _).trans perm,Or.inl h⟩
  · exact ⟨_,perm,Or.inl h⟩
  · exact ⟨_,(lastFirst_perm 4 _).trans perm,Or.inl h⟩
  · exact ⟨_,(lastFirst_perm 5 _).trans perm,Or.inl h⟩
  · exact ⟨_,(lastFirst_perm 1 _).trans perm,Or.inl h⟩
  · exact ⟨_,((lastFirst_perm 3 _).trans (List.reverse_perm _)).trans perm,Or.inl h⟩
  · exact ⟨_,(lastFirst_perm 2 _).trans perm,Or.inl h⟩
  · exact ⟨_,((lastFirst_perm 5 _).trans (List.reverse_perm _)).trans perm,Or.inl h⟩
  · exact ⟨_,perm,Or.inr h⟩

end ToroidalSide46Counts

namespace ToroidalSide46Numeric
open ToroidalSide46Counts ToroidalSide46Profiles

def Plan.fits (p : Plan) (c r : List ℕ) : Prop :=
  p.width=c.length ∧ p.rows=r ∧ (∀s∈c,s∈p.sizes) ∧ (c.map p.limit).sum < p.demand
instance (p : Plan) (c r : List ℕ) : Decidable (p.fits c r) := by unfold Plan.fits; infer_instance

end ToroidalSide46Numeric

namespace ToroidalSide46Physical
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide46Hist
open ToroidalSide46Vectors ToroidalSide46Returned ToroidalSide46Reify ToroidalSide46Numeric
open ToroidalSide46Profiles
abbrev K := Fin 46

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
    (total : (∑y,load A v y)=46) (C : Finset K) (inside : ∀y,row A univ v y⊆C)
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
  let B := ToroidalSide46Numeric.base r s a
  let f := ToroidalSide40Reshift.base A v c
  have cap (y : K) : load A v y ≤ r.headD 0 := point_upper _ r order sorted (plan_rows p hp).1 _
  have pos : 1 ≤ r.headD 0 := by
    obtain ⟨a,l,e⟩ := List.exists_cons_of_ne_nil (plan_rows p hp).1
    have mem := order.mem_iff.mp (e ▸ List.mem_cons_self : a∈p.rows)
    obtain ⟨y,hy,h⟩ := List.mem_map.mp mem
    have := (mem_filter.mp (mem_toList.mp hy)).2
    change 1 ≤ p.rows.headD 0; rw [e]; change 1 ≤ a; omega
  have full : s=inc A v c 1+a.sum := incidence_mass r A v c pos cap
  have own (k : ℕ) : (ToroidalSide46Numeric.own s a).getD k 0=inc A v c k := own_at r A v c pos cap k
  have single : (level (load A v) 1).card=46-r.sum := singles_count _ r order total
  have lower := singleton_capacity A v c opt
  simp only [Fintype.card_fin] at lower
  have inc1 : inc A v c 1 ≤ 46-r.sum := (inc_le A v c 1).trans_eq single
  have body : a.sum ≤ cost r := body_capacity r A v c order
  have eligible : eligible p s a := by
    refine ⟨by omega,?_,?_,?_,?_⟩
    · change s-a.sum ≤ 46-r.sum; omega
    · change s-cost r ≤ s-a.sum; omega
    · rw [show s-a.sum=inc A v c 1 by omega,ex]; exact lower
    · change p.limit s < (p.watch.map (fun k => (ToroidalSide46Numeric.own s a).getD k 0)).sum
      simp only [own]; exact high
  have accepted := local_shift p hp s colmem a (ix_allowed r A v c order) eligible
  have B_at (k : ℕ) : B.getD k 0=(level f k).card := base_at r A v c order total ex pos cap k
  have Bwide : B.length=r.headD 0+1 := by
    simp only [B,ToroidalSide46Numeric.base,ToroidalSide46Numeric.old,ToroidalSide46Numeric.body,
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

end ToroidalSide46Physical

namespace ToroidalSide46Numeric
open ToroidalSide46Counts ToroidalSide46Profiles

def groupPlans (f w : ℕ) := plans.filter (fun p => decide (p.width=w ∧ cost p.rows=f))

def accepts (p : Plan) (c : List ℕ) :=
  decide ((∀s∈c, s∈p.sizes) ∧ (c.map p.limit).sum < p.demand)

def capable (f w : ℕ) : Bool :=
  decide ((f=12 ∧ w ≤ 13) ∨ (f=13 ∧ w ≤ 12))

def shapes (f : ℕ) := if f=12 then twelve else thirteen

set_option maxHeartbeats 0 in
set_option maxRecDepth 80000 in
theorem rowTable :
    ([12,13].all fun f => (List.range 24).all fun w => !capable f w ||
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
  | 12,7 => [[6,4,5,2,1,3,0],[6,5,4,3,0,1,2],[6,0,1,2,3,5,4],[6,0,3,4,5,1,2],[5,4,3,2,1,0,6],[6,5,3,2,4,0,1],[6,0,1,2,3,4,5],[5,6,0,1,2,3,4]]
  | 12,8 => [[7,0,5,6,4,1,2,3],[7,0,1,2,3,4,6,5],[7,0,6,5,3,4,1,2],[7,0,1,4,5,2,6,3],[5,6,7,0,1,2,3,4],[6,5,4,3,2,1,0,7],[7,0,1,2,3,4,5,6]]
  | 12,9 => [[8,0,1,5,7,4,6,2,3],[8,0,1,7,4,2,3,5,6],[8,7,6,5,4,3,2,1,0],[8,4,0,5,6,7,1,2,3],[8,0,1,2,3,4,5,6,7],[7,8,0,1,2,3,4,5,6]]
  | 12,10 => [[9,5,0,1,8,7,6,2,3,4],[9,4,0,1,5,8,2,3,6,7],[9,4,0,1,2,6,7,5,8,3],[9,0,1,2,3,7,8,4,5,6],[8,9,0,1,2,3,4,5,6,7],[9,0,1,2,3,8,7,4,5,6],[9,1,2,3,0,4,5,6,7,8],[9,7,0,8,6,1,2,3,4,5],[7,6,5,4,3,2,1,0,9,8],[9,0,7,1,2,3,4,5,8,6],[9,8,0,1,5,6,7,2,3,4]]
  | 12,11 => [[10,5,0,1,7,9,6,8,2,3,4],[10,7,0,1,9,8,2,3,4,5,6],[10,0,1,2,3,4,5,6,7,9,8],[10,1,9,2,3,4,5,6,7,8,0],[10,8,0,9,7,1,2,3,4,5,6]]
  | 12,12 => [[11,5,6,0,1,10,7,8,9,2,3,4],[11,0,1,2,3,4,5,9,10,6,7,8],[11,1,2,3,4,0,5,6,7,8,9,10],[10,11,0,1,2,3,4,5,6,7,8,9],[11,0,1,2,3,4,8,9,10,5,6,7]]
  | 12,13 => [[12,9,7,0,1,2,3,10,11,6,8,4,5],[12,11,0,1,2,3,9,10,8,4,5,6,7],[12,10,8,2,11,3,4,5,6,7,9,0,1],[12,0,1,2,3,4,11,9,7,8,10,5,6],[10,11,5,0,1,2,3,6,12,7,4,8,9],[11,7,1,2,3,12,8,4,5,6,9,10,0],[10,9,11,0,1,2,12,7,8,3,4,5,6],[10,11,0,1,2,3,4,5,8,9,12,7,6],[10,11,0,1,12,2,3,4,5,6,7,9,8],[9,10,0,1,2,3,4,11,12,5,6,7,8],[0,1,2,3,4,5,11,6,7,8,9,10,12],[8,9,10,11,12,3,4,5,6,7,0,1,2],[12,0,1,2,3,10,4,5,6,7,8,11,9],[1,0,12,11,10,9,8,7,6,5,4,3,2],[7,6,5,4,3,2,1,0,12,11,10,9,8],[7,8,6,9,10,0,11,12,1,2,3,4,5],[9,10,1,2,11,3,4,5,6,7,8,12,0],[11,1,2,3,4,5,6,0,7,8,9,10,12]]
  | 12,14 => [[13,12,4,5,6,0,1,7,8,9,10,11,2,3],[13,10,0,1,2,3,4,12,11,5,6,7,8,9],[11,12,13,0,1,2,3,4,5,6,7,8,9,10],[13,7,8,0,1,2,3,4,11,12,9,10,5,6],[1,2,3,4,5,6,12,0,7,8,9,10,13,11],[9,10,8,0,1,2,3,4,11,12,13,5,6,7],[1,2,3,4,5,6,7,8,0,9,10,11,12,13],[11,10,9,8,7,6,5,4,3,2,1,0,13,12],[12,11,0,1,2,3,4,13,5,6,7,8,9,10]]
  | 12,15 => [[13,14,6,7,0,1,2,8,9,10,11,12,3,4,5],[14,10,0,1,2,3,4,5,12,13,11,6,7,8,9],[14,10,11,5,0,1,2,3,6,7,8,9,12,13,4],[12,13,9,0,1,2,3,10,14,11,8,4,5,6,7],[13,12,11,10,9,8,7,6,5,4,3,2,1,0,14],[2,3,4,5,6,7,8,9,10,11,12,13,14,0,1]]
  | 12,16 => [[14,15,7,8,0,1,2,3,9,10,11,12,13,4,5,6],[15,11,12,0,1,2,3,4,13,14,5,6,7,8,9,10],[2,3,4,5,6,7,8,9,10,11,12,13,14,15,0,1],[10,9,8,7,6,5,4,3,2,1,0,15,14,13,12,11]]
  | 12,17 => [[16,8,9,10,11,0,1,2,12,13,14,15,3,4,5,6,7],[13,14,15,0,1,2,3,4,5,9,10,11,12,16,6,7,8],[0,16,15,14,13,12,11,10,9,8,7,6,5,4,3,2,1]]
  | 12,18 => [[16,17,10,11,0,1,2,3,4,12,13,14,15,5,6,7,8,9],[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,0,1,2]]
  | 12,19 => [[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,0,1,2]]
  | 12,20 => [[3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,0,1,2]]
  | 12,21 => [[0,1,2,3,4,5,6,7,8,9,10,11,17,18,19,20,12,13,14,15,16]]
  | 12,22 => [[0,1,2,3,4,5,6,7,8,9,10,11,20,21,12,13,14,15,16,17,18,19]]
  | 12,23 => [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]]
  | 13,7 => [[6,0,5,4,2,3,1],[6,4,5,3,0,1,2],[6,5,0,1,2,4,3],[6,0,1,2,3,4,5],[5,6,0,1,2,3,4],[6,2,3,4,1,5,0]]
  | 13,8 => [[7,1,5,6,4,2,3,0],[7,5,0,1,6,3,4,2],[6,5,7,1,2,3,0,4],[7,6,3,4,5,0,1,2],[7,5,2,0,3,4,6,1],[7,2,6,3,4,1,5,0],[4,5,6,7,2,3,0,1],[7,0,1,2,3,6,4,5],[4,5,6,7,0,1,2,3]]
  | 13,9 => [[7,8,4,5,6,3,2,0,1],[8,6,0,7,5,4,1,2,3],[8,1,6,0,7,5,2,3,4],[8,2,6,3,0,4,5,1,7],[7,8,6,2,3,4,1,5,0],[4,5,8,6,3,7,0,1,2],[7,8,4,0,5,6,3,1,2],[5,6,7,8,1,2,3,4,0],[6,7,8,0,1,2,3,4,5],[8,2,5,6,3,4,7,0,1],[8,3,4,0,5,7,6,1,2],[7,8,0,4,5,1,2,3,6],[3,4,5,6,7,8,2,0,1],[3,4,5,8,7,6,2,0,1],[4,5,6,2,7,3,0,8,1],[7,6,5,4,3,2,1,0,8],[8,0,7,1,6,2,3,4,5]]
  | 13,10 => [[9,5,2,6,8,7,3,4,0,1],[9,5,6,0,1,8,7,2,3,4],[9,7,8,6,2,3,0,1,4,5],[9,7,5,0,6,8,4,1,2,3],[9,4,8,3,0,5,6,7,1,2],[7,8,1,6,0,2,3,4,5,9],[2,3,4,5,6,0,7,8,9,1],[9,0,1,2,3,4,8,5,6,7],[2,3,4,5,6,7,8,9,0,1],[0,9,8,7,6,5,4,3,2,1],[2,3,4,5,6,7,8,0,1,9]]
  | 13,11 => [[10,7,0,1,2,3,8,9,4,5,6],[10,9,8,0,7,5,6,1,2,3,4],[8,9,10,0,1,2,3,4,5,6,7],[3,4,5,6,7,0,8,9,10,1,2],[8,9,1,10,2,3,4,5,6,0,7],[6,7,8,9,10,0,1,2,3,4,5]]
  | 13,12 => [[11,10,4,7,0,1,8,9,5,6,2,3],[11,7,8,0,1,9,10,2,3,4,5,6],[0,11,10,9,8,7,6,5,4,3,2,1]]
  | 13,13 => [[12,11,6,8,0,1,9,10,7,2,3,4,5],[11,6,7,0,1,2,3,12,8,4,5,9,10],[0,1,2,3,4,5,6,7,8,9,10,11,12]]
  | 13,14 => [[13,11,9,0,1,2,10,12,7,8,3,4,5,6],[0,13,12,11,10,9,8,7,6,5,4,3,2,1]]
  | 13,15 => [[10,11,12,4,5,0,1,2,6,7,8,9,13,14,3]]
  | 13,16 => [[12,13,14,0,1,2,3,4,5,15,11,6,7,8,9,10]]
  | 13,17 => [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16]]
  | 13,18 => [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17]]
  | 13,19 => [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18]]
  | 13,20 => [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19]]
  | 13,21 => [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]]
  | 13,22 => [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21]]
  | 13,23 => [[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22]]
  | _,_ => []

def orderByRanks (cols js : List ℕ) := js.map (fun j => cols.getD j 0)
def better (f : ℕ) (c : List ℕ) := (orderHints f c.length).any (fun js =>
  let o := orderByRanks c js
  decide (bound o < f) && decide (o.Perm c))

def which : ℕ → ℕ → List ℕ
  | 12,7 => [0]
  | 12,8 => [1]
  | 12,9 => [2]
  | 12,10 => [3,4]
  | 12,11 => [5,6,7]
  | 12,12 => [8,9,10]
  | 12,13 => [11,12,13]
  | 13,7 => [14,15]
  | 13,8 => [16,17,18,19,20,21]
  | 13,9 => [22,23,24,25,26,27,28]
  | 13,10 => [29,30,31,32,33,34,35,36,37]
  | 13,11 => [38,39,40,41,42,43,44,45,46,47]
  | 13,12 => [48,49,50,51,52,53,54,55,56,57]
  | _,_ => []

def demandOf : ℕ → ℕ
  | 0 => 15
  | 1 => 15
  | 2 => 15
  | 3 => 15
  | 4 => 14
  | 5 => 15
  | 6 => 14
  | 7 => 8
  | 8 => 15
  | 9 => 14
  | 10 => 8
  | 11 => 15
  | 12 => 14
  | 13 => 8
  | 14 => 15
  | 15 => 10
  | 16 => 12
  | 17 => 15
  | 18 => 10
  | 19 => 16
  | 20 => 12
  | 21 => 8
  | 22 => 12
  | 23 => 15
  | 24 => 10
  | 25 => 12
  | 26 => 12
  | 27 => 8
  | 28 => 9
  | 29 => 12
  | 30 => 15
  | 31 => 10
  | 32 => 12
  | 33 => 7
  | 34 => 14
  | 35 => 7
  | 36 => 9
  | 37 => 10
  | 38 => 12
  | 39 => 15
  | 40 => 10
  | 41 => 12
  | 42 => 7
  | 43 => 14
  | 44 => 8
  | 45 => 15
  | 46 => 6
  | 47 => 10
  | 48 => 12
  | 49 => 15
  | 50 => 10
  | 51 => 12
  | 52 => 7
  | 53 => 14
  | 54 => 8
  | 55 => 15
  | 56 => 6
  | 57 => 10
  | _ => 0

def charge : ℕ → ℕ → ℕ
  | 0,x => if x<2 then 15 else if x<9 then 0 else if x<10 then 2 else if x<21 then 3 else 15
  | 1,x => if x<2 then 15 else if x<7 then 0 else if x<9 then 1 else if x<10 then 2 else if x<20 then 3 else 15
  | 2,x => if x<2 then 15 else if x<7 then 0 else if x<9 then 1 else if x<10 then 2 else if x<18 then 3 else if x<19 then 15 else if x<20 then 3 else 15
  | 3,x => if x<2 then 15 else if x<7 then 0 else if x<9 then 1 else if x<10 then 2 else if x<15 then 3 else if x<16 then 15 else if x<18 then 3 else if x<19 then 15 else if x<20 then 3 else 15
  | 4,x => if x<2 then 14 else if x<9 then 0 else if x<11 then 1 else if x<15 then 2 else if x<16 then 14 else if x<18 then 2 else if x<19 then 14 else if x<20 then 2 else 14
  | 5,x => if x<2 then 15 else if x<7 then 0 else if x<9 then 1 else if x<10 then 2 else if x<15 then 3 else if x<16 then 15 else if x<18 then 3 else 15
  | 6,x => if x<2 then 14 else if x<8 then 0 else if x<11 then 1 else if x<15 then 2 else if x<16 then 14 else if x<18 then 2 else 14
  | 7,x => if x<2 then 8 else if x<8 then 0 else if x<15 then 1 else if x<16 then 8 else if x<18 then 1 else 8
  | 8,x => if x<2 then 15 else if x<7 then 0 else if x<9 then 1 else if x<10 then 2 else if x<12 then 3 else if x<13 then 15 else if x<15 then 3 else 15
  | 9,x => if x<2 then 14 else if x<8 then 0 else if x<11 then 1 else if x<12 then 2 else if x<13 then 14 else if x<15 then 2 else 14
  | 10,x => if x<2 then 8 else if x<8 then 0 else if x<12 then 1 else if x<13 then 8 else if x<15 then 1 else 8
  | 11,x => if x<2 then 15 else if x<5 then 0 else if x<7 then 15 else if x<8 then 1 else if x<10 then 15 else if x<12 then 3 else 15
  | 12,x => if x<2 then 14 else if x<5 then 0 else if x<7 then 14 else if x<8 then 0 else if x<10 then 14 else if x<11 then 1 else if x<12 then 2 else 14
  | 13,x => if x<2 then 8 else if x<5 then 0 else if x<7 then 8 else if x<8 then 0 else if x<10 then 8 else if x<12 then 1 else 8
  | 14,x => if x<2 then 15 else if x<7 then 0 else if x<8 then 1 else if x<10 then 2 else if x<17 then 3 else 15
  | 15,x => if x<2 then 10 else if x<7 then 0 else if x<9 then 1 else if x<17 then 2 else 10
  | 16,x => if x<2 then 12 else if x<6 then 0 else if x<8 then 1 else if x<9 then 2 else if x<13 then 3 else if x<14 then 12 else if x<15 then 3 else 12
  | 17,x => if x<2 then 15 else if x<6 then 0 else if x<8 then 1 else if x<10 then 2 else if x<13 then 3 else if x<14 then 15 else if x<15 then 3 else 15
  | 18,x => if x<2 then 10 else if x<6 then 0 else if x<9 then 1 else if x<13 then 2 else if x<14 then 10 else if x<15 then 2 else 10
  | 19,x => if x<2 then 16 else if x<6 then 0 else if x<7 then 1 else if x<10 then 2 else if x<13 then 3 else if x<14 then 16 else if x<15 then 3 else 16
  | 20,x => if x<2 then 12 else if x<6 then 0 else if x<9 then 1 else if x<13 then 2 else if x<14 then 12 else if x<15 then 2 else 12
  | 21,x => if x<2 then 8 else if x<8 then 0 else if x<13 then 1 else if x<14 then 8 else if x<15 then 1 else 8
  | 22,x => if x<2 then 12 else if x<3 then 0 else if x<4 then 12 else if x<6 then 0 else if x<8 then 1 else if x<9 then 2 else if x<10 then 12 else if x<11 then 3 else if x<12 then 12 else if x<13 then 3 else if x<14 then 12 else if x<15 then 3 else 12
  | 23,x => if x<2 then 15 else if x<3 then 0 else if x<4 then 15 else if x<6 then 0 else if x<8 then 1 else if x<9 then 2 else if x<10 then 15 else if x<11 then 3 else if x<12 then 15 else if x<13 then 3 else if x<14 then 15 else if x<15 then 3 else 15
  | 24,x => if x<2 then 10 else if x<3 then 0 else if x<4 then 10 else if x<6 then 0 else if x<9 then 1 else if x<10 then 10 else if x<11 then 2 else if x<12 then 10 else if x<13 then 2 else if x<14 then 10 else if x<15 then 2 else 10
  | 25,x => if x<2 then 12 else if x<3 then 0 else if x<4 then 12 else if x<6 then 0 else if x<7 then 1 else if x<9 then 2 else if x<10 then 12 else if x<11 then 2 else if x<12 then 12 else if x<13 then 2 else if x<14 then 12 else if x<15 then 2 else 12
  | 26,x => if x<2 then 12 else if x<3 then 0 else if x<4 then 12 else if x<6 then 0 else if x<9 then 1 else if x<10 then 12 else if x<11 then 2 else if x<12 then 12 else if x<13 then 2 else if x<14 then 12 else if x<15 then 2 else 12
  | 27,x => if x<2 then 8 else if x<3 then 0 else if x<4 then 8 else if x<8 then 0 else if x<9 then 1 else if x<10 then 8 else if x<11 then 1 else if x<12 then 8 else if x<13 then 1 else if x<14 then 8 else if x<15 then 1 else 8
  | 28,x => if x<2 then 9 else if x<3 then 0 else if x<4 then 9 else if x<8 then 0 else if x<9 then 1 else if x<10 then 9 else if x<11 then 1 else if x<12 then 9 else if x<13 then 1 else if x<14 then 9 else if x<15 then 1 else 9
  | 29,x => if x<2 then 12 else if x<3 then 0 else if x<4 then 12 else if x<5 then 0 else if x<6 then 12 else if x<7 then 1 else if x<8 then 12 else if x<9 then 2 else if x<10 then 12 else if x<11 then 3 else if x<12 then 12 else if x<13 then 3 else 12
  | 30,x => if x<2 then 15 else if x<3 then 0 else if x<4 then 15 else if x<5 then 0 else if x<6 then 15 else if x<7 then 1 else if x<8 then 15 else if x<9 then 2 else if x<10 then 15 else if x<11 then 3 else if x<12 then 15 else if x<13 then 3 else 15
  | 31,x => if x<2 then 10 else if x<3 then 0 else if x<4 then 10 else if x<5 then 0 else if x<6 then 10 else if x<7 then 1 else if x<8 then 10 else if x<9 then 1 else if x<10 then 10 else if x<11 then 2 else if x<12 then 10 else if x<13 then 2 else 10
  | 32,x => if x<2 then 12 else if x<3 then 0 else if x<4 then 12 else if x<5 then 0 else if x<6 then 12 else if x<7 then 1 else if x<8 then 12 else if x<9 then 2 else if x<10 then 12 else if x<11 then 2 else if x<12 then 12 else if x<13 then 2 else 12
  | 33,x => if x<2 then 7 else if x<3 then 0 else if x<4 then 7 else if x<5 then 0 else if x<6 then 7 else if x<7 then 1 else if x<8 then 7 else if x<9 then 1 else if x<10 then 7 else if x<11 then 1 else if x<12 then 7 else if x<13 then 1 else 7
  | 34,x => if x<2 then 14 else if x<3 then 0 else if x<4 then 14 else if x<5 then 0 else if x<6 then 14 else if x<7 then 0 else if x<8 then 14 else if x<9 then 1 else if x<10 then 14 else if x<11 then 2 else if x<12 then 14 else if x<13 then 2 else 14
  | 35,x => if x<2 then 7 else if x<3 then 0 else if x<4 then 7 else if x<5 then 0 else if x<6 then 7 else if x<7 then 0 else if x<8 then 7 else if x<9 then 1 else if x<10 then 7 else if x<11 then 1 else if x<12 then 7 else if x<13 then 1 else 7
  | 36,x => if x<2 then 9 else if x<3 then 0 else if x<4 then 9 else if x<5 then 0 else if x<6 then 9 else if x<7 then 0 else if x<8 then 9 else if x<9 then 1 else if x<10 then 9 else if x<11 then 1 else if x<12 then 9 else if x<13 then 1 else 9
  | 37,x => if x<2 then 10 else if x<3 then 0 else if x<4 then 10 else if x<5 then 0 else if x<6 then 10 else if x<7 then 0 else if x<8 then 10 else if x<9 then 1 else if x<10 then 10 else if x<11 then 1 else if x<12 then 10 else if x<13 then 1 else 10
  | 38,x => if x<2 then 12 else if x<3 then 0 else if x<4 then 12 else if x<5 then 0 else if x<6 then 12 else if x<7 then 1 else if x<8 then 12 else if x<9 then 2 else 12
  | 39,x => if x<2 then 15 else if x<3 then 0 else if x<4 then 15 else if x<5 then 0 else if x<6 then 15 else if x<7 then 1 else if x<8 then 15 else if x<9 then 2 else 15
  | 40,x => if x<2 then 10 else if x<3 then 0 else if x<4 then 10 else if x<5 then 0 else if x<6 then 10 else if x<7 then 1 else if x<8 then 10 else if x<9 then 1 else 10
  | 41,x => if x<2 then 12 else if x<3 then 0 else if x<4 then 12 else if x<5 then 0 else if x<6 then 12 else if x<7 then 1 else if x<8 then 12 else if x<9 then 2 else 12
  | 42,x => if x<2 then 7 else if x<3 then 0 else if x<4 then 7 else if x<5 then 0 else if x<6 then 7 else if x<7 then 1 else if x<8 then 7 else if x<9 then 1 else 7
  | 43,x => if x<2 then 14 else if x<3 then 0 else if x<4 then 14 else if x<5 then 0 else if x<6 then 14 else if x<7 then 0 else if x<8 then 14 else if x<9 then 1 else 14
  | 44,x => if x<2 then 8 else if x<3 then 0 else if x<4 then 8 else if x<5 then 0 else if x<6 then 8 else if x<7 then 0 else if x<8 then 8 else if x<9 then 1 else 8
  | 45,x => if x<2 then 15 else if x<3 then 1 else if x<4 then 15 else if x<5 then 1 else if x<6 then 15 else if x<7 then 1 else if x<8 then 15 else if x<9 then 2 else 15
  | 46,x => if x<2 then 6 else if x<3 then 0 else if x<4 then 6 else if x<5 then 0 else if x<6 then 6 else if x<7 then 0 else if x<8 then 6 else if x<9 then 1 else 6
  | 47,x => if x<2 then 10 else if x<3 then 0 else if x<4 then 10 else if x<5 then 0 else if x<6 then 10 else if x<7 then 0 else if x<8 then 10 else if x<9 then 1 else 10
  | 48,x => if x<2 then 12 else if x<3 then 0 else if x<4 then 12 else if x<5 then 0 else 12
  | 49,x => if x<2 then 15 else if x<3 then 0 else if x<4 then 15 else if x<5 then 0 else 15
  | 50,x => if x<2 then 10 else if x<3 then 0 else if x<4 then 10 else if x<5 then 0 else 10
  | 51,x => if x<2 then 12 else if x<3 then 0 else if x<4 then 12 else if x<5 then 0 else 12
  | 52,x => if x<2 then 7 else if x<3 then 0 else if x<4 then 7 else if x<5 then 0 else 7
  | 53,x => if x<2 then 14 else if x<3 then 0 else if x<4 then 14 else if x<5 then 0 else 14
  | 54,x => if x<2 then 8 else if x<3 then 0 else if x<4 then 8 else if x<5 then 0 else 8
  | 55,x => if x<2 then 15 else if x<3 then 1 else if x<4 then 15 else if x<5 then 1 else 15
  | 56,x => if x<2 then 6 else if x<3 then 0 else if x<4 then 6 else if x<5 then 0 else 6
  | 57,x => if x<2 then 10 else if x<3 then 0 else if x<4 then 10 else if x<5 then 0 else 10
  | _,_ => 0

def fast (f w : ℕ) (c : List ℕ) := (which f w).all fun i =>
  decide ((c.map (charge i)).sum < demandOf i)

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
theorem tariffTable : ([12,13].all fun f => (List.range 24).all fun w =>
  (groupPlans f w).all fun p => decide (p.id∈which f w ∧ demandOf p.id=p.demand) &&
    (List.range 47).all fun a => decide (charge p.id a=if a∈p.sizes then p.limit a else p.demand))=true := by
  decide +kernel

theorem fast_sound {f w : ℕ} (hf : f∈[12,13]) (hw : w<24) (c : List ℕ) (mass : c.sum=46)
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

end ToroidalSide46Numeric

namespace ToroidalSide46Numeric
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2_2 : ((colLists 3 2 38).all (fun tail => both (2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<11 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_2 : ((colLists 4 2 40).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<9 at hk
  interval_cases k
  · exact coverage7_2_2_2_2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_3 : ((colLists 4 3 39).all (fun tail => both (2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2_4 : ((colLists 4 4 38).all (fun tail => both (2::2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_2 : ((colLists 5 2 42).all (fun tail => both (2::2::tail)))=true := by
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
private theorem coverage7_2_3_3 : ((colLists 4 3 38).all (fun tail => both (2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3_4 : ((colLists 4 4 37).all (fun tail => both (2::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_3 : ((colLists 5 3 41).all (fun tail => both (2::3::tail)))=true := by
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
private theorem coverage7_2_4_4 : ((colLists 4 4 36).all (fun tail => both (2::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2_4 : ((colLists 5 4 40).all (fun tail => both (2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage7_2_4_4
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_2 : ((colLists 6 2 44).all (fun tail => both (2::tail)))=true := by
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
private theorem coverage7_3_3_3 : ((colLists 4 3 37).all (fun tail => both (3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3_4 : ((colLists 4 4 36).all (fun tail => both (3::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_3 : ((colLists 5 3 40).all (fun tail => both (3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact coverage7_3_3_3
  · exact coverage7_3_3_4
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3_4 : ((colLists 5 4 39).all (fun tail => both (3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_3 : ((colLists 6 3 43).all (fun tail => both (3::tail)))=true := by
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
private theorem coverage7_4_4 : ((colLists 5 4 38).all (fun tail => both (4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage7_4 : ((colLists 6 4 42).all (fun tail => both (4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage7_4_4
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage7 : ((colLists 7 2 46).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage7_2
  · exact coverage7_3
  · exact coverage7_4
  · decide +kernel
  · decide +kernel

end ToroidalSide46Numeric

namespace ToroidalSide46Numeric
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_2 : ((colLists 4 2 38).all (fun tail => both (2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_3 : ((colLists 4 3 37).all (fun tail => both (2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2_4 : ((colLists 4 4 36).all (fun tail => both (2::2::2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_2 : ((colLists 5 2 40).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  · exact coverage8_2_2_2_2
  · exact coverage8_2_2_2_3
  · exact coverage8_2_2_2_4
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_3_3 : ((colLists 4 3 36).all (fun tail => both (2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2_3 : ((colLists 5 3 39).all (fun tail => both (2::2::3::tail)))=true := by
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
private theorem coverage8_2_2_4 : ((colLists 5 4 38).all (fun tail => both (2::2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_2 : ((colLists 6 2 42).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  · exact coverage8_2_2_2
  · exact coverage8_2_2_3
  · exact coverage8_2_2_4
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_3_3 : ((colLists 4 3 35).all (fun tail => both (2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3_3 : ((colLists 5 3 38).all (fun tail => both (2::3::3::tail)))=true := by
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
private theorem coverage8_2_3_4 : ((colLists 5 4 37).all (fun tail => both (2::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_3 : ((colLists 6 3 41).all (fun tail => both (2::3::tail)))=true := by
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
private theorem coverage8_2_4_4 : ((colLists 5 4 36).all (fun tail => both (2::4::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2_4 : ((colLists 6 4 40).all (fun tail => both (2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage8_2_4_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_2 : ((colLists 7 2 44).all (fun tail => both (2::tail)))=true := by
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
private theorem coverage8_3_3_3_3 : ((colLists 4 3 34).all (fun tail => both (3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3_3 : ((colLists 5 3 37).all (fun tail => both (3::3::3::tail)))=true := by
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
private theorem coverage8_3_3_4 : ((colLists 5 4 36).all (fun tail => both (3::3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_3 : ((colLists 6 3 40).all (fun tail => both (3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage8_3_3_3
  · exact coverage8_3_3_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3_4 : ((colLists 6 4 39).all (fun tail => both (3::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_3 : ((colLists 7 3 43).all (fun tail => both (3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage8_3_3
  · exact coverage8_3_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage8_4 : ((colLists 7 4 42).all (fun tail => both (4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage8 : ((colLists 8 2 46).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage8_2
  · exact coverage8_3
  · exact coverage8_4
  · decide +kernel

end ToroidalSide46Numeric

namespace ToroidalSide46Numeric
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_2 : ((colLists 4 2 36).all (fun tail => both (2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<8 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2_3 : ((colLists 4 3 35).all (fun tail => both (2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_2 : ((colLists 5 2 38).all (fun tail => both (2::2::2::2::tail)))=true := by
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
private theorem coverage9_2_2_2_3_3 : ((colLists 4 3 34).all (fun tail => both (2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2_3 : ((colLists 5 3 37).all (fun tail => both (2::2::2::3::tail)))=true := by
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
private theorem coverage9_2_2_2_4 : ((colLists 5 4 36).all (fun tail => both (2::2::2::4::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_2 : ((colLists 6 2 40).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage9_2_2_2_2
  · exact coverage9_2_2_2_3
  · exact coverage9_2_2_2_4
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_3_3_3 : ((colLists 4 3 33).all (fun tail => both (2::2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_2_3_3 : ((colLists 5 3 36).all (fun tail => both (2::2::3::3::tail)))=true := by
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
private theorem coverage9_2_2_3 : ((colLists 6 3 39).all (fun tail => both (2::2::3::tail)))=true := by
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
private theorem coverage9_2_2 : ((colLists 7 2 42).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage9_2_2_2
  · exact coverage9_2_2_3
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_3_3_3_3 : ((colLists 4 3 32).all (fun tail => both (2::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_3_3_3 : ((colLists 5 3 35).all (fun tail => both (2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage9_2_3_3_3_3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2_3_3 : ((colLists 6 3 38).all (fun tail => both (2::3::3::tail)))=true := by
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
private theorem coverage9_2_3 : ((colLists 7 3 41).all (fun tail => both (2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage9_2_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_2 : ((colLists 8 2 44).all (fun tail => both (2::tail)))=true := by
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
private theorem coverage9_3_3_3_3 : ((colLists 5 3 34).all (fun tail => both (3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3_3_3 : ((colLists 6 3 37).all (fun tail => both (3::3::3::tail)))=true := by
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
private theorem coverage9_3_3 : ((colLists 7 3 40).all (fun tail => both (3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage9_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage9_3 : ((colLists 8 3 43).all (fun tail => both (3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage9_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage9 : ((colLists 9 2 46).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage9_2
  · exact coverage9_3
  · decide +kernel
  · decide +kernel

end ToroidalSide46Numeric

namespace ToroidalSide46Numeric
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_2 : ((colLists 4 2 34).all (fun tail => both (2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2_3 : ((colLists 4 3 33).all (fun tail => both (2::2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_2 : ((colLists 5 2 36).all (fun tail => both (2::2::2::2::2::tail)))=true := by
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
private theorem coverage10_2_2_2_2_3_3 : ((colLists 4 3 32).all (fun tail => both (2::2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2_3 : ((colLists 5 3 35).all (fun tail => both (2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage10_2_2_2_2_3_3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_2 : ((colLists 6 2 38).all (fun tail => both (2::2::2::2::tail)))=true := by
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
private theorem coverage10_2_2_2_3_3 : ((colLists 5 3 34).all (fun tail => both (2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_2_3 : ((colLists 6 3 37).all (fun tail => both (2::2::2::3::tail)))=true := by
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
private theorem coverage10_2_2_2 : ((colLists 7 2 40).all (fun tail => both (2::2::2::tail)))=true := by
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
private theorem coverage10_2_2_3_3_3 : ((colLists 5 3 33).all (fun tail => both (2::2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_3_3 : ((colLists 6 3 36).all (fun tail => both (2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage10_2_2_3_3_3
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2_3 : ((colLists 7 3 39).all (fun tail => both (2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage10_2_2_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_2 : ((colLists 8 2 42).all (fun tail => both (2::2::tail)))=true := by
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
private theorem coverage10_2_3_3_3_3 : ((colLists 5 3 32).all (fun tail => both (2::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_3_3_3 : ((colLists 6 3 35).all (fun tail => both (2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage10_2_3_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_3_3 : ((colLists 7 3 38).all (fun tail => both (2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage10_2_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2_3 : ((colLists 8 3 41).all (fun tail => both (2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage10_2_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_2 : ((colLists 9 2 44).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage10_2_2
  · exact coverage10_2_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_3_3_3_3_3 : ((colLists 5 3 31).all (fun tail => both (3::3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_3_3_3_3 : ((colLists 6 3 34).all (fun tail => both (3::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage10_3_3_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_3_3_3 : ((colLists 7 3 37).all (fun tail => both (3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage10_3_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_3_3 : ((colLists 8 3 40).all (fun tail => both (3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage10_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage10_3 : ((colLists 9 3 43).all (fun tail => both (3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage10_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage10 : ((colLists 10 2 46).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage10_2
  · exact coverage10_3
  · decide +kernel

end ToroidalSide46Numeric

namespace ToroidalSide46Numeric
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_2_2 : ((colLists 4 2 32).all (fun tail => both (2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<7 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2_2 : ((colLists 5 2 34).all (fun tail => both (2::2::2::2::2::2::tail)))=true := by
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
private theorem coverage11_2_2_2_2_2_3 : ((colLists 5 3 33).all (fun tail => both (2::2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_2 : ((colLists 6 2 36).all (fun tail => both (2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage11_2_2_2_2_2_2
  · exact coverage11_2_2_2_2_2_3
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_3_3 : ((colLists 5 3 32).all (fun tail => both (2::2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2_3 : ((colLists 6 3 35).all (fun tail => both (2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage11_2_2_2_2_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_2 : ((colLists 7 2 38).all (fun tail => both (2::2::2::2::tail)))=true := by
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
private theorem coverage11_2_2_2_3_3_3 : ((colLists 5 3 31).all (fun tail => both (2::2::2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_3_3 : ((colLists 6 3 34).all (fun tail => both (2::2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage11_2_2_2_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2_3 : ((colLists 7 3 37).all (fun tail => both (2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage11_2_2_2_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_2 : ((colLists 8 2 40).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage11_2_2_2_2
  · exact coverage11_2_2_2_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_3_3_3 : ((colLists 6 3 33).all (fun tail => both (2::2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_3_3 : ((colLists 7 3 36).all (fun tail => both (2::2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage11_2_2_3_3_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2_3 : ((colLists 8 3 39).all (fun tail => both (2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage11_2_2_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_2 : ((colLists 9 2 42).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage11_2_2_2
  · exact coverage11_2_2_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_3_3_3 : ((colLists 7 3 35).all (fun tail => both (2::3::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_3_3 : ((colLists 8 3 38).all (fun tail => both (2::3::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage11_2_3_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2_3 : ((colLists 9 3 41).all (fun tail => both (2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage11_2_3_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage11_2 : ((colLists 10 2 44).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage11_2_2
  · exact coverage11_2_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage11 : ((colLists 11 2 46).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage11_2
  · decide +kernel
  · decide +kernel

end ToroidalSide46Numeric

namespace ToroidalSide46Numeric
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2_2_2 : ((colLists 4 2 30).all (fun tail => both (2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2_2 : ((colLists 5 2 32).all (fun tail => both (2::2::2::2::2::2::2::tail)))=true := by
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
private theorem coverage12_2_2_2_2_2_2_3 : ((colLists 5 3 31).all (fun tail => both (2::2::2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_2 : ((colLists 6 2 34).all (fun tail => both (2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage12_2_2_2_2_2_2_2
  · exact coverage12_2_2_2_2_2_2_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2_3 : ((colLists 6 3 33).all (fun tail => both (2::2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_2 : ((colLists 7 2 36).all (fun tail => both (2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage12_2_2_2_2_2_2
  · exact coverage12_2_2_2_2_2_3
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2_3 : ((colLists 7 3 35).all (fun tail => both (2::2::2::2::3::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2_2 : ((colLists 8 2 38).all (fun tail => both (2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage12_2_2_2_2_2
  · exact coverage12_2_2_2_2_3
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2_2 : ((colLists 9 2 40).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage12_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2_2 : ((colLists 10 2 42).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage12_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage12_2 : ((colLists 11 2 44).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage12_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage12 : ((colLists 12 2 46).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage12_2
  · decide +kernel

end ToroidalSide46Numeric

namespace ToroidalSide46Numeric
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_2_2_2_2 : ((colLists 4 2 28).all (fun tail => both (2::2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<6 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_2_2_2 : ((colLists 5 2 30).all (fun tail => both (2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<5 at hk
  interval_cases k
  · exact coverage13_2_2_2_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2_2_2 : ((colLists 6 2 32).all (fun tail => both (2::2::2::2::2::2::2::tail)))=true := by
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
private theorem coverage13_2_2_2_2_2_2 : ((colLists 7 2 34).all (fun tail => both (2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage13_2_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2_2 : ((colLists 8 2 36).all (fun tail => both (2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage13_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2_2 : ((colLists 9 2 38).all (fun tail => both (2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage13_2_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2_2 : ((colLists 10 2 40).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage13_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2_2 : ((colLists 11 2 42).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage13_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage13_2 : ((colLists 12 2 44).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage13_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage13 : ((colLists 13 2 46).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage13_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2_2_2_2 : ((colLists 5 2 28).all (fun tail => both (2::2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2_2_2 : ((colLists 6 2 30).all (fun tail => both (2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  · exact coverage14_2_2_2_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2_2 : ((colLists 7 2 32).all (fun tail => both (2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage14_2_2_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2_2 : ((colLists 8 2 34).all (fun tail => both (2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage14_2_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2_2 : ((colLists 9 2 36).all (fun tail => both (2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage14_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2_2 : ((colLists 10 2 38).all (fun tail => both (2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage14_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2_2 : ((colLists 11 2 40).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage14_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2_2 : ((colLists 12 2 42).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage14_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage14_2 : ((colLists 13 2 44).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage14_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage14 : ((colLists 14 2 46).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage14_2
  · decide +kernel

end ToroidalSide46Numeric

namespace ToroidalSide46Numeric
set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2_2_2_2_2_2_2_2 : ((colLists 5 2 26).all (fun tail => both (2::2::2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<4 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2_2_2_2_2_2_2 : ((colLists 6 2 28).all (fun tail => both (2::2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage15_2_2_2_2_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2_2_2_2_2_2 : ((colLists 7 2 30).all (fun tail => both (2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage15_2_2_2_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2_2_2_2_2 : ((colLists 8 2 32).all (fun tail => both (2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  · exact coverage15_2_2_2_2_2_2_2_2
  · decide +kernel
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2_2_2_2 : ((colLists 9 2 34).all (fun tail => both (2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage15_2_2_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2_2_2 : ((colLists 10 2 36).all (fun tail => both (2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage15_2_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2_2 : ((colLists 11 2 38).all (fun tail => both (2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage15_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2_2 : ((colLists 12 2 40).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage15_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2_2 : ((colLists 13 2 42).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage15_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage15_2 : ((colLists 14 2 44).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage15_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage15 : ((colLists 15 2 46).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage15_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage16_2_2_2_2_2_2_2_2_2 : ((colLists 7 2 28).all (fun tail => both (2::2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<3 at hk
  interval_cases k
  all_goals decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage16_2_2_2_2_2_2_2_2 : ((colLists 8 2 30).all (fun tail => both (2::2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage16_2_2_2_2_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage16_2_2_2_2_2_2_2 : ((colLists 9 2 32).all (fun tail => both (2::2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage16_2_2_2_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage16_2_2_2_2_2_2 : ((colLists 10 2 34).all (fun tail => both (2::2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage16_2_2_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage16_2_2_2_2_2 : ((colLists 11 2 36).all (fun tail => both (2::2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage16_2_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage16_2_2_2_2 : ((colLists 12 2 38).all (fun tail => both (2::2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage16_2_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage16_2_2_2 : ((colLists 13 2 40).all (fun tail => both (2::2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage16_2_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage16_2_2 : ((colLists 14 2 42).all (fun tail => both (2::2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<2 at hk
  interval_cases k
  · exact coverage16_2_2_2
  · decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
private theorem coverage16_2 : ((colLists 15 2 44).all (fun tail => both (2::tail)))=true := by
  apply splitColumn
  intro k hk
  change k<1 at hk
  interval_cases k
  · exact coverage16_2_2

set_option maxHeartbeats 0 in
set_option maxRecDepth 180000 in
theorem coverage16 : ((colLists 16 2 46).all (fun tail => both (tail)))=true := by
  apply splitColumn
  intro k hk
  change k<1 at hk
  interval_cases k
  · exact coverage16_2

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem coverage17 : ((colLists 17 2 46).all (fun tail => both (tail)))=true := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem coverage18 : ((colLists 18 2 46).all (fun tail => both (tail)))=true := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem coverage19 : ((colLists 19 2 46).all (fun tail => both (tail)))=true := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem coverage20 : ((colLists 20 2 46).all (fun tail => both (tail)))=true := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem coverage21 : ((colLists 21 2 46).all (fun tail => both (tail)))=true := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem coverage22 : ((colLists 22 2 46).all (fun tail => both (tail)))=true := by decide +kernel

set_option maxRecDepth 180000 in
set_option maxHeartbeats 0 in
theorem coverage23 : ((colLists 23 2 46).all (fun tail => both (tail)))=true := by decide +kernel

end ToroidalSide46Numeric

namespace ToroidalSide46Numeric
open ToroidalSide46Counts ToroidalSide46Profiles
private theorem all_widths (w : ℕ) (lo : 7 ≤ w) (hi : w ≤ 23) :
    ((colLists w 2 46).all both)=true := by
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
  · exact coverage23

private theorem cover (c r : List ℕ) (mass : c.sum=46) (parts : ∀a∈c,2 ≤ a)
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
  have domain : d∈colLists d.length 2 46 := dm ▸ col_mem d 2 sorted dp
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
theorem dispatch (c r : List ℕ) (mass : c.sum=46) (parts : ∀a∈c,2 ≤ a)
    (small : ∀a∈r,2 ≤ a) (sorted : r.Pairwise (·≥·)) (budget : cost r ≤ 13) :
    target c.length r=true ∨ (∃p∈plans,p.fits c r) ∨ ∃o : List ℕ,o.Perm c ∧ bound o < cost r := by
  rcases classify r small sorted budget with direct|⟨value,row⟩|⟨value,row⟩
  · exact Or.inl (by simp [target,direct])
  · rw [value]
    exact cover c r mass parts 12 (by decide) row
  · rw [value]
    exact cover c r mass parts 13 (by decide) row

end ToroidalSide46Numeric

namespace ToroidalSide46Ceiling
open Finset ToroidalSmallColumns ToroidalSide46Counts
abbrev K := Fin 46

def holes (A : K → Finset K) (v : K → K) : ℕ :=
  (univ.filter (fun y => (row A univ v y).card=0)).card

/-- Fourteen vacancies require one of the five listed column partitions. -/
theorem arrange (A : K → Finset K) (mass : (∑ i,(A i).card)=46)
    (paired : ∀i,(A i).Nonempty → 2≤(A i).card) :
    let C := univ.filter (fun i=>(A i).Nonempty)
    ∃ v : K→K, holes A v ≤ 14 ∧
      (14 ≤ holes A v → ∃ c∈exceptional, c.Perm (C.toList.map (fun i=>(A i).card))) := by
  classical
  let C := univ.filter (fun i=>(A i).Nonempty)
  obtain ⟨sum,two⟩ := ToroidalProfilePacking.columns A mass paired
  obtain ⟨o,op,ceiling⟩ := choose (C.toList.map (fun i=>(A i).card)) sum two
  obtain ⟨v,low⟩ := ToroidalSide35Empty.of_support_order A C o
    (fun i hi=>mem_filter.mpr ⟨mem_univ _,hi⟩) op
  change holes A v ≤ bound o at low
  rcases ceiling with ordinary|special
  · exact ⟨v,by omega,by omega⟩
  · exact ⟨v,low.trans_eq (exceptional_bound o special),fun _=>⟨o,special,op⟩⟩

end ToroidalSide46Ceiling

namespace ToroidalSide46Physical
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence
open ToroidalSide46Profiles ToroidalSide46Numeric ToroidalSide46Counts

/-- Rotate the columns so that the multiple rows have a certified horizontal placement. -/
theorem arrange (A : K → Finset K) (mass : (∑i,(A i).card)=46)
    (paired : ∀ i,(A i).Nonempty → 2≤(A i).card) :
    let C := univ.filter (fun i=>(A i).Nonempty)
    ∃ w : K→K, ∃ r : List ℕ,
      r.Perm ((univ.filter (fun y=>2 ≤ load A w y)).toList.map (load A w)) ∧
      r.Pairwise (·≥·) ∧ (target C.card r=true ∨ (cost r=14 ∧ C.card ≤ 5)) ∧ ∀ y,row A univ w y⊆C := by
  classical
  let C := univ.filter (fun i=>(A i).Nonempty)
  change ∃ w : K→K, ∃ r : List ℕ, _ ∧ _ ∧ (target C.card r=true ∨ (cost r=14 ∧ C.card ≤ 5)) ∧ _
  obtain ⟨sum,two⟩ := ToroidalProfilePacking.columns A mass paired
  let c := C.toList.map (fun i=>(A i).card)
  have cp : c.Perm (C.toList.map (fun i=>(A i).card)) := List.Perm.refl _
  let holes (w : K→K) := (level (load A w) 0).card
  obtain ⟨initial,ceiling,exception⟩ := ToroidalSide46Ceiling.arrange A mass paired
  change holes initial ≤ 14 at ceiling
  let attained (k : ℕ) := ∃z : K→K, holes z=k
  have existsCount : ∃k,attained k := ⟨holes initial,initial,rfl⟩
  obtain ⟨v,mine⟩ := Nat.find_spec existsCount
  have opt (w : K→K) : holes v ≤ holes w := mine.trans_le (Nat.find_min' existsCount ⟨w,rfl⟩)
  have cap := (opt initial).trans ceiling
  have inside (w : K→K) (y : K) : row A univ w y ⊆ C := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,⟨_,(mem_filter.mp hi).2⟩⟩
  have rowsum : (∑ y,load A v y)=46 := (row_sum A univ v).trans mass
  obtain ⟨r,order,small,sorted,ex⟩ := ToroidalProfilePacking.summarize (load A v) rowsum
  change cost r=holes v at ex
  have width : c.length=C.card := by simpa [C] using cp.length_eq
  by_cases high : 13 < cost r
  · have count : cost r=14 := by omega
    have worst : 14 ≤ ToroidalSide46Ceiling.holes A initial := by
      change 14 ≤ holes initial
      have := opt initial
      omega
    obtain ⟨q,hq,perm⟩ := exception worst
    have short : exceptional.all (fun l => decide (l.length ≤ 5))=true := by decide
    have len := of_decide_eq_true (List.all_eq_true.mp short q hq)
    have clen : q.length=C.card := by simpa [C] using perm.length_eq
    exact ⟨v,r,order,sorted,Or.inr ⟨count,by omega⟩,inside v⟩
  rcases dispatch c r (cp.sum_eq.trans sum) (fun k hk=>two k (cp.mem_iff.mp hk))
      small sorted (by omega) with direct | ⟨p,hp,fit⟩ | ⟨o,op,better⟩
  · exact ⟨v,r,order,sorted,Or.inl (width ▸ direct),inside v⟩
  · have same := fit.2.1
    obtain ⟨w,r',ord,pw,accept⟩ := of_plan p hp A v rowsum C (inside v) c cp
      (show p.fits c p.rows by rw [same]; exact fit) (same.symm ▸ order) (same.symm ▸ sorted) (same.symm ▸ ex) opt
    exact ⟨w,r',ord,pw,Or.inl (width ▸ accept),inside w⟩
  · obtain ⟨w,low⟩ := ToroidalSide35Empty.of_support_order A C o
      (fun i hi => mem_filter.mpr ⟨mem_univ _,hi⟩) (op.trans cp)
    change holes w ≤ bound o at low
    have best := opt w
    omega

end ToroidalSide46Physical

namespace ToroidalSide46Horizontal

/-- Thirteen pair rows on the 46-cycle, with distinct physical row identifiers. -/
theorem thirteen_pairs (R : Fin 46 → Finset (Fin 46)) (ids : List (Fin 46))
    (nd : ids.Nodup) (shape : ids.map (fun i => (R i).card) = List.replicate 13 2) :
    ToroidalLinkedPairs.joint R ids.toFinset := by
  have len := congrArg List.length shape
  simp only [List.length_map,List.length_replicate] at len
  apply ToroidalLinkedPairs.four_mul_add_two 11 (by decide) R ids.toFinset
    ((List.toFinset_card_of_nodup nd).trans len)
  intro i hi
  have entry := List.mem_map_of_mem (f:=fun j => (R j).card) (List.mem_toFinset.mp hi)
  rw [shape] at entry
  simpa using entry

end ToroidalSide46Horizontal

namespace ToroidalSide46Horizontal
open Finset ToroidalSide35Difference ToroidalThreeHorizontal ToroidalSide46Profiles
abbrev K := Fin 46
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
    (safe : ToroidalSide46Profiles.safe prior.sum todo=true) : shared w prior todo=true := by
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

end ToroidalSide46Horizontal

namespace ToroidalSide46Horizontal
open Finset ToroidalThreeHorizontal ToroidalSide35Difference ToroidalSide46Profiles
variable {I : Type*} [DecidableEq I]

/-- For any two allowable sets of shifts of size s, a collision budget t is too
small if the subgroup forced by its difference energy cannot exist. -/
def growthTest (s t : ℕ) : Bool :=
  let u := 2*s-t
  decide (t < s) || (decide (0 < s ∧ s<2*u ∧ u+t ≤ 2*s) &&
    (List.range 47).all fun h => decide (¬ (h ∣ 46 ∧ s ≤ h ∧ h*u ≤ s*s)))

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
      have bound := Nat.le_of_dvd (by decide : 0<46) dvd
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
    (roomA : (∑ x∈s,bill w a (R x).card)+z ≤ 46) (roomB : (∑ x∈s,bill w b (R x).card)+z ≤ 46) (initial : Placed R s) :
    Placed R (insert i (insert j s)) := by
  classical
  obtain ⟨h,apart⟩ := initial
  let allow (x : I) := (blocked R h s (R x))ᶜ
  have enough (x k) (card : (R x).card=k) (xc : R x⊆C) (room : (∑ j∈s,bill w k (R j).card)+z ≤ 46) : z ≤ (allow x).card := by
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
    (good : shared C.card [] preSizes=true) (roomA : (preSizes.map (bill C.card a)).sum+z ≤ 46) (roomB : (preSizes.map (bill C.card b)).sum+z ≤ 46) :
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
  have sum_bound (k : ℕ) (enough : (preSizes.map (bill C.card k)).sum+z ≤ 46) :
      (∑ x∈pre.toFinset,bill C.card k (R x).card)+z ≤ 46 := by
    rw [←sizes,List.map_map] at enough
    simpa only [List.sum_toFinset _ ndPre,Function.comp_def] using enough
  have result := append_budget a b C.card z (bill C.card a b) test R pre.toFinset i j fi fj ne ci cj (by
    simpa only [ci,cj] using difference_cost (R i) (R j) C (inside i (by simp)) (inside j (by simp)) le_rfl) C le_rfl
    (inside i (by simp)) (inside j (by simp)) (fun x hx => inside x (List.mem_append_left _ (List.mem_toFinset.mp hx)))
    (sum_bound a roomA) (sum_bound b roomB) placed
  have same : (pre++[i,j]).toFinset=insert i (insert j pre.toFinset) := by ext; simp
  rwa [same]
end ToroidalSide46Horizontal

namespace ToroidalSide46Horizontal
open Finset ToroidalSide46Profiles

theorem with_post (R : K → Finset K) (C : Finset K) (w : ℕ) (width : C.card ≤ w)
    (ids : List K) (nd : ids.Nodup) (inside : ∀i∈ids,R i⊆C) (pre post : List ℕ)
    (eq : ids.map (fun i => (R i).card)=pre++post) (cost : shared w pre post=true)
    (start : ∀ us : List K, us.Nodup → (∀i∈us,R i⊆C) → us.map (fun i=>(R i).card)=pre → Placed R us.toFinset) :
    Placed R ids.toFinset := by
  obtain ⟨a,b,rfl,sa,sb⟩ := List.map_eq_append_iff.mp eq
  exact run R C w width b a nd inside (by rwa [sa,sb]) (start a (List.nodup_append.mp nd).1 (fun i hi=>inside i (List.mem_append_left _ hi)) sa)

private theorem listed_pack (R : K → Finset K) (C : Finset K) (ids : List K)
    (nd : ids.Nodup) (inside : ∀i∈ids,R i⊆C) (p : ℕ × List ℕ) (listed : p∈specials)
    (width : C.card ≤ p.1) (eq : ids.map (fun i=>(R i).card)=p.2) : Placed R ids.toFinset := by
  classical
  simp only [specials,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨U,sub,_,uc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 46≤(univ : Finset K).card)
    have inU (i) (hi:i∈ids) := (inside i hi).trans sub
    apply tail_budget R U ids nd inU 4 4 14 (by rw [uc]; decide) [4,4] eq <;> rw [uc] <;> decide
  · exact thirteen_pairs R ids nd eq
  · obtain ⟨U,sub,_,uc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 46≤(univ : Finset K).card)
    have inU (i) (hi:i∈ids) := (inside i hi).trans sub
    apply tail_budget R U ids nd inU 2 2 4 (by rw [uc]; decide) [3,2,2,2,2,2,2,2,2,2] eq <;> rw [uc] <;> decide
  · apply with_post R C 46 width ids nd inside [4,4,4,4] [2] eq (by decide)
    intro ids nd inside eq
    obtain ⟨U,sub,_,uc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 46≤(univ : Finset K).card)
    have inU (i) (hi:i∈ids) := (inside i hi).trans sub
    apply tail_budget R U ids nd inU 4 4 14 (by rw [uc]; decide) [4,4] eq <;> rw [uc] <;> decide
  · obtain ⟨U,sub,_,uc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 46≤(univ : Finset K).card)
    have inU (i) (hi:i∈ids) := (inside i hi).trans sub
    apply tail_budget R U ids nd inU 3 3 7 (by rw [uc]; decide) [4,3,3,3] eq <;> rw [uc] <;> decide
  · obtain ⟨U,sub,_,uc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 7≤(univ : Finset K).card)
    have inU (i) (hi:i∈ids) := (inside i hi).trans sub
    apply tail_budget R U ids nd inU 4 4 11 (by rw [uc]; decide) [5,4] eq <;> rw [uc] <;> decide
  · obtain ⟨U,sub,_,uc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 46≤(univ : Finset K).card)
    have inU (i) (hi:i∈ids) := (inside i hi).trans sub
    apply tail_budget R U ids nd inU 4 4 14 (by rw [uc]; decide) [8] eq <;> rw [uc] <;> decide
  · obtain ⟨U,sub,_,uc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 6≤(univ : Finset K).card)
    have inU (i) (hi:i∈ids) := (inside i hi).trans sub
    apply tail_budget R U ids nd inU 5 5 20 (by rw [uc]; decide) [6] eq <;> rw [uc] <;> decide
theorem from_packed (R : K→Finset K) (C : Finset K) (ids : List K) (r : List ℕ)
    (nd : ids.Nodup) (inside : ∀i∈ids,R i⊆C) (eq : ids.map (fun i=>(R i).card)=r)
    (ok : packed C.card r=true) : Placed R ids.toFinset := by
  obtain ⟨p,hp,good⟩ := List.any_eq_true.mp ok
  obtain ⟨width,rows⟩ := of_decide_eq_true good
  exact listed_pack R C ids nd inside p hp width (eq.trans rows)
end ToroidalSide46Horizontal

namespace ToroidalSide46Horizontal
open Finset ToroidalSide46Profiles

/-- The seven row lists at excess fourteen that use the two parity classes. -/
def layerShapes : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,2,2,2,2],[3,2,2,2,2,2,2,2,2,2,2,2,2],[4,2,2,2,2,2,2,2,2,2,2,2],[3,3,2,2,2,2,2,2,2,2,2,2],[3,3,3,3,3,3,3],[5,3,3,3,3,3],[4,4,3,3,3,3]]

def LayerPlacement : Prop := ∀ (R : K → Finset K) (ids : List K), ids.Nodup →
  ids.map (fun i=>(R i).card)∈layerShapes → Placed R ids.toFinset

private def hardShapes : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,2,2,2,2],[3,2,2,2,2,2,2,2,2,2,2,2,2],[4,2,2,2,2,2,2,2,2,2,2,2],[3,3,2,2,2,2,2,2,2,2,2,2],[4,3,2,2,2,2,2,2,2,2,2],[3,3,3,2,2,2,2,2,2,2,2],[4,3,3,3,3,3,2],[3,3,3,3,3,3,3],[5,3,3,3,3,3],[4,4,3,3,3,3],[5,5,4,4]]

/-- Sorted lists whose entries spend exactly the specified excess. -/
private def rowsWithin : ℕ → ℕ → ℕ → List (List ℕ)
  | 0,_,e => if e=0 then [[]] else []
  | n+1,h,e => if e=0 then [[]] else (List.range (min (h-1) e)).flatMap fun k =>
      (rowsWithin n (k+2) (e-(k+1))).map ((k+2)::·)

private theorem membership (r : List ℕ) (fuel h : ℕ) (len : r.length ≤ fuel)
    (bounds : ∀a∈r,2 ≤ a ∧ a ≤ h) (sorted : r.Pairwise (·≥·)) :
    r∈rowsWithin fuel h (cost r) := by
  induction r generalizing fuel h with
  | nil => cases fuel <;> simp [rowsWithin,cost]
  | cons a r ih =>
    cases fuel with
    | zero => simp at len
    | succ n =>
      obtain ⟨lo,hi⟩ := bounds a (by simp)
      obtain ⟨down,ord⟩ := List.pairwise_cons.mp sorted
      have size : cost (a::r)=a-1+cost r := rfl
      have pos : cost (a::r)≠0 := by omega
      simp only [rowsWithin,if_neg pos,List.mem_flatMap,List.mem_map,List.mem_range]
      refine ⟨a-2,?_,r,?_,?_⟩
      · omega
      · rw [show a-2+2=a by omega,show cost (a::r)-(a-2+1)=cost r by omega]
        exact ih n a (by simpa using len) (fun i hi=>⟨(bounds i (by simp [hi])).1,down i hi⟩) ord
      · simp [show a-2+2=a by omega]

set_option maxRecDepth 30000 in
private theorem finite : ((rowsWithin 14 5 14).all fun r =>
    shared 5 [] r || decide (r∈hardShapes))=true := by decide +kernel

/-- Sort the multiple rows of an extremal five-column board and place them. -/
theorem fourteen (layers : LayerPlacement) (R : K→Finset K) (C : Finset K)
    (width : C.card ≤ 5) (ids : List K) (r : List ℕ) (nd : ids.Nodup)
    (inside : ∀i∈ids,R i⊆C) (eq : ids.map (fun i=>(R i).card)=r)
    (sorted : r.Pairwise (·≥·)) (small : ∀a∈r,2 ≤ a) (cost14 : cost r=14) : Placed R ids.toFinset := by
  have upper (a) (ha:a∈r) : a ≤ 5 := by
    obtain ⟨i,hi,v⟩ := List.mem_map.mp (eq.symm ▸ ha : a∈ids.map (fun i=>(R i).card))
    exact v ▸ (card_le_card (inside i hi)).trans width
  have len : r.length ≤ 14 := by
    have p : ∀a∈r.map (·-1),1 ≤ a := by
      intro k hk
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hk
      have := small a ha; omega
    have le := List.length_le_sum_of_one_le _ p
    rw [List.length_map] at le
    exact le.trans_eq cost14
  have mem := membership r 14 5 len (fun a ha=>⟨small a ha,upper a ha⟩) sorted
  rw [cost14] at mem
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp finite r mem) with cheap|hard
  · apply from_shared R C 5 width ids nd inside
    rwa [eq]
  have listed := of_decide_eq_true hard
  simp only [hardShapes,List.mem_cons,List.not_mem_nil,or_false] at listed
  rcases listed with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply layers R ids nd
    rw [eq]
    decide
  · apply layers R ids nd
    rw [eq]
    decide
  · apply layers R ids nd
    rw [eq]
    decide
  · apply layers R ids nd
    rw [eq]
    decide
  · obtain ⟨U,sub,_,uc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 5≤(univ : Finset K).card)
    have inU (i) (hi:i∈ids) := (inside i hi).trans sub
    apply tail_budget R U ids nd inU 2 2 4 (by rw [uc]; decide) [4,3,2,2,2,2,2,2,2] eq <;> rw [uc] <;> decide
  · obtain ⟨U,sub,_,uc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 5≤(univ : Finset K).card)
    have inU (i) (hi:i∈ids) := (inside i hi).trans sub
    apply tail_budget R U ids nd inU 2 2 4 (by rw [uc]; decide) [3,3,3,2,2,2,2,2,2] eq <;> rw [uc] <;> decide
  · apply with_post R C 5 width ids nd inside [4,3,3,3,3,3] [2] eq (by decide)
    intro ids nd inside eq
    obtain ⟨U,sub,_,uc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 5≤(univ : Finset K).card)
    have inU (i) (hi:i∈ids) := (inside i hi).trans sub
    apply tail_budget R U ids nd inU 3 3 8 (by rw [uc]; decide) [4,3,3,3] eq <;> rw [uc] <;> decide
  · apply layers R ids nd
    rw [eq]
    decide
  · apply layers R ids nd
    rw [eq]
    decide
  · apply layers R ids nd
    rw [eq]
    decide
  · obtain ⟨U,sub,_,uc⟩ := exists_subsuperset_card_eq (subset_univ C) width (by decide : 5≤(univ : Finset K).card)
    have inU (i) (hi:i∈ids) := (inside i hi).trans sub
    apply tail_budget R U ids nd inU 4 4 12 (by rw [uc]; decide) [5,5] eq <;> rw [uc] <;> decide
end ToroidalSide46Horizontal

namespace ToroidalSide46
open Finset ToroidalThreeHorizontal ToroidalSmallColumns ToroidalSide46Numeric
open ToroidalSide40Incidence ToroidalSide46Horizontal
open ToroidalSide46Profiles

theorem horizontal (res : LayerPlacement) (R : K → Finset K) (s C : Finset K) (r : List ℕ)
    (order : r.Perm (s.toList.map (fun i => (R i).card)))
    (sorted : r.Pairwise (·≥·)) (small : ∀k∈r,2 ≤ k)
    (ok : target C.card r=true ∨ (cost r=14 ∧ C.card ≤ 5)) (inside : ∀ i∈s,R i⊆C) : Placed R s := by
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
  rcases ok with ok|⟨cost14,width⟩
  case inr => exact place (fourteen res R C width ids r nd support shape.symm sorted small cost14)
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

theorem core (res : LayerPlacement) (S : Finset (K × K)) (size : S.card=46)
    (paired : ∀ p∈S, ∃ q∈S, q.2=p.2 ∧ q≠p) :
    ∃ v h : K → K, ∀ j : K, ∃! p : K × K, p∈S ∧ p.2+h (p.1+v p.2)=j := by
  classical
  apply ToroidalProfileBoard.core _ S size paired
  intro A total cols
  let C := univ.filter (fun i => (A i).Nonempty)
  obtain ⟨w,r,order,sorted,target,inside⟩ := ToroidalSide46Physical.arrange A total cols
  let R := row A univ w
  let s := univ.filter (fun y => 2≤(R y).card)
  have small (k : ℕ) (hk : k∈r) : 2 ≤ k := by
    obtain ⟨i,hi,v⟩ := List.mem_map.mp (order.mem_iff.mp hk)
    exact v ▸ (mem_filter.mp (mem_toList.mp hi)).2
  exact ⟨w,horizontal res R s C r order sorted small target (fun i _ => inside i)⟩
end ToroidalSide46

/-! Prime packing with allowed offset lists and arbitrary forbidden differences.
The finite-difference proof through exists_eval is taken from toroidal-shuffle-all-primes.lean. -/

namespace ShufflePrime.Difference

variable {V K : Type*} [AddCommMonoid V] [CommRing K]
def delta (h : V) (f : V → K) (x : V) : K := f (x+h) - f x

/-- All mixed forward differences of the specified order vanish. -/
def vanishes : Nat → (V → K) → Prop
  | 0, f => ∀ x, f x=0
  | n+1, f => ∀ h, vanishes n (delta h f)

theorem zero (n : Nat) : vanishes n (fun _ : V => (0 : K)) := by
  induction n with
  | zero => intro x; rfl
  | succ n ih => intro h; change vanishes n (fun _ : V => (0:K)-0); simpa using ih

private theorem plus {n : Nat} {f g : V → K} (hf : vanishes n f) (hg : vanishes n g) :
    vanishes n (fun x => f x+g x) := by
  induction n generalizing f g with
  | zero => intro x; change f x+g x=0; rw [hf x,hg x,add_zero]
  | succ n ih =>
    intro h
    have e : delta h (fun x => f x+g x) = fun x => delta h f x+delta h g x := by
      funext x; unfold delta; ring
    rw [e]
    exact ih (hf h) (hg h)

private theorem scale (b : K) {n : Nat} {f : V → K} (hf : vanishes n f) :
    vanishes n (fun x => b*f x) := by
  induction n generalizing f with
  | zero => intro x; change b*f x=0; rw [hf x,mul_zero]
  | succ n ih =>
    intro h
    have e : delta h (fun x => b*f x) = fun x => b*delta h f x := by
      funext x; unfold delta; ring
    rw [e]
    exact ih (hf h)

private theorem affine (l : V →+ K) (a : K) {n : Nat} {f : V → K} (hf : vanishes n f) :
    vanishes (n+1) (fun x => (l x+a)*f x) := by
  induction n generalizing a f with
  | zero =>
    intro h x
    simp [delta,hf x,hf (x+h)]
  | succ n ih =>
    intro h
    have e : delta h (fun x => (l x+a)*f x) =
        fun x => (l x+(a+l h))*delta h f x + l h*f x := by
      funext x; simp only [delta,map_add]; ring
    rw [e]
    exact plus (ih (a:=a+l h) (hf h)) (scale (l h) hf)

/-- A common list of linear parts with two choices of constant term. -/
structure Factor (V K : Type*) [AddCommMonoid V] [CommRing K] where
  linear : V →+ K
  a : K
  b : K

def product (right : Bool) : List (Factor V K) → V → K
  | [], _ => 1
  | q::qs, x => (q.linear x + (if right then q.b else q.a)) * product right qs x

theorem above (side : Bool) (fs : List (Factor V K)) :
    vanishes (fs.length+1) (product side fs) := by
  induction fs with
  | nil => intro h x; exact sub_self _
  | cons q fs ih => exact affine q.linear _ ih

theorem transfer (fs : List (Factor V K)) :
    vanishes fs.length (fun x => product false fs x - product true fs x) := by
  induction fs with
  | nil => intro x; exact sub_self _
  | cons q fs ih =>
    have e : (fun x => product false (q::fs) x-product true (q::fs) x) =
        fun x => (q.linear x+q.a)*(product false fs x-product true fs x) +
          (q.a-q.b)*product true fs x := by
      funext x; simp only [product, Bool.false_eq_true,if_false,if_true]; ring
    rw [e]
    exact plus (affine q.linear q.a ih) (scale (q.a-q.b) (above true fs))

end ShufflePrime.Difference

namespace ShufflePrime.Difference
variable {V K : Type*} [AddCommMonoid V] [Field K]

structure Axis (V : Type*) where
  dir : V
  degree : Nat
  special : Nat
  within : special ≤ degree

def order : List (Axis V) → Nat
  | [] => 0
  | a::rest => a.degree + order rest

def test : List (Axis V) → (V → K) → V → K
  | [], f => f
  | a::rest, f => (fwdDiff a.dir)^[a.degree] (test rest f)

/-- On the integer grid there is at most one nonzero value, of amplitude c. -/
def spike : List (Axis V) → (V → K) → V → K → Prop
  | [], f, x, c => f x=c
  | a::rest, f, x, c => ∀ k ≤ a.degree, spike rest f (x+k • a.dir) (if k=a.special then c else 0)

private theorem consume (v : V) (m d : Nat) (f : V → K) (hf : vanishes (m+d) f) :
    vanishes m ((fwdDiff v)^[d] f) := by
  induction d generalizing f with
  | zero => exact hf
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    exact ih (fwdDiff v f) (hf v)

private theorem consumes (axes : List (Axis V)) (m : Nat) (f : V → K)
    (hf : vanishes (m+order axes) f) : vanishes m (test axes f) := by
  induction axes generalizing m with
  | nil => exact hf
  | cons a rest ih =>
    apply consume a.dir m a.degree
    apply ih
    simpa only [order,Nat.add_assoc] using hf

def factor (a : Axis V) (K : Type*) [Field K] : K :=
  ((-1 : K)^(a.degree-a.special)) * (a.degree.choose a.special : K)

def amplitude (K : Type*) [Field K] : List (Axis V) → K
  | [] => 1
  | a::rest => factor a K * amplitude K rest

theorem test_spike (axes : List (Axis V)) (f : V → K) (x : V) (c : K) (h : spike axes f x c) :
    test axes f x = amplitude K axes * c := by
  induction axes generalizing x c with
  | nil => simpa only [test,amplitude,one_mul,spike] using h
  | cons a rest ih =>
    change ((fwdDiff a.dir)^[a.degree] (test rest f)) x = _
    rw [fwdDiff_iter_eq_sum_shift]
    rw [Finset.sum_eq_single a.special]
    · rw [ih _ _ (h a.special a.within)]
      simp [factor,amplitude,zsmul_eq_mul,mul_assoc]
    · intro k hk hn
      rw [ih _ _ (h k (by simpa using hk))]
      simp [hn]
    · intro no
      exact False.elim (no (Finset.mem_range.mpr (by have := a.within; omega)))

theorem special_zero (axes : List (Axis V)) (f : V → K) (x : V) (c : K)
    (onlyOne : spike axes f x c) (hf : vanishes (order axes) f)
    (units : amplitude K axes ≠ 0) : c=0 := by
  have hz := consumes axes 0 f (by simpa only [Nat.zero_add] using hf)
  have e := (test_spike axes f x c onlyOne).symm.trans (hz x)
  exact (mul_eq_zero.mp e).resolve_left units

omit [AddCommMonoid V] in
theorem prime_factors {p : Nat} [Fact p.Prime] (axes : List (Axis V))
    (bound : ∀ a ∈ axes, a.degree < p) : amplitude (ZMod p) axes ≠ 0 := by
  induction axes with
  | nil => exact one_ne_zero
  | cons a rest ih =>
    change factor a (ZMod p) * amplitude (ZMod p) rest ≠ 0
    apply mul_ne_zero _ (ih (fun b hb => bound b (List.mem_cons_of_mem a hb)))
    apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    have hp : p.Prime := Fact.out
    have cop := hp.coprime_choose_of_lt (bound a (List.mem_cons_self)) a.within
    exact fun h => (hp.coprime_iff_not_dvd.mp cop) ((ZMod.natCast_eq_zero_iff _ _).mp h)
end ShufflePrime.Difference

namespace ShufflePrime.Difference
variable {I K : Type*} [DecidableEq I] [Field K]

def direction (i : I) : I → Nat := fun j => if j=i then 1 else 0

def axesOf (ids : List I) (d u : I → Nat) (hu : ∀ i, u i ≤ d i) : List (Axis (I→Nat)) :=
  ids.map (fun i => ⟨direction i,d i,u i,hu i⟩)

theorem box_order (ids : List I) (d u : I → Nat) (hu : ∀ i, u i ≤ d i) :
    order (axesOf ids d u hu) = (ids.map d).sum := by
  induction ids with
  | nil => rfl
  | cons i l ih => exact congrArg (d i+·) ih

def agreesOn (ids : List I) (x u : I → Nat) := ∀ i ∈ ids, x i = u i

theorem box_spike (ids : List I) (nd : ids.Nodup) (d u : I → Nat) (hu : ∀ i, u i ≤ d i)
    (f : (I → Nat) → K) (origin : I → Nat) (c : K) (fresh : ∀ i ∈ ids, origin i=0)
    (values : ∀ t, (∀ i ∈ ids, t i ≤ d i) → (∀ i ∉ ids, t i=origin i) →
      f t = (@ite _ (agreesOn ids t u) (Classical.propDecidable _) c 0)) :
    spike (axesOf ids d u hu) f origin c := by
  classical
  induction ids generalizing origin c with
  | nil =>
    have eq := values origin (by simp) (by simp)
    simpa [spike,axesOf,agreesOn] using eq
  | cons i rest ih =>
    obtain ⟨away,nd'⟩ := List.nodup_cons.mp nd
    intro k hk
    let next := origin + k • direction i
    have same (j : I) (hj : j ≠ i) : next j=origin j := by simp [next, direction, hj]
    have selected : next i=k := by simp [next,direction, fresh i List.mem_cons_self]
    apply ih nd' next (if k=u i then c else 0)
    · intro j hj
      rw [same j (by intro e; exact away (e ▸ hj))]
      exact fresh j (List.mem_cons_of_mem i hj)
    · intro t small outside
      have index : t i=k := (outside i away).trans selected
      have within : ∀ j ∈ i::rest, t j ≤ d j := by
        intro j h
        rcases List.mem_cons.mp h with rfl|later
        · exact index ▸ hk
        · exact small j later
      have agree : ∀ j ∉ i::rest, t j=origin j := by
        intro j hj
        have ne : j ≠ i := fun e => hj (List.mem_cons.mpr (Or.inl e))
        have hr : j ∉ rest := fun m => hj (List.mem_cons_of_mem i m)
        exact (outside j hr).trans (same j ne)
      rw [values t within agree]
      by_cases ek : k=u i <;> by_cases tail : agreesOn rest t u
      all_goals simp_all [agreesOn]

theorem box_nonzero {p : Nat} [Fact p.Prime] (ids : List I) (nd : ids.Nodup)
    (full : ∀ i, i∈ids) (d u : I → Nat) (hu : ∀ i, u i ≤ d i) (bound : ∀ i, d i < p)
    (f : (I→Nat) → ZMod p) (c : ZMod p)
    (values : ∀ t, (∀ i, t i ≤ d i) → f t=(@ite _ (t=u) (Classical.propDecidable _) c 0))
    (kill : vanishes (ids.map d).sum f) : c=0 := by
  classical
  let axes := axesOf ids d u hu
  apply special_zero axes f 0 c
  · apply box_spike ids nd d u hu f 0 c (by simp)
    intro t within _
    have eq : agreesOn ids t u ↔ t=u := ⟨fun h => funext (fun i => h i (full i)),by rintro rfl; simp [agreesOn]⟩
    simpa only [eq] using values t (fun i => within i (full i))
  · simpa only [axes,box_order] using kill
  · apply prime_factors
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact bound i

end ShufflePrime.Difference

namespace ShufflePrime.Tiles

structure Tile where
  start : Nat
  width : Nat

def separated (a b : Tile) : Prop := a.start+a.width ≤ b.start ∨ b.start+b.width < a.start

def volume (ts : List Tile) : Nat := (ts.map Tile.width).sum

def covers : List Tile → Finset Nat
  | [] => ∅
  | a::ts => Finset.Ico a.start (a.start+a.width) ∪ covers ts

theorem mem_covers (ts : List Tile) (k : Nat) :
    k ∈ covers ts ↔ ∃ a ∈ ts, a.start ≤ k ∧ k < a.start+a.width := by
  induction ts with
  | nil => simp [covers]
  | cons a ts ih =>
    simp only [covers,Finset.mem_union,Finset.mem_Ico,ih,List.mem_cons]
    constructor
    · rintro (h|⟨b,hb,eq⟩)
      · exact ⟨a,Or.inl rfl,h⟩
      · exact ⟨b,Or.inr hb,eq⟩
    · rintro ⟨b,rfl|hb,eq⟩
      · exact Or.inl eq
      · exact Or.inr ⟨b,hb,eq⟩

private theorem card (ts : List Tile) (h : ts.Pairwise separated) : (covers ts).card = volume ts := by
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    have hh := List.pairwise_cons.mp h
    have ds : Disjoint (Finset.Ico a.start (a.start+a.width)) (covers ts) := by
      apply Finset.disjoint_left.mpr
      intro k hk hrest
      obtain ⟨l,r⟩ := Finset.mem_Ico.mp hk
      obtain ⟨b,hb,lo,hi⟩ := (mem_covers ts k).mp hrest
      rcases hh.1 b hb with h|h <;> omega
    rw [covers,Finset.card_union_of_disjoint ds,ih hh.2,Nat.card_Ico]
    simp [volume]

def aligned : Nat → List Tile → Prop
  | _, [] => True
  | lo, a::ts => a.start=lo ∧ aligned (lo+a.width) ts

theorem unique (ts : List Tile) (lo : Nat) (h : ts.Pairwise separated)
    (pos : ∀ a ∈ ts, 0 < a.width)
    (fits : ∀ a ∈ ts, lo ≤ a.start ∧ a.start+a.width ≤ lo+volume ts) : aligned lo ts := by
  induction ts generalizing lo with
  | nil => trivial
  | cons a ts ih =>
    have hh := List.pairwise_cons.mp h
    have cover : covers (a::ts) = Finset.Ico lo (lo+volume (a::ts)) := by
      apply Finset.eq_of_subset_of_card_le
      · intro k hk
        obtain ⟨b,hb,l,r⟩ := (mem_covers _ _).mp hk
        have := fits b hb
        exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
      · rw [card _ h,Nat.card_Ico]; omega
    have headFit := fits a List.mem_cons_self
    have start : a.start=lo := by
      by_contra ne
      have e : a.start-1 ∈ covers (a::ts) := by
        rw [cover]; exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
      obtain ⟨b,hb,l,r⟩ := (mem_covers _ _).mp e
      rcases List.mem_cons.mp hb with eq|later
      · subst b; omega
      · rcases hh.1 b later with z|z <;> omega
    refine ⟨start,ih (lo+a.width) hh.2 (fun b hb => pos b (List.mem_cons_of_mem a hb)) ?_⟩
    intro b hb
    have input := fits b (List.mem_cons_of_mem a hb)
    have width : volume (a::ts) = a.width+volume ts := rfl
    rcases hh.1 b hb with first|second
    · constructor <;> omega
    · omega

end ShufflePrime.Tiles

namespace ShufflePrime.Layout
variable {I : Type*} [DecidableEq I]

def total (w : I→Nat) (ids : List I) := (ids.map w).sum

def before (w : I→Nat) : List I → I → Nat
  | [], _ => 0
  | i::ids, j => if j=i then 0 else w i+before w ids j

def tiles (w t : I→Nat) (ids : List I) : List Tiles.Tile :=
  ids.map fun i => ⟨t i,w i⟩

theorem bound (w : I→Nat) (ids : List I) (i : I) (hi : i∈ids) :
    before w ids i + w i ≤ total w ids := by
  induction ids with
  | nil => simp at hi
  | cons j ids ih =>
    rcases List.mem_cons.mp hi with eq|later
    · subst i; simp [before,total]
    · by_cases eq : i=j
      · subst i; simp [before,total]
      · rw [before,if_neg eq]
        have z := ih later
        change _ ≤ w j+total w ids
        omega

theorem aligned_iff (w t : I→Nat) (ids : List I) (nd : ids.Nodup) (lo : Nat) :
    Tiles.aligned lo (tiles w t ids) ↔ ∀ i ∈ ids, t i=lo+before w ids i := by
  induction ids generalizing lo with
  | nil => simp [tiles,Tiles.aligned]
  | cons i ids ih =>
    obtain ⟨ni,nd'⟩ := List.nodup_cons.mp nd
    change (t i=lo ∧ Tiles.aligned (lo+w i) (tiles w t ids)) ↔ _
    rw [ih nd' (lo+w i)]
    simp only [List.forall_mem_cons, before]
    constructor
    · rintro ⟨head,tail⟩
      refine ⟨head,?_⟩
      intro j hj
      have ne : j≠i := by intro e; exact ni (e ▸ hj)
      simpa [ne,Nat.add_assoc] using tail j hj
    · rintro ⟨head,tail⟩
      refine ⟨head,?_⟩
      intro j hj
      have ne : j≠i := by intro e; exact ni (e ▸ hj)
      simpa [ne,Nat.add_assoc] using tail j hj

theorem aligned_sep (ts : List Tiles.Tile) (lo : Nat) (h : Tiles.aligned lo ts) :
    ts.Pairwise Tiles.separated ∧ ∀ a∈ts, lo ≤ a.start := by
  induction ts generalizing lo with
  | nil => simp
  | cons a ts ih =>
    obtain ⟨eq,tail⟩ := h
    obtain ⟨pairs,lower⟩ := ih _ tail
    refine ⟨List.pairwise_cons.mpr ⟨?_,pairs⟩,?_⟩
    · intro b hb; exact Or.inl (eq ▸ lower b hb)
    · intro b hb; rcases List.mem_cons.mp hb with rfl|later
      · omega
      · have := lower b later; omega

theorem numbered (w t : I→Nat) (ids : List I) (nd : ids.Nodup)
    (pos : ∀ i ∈ ids, 0 < w i) (fit : ∀ i ∈ ids, t i+w i ≤ total w ids) :
    (tiles w t ids).Pairwise Tiles.separated ↔ ∀ i∈ids, t i=before w ids i := by
  have aligned := aligned_iff w t ids nd 0
  simp only [Nat.zero_add] at aligned
  constructor
  · intro pairs
    apply aligned.mp
    apply Tiles.unique _ _ pairs
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      exact pos i hi
    · intro a ha
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      refine ⟨Nat.zero_le _,?_⟩
      simpa [Tiles.volume,tiles,total,Function.comp_def] using fit i hi
  · intro h
    exact (aligned_sep _ _ (aligned.mpr h)).1

end ShufflePrime.Layout

namespace ShufflePrime.Packing
open Difference Layout
variable {I : Type*} [DecidableEq I] {p : Nat} [Fact p.Prime]

def form (i j : I) : (I → Nat) →+ ZMod p where
  toFun x := (x j : ZMod p) - (x i : ZMod p)
  map_zero' := by simp
  map_add' x y := by simp; ring

def block (w : I → Nat) (bad : I → I → List (ZMod p)) (i j : I) :
    List (Factor (I→Nat) (ZMod p)) :=
  (List.range (w i + w j)).map (fun (k : Nat) => ⟨form i j, -((bad i j)[k]?.getD 0), (w j : ZMod p)-k⟩)

def factors (w : I → Nat) (bad : I → I → List (ZMod p)) : List I → List (Factor (I→Nat) (ZMod p))
  | [] => []
  | i::ids => (ids.flatMap (block w bad i)) ++ factors w bad ids

omit [DecidableEq I] in
private theorem length_first (w : I→Nat) (bad : I → I → List (ZMod p)) (i : I) (ids : List I) :
    (ids.flatMap (block w bad i)).length = ids.length*w i + total w ids := by
  induction ids with
  | nil => simp [total]
  | cons j ids ih =>
    simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,block,List.length_map,List.length_range]
    change _ = (ids.length+1)*w i + (w j+total w ids)
    ring

private theorem length_factors (w : I→Nat) (bad : I → I → List (ZMod p)) (ids : List I) :
    (factors w bad ids).length + total w ids = ids.length * total w ids := by
  induction ids with
  | nil => simp [factors,total]
  | cons i ids ih =>
    rw [factors,List.length_append,length_first]
    change ids.length*w i+total w ids + (factors w bad ids).length + (w i+total w ids) =
      (ids.length+1)*(w i+total w ids)
    rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,← ih]
    omega

omit [DecidableEq I] in
private theorem degree_sum (w : I→Nat) (ids : List I) (S : Nat) (hs : ∀ i∈ids, w i ≤ S) :
    (ids.map (fun i => S - w i)).sum + total w ids = ids.length * S := by
  induction ids with
  | nil => simp [total]
  | cons i ids ih =>
    specialize ih (fun j hj => hs j (List.mem_cons_of_mem i hj))
    have hi := hs i List.mem_cons_self
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    change _ + (w i + total w ids) = _
    omega

theorem number_of_factors (w : I→Nat) (bad : I → I → List (ZMod p)) (ids : List I) :
    (factors w bad ids).length = (ids.map (fun i => total w ids - w i)).sum := by
  apply Nat.add_right_cancel (m:=total w ids)
  rw [length_factors, degree_sum]
  intro i hi; have h := bound w ids i hi; omega

def evalFactor (right : Bool) (x : I→Nat) (q : Factor (I→Nat) (ZMod p)) :=
  q.linear x + if right then q.b else q.a

omit [DecidableEq I] in
private theorem nonzero_product (right : Bool) (x : I→Nat) (fs : List (Factor (I→Nat) (ZMod p))) :
    product right fs x ≠ 0 ↔ ∀ q∈fs, evalFactor right x q≠0 := by
  induction fs with
  | nil => simp [product]
  | cons q fs ih =>
    simp only [product,mul_ne_zero_iff,ih,List.forall_mem_cons,evalFactor]

theorem blocks_iff (right : Bool) (x : I→Nat) (w : I→Nat) (bad : I → I → List (ZMod p)) (ids : List I) :
    product right (factors w bad ids) x ≠ 0 ↔ ids.Pairwise
      (fun i j => ∀ k < w i+w j, (form (p:=p) i j x +
        (if right then (w j : ZMod p)-k else -((bad i j)[k]?.getD 0)))≠0) := by
  rw [nonzero_product]
  induction ids with
  | nil => simp [factors]
  | cons i ids ih =>
    simp only [factors,List.forall_mem_append,List.pairwise_cons]
    rw [← ih]
    apply and_congr_left
    intro _
    constructor
    · intro h j hj k hk
      apply h ⟨form i j, -((bad i j)[k]?.getD 0), (w j : ZMod p)-(k : ZMod p)⟩
      exact List.mem_flatMap.mpr ⟨j,hj,List.mem_map.mpr ⟨k,List.mem_range.mpr hk,rfl⟩⟩
    · intro h q hq
      obtain ⟨j,hj,hq⟩ := List.mem_flatMap.mp hq
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hq
      exact h j hj k (List.mem_range.mp hk)

private theorem residue_ok (tj ti wj k S wi : Nat) (hb : tj+wj ≤ S) (ha : ti+wi ≤ S)
    (hk : k < wi+wj) (hs : S < p) :
    ((tj : ZMod p) - ti + ((wj : ZMod p) - k) = 0) ↔ tj+wj=ti+k := by
  let z : Int := (tj : Int) - ti + (wj-k)
  have equiv : ((tj : ZMod p) - ti + ((wj : ZMod p)-k)=0) ↔ (z : ZMod p)=0 := by simp [z]
  rw [equiv,ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · intro div
    have small : |z| < (p : Int) := by rw [abs_lt]; dsimp [z]; omega
    have := Int.eq_zero_of_abs_lt_dvd div small
    dsimp [z] at this; omega
  · intro eq
    have ez : z=0 := by dsimp [z]; omega
    simp [ez]

theorem auxiliary_iff (x : I→Nat) (w : I→Nat) (bad : I → I → List (ZMod p)) (ids : List I)
    (hs : total w ids < p) (fit : ∀ i ∈ ids, x i+w i ≤ total w ids) :
    product true (factors w bad ids) x ≠ 0 ↔ (tiles w x ids).Pairwise Tiles.separated := by
  rw [blocks_iff,tiles,List.pairwise_map]
  apply List.Pairwise.iff_of_mem
  intro i j hi hj
  change (∀ k < w i + w j, (form (p:=p) i j x + ((w j : ZMod p)-(k:ZMod p)))≠0) ↔
    x i+w i ≤ x j ∨ x j+w j < x i
  constructor
  · intro all
    by_contra! neither
    let k := x j+w j-x i
    have hk : k < w i+w j := by dsimp [k]; omega
    apply all k hk
    apply (residue_ok _ _ _ _ _ _ (fit j hj) (fit i hi) hk hs).mpr
    dsimp [k]; omega
  · intro sep k hk hz
    have eq := (residue_ok _ _ _ _ _ _ (fit j hj) (fit i hi) hk hs).mp hz
    omega

end ShufflePrime.Packing

namespace ShufflePrime.Packing
open Difference Layout
variable {I : Type*} [DecidableEq I] {p : Nat} [Fact p.Prime]

theorem exists_eval (ids : List I) (nd : ids.Nodup) (full : ∀ i, i ∈ ids)
    (w : I→Nat) (pos : ∀ i, 0 < w i) (hs : total w ids < p) (bad : I→I→List (ZMod p)) :
    ∃ t : I→Nat, product false (factors w bad ids) t ≠ 0 := by
  classical
  let S := total w ids
  let d := fun i => S-w i
  let u := before w ids
  let F := factors w bad ids
  have hfit (i : I) : u i+w i ≤ S := bound w ids i (full i)
  have hu (i : I) : u i ≤ d i := by have := hfit i; dsimp [d]; omega
  have hb (i : I) : d i < p := (Nat.sub_le _ _).trans_lt hs
  have unique (t : I→Nat) (small : ∀ i, t i ≤ d i) : product true F t≠0 ↔ t=u := by
    have fits (i : I) (_ : i∈ids) : t i+w i ≤ total w ids := by
      have h := small i; have := hfit i; change t i ≤ total w ids-w i at h
      change u i+w i ≤ total w ids at this; omega
    rw [show F=factors w bad ids by rfl,auxiliary_iff t w bad ids hs fits,
      numbered w t ids nd (fun i _ => pos i) fits]
    exact ⟨fun h => funext (fun i => h i (full i)), by rintro rfl; intro i _; rfl⟩
  have anchor := (unique u hu).mpr rfl
  by_contra! allzero
  have grade : vanishes (ids.map d).sum (fun x => product false F x-product true F x) := by
    rw [show (ids.map d).sum=F.length from (number_of_factors w bad ids).symm]
    exact transfer F
  have out := box_nonzero ids nd full d u hu hb
    (fun x => product false F x-product true F x) (-product true F u) (by
      intro t small
      rw [show product false F t=0 from allzero t,zero_sub]
      by_cases e : t=u
      · simp [e]
      · have off : product true F t=0 := by
          by_contra hn; exact e ((unique t small).mp hn)
        simp [e,off]) grade
  exact anchor (neg_eq_zero.mp out)

end ShufflePrime.Packing

namespace ShufflePrime.Packing
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

/-- Unrestricted offsets with positive weights and arbitrary forbidden differences. -/
private theorem free_pos (w : I→ℕ) (pos : ∀i,0 < w i) (room : (∑i,w i) < p)
    (D : I→I→Finset (ZMod p)) (cost : ∀i j,i≠j → (D i j).card ≤ w i+w j)
    (rev : ∀i j x,x∈D i j → -x∈D j i) :
    ∃t : I→ZMod p, ∀i j,i≠j → t j-t i∉D i j := by
  classical
  let ids := (univ : Finset I).toList
  let bad (i j : I) := (D i j).toList
  have nd : ids.Nodup := nodup_toList _
  have full (i : I) : i∈ids := by simp [ids]
  have total : Layout.total w ids = ∑i,w i := by
    rw [Layout.total,←List.sum_toFinset _ nd]; simp [ids]
  obtain ⟨x,hx⟩ := exists_eval ids nd full w pos (total ▸ room) bad
  let t (i : I) : ZMod p := x i
  let clean (i j : I) := t j-t i∉D i j
  have pairs : ids.Pairwise clean := by
    apply List.Pairwise.imp₂ _ ((blocks_iff false x w bad ids).mp hx) nd
    intro i j all ne hit
    obtain ⟨k,hk,e⟩ := List.mem_iff_getElem.mp (show t j-t i∈bad i j from mem_toList.mpr hit)
    have cap : (bad i j).length ≤ w i+w j := by simpa [bad] using cost i j ne
    have avoid := all k (hk.trans_le cap)
    simp only [Bool.false_eq_true,if_false,List.getElem?_eq_getElem hk,Option.getD_some] at avoid
    apply avoid
    change (t j-t i) + -(bad i j)[k] = 0
    rw [e,add_neg_cancel]
  refine ⟨t,?_⟩
  let _ : Std.Symm clean := ⟨fun i j ok clash=>ok (by simpa using rev j i _ clash)⟩
  exact fun i j ne=>pairs.forall (full i) (full j) ne

/-- Zero-weight vertices do not constrain each other. Each excludes at most
the total positive weight when it is added after the positive vertices. -/
private theorem free (w : I→ℕ) (room : (∑i,w i) < p)
    (D : I→I→Finset (ZMod p)) (cost : ∀i j,i≠j → (D i j).card ≤ w i+w j)
    (rev : ∀i j x,x∈D i j → -x∈D j i) :
    ∃t : I→ZMod p, ∀i j,i≠j → t j-t i∉D i j := by
  classical
  let P := {i : I // 0 < w i}
  have mass : (∑j:P,w j.val)≤∑i,w i := by
    have eq := Fintype.sum_subtype_add_sum_subtype (fun i : I=>0 < w i) w
    dsimp only [P]
    rw [←eq]
    exact Nat.le_add_right _ _
  obtain ⟨t,ok⟩ := free_pos (fun j:P=>w j.val) (fun j=>j.property) (mass.trans_lt room)
    (fun a b:P=>D a.val b.val) (fun i j ne=>cost _ _ (fun eq=>ne (Subtype.ext eq)))
    (fun i j=>rev i.val j.val)
  let ban (i : I) := (univ : Finset P).biUnion (fun j=>(D j.val i).image (fun d=>t j+d))
  have fresh (i : I) (z:w i=0) : ∃x : ZMod p,x∉ban i := by
    have cnt : (ban i).card ≤ ∑j:P,w j.val := by
      refine (card_biUnion_le).trans (sum_le_sum (fun j _=>?_))
      have ne : j.val≠i := fun eq=>by have := j.property; rw [eq,z] at this; omega
      exact card_image_le.trans (by simpa [z] using cost _ _ ne)
    obtain ⟨x,_,no⟩ := exists_mem_notMem_of_card_lt_card
      (show (ban i).card < (univ : Finset (ZMod p)).card by simpa only [card_univ,ZMod.card] using cnt.trans_lt (mass.trans_lt room))
    exact ⟨x,no⟩
  let u (i : I) : ZMod p := if hp:0 < w i then t ⟨i,hp⟩ else (fresh i (by omega)).choose
  have atP (i : I) (hp : 0 < w i) : u i=t ⟨i,hp⟩ := by simp [u,hp]
  have atZ (i : I) (hp : ¬0 < w i) : u i∉ban i := by
    simpa [u,hp] using (fresh i (by omega)).choose_spec
  have cross (i j : I) (hi : 0 < w i) (hj : ¬0 < w j) : u j-u i∉D i j := by
    intro hit
    apply atZ j hj
    apply mem_biUnion.mpr
    refine ⟨⟨i,hi⟩,mem_univ _,mem_image.mpr ⟨u j-u i,hit,?_⟩⟩
    rw [←atP i hi]; abel
  refine ⟨u,fun i j ne=>?_⟩
  by_cases hi : 0 < w i <;> by_cases hj : 0 < w j
  · rw [atP i hi,atP j hj]
    exact ok _ _ (fun eq=>ne (congrArg Subtype.val eq))
  · exact cross i j hi hj
  · exact fun hit=>cross j i hj hi (by simpa using rev i j _ hit)
  · have lim := cost i j ne
    have zero : D i j=∅ := card_eq_zero.mp (by omega)
    simp [zero]

/-- A forbidden set for an individual offset is a difference constraint with
one extra vertex. Give that vertex all spare weight and then place it at zero. -/
private theorem lists_symm (w : I→ℕ) (B : I→Finset (ZMod p))
    (D : I→I→Finset (ZMod p)) (room : (∑i,w i) < p)
    (one : ∀i,(B i).card+((∑j,w j)-w i) < p)
    (two : ∀i j,i≠j→(D i j).card ≤ w i+w j)
    (rev : ∀i j x,x∈D i j → -x∈D j i) :
    ∃t : I→ZMod p,(∀i,t i∉B i) ∧ ∀i j,i≠j → t j-t i∉D i j := by
  classical
  let m := p-1-(∑i,w i)
  let W : Option I→ℕ := fun i => i.elim m w
  let F : Option I→Option I→Finset (ZMod p)
    | none, none => ∅
    | none, some i => B i
    | some i, none => (B i).image Neg.neg
    | some i, some j => D i j
  have budget : (∑i,W i) < p := by
    rw [Fintype.sum_option]
    change m+(∑i,w i) < p
    dsimp [m]; omega
  have unary (i : I) : (B i).card ≤ m+w i := by
    have hi : w i≤∑j,w j := single_le_sum (f:=w) (fun _ _=>Nat.zero_le _) (mem_univ i)
    have := one i; dsimp [m]; omega
  have cap (i j : Option I) (ne:i≠j) : (F i j).card ≤ W i+W j := by
    cases i with
    | none =>
      cases j with
      | none => exact (ne rfl).elim
      | some j => exact unary j
    | some i =>
      cases j with
      | none =>
        change ((B i).image Neg.neg).card ≤ w i+m
        exact card_image_le.trans (by simpa only [Nat.add_comm] using unary i)
      | some j => exact two i j (fun eq=>ne (congrArg some eq))
  have swap (i j : Option I) (x : ZMod p) (hx:x∈F i j) : -x∈F j i := by
    cases i with
    | none =>
      cases j with
      | none => exact (notMem_empty _ hx).elim
      | some j => exact mem_image_of_mem _ hx
    | some i =>
      cases j with
      | none =>
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
        simpa [F] using hy
      | some j => exact rev i j _ hx
  obtain ⟨t,ok⟩ := free W budget F cap swap
  refine ⟨fun i=>t (some i)-t none,fun i=>ok none (some i) (by simp),fun i j ne=>?_⟩
  simpa only [sub_sub_sub_cancel_right] using ok (some i) (some j) (fun eq=>ne (Option.some.inj eq))

/-- Prime packing with arbitrary allowed lists and pairwise forbidden differences.
Only the listed orientation i < j is constrained. Zero weights and empty families are allowed. -/
theorem forbidden_lists [LinearOrder I] (w : I→ℕ) (L : I→Finset (ZMod p))
    (D : I→I→Finset (ZMod p)) (room : (∑i,w i) < p)
    (lists : ∀i,(∑j,w j)-w i<(L i).card)
    (pairs : ∀i j,i < j→(D i j).card ≤ w i+w j) :
    ∃t : I→ZMod p,(∀i,t i∈L i) ∧ ∀i j,i < j → t j-t i∉D i j := by
  classical
  let F (i j : I) := if i < j then D i j else if j < i then (D j i).image Neg.neg else ∅
  have bound (i j : I) (ne:i≠j) : (F i j).card ≤ w i+w j := by
    rcases lt_or_gt_of_ne ne with lt|gt
    · simpa [F,lt] using pairs i j lt
    · simp only [F,if_neg gt.not_gt,if_pos gt]
      exact card_image_le.trans (by simpa only [Nat.add_comm] using pairs j i gt)
  have rev (i j : I) (x : ZMod p) (hx : x∈F i j) : -x∈F j i := by
    rcases lt_trichotomy i j with lt|rfl|gt
    · simp only [F,if_pos lt,if_neg lt.not_gt] at hx ⊢
      exact mem_image_of_mem _ hx
    · simp [F] at hx
    · simp only [F,if_pos gt,if_neg gt.not_gt] at hx ⊢
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      simpa using hy
  have one (i : I) : ((L i)ᶜ).card+((∑j,w j)-w i) < p := by
    rw [card_compl,ZMod.card]
    have h := lists i
    have cap := card_le_univ (L i)
    rw [ZMod.card] at cap
    omega
  obtain ⟨t,allowed,pair⟩ := lists_symm w (fun i=>(L i)ᶜ) F room one bound rev
  exact ⟨t,fun i=>by simpa using allowed i,fun i j lt=>by simpa [F,lt] using pair i j lt.ne⟩
end ShufflePrime.Packing

namespace ToroidalSide46
open Finset ToroidalThreeHorizontal
abbrev K := Fin 46
abbrev J := Fin 2
abbrev F := ZMod 23
private instance : Fact (Nat.Prime 23) := ⟨by decide⟩

def parity (x : K) : J := ⟨x.val%2,Nat.mod_lt _ (by decide)⟩
def field (x : K) : F := x.val

/-- The multiples 23 and 24 change only the selected coordinate. -/
def move (o : J) (t : F) : K := ⟨(23*o.val+24*t.val)%46,Nat.mod_lt _ (by decide)⟩
def layer (A : Finset K) (r : J) := A.filter (fun x=>parity x=r)

private theorem add_coords : ∀x y : K,parity (x+y)=parity x+parity y ∧ field (x+y)=field x+field y := by decide +kernel
private theorem move_coords : ∀o t,parity (move o t)=o ∧ field (move o t)=t := by decide +kernel
private theorem zero_sub_two : ∀o:J,0-o=o := by decide

theorem layer_shift (A : Finset K) (h : K) (r : J) :
    layer (shift A h) r = shift (layer A (r-parity h)) h := by
  ext z
  constructor
  · intro hz
    obtain ⟨hz,pr⟩ := mem_filter.mp hz
    obtain ⟨x,hx,e⟩ := mem_map.mp hz
    change x+h=z at e
    refine mem_map.mpr ⟨x,mem_filter.mpr ⟨hx,?_⟩,e⟩
    apply eq_sub_iff_add_eq.mpr
    exact (add_coords x h).1.symm.trans (e ▸ pr)
  · intro hz
    obtain ⟨x,hx,e⟩ := mem_map.mp hz
    apply mem_filter.mpr
    refine ⟨mem_map.mpr ⟨x,(mem_filter.mp hx).1,e⟩,?_⟩
    change x+h=z at e
    rw [←e,(add_coords x h).1,(mem_filter.mp hx).2,sub_add_cancel]

theorem layer_total (A : Finset K) : (layer A 0).card+(layer A 1).card=A.card := by
  have eq : (∑r:J,(layer A r).card)=A.card := by
    simpa [layer] using (sum_card_fiberwise_eq_card_filter (s:=A) (t:=(univ:Finset J)) (g:=parity))
  simpa only [Fin.sum_univ_two] using eq

/-- The cardinality of either layer after adding disjoint translated rows. -/
theorem layer_grow {I : Type*} [DecidableEq I] (old : Finset K) (s : Finset I)
    (A : I→Finset K) (away : ∀i∈s, Disjoint old (A i))
    (apart : ∀i∈s,∀j∈s,i≠j → Disjoint (A i) (A j)) (r : J) :
    (layer (old ∪ s.biUnion A) r).card=(layer old r).card+∑i∈s,(layer (A i) r).card := by
  classical
  have eq : layer (old ∪ s.biUnion A) r = layer old r ∪ s.biUnion (fun i=>layer (A i) r) := by
    ext x
    simp only [layer,mem_filter,mem_union,mem_biUnion]
    constructor
    · rintro ⟨hx,pr⟩
      rcases hx with prev|⟨i,hi,here⟩
      · exact Or.inl ⟨prev,pr⟩
      · exact Or.inr ⟨i,hi,here,pr⟩
    · rintro (⟨prev,pr⟩|⟨i,hi,here,pr⟩)
      · exact ⟨Or.inl prev,pr⟩
      · exact ⟨Or.inr ⟨i,hi,here⟩,pr⟩
  have one : Disjoint (layer old r) (s.biUnion (fun i=>layer (A i) r)) := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (away i hi) (mem_filter.mp hx).1 (mem_filter.mp h).1
  have two : (s : Set I).PairwiseDisjoint (fun i=>layer (A i) r) :=
    fun i hi j hj ne => (apart i hi j hj ne).mono (filter_subset _ _) (filter_subset _ _)
  rw [eq,card_union_of_disjoint one,card_biUnion two]

private def bad (A B : J→Finset F) : Finset F :=
  ((A 0 ×ˢ B 0).image (fun z=>z.1-z.2)) ∪ ((A 1 ×ˢ B 1).image (fun z=>z.1-z.2))

private theorem cost (A B : J→Finset F) :
    (bad A B).card≤(A 0).card*(B 0).card+(A 1).card*(B 1).card :=
  (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans_eq (card_product ..))
    (card_image_le.trans_eq (card_product ..)))

private theorem clash {A B : J→Finset F} (r : J) {a b : F} (ha:a∈A r) (hb:b∈B r) :
    a-b∈bad A B := by
  have hit := mem_image_of_mem (fun z : F×F=>z.1-z.2) (show (a,b)∈A r ×ˢ B r from mem_product.mpr ⟨ha,hb⟩)
  fin_cases r
  · exact mem_union_left _ hit
  · exact mem_union_right _ hit

/-- A batch with one ordered pair of layer sizes. Orientations are selected
row by row, and all field shifts avoid the occupied set and the other rows. -/
theorem batch {I : Type*} [LinearOrder I] (R : I→Finset K) (ids : Finset I)
    (orient : I→J) (occupied : Finset K) (u v w : ℕ)
    (shape0 : ∀i∈ids,(layer (R i) (orient i)).card=u)
    (shape1 : ∀i∈ids,(layer (R i) (1-orient i)).card=v)
    (factor : ids.card ≤ 1 ∨ u*u+v*v ≤ 2*w) (room : ids.card*w<23)
    (available : u*(layer occupied 0).card+v*(layer occupied 1).card+(ids.card-1)*w<23) :
    ∃h:I→K,(∀i∈ids,Disjoint occupied (shift (R i) (h i))) ∧
      (∀i∈ids,∀j∈ids,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))) ∧
      (∀i∈ids,(layer (shift (R i) (h i)) 0).card=u ∧ (layer (shift (R i) (h i)) 1).card=v) := by
  classical
  let A (i : ids) (r : J) := (layer (R i.val) (r-orient i.val)).image field
  let H (r : J) := (layer occupied r).image field
  have a0 (i : ids) : (A i 0).card ≤ u := by
    apply card_image_le.trans
    rw [zero_sub_two,shape0 _ i.property]
  have a1 (i : ids) : (A i 1).card ≤ v := card_image_le.trans_eq (shape1 _ i.property)
  let L (i : ids) := (bad H (A i))ᶜ
  have count (i : ids) : (bad H (A i)).card ≤ u*(layer occupied 0).card+v*(layer occupied 1).card := by
    rw [Nat.mul_comm u,Nat.mul_comm v]
    exact (cost ..).trans (Nat.add_le_add (Nat.mul_le_mul card_image_le (a0 i)) (Nat.mul_le_mul card_image_le (a1 i)))
  have total : (∑ _i:ids,w)=ids.card*w := by simp
  have forList (i : ids) : (∑_j:ids,w)-w<(L i).card := by
    rw [total,show (L i).card=23-(bad H (A i)).card by simp [L,card_compl,ZMod.card]]
    rw [Nat.sub_mul,Nat.one_mul] at available
    have := count i
    omega
  have pair (i j : ids) (lt : i < j) : (bad (A i) (A j)).card ≤ w+w := by
    have big : u*u+v*v ≤ 2*w := factor.resolve_left (by
      intro small
      have neq : i.val≠j.val := fun e=>lt.ne (Subtype.ext e)
      have bound := card_le_card (show {i.val,j.val}⊆ids from insert_subset i.property (singleton_subset_iff.mpr j.property))
      rw [card_pair neq] at bound
      omega)
    have bound := (cost (A i) (A j)).trans (Nat.add_le_add (Nat.mul_le_mul (a0 i) (a0 j)) (Nat.mul_le_mul (a1 i) (a1 j)))
    omega
  obtain ⟨t,allowed,sep⟩ := ShufflePrime.Packing.forbidden_lists (p:=23) (fun _i:ids=>w) L
    (fun i j=>bad (A i) (A j)) (total ▸ room) forList pair
  let h (i : I) := if hi:i∈ids then move (orient i) (t ⟨i,hi⟩) else 0
  have atH (i : ids) : h i.val=move (orient i.val) (t i) := by simp [h,i.property]
  have seen (i : ids) (z : K) (hz:z∈shift (R i.val) (h i.val)) :
      field z-t i∈A i (parity z) := by
    obtain ⟨x,hx,e⟩ := mem_map.mp hz
    change x+h i.val=z at e
    rw [←e,atH]
    obtain ⟨pr,fp⟩ := add_coords x (move (orient i.val) (t i))
    obtain ⟨po,ft⟩ := move_coords (orient i.val) (t i)
    rw [pr,fp,po,ft,add_sub_cancel_right]
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hx,(add_sub_cancel_right _ _).symm⟩)
  have apart (i j : ids) (lt : i < j) : Disjoint (shift (R i.val) (h i.val)) (shift (R j.val) (h j.val)) := by
    refine disjoint_left.mpr (fun z hi hj=>?_ )
    have hit := clash (parity z) (seen i z hi) (seen j z hj)
    apply sep i j lt
    convert hit using 1; abel
  refine ⟨h,?_,?_,?_⟩
  · intro i hi
    let a:ids:=⟨i,hi⟩
    apply disjoint_left.mpr
    intro z prev hz
    have hit := clash (A:=H) (parity z) (mem_image_of_mem field (mem_filter.mpr ⟨prev,rfl⟩)) (seen a z hz)
    apply mem_compl.mp (allowed a)
    convert hit using 1; abel
  · intro i hi j hj ne
    let a:ids:=⟨i,hi⟩
    let b:ids:=⟨j,hj⟩
    rcases lt_or_gt_of_ne (show a≠b from fun e=>ne (congrArg Subtype.val e)) with lt|gt
    · exact apart a b lt
    · exact (apart b a gt).symm
  · intro i hi
    have ph : parity (h i)=orient i := by rw [atH ⟨i,hi⟩]; exact (move_coords ..).1
    rw [layer_shift,layer_shift,ph,zero_sub_two]
    exact ⟨(card_map _).trans (shape0 i hi),(card_map _).trans (shape1 i hi)⟩

end ToroidalSide46

namespace ToroidalSide46
abbrev Move := ℕ×ℕ×ℕ

def rowType {I : Type*} (R : I→Finset K) (i : I) : ℕ×ℕ :=
  let a := (layer (R i) 0).card
  let b := (layer (R i) 1).card
  (min a b,max a b)

def weight (u v k : ℕ) := if k ≤ 1 then 0 else (u*u+v*v+1)/2

def inventory (moves : List Move) : List (ℕ×ℕ) :=
  moves.flatMap fun (u,v,k) => List.replicate k (min u v,max u v)

def runSchedule (e0 e1 : ℕ) : List Move→Bool
  | [] => true
  | (u,v,k)::rest =>
    let w := weight u v k
    decide (0 < k ∧ k*w<23 ∧ u*e0+v*e1+(k-1)*w<23) &&
      runSchedule (e0+k*u) (e1+k*v) rest

theorem rowType_sum {I : Type*} (R : I→Finset K) (i : I) :
    (rowType R i).1+(rowType R i).2=(R i).card := by
  simpa only [rowType,min_add_max] using layer_total (R i)
end ToroidalSide46

namespace ToroidalSide46
open Finset ToroidalThreeHorizontal

private theorem orientation (R : K→Finset K) (i : K) (u v : ℕ)
    (shape : rowType R i=(min u v,max u v)) :
    ∃o : J, (layer (R i) o).card=u ∧ (layer (R i) (1-o)).card=v := by
  have lo := congrArg Prod.fst shape
  have hi := congrArg Prod.snd shape
  change min (layer (R i) 0).card (layer (R i) 1).card = min u v at lo
  change max (layer (R i) 0).card (layer (R i) 1).card = max u v at hi
  by_cases same : (layer (R i) 0).card=u
  · refine ⟨0,same,?_⟩
    rw [sub_zero]
    omega
  · refine ⟨1,?_,?_⟩
    · omega
    · rw [sub_self]
      omega

private def clears (R : K→Finset K) (ids : Finset K) (old : Finset K) :=
  ∃h : K→K, (∀i∈ids,Disjoint old (shift (R i) (h i))) ∧
    ∀i∈ids,∀j∈ids,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j))

private theorem glue (R : K→Finset K) (s t old : Finset K) (h : K→K)
    (sep : Disjoint s t)
    (away : ∀i∈s,Disjoint old (shift (R i) (h i)))
    (apart : ∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j)))
    (later : clears R t (old ∪ s.biUnion (fun i=>shift (R i) (h i)))) :
    clears R (s∪t) old := by
  classical
  obtain ⟨g,avoid,next⟩ := later
  let combined := fun i=>if i∈s then h i else g i
  have first (i) (hi:i∈s) : combined i=h i := if_pos hi
  have second (i) (hi:i∈t) : combined i=g i :=
    if_neg (fun hs=>disjoint_left.mp sep hs hi)
  have cross (i) (hi:i∈s) (j) (hj:j∈t) :
      Disjoint (shift (R i) (h i)) (shift (R j) (g j)) := by
    apply (avoid j hj).mono_left
    intro x hx
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,hx⟩)
  refine ⟨combined,?_,?_⟩
  · intro i hi
    rcases mem_union.mp hi with hs|ht
    · rw [first i hs]
      exact away i hs
    · rw [second i ht]
      exact (avoid i ht).mono_left subset_union_left
  · intro i hi j hj ne
    rcases mem_union.mp hi with a|a <;> rcases mem_union.mp hj with b|b
    · rw [first i a,first j b]
      exact apart i a j b ne
    · rw [first i a,second j b]
      exact cross i a j b
    · rw [second i a,first j b]
      exact (cross j b i a).symm
    · rw [second i a,second j b]
      exact next i a j b ne

private theorem execute_from (R : K→Finset K) (moves : List Move) (ids : List K) (old : Finset K)
    (nd : ids.Nodup) (shape : ids.map (rowType R)=inventory moves)
    (ok : runSchedule (layer old 0).card (layer old 1).card moves=true) :
    clears R ids.toFinset old := by
  classical
  induction moves generalizing ids old with
  | nil =>
    have e : ids=[] := List.map_eq_nil_iff.mp shape
    subst ids
    exact ⟨fun _=>0,by simp,by simp⟩
  | cons m moves ih =>
    obtain ⟨u,v,k⟩ := m
    change ids.map (rowType R)=List.replicate k (min u v,max u v) ++ inventory moves at shape
    obtain ⟨pre,rest,rfl,ps,rs⟩ := List.map_eq_append_iff.mp shape
    obtain ⟨pn,rn,separate⟩ := List.nodup_append.mp nd
    let s := pre.toFinset
    have count : s.card=k := by
      rw [List.toFinset_card_of_nodup pn]
      simpa using congrArg List.length ps
    have asType (i) (hi:i∈s) : rowType R i=(min u v,max u v) := by
      have entry := List.mem_map_of_mem (f:=rowType R) (List.mem_toFinset.mp hi)
      rw [ps] at entry
      exact (List.mem_replicate.mp entry).2
    let o (i : K) := if hi:i∈s then (orientation R i u v (asType i hi)).choose else 0
    have orient (i) (hi:i∈s) :
        (layer (R i) (o i)).card=u ∧ (layer (R i) (1-o i)).card=v := by
      simpa only [o,dif_pos hi] using (orientation R i u v (asType i hi)).choose_spec
    simp only [runSchedule,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨allowed,tailOk⟩ := ok
    obtain ⟨_,room,available⟩ := allowed
    have factor : s.card ≤ 1 ∨ u*u+v*v ≤ 2*weight u v k := by
      rw [count]
      by_cases small : k ≤ 1
      · exact Or.inl small
      · right
        simp only [weight,if_neg small]
        omega
    obtain ⟨h,away,apart,layers⟩ := batch R s o old u v (weight u v k)
      (fun i hi=>(orient i hi).1) (fun i hi=>(orient i hi).2) factor
      (by simpa only [count] using room) (by simpa only [count] using available)
    let newOcc := old ∪ s.biUnion (fun i=>shift (R i) (h i))
    have grow (j : J) (a : ℕ) (eq : ∀i∈s,(layer (shift (R i) (h i)) j).card=a) :
        (layer newOcc j).card=(layer old j).card+k*a := by
      rw [layer_grow old s _ away apart j, sum_congr rfl eq,sum_const,nsmul_eq_mul,count]
      simp
    have g0 := grow 0 u (fun i hi=>(layers i hi).1)
    have g1 := grow 1 v (fun i hi=>(layers i hi).2)
    have later := ih rest newOcc rn rs (by rwa [g0,g1])
    rw [List.toFinset_append]
    exact glue R s rest.toFinset old h
      (disjoint_left.mpr (fun _ hs ht=>separate _ (List.mem_toFinset.mp hs) _ (List.mem_toFinset.mp ht) rfl))
      away apart later

/-- Execute a valid schedule on the actual rows, assigning distinct row labels
to repeated layer counts. -/
theorem execute (R : K→Finset K) (ids : List K) (nd : ids.Nodup) (moves : List Move)
    (matchRows : (inventory moves).Perm (ids.map (rowType R))) (ok : runSchedule 0 0 moves=true) :
    ToroidalLinkedPairs.joint R ids.toFinset := by
  classical
  have lift : Relation.Comp (fun types labels=>types=labels.map (rowType R)) List.Perm
      (inventory moves) ids := by
    rw [List.eq_map_comp_perm]
    exact matchRows
  obtain ⟨order,eq,perm⟩ := lift
  obtain ⟨h,_,apart⟩ := execute_from R moves order ∅ (perm.nodup_iff.mpr nd) eq.symm (by simpa [layer] using ok)
  rw [←List.toFinset_eq_of_perm _ _ perm]
  exact ⟨h,apart⟩

end ToroidalSide46

namespace ToroidalSide46
open ToroidalSide46Horizontal
private abbrev CountPair := ℕ×ℕ

private def norm (xs : List CountPair) :=
  xs.insertionSort (fun a b => a.1 < b.1 ∨ a.1=b.1 ∧ a.2 ≤ b.2)

/-- Insert all unordered splits of the next row size and remove repetitions. -/
private def distributions : List ℕ → List (List CountPair)
  | [] => [[]]
  | k::ks =>
    let tails := distributions ks
    ((List.range (k/2+1)).flatMap fun a => tails.map fun xs => norm ((a,k-a)::xs)).dedup

private theorem covers (rows : List CountPair) (order : ∀q∈rows,q.1 ≤ q.2) :
    ∃s∈distributions (rows.map (fun q=>q.1+q.2)),s.Perm rows := by
  induction rows with
  | nil => exact ⟨[],by simp [distributions],.nil⟩
  | cons x xs ih =>
    obtain ⟨s,hs,perm⟩ := ih (fun q h=>order q (List.mem_cons_of_mem _ h))
    obtain ⟨a,b⟩ := x
    have le : a ≤ b := order (a,b) (by simp)
    refine ⟨norm ((a,b)::s),?_,(List.perm_insertionSort _ _).trans (perm.cons _)⟩
    apply List.mem_dedup.mpr
    apply List.mem_flatMap.mpr
    refine ⟨a,List.mem_range.mpr (by change a<(a+b)/2+1; omega),List.mem_map.mpr ⟨s,hs,?_⟩⟩
    simp

/-- A short key selects a proposed schedule. Each entry is checked against
its complete inventory and both packing inequalities. -/
private def key (xs : List CountPair) := (xs.map (fun q=>(7*q.1+q.2+1)^3)).sum

private def table : List (ℕ×List Move) := [
  (378,[(0,2,11),(2,0,3)]),
  (388,[(0,2,11),(2,0,1),(3,0,1)]),
  (398,[(0,2,10),(3,0,2)]),
  (422,[(0,2,11),(4,0,1)]),
  (448,[(0,3,4),(3,0,3)]),
  (506,[(0,3,4),(4,0,2)]),
  (536,[(0,3,4),(3,0,1),(5,0,1)]),
  (1080,[(0,2,11),(1,1,1),(2,0,2)]),
  (1090,[(0,2,11),(1,1,1),(3,0,1)]),
  (1100,[(0,2,9),(3,0,1),(1,1,1),(3,0,1)]),
  (1124,[(0,2,10),(1,1,1),(4,0,1)]),
  (1324,[(0,2,11),(2,1,1),(2,0,1)]),
  (1334,[(0,2,10),(2,1,1),(3,0,1)]),
  (1384,[(0,3,4),(3,0,1),(2,1,1),(3,0,1)]),
  (1442,[(0,3,3),(4,0,1),(1,2,1),(4,0,1)]),
  (1472,[(0,3,4),(5,0,1),(2,1,1)]),
  (1628,[(0,2,11),(3,1,1)]),
  (1712,[(0,3,4),(3,1,1),(4,0,1)]),
  (1782,[(0,2,10),(1,1,2),(2,0,2)]),
  (1792,[(0,2,10),(1,1,2),(3,0,1)]),
  (1802,[(0,2,8),(3,0,1),(1,1,2),(3,0,1)]),
  (1826,[(0,2,9),(1,1,2),(4,0,1)]),
  (2026,[(0,2,9),(1,1,1),(2,1,1),(2,0,2)]),
  (2036,[(0,2,9),(1,1,1),(2,1,1),(3,0,1)]),
  (2048,[(0,3,4),(4,1,1),(3,0,1)]),
  (2270,[(0,2,9),(2,1,2),(2,0,1)]),
  (2320,[(0,3,4),(3,0,1),(2,1,2)]),
  (2330,[(0,2,9),(1,1,1),(3,1,1),(2,0,1)]),
  (2378,[(0,3,2),(1,2,2),(4,0,2)]),
  (2408,[(0,3,3),(5,0,1),(2,1,2)]),
  (2484,[(0,2,10),(1,1,3),(2,0,1)]),
  (2494,[(0,2,9),(1,1,3),(3,0,1)]),
  (2504,[(0,2,7),(3,0,2),(1,1,3)]),
  (2528,[(0,2,8),(4,0,1),(1,1,3)]),
  (2648,[(0,3,3),(1,2,1),(3,1,1),(4,0,1)]),
  (2728,[(0,2,9),(2,1,1),(1,1,2),(2,0,1)]),
  (2738,[(0,2,8),(1,1,2),(2,1,1),(3,0,1)]),
  (2918,[(0,3,4),(3,1,2)]),
  (2972,[(0,2,8),(1,1,1),(2,1,2),(2,0,1)]),
  (2984,[(0,3,4),(2,1,1),(4,1,1)]),
  (3032,[(0,2,8),(1,1,1),(3,1,1),(1,1,1),(2,0,1)]),
  (3186,[(0,2,9),(1,1,4),(2,0,1)]),
  (3196,[(0,2,8),(3,0,1),(1,1,4)]),
  (3206,[(0,2,6),(3,0,2),(1,1,4)]),
  (3230,[(0,2,7),(4,0,1),(1,1,4)]),
  (3256,[(0,3,4),(2,1,3)]),
  (3314,[(0,3,1),(0,4,2),(1,2,1),(2,1,2)]),
  (3344,[(0,3,2),(5,0,1),(2,1,3)]),
  (3430,[(0,2,8),(1,1,1),(2,1,1),(1,1,2),(2,0,1)]),
  (3440,[(0,2,7),(3,0,1),(2,1,1),(1,1,3)]),
  (3584,[(0,3,2),(4,0,1),(1,3,1),(2,1,2)]),
  (3674,[(0,2,7),(1,1,1),(2,1,2),(1,1,1),(2,0,1)]),
  (3734,[(0,2,8),(3,1,1),(1,1,3)]),
  (3854,[(0,3,3),(1,2,1),(3,1,2)]),
  (3888,[(0,2,9),(1,1,5)]),
  (3898,[(0,2,7),(3,0,1),(1,1,5)]),
  (3908,[(0,2,5),(3,0,2),(1,1,5)]),
  (3920,[(0,3,3),(1,2,2),(4,1,1)]),
  (3932,[(0,2,6),(4,0,1),(1,1,5)]),
  (4132,[(0,2,8),(2,1,1),(1,1,4)]),
  (4142,[(0,2,6),(3,0,1),(1,1,1),(2,1,1),(1,1,3)]),
  (4192,[(0,3,3),(1,2,2),(2,1,2)]),
  (4250,[(0,4,2),(1,2,3),(2,1,1)]),
  (4280,[(0,3,1),(0,5,1),(1,2,3),(2,1,1)]),
  (4376,[(0,2,7),(2,1,2),(1,1,3)]),
  (4436,[(0,2,7),(1,1,1),(3,1,1),(1,1,3)]),
  (4520,[(0,3,1),(0,4,1),(1,2,3),(3,1,1)]),
  (4590,[(0,2,8),(1,1,6)]),
  (4600,[(0,2,6),(3,0,1),(1,1,6)]),
  (4610,[(0,2,4),(3,0,2),(1,1,6)]),
  (4634,[(0,2,5),(4,0,1),(1,1,6)]),
  (4790,[(0,3,2),(1,2,2),(3,1,2)]),
  (4834,[(0,2,7),(1,1,1),(2,1,1),(1,1,4)]),
  (4844,[(0,2,5),(3,0,1),(1,1,2),(2,1,1),(1,1,3)]),
  (4856,[(0,3,2),(1,2,1),(4,1,1),(2,1,2)]),
  (5078,[(0,2,6),(1,1,1),(2,1,2),(1,1,3)]),
  (5128,[(0,3,2),(1,2,4),(2,1,1)]),
  (5138,[(0,2,6),(1,1,2),(3,1,1),(1,1,3)]),
  (5210,[(0,2,5),(2,2,1),(2,0,6)]),
  (5216,[(0,5,1),(1,2,5)]),
  (5292,[(0,2,7),(1,1,7)]),
  (5294,[(0,3,3),(2,2,1),(3,0,1),(4,0,1)]),
  (5302,[(0,2,5),(3,0,1),(1,1,7)]),
  (5312,[(0,2,3),(0,3,1),(3,0,1),(1,1,7)]),
  (5336,[(0,2,4),(4,0,1),(1,1,7)]),
  (5456,[(0,4,1),(1,2,2),(3,1,1),(2,1,2)]),
  (5536,[(0,2,6),(1,1,2),(2,1,1),(1,1,4)]),
  (5546,[(0,2,4),(3,0,1),(1,1,2),(2,1,1),(1,1,4)]),
  (5726,[(0,3,1),(1,2,1),(1,3,2),(2,1,2)]),
  (5780,[(0,2,5),(1,1,2),(2,1,2),(1,1,3)]),
  (5792,[(0,3,1),(1,2,1),(1,4,1),(1,2,1),(2,1,2)]),
  (5840,[(0,2,5),(1,1,3),(3,1,1),(1,1,3)]),
  (5912,[(0,2,5),(2,2,1),(2,0,4),(1,1,1),(2,0,1)]),
  (5994,[(0,2,6),(1,1,8)]),
  (6004,[(0,2,4),(3,0,1),(1,1,8)]),
  (6014,[(0,2,2),(0,3,2),(1,1,8)]),
  (6038,[(0,2,3),(4,0,1),(1,1,8)]),
  (6064,[(0,3,1),(1,2,6)]),
  (6152,[(0,3,3),(3,2,1),(3,0,2)]),
  (6230,[(0,3,3),(2,2,1),(2,1,1),(4,0,1)]),
  (6238,[(0,2,5),(1,1,3),(2,1,1),(1,1,4)]),
  (6248,[(0,2,3),(0,3,1),(1,1,4),(2,1,1),(1,1,3)]),
  (6482,[(0,2,4),(1,1,3),(2,1,2),(1,1,3)]),
  (6500,[(0,3,3),(2,2,1),(3,1,1),(3,0,1)]),
  (6542,[(0,2,4),(1,1,3),(3,1,1),(1,1,4)]),
  (6614,[(0,2,5),(2,2,1),(2,0,3),(1,1,2),(2,0,1)]),
  (6662,[(1,2,2),(1,3,2),(2,1,2)]),
  (6696,[(0,2,5),(1,1,9)]),
  (6706,[(0,2,3),(0,3,1),(1,1,9)]),
  (6716,[(0,2,1),(0,3,2),(1,1,9)]),
  (6728,[(1,2,2),(1,4,1),(1,2,2),(2,1,1)]),
  (6740,[(0,2,2),(0,4,1),(1,1,9)]),
  (6940,[(0,2,4),(1,1,4),(2,1,1),(1,1,4)]),
  (6950,[(0,2,2),(0,3,1),(1,1,5),(2,1,1),(1,1,3)]),
  (7000,[(1,2,7)]),
  (7088,[(0,3,3),(3,2,1),(2,1,1),(3,0,1)]),
  (7166,[(0,3,2),(1,2,1),(2,2,1),(2,1,1),(4,0,1)]),
  (7184,[(0,2,3),(1,1,4),(2,1,2),(1,1,3)]),
  (7244,[(0,2,3),(1,1,4),(3,1,1),(1,1,4)]),
  (7316,[(0,2,5),(2,2,1),(2,0,3),(1,1,3)]),
  (7398,[(0,2,4),(1,1,10)]),
  (7408,[(0,2,2),(0,3,1),(1,1,10)]),
  (7418,[(0,3,2),(1,1,10)]),
  (7436,[(0,3,3),(2,2,1),(3,1,1),(2,1,1)]),
  (7442,[(0,2,1),(0,4,1),(1,1,10)]),
  (7642,[(0,2,3),(1,1,5),(2,1,1),(1,1,4)]),
  (7652,[(0,2,1),(0,3,1),(1,1,5),(2,1,1),(1,1,4)]),
  (7886,[(0,2,2),(1,1,5),(2,1,2),(1,1,3)]),
  (7946,[(0,2,2),(1,1,4),(3,1,1),(1,1,5)]),
  (8018,[(0,2,5),(2,2,1),(2,0,2),(1,1,4)]),
  (8024,[(0,3,3),(3,2,1),(2,1,2)]),
  (8100,[(0,2,3),(1,1,11)]),
  (8102,[(0,3,1),(0,4,1),(1,2,1),(2,2,1),(2,1,2)]),
  (8110,[(0,2,1),(0,3,1),(1,1,11)]),
  (8144,[(0,4,1),(1,1,11)]),
  (8344,[(0,2,2),(1,1,6),(2,1,1),(1,1,4)]),
  (8354,[(0,3,1),(1,1,6),(2,1,1),(1,1,4)]),
  (8372,[(0,3,2),(1,3,1),(2,2,1),(2,1,2)]),
  (8588,[(0,2,1),(1,1,5),(1,2,2),(1,1,4)]),
  (8648,[(0,2,1),(1,1,5),(3,1,1),(1,1,5)]),
  (8720,[(0,2,5),(2,2,1),(2,0,1),(1,1,5)]),
  (8802,[(0,2,2),(1,1,12)]),
  (8812,[(0,3,1),(1,1,12)]),
  (8960,[(0,3,2),(1,2,1),(3,2,1),(2,1,2)]),
  (9038,[(0,4,1),(1,2,2),(2,2,1),(2,1,2)]),
  (9046,[(0,2,1),(1,1,6),(1,2,1),(1,1,5)]),
  (9290,[(1,1,6),(1,2,2),(1,1,4)]),
  (9308,[(0,3,1),(1,2,1),(1,3,1),(2,2,1),(2,1,2)]),
  (9350,[(1,1,5),(1,3,1),(1,1,6)]),
  (9422,[(0,2,5),(2,2,1),(1,1,6)]),
  (9504,[(0,2,1),(1,1,13)]),
  (9748,[(1,1,7),(1,2,1),(1,1,5)]),
  (9896,[(0,3,1),(1,2,2),(3,2,1),(2,1,2)]),
  (10082,[(0,3,3),(2,2,2),(3,0,1)]),
  (10124,[(0,2,4),(1,1,1),(2,2,1),(1,1,6)]),
  (10206,[(1,1,14)]),
  (10244,[(1,2,2),(1,3,1),(2,2,1),(2,1,2)]),
  (10826,[(0,2,3),(1,1,2),(2,2,1),(1,1,6)]),
  (10832,[(1,2,2),(2,3,1),(1,2,1),(2,1,2)]),
  (11018,[(0,3,3),(2,2,2),(2,1,1)]),
  (11528,[(0,2,2),(1,1,3),(2,2,1),(1,1,6)]),
  (11954,[(0,3,2),(1,2,1),(2,2,2),(2,1,1)]),
  (12230,[(0,2,1),(1,1,4),(2,2,1),(1,1,6)]),
  (12890,[(0,3,1),(1,2,1),(2,2,2),(2,1,2)]),
  (12932,[(1,1,5),(2,2,1),(1,1,6)]),
  (13826,[(1,2,1),(2,2,2),(2,1,3)])]

private def witness (xs : List CountPair) := (table.lookup (key xs)).getD []

private def check (xs : List CountPair) :=
  let moves := witness xs
  decide (norm (inventory moves)=xs) && runSchedule 0 0 moves

private def audit (sizes : List ℕ) := (distributions sizes).all check

set_option maxRecDepth 30000 in
/-- The seven profiles have 166 distinct collections of unordered layer counts. -/
private theorem distribution_counts :
    layerShapes.map (fun s => (distributions s).length)=[15,26,36,33,8,18,30] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem verified : layerShapes.all audit=true := by decide +kernel

/-- All unordered parity splits of the seven inventories admit a schedule. -/
theorem choose_schedule (rows : List (ℕ×ℕ)) (order : ∀q∈rows,q.1 ≤ q.2)
    (sizes : rows.map (fun q=>q.1+q.2)∈layerShapes) :
    ∃ moves : List Move,(inventory moves).Perm rows ∧ runSchedule 0 0 moves=true := by
  obtain ⟨s,hs,perm⟩ := covers rows order
  have tested := List.all_eq_true.mp (List.all_eq_true.mp verified _ sizes) s hs
  obtain ⟨same,ok⟩ := Bool.and_eq_true_iff.mp tested
  have eq := of_decide_eq_true same
  refine ⟨witness s,?_,ok⟩
  rw [←eq] at perm
  exact (List.perm_insertionSort _ _).symm.trans perm

end ToroidalSide46

namespace ToroidalSide46Horizontal
open ToroidalSide46

/-- All seven row-size profiles needed at fourteen vacancies admit horizontal
placements, for every distribution between the two parity classes. -/
theorem all_layers : LayerPlacement := by
  intro R ids nd sizes
  let rows := ids.map (rowType R)
  have order (q) (hq:q∈rows) : q.1 ≤ q.2 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    exact le_trans (min_le_left _ _) (le_max_left _ _)
  have sums : rows.map (fun q=>q.1+q.2)=ids.map (fun i=>(R i).card) := by
    simp only [rows,List.map_map,Function.comp_def,rowType_sum]
  obtain ⟨moves,inv,ok⟩ := choose_schedule rows order (sums.symm ▸ sizes)
  exact execute R ids nd moves inv ok

end ToroidalSide46Horizontal

/-- Rotating each column and then each row sends any 46 marked squares to distinct columns. -/
theorem ToroidalSide46.transversal_46 : OMA.S_mo_271115.hasColumnTransversal 46 := by
  apply OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1.restore_from_core
  exact ToroidalSide46.core ToroidalSide46Horizontal.all_layers

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1.H4 :=
  ToroidalSide46.transversal_46
