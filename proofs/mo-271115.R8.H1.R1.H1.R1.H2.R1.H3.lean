import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H2_R1

/-! The side-40 board from the six-row placement.
Credit: @Katsurado
-/

namespace ToroidalR8FiniteBand
namespace ToroidalSide50Restore
open Finset OMA.S_mo_271115
theorem restoreSingletonCols (n : ℕ) [NeZero n]
    (S : Finset (Cell n)) (size : S.card ≤ Fintype.card (Fin n)) (core : Finset (Cell n))
    (base : ∃ v h : Shifts n, ∀ p ∈ core, ∀ q ∈ core,
      (shiftRows h (shiftColumns v p)).2 = (shiftRows h (shiftColumns v q)).2 → p=q)
    (sub : core ⊆ S) (small : ∀ p ∈ S, p ∉ core → ¬ ∃ q ∈ S, q.2 = p.2 ∧ q ≠ p) :
    ∃ v h : Shifts n, ∀ p ∈ S, ∀ q ∈ S,
      (shiftRows h (shiftColumns v p)).2 = (shiftRows h (shiftColumns v q)).2 → p=q := by
  classical
  let row := fun (v : Shifts n) (p : Cell n) => p.1 + v p.2
  let finalCol := fun (v h : Shifts n) (p : Cell n) => p.2 + h (row v p)
  let Packs := fun (S : Finset (Cell n)) => ∃ v h : Shifts n,
    ∀ p ∈ S, ∀ q ∈ S, finalCol v h p = finalCol v h q → p = q
  let HasMate := fun (S : Finset (Cell n)) (p : Cell n) => ∃ q ∈ S, q.2 = p.2 ∧ q ≠ p
  have unused {I : Type} (S : Finset I) (f : I → Fin n) (small : S.card < Fintype.card (Fin n)) :
      ∃ x : Fin n, ∀ p ∈ S, f p ≠ x := by
    classical
    have lt : (S.image f).card < (univ : Finset (Fin n)).card := by
      rw [card_univ]; exact lt_of_le_of_lt card_image_le small
    obtain ⟨x, _, hx⟩ := exists_mem_notMem_of_card_lt_card lt
    exact ⟨x, fun p hp eq => hx (mem_image.mpr ⟨p,hp,eq⟩)⟩
  have insert_single (S : Finset (Cell n)) (p : Cell n)
      (fresh : ∀ q ∈ S, q.2 ≠ p.2) (small : S.card < Fintype.card (Fin n)) (old : Packs S) :
      Packs (insert p S) := by
    classical
    obtain ⟨v,h,packed⟩ := old
    obtain ⟨r,hr⟩ := unused S (row v) small
    obtain ⟨c,hc⟩ := unused S (finalCol v h) small
    let v' := Function.update v p.2 (r-p.1)
    let h' := Function.update h r (c-p.2)
    have place : finalCol v' h' p = c := by
      have hp : row v' p = r := by simp [row,v',add_sub_cancel]
      simp [finalCol,hp,h',add_sub_cancel]
    have stays (q) (hq : q ∈ S) : finalCol v' h' q = finalCol v h q := by
      have same : row v' q = row v q := by simp [row,v',Function.update_of_ne (fresh q hq)]
      simp [finalCol,same,h',Function.update_of_ne (hr q hq)]
    refine ⟨v',h',?_⟩
    intro a ha b hb eq
    by_cases ap : a = p
    · by_cases bp : b = p
      · exact ap.trans bp.symm
      · have bs := (mem_insert.mp hb).resolve_left bp
        rw [ap, place, stays b bs] at eq
        exact False.elim (hc b bs eq.symm)
    · have areIn := (mem_insert.mp ha).resolve_left ap
      by_cases bp : b = p
      · rw [bp, place, stays a areIn] at eq
        exact False.elim (hc a areIn eq)
      · have bs := (mem_insert.mp hb).resolve_left bp
        exact packed a areIn b bs ((stays a areIn).symm.trans (eq.trans (stays b bs)))
  have restore (S : Finset (Cell n)) (size : S.card ≤ Fintype.card (Fin n))
      (core : Finset (Cell n)) (base : Packs core) (sub : core ⊆ S)
      (small : ∀ p ∈ S, p ∉ core → ¬ HasMate S p) : Packs S := by
    classical
    have run (D : Finset (Cell n)) (allowed : D ⊆ S \ core) : Packs (D ∪ core) := by
      induction D using Finset.induction_on with
      | empty => simpa using base
      | @insert p D fresh ih =>
        have hp := mem_sdiff.mp (allowed (mem_insert_self p D))
        have subset : D ∪ core ⊆ S := union_subset (fun q hq => (mem_sdiff.mp (allowed (mem_insert_of_mem hq))).1) sub
        have distinct : p ∉ D ∪ core := by simp [fresh,hp.2]
        have cap : (D ∪ core).card < Fintype.card (Fin n) := by
          have := (card_le_card (insert_subset hp.1 subset)).trans size
          rw [card_insert_of_notMem distinct] at this
          omega
        rw [insert_union]
        apply insert_single _ _ _ cap (ih (fun q hq => allowed (mem_insert_of_mem hq)))
        intro q hq e
        exact small p hp.1 hp.2 ⟨q,subset hq,e,fun eq => distinct (eq ▸ hq)⟩
    simpa [sdiff_union_of_subset sub] using run (S \ core) (Subset.rfl)
  exact restore S size core base sub small
theorem restore_from_core (n : ℕ) [NeZero n]
    (core_solution : ∀ T : Finset (Cell n), T.card = n →
      (∀ p ∈ T, ∃ q ∈ T, q.2 = p.2 ∧ q ≠ p) →
      ∃ v h : Shifts n, ∀ j : Fin n, ∃! p : Cell n,
        p ∈ T ∧ (shiftRows h (shiftColumns v p)).2 = j) : hasColumnTransversal n := by
  classical
  let row := fun (v : Shifts n) (p : Cell n) => p.1 + v p.2
  let finalCol := fun (v h : Shifts n) (p : Cell n) => p.2 + h (row v p)
  let Packs := fun (S : Finset (Cell n)) => ∃ v h : Shifts n,
    ∀ p ∈ S, ∀ q ∈ S, finalCol v h p = finalCol v h q → p = q
  let HasMate := fun (S : Finset (Cell n)) (p : Cell n) => ∃ q ∈ S, q.2 = p.2 ∧ q ≠ p
  let NoSingletons := fun (S : Finset (Cell n)) => ∀ p ∈ S, HasMate S p
  let Transversal := fun (S : Finset (Cell n)) => ∃ v h : Shifts n, ∀ j : Fin n,
    ∃! p : Cell n, p ∈ S ∧ finalCol v h p = j
  have restore (S : Finset (Cell n)) (size : S.card ≤ Fintype.card (Fin n))
      (core : Finset (Cell n)) (base : Packs core) (sub : core ⊆ S)
      (small : ∀ p ∈ S, p ∉ core → ¬ HasMate S p) : Packs S :=
    restoreSingletonCols n S size core base sub small
  have reduce_to_no_singletons
      (solve : ∀ T : Finset (Cell n), T.card = Fintype.card (Fin n) → NoSingletons T → Packs T)
      (S : Finset (Cell n)) (size : S.card ≤ Fintype.card (Fin n)) : Packs S := by
    classical
    let core := S.filter (HasMate S)
    have sub : core ⊆ S := filter_subset _ _
    apply restore S size core _ sub (fun p hp h => fun mate => h (mem_filter.mpr ⟨hp,mate⟩))
    by_cases empty : core = ∅
    · rw [empty]; exact ⟨0,0,by simp⟩
    obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have partners (x) (hx : x ∈ core) : HasMate core x := by
      obtain ⟨q,hq,col,ne⟩ := (mem_filter.mp hx).2
      exact ⟨q,mem_filter.mpr ⟨hq,⟨x,sub hx,col.symm,ne.symm⟩⟩,col,ne⟩
    let strip := (univ : Finset (Fin n)).image (fun y => (y,p.2))
    have full : strip.card = Fintype.card (Fin n) := by
      rw [show strip.card = (univ : Finset (Fin n)).card from card_image_of_injective _ (fun _ _ eq => congrArg Prod.fst eq),card_univ]
    obtain ⟨T,ct,tu,card⟩ := exists_subsuperset_card_eq (show core ⊆ core ∪ strip from subset_union_left)
      ((card_le_card sub).trans size) (show Fintype.card (Fin n) ≤ (core ∪ strip).card by rw [← full]; exact card_le_card subset_union_right)
    have ok : NoSingletons T := by
      intro x hx
      rcases mem_union.mp (tu hx) with hcore | hstrip
      · obtain ⟨y,hy,col,ne⟩ := partners x hcore
        exact ⟨y,ct hy,col,ne⟩
      · obtain ⟨y,_,hy⟩ := mem_image.mp hstrip
        have col := congrArg (fun pair : Cell n => pair.2) hy
        change p.2 = x.2 at col
        by_cases xp : x=p
        · rw [xp]; obtain ⟨z,hz,eq,ne⟩ := partners p hp; exact ⟨z,ct hz,eq,ne⟩
        · exact ⟨p,ct hp,col,Ne.symm xp⟩
    obtain ⟨v,h,pack⟩ := solve T card ok
    exact ⟨v,h,fun a ha b hb => pack a (ct ha) b (ct hb)⟩
  have transversal_iff_packs (S : Finset (Cell n)) (size : S.card = Fintype.card (Fin n)) :
      Transversal S ↔ Packs S := by
    classical
    constructor
    · rintro ⟨v,h,all⟩
      exact ⟨v,h,fun p hp q hq eq => (all (finalCol v h p)).unique ⟨hp,rfl⟩ ⟨hq,eq.symm⟩⟩
    · rintro ⟨v,h,pack⟩
      let f : S → (Fin n) := fun p => finalCol v h p.val
      have inj : Function.Injective f := fun p q e => Subtype.ext (pack _ p.property _ q.property e)
      have bij := (Fintype.bijective_iff_injective_and_card f).2 ⟨inj, by simpa using size⟩
      refine ⟨v,h,fun j => ?_⟩
      obtain ⟨p,hp⟩ := bij.surjective j
      refine ⟨p.val,⟨p.property,hp⟩,fun q hq => ?_⟩
      exact pack q hq.1 p.val p.property (hq.2.trans hp.symm)
  intro S size
  have exactSize : S.card = Fintype.card (Fin n) := by simpa using size
  apply (transversal_iff_packs S exactSize).2
  apply reduce_to_no_singletons _ S exactSize.le
  intro T count noSingles
  exact (transversal_iff_packs T count).1 (core_solution T (by simpa using count) noSingles)
end ToroidalSide50Restore
namespace ToroidalPairPlacementBase
open Finset
variable {K : Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]
end ToroidalPairPlacementBase
namespace ToroidalSmallColumns
open Finset
variable {K : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K]
def doubles (l : K → ℕ) := univ.filter (fun y => l y=2)
private def emptyRows (l : K → ℕ) := univ.filter (fun y => l y=0)
omit [AddCommGroup K] [DecidableEq K] in
private theorem counts (l : K → ℕ) (cap : ∀ y, l y ≤ 2) :
    (∑ y, l y) + (emptyRows l).card = Fintype.card K + (doubles l).card := by
  classical
  simp only [emptyRows,doubles,card_filter]
  rw [←sum_add_distrib,←card_univ,card_eq_sum_ones,←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  have := cap y
  split <;> split <;> omega
omit [Fintype K] [DecidableEq K] in
private theorem source (E B : Finset K) (lt : B.card < E.card) (d : K) :
    ∃ x ∈ E, x+d∉B := by
  obtain ⟨y,mem,free⟩ := exists_mem_notMem_of_card_lt_card
    (show B.card < (E.map (Equiv.addRight d).toEmbedding).card by simpa)
  obtain ⟨x,hx,rfl⟩ := mem_map.mp mem
  exact ⟨x,hx,free⟩
private theorem choose_add (l : K → ℕ) (A : Finset K) (sm : A.card ≤ 2)
    (cap : ∀ y, l y ≤ 2) (room : (∑ y, l y)+A.card ≤ Fintype.card K)
    :
    ∃ v : K, let next (y : K) := l y + if y-v∈A then 1 else 0
      (∀ y, next y ≤ 2) ∧ ((doubles next).card≤(doubles l).card ∨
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
  obtain ⟨x,hx,hz,limit⟩ : ∃ x, l x=0 ∧ l (x+d) ≤ 1 ∧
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
  have bound (y) : next y ≤ 2 := by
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
    (small : ∀ i∈t, (R i).card ≤ 2)
    (room : ∑ i∈s∪t, (R i).card ≤ Fintype.card K)
    (v₀ : I → K) (start : ∀ y, (row R s v₀ y).card ≤ 2) :
    let B := (doubles (fun y => (row R s v₀ y).card)).card
    let M := ∑ i∈s, (R i).card
    ∃ v : I → K, (∀ i∈s,v i=v₀ i) ∧ (∀ y, (row R (s∪t) v y).card ≤ 2) ∧
      let b := (doubles (fun y => (row R (s∪t) v y).card)).card
      (b ≤ B ∨ 4*b+Fintype.card K ≤ 2*(∑ i∈s∪t, (R i).card)+2*B) ∧
      2*b+M ≤ 2*B+(∑ i∈s∪t, (R i).card) := by
  classical
  let B := (doubles (fun y => (row R s v₀ y).card)).card
  let M := ∑ i∈s, (R i).card
  have run : ∀ u ⊆ t, ∃ v : I → K, (∀ i∈s,v i=v₀ i) ∧ (∀ y, (row R (s∪u) v y).card ≤ 2) ∧
      let b := (doubles (fun y => (row R (s∪u) v y).card)).card
      (b ≤ B ∨ 4*b+Fintype.card K ≤ 2*(∑ i∈s∪u, (R i).card)+2*B) ∧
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
      change ((doubles l).card ≤ B ∨ 4*(doubles l).card+_ ≤ _) at inv
      change 2*(doubles l).card+M ≤ _ at delta
      omega
  exact run t (by rfl)
private theorem extend (R : I → Finset K) (s t : Finset I) (disj : Disjoint s t)
    (small : ∀ i∈t, (R i).card ≤ 2)
    (room : ∑ i∈s∪t, (R i).card ≤ Fintype.card K)
    (v₀ : I → K) (start : ∀ y, (row R s v₀ y).card ≤ 1) :
    ∃ v : I → K, (∀ y, (row R (s∪t) v y).card ≤ 2) ∧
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
end ToroidalSmallColumns
namespace ToroidalSmallColumns
open Finset
variable {n : ℕ} [NeZero n]
def column (S : Finset (Fin n × Fin n)) (i : Fin n) :=
  univ.filter (fun a => (a,i)∈S)
omit [NeZero n] in
theorem column_sum (S : Finset (Fin n × Fin n)) :
    (∑ i, (column S i).card) = S.card := by
  classical
  simp only [column,card_filter]
  rw [sum_comm,← Fintype.sum_prod_type (fun p : Fin n × Fin n => if p∈S then (1:ℕ) else 0)]
  simp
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
  have fc : F.card < free.card := by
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
    have pc : P.card ≤ 2 := by simpa [P,edge] using card_insert_le x ({x+(w-u)}:Finset K)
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
  have fc : F.card < free.card := by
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
    have pc : P.card ≤ 2 := by simpa [P,edge] using card_insert_le x ({x+(w-u)}:Finset K)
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
theorem finish (T : K → Finset K) (s : Finset K) (light : ∀ i∉s, (T i).card ≤ 1)
    (mass : (∑ y, (T y).card) ≤ Fintype.card K)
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
private theorem reserve_shape (A X : Finset K) (nonempty : A.Nonempty) (k : ℕ)
    (budget : ∀ j < k, X.card + j*(diffs A A).card < Fintype.card K) :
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
theorem pack (S : K → Finset K) (a b c : K) (tr old todo : Finset K)
    (dt : Disjoint tr (old∪todo)) (dp : Disjoint old todo)
    (triples : ∀ i∈tr, S i={a,b,c}) (same : ∀ i∈old, S i={a,b})
    (pairs : ∀ i∈todo, (S i).card=2)
    (light : ∀ i∉tr∪(old∪todo), (S i).card ≤ 1)
    (mass : (∑ i, (S i).card) ≤ Fintype.card K)
    (tr_room : 7*tr.card < Fintype.card K+7)
    (reserve_room : 5*tr.card+3*(old.card+todo.card) < Fintype.card K+3)
    (replace_room : 6*tr.card+2*(old.card+todo.card)+2*todo.card < Fintype.card K+2) :
    ∃ h : K → K, ∀ i j : K, i≠j →
      Disjoint (shift (S i) (h i)) (shift (S j) (h j)) := by
  classical
  let C : Finset K := {a,b,c}
  let A : Finset K := {a,b}
  have hC : C.Nonempty := ⟨a,mem_insert_self _ _⟩
  have hA : A.Nonempty := ⟨a,mem_insert_self _ _⟩
  have cc : C.card ≤ 3 := by
    have e := card_insert_le a ({b,c}:Finset K)
    have f := card_insert_le b ({c}:Finset K)
    simp only [card_singleton] at f
    change ({a,b,c}:Finset K).card ≤ 3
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
    change X.card+j*(diffs {a,b} {a,b}).card < Fintype.card K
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
end ToroidalSide35Difference
namespace ToroidalSide35Empty
open Finset ToroidalSmallColumns
variable {K I : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K] [DecidableEq I]
def curve (n e : ℕ) (sizes : List ℕ) : ℕ :=
  sizes.foldl (fun empty size => empty*(n-size)/n) e
theorem curve_mono (n : ℕ) (sizes : List ℕ) {a b : ℕ} (ab : a ≤ b) :
    curve n a sizes ≤ curve n b sizes := by
  induction sizes generalizing a b with
  | nil => exact ab
  | cons s tail ih =>
    exact ih (Nat.div_le_div_right (Nat.mul_le_mul_right (n-s) ab))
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
def base (A : K → Finset K) (v : K → K) (c y : K) : ℕ :=
  ((row A univ v y).erase c).card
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
def level (load : K → ℕ) (k : ℕ) := univ.filter (fun y => load y=k)
def added (load : K → ℕ) (A : Finset K) (t y : K) :=
  load y + if y-t∈A then 1 else 0
theorem zero_transition (load : K → ℕ) (A : Finset K) (t : K) :
    (level (added load A t) 0).card + hits (level load 0) A t = (level load 0).card := by
  classical
  simp only [hits,level,card_filter,sum_filter]
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hy : y-t∈A <;> by_cases h : load y=0 <;> simp [added,hy,h]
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
def inc (A : K → Finset K) (v : K → K) (c : K) (k : ℕ) :=
  ((level (load A v) k).filter (fun y => c∈row A univ v y)).card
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
namespace ToroidalSide40Profiles
def cost (l : List ℕ) := (l.map (·-1)).sum
def safe (used : ℕ) : List ℕ → Bool
  | [] => true
  | k::xs => decide (k*used<40) && safe (used+k) xs
def eleven : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,2],[6,4,4],[5,5,4],[8,5],[7,6]]
def twelve : List (List ℕ) := [[2,2,2,2,2,2,2,2,2,2,2,2],[3,2,2,2,2,2,2,2,2,2,2],[4,2,2,2,2,2,2,2,2,2],[3,3,2,2,2,2,2,2,2,2],[6,4,4,2],[5,5,4,2],[8,5,2],[7,6,2],[3,3,3,3,3,3],[5,3,3,3,3],[4,4,3,3,3],[4,4,4,4],[7,4,4],[6,5,4],[10,4],[5,5,5],[9,5],[8,6],[7,7]]
private def good (l : List ℕ) := if l.Pairwise (·≥·) then
    safe 0 l || decide ((cost l=11 ∧ l∈eleven) ∨ (cost l=12 ∧ l∈twelve)) else true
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
end ToroidalSide40Profiles
namespace ToroidalSide40Hist
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide40Profiles
abbrev K := Fin 40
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
    (order : r.Perm ((univ.filter (fun y => 2 ≤ t y)).toList.map t)) (total : (∑ y,t y)=40) :
    (level t 1).card=40-r.sum := by
  have split (y : K) : (if t y=1 then 1 else 0)+(if 2 ≤ t y then t y else 0)=t y := by
    split_ifs <;> omega
  have all := sum_congr (s₁ := (univ : Finset K)) rfl (fun y _ => split y)
  rw [sum_add_distrib,←card_filter,←sum_filter,←body_mass t r order,total] at all
  change (univ.filter (fun y=> t y=1)).card=40-r.sum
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
end ToroidalSide40Hist
namespace ToroidalSide40Counts
def bound (sizes : List ℕ) : ℕ := sizes.foldl (fun e s => e*(40-s)/40) 40
private def lastFirst (k : ℕ) (l : List ℕ) :=
  l.drop (l.length-k) ++ l.take (l.length-k)
private theorem lastFirst_perm (k : ℕ) (l : List ℕ) : (lastFirst k l).Perm l := by
  simpa only [lastFirst,List.take_append_drop] using
    (List.perm_append_comm (l₁ := l.drop (l.length-k)) (l₂ := l.take (l.length-k)))
def peaks : List (List ℕ) := [[5,5,5,5,5,5,5,5],[5,5,5,5,5,5,10],[5,5,5,5,10,10],[5,5,10,10,10],[7,8,8,8,9],[8,8,8,8,8],[8,8,8,16],[10,10,10,10]]
def wide : List (List ℕ) := [[2,4,4,4,4,4,4,4,10],[4,4,4,4,4,4,4,4,4,4],[4,4,4,4,4,4,4,4,8],[4,4,4,4,4,4,4,6,6]]
def ceiling (sorted : List ℕ) : ℕ :=
  if sorted ∈ peaks then 12 else if sorted.length ≤ 8 ∨ sorted ∈ wide then 11 else 10
private def rankOrders : ℕ → List (List ℕ)
  | 5 => [[3,1,0,2,4],[2,1,4,3,0],[4,3,2,0,1]]
  | 6 => [[4,3,1,5,0,2],[5,0,4,1,2,3]]
  | 7 => [[0,2,3,6,1,4,5]]
  | 9 => [[7,5,1,4,0,8,6,2,3],[6,7,2,0,1,8,5,3,4],[8,6,0,3,1,5,7,4,2],[6,5,1,7,2,4,8,0,3],[7,3,5,2,0,6,4,8,1],[7,2,5,8,0,3,4,1,6],[7,4,3,0,2,1,6,5,8],[0,8,7,1,2,6,5,4,3],[6,5,2,7,0,1,3,8,4],[5,0,4,6,2,8,7,3,1],[6,7,4,5,0,8,3,1,2]]
  | 10 => [[8,7,1,4,0,5,6,9,3,2],[9,3,2,0,8,1,6,7,4,5],[4,9,0,6,1,2,7,8,5,3],[7,8,1,9,2,4,3,6,5,0]]
  | 11 => [[7,10,3,4,5,1,8,9,2,0,6]]
  | 12 => [[3,2,8,11,0,1,5,9,6,10,7,4]]
  | _ => []
private def candidates (l : List ℕ) : List (List ℕ) :=
  (List.range l.length).flatMap (fun k => [lastFirst k l,lastFirst k l.reverse]) ++
    (rankOrders l.length).map (fun indices => indices.map (fun j => l[j]?.getD 0))
private def succeeds (l : List ℕ) :=
  let cap := ceiling l
  decide (bound (lastFirst 2 l) ≤ cap) || (decide (bound (lastFirst 1 l) ≤ cap) ||
    (candidates l).any (fun o => decide (bound o ≤ cap) && decide (o.Perm l)))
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
private theorem prefix_22222222 : audit 32 2 24 [2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222222 : audit 33 2 26 [2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22222222
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_222222 : audit 34 2 28 [2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2222222
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22222 : audit 35 2 30 [2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222222
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22223 : audit 35 3 29 [3,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2222 : audit 36 2 32 [2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22222
  · exact prefix_22223
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2223 : audit 36 3 31 [3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_222 : audit 37 2 34 [2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2222
  · exact prefix_2223
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2233 : audit 36 3 30 [3,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_223 : audit 37 3 33 [3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2233
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_22 : audit 38 2 36 [2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_222
  · exact prefix_223
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2333 : audit 36 3 29 [3,3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_233 : audit 37 3 32 [3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_2333
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_23 : audit 38 3 35 [3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_233
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_24 : audit 38 4 34 [4,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_2 : audit 39 2 38 [2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_22
  · exact prefix_23
  · exact prefix_24
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_333 : audit 37 3 31 [3,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_33 : audit 38 3 34 [3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_333
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_3 : audit 39 3 37 [3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact prefix_33
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem prefix_4 : audit 39 4 36 [4]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem branch (s : ℕ) (lo : 2 ≤ s) (hi : s ≤ 40) :
    audit 39 s (40-s) [s]=true := by
  interval_cases s
  · exact prefix_2
  · exact prefix_3
  · exact prefix_4
  all_goals decide +kernel
private theorem audited : audit 40 2 40 [] = true := by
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
theorem choose (l : List ℕ) (sum : l.sum=40) (parts : ∀ x∈l, 2 ≤ x) :
    ∃ o c : List ℕ, o.Perm l ∧ c.Perm l ∧ bound o ≤ 12 ∧
      (11 ≤ bound o → c.length ≤ 8 ∨ c∈wide) ∧ (12 ≤ bound o → c∈peaks) := by
  let sorted := l.mergeSort (fun a b => decide (a ≤ b))
  have perm : sorted.Perm l := List.mergeSort_perm _ _
  have ss : sorted.sum=40 := perm.sum_eq.trans sum
  have ps (x : ℕ) (hx : x∈sorted) : 2 ≤ x := parts x (perm.mem_iff.mp hx)
  have len : sorted.length ≤ 40 := (List.length_le_sum_of_one_le sorted
    (fun x hx => (by omega : 1 ≤ 2).trans (ps x hx))).trans_eq ss
  have order : sorted.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) l
  have check := audit_complete sorted [] 40 2 len (by decide) ps order (by simpa [ss] using audited)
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
    have lens : peaks.all (fun c => decide (c.length ≤ 8))=true := by decide
    have small : sorted.length ≤ 8 := of_decide_eq_true (List.all_eq_true.mp lens sorted p)
    exact ⟨limit,fun _ => Or.inl small,fun _ => p⟩
  next p =>
    split at limit
    next h => exact ⟨by omega,fun _ => h,by omega⟩
    next h => exact ⟨by omega,by omega,by omega⟩
end ToroidalSide40Counts
namespace ToroidalSide40Numeric
open ToroidalSide40Profiles
def bill (w a b : ℕ) := a*b-(a+b-w-1)
def shared (w : ℕ) (prior : List ℕ) : List ℕ → Bool
  | [] => true
  | k::rest => decide ((prior.map (bill w k)).sum < 40) && shared w (k::prior) rest
def target (w : ℕ) (r : List ℕ) : Bool :=
  safe 0 r || decide (w < r.headD 0) || shared w [] r ||
  decide (r.length ≤ 12 ∧ r.all (·≤2)) ||
  decide (w ≤ 5 ∧ r.length ≤ 6 ∧ r.all (·≤3)) ||
  decide (r.length ≤ 11 ∧ r.all (·≤3) ∧ r.length ≤ r.count 2+1) ||
  (decide (3 ≤ r.count 2 ∧ r.sum ≤ 22) && shared w [] (r.take (r.length-2))) ||
  decide (w ≤ 5 ∧ (r=[5,3,3,3,3] ∨ r=[4,4,3,3,3]))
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
  ⟨0,8,[5,5,4],[5],[(2,0),(3,0),(4,0),(5,0),(6,0),(7,1),(8,1),(9,2),(10,2),(11,2),(12,2),(13,2),(14,2),(15,2),(16,2),(17,2),(18,2),(19,2),(20,2),(21,2),(22,2),(23,2),(24,1),(25,1),(26,1),(27,2),(28,2),(29,2),(30,2),(31,2),(32,2),(33,2),(34,2),(35,2),(36,2),(37,2),(38,2),(39,2),(40,2)]⟩,
  ⟨1,9,[6,4,4],[6],[(2,0),(4,0),(6,1),(8,1),(10,1)]⟩,
  ⟨2,9,[5,5,4],[5],[(2,0),(4,0),(6,1),(8,1),(10,2)]⟩,
  ⟨3,10,[6,4,4],[6],[(4,0)]⟩,
  ⟨4,10,[5,5,4],[5],[(4,0)]⟩,
  ⟨5,10,[7,6],[7],[(4,0)]⟩,
  ⟨6,8,[5,5,4,2],[5],[(5,1)]⟩,
  ⟨7,8,[3,3,3,3,3,3],[3],[(5,1)]⟩,
  ⟨8,8,[5,3,3,3,3],[3],[(5,1)]⟩,
  ⟨9,8,[4,4,3,3,3],[3],[(5,1)]⟩,
  ⟨10,8,[4,4,4,4],[4],[(5,1)]⟩,
  ⟨11,8,[7,4,4],[7],[(5,0)]⟩,
  ⟨12,8,[6,5,4],[5],[(5,0)]⟩,
  ⟨13,8,[5,5,5],[5],[(5,1)]⟩,
  ⟨14,8,[8,6],[8],[(5,0)]⟩,
  ⟨15,8,[7,7],[7],[(5,0)]⟩,
  ⟨16,7,[3,3,3,3,3,3],[3],[(5,1),(10,6)]⟩,
  ⟨17,7,[5,3,3,3,3],[3],[(5,1),(10,4)]⟩,
  ⟨18,7,[4,4,3,3,3],[3,4],[(5,1),(10,5)]⟩,
  ⟨19,7,[4,4,4,4],[4],[(5,1),(10,4)]⟩,
  ⟨20,7,[7,4,4],[7],[(5,0),(10,1)]⟩,
  ⟨21,7,[6,5,4],[6],[(5,0),(10,1)]⟩,
  ⟨22,7,[5,5,5],[5],[(5,0),(10,3)]⟩,
  ⟨23,7,[7,7],[7],[(5,0),(10,2)]⟩,
  ⟨24,6,[3,3,3,3,3,3],[3],[(5,1),(10,6)]⟩,
  ⟨25,6,[5,3,3,3,3],[3,5],[(5,1),(10,5)]⟩,
  ⟨26,6,[4,4,3,3,3],[3,4],[(5,1),(10,5)]⟩,
  ⟨27,6,[4,4,4,4],[4],[(5,1),(10,4)]⟩,
  ⟨28,6,[5,5,5],[5],[(5,0),(10,3)]⟩,
  ⟨29,5,[4,4,4,4],[4],[(5,1),(7,1),(8,3),(9,4),(10,4)]⟩,
  ⟨30,5,[5,5,5],[5],[(5,0),(7,0),(8,2),(9,2),(10,3)]⟩]
theorem plan_rows (p : Plan) (hp : p∈plans) : p.rows≠[] ∧ (∀k∈p.watch, 2 ≤ k) := by
  have all : plans.all (fun q => decide (q.rows≠[] ∧ ∀k∈q.watch,2 ≤ k))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all p hp)
private def hints : ℕ → List ((ℕ×ℕ)×List ℕ×ℕ)
  | 0 => [((2,1),[4],1),((3,1),[4],2),((3,2),[4],1),((3,9),[3],1),((4,1),[4],3),((4,2),[4],1),((4,9),[3],1),((5,1),[4],3),((5,2),[4],1),((5,9),[3],2),((5,10),[3],1),((6,1),[4],4),((6,2),[4],2),((6,9),[3],3),((6,10),[3],2),((7,2),[4],2),((7,10),[3],2),((8,2),[4],2),((8,10),[3],3),((24,2),[4],12),((24,10),[4],3),((25,2),[4],15),((25,10),[3],4),((26,2),[4],26),((26,10),[3],3)]
  | 1 => [((2,1),[4,5],1),((4,1),[4,5],3),((4,65),[3],1)]
  | 2 => [((2,1),[4,5],1),((4,1),[4,5],3),((4,2),[4],1),((4,9),[3],1),((6,2),[4],2),((6,10),[3],2),((8,2),[4],2),((8,10),[3],3)]
  | 3 => [((4,1),[4,5],3),((4,65),[3],1)]
  | 4 => [((4,1),[4,5],3),((4,2),[4],1),((4,9),[3],1)]
  | 5 => [((4,1),[6],3),((4,9),[5],1)]
  | 6 => [((5,2),[4],1),((5,10),[3],1),((5,514),[4],1)]
  | 7 => [((5,2),[2],1),((5,3),[2],1)]
  | 8 => [((5,128),[2],1),((5,129),[2],1),((5,192),[2],1)]
  | 9 => [((5,16),[2,3],1),((5,17),[2],1),((5,24),[2],1)]
  | 10 => [((5,2),[3],1),((5,3),[3],1)]
  | 11 => [((5,1),[4,6],4),((5,513),[3],2),((5,1025),[3],1)]
  | 12 => [((5,8),[4,6],4),((5,9),[4],2),((5,72),[3],2),((5,73),[3],1)]
  | 13 => [((5,2),[4],2),((5,3),[4],1)]
  | 14 => [((5,1),[6,7],3),((5,65),[5],2)]
  | 15 => [((5,1),[6,7],3),((5,2),[6],1)]
  | 16 => [((5,2),[2],1),((5,3),[2],1)]
  | 17 => [((5,128),[2],1),((5,129),[2],1),((5,192),[2],1)]
  | 18 => [((5,2),[3],1),((5,9),[2,3,4],1),((5,10),[2],1),((5,16),[2],1),((5,17),[2],1),((5,24),[2],1)]
  | 19 => [((5,2),[3],1),((5,3),[3],1)]
  | 20 => [((5,1),[4,6],4),((5,513),[3],2),((5,1025),[3],1)]
  | 21 => [((5,1),[4,5],4),((5,9),[4],2),((5,65),[3],2),((5,73),[3],1)]
  | 22 => [((5,1),[4,5],4),((5,2),[4],2),((5,3),[4],1)]
  | 23 => [((5,1),[6],3),((5,2),[6],1)]
  | 24 => [((5,2),[2],1),((5,3),[2],1)]
  | 25 => [((5,65),[2,3,4],1),((5,128),[2],1),((5,129),[2],1),((5,192),[2],1)]
  | 26 => [((5,2),[3],1),((5,9),[2,3,4],1),((5,10),[2],1),((5,16),[2],1),((5,17),[2],1),((5,24),[2],1)]
  | 27 => [((5,2),[3],1),((5,3),[3],1)]
  | 28 => [((5,1),[4,5],4),((5,2),[4],1),((5,3),[4],1)]
  | 29 => [((5,2),[3],1),((5,3),[3],1),((7,2),[3],2),((7,3),[3],1),((7,4),[3],1),((8,4),[3],1)]
  | 30 => [((5,1),[4],3),((5,2),[4],1),((5,3),[4],1),((7,1),[4],4),((7,2),[4],2),((7,3),[4],1),((8,3),[4],1),((9,3),[4],1)]
  | _ => []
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
def body (r : List ℕ) := (List.range (r.headD 0-1)).map fun i => r.count (i+2)
def old (r : List ℕ) := [cost r,40-r.sum] ++ body r
def own (s : ℕ) (ix : List ℕ) := [0,s-ix.sum] ++ ix
def atLevels (ks v : List ℕ) := (ks.map (fun k => v.getD k 0)).sum
def eligible (p : Plan) (s : ℕ) (ix : List ℕ) : Prop :=
  ix.sum ≤ s ∧ s-ix.sum ≤ 40-p.rows.sum ∧ s-cost p.rows ≤ s-ix.sum ∧
  s*cost p.rows≤(40-s)*(s-ix.sum) ∧ p.limit s < atLevels p.watch (own s ix)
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
  s*(B.getD 0 0) + 40*b*atLevels M h ≤ 40*(h.getD 0 0) + s*b*atLevels M B
instance (s : ℕ) (B h M : List ℕ) (b : ℕ) : Decidable (score s B h M b) := by unfold score; infer_instance
private def localTest (p : Plan) (s : ℕ) := (box (body p.rows)).all fun ix =>
  if eligible p s ix then
    let B := base p.rows s ix
    let wb := witness p s ix
    (vectors (bounds B (s-ix.sum)) s).all fun h =>
      !decide (score s B h wb.1 wb.2) || target p.width (shape (after B h))
  else true
private abbrev checkedEntry (i : ℕ) : Plan := plans[i]?.getD ⟨0,0,[],[],[]⟩
private abbrev checkAt (i s : ℕ) := localTest (checkedEntry i) s
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_2 : checkAt 0 2=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_3 : checkAt 0 3=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_4 : checkAt 0 4=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_5 : checkAt 0 5=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_6 : checkAt 0 6=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_7 : checkAt 0 7=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_8 : checkAt 0 8=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_9 : checkAt 0 9=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_10 : checkAt 0 10=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_11 : checkAt 0 11=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_12 : checkAt 0 12=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_13 : checkAt 0 13=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_14 : checkAt 0 14=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_15 : checkAt 0 15=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_16 : checkAt 0 16=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_17 : checkAt 0 17=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_18 : checkAt 0 18=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_19 : checkAt 0 19=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_20 : checkAt 0 20=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_21 : checkAt 0 21=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_22 : checkAt 0 22=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_23 : checkAt 0 23=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_24 : checkAt 0 24=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_25 : checkAt 0 25=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_26 : checkAt 0 26=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_27 : checkAt 0 27=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_28 : checkAt 0 28=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_29 : checkAt 0 29=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_30 : checkAt 0 30=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_31 : checkAt 0 31=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_32 : checkAt 0 32=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_33 : checkAt 0 33=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_34 : checkAt 0 34=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_35 : checkAt 0 35=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_36 : checkAt 0 36=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_37 : checkAt 0 37=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_38 : checkAt 0 38=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_39 : checkAt 0 39=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_0_40 : checkAt 0 40=true := by decide +kernel
private theorem verifiedPlan_0 : (checkedEntry 0).sizes.all (checkAt 0)=true := by
  change ([2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40] : List ℕ).all (checkAt 0)=true
  simp only [List.all_cons,List.all_nil,cell_0_2,cell_0_3,cell_0_4,cell_0_5,cell_0_6,cell_0_7,cell_0_8,cell_0_9,cell_0_10,cell_0_11,cell_0_12,cell_0_13,cell_0_14,cell_0_15,cell_0_16,cell_0_17,cell_0_18,cell_0_19,cell_0_20,cell_0_21,cell_0_22,cell_0_23,cell_0_24,cell_0_25,cell_0_26,cell_0_27,cell_0_28,cell_0_29,cell_0_30,cell_0_31,cell_0_32,cell_0_33,cell_0_34,cell_0_35,cell_0_36,cell_0_37,cell_0_38,cell_0_39,cell_0_40,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_1_2 : checkAt 1 2=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_1_4 : checkAt 1 4=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_1_6 : checkAt 1 6=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_1_8 : checkAt 1 8=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_1_10 : checkAt 1 10=true := by decide +kernel
private theorem verifiedPlan_1 : (checkedEntry 1).sizes.all (checkAt 1)=true := by
  change ([2,4,6,8,10] : List ℕ).all (checkAt 1)=true
  simp only [List.all_cons,List.all_nil,cell_1_2,cell_1_4,cell_1_6,cell_1_8,cell_1_10,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_2_2 : checkAt 2 2=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_2_4 : checkAt 2 4=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_2_6 : checkAt 2 6=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_2_8 : checkAt 2 8=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_2_10 : checkAt 2 10=true := by decide +kernel
private theorem verifiedPlan_2 : (checkedEntry 2).sizes.all (checkAt 2)=true := by
  change ([2,4,6,8,10] : List ℕ).all (checkAt 2)=true
  simp only [List.all_cons,List.all_nil,cell_2_2,cell_2_4,cell_2_6,cell_2_8,cell_2_10,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_3_4 : checkAt 3 4=true := by decide +kernel
private theorem verifiedPlan_3 : (checkedEntry 3).sizes.all (checkAt 3)=true := by
  change ([4] : List ℕ).all (checkAt 3)=true
  simp only [List.all_cons,List.all_nil,cell_3_4,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_4_4 : checkAt 4 4=true := by decide +kernel
private theorem verifiedPlan_4 : (checkedEntry 4).sizes.all (checkAt 4)=true := by
  change ([4] : List ℕ).all (checkAt 4)=true
  simp only [List.all_cons,List.all_nil,cell_4_4,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_5_4 : checkAt 5 4=true := by decide +kernel
private theorem verifiedPlan_5 : (checkedEntry 5).sizes.all (checkAt 5)=true := by
  change ([4] : List ℕ).all (checkAt 5)=true
  simp only [List.all_cons,List.all_nil,cell_5_4,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_6_5 : checkAt 6 5=true := by decide +kernel
private theorem verifiedPlan_6 : (checkedEntry 6).sizes.all (checkAt 6)=true := by
  change ([5] : List ℕ).all (checkAt 6)=true
  simp only [List.all_cons,List.all_nil,cell_6_5,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_7_5 : checkAt 7 5=true := by decide +kernel
private theorem verifiedPlan_7 : (checkedEntry 7).sizes.all (checkAt 7)=true := by
  change ([5] : List ℕ).all (checkAt 7)=true
  simp only [List.all_cons,List.all_nil,cell_7_5,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_8_5 : checkAt 8 5=true := by decide +kernel
private theorem verifiedPlan_8 : (checkedEntry 8).sizes.all (checkAt 8)=true := by
  change ([5] : List ℕ).all (checkAt 8)=true
  simp only [List.all_cons,List.all_nil,cell_8_5,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_9_5 : checkAt 9 5=true := by decide +kernel
private theorem verifiedPlan_9 : (checkedEntry 9).sizes.all (checkAt 9)=true := by
  change ([5] : List ℕ).all (checkAt 9)=true
  simp only [List.all_cons,List.all_nil,cell_9_5,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_10_5 : checkAt 10 5=true := by decide +kernel
private theorem verifiedPlan_10 : (checkedEntry 10).sizes.all (checkAt 10)=true := by
  change ([5] : List ℕ).all (checkAt 10)=true
  simp only [List.all_cons,List.all_nil,cell_10_5,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_11_5 : checkAt 11 5=true := by decide +kernel
private theorem verifiedPlan_11 : (checkedEntry 11).sizes.all (checkAt 11)=true := by
  change ([5] : List ℕ).all (checkAt 11)=true
  simp only [List.all_cons,List.all_nil,cell_11_5,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_12_5 : checkAt 12 5=true := by decide +kernel
private theorem verifiedPlan_12 : (checkedEntry 12).sizes.all (checkAt 12)=true := by
  change ([5] : List ℕ).all (checkAt 12)=true
  simp only [List.all_cons,List.all_nil,cell_12_5,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_13_5 : checkAt 13 5=true := by decide +kernel
private theorem verifiedPlan_13 : (checkedEntry 13).sizes.all (checkAt 13)=true := by
  change ([5] : List ℕ).all (checkAt 13)=true
  simp only [List.all_cons,List.all_nil,cell_13_5,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_14_5 : checkAt 14 5=true := by decide +kernel
private theorem verifiedPlan_14 : (checkedEntry 14).sizes.all (checkAt 14)=true := by
  change ([5] : List ℕ).all (checkAt 14)=true
  simp only [List.all_cons,List.all_nil,cell_14_5,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_15_5 : checkAt 15 5=true := by decide +kernel
private theorem verifiedPlan_15 : (checkedEntry 15).sizes.all (checkAt 15)=true := by
  change ([5] : List ℕ).all (checkAt 15)=true
  simp only [List.all_cons,List.all_nil,cell_15_5,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_16_5 : checkAt 16 5=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_16_10 : checkAt 16 10=true := by decide +kernel
private theorem verifiedPlan_16 : (checkedEntry 16).sizes.all (checkAt 16)=true := by
  change ([5,10] : List ℕ).all (checkAt 16)=true
  simp only [List.all_cons,List.all_nil,cell_16_5,cell_16_10,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_17_5 : checkAt 17 5=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_17_10 : checkAt 17 10=true := by decide +kernel
private theorem verifiedPlan_17 : (checkedEntry 17).sizes.all (checkAt 17)=true := by
  change ([5,10] : List ℕ).all (checkAt 17)=true
  simp only [List.all_cons,List.all_nil,cell_17_5,cell_17_10,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_18_5 : checkAt 18 5=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_18_10 : checkAt 18 10=true := by decide +kernel
private theorem verifiedPlan_18 : (checkedEntry 18).sizes.all (checkAt 18)=true := by
  change ([5,10] : List ℕ).all (checkAt 18)=true
  simp only [List.all_cons,List.all_nil,cell_18_5,cell_18_10,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_19_5 : checkAt 19 5=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_19_10 : checkAt 19 10=true := by decide +kernel
private theorem verifiedPlan_19 : (checkedEntry 19).sizes.all (checkAt 19)=true := by
  change ([5,10] : List ℕ).all (checkAt 19)=true
  simp only [List.all_cons,List.all_nil,cell_19_5,cell_19_10,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_20_5 : checkAt 20 5=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_20_10 : checkAt 20 10=true := by decide +kernel
private theorem verifiedPlan_20 : (checkedEntry 20).sizes.all (checkAt 20)=true := by
  change ([5,10] : List ℕ).all (checkAt 20)=true
  simp only [List.all_cons,List.all_nil,cell_20_5,cell_20_10,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_21_5 : checkAt 21 5=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_21_10 : checkAt 21 10=true := by decide +kernel
private theorem verifiedPlan_21 : (checkedEntry 21).sizes.all (checkAt 21)=true := by
  change ([5,10] : List ℕ).all (checkAt 21)=true
  simp only [List.all_cons,List.all_nil,cell_21_5,cell_21_10,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_22_5 : checkAt 22 5=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_22_10 : checkAt 22 10=true := by decide +kernel
private theorem verifiedPlan_22 : (checkedEntry 22).sizes.all (checkAt 22)=true := by
  change ([5,10] : List ℕ).all (checkAt 22)=true
  simp only [List.all_cons,List.all_nil,cell_22_5,cell_22_10,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_23_5 : checkAt 23 5=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_23_10 : checkAt 23 10=true := by decide +kernel
private theorem verifiedPlan_23 : (checkedEntry 23).sizes.all (checkAt 23)=true := by
  change ([5,10] : List ℕ).all (checkAt 23)=true
  simp only [List.all_cons,List.all_nil,cell_23_5,cell_23_10,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_24_5 : checkAt 24 5=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_24_10 : checkAt 24 10=true := by decide +kernel
private theorem verifiedPlan_24 : (checkedEntry 24).sizes.all (checkAt 24)=true := by
  change ([5,10] : List ℕ).all (checkAt 24)=true
  simp only [List.all_cons,List.all_nil,cell_24_5,cell_24_10,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_25_5 : checkAt 25 5=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_25_10 : checkAt 25 10=true := by decide +kernel
private theorem verifiedPlan_25 : (checkedEntry 25).sizes.all (checkAt 25)=true := by
  change ([5,10] : List ℕ).all (checkAt 25)=true
  simp only [List.all_cons,List.all_nil,cell_25_5,cell_25_10,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_26_5 : checkAt 26 5=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_26_10 : checkAt 26 10=true := by decide +kernel
private theorem verifiedPlan_26 : (checkedEntry 26).sizes.all (checkAt 26)=true := by
  change ([5,10] : List ℕ).all (checkAt 26)=true
  simp only [List.all_cons,List.all_nil,cell_26_5,cell_26_10,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_27_5 : checkAt 27 5=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_27_10 : checkAt 27 10=true := by decide +kernel
private theorem verifiedPlan_27 : (checkedEntry 27).sizes.all (checkAt 27)=true := by
  change ([5,10] : List ℕ).all (checkAt 27)=true
  simp only [List.all_cons,List.all_nil,cell_27_5,cell_27_10,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_28_5 : checkAt 28 5=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_28_10 : checkAt 28 10=true := by decide +kernel
private theorem verifiedPlan_28 : (checkedEntry 28).sizes.all (checkAt 28)=true := by
  change ([5,10] : List ℕ).all (checkAt 28)=true
  simp only [List.all_cons,List.all_nil,cell_28_5,cell_28_10,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_29_5 : checkAt 29 5=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_29_7 : checkAt 29 7=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_29_8 : checkAt 29 8=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_29_9 : checkAt 29 9=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_29_10 : checkAt 29 10=true := by decide +kernel
private theorem verifiedPlan_29 : (checkedEntry 29).sizes.all (checkAt 29)=true := by
  change ([5,7,8,9,10] : List ℕ).all (checkAt 29)=true
  simp only [List.all_cons,List.all_nil,cell_29_5,cell_29_7,cell_29_8,cell_29_9,cell_29_10,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_30_5 : checkAt 30 5=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_30_7 : checkAt 30 7=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_30_8 : checkAt 30 8=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_30_9 : checkAt 30 9=true := by decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cell_30_10 : checkAt 30 10=true := by decide +kernel
private theorem verifiedPlan_30 : (checkedEntry 30).sizes.all (checkAt 30)=true := by
  change ([5,7,8,9,10] : List ℕ).all (checkAt 30)=true
  simp only [List.all_cons,List.all_nil,cell_30_5,cell_30_7,cell_30_8,cell_30_9,cell_30_10,Bool.true_and]
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem check_one (i : ℕ) (hi : i<31) :
    ((plans[i]?.getD ⟨0,0,[],[],[]⟩).sizes.all
      (localTest (plans[i]?.getD ⟨0,0,[],[],[]⟩)))=true := by
  interval_cases i
  · exact verifiedPlan_0
  · exact verifiedPlan_1
  · exact verifiedPlan_2
  · exact verifiedPlan_3
  · exact verifiedPlan_4
  · exact verifiedPlan_5
  · exact verifiedPlan_6
  · exact verifiedPlan_7
  · exact verifiedPlan_8
  · exact verifiedPlan_9
  · exact verifiedPlan_10
  · exact verifiedPlan_11
  · exact verifiedPlan_12
  · exact verifiedPlan_13
  · exact verifiedPlan_14
  · exact verifiedPlan_15
  · exact verifiedPlan_16
  · exact verifiedPlan_17
  · exact verifiedPlan_18
  · exact verifiedPlan_19
  · exact verifiedPlan_20
  · exact verifiedPlan_21
  · exact verifiedPlan_22
  · exact verifiedPlan_23
  · exact verifiedPlan_24
  · exact verifiedPlan_25
  · exact verifiedPlan_26
  · exact verifiedPlan_27
  · exact verifiedPlan_28
  · exact verifiedPlan_29
  · exact verifiedPlan_30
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
end ToroidalSide40Numeric
namespace ToroidalSide40Vectors
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide40Hist
open ToroidalSide40Profiles ToroidalSide40Numeric
abbrev K := Fin 40
theorem level_vanish {t : K → ℕ} {k : ℕ} (small : ∀ y,t y < k) :
    (level t k).card=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have equ := (mem_filter.mp hy).2
  exact (small y).ne equ
theorem old_at (t : K → ℕ) (r : List ℕ)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ t y)).toList.map t))
    (total : (∑ y,t y)=40) (ex : cost r=(level t 0).card)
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
theorem body_capacity (r : List ℕ) (A : K → Finset K) (v : K→K) (c : K)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ load A v y)).toList.map (load A v))) :
    (ix r A v c).sum ≤ cost r := by
  let q := r.headD 0-1
  let t := load A v
  let Src := (univ.filter (fun y=>2 ≤ t y)).filter (fun y=> c∈row A univ v y)
  have fibers (k : ℕ) : inc A v c (k+2)=(Src.filter (fun y=> t y-2=k)).card := by
    apply congrArg Finset.card
    ext y
    simp only [Src,inc,level,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨e,h⟩; exact ⟨⟨by change 2 ≤ load A v y; omega,h⟩,by change load A v y-2=k; omega⟩
    · rintro ⟨⟨b,h⟩,e⟩; exact ⟨by change t y=_; omega,h⟩
  calc
    _ = ∑ k∈range q, inc A v c (k+2) := tab_total _ _
    _ = (Src.filter (fun y=> t y-2∈range q)).card := by simp_rw [fibers]; apply sum_card_fiberwise_eq_card_filter
    _ ≤ Src.card := card_filter_le _ _
    _ ≤ _ := (card_filter_le _ _).trans (body_inc_bound t r order)
end ToroidalSide40Vectors
namespace ToroidalSide40Returned
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide40Hist ToroidalSide40Vectors
open ToroidalSide40Profiles
namespace N
export ToroidalSide40Numeric (body old own atLevels base after shape bounds score witness target Plan)
end N
abbrev K := Fin 40
def hitvec (q : ℕ) (f : K→ℕ) (S : Finset K) (t : K) :=
  tab q (fun k => hits (level f k) S t)
theorem base_at (r : List ℕ) (A : K → Finset K) (v : K→K) (c : K)
    (order : r.Perm ((univ.filter (fun y => 2 ≤ load A v y)).toList.map (load A v)))
    (total : (∑y, load A v y)=40) (ex : cost r=(level (load A v) 0).card)
    (pos : 1 ≤ r.headD 0) (cap : ∀y,load A v y ≤ r.headD 0) (k : ℕ) :
    (N.base r (A c).card (ix r A v c)).getD k 0=(level (ToroidalSide40Reshift.base A v c) k).card := by
  have ol := old_at _ r order total ex cap
  have ow := own_at r A v c pos cap
  have size : (N.old r).length=r.headD 0+1 := by
    simp only [ToroidalSide40Numeric.old,ToroidalSide40Numeric.body,List.length_append,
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
    unfold ToroidalSide40Numeric.atLevels
    simp_rw [hv]
    rw [←List.sum_toFinset _ nodup]
    exact hits_levels _ _ _ _
  have bU : N.atLevels M B=U.card := by
    unfold ToroidalSide40Numeric.atLevels
    simp_rw [base_ok]
    rw [←List.sum_toFinset _ nodup]
    exact card_levels _ _
  refine ⟨t,?_⟩
  change S.card*B.getD 0 0+40*b*N.atLevels M h ≤ 40*h.getD 0 0+S.card*b*N.atLevels M B
  rw [base_ok,hv,hU,bU]
  simpa only [Fintype.card_fin] using score
theorem physical_hits (f : K→ℕ) (S : Finset K) (t : K) (B : List ℕ) (sing : ℕ)
    (cover : ∀y,f y < B.length) (base_ok : ∀k,B.getD k 0=(level f k).card)
    (empty_hits : hits (level f 0) S t ≤ sing) :
    hitvec B.length f S t∈ToroidalSide40Numeric.vectors (N.bounds B sing) S.card := by
  have h := ToroidalSide40Numeric.mem_vectors_map (List.range B.length) (fun k=> hits (level f k) S t)
    (fun k=> if k=0 then min sing (B.getD k 0) else B.getD k 0) (by
      intro k hk
      have less : hits (level f k) S t ≤ B.getD k 0 := (card_filter_le _ _).trans (base_ok k).ge
      split
      · next eq => subst k; exact Nat.le_min.mpr ⟨empty_hits,less⟩
      · exact less)
  have mass : (hitvec B.length f S t).sum=S.card := (tab_total _ _).trans
    (hits_total _ _ _ _ (fun y => mem_range.mpr (cover y)))
  change hitvec B.length f S t ∈ ToroidalSide40Numeric.vectors (N.bounds B sing) (hitvec B.length f S t).sum at h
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
end ToroidalSide40Returned
namespace ToroidalSide40Reify
open Finset ToroidalSide40Reshift ToroidalSide40Hist
abbrev K := Fin 40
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
theorem shape_sorted (xs : List ℕ) : (ToroidalSide40Numeric.shape xs).Pairwise (·≥·) := expand_sorted xs _
theorem shape_order (xs : List ℕ) (t : K→ℕ) (ok : ∀k,xs.getD k 0=(level t k).card) :
    (ToroidalSide40Numeric.shape xs).Perm ((univ.filter (fun y=>2 ≤ t y)).toList.map t) := by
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
end ToroidalSide40Reify
namespace ToroidalSide40Numeric
open ToroidalSide40Counts ToroidalSide40Profiles
def Plan.fits (p : Plan) (cols rows : List ℕ) : Prop :=
  p.width=cols.length ∧ p.rows=rows ∧ (∀s∈cols, s∈p.sizes) ∧
  (cols.map p.limit).sum < p.demand
instance (p : Plan) (c r : List ℕ) : Decidable (p.fits c r) := by unfold Plan.fits; infer_instance
private def passes (c r : List ℕ) :=
  target c.length r || plans.any (fun p => decide (p.fits c r))
private theorem unpack {c r : List ℕ} (h : passes c r=true) :
    target c.length r=true ∨ ∃p∈plans, p.fits c r := by
  rcases Bool.or_eq_true_iff.mp h with ok | other
  · exact Or.inl ok
  · obtain ⟨p,hp,yes⟩ := List.any_eq_true.mp other
    exact Or.inr ⟨p,hp,of_decide_eq_true yes⟩
set_option maxRecDepth 32768 in
private theorem finite_cases :
    (peaks.all fun c => twelve.all (passes c))=true ∧
    (wide.all fun c => eleven.all (passes c))=true ∧
    ((List.range 8).all fun w => eleven.all (target w))=true ∧
    (eleven.all fun r => target 8 r || decide (r=[5,5,4]))=true := by decide +kernel
private def eight : Plan := plans[0]
private theorem eight_entry (s : ℕ) (lo : 2 ≤ s) (hi : s ≤ 40) :
    s∈eight.sizes ∧ 4*eight.limit s+1 ≤ s := by
  interval_cases s <;> decide +kernel
private theorem le_total {s : ℕ} {cs : List ℕ} (h : s∈cs) : s ≤ cs.sum := by
  induction cs with
  | nil => simp at h
  | cons a cs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · simp
    · have := ih h
      simp only [List.sum_cons]
      omega
private theorem scaled_total (cs : List ℕ) (limits : ∀s∈cs, 4*eight.limit s+1 ≤ s) :
    4*(cs.map eight.limit).sum+cs.length ≤ cs.sum := by
  induction cs with
  | nil => simp
  | cons s cs ih =>
    have := ih (fun k hk => limits k (by simp [hk]))
    have := limits s (by simp)
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega
theorem dispatch (c r : List ℕ) (cs : c.sum=40) (parts : ∀s∈c, 2 ≤ s)
    (small : ∀k∈r, 2 ≤ k) (sorted : r.Pairwise (·≥·)) (budget : cost r ≤ 12)
    (at11 : 11 ≤ cost r → c.length ≤ 8 ∨ c∈wide) (at12 : 12 ≤ cost r → c∈peaks) :
    target c.length r=true ∨ ∃p∈plans, p.fits c r := by
  obtain ⟨hs12,wide11,small11,eight11⟩ := finite_cases
  rcases classify r small sorted budget with safeR | ⟨ele,hr⟩ | ⟨twe,hr⟩
  · left
    simp [target,safeR]
  · rcases at11 (by omega) with width | col
    · by_cases narrow : c.length < 8
      · exact Or.inl (List.all_eq_true.mp (List.all_eq_true.mp small11 c.length
          (List.mem_range.mpr narrow)) r hr)
      have width8 : c.length=8 := by omega
      rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp eight11 r hr) with yes | other
      · exact Or.inl (width8 ▸ yes)
      have roweq := of_decide_eq_true other
      have entries (s : ℕ) (m : s∈c) := eight_entry s (parts s m) ((le_total m).trans_eq cs)
      have bound := scaled_total c (fun s hs => (entries s hs).2)
      have demand : eight.demand=10 := by decide
      right
      refine ⟨eight,by decide,?_,?_,fun s m => (entries s m).1,?_⟩
      · exact (by decide : eight.width=8).trans width8.symm
      · exact (by decide : eight.rows=[5,5,4]).trans roweq.symm
      · omega
    · exact unpack (List.all_eq_true.mp (List.all_eq_true.mp wide11 c col) r hr)
  · exact unpack (List.all_eq_true.mp (List.all_eq_true.mp hs12 c (at12 (by omega))) r hr)
end ToroidalSide40Numeric
namespace ToroidalSide40Physical
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence ToroidalSide40Hist
open ToroidalSide40Vectors ToroidalSide40Returned ToroidalSide40Reify ToroidalSide40Numeric
open ToroidalSide40Profiles
abbrev K := Fin 40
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
      (∑ c∈C, (ks.map (inc A v c)).sum)=(ks.map (fun k=> k*p.rows.count k)).sum := by
    induction ks with
    | nil => simp
    | cons k ks ih =>
      simp only [List.map_cons,List.sum_cons,sum_add_distrib]
      rw [ih (fun j hj=> yes j (by simp [hj])),column_sum A v C inside k,
        body_count _ _ order k (yes k (by simp))]
  by_contra! fail
  have upper := sum_le_sum (s:=C) (fun i hi=> fail i hi)
  rw [count _ (plan_rows p hp).2,←lim] at upper
  exact demand.not_ge upper
theorem of_plan (p : Plan) (hp : p∈plans) (A : K → Finset K) (v : K→K)
    (total : (∑y,load A v y)=40) (C : Finset K) (inside : ∀y,row A univ v y⊆C)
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
  let B := ToroidalSide40Numeric.base r s a
  let f := ToroidalSide40Reshift.base A v c
  have cap (y : K) : load A v y ≤ r.headD 0 := point_upper _ r order sorted (plan_rows p hp).1 _
  have pos : 1 ≤ r.headD 0 := by
    obtain ⟨a,l,e⟩ := List.exists_cons_of_ne_nil (plan_rows p hp).1
    have mem := order.mem_iff.mp (e ▸ List.mem_cons_self : a∈p.rows)
    obtain ⟨y,hy,h⟩ := List.mem_map.mp mem
    have := (mem_filter.mp (mem_toList.mp hy)).2
    change 1 ≤ p.rows.headD 0; rw [e]; change 1 ≤ a; omega
  have full : s=inc A v c 1+a.sum := incidence_mass r A v c pos cap
  have own (k : ℕ) : (ToroidalSide40Numeric.own s a).getD k 0=inc A v c k := own_at r A v c pos cap k
  have single : (level (load A v) 1).card=40-r.sum := singles_count _ r order total
  have lower := singleton_capacity A v c opt
  simp only [Fintype.card_fin] at lower
  have inc1 : inc A v c 1 ≤ 40-r.sum := (inc_le A v c 1).trans_eq single
  have body : a.sum ≤ cost r := body_capacity r A v c order
  have eligible : eligible p s a := by
    refine ⟨by omega,?_,?_,?_,?_⟩
    · change s-a.sum ≤ 40-r.sum; omega
    · change s-cost r ≤ s-a.sum; omega
    · rw [show s-a.sum=inc A v c 1 by omega,ex]; exact lower
    · change p.limit s < (p.watch.map (fun k => (ToroidalSide40Numeric.own s a).getD k 0)).sum
      simp only [own]; exact high
  have accepted := local_shift p hp s colmem a (ix_allowed r A v c order) eligible
  have B_at (k : ℕ) : B.getD k 0=(level f k).card := base_at r A v c order total ex pos cap k
  have Bwide : B.length=r.headD 0+1 := by
    simp only [B,ToroidalSide40Numeric.base,ToroidalSide40Numeric.old,ToroidalSide40Numeric.body,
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
end ToroidalSide40Physical
namespace ToroidalSide40Physical
open Finset ToroidalSmallColumns ToroidalSide40Reshift ToroidalSide40Incidence
open ToroidalSide40Profiles ToroidalSide40Numeric ToroidalSide40Counts
theorem arrange (A : K → Finset K) (mass : (∑ i,(A i).card)=40)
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
  obtain ⟨o,c,op,cp,maxBound,at11,at12⟩ := ToroidalSide40Counts.choose sizes sum two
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
  have rowsum : (∑ y,load A v y)=40 := (row_sum A univ v).trans mass
  obtain ⟨r,order,small,sorted,ex⟩ := ToroidalProfilePacking.summarize (load A v) rowsum
  change cost r=holes v at ex
  change holes v ≤ bound o at fbound
  have width : c.length=C.card := by simpa [sizes] using cp.length_eq
  have dispatch := dispatch c r (cp.sum_eq.trans sum)
    (fun k hk=> two k (cp.mem_iff.mp hk)) small sorted (by omega)
    (fun h=> at11 (by omega)) (fun h=> at12 (by omega))
  rcases dispatch with direct | ⟨p,hp,fit⟩
  · exact ⟨v,r,order,sorted,width ▸ direct,inside v⟩
  · have same := fit.2.1
    obtain ⟨w,r',ord,pw,accept⟩ := of_plan p hp A v rowsum C (inside v) c cp
      (show p.fits c p.rows by rw [same]; exact fit) (same.symm ▸ order) (same.symm ▸ sorted) (same.symm ▸ ex) optimal
    exact ⟨w,r',ord,pw,width ▸ accept,inside w⟩
end ToroidalSide40Physical
namespace ToroidalSide40Packing
open Finset ToroidalThreeHorizontal ToroidalSide35Difference Fin.NatCast
abbrev K := Fin 40
def res (a : K) : Fin 4 := ⟨a.val%4,Nat.mod_lt _ (by decide)⟩
def high (d : K) := ∃ k : K, k*d=4
def five (d : K) := Function.Injective (fun k : Fin 5 => (k.val : K)*d)
def hits (F : Finset K) (a : Fin 4) := ∃x∈F, res x=a
private theorem res_add : ∀ a b : K, res (a+b)=res a+res b := by decide +kernel
private theorem res_sub : ∀ a b : K, res (a-b)=res a-res b := by decide +kernel
private theorem same_res : ∀ x y : K, res x=res y → ∃ k : K, y=x+k*4 := by decide +kernel
private theorem class_card : ∀ a : Fin 4, (univ.filter (fun x : K => res x=a)).card=10 := by decide +kernel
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
theorem any_shift (F A : Finset K) (bound : (diff F A).card<40) : ∃ u, Disjoint F (shift A u) := by
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card (by simpa using bound : (diff F A).card < (univ : Finset K).card)
  exact ⟨u,avoid hu⟩
def linked (F : Finset K) (d : K) := ∃ x∈F, x+d∈F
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
theorem link_two (A B : Finset K) (a : A.card=2) (b : B.card=2) (d : K) (big : five d) :
    ∃ u, Disjoint A (shift B u) ∧ ∃ x∈A, x+d∈shift B u := by
  apply link_of_boundary
  by_contra! stable
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < B.card by omega)
  have st := walk stable (member.mpr ⟨x,hx,y,hy,rfl⟩)
  let f (k : Fin 5) : diff A B := ⟨x-y+(k.val : K)*d,st (k.val : K)⟩
  have fi : Function.Injective f := by
    intro u v eq
    exact big (add_left_cancel (congrArg Subtype.val eq))
  have bound := Fintype.card_le_of_injective f fi
  simp only [Fintype.card_fin,Fintype.card_coe] at bound
  have size := diff_le A B
  rw [a,b] at size
  omega
theorem link_into (F A : Finset K) (ha : A.card=2) (room : F.card ≤ 19) (all : ∀ a, hits F a)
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
theorem hit_class (F A : Finset K) (ha : A.card=2) (room : F.card ≤ 8) (r : Fin 4) :
    ∃ u, Disjoint F (shift A u) ∧ hits (F∪shift A u) r := by
  classical
  by_cases met : hits F r
  · obtain ⟨u,hu⟩ := any_shift F A (by have := diff_le F A; rw [ha] at this; omega)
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
end ToroidalSide40Packing
namespace ToroidalSide40Packing
open Finset ToroidalThreeHorizontal ToroidalSide35Difference
variable {I : Type*} [DecidableEq I] {R : I → Finset K}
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
theorem grow (p : Pack R) (pool : Finset I) (sub : p.rows⊆pool)
    (pairs : ∀ i∈pool, i∉p.rows → (R i).card=2) (L : ℕ) (room : p.rows.card+L ≤ pool.card)
    (small : p.occupied.card+2*L ≤ 21) (all : ∀ r, hits p.occupied r)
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
end ToroidalSide40Packing
namespace ToroidalSide40Packing
open Finset ToroidalThreeHorizontal ToroidalSide35Difference
variable {I : Type*} [DecidableEq I] {R : I → Finset K}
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
theorem triple_high (R : I → Finset K) (s : Finset I) (t c : I) (ht : t∈s) (hc : c∈s) (ne : t≠c)
    (ct : s.card=11) (ts : (R t).card=3) (pairs : ∀i∈s, i≠t → (R i).card=2)
    (a b : K) (ha : a∈R c) (hb : b∈R c) (large : high (b-a)) :
    ∃ h : I → K, ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  let pool := s.erase c
  have pc : pool.card=10 := by simp [pool,hc,ct]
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
  obtain ⟨w,_,lim,num,_,_,bound⟩ := grow q pool sub pair' 6 (by omega) (by omega) full (R c) cc a b (b-a) ha hb rfl large
  have prior := diff_le q.occupied (R c)
  rw [cc] at prior
  obtain ⟨u,ok⟩ := any_shift w.occupied (R c) (by omega)
  have fresh : c∉w.rows := fun h => (mem_erase.mp (lim h)).1 rfl
  let last := w.put c fresh u ok
  apply close_pack last s (insert_subset hc (lim.trans (erase_subset _ _)))
  change s.card ≤ (insert c w.rows).card
  rw [card_insert_of_notMem fresh]; omega
theorem pairs_high (R : I → Finset K) (s : Finset I) (c d : I) (hc : c∈s) (hd : d∈s) (cd : c≠d)
    (ct : s.card=12) (pairs : ∀i∈s, (R i).card=2)
    (a b e f : K) (ha : a∈R c) (hb : b∈R c) (he : e∈R d) (hf : f∈R d) (ef : e≠f)
    (large : high (b-a)) (largeD : five (f-e)) :
    ∃ h : I → K, ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  let pool := (s.erase c).erase d
  have ds : d∈s.erase c := mem_erase.mpr ⟨cd.symm,hd⟩
  have pc : pool.card=10 := by simp [pool,ds,ct,hc]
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
  obtain ⟨y,_,ys,yn,yold,ym,bound⟩ := grow w pool ws (fun k h _ => pair k h) 5 (by omega) (by omega) full (R c) (pairs c hc) a b (b-a) ha hb rfl large
  have link : linked y.occupied (f-e) := ⟨x,yold (wold (mem_union_left _ hx)),yold (wold (mem_union_right _ xf))⟩
  have available := already_linked y.occupied (R d) e f (f-e) he hf ef rfl link
  rw [pairs d hd] at available
  obtain ⟨uD,okD⟩ := any_shift y.occupied (R d) (by omega)
  have newD : d∉y.rows := fun h => (mem_erase.mp (ys h)).1 rfl
  let before := y.put d newD uD okD
  have prior := diff_le w.occupied (R c)
  rw [pairs c hc] at prior
  have delta : (diff (shift (R d) uD) (R c)).card ≤ 4 := (diff_le _ _).trans_eq (by simp [shift,pairs _ hc,pairs _ hd])
  have lastBound := add_forbidden y.occupied (shift (R d) uD) (R c)
  obtain ⟨uC,okC⟩ := any_shift before.occupied (R c) (by change (diff (y.occupied∪shift (R d) uD) (R c)).card<40; omega)
  have bs : before.rows⊆s.erase c := insert_subset ds (ys.trans (erase_subset _ _))
  have newC : c∉before.rows := fun h => (mem_erase.mp (bs h)).1 rfl
  let last := before.put c newC uC okC
  apply close_pack last s (insert_subset hc (bs.trans (erase_subset _ _)))
  change s.card ≤ (insert c before.rows).card
  rw [card_insert_of_notMem newC]
  change s.card ≤ (insert d y.rows).card+1
  rw [card_insert_of_notMem newD]; omega
end ToroidalSide40Packing
namespace ToroidalSide40Packing
open Finset ToroidalThreeHorizontal Fin.NatCast
variable {I : Type*} [DecidableEq I]
def lowd : Fin 6 → K := ![5,8,10,15,16,20]
instance (d : K) : Decidable (high d) := inferInstanceAs (Decidable (∃ k : K, k*d=4))
instance (d : K) : Decidable (five d) := inferInstanceAs (Decidable (Function.Injective (fun k : Fin 5 => (k.val : K)*d)))
theorem low_class : ∀ d : K, d≠0 → d.val ≤ 20 → ¬high d → ∃j, d=lowd j := by decide +kernel
theorem small_class : ∀ d : K, d≠0 → d.val ≤ 20 → ¬five d → d=10 ∨ d=20 := by decide +kernel
private theorem orient : ∀ x y : K, x≠y → (y-x).val ≤ 20 ∨ (x-y).val ≤ 20 := by decide +kernel
theorem normalize_one (A : Finset K) (pair : A.card=2) : ∃ d v : K, d≠0 ∧ d.val ≤ 20 ∧ shift A v={0,d} := by
  obtain ⟨x,y,ne,eq⟩ := card_eq_two.mp pair
  rcases orient x y ne with up|down
  · exact ⟨y-x,-x,sub_ne_zero.mpr ne.symm,up,by simp [eq,shift,sub_eq_add_neg]⟩
  · exact ⟨x-y,-y,sub_ne_zero.mpr ne,down,by simp [eq,shift,sub_eq_add_neg,pair_comm]⟩
theorem normalize (R : I → Finset K) (s : Finset I) (pair : ∀i∈s, (R i).card=2) :
    ∃ d v : I → K, (∀i∈s, d i≠0 ∧ (d i).val ≤ 20 ∧ shift (R i) (v i)={0,d i}) ∧ ∀i∉s, v i=0 := by
  classical
  have each (i : I) : ∃ d v : K, (i∈s → d≠0 ∧ d.val ≤ 20 ∧ shift (R i) v={0,d}) ∧ (i∉s → v=0) := by
    by_cases hi : i∈s
    · obtain ⟨d,v,ok⟩ := normalize_one _ (pair i hi)
      exact ⟨d,v,fun _ => ok,fun e => (e hi).elim⟩
    · exact ⟨0,0,fun h => (hi h).elim,fun _ => rfl⟩
  choose d v valid using each
  exact ⟨d,v,fun i h => (valid i).1 h,fun i h => (valid i).2 h⟩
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
theorem repeated (R : K → Finset K) (s : Finset K) (d : K) (old : Finset K) (sub : old⊆s)
    (same : ∀ i∈old, R i={0,d}) (pairs : ∀i∈s, (R i).card=2) (F : Finset K)
    (slots : 3*(s.card+F.card) ≤ 40) (space : 2*F.card+2*s.card+2*(s.card-old.card) ≤ 40) :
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
end ToroidalSide40Packing
namespace ToroidalSide40Packing
open Finset ToroidalThreeHorizontal
variable {I : Type*} [DecidableEq I]
private def starts3 : Fin 6 → Fin 3 → K := ![![9,34,28],![0,13,18],![2,27,19],![10,30,17],![15,22,35],![16,4,23]]
private def starts2 : Fin 6 → Fin 2 → K := ![![17,16],![25,20],![37,3],![12,31],![26,14],![9,15]]
private def cells {m : ℕ} (start : Fin 6 → Fin m → K) (j : Fin 6) (k : Fin m) : Finset K := {start j k,start j k+lowd j}
private theorem sep3 : ∀i k j l, (i,k)≠(j,l) → Disjoint (cells starts3 i k) (cells starts3 j l) := by decide +kernel
private theorem sep2 : ∀i k j l, (i,k)≠(j,l) → Disjoint (cells starts2 i k) (cells starts2 j l) := by decide +kernel
private def hole (x : K) : Bool := Nat.testBit 914853989683 x.val
private theorem empty_holes : ∀i k x, x∈cells starts2 i k → hole x=false := by decide +kernel
private theorem three_holes : ∀a b : K, ∃z : K, hole z=true ∧ hole (a+z)=true ∧ hole (b+z)=true := by decide +kernel
theorem fits_holes (T : Finset K) (tc : T.card=3) : ∃u : K, ∀ x∈shift T u, hole x=true := by
  obtain ⟨a,b,c,_,_,_,shape⟩ := card_eq_three.mp tc
  obtain ⟨z,h1,h2,h3⟩ := three_holes (b-a) (c-a)
  refine ⟨z-a,?_⟩
  intro x hx
  obtain ⟨v,mv,hat⟩ := mem_map.mp hx
  change v+(z-a)=x at hat
  rw [shape] at mv
  simp only [mem_insert,mem_singleton] at mv
  rcases mv with av|bv|cv
  · have e : x=z := by rw [←hat,av]; abel
    simpa only [e] using h1
  · have e : x=(b-a)+z := by rw [←hat,bv]; abel
    simpa only [e] using h2
  · have e : x=(c-a)+z := by rw [←hat,cv]; abel
    simpa only [e] using h3
private theorem assign (R : I→Finset K) (s : Finset I) (d : I→K)
    (normal : ∀i∈s, R i={0,d i}) (low : ∀i∈s, ∃j : Fin 6, d i=lowd j)
    (m : ℕ) (pos : 0 < m) (freq : ∀j, (s.filter (fun i => d i=lowd j)).card ≤ m)
    (start : Fin 6→Fin m→K) (sep : ∀i k j l, (i,k)≠(j,l) → Disjoint (cells start i k) (cells start j l))
    (F : Finset K) (free : ∀j k, Disjoint (cells start j k) F) :
    ∃ h : I→K, (∀i∈s,Disjoint (shift (R i) (h i)) F) ∧ ∀i∈s,∀j∈s,i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  let bin (j : Fin 6) := s.filter (fun i => d i=lowd j)
  let slot (j : Fin 6) (i : I) : Fin m := if hi : i∈bin j then Fin.castLE (freq j) ((bin j).equivFin ⟨i,hi⟩) else ⟨0,pos⟩
  have inj (j) (i l : I) (hi : i∈bin j) (hl : l∈bin j) (eq : slot j i=slot j l) : i=l := by
    have count := congrArg Fin.val eq
    simp only [slot,hi,hl,dif_pos,Fin.val_castLE] at count
    exact congrArg Subtype.val ((bin j).equivFin.injective (Fin.ext count))
  let kind (i : I) := if hi : i∈s then (low i hi).choose else 0
  have key (i) (hi:i∈s) : d i=lowd (kind i) := by simpa [kind,hi] using (low i hi).choose_spec
  let h (i : I) := start (kind i) (slot (kind i) i)
  have placed (i) (hi:i∈s) : shift (R i) (h i)=cells start (kind i) (slot (kind i) i) := by
    rw [normal i hi,key i hi]; simp [shift,cells,h,add_comm]
  refine ⟨h,fun i hi => (placed i hi) ▸ free _ _,?_⟩
  intro i hi j hj ne
  rw [placed i hi,placed j hj]
  apply sep
  intro equality
  have k := congrArg Prod.fst equality
  have q := congrArg Prod.snd equality
  change kind i=kind j at k
  change slot (kind i) i=slot (kind j) j at q
  rw [←k] at q
  exact ne (inj _ _ _ (mem_filter.mpr ⟨hi,key i hi⟩) (mem_filter.mpr ⟨hj,k ▸ key j hj⟩) q)
theorem low_twelve (R : I→Finset K) (s : Finset I) (d : I→K)
    (normal : ∀i∈s, R i={0,d i}) (low : ∀i∈s, ∃j : Fin 6, d i=lowd j)
    (freq : ∀j, (s.filter (fun i => d i=lowd j)).card ≤ 3) : joint R s := by
  obtain ⟨h,_,sep⟩ := assign R s d normal low 3 (by decide) freq starts3 sep3 ∅ (by simp)
  exact ⟨h,sep⟩
theorem low_with_triple (R : I→Finset K) (s : Finset I) (d : I→K)
    (normal : ∀i∈s, R i={0,d i}) (low : ∀i∈s, ∃j : Fin 6, d i=lowd j)
    (freq : ∀j, (s.filter (fun i => d i=lowd j)).card ≤ 2) (T : Finset K) (tc : T.card=3) :
    ∃u : K, ∃ h : I→K, (∀i∈s, Disjoint (shift (R i) (h i)) (shift T u)) ∧
    ∀i∈s, ∀j∈s, i≠j→Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  obtain ⟨u,holes⟩ := fits_holes T tc
  refine ⟨u,assign R s d normal low 2 (by decide) freq starts2 sep2 (shift T u) ?_⟩
  intro j k
  apply disjoint_left.mpr
  intro x hx h
  have one := holes x h
  have zero := empty_holes j k x hx
  simp [one] at zero
end ToroidalSide40Packing
namespace ToroidalSide40Packing
open Finset ToroidalThreeHorizontal
private theorem zero_mem {A : Finset K} {d : K} (h : A={0,d}) : 0∈A := by simp [h]
private theorem end_mem {A : Finset K} {d : K} (h : A={0,d}) : d∈A := by simp [h]
theorem of_pairs (R : K→Finset K) (s : Finset K) (cs : s.card=12) (pairs : ∀i∈s, (R i).card=2) : joint R s := by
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
    obtain ⟨h,_,ok⟩ := repeated N s x old (filter_subset _ _) (fun i hi => (norm i (mem_filter.mp hi).1).trans (by rw [(mem_filter.mp hi).2])) pairN ∅ (by simp [cs]) (by simp only [card_empty,cs]; change 4 ≤ old.card at many; omega)
    exact ⟨h,ok⟩
  push Not at freq
  by_cases big : ∃c∈s, high (d c)
  · obtain ⟨c,hc,hbig⟩ := big
    have existsD : ∃j∈s.erase c, five (d j) := by
      by_contra! none
      have cover : s.erase c ⊆ (s.filter (fun i => d i=10))∪(s.filter (fun i => d i=20)) := by
        intro i hi
        have hs := mem_of_mem_erase hi
        rcases small_class (d i) (normal i hs).1 (normal i hs).2.1 (none i hi) with e|e
        · exact mem_union_left _ (mem_filter.mpr ⟨hs,e⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hs,e⟩)
      have bound := (card_le_card cover).trans (card_union_le _ _)
      rw [card_erase_of_mem hc,cs] at bound
      have x := freq 10; have y := freq 20; omega
    obtain ⟨j,hj,large⟩ := existsD
    have hj' := mem_of_mem_erase hj
    refine pairs_high N s c j hc hj' (mem_erase.mp hj).1.symm cs pairN 0 (d c) 0 (d j) (zero_mem (norm c hc)) (end_mem (norm c hc)) (zero_mem (norm j hj')) (end_mem (norm j hj')) (normal j hj').1.symm ?_ ?_
    · simpa using hbig
    · simpa using large
  · push Not at big
    exact low_twelve N s d norm (fun i hi => low_class (d i) (normal i hi).1 (normal i hi).2.1 (big i hi)) (fun j => by have := freq (lowd j); omega)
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
theorem of_triple_pairs (R : K→Finset K) (s : Finset K) (t : K) (ht : t∈s) (cs : s.card=11) (tc : (R t).card=3)
    (pairs : ∀i∈s, i≠t → (R i).card=2) : joint R s := by
  classical
  let pool := s.erase t
  have pc : pool.card=10 := by simp [pool,ht,cs]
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
    obtain ⟨h,clear,sep⟩ := repeated N pool x old (filter_subset _ _) (fun i hi => (norm i (mem_filter.mp hi).1).trans (by rw [(mem_filter.mp hi).2])) pairN (N t) (by omega) (by change 3 ≤ old.card at many; omega)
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
    exact triple_high N s t c ht (mem_erase.mp hc).2 (mem_erase.mp hc).1.symm cs tN (fun i hi ne => pairN i (mem_erase.mpr ⟨ne,hi⟩)) 0 (d c) (zero_mem (norm c hc)) (end_mem (norm c hc)) (by simpa using hbig)
  · push Not at big
    obtain ⟨u,h,clear,sep⟩ := low_with_triple N pool d norm (fun i hi => low_class (d i) (normal i hi).1 (normal i hi).2.1 (big i hi)) (fun j => by have := freq (lowd j); omega) (N t) tN
    exact add_one N s t ht u h clear sep
end ToroidalSide40Packing
namespace ToroidalSide40Pad
open Finset ToroidalThreeHorizontal ToroidalSide40Packing
abbrev K := Fin 40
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
  choose Q cover sub size using fun i=> exists_subsuperset_card_eq (fit i).1 (fit i).2 (hi i)
  exact ⟨Q,fun i h=> by simpa [L,h] using cover i,sub,size⟩
private theorem partial_pairs (R : K→Finset K) (s : Finset K) (size : s.card ≤ 12)
    (small : ∀i∈s,(R i).card ≤ 2) : joint R s := by
  obtain ⟨T,sub,_,card⟩ := exists_subsuperset_card_eq (subset_univ s) size
    (by decide : 12≤(univ : Finset K).card)
  obtain ⟨Q,incl,_,sizes⟩ := extend R s univ (fun _=>2) (fun i _=> subset_univ _) small (fun _=> by decide)
  exact shrink R Q s T sub incl (of_pairs Q T card (fun i _=> sizes i))
private theorem count_order (R : K→Finset K) (s : Finset K) (r : List ℕ)
    (order : r.Perm (s.toList.map (fun i=>(R i).card))) (k : ℕ) :
    r.count k=(s.filter (fun i=>(R i).card=k)).card := by
  rw [←show (s.toList.toFinset.filter (fun i=>(R i).card=k)).card=(s.filter (fun i=>(R i).card=k)).card by simp,
    s.nodup_toList.card_eq_countP,order.count_eq]
  simp [List.count,List.countP_map,Function.comp_def,Bool.beq_eq_decide_eq]
theorem pairs_profile (R : K→Finset K) (s : Finset K) (r : List ℕ)
    (order : r.Perm (s.toList.map (fun i=>(R i).card)))
    (cap : r.length ≤ 12) (small : r.all (·≤2)) : joint R s := by
  have len := order.length_eq
  simp only [List.length_map,length_toList] at len
  apply partial_pairs R s (by omega)
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp small _ (order.mem_iff.mpr
    (List.mem_map.mpr ⟨i,mem_toList.mpr hi,rfl⟩)))
theorem mixed_profile (R : K→Finset K) (s : Finset K) (r : List ℕ)
    (order : r.Perm (s.toList.map (fun i=>(R i).card)))
    (cap : r.length ≤ 11) (small : r.all (·≤3)) (ones : r.length ≤ r.count 2+1) : joint R s := by
  classical
  have len := order.length_eq
  simp only [List.length_map,length_toList] at len
  by_cases pairs : ∀i∈s,(R i).card ≤ 2
  · exact partial_pairs R s (by omega) pairs
  push_neg at pairs
  obtain ⟨a,ha,large⟩ := pairs
  let good := s.filter (fun i=>(R i).card=2)
  have n := count_order R s r order 2
  change r.count 2=good.card at n
  have subgood : good⊆s := filter_subset _ _
  have card := card_sdiff_add_card_eq_card subgood
  have rare : (s\good).card ≤ 1 := by omega
  have outside : a∈s\good := mem_sdiff.mpr ⟨ha,fun z=> large.ne' (mem_filter.mp z).2⟩
  let sz (i : K) := if i=a then 3 else 2
  have fit (i : K) (hi : i∈s) : (R i).card ≤ sz i := by
    by_cases eq : i=a
    · simpa [sz,eq] using of_decide_eq_true (List.all_eq_true.mp small _ (order.mem_iff.mpr
        (List.mem_map.mpr ⟨i,mem_toList.mpr hi,rfl⟩)))
    · have goodi : i∈good := by
        by_contra no
        exact eq (card_le_one.mp rare _ (mem_sdiff.mpr ⟨hi,no⟩) _ outside)
      simp [sz,eq,(mem_filter.mp goodi).2]
  obtain ⟨T,inc,_,size⟩ := exists_subsuperset_card_eq (subset_univ s) (by omega : s.card ≤ 11)
    (by decide : 11≤(univ:Finset K).card)
  obtain ⟨Q,incl,_,sizes⟩ := extend R s univ sz (fun i _=> subset_univ _) fit
    (fun i=> by unfold sz; split <;> decide)
  exact shrink R Q s T inc incl (of_triple_pairs Q T a (inc ha) size (by simpa [sz] using sizes a)
    (fun i _ ne=> by simpa [sz,ne] using sizes i))
theorem six_profile
    (place : ∀ (C : Finset K) (R : Fin 6→Finset K), C.card ≤ 5 → (∀i,R i⊆C) →
      (∀i,(R i).card ≤ 3) → ∃ h : Fin 6→K, ∀i j,i≠j →
        Disjoint (shift (R i) (h i)) (shift (R j) (h j)))
    (R : K→Finset K) (s C : Finset K) (r : List ℕ)
    (order : r.Perm (s.toList.map (fun i=>(R i).card)))
    (inside : ∀i∈s,R i⊆C) (width : C.card ≤ 5) (cap : r.length ≤ 6) (small : r.all (·≤3)) :
    joint R s := by
  classical
  have len := order.length_eq
  simp only [List.length_map,length_toList] at len
  obtain ⟨T,sub,_,six⟩ := exists_subsuperset_card_eq (subset_univ s) (by omega : s.card ≤ 6)
    (by decide : 6≤(univ : Finset K).card)
  let e := T.equivFinOfCardEq six
  let Q (j : Fin 6) := if (e.symm j).val∈s then R (e.symm j).val else ∅
  have properties (j : Fin 6) : Q j⊆C ∧ (Q j).card ≤ 3 := by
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
  have apart := sep (e a) (e b) (fun eq=> ne (congrArg Subtype.val (e.injective eq)))
  simpa [Q,w,a,b,hi,hj,sub hi,sub hj] using apart
end ToroidalSide40Pad
namespace ToroidalSide40Horizontal
open Finset ToroidalSide35Difference ToroidalThreeHorizontal ToroidalSide40Numeric
abbrev K := Fin 40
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
    (safe : ToroidalSide40Profiles.safe prior.sum todo=true) : shared w prior todo=true := by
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
end ToroidalSide40Horizontal
namespace ToroidalSide40Packing
open Finset ToroidalThreeHorizontal ToroidalSide35Difference Fin.NatCast
private theorem scalar : ∀(k : Fin 5) (a : K), k.val • a=(k.val:K)*a := by decide +kernel
theorem two_five (F A B : Finset K) (fa : F.card ≤ 18) (ca : A.card=2) (cb : B.card=2)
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
    let h (k : Fin 5) : H := ⟨(k.val:K)*(y-x),by rw [←scalar]; exact H.nsmul_mem inside k.val⟩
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
private theorem three_mixed (F A B C : Finset K) (room : F.card ≤ 16) (a : A.card=2) (b : B.card=2) (c : C.card=2)
    (d : K) (shape : C={0,d}) (big : five d) : threeFit F A B C := by
  obtain ⟨u,au⟩ := any_shift F A (by have := diff_le F A; rw [a] at this; omega)
  let G := F∪shift A u
  have cap : G.card ≤ 18 := by
    change (F∪shift A u).card ≤ 18
    rw [card_union_of_disjoint au]
    have sz : (shift A u).card=2 := by simp [shift,a]
    omega
  obtain ⟨w,v,cg,bg,apart⟩ := two_five G C B cap c b 0 d (by simp [shape]) (by simp [shape]) (by simpa using big)
  obtain ⟨fc,ac⟩ := disjoint_union_left.mp cg
  obtain ⟨fb,ab⟩ := disjoint_union_left.mp bg
  exact ⟨u,v,w,au,fb,fc,ab,ac,apart.symm⟩
private theorem three_equal (F A B C : Finset K) (room : F.card ≤ 16) (a : A.card=2) (b : B.card=2) (c : C.card=2)
    (d : K) (ne : d≠0) (shapeA : A={0,d}) (shapeC : C={0,d}) : threeFit F A B C := by
  obtain ⟨u,au⟩ := any_shift F A (by have := diff_le F A; rw [a] at this; omega)
  let G := F∪shift A u
  have cap : G.card ≤ 18 := by
    change (F∪shift A u).card ≤ 18
    rw [card_union_of_disjoint au]
    have sz : (shift A u).card=2 := by simp [shift,a]
    omega
  obtain ⟨v,bv⟩ := any_shift G B (by have := diff_le G B; rw [b] at this; omega)
  let H := G∪shift B v
  have size : H.card ≤ 20 := by
    change (G∪shift B v).card ≤ 20
    rw [card_union_of_disjoint bv]
    have sz : (shift B v).card=2 := by simp [shift,b]
    omega
  have contain : shift A u⊆H := (subset_union_right (s₁:=F)).trans (subset_union_left (s₂:=shift B v))
  have link : linked H d := by
    refine ⟨u,contain (mem_map.mpr ⟨0,by simp [shapeA],by change 0+u=u; simp⟩),contain (mem_map.mpr ⟨d,by simp [shapeA],?_⟩)⟩
    change d+u=u+d; exact add_comm ..
  have tight := already_linked H C 0 d d (by simp [shapeC]) (by simp [shapeC]) ne.symm (by simp) link
  rw [c] at tight
  obtain ⟨w,cw⟩ := any_shift H C (by omega)
  obtain ⟨cg,bc⟩ := disjoint_union_left.mp cw
  obtain ⟨fc,ac⟩ := disjoint_union_left.mp cg
  obtain ⟨fb,ab⟩ := disjoint_union_left.mp bv
  exact ⟨u,v,w,au,fb,fc,ab,ac,bc⟩
theorem last_three (F A B C : Finset K) (room : F.card ≤ 16) (a : A.card=2) (b : B.card=2) (c : C.card=2) : threeFit F A B C := by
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
theorem append_three {I : Type*} [DecidableEq I] (R : I→Finset K) (old : Finset I) (i j k : I)
    (fi : i∉old) (fj : j∉old) (fk : k∉old) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (ci : (R i).card=2) (cj : (R j).card=2) (ck : (R k).card=2)
    (cap : (∑a∈old, (R a).card) ≤ 16) (prev : joint R old) : joint R (insert i (insert j (insert k old))) := by
  classical
  obtain ⟨h,apart⟩ := prev
  let F := old.biUnion (fun a => shift (R a) (h a))
  let p : Pack R := ⟨old,F,h,fun a ha _ hx => mem_biUnion.mpr ⟨a,ha,hx⟩,apart⟩
  have size : F.card ≤ 16 := (by simpa [F,shift] using (card_biUnion_le (s:=old) (t:=fun a => shift (R a) (h a))) : F.card≤∑a∈old,(R a).card).trans cap
  obtain ⟨u,v,w,fc,fb,fa,cb,ca,ba⟩ := last_three F (R k) (R j) (R i) size ck cj ci
  let p₁ := p.put k fk u fc
  have freshJ : j∉p₁.rows := by change j∉insert k old; simp [jk,fj]
  let p₂ := p₁.put j freshJ v (disjoint_union_left.mpr ⟨fb,cb⟩)
  have freshI : i∉p₂.rows := by change i∉insert j (insert k old); simp [ij,ik,fi]
  let p₃ := p₂.put i freshI w (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨fa,ca⟩,ba⟩)
  exact ⟨p₃.move,p₃.apart⟩
end ToroidalSide40Packing
namespace ToroidalSide40Horizontal
open Finset ToroidalSide40Numeric
theorem from_tail (R : K→Finset K) (C : Finset K) (w : ℕ) (width : C.card ≤ w)
    (ids : List K) (r : List ℕ) (sizes : r=ids.map (fun i => (R i).card)) (nd : ids.Nodup)
    (inside : ∀i∈ids, R i⊆C) (sorted : r.Pairwise (· ≥ ·)) (small : ∀x∈r,2 ≤ x)
    (count : 3 ≤ r.count 2) (mass : r.sum ≤ 22) (budget : shared w [] (r.take (r.length-2))=true) : Placed R ids.toFinset := by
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
  have placedPrefix : ToroidalSide40Packing.joint R pre.toFinset := ⟨h,fun x hx y hy n => ok x (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hx))) y (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hy))) n⟩
  have fresh (x) (hx:x∈[i,j,k]) : x∉pre.toFinset := fun h => cross _ (List.mem_toFinset.mp h) _ hx rfl
  have caps : (∑x∈pre.toFinset,(R x).card) ≤ 16 := by
    rw [List.sum_toFinset _ np]; change (pre.map f).sum ≤ 16
    rw [rows] at mass; simp [a,b,c] at mass; omega
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nn
  have packed := ToroidalSide40Packing.append_three R pre.toFinset i j k (fresh i (by simp)) (fresh j (by simp)) (fresh k (by simp)) nn.1.1 nn.1.2 nn.2.1 a b c caps placedPrefix
  have eq : ids.toFinset=insert i (insert j (insert k pre.toFinset)) := by ext z; simp [full]
  rw [eq]
  exact packed
end ToroidalSide40Horizontal
namespace ToroidalSide40Horizontal
open Finset ToroidalThreeHorizontal ToroidalSide35Difference ToroidalSide40Numeric
variable {I : Type*} [DecidableEq I]
private theorem offsets (A B P Q : Finset K) (a : A.card=3) (b : B.card=3)
    (p : P.card=9) (q : Q.card=9) :
    ∃ u∈P, ∃ v∈Q, Disjoint (shift A u) (shift B v) := by
  have small : (diff B A).card ≤ 9 := by
    simpa only [diff,card_product,b,a] using card_image_le (s:=B×ˢA) (f:=fun z => z.1-z.2)
  have large : 9 < (diff P Q).card := by
    by_contra! le
    obtain ⟨H,_,lo,hi⟩ := difference_subgroup_budget (u:=9) p q (by decide) (by decide) (by decide) le
    have card : Nat.card H=9 := by omega
    have dvd := H.card_addSubgroup_dvd_card
    rw [card,Nat.card_eq_fintype_card (α:=K),Fintype.card_fin] at dvd
    exact (by decide : ¬9∣40) dvd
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
private theorem append_two (R : I → Finset K) (s : Finset I) (i j : I)
    (fi : i∉s) (fj : j∉s) (ne : i≠j) (a : (R i).card=3) (b : (R j).card=3)
    (C : Finset K) (width : C.card ≤ 5) (ci : R i⊆C) (cj : R j⊆C) (inside : ∀ x∈s,R x⊆C)
    (bound : (∑ x∈s,bill 5 3 (R x).card) ≤ 31) (initial : Placed R s) :
    Placed R (insert i (insert j s)) := by
  classical
  obtain ⟨h,apart⟩ := initial
  let allow (x : I) := (blocked R h s (R x))ᶜ
  have enough (x) (card : (R x).card=3) (xc : R x⊆C) : 9≤(allow x).card := by
    have le := blocked_bound R h s (R x) C width xc inside
    rw [card] at le
    simp only [allow,card_compl,Fintype.card_fin]
    omega
  obtain ⟨P,pc,p⟩ := exists_subset_card_eq (enough i a ci)
  obtain ⟨Q,qc,q⟩ := exists_subset_card_eq (enough j b cj)
  obtain ⟨u,hu,v,hv,uv⟩ := offsets (R i) (R j) P Q a b p q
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
theorem five_labels (R : I → Finset K) (C : Finset K) (width : C.card ≤ 5)
    (ids : List I) (nd : ids.Nodup) (inside : ∀ x∈ids,R x⊆C)
    (shape : ids.map (fun i => (R i).card)=[5,3,3,3,3] ∨ ids.map (fun i => (R i).card)=[4,4,3,3,3]) :
    Placed R ids.toFinset := by
  classical
  obtain ⟨p,eq,good,small⟩ : ∃ p : List ℕ, ids.map (fun i => (R i).card)=p++[3,3] ∧
      shared 5 [] p=true ∧ (p.map (bill 5 3)).sum ≤ 31 := by
    rcases shape with h|h
    · exact ⟨[5,3,3],h,by decide,by decide⟩
    · exact ⟨[4,4,3],h,by decide,by decide⟩
  obtain ⟨pre,tail,rfl,sizes,rest⟩ := List.map_eq_append_iff.mp eq
  obtain ⟨i,tail,rfl,ci,rest⟩ := List.map_eq_cons_iff.mp rest
  obtain ⟨j,tail,rfl,cj,rest⟩ := List.map_eq_cons_iff.mp rest
  have nil := List.map_eq_nil_iff.mp rest
  subst tail
  obtain ⟨ndPre,ndLast,dis⟩ := List.nodup_append.mp nd
  have preIn (x) (hx:x∈pre) := inside x (List.mem_append_left _ hx)
  have placed := from_shared R C 5 width pre ndPre preIn (sizes ▸ good)
  have fi : i∉pre.toFinset := fun h => dis i (List.mem_toFinset.mp h) i (by simp) rfl
  have fj : j∉pre.toFinset := fun h => dis j (List.mem_toFinset.mp h) j (by simp) rfl
  have ne : i≠j := by simpa using ndLast
  have bound : (∑ x∈pre.toFinset,bill 5 3 (R x).card) ≤ 31 := by
    rw [←sizes,List.map_map] at small
    simpa only [List.sum_toFinset _ ndPre,Function.comp_def] using small
  have result := append_two R pre.toFinset i j fi fj ne ci cj C width
    (inside i (by simp)) (inside j (by simp)) (fun x h => preIn x (List.mem_toFinset.mp h)) bound placed
  have same : (pre++[i,j]).toFinset=insert i (insert j pre.toFinset) := by ext; simp
  rwa [same]
end ToroidalSide40Horizontal
namespace ToroidalSide40
open Finset ToroidalThreeHorizontal ToroidalSmallColumns ToroidalSide40Numeric
open ToroidalSide40Incidence ToroidalSide40Horizontal
abbrev Six := ∀ (C : Finset K) (R : Fin 6→Finset K), C.card ≤ 5 → (∀i,R i⊆C) →
  (∀i,(R i).card ≤ 3) → ∃ h : Fin 6→K, ∀i j,i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))
theorem horizontal (six : Six) (R : K → Finset K) (s C : Finset K) (r : List ℕ)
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
  simp only [target,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc] at ok
  rcases ok with safe|long|greedy|pair|triple|mixed|tail|other
  · apply place
    apply from_shared R C C.card le_rfl ids nd support
    rw [←shape]
    exact safe_implies_shared C.card [] r safe
  · omega
  · exact place (from_shared R C C.card le_rfl ids nd support (shape ▸ greedy))
  · exact ToroidalSide40Pad.pairs_profile R s r order pair.1 pair.2
  · exact ToroidalSide40Pad.six_profile six R s C r order inside triple.1 triple.2.1 triple.2.2
  · exact ToroidalSide40Pad.mixed_profile R s r order mixed.1 mixed.2.1 mixed.2.2
  · exact place (from_tail R C C.card le_rfl ids r shape nd support sorted small tail.1.1 tail.1.2 tail.2)
  · exact place (five_labels R C other.1 ids nd support (shape ▸ other.2))
theorem core_of_six (six : Six) (S : Finset (K × K)) (size : S.card=40)
    (paired : ∀ p∈S, ∃ q∈S, q.2=p.2 ∧ q≠p) :
    ∃ v h : K → K, ∀ j : K, ∃! p : K × K, p∈S ∧ p.2+h (p.1+v p.2)=j := by
  classical
  apply ToroidalProfileBoard.core _ S size paired
  intro A total cols
  let C := univ.filter (fun i => (A i).Nonempty)
  obtain ⟨w,r,order,sorted,target,inside⟩ := ToroidalSide40Physical.arrange A total cols
  let R := row A univ w
  let s := univ.filter (fun y => 2≤(R y).card)
  have small (x) (hx:x∈r) : 2 ≤ x := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (order.mem_iff.mp hx)
    exact (mem_filter.mp (Finset.mem_toList.mp hi)).2
  exact ⟨w,horizontal six R s C r order sorted small target (fun i _ => inside i)⟩
end ToroidalSide40
end ToroidalR8FiniteBand

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H2_R1.H3 := by
  intro six
  apply ToroidalR8FiniteBand.ToroidalSide50Restore.restore_from_core
  exact ToroidalR8FiniteBand.ToroidalSide40.core_of_six six
