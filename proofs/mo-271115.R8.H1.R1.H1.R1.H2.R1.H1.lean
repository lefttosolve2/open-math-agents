import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H2_R1

/-! Board placements at sides 35 and 36.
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
theorem growth (P Q : Finset (Fin 35)) (s : ℕ) (hp : P.card=s) (hq : Q.card=s)
    (cases : s=3 ∨ s=8 ∨ s=15) : s+1 < (diff P Q).card := by
  by_contra! small
  have low : 3 ≤ s := by rcases cases with h|h|h <;> omega
  obtain ⟨d,dvd,lo,hi⟩ := subgroup_order hp hq low small
  simp only [Fintype.card_fin] at dvd
  rcases cases with rfl|rfl|rfl <;> interval_cases d <;> norm_num at dvd
end ToroidalSide35Difference
namespace ToroidalSide35Two
open Finset ToroidalThreeHorizontal ToroidalSide35Difference
abbrev K := Fin 35
def room (r m : ℕ) := (r=2 ∧ m ≤ 16) ∨ (r=3 ∧ m ≤ 9) ∨ (r=4 ∧ m ≤ 5)
private theorem differences_le (A B : Finset K) : (diff A B).card ≤ A.card*B.card := by
  simpa only [diff,card_product] using (card_image_le (s:=A×ˢB) (f:=fun p => p.1-p.2))
private theorem certified (F A : Finset K) (u : K) (hu : u∈(diff F A)ᶜ) :
    Disjoint (shift A u) F := by
  apply disjoint_left.mpr
  intro x hx hit
  obtain ⟨a,ha,eq⟩ := mem_map.mp hx
  change a+u=x at eq
  apply mem_compl.mp hu
  have e : x-a=u := by rw [←eq]; abel
  exact mem_image.mpr ⟨(x,a),mem_product.mpr ⟨hit,ha⟩,e⟩
private theorem two_from_sizes (F A B : Finset K) (r s : ℕ)
    (ha : A.card=r) (hb : B.card=r) (types : s=3 ∨ s=8 ∨ s=15)
    (avail : s+F.card*r ≤ 35) (cut : r*r ≤ s+1) :
    ∃ u v : K, Disjoint (shift A u) F ∧ Disjoint (shift B v) F ∧ Disjoint (shift A u) (shift B v) := by
  classical
  have good (X : Finset K) (size : X.card=r) : s ≤ ((diff F X)ᶜ).card := by
    have bound := differences_le F X
    rw [size] at bound
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨P,pA,pS⟩ := exists_subset_card_eq (good A ha)
  obtain ⟨Q,qB,qS⟩ := exists_subset_card_eq (good B hb)
  have big := growth P Q s pS qS types
  have small := differences_le B A
  rw [ha,hb] at small
  have lt : (diff B A).card < (diff P Q).card := (small.trans cut).trans_lt big
  obtain ⟨d,has,miss⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨⟨u,v⟩,mem,e⟩ := mem_image.mp has
  obtain ⟨pu,qv⟩ := mem_product.mp mem
  refine ⟨u,v,certified F A u (pA pu),certified F B v (qB qv),disjoint_left.mpr ?_⟩
  intro z za zb
  obtain ⟨a,ma,ea⟩ := mem_map.mp za
  obtain ⟨b,mb,eb⟩ := mem_map.mp zb
  change a+u=z at ea
  change b+v=z at eb
  change u-v=d at e
  apply miss
  refine mem_image.mpr ⟨(b,a),mem_product.mpr ⟨mb,ma⟩,?_⟩
  change b-a=d
  have eq : a+u=b+v := ea.trans eb.symm
  rw [←e]
  apply (sub_eq_sub_iff_add_eq_add).mpr
  simpa [add_comm,add_left_comm,add_assoc] using eq.symm
theorem two (F A B : Finset K) (r : ℕ) (ha : A.card=r) (hb : B.card=r) (capacity : room r F.card) :
    ∃ u v : K, Disjoint (shift A u) F ∧ Disjoint (shift B v) F ∧ Disjoint (shift A u) (shift B v) := by
  rcases capacity with ⟨rfl,cap⟩|⟨rfl,cap⟩|⟨rfl,cap⟩
  · exact two_from_sizes F A B 2 3 ha hb (by decide) (by omega) (by decide)
  · exact two_from_sizes F A B 3 8 ha hb (by decide) (by omega) (by decide)
  · exact two_from_sizes F A B 4 15 ha hb (by decide) (by omega) (by decide)
variable {I : Type*} [DecidableEq I]
end ToroidalSide35Two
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
namespace ToroidalSide35Counts
def bound (sizes : List ℕ) : ℕ := sizes.foldl (fun e s => e*(35-s)/35) 35
private def lastFirst (k : ℕ) (l : List ℕ) :=
  l.drop (l.length-k) ++ l.take (l.length-k)
private theorem lastFirst_perm (k : ℕ) (l : List ℕ) : (lastFirst k l).Perm l := by
  simpa only [lastFirst,List.take_append_drop] using
    (List.perm_append_comm (l₁ := l.drop (l.length-k)) (l₂ := l.take (l.length-k)))
private def accepts (l : List ℕ) := decide (bound l ≤ 10 ∧ (bound l = 10 → l.length ≤ 9))
private def succeeds (l : List ℕ) := accepts (lastFirst 2 l) || accepts (lastFirst 1 l)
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
private theorem census_2_2_2_2_2_2_2 : audit 28 2 21 [2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_2_2_2 : audit 29 2 23 [2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2_2_2_2_2
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_2_2 : audit 30 2 25 [2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2_2_2_2
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_2 : audit 31 2 27 [2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2_2_2
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_3 : audit 31 3 26 [3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2 : audit 32 2 29 [2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2_2
  · exact census_2_2_2_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_3_3 : audit 31 3 25 [3,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_3 : audit 32 3 28 [3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_3_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2 : audit 33 2 31 [2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2
  · exact census_2_2_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_3_3 : audit 32 3 27 [3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_3 : audit 33 3 30 [3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_3_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2 : audit 34 2 33 [2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2
  · exact census_2_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_3_3_3 : audit 32 3 26 [3,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_3_3 : audit 33 3 29 [3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_3_3_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_3 : audit 34 3 32 [3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_3_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_4 : audit 34 4 31 [4]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem audited : audit 35 2 35 []=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2
  · exact census_3
  · exact census_4
  all_goals decide +kernel
private theorem audit_complete (l acc : List ℕ) (fuel low : ℕ) (len : l.length ≤ fuel)
    (pos : 0 < low) (parts : ∀ x∈l, low ≤ x) (sorted : l.Pairwise (· ≤ ·))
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
theorem choose (l : List ℕ) (sum : l.sum=35) (parts : ∀ x∈l, 2 ≤ x) :
    ∃ o : List ℕ, o.Perm l ∧ bound o ≤ 10 ∧ (bound o=10 → o.length ≤ 9) := by
  let sorted := l.mergeSort (fun a b => decide (a ≤ b))
  have perm : sorted.Perm l := List.mergeSort_perm _ _
  have ss : sorted.sum=35 := perm.sum_eq.trans sum
  have ps (x : ℕ) (hx : x∈sorted) : 2 ≤ x := parts x (perm.mem_iff.mp hx)
  have len : sorted.length ≤ 35 := (List.length_le_sum_of_one_le sorted
    (fun x hx => (by omega : 1 ≤ 2).trans (ps x hx))).trans_eq ss
  have order : sorted.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) l
  have check := audit_complete sorted [] 35 2 len (by decide) ps order (by simpa [ss] using audited)
  have either : accepts (lastFirst 2 sorted) = true ∨ accepts (lastFirst 1 sorted) = true := by
    simpa [succeeds] using check
  rcases either with yes|yes
  · exact ⟨_, (lastFirst_perm 2 sorted).trans perm, of_decide_eq_true yes⟩
  · exact ⟨_, (lastFirst_perm 1 sorted).trans perm, of_decide_eq_true yes⟩
end ToroidalSide35Counts
namespace ToroidalSide35Profiles
def cost (l : List ℕ) := (l.map (·-1)).sum
def safe (used : ℕ) : List ℕ → Bool
  | [] => true
  | k::xs => decide (k*used<35) && safe (used+k) xs
def exceptional : List (List ℕ) :=
  [[7,5],[6,6],[5,4,4],List.replicate 5 3,List.replicate 10 2]
private def good (l : List ℕ) := if l.Pairwise (· ≥ ·) then
    safe 0 l || decide (cost l=10 ∧ l∈exceptional) else true
private def audit : ℕ → ℕ → List ℕ → Bool
  | 0, _, acc => good acc.reverse
  | f+1, budget, acc => good acc.reverse && (List.range budget).all fun k =>
      audit f (budget-(k+1)) ((k+2)::acc)
private theorem audited : audit 10 10 []=true := by decide +kernel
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
theorem classify (l : List ℕ) (small : ∀ x∈l, 2 ≤ x) (sorted : l.Pairwise (· ≥ ·))
    (total : cost l ≤ 10) : safe 0 l=true ∨ (cost l=10 ∧ l∈exceptional) := by
  have pos (x : ℕ) (hx : x∈l.map (·-1)) : 1 ≤ x := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have := small a ha
    omega
  have len : l.length ≤ 10 := by
    have b := List.length_le_sum_of_one_le (l.map (·-1)) pos
    simp only [List.length_map] at b
    exact b.trans total
  have result := complete l [] 10 10 len small total audited
  change good l=true at result
  unfold good at result
  rw [if_pos sorted] at result
  exact (Bool.or_eq_true_iff.mp result).imp_right of_decide_eq_true
end ToroidalSide35Profiles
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
namespace ToroidalSide35Lists
open Finset ToroidalThreeHorizontal ToroidalSide35Profiles ToroidalSide35Two
variable {I : Type*} [DecidableEq I]
abbrev K := Fin 35
def supported (l : List ℕ) : Prop :=
  safe 0 l=true ∨ l=[5,4,4] ∨ l=List.replicate 5 3 ∨ l=List.replicate 10 2
private inductive Plan : ℕ → List ℕ → Prop
  | done (used : ℕ) : Plan used []
  | step {used k : ℕ} {ks : List ℕ} (free : k*used<35) (rest : Plan (used+k) ks) :
      Plan used (k::ks)
  | both {used r : ℕ} (free : room r used) : Plan used [r,r]
private theorem of_safe (l : List ℕ) (used : ℕ) (ok : safe used l=true) : Plan used l := by
  induction l generalizing used with
  | nil => exact Plan.done _
  | cons k ks ih =>
    have parts : k*used<35 ∧ safe (used+k) ks=true := by simpa [safe] using ok
    exact Plan.step parts.1 (ih _ parts.2)
private theorem of_supported {l : List ℕ} (ok : supported l) : Plan 0 l := by
  rcases ok with greedy|rfl|rfl|rfl
  · exact of_safe l 0 greedy
  · exact Plan.step (by decide) (Plan.both (by norm_num [room]))
  · iterate 3 apply Plan.step (by decide)
    exact Plan.both (by norm_num [room])
  · iterate 8 apply Plan.step (by decide)
    exact Plan.both (by norm_num [room])
private theorem first (A F : Finset K) (small : A.card*F.card<35) :
    ∃ z : K, Disjoint (shift A z) F := by
  classical
  let bad := (F ×ˢ A).image (fun p => p.1-p.2)
  have few : bad.card < (univ : Finset K).card := by
    have cap : bad.card ≤ F.card*A.card := by
      simpa only [card_product] using (card_image_le (s:=F ×ˢ A) (f:=fun p => p.1-p.2))
    rw [card_univ,Fintype.card_fin]
    exact cap.trans_lt (by simpa [Nat.mul_comm] using small)
  obtain ⟨z,_,off⟩ := exists_mem_notMem_of_card_lt_card few
  refine ⟨z,disjoint_left.mpr ?_⟩
  intro y hy fy
  obtain ⟨a,ha,az⟩ := mem_map.mp hy
  change a+z=y at az
  apply off
  refine mem_image.mpr ⟨(y,a),mem_product.mpr ⟨fy,ha⟩,?_⟩
  change y-a=z
  rw [←az]
  abel
private theorem run (R : I → Finset K) {used : ℕ} {sizes : List ℕ} (schedule : Plan used sizes)
    (ids : List I) (hs : ids.map (fun i => (R i).card)=sizes) (nd : ids.Nodup)
    (F : Finset K) (cap : F.card ≤ used) :
    ∃ h : I → K, (∀ i∈ids, Disjoint (shift (R i) (h i)) F) ∧
      ∀ i∈ids, ∀ j∈ids, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  induction schedule generalizing ids F with
  | done used =>
    cases ids with
    | nil => exact ⟨fun _ => 0, by simp⟩
    | cons i xs => simp at hs
  | @step used k ks free rest ih =>
    cases ids with
    | nil => simp at hs
    | cons i xs =>
      obtain ⟨ki,tail⟩ := List.cons.inj hs
      obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nd
      obtain ⟨z,avoid⟩ := first (R i) F
        ((Nat.mul_le_mul_left (R i).card cap).trans_lt (by simpa only [ki] using free))
      let U := F ∪ shift (R i) z
      have bound : U.card ≤ used+k := by
        have hU := card_union_le F (shift (R i) z)
        simp only [shift,card_map,ki] at hU
        exact hU.trans (Nat.add_le_add_right cap k)
      obtain ⟨v,clear,dis⟩ := ih xs tail distinct U bound
      let h := Function.update v i z
      have hi : h i=z := by simp [h]
      have hx {j : I} (hj : j∈xs) : h j=v j := by
        have neq : j≠i := fun e => fresh (e ▸ hj)
        simp [h,Function.update_of_ne neq]
      refine ⟨h,?_,?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · simpa only [hi] using avoid
        · rw [hx hj]
          exact (clear j hj).mono_right (fun _ hy => mem_union_left _ hy)
      · intro a ha b hb ab
        rcases List.mem_cons.mp ha with ai|ax
        · subst a
          have bt := (List.mem_cons.mp hb).resolve_left ab.symm
          rw [hi,hx bt]
          exact ((clear b bt).mono_right (fun _ hy => mem_union_right _ hy)).symm
        · rcases List.mem_cons.mp hb with bi|bx
          · subst b
            rw [hx ax,hi]
            exact (clear a ax).mono_right (fun _ hy => mem_union_right _ hy)
          · rw [hx ax,hx bx]
            exact dis a ax b bx ab
  | @both used r capacity =>
    cases ids with
    | nil => simp at hs
    | cons i tail =>
      cases tail with
      | nil => simp at hs
      | cons j xs =>
        cases xs with
        | cons k ks => simp at hs
        | nil =>
          have hai : (R i).card=r := (List.cons.inj hs).1
          have haj : (R j).card=r := (List.cons.inj (List.cons.inj hs).2).1
          have ij : i≠j := by simpa using (List.nodup_cons.mp nd).1
          have roomF : room r F.card := by unfold room at *; omega
          obtain ⟨u,v,ui,vj,both⟩ := two F (R i) (R j) r hai haj roomF
          let h (l : I) := if l=i then u else v
          have hi : h i=u := by simp [h]
          have hj : h j=v := by simp [h,ij.symm]
          refine ⟨h,?_,?_⟩
          · intro l hl
            rcases (show l=i ∨ l=j by simpa using hl) with rfl|rfl
            · simpa only [hi] using ui
            · simpa only [hj] using vj
          · intro l hl k hk ne
            have lm : l=i ∨ l=j := by simpa using hl
            have km : k=i ∨ k=j := by simpa using hk
            rcases lm with rfl|rfl <;> rcases km with rfl|rfl
            · exact (ne rfl).elim
            · simpa only [hi,hj] using both
            · simpa only [hi,hj] using both.symm
            · exact (ne rfl).elim
theorem pack (R : I → Finset K) (ids : List I) (nd : ids.Nodup)
    (ok : supported (ids.map (fun i => (R i).card))) :
    ∃ h : I → K, ∀ i∈ids.toFinset, ∀ j∈ids.toFinset, i≠j →
      Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  obtain ⟨h,_,apart⟩ := run R (of_supported ok) ids rfl nd ∅ (by simp)
  exact ⟨h,fun i hi j hj => apart i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj)⟩
theorem of_size_order (R : I → Finset K) (s : Finset I) (sizes : List ℕ)
    (order : sizes.Perm (s.toList.map (fun i => (R i).card))) (ok : supported sizes) :
    ∃ h : I → K, ∀ i∈s, ∀ j∈s, i≠j →
      Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  let size := fun i => (R i).card
  have lift : Relation.Comp (fun nums xs => nums=List.map size xs) List.Perm sizes s.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨ids,ord,perm⟩ := lift
  have shape : supported (ids.map size) := ord ▸ ok
  have result := pack R ids (perm.nodup_iff.mpr s.nodup_toList) shape
  rwa [(List.toFinset_eq_of_perm _ _ perm).trans s.toList_toFinset] at result
end ToroidalSide35Lists
namespace ToroidalSide35
open Finset ToroidalSmallColumns ToroidalSide35Profiles
theorem core (S : Finset (Fin 35 × Fin 35)) (size : S.card=35)
    (paired : ∀ p∈S, ∃ q∈S, q.2=p.2 ∧ q≠p) :
    ∃ v h : Fin 35 → Fin 35, ∀ j : Fin 35, ∃! p : Fin 35 × Fin 35,
      p∈S ∧ p.2+h (p.1+v p.2)=j := by
  apply ToroidalProfileBoard.core _ S size paired
  intro A total cols
  obtain ⟨v,sizes,perm,cases⟩ := ToroidalProfilePacking.arrange (emptyLimit:=10) (supportLimit:=9)
    (fun l => safe 0 l=true) exceptional ToroidalSide35Counts.choose classify A total cols
  let R := row A univ v
  let active := univ.filter (fun y => 2≤(R y).card)
  refine ⟨v,?_⟩
  rcases cases with ok | ⟨ex,C,small,support⟩
  · exact ToroidalSide35Lists.of_size_order R active sizes perm (Or.inl ok)
  · simp only [exceptional,List.mem_cons,List.not_mem_nil,or_false] at ex
    rcases ex with pair|pair|rest
    · exact ToroidalSharedRows.of_size_order R active sizes perm pair C (by omega) (fun i _ => support i)
    · exact ToroidalSharedRows.of_size_order R active sizes perm pair C (by omega) (fun i _ => support i)
    · exact ToroidalSide35Lists.of_size_order R active sizes perm (Or.inr rest)
end ToroidalSide35
namespace ToroidalSide39Counts
def bound (sizes : List ℕ) : ℕ := sizes.foldl (fun e s => e*(39-s)/39) 39
private def lastFirst (k : ℕ) (l : List ℕ) :=
  l.drop (l.length-k) ++ l.take (l.length-k)
private theorem lastFirst_perm (k : ℕ) (l : List ℕ) : (lastFirst k l).Perm l := by
  simpa only [lastFirst,List.take_append_drop] using
    (List.perm_append_comm (l₁ := l.drop (l.length-k)) (l₂ := l.take (l.length-k)))
private def accepts (l : List ℕ) := decide (bound l ≤ 11 ∧ (bound l = 11 → l.length ≤ 8))
private def candidates (l : List ℕ) :=
  (List.range l.length).flatMap (fun k => [lastFirst k l,lastFirst k l.reverse]) ++
    [[6,6,2,2,6,4,7,4,2],[2,5,5,2,8,5,5,5,2],[5,5,5,5,2,5,5,5,2]]
private def succeeds (l : List ℕ) := accepts (lastFirst 2 l) ||
  (accepts (lastFirst 1 l) || (candidates l).any (fun o => accepts o && decide (o.Perm l)))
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
private theorem census_2_2_2_2_2_2_2_2_2 : audit 30 2 21 [2,2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_2_2_2_2_2 : audit 31 2 23 [2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2_2_2_2_2_2_2
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_2_2_2_2 : audit 32 2 25 [2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2_2_2_2_2_2
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_2_2_2 : audit 33 2 27 [2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2_2_2_2_2
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_2_2_3 : audit 33 3 26 [3,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_2_2 : audit 34 2 29 [2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2_2_2_2
  · exact census_2_2_2_2_2_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_2_3_3 : audit 33 3 25 [3,3,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_2_3 : audit 34 3 28 [3,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2_2_3_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_2 : audit 35 2 31 [2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2_2_2
  · exact census_2_2_2_2_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_3_3 : audit 34 3 27 [3,3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_3 : audit 35 3 30 [3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2_3_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2 : audit 36 2 33 [2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2_2
  · exact census_2_2_2_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_3_3_3 : audit 34 3 26 [3,3,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_3_3 : audit 35 3 29 [3,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_3_3_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_3 : audit 36 3 32 [3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_3_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_4 : audit 36 4 31 [4,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2 : audit 37 2 35 [2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2
  · exact census_2_2_3
  · exact census_2_2_4
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_3_3_3_3 : audit 34 3 25 [3,3,3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_3_3_3 : audit 35 3 28 [3,3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_3_3_3_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_3_3 : audit 36 3 31 [3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_3_3_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_3_4 : audit 36 4 30 [4,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_3 : audit 37 3 34 [3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_3_3
  · exact census_2_3_4
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_4 : audit 37 4 33 [4,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2 : audit 38 2 37 [2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2
  · exact census_2_3
  · exact census_2_4
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_3_3_3_3 : audit 35 3 27 [3,3,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_3_3_3 : audit 36 3 30 [3,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_3_3_3_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_3_3 : audit 37 3 33 [3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_3_3_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_3_4 : audit 37 4 32 [4,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_3 : audit 38 3 36 [3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_3_3
  · exact census_3_4
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_4_4 : audit 37 4 31 [4,4]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_4 : audit 38 4 35 [4]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_4_4
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_5 : audit 38 5 34 [5]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem audited : audit 39 2 39 []=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2
  · exact census_3
  · exact census_4
  · exact census_5
  all_goals decide +kernel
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
theorem choose (l : List ℕ) (sum : l.sum=39) (parts : ∀ x∈l, 2 ≤ x) :
    ∃ o : List ℕ, o.Perm l ∧ bound o ≤ 11 ∧ (bound o=11 → o.length ≤ 8) := by
  let sorted := l.mergeSort (fun a b => decide (a ≤ b))
  have perm : sorted.Perm l := List.mergeSort_perm _ _
  have ss : sorted.sum=39 := perm.sum_eq.trans sum
  have ps (x : ℕ) (hx : x∈sorted) : 2 ≤ x := parts x (perm.mem_iff.mp hx)
  have len : sorted.length ≤ 39 := (List.length_le_sum_of_one_le sorted
    (fun x hx => (by omega : 1 ≤ 2).trans (ps x hx))).trans_eq ss
  have order : sorted.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) l
  have check := audit_complete sorted [] 39 2 len (by decide) ps order (by simpa [ss] using audited)
  change succeeds sorted=true at check
  rcases Bool.or_eq_true_iff.mp check with yes|rest
  · exact ⟨_, (lastFirst_perm 2 sorted).trans perm, of_decide_eq_true yes⟩
  rcases Bool.or_eq_true_iff.mp rest with yes|other
  · exact ⟨_, (lastFirst_perm 1 sorted).trans perm, of_decide_eq_true yes⟩
  obtain ⟨o,_,yes⟩ := List.any_eq_true.mp other
  obtain ⟨fits,valid⟩ := Bool.and_eq_true_iff.mp yes
  exact ⟨o, (of_decide_eq_true valid).trans perm, of_decide_eq_true fits⟩
end ToroidalSide39Counts
namespace ToroidalSide39Profiles
def cost (l : List ℕ) := (l.map (·-1)).sum
def safe (used : ℕ) : List ℕ → Bool
  | [] => true
  | k::xs => decide (k*used<39) && safe (used+k) xs
def exceptional : List (List ℕ) :=
  [[8,5],[7,6],[6,4,4],[5,5,4],[4,3,3,3,3],List.replicate 11 2]
private def good (l : List ℕ) := if l.Pairwise (·≥·) then
    safe 0 l || decide (cost l=11 ∧ l∈exceptional) else true
private def audit : ℕ → ℕ → List ℕ → Bool
  | 0, _, acc => good acc.reverse
  | f+1, budget, acc => good acc.reverse && (List.range budget).all fun k =>
      audit f (budget-(k+1)) ((k+2)::acc)
private theorem audited : audit 11 11 []=true := by decide +kernel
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
    (total : cost l ≤ 11) : safe 0 l=true ∨ (cost l=11 ∧ l∈exceptional) := by
  have pos (x : ℕ) (hx : x∈l.map (·-1)) : 1 ≤ x := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have := small a ha
    omega
  have len : l.length ≤ 11 := by
    have b := List.length_le_sum_of_one_le (l.map (·-1)) pos
    simp only [List.length_map] at b
    exact b.trans total
  have result := complete l [] 11 11 len small total audited
  change good l=true at result
  unfold good at result
  rw [if_pos sorted] at result
  exact (Bool.or_eq_true_iff.mp result).imp_right of_decide_eq_true
end ToroidalSide39Profiles
namespace ToroidalSide39Two
open Finset ToroidalThreeHorizontal ToroidalSide35Difference
abbrev K := Fin 39
def room (r m : ℕ) := (r=3 ∧ m ≤ 10) ∨ (r=4 ∧ m ≤ 6) ∨ (r=5 ∧ m ≤ 4)
private theorem differences_le (A B : Finset K) : (diff A B).card ≤ A.card*B.card := by
  simpa only [diff,card_product] using (card_image_le (s:=A×ˢB) (f:=fun p => p.1-p.2))
private theorem certified (F A : Finset K) (u : K) (hu : u∈(diff F A)ᶜ) :
    Disjoint (shift A u) F := by
  apply disjoint_left.mpr
  intro x hx hit
  obtain ⟨a,ha,eq⟩ := mem_map.mp hx
  change a+u=x at eq
  apply mem_compl.mp hu
  have e : x-a=u := by rw [←eq]; abel
  exact mem_image.mpr ⟨(x,a),mem_product.mpr ⟨hit,ha⟩,e⟩
private theorem growth_case (P Q : Finset K) (s t u : ℕ)
    (hp : P.card=s) (hq : Q.card=s) (pos : 0 < s) (majority : s<2*u)
    (intersection : u+t ≤ 2*s)
    (exclude : ∀ k : Fin 40, k.val ∣ 39 → s ≤ k.val → k.val*u ≤ s*s → False) :
    t < (diff P Q).card := by
  by_contra! small
  obtain ⟨H,_,lo,hi⟩ := difference_subgroup_budget hp hq pos majority intersection small
  have dvd : Nat.card H ∣ 39 := by simpa using H.card_addSubgroup_dvd_card
  have le := Nat.le_of_dvd (show 0<39 by decide) dvd
  exact exclude ⟨Nat.card H,by omega⟩ dvd lo hi
private theorem two_from_sizes (F A B : Finset K) (r s u : ℕ)
    (ha : A.card=r) (hb : B.card=r) (pos : 0 < s) (majority : s<2*u)
    (intersection : u+r*r ≤ 2*s) (avail : s+F.card*r ≤ 39)
    (exclude : ∀ k : Fin 40, k.val ∣ 39 → s ≤ k.val → k.val*u ≤ s*s → False) :
    ∃ v w : K, Disjoint (shift A v) F ∧ Disjoint (shift B w) F ∧ Disjoint (shift A v) (shift B w) := by
  classical
  have good (X : Finset K) (size : X.card=r) : s ≤ ((diff F X)ᶜ).card := by
    have bound := differences_le F X
    rw [size] at bound
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨P,pA,pS⟩ := exists_subset_card_eq (good A ha)
  obtain ⟨Q,qB,qS⟩ := exists_subset_card_eq (good B hb)
  have big := growth_case P Q s (r*r) u pS qS pos majority intersection exclude
  have small := differences_le B A
  rw [ha,hb] at small
  have lt : (diff B A).card < (diff P Q).card := small.trans_lt big
  obtain ⟨d,has,miss⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨⟨u,v⟩,mem,e⟩ := mem_image.mp has
  obtain ⟨pu,qv⟩ := mem_product.mp mem
  refine ⟨u,v,certified F A u (pA pu),certified F B v (qB qv),disjoint_left.mpr ?_⟩
  intro z za zb
  obtain ⟨a,ma,ea⟩ := mem_map.mp za
  obtain ⟨b,mb,eb⟩ := mem_map.mp zb
  change a+u=z at ea
  change b+v=z at eb
  change u-v=d at e
  apply miss
  refine mem_image.mpr ⟨(b,a),mem_product.mpr ⟨mb,ma⟩,?_⟩
  change b-a=d
  have eq : a+u=b+v := ea.trans eb.symm
  rw [←e]
  apply (sub_eq_sub_iff_add_eq_add).mpr
  simpa [add_comm,add_left_comm,add_assoc] using eq.symm
theorem two (F A B : Finset K) (r : ℕ) (ha : A.card=r) (hb : B.card=r) (capacity : room r F.card) :
    ∃ u v : K, Disjoint (shift A u) F ∧ Disjoint (shift B v) F ∧ Disjoint (shift A u) (shift B v) := by
  rcases capacity with ⟨rfl,cap⟩|⟨rfl,cap⟩|⟨rfl,cap⟩
  · exact two_from_sizes F A B 3 8 7 ha hb (by decide) (by decide) (by decide)
      (by omega) (by decide +kernel)
  · exact two_from_sizes F A B 4 15 14 ha hb (by decide) (by decide) (by decide)
      (by omega) (by decide +kernel)
  · exact two_from_sizes F A B 5 19 13 ha hb (by decide) (by decide) (by decide)
      (by omega) (by decide +kernel)
end ToroidalSide39Two
namespace ToroidalSide39Lists
open Finset ToroidalThreeHorizontal ToroidalSide39Profiles ToroidalSide39Two
variable {I : Type*} [DecidableEq I]
abbrev K := Fin 39
def supported (l : List ℕ) : Prop :=
  safe 0 l=true ∨ l=[6,4,4] ∨ l=[5,5,4] ∨ l=[4,3,3,3,3]
private inductive Plan : ℕ → List ℕ → Prop
  | done (used : ℕ) : Plan used []
  | step {used k : ℕ} {ks : List ℕ} (free : k*used<39) (rest : Plan (used+k) ks) :
      Plan used (k::ks)
  | both {used r : ℕ} (free : room r used) : Plan used [r,r]
private theorem of_safe (l : List ℕ) (used : ℕ) (ok : safe used l=true) : Plan used l := by
  induction l generalizing used with
  | nil => exact Plan.done _
  | cons k ks ih =>
    have parts : k*used<39 ∧ safe (used+k) ks=true := by simpa [safe] using ok
    exact Plan.step parts.1 (ih _ parts.2)
private theorem of_supported {l : List ℕ} (ok : supported l) :
    ∃ ordered : List ℕ, ordered.Perm l ∧ Plan 0 ordered := by
  rcases ok with greedy|rfl|rfl|rfl
  · exact ⟨l,.refl _,of_safe l 0 greedy⟩
  · exact ⟨_,.refl _,Plan.step (by decide) (Plan.both (by norm_num [room]))⟩
  · refine ⟨[4,5,5],by decide,?_⟩
    exact Plan.step (by decide) (Plan.both (by norm_num [room]))
  · refine ⟨_,.refl _,?_⟩
    iterate 3 apply Plan.step (by decide)
    exact Plan.both (by norm_num [room])
private theorem first (A F : Finset K) (small : A.card*F.card<39) :
    ∃ z : K, Disjoint (shift A z) F := by
  classical
  let bad := (F ×ˢ A).image (fun p => p.1-p.2)
  have few : bad.card < (univ : Finset K).card := by
    have cap : bad.card ≤ F.card*A.card := by
      simpa only [card_product] using (card_image_le (s:=F ×ˢ A) (f:=fun p => p.1-p.2))
    rw [card_univ,Fintype.card_fin]
    exact cap.trans_lt (by simpa [Nat.mul_comm] using small)
  obtain ⟨z,_,off⟩ := exists_mem_notMem_of_card_lt_card few
  refine ⟨z,disjoint_left.mpr ?_⟩
  intro y hy fy
  obtain ⟨a,ha,az⟩ := mem_map.mp hy
  change a+z=y at az
  apply off
  refine mem_image.mpr ⟨(y,a),mem_product.mpr ⟨fy,ha⟩,?_⟩
  change y-a=z
  rw [←az]
  abel
private theorem run (R : I → Finset K) {used : ℕ} {sizes : List ℕ} (schedule : Plan used sizes)
    (ids : List I) (hs : ids.map (fun i => (R i).card)=sizes) (nd : ids.Nodup)
    (F : Finset K) (cap : F.card ≤ used) :
    ∃ h : I → K, (∀ i∈ids, Disjoint (shift (R i) (h i)) F) ∧
      ∀ i∈ids, ∀ j∈ids, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  induction schedule generalizing ids F with
  | done used =>
    cases ids with
    | nil => exact ⟨fun _ => 0, by simp⟩
    | cons i xs => simp at hs
  | @step used k ks free rest ih =>
    cases ids with
    | nil => simp at hs
    | cons i xs =>
      obtain ⟨ki,tail⟩ := List.cons.inj hs
      obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nd
      obtain ⟨z,avoid⟩ := first (R i) F
        ((Nat.mul_le_mul_left (R i).card cap).trans_lt (by simpa only [ki] using free))
      let U := F ∪ shift (R i) z
      have bound : U.card ≤ used+k := by
        have hU := card_union_le F (shift (R i) z)
        simp only [shift,card_map,ki] at hU
        exact hU.trans (Nat.add_le_add_right cap k)
      obtain ⟨v,clear,dis⟩ := ih xs tail distinct U bound
      let h := Function.update v i z
      have hi : h i=z := by simp [h]
      have hx {j : I} (hj : j∈xs) : h j=v j := by
        have neq : j≠i := fun e => fresh (e ▸ hj)
        simp [h,Function.update_of_ne neq]
      refine ⟨h,?_,?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · simpa only [hi] using avoid
        · rw [hx hj]
          exact (clear j hj).mono_right (fun _ hy => mem_union_left _ hy)
      · intro a ha b hb ab
        rcases List.mem_cons.mp ha with ai|ax
        · subst a
          have bt := (List.mem_cons.mp hb).resolve_left ab.symm
          rw [hi,hx bt]
          exact ((clear b bt).mono_right (fun _ hy => mem_union_right _ hy)).symm
        · rcases List.mem_cons.mp hb with bi|bx
          · subst b
            rw [hx ax,hi]
            exact (clear a ax).mono_right (fun _ hy => mem_union_right _ hy)
          · rw [hx ax,hx bx]
            exact dis a ax b bx ab
  | @both used r capacity =>
    cases ids with
    | nil => simp at hs
    | cons i tail =>
      cases tail with
      | nil => simp at hs
      | cons j xs =>
        cases xs with
        | cons k ks => simp at hs
        | nil =>
          have hai : (R i).card=r := (List.cons.inj hs).1
          have haj : (R j).card=r := (List.cons.inj (List.cons.inj hs).2).1
          have ij : i≠j := by simpa using (List.nodup_cons.mp nd).1
          have roomF : room r F.card := by unfold room at *; omega
          obtain ⟨u,v,ui,vj,both⟩ := two F (R i) (R j) r hai haj roomF
          let h (l : I) := if l=i then u else v
          have hi : h i=u := by simp [h]
          have hj : h j=v := by simp [h,ij.symm]
          refine ⟨h,?_,?_⟩
          · intro l hl
            rcases (show l=i ∨ l=j by simpa using hl) with rfl|rfl
            · simpa only [hi] using ui
            · simpa only [hj] using vj
          · intro l hl k hk ne
            have lm : l=i ∨ l=j := by simpa using hl
            have km : k=i ∨ k=j := by simpa using hk
            rcases lm with rfl|rfl <;> rcases km with rfl|rfl
            · exact (ne rfl).elim
            · simpa only [hi,hj] using both
            · simpa only [hi,hj] using both.symm
            · exact (ne rfl).elim
theorem of_size_order (R : I → Finset K) (s : Finset I) (sizes : List ℕ)
    (order : sizes.Perm (s.toList.map (fun i => (R i).card))) (ok : supported sizes) :
    ∃ h : I → K, ∀ i∈s, ∀ j∈s, i≠j →
      Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  let size := fun i => (R i).card
  obtain ⟨ordered,reorder,schedule⟩ := of_supported ok
  have lift : Relation.Comp (fun nums xs => nums=List.map size xs) List.Perm ordered s.toList := by
    rw [List.eq_map_comp_perm]
    exact reorder.trans order
  obtain ⟨ids,ord,perm⟩ := lift
  obtain ⟨h,_,apart⟩ := run R schedule ids ord.symm (perm.nodup_iff.mpr s.nodup_toList) ∅ (by simp)
  have ss : ids.toFinset=s := (List.toFinset_eq_of_perm _ _ perm).trans s.toList_toFinset
  refine ⟨h,?_⟩
  rw [←ss]
  exact fun i hi j hj => apart i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj)
end ToroidalSide39Lists
namespace ToroidalSide39Pairs
open Finset ToroidalThreeHorizontal ToroidalSide35Difference Fin.NatCast
abbrev K := Fin 39
private def res (x : K) : Fin 13 := ⟨x.val%13,Nat.mod_lt _ (by decide)⟩
private theorem res_add : ∀ x y : K, res (x+y)=res x+res y := by decide +kernel
private theorem res_sub : ∀ x y : K, res (x-y)=res x-res y := by decide +kernel
private theorem res_lift : ∀ i : Fin 13, res (i.val : K)=i := by decide +kernel
private theorem res_torsion : ∀ x : K, (3:ℕ)•x=0 → res x=0 := by decide +kernel
private def pure (A : Finset K) := ∀ x∈A, ∀ y∈A, res x=res y
private theorem distinguishes (A : Finset K) (size : A.card=2) (notPure : ¬pure A) :
    Set.InjOn res (A : Set K) := by
  obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp size
  have neq : res a≠res b := by
    intro eq
    apply notPure
    intro x hx y hy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> simp [eq]
  intro x hx y hy eq
  change x∈({a,b} : Finset K) at hx
  change y∈({a,b} : Finset K) at hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> first | rfl | exact (neq eq).elim | exact (neq eq.symm).elim
private theorem small_means_pure (P Q : Finset K) (p : P.card=3) (q : Q.card=3)
    (h : (diff P Q).card ≤ 4) : pure P := by
  obtain ⟨H,carrier,lower,upper⟩ := difference_subgroup_budget (u:=2) p q (by decide) (by decide) (by decide) h
  have dvd := H.card_addSubgroup_dvd_card
  rw [Nat.card_eq_fintype_card (α:=K),Fintype.card_fin] at dvd
  have size : Nat.card H=3 := by
    by_contra ne
    have eq : Nat.card H=4 := by omega
    rw [eq] at dvd
    norm_num at dvd
  intro x hx y hy
  have d : x-y ∈ H := by
    change x-y∈(H : Set K)
    rw [carrier]
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
  let z : H := ⟨x-y,d⟩
  have killed : (3:ℕ) • z=0 := by rw [←size]; exact card_nsmul_eq_zero'
  have eq := congrArg (fun a : H => (a:K)) killed
  change (3:ℕ)•(x-y)=0 at eq
  exact sub_eq_zero.mp ((res_sub x y).symm.trans (res_torsion _ eq))
private theorem diff_le (A B : Finset K) : (diff A B).card ≤ A.card*B.card := by
  simpa only [diff,card_product] using card_image_le (s:=A×ˢB) (f:=fun z => z.1-z.2)
private theorem escapes (P Q A B : Finset K) (p : P.card=3) (q : Q.card=3) (a : A.card=2) (b : B.card=2)
    (mixed : ¬pure A) : ¬ diff P Q ⊆ diff B A := by
  intro included
  have size := (card_le_card included).trans (diff_le B A)
  rw [a,b] at size
  have shared := small_means_pure P Q p q size
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < Q.card by omega)
  have rep (x : P) : ∃ v : B, ∃ w : A, v.val-w.val=x.val-y := by
    have mem := included (mem_image_of_mem (fun z : K×K => z.1-z.2)
      (mem_product.mpr ⟨x.property,hy⟩ : (x.val,y)∈P×ˢQ))
    obtain ⟨⟨v,w⟩,hw,eq⟩ := mem_image.mp mem
    exact ⟨⟨v,(mem_product.mp hw).1⟩,⟨w,(mem_product.mp hw).2⟩,eq⟩
  choose v w eq using rep
  have inj : Function.Injective v := by
    intro x z same
    have sx := congrArg res (eq x)
    have sz := congrArg res (eq z)
    simp only [res_sub] at sx sz
    rw [same,shared _ x.property _ z.property] at sx
    have sw := distinguishes A a mixed (w x).property (w z).property (sub_right_inj.mp (sx.trans sz.symm))
    apply Subtype.ext
    exact sub_left_inj.mp (show x.val-y=z.val-y by rw [←eq x,←eq z,same,sw])
  have hc := Fintype.card_le_of_injective v inj
  simp only [Fintype.card_coe,p,b] at hc
  omega
private theorem avoid (F A : Finset K) {u : K} (hu : u∈(diff F A)ᶜ) : Disjoint (shift A u) F := by
  apply disjoint_left.mpr
  intro z ha hz
  obtain ⟨x,hx,eq⟩ := mem_map.mp ha
  change x+u=z at eq
  apply mem_compl.mp hu
  refine mem_image.mpr ⟨(z,x),mem_product.mpr ⟨hz,hx⟩,?_⟩
  change z-x=u
  rw [←eq]; abel
private theorem final_two (F A B : Finset K) (cap : F.card ≤ 18) (a : A.card=2) (b : B.card=2)
    (mixed : ¬pure A) : ∃ u v : K, Disjoint (shift A u) F ∧ Disjoint (shift B v) F ∧ Disjoint (shift A u) (shift B v) := by
  classical
  have enough (D : Finset K) (sz : D.card=2) : 3 ≤ ((diff F D)ᶜ).card := by
    have bound := diff_le F D
    rw [sz] at bound
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨P,hp,p⟩ := exists_subset_card_eq (enough A a)
  obtain ⟨Q,hq,q⟩ := exists_subset_card_eq (enough B b)
  obtain ⟨d,has,miss⟩ := not_subset.mp (escapes P Q A B p q a b mixed)
  obtain ⟨⟨u,v⟩,mem,de⟩ := mem_image.mp has
  refine ⟨u,v,avoid F A (hp (mem_product.mp mem).1),avoid F B (hq (mem_product.mp mem).2),disjoint_left.mpr ?_⟩
  intro z za zb
  obtain ⟨x,mx,ex⟩ := mem_map.mp za
  obtain ⟨y,my,ey⟩ := mem_map.mp zb
  change x+u=z at ex
  change y+v=z at ey
  change u-v=d at de
  apply miss
  refine mem_image.mpr ⟨(y,x),mem_product.mpr ⟨my,mx⟩,?_⟩
  change y-x=d
  rw [←de]
  apply sub_eq_sub_iff_add_eq_add.mpr
  simpa [add_comm] using ey.trans ex.symm
variable {I : Type*} [DecidableEq I]
private theorem pack_mixed (R : I → Finset K) (s : Finset I) (count : s.card=11)
    (pairs : ∀ i∈s, (R i).card=2) (i : I) (hi : i∈s) (mixed : ¬pure (R i)) :
    ∃ h : I → K, ∀ a∈s, ∀ b∈s, a≠b → Disjoint (shift (R a) (h a)) (shift (R b) (h b)) := by
  classical
  have ci := card_erase_of_mem hi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0<(s.erase i).card by omega)
  let old := (s.erase i).erase j
  have sizeOld : old.card=9 := by dsimp [old]; rw [card_erase_of_mem hj]; omega
  have inS : old ⊆ s := (erase_subset _ _).trans (erase_subset _ _)
  have ne : i≠j := (mem_erase.mp hj).1.symm
  have ni : i∉old := fun h => notMem_erase _ _ ((erase_subset _ _) h)
  have nj : j∉old := notMem_erase _ _
  obtain ⟨h₀,sep⟩ := ToroidalPairPlacementBase.ordered_pack R old (by
    intro u incl x hx _
    have sx := pairs x (inS (incl hx))
    have c := card_le_card incl
    have less := card_erase_lt_of_mem hx
    calc
      _ = ∑ _y∈u.erase x, 4 := sum_congr rfl (fun y hy => by
        rw [sx,pairs y (inS (incl (mem_of_mem_erase hy)))])
      _ < Fintype.card K := by simp only [sum_const,nsmul_eq_mul,Fintype.card_fin,Nat.cast_id]; omega)
  have placed (a) (ha : a∈old) (b) (hb : b∈old) (ab : a≠b) :
      Disjoint (shift (R a) (h₀ a)) (shift (R b) (h₀ b)) := by
    apply disjoint_left.mpr
    intro z za zb
    obtain ⟨x,mx,ex⟩ := mem_map.mp za
    obtain ⟨y,my,ey⟩ := mem_map.mp zb
    exact sep a ha b hb ab x mx y my (ex.trans ey.symm)
  let F := old.biUnion (fun l => shift (R l) (h₀ l))
  have size : F.card ≤ 18 := calc
    _ ≤ ∑ l∈old, (R l).card := by
      simpa [F,shift] using (card_biUnion_le (s:=old) (t:=fun l => shift (R l) (h₀ l)))
    _ = ∑ _l∈old, 2 := sum_congr rfl (fun l hl => pairs l (inS hl))
    _ = 18 := by simp [sizeOld]
  obtain ⟨u,v,noI,noJ,apart⟩ := final_two F (R i) (R j) size (pairs i hi) (pairs j (mem_of_mem_erase hj)) mixed
  let h (l : I) := if l=i then u else if l=j then v else h₀ l
  have atI : h i=u := by simp [h]
  have atJ : h j=v := by simp [h,ne.symm]
  have oldAt (l) (hl : l∈old) : h l=h₀ l := by
    have p : l≠i := fun e => ni (e ▸ hl)
    have q : l≠j := fun e => nj (e ▸ hl)
    simp [h,p,q]
  have sub (l) (hl : l∈old) : shift (R l) (h l) ⊆ F := by
    rw [oldAt l hl]
    exact fun _ hz => mem_biUnion.mpr ⟨l,hl,hz⟩
  have cases (a) (ha : a∈s) : a=i ∨ a=j ∨ a∈old := by
    by_cases aI : a=i
    · exact Or.inl aI
    by_cases aJ : a=j
    · exact Or.inr (Or.inl aJ)
    exact Or.inr (Or.inr (mem_erase.mpr ⟨aJ,mem_erase.mpr ⟨aI,ha⟩⟩))
  refine ⟨h,?_⟩
  intro a ha b hb ab
  rcases cases a ha with rfl|rfl|ha <;> rcases cases b hb with rfl|rfl|hb
  · exact (ab rfl).elim
  · simpa only [atI,atJ] using apart
  · rw [atI]; exact noI.mono_right (sub _ hb)
  · simpa only [atI,atJ] using apart.symm
  · exact (ab rfl).elim
  · rw [atJ]; exact noJ.mono_right (sub _ hb)
  · rw [atI]; exact (noI.mono_right (sub _ ha)).symm
  · rw [atJ]; exact (noJ.mono_right (sub _ ha)).symm
  · rw [oldAt _ ha,oldAt _ hb]; exact placed _ ha _ hb ab
theorem of_pairs (R : I → Finset K) (s : Finset I) (count : s.card=11)
    (pairs : ∀ i∈s, (R i).card=2) :
    ∃ h : I → K, ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  by_cases all : ∀ i∈s, pure (R i)
  · let label (i : s) : Fin 13 := ⟨(s.equivFin i).val,by have := (s.equivFin i).isLt; omega⟩
    have inj : Function.Injective label := by
      intro p q same
      apply s.equivFin.injective
      apply Fin.ext
      exact congrArg (fun k : Fin 13 => k.val) same
    have points (i : s) : ∃ x : K, x∈R i.val := by
      apply Finset.card_pos.mp
      rw [pairs _ i.property]; decide
    choose p marked using points
    let h (i : I) := if hi : i∈s then ((label ⟨i,hi⟩).val : K)-p ⟨i,hi⟩ else 0
    have position (i) (hi : i∈s) (x : K) (hx : x∈shift (R i) (h i)) : res x=label ⟨i,hi⟩ := by
      obtain ⟨a,ha,eq⟩ := mem_map.mp hx
      change a+h i=x at eq
      rw [←eq, res_add]
      simp only [h,dif_pos hi,res_sub,res_lift]
      rw [all i hi a ha _ (marked ⟨i,hi⟩)]
      abel
    refine ⟨h,?_⟩
    intro i hi j hj ne
    exact disjoint_left.mpr fun x hx hy => ne (congrArg Subtype.val
      (inj ((position i hi x hx).symm.trans (position j hj x hy))))
  · push Not at all
    obtain ⟨i,hi,bad⟩ := all
    exact pack_mixed R s count pairs i hi bad
end ToroidalSide39Pairs
namespace ToroidalSide39
open Finset ToroidalSmallColumns ToroidalThreeHorizontal ToroidalSide39Profiles
theorem rows_of_replicate {I K : Type*} [DecidableEq I] (R : I → Finset K) (s : Finset I)
    {count size : ℕ} (order : (List.replicate count size).Perm (s.toList.map (fun i => (R i).card))) :
    s.card=count ∧ ∀ i∈s, (R i).card=size := by
  constructor
  · simpa using order.length_eq.symm
  · intro i hi
    have h := order.mem_iff.mpr (List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩)
    exact (List.mem_replicate.mp h).2
theorem core (S : Finset (Fin 39 × Fin 39)) (size : S.card=39)
    (paired : ∀ p∈S, ∃ q∈S, q.2=p.2 ∧ q≠p) :
    ∃ v h : Fin 39 → Fin 39, ∀ j : Fin 39, ∃! p : Fin 39 × Fin 39,
      p∈S ∧ p.2+h (p.1+v p.2)=j := by
  apply ToroidalProfileBoard.core _ S size paired
  intro A total cols
  obtain ⟨v,sizes,perm,cases⟩ := ToroidalProfilePacking.arrange (emptyLimit:=11) (supportLimit:=8)
    (fun l => safe 0 l=true) exceptional ToroidalSide39Counts.choose classify A total cols
  let R := row A univ v
  let active := univ.filter (fun y => 2 ≤ (R y).card)
  refine ⟨v,?_⟩
  rcases cases with safe | ⟨ex,C,small,support⟩
  · exact ToroidalSide39Lists.of_size_order R active sizes perm (Or.inl safe)
  · simp only [exceptional,List.mem_cons,List.not_mem_nil,or_false] at ex
    rcases ex with h|h|h|h|h|h
    · exact ToroidalSharedRows.of_size_order R active sizes perm h C (by omega) (fun i _ => support i)
    · exact ToroidalSharedRows.of_size_order R active sizes perm h C (by omega) (fun i _ => support i)
    · exact ToroidalSide39Lists.of_size_order R active sizes perm (Or.inr (Or.inl h))
    · exact ToroidalSide39Lists.of_size_order R active sizes perm (Or.inr (Or.inr (Or.inl h)))
    · exact ToroidalSide39Lists.of_size_order R active sizes perm (Or.inr (Or.inr (Or.inr h)))
    · have result := rows_of_replicate R active (h ▸ perm)
      exact ToroidalSide39Pairs.of_pairs R active result.1 result.2
end ToroidalSide39
namespace ToroidalSide36Counts
def bound (sizes : List ℕ) : ℕ := sizes.foldl (fun e s => e*(36-s)/36) 36
private def lastFirst (k : ℕ) (l : List ℕ) :=
  l.drop (l.length-k) ++ l.take (l.length-k)
private theorem lastFirst_perm (k : ℕ) (l : List ℕ) : (lastFirst k l).Perm l := by
  simpa only [lastFirst,List.take_append_drop] using
    (List.perm_append_comm (l₁ := l.drop (l.length-k)) (l₂ := l.take (l.length-k)))
private def accepts (l : List ℕ) := decide (l=[9,9,9,9] ∨ bound l ≤ 10)
private def succeeds (l : List ℕ) := accepts (lastFirst 2 l) || accepts (lastFirst 3 l)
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
private theorem census_2_2_2_2_2_2_2_2 : audit 28 2 20 [2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_2_2_2_2 : audit 29 2 22 [2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2_2_2_2_2_2
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_2_2_2 : audit 30 2 24 [2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2_2_2_2_2
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_2_2 : audit 31 2 26 [2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2_2_2_2
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_2_3 : audit 31 3 25 [3,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_2 : audit 32 2 28 [2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2_2_2
  · exact census_2_2_2_2_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_3 : audit 32 3 27 [3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2 : audit 33 2 30 [2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2_2
  · exact census_2_2_2_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_3_3 : audit 32 3 26 [3,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_3 : audit 33 3 29 [3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_3_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2 : audit 34 2 32 [2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2
  · exact census_2_2_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_3_3_3 : audit 32 3 25 [3,3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_3_3 : audit 33 3 28 [3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_3_3_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_3 : audit 34 3 31 [3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_3_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_4 : audit 34 4 30 [4,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2 : audit 35 2 34 [2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2
  · exact census_2_3
  · exact census_2_4
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_3_3_3 : audit 33 3 27 [3,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_3_3 : audit 34 3 30 [3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_3_3_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_3 : audit 35 3 33 [3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_3_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_4 : audit 35 4 32 [4]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem audited : audit 36 2 36 []=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2
  · exact census_3
  · exact census_4
  all_goals decide +kernel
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
theorem choose (l : List ℕ) (sum : l.sum=36) (parts : ∀ x∈l, 2 ≤ x)
    (notNine : ¬ l.Perm [9,9,9,9]) :
    ∃ o : List ℕ, o.Perm l ∧ bound o ≤ 10 := by
  let sorted := l.mergeSort (fun a b => decide (a ≤ b))
  have perm : sorted.Perm l := List.mergeSort_perm _ _
  have ss : sorted.sum=36 := perm.sum_eq.trans sum
  have ps (x : ℕ) (hx : x∈sorted) : 2 ≤ x := parts x (perm.mem_iff.mp hx)
  have len : sorted.length ≤ 36 := (List.length_le_sum_of_one_le sorted
    (fun x hx => (by omega : 1 ≤ 2).trans (ps x hx))).trans_eq ss
  have order : sorted.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) l
  have check := audit_complete sorted [] 36 2 len (by decide) ps order (by simpa [ss] using audited)
  change succeeds sorted=true at check
  obtain ⟨o,p,achieved⟩ : ∃ o : List ℕ, o.Perm l ∧ accepts o=true := by
    rcases Bool.or_eq_true_iff.mp check with yes|yes
    · exact ⟨_,(lastFirst_perm 2 sorted).trans perm,yes⟩
    · exact ⟨_,(lastFirst_perm 3 sorted).trans perm,yes⟩
  rcases of_decide_eq_true achieved with nine|low
  · exact (notNine (by simpa only [nine] using p.symm)).elim
  · exact ⟨o,p,low⟩
end ToroidalSide36Counts
namespace ToroidalSide36Profiles
def cost (l : List ℕ) := (l.map (·-1)).sum
def safe (used : ℕ) : List ℕ → Bool
  | [] => true
  | k::xs => decide (k*used<36) && safe (used+k) xs
def exceptional : List (List ℕ) :=
  [[6,6],[5,4,4],List.replicate 5 3,List.replicate 10 2]
private def good (l : List ℕ) := if l.Pairwise (·≥·) then
    safe 0 l || decide (cost l=10 ∧ l∈exceptional) else true
private def audit : ℕ → ℕ → List ℕ → Bool
  | 0, _, acc => good acc.reverse
  | f+1, budget, acc => good acc.reverse && (List.range budget).all fun k =>
      audit f (budget-(k+1)) ((k+2)::acc)
private theorem audited : audit 10 10 []=true := by decide +kernel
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
    (total : cost l ≤ 10) : safe 0 l=true ∨ (cost l=10 ∧ l∈exceptional) := by
  have pos (x : ℕ) (hx : x∈l.map (·-1)) : 1 ≤ x := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have := small a ha
    omega
  have len : l.length ≤ 10 := by
    have b := List.length_le_sum_of_one_le (l.map (·-1)) pos
    simp only [List.length_map] at b
    exact b.trans total
  have result := complete l [] 10 10 len small total audited
  change good l=true at result
  unfold good at result
  rw [if_pos sorted] at result
  exact (Bool.or_eq_true_iff.mp result).imp_right of_decide_eq_true
end ToroidalSide36Profiles
namespace ToroidalSide36Two
open Finset ToroidalThreeHorizontal ToroidalSide35Difference
abbrev K := Fin 36
def room (r m : ℕ) := r=4 ∧ m ≤ 5
private theorem differences_le (A B : Finset K) : (diff A B).card ≤ A.card*B.card := by
  simpa only [diff,card_product] using (card_image_le (s:=A×ˢB) (f:=fun p => p.1-p.2))
private theorem certified (F A : Finset K) (u : K) (hu : u∈(diff F A)ᶜ) :
    Disjoint (shift A u) F := by
  apply disjoint_left.mpr
  intro x hx hit
  obtain ⟨a,ha,eq⟩ := mem_map.mp hx
  change a+u=x at eq
  apply mem_compl.mp hu
  have e : x-a=u := by rw [←eq]; abel
  exact mem_image.mpr ⟨(x,a),mem_product.mpr ⟨hit,ha⟩,e⟩
private theorem growth_case (P Q : Finset K) (s t u : ℕ)
    (hp : P.card=s) (hq : Q.card=s) (pos : 0 < s) (majority : s<2*u)
    (intersection : u+t ≤ 2*s)
    (exclude : ∀ k : Fin 37, k.val ∣ 36 → s ≤ k.val → k.val*u ≤ s*s → False) :
    t < (diff P Q).card := by
  by_contra! small
  obtain ⟨H,_,lo,hi⟩ := difference_subgroup_budget hp hq pos majority intersection small
  have dvd : Nat.card H ∣ 36 := by simpa using H.card_addSubgroup_dvd_card
  have le := Nat.le_of_dvd (show 0<36 by decide) dvd
  exact exclude ⟨Nat.card H,by omega⟩ dvd lo hi
private theorem two_from_sizes (F A B : Finset K) (r s u : ℕ)
    (ha : A.card=r) (hb : B.card=r) (pos : 0 < s) (majority : s<2*u)
    (intersection : u+r*r ≤ 2*s) (avail : s+F.card*r ≤ 36)
    (exclude : ∀ k : Fin 37, k.val ∣ 36 → s ≤ k.val → k.val*u ≤ s*s → False) :
    ∃ v w : K, Disjoint (shift A v) F ∧ Disjoint (shift B w) F ∧ Disjoint (shift A v) (shift B w) := by
  classical
  have good (X : Finset K) (size : X.card=r) : s ≤ ((diff F X)ᶜ).card := by
    have bound := differences_le F X
    rw [size] at bound
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨P,pA,pS⟩ := exists_subset_card_eq (good A ha)
  obtain ⟨Q,qB,qS⟩ := exists_subset_card_eq (good B hb)
  have big := growth_case P Q s (r*r) u pS qS pos majority intersection exclude
  have small := differences_le B A
  rw [ha,hb] at small
  have lt : (diff B A).card < (diff P Q).card := small.trans_lt big
  obtain ⟨d,has,miss⟩ := exists_mem_notMem_of_card_lt_card lt
  obtain ⟨⟨u,v⟩,mem,e⟩ := mem_image.mp has
  obtain ⟨pu,qv⟩ := mem_product.mp mem
  refine ⟨u,v,certified F A u (pA pu),certified F B v (qB qv),disjoint_left.mpr ?_⟩
  intro z za zb
  obtain ⟨a,ma,ea⟩ := mem_map.mp za
  obtain ⟨b,mb,eb⟩ := mem_map.mp zb
  change a+u=z at ea
  change b+v=z at eb
  change u-v=d at e
  apply miss
  refine mem_image.mpr ⟨(b,a),mem_product.mpr ⟨mb,ma⟩,?_⟩
  change b-a=d
  have eq : a+u=b+v := ea.trans eb.symm
  rw [←e]
  apply (sub_eq_sub_iff_add_eq_add).mpr
  simpa [add_comm,add_left_comm,add_assoc] using eq.symm
theorem two (F A B : Finset K) (r : ℕ) (ha : A.card=r) (hb : B.card=r) (capacity : room r F.card) :
    ∃ u v : K, Disjoint (shift A u) F ∧ Disjoint (shift B v) F ∧ Disjoint (shift A u) (shift B v) := by
  obtain ⟨rfl,cap⟩ := capacity
  exact two_from_sizes F A B 4 16 16 ha hb (by decide) (by decide) (by decide)
    (by omega) (by decide +kernel)
end ToroidalSide36Two
namespace ToroidalSide36Lists
open Finset ToroidalThreeHorizontal ToroidalSide36Profiles ToroidalSide36Two
variable {I : Type*} [DecidableEq I]
abbrev K := Fin 36
def supported (l : List ℕ) : Prop :=
  safe 0 l=true ∨ l=[5,4,4]
private inductive Plan : ℕ → List ℕ → Prop
  | done (used : ℕ) : Plan used []
  | step {used k : ℕ} {ks : List ℕ} (free : k*used<36) (rest : Plan (used+k) ks) :
      Plan used (k::ks)
  | both {used r : ℕ} (free : room r used) : Plan used [r,r]
private theorem of_safe (l : List ℕ) (used : ℕ) (ok : safe used l=true) : Plan used l := by
  induction l generalizing used with
  | nil => exact Plan.done _
  | cons k ks ih =>
    have parts : k*used<36 ∧ safe (used+k) ks=true := by simpa [safe] using ok
    exact Plan.step parts.1 (ih _ parts.2)
private theorem of_supported {l : List ℕ} (ok : supported l) :
    ∃ ordered : List ℕ, ordered.Perm l ∧ Plan 0 ordered := by
  rcases ok with greedy|rfl
  · exact ⟨l,.refl _,of_safe l 0 greedy⟩
  · exact ⟨_,.refl _,Plan.step (by decide) (Plan.both (by norm_num [room]))⟩
private theorem first (A F : Finset K) (small : A.card*F.card<36) :
    ∃ z : K, Disjoint (shift A z) F := by
  classical
  let bad := (F ×ˢ A).image (fun p => p.1-p.2)
  have few : bad.card < (univ : Finset K).card := by
    have cap : bad.card ≤ F.card*A.card := by
      simpa only [card_product] using (card_image_le (s:=F ×ˢ A) (f:=fun p => p.1-p.2))
    rw [card_univ,Fintype.card_fin]
    exact cap.trans_lt (by simpa [Nat.mul_comm] using small)
  obtain ⟨z,_,off⟩ := exists_mem_notMem_of_card_lt_card few
  refine ⟨z,disjoint_left.mpr ?_⟩
  intro y hy fy
  obtain ⟨a,ha,az⟩ := mem_map.mp hy
  change a+z=y at az
  apply off
  refine mem_image.mpr ⟨(y,a),mem_product.mpr ⟨fy,ha⟩,?_⟩
  change y-a=z
  rw [←az]
  abel
private theorem run (R : I → Finset K) {used : ℕ} {sizes : List ℕ} (schedule : Plan used sizes)
    (ids : List I) (hs : ids.map (fun i => (R i).card)=sizes) (nd : ids.Nodup)
    (F : Finset K) (cap : F.card ≤ used) :
    ∃ h : I → K, (∀ i∈ids, Disjoint (shift (R i) (h i)) F) ∧
      ∀ i∈ids, ∀ j∈ids, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  induction schedule generalizing ids F with
  | done used =>
    cases ids with
    | nil => exact ⟨fun _ => 0, by simp⟩
    | cons i xs => simp at hs
  | @step used k ks free rest ih =>
    cases ids with
    | nil => simp at hs
    | cons i xs =>
      obtain ⟨ki,tail⟩ := List.cons.inj hs
      obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nd
      obtain ⟨z,avoid⟩ := first (R i) F
        ((Nat.mul_le_mul_left (R i).card cap).trans_lt (by simpa only [ki] using free))
      let U := F ∪ shift (R i) z
      have bound : U.card ≤ used+k := by
        have hU := card_union_le F (shift (R i) z)
        simp only [shift,card_map,ki] at hU
        exact hU.trans (Nat.add_le_add_right cap k)
      obtain ⟨v,clear,dis⟩ := ih xs tail distinct U bound
      let h := Function.update v i z
      have hi : h i=z := by simp [h]
      have hx {j : I} (hj : j∈xs) : h j=v j := by
        have neq : j≠i := fun e => fresh (e ▸ hj)
        simp [h,Function.update_of_ne neq]
      refine ⟨h,?_,?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · simpa only [hi] using avoid
        · rw [hx hj]
          exact (clear j hj).mono_right (fun _ hy => mem_union_left _ hy)
      · intro a ha b hb ab
        rcases List.mem_cons.mp ha with ai|ax
        · subst a
          have bt := (List.mem_cons.mp hb).resolve_left ab.symm
          rw [hi,hx bt]
          exact ((clear b bt).mono_right (fun _ hy => mem_union_right _ hy)).symm
        · rcases List.mem_cons.mp hb with bi|bx
          · subst b
            rw [hx ax,hi]
            exact (clear a ax).mono_right (fun _ hy => mem_union_right _ hy)
          · rw [hx ax,hx bx]
            exact dis a ax b bx ab
  | @both used r capacity =>
    cases ids with
    | nil => simp at hs
    | cons i tail =>
      cases tail with
      | nil => simp at hs
      | cons j xs =>
        cases xs with
        | cons k ks => simp at hs
        | nil =>
          have hai : (R i).card=r := (List.cons.inj hs).1
          have haj : (R j).card=r := (List.cons.inj (List.cons.inj hs).2).1
          have ij : i≠j := by simpa using (List.nodup_cons.mp nd).1
          have roomF : room r F.card := by unfold room at *; omega
          obtain ⟨u,v,ui,vj,both⟩ := two F (R i) (R j) r hai haj roomF
          let h (l : I) := if l=i then u else v
          have hi : h i=u := by simp [h]
          have hj : h j=v := by simp [h,ij.symm]
          refine ⟨h,?_,?_⟩
          · intro l hl
            rcases (show l=i ∨ l=j by simpa using hl) with rfl|rfl
            · simpa only [hi] using ui
            · simpa only [hj] using vj
          · intro l hl k hk ne
            have lm : l=i ∨ l=j := by simpa using hl
            have km : k=i ∨ k=j := by simpa using hk
            rcases lm with rfl|rfl <;> rcases km with rfl|rfl
            · exact (ne rfl).elim
            · simpa only [hi,hj] using both
            · simpa only [hi,hj] using both.symm
            · exact (ne rfl).elim
theorem of_size_order (R : I → Finset K) (s : Finset I) (sizes : List ℕ)
    (order : sizes.Perm (s.toList.map (fun i => (R i).card))) (ok : supported sizes) :
    ∃ h : I → K, ∀ i∈s, ∀ j∈s, i≠j →
      Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  let size := fun i => (R i).card
  obtain ⟨ordered,reorder,schedule⟩ := of_supported ok
  have lift : Relation.Comp (fun nums xs => nums=List.map size xs) List.Perm ordered s.toList := by
    rw [List.eq_map_comp_perm]
    exact reorder.trans order
  obtain ⟨ids,ord,perm⟩ := lift
  obtain ⟨h,_,apart⟩ := run R schedule ids ord.symm (perm.nodup_iff.mpr s.nodup_toList) ∅ (by simp)
  have ss : ids.toFinset=s := (List.toFinset_eq_of_perm _ _ perm).trans s.toList_toFinset
  refine ⟨h,?_⟩
  rw [←ss]
  exact fun i hi j hj => apart i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj)
end ToroidalSide36Lists
namespace ToroidalSide36Equal
open Finset ToroidalThreeHorizontal ToroidalSide35Difference Fin.NatCast
abbrev K := Fin 36
def pure (M : ℕ) (A : Finset K) := ∀ x∈A, ∀ y∈A, M•x=M•y
private theorem diff_le (A B : Finset K) : (diff A B).card ≤ A.card*B.card := by
  simpa only [diff,card_product] using card_image_le (s:=A×ˢB) (f:=fun z => z.1-z.2)
private theorem common {A B P Q : Finset K} {m M : ℕ} (a : A.card=m) (b : B.card=m)
    (p : P.card=M) (q : Q.card=M) (Mpos : 0 < M) (sq : m*m=M)
    (incl : diff P Q ⊆ diff B A) : pure M A := by
  have small : (diff B A).card ≤ M := by simpa [a,b,sq] using diff_le B A
  obtain ⟨H,carrier,lo,hi⟩ := difference_subgroup_budget (u:=M) p q Mpos (by omega) (by omega)
    ((card_le_card incl).trans small)
  have ord : Nat.card H=M := le_antisymm (Nat.le_of_mul_le_mul_right hi Mpos) lo
  have together (x) (hx : x∈P) (y) (hy : y∈P) : M•x=M•y := by
    have hd : x-y∈H := by
      change x-y∈(H : Set K); rw [carrier]
      exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩
    let d : H := ⟨x-y,hd⟩
    have killed : M•d=0 := by rw [←ord]; exact card_nsmul_eq_zero'
    have eq := congrArg (fun z : H => (z:K)) killed
    change M•(x-y)=0 at eq
    exact sub_eq_zero.mp (by simpa only [nsmul_sub] using eq)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < Q.card by omega)
  let T := P.map (Equiv.subRight y).toEmbedding
  have sub : T⊆diff B A := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    exact incl (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)
  have eqT : T=diff B A := Finset.eq_of_subset_of_card_le sub (by simpa [T,p] using small)
  have showPure : pure M (diff B A) := by
    rw [←eqT]
    intro c hc e he
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hc
    obtain ⟨z,hz,rfl⟩ := mem_map.mp he
    change M•(x-y)=M•(z-y)
    rw [nsmul_sub,nsmul_sub,together _ hx _ hz]
  have mp : 0 < m := by
    by_contra! z
    have ez : m=0 := by omega
    simp [ez] at sq
    omega
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < B.card by omega)
  intro x hx z hz
  have mx : c-x∈diff B A := mem_image.mpr ⟨(c,x),mem_product.mpr ⟨hc,hx⟩,rfl⟩
  have mz : c-z∈diff B A := mem_image.mpr ⟨(c,z),mem_product.mpr ⟨hc,hz⟩,rfl⟩
  exact sub_right_inj.mp (by simpa only [nsmul_sub] using showPure _ mx _ mz)
private theorem avoid (F A : Finset K) {u : K} (hu : u∈(diff F A)ᶜ) : Disjoint (shift A u) F := by
  apply disjoint_left.mpr
  intro z ha hz
  obtain ⟨x,hx,eq⟩ := mem_map.mp ha
  change x+u=z at eq
  apply mem_compl.mp hu
  refine mem_image.mpr ⟨(z,x),mem_product.mpr ⟨hz,hx⟩,?_⟩
  change z-x=u
  rw [←eq]; abel
private theorem exact_two (F A B : Finset K) (m M : ℕ) (cap : F.card*m+M ≤ 36)
    (a : A.card=m) (b : B.card=m) (positive : 0 < M) (square : m*m=M) (mixed : ¬pure M A) :
    ∃ u v : K, Disjoint (shift A u) F ∧ Disjoint (shift B v) F ∧ Disjoint (shift A u) (shift B v) := by
  classical
  have enough (D : Finset K) (sz : D.card=m) : M ≤ ((diff F D)ᶜ).card := by
    have bound := diff_le F D
    rw [sz] at bound
    rw [card_compl,Fintype.card_fin]
    omega
  obtain ⟨P,hp,p⟩ := exists_subset_card_eq (enough A a)
  obtain ⟨Q,hq,q⟩ := exists_subset_card_eq (enough B b)
  have escapes : ¬diff P Q⊆diff B A := fun inc => mixed (common a b p q positive square inc)
  obtain ⟨d,has,miss⟩ := not_subset.mp escapes
  obtain ⟨⟨u,v⟩,mem,de⟩ := mem_image.mp has
  refine ⟨u,v,avoid F A (hp (mem_product.mp mem).1),avoid F B (hq (mem_product.mp mem).2),disjoint_left.mpr ?_⟩
  intro z za zb
  obtain ⟨x,mx,ex⟩ := mem_map.mp za
  obtain ⟨y,my,ey⟩ := mem_map.mp zb
  change x+u=z at ex
  change y+v=z at ey
  change u-v=d at de
  apply miss
  refine mem_image.mpr ⟨(y,x),mem_product.mpr ⟨my,mx⟩,?_⟩
  change y-x=d
  rw [←de]
  apply sub_eq_sub_iff_add_eq_add.mpr
  simpa [add_comm] using ey.trans ex.symm
def parameters (m t : ℕ) := (m=2 ∧ t=9) ∨ (m=3 ∧ t=4)
variable {I : Type*} [DecidableEq I]
theorem pack_mixed (R : I → Finset K) (s : Finset I) (m t : ℕ) (par : parameters m t)
    (count : s.card=t+1) (sizes : ∀ i∈s, (R i).card=m) (i : I) (hi : i∈s)
    (mixed : ¬ pure (m*m) (R i)) :
    ∃ h : I → K, ∀ a∈s, ∀ b∈s, a≠b → Disjoint (shift (R a) (h a)) (shift (R b) (h b)) := by
  classical
  have tp : 2 ≤ t := by rcases par with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have ci := card_erase_of_mem hi
  obtain ⟨j,hj⟩ := card_pos.mp (show 0<(s.erase i).card by omega)
  let old := (s.erase i).erase j
  have sizeOld : old.card=t-1 := by dsimp [old]; rw [card_erase_of_mem hj]; omega
  have inS : old ⊆ s := (erase_subset _ _).trans (erase_subset _ _)
  have ne : i≠j := (mem_erase.mp hj).1.symm
  have ni : i∉old := fun h => notMem_erase _ _ ((erase_subset _ _) h)
  have nj : j∉old := notMem_erase _ _
  obtain ⟨h₀,sep⟩ := ToroidalPairPlacementBase.ordered_pack R old (by
    intro u incl x hx _
    have sx := sizes x (inS (incl hx))
    have c := card_le_card incl
    have less := card_erase_lt_of_mem hx
    calc
      _ = ∑ _y∈u.erase x, m*m := sum_congr rfl (fun y hy => by
        rw [sx,sizes y (inS (incl (mem_of_mem_erase hy)))])
      _ < Fintype.card K := by
        simp only [sum_const,nsmul_eq_mul,Fintype.card_fin,Nat.cast_id]
        rcases par with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega)
  have placed (a) (ha : a∈old) (b) (hb : b∈old) (ab : a≠b) :
      Disjoint (shift (R a) (h₀ a)) (shift (R b) (h₀ b)) := by
    apply disjoint_left.mpr
    intro z za zb
    obtain ⟨x,mx,ex⟩ := mem_map.mp za
    obtain ⟨y,my,ey⟩ := mem_map.mp zb
    exact sep a ha b hb ab x mx y my (ex.trans ey.symm)
  let F := old.biUnion (fun l => shift (R l) (h₀ l))
  have bound : F.card ≤ old.card*m := calc
    _ ≤ ∑ l∈old, (R l).card := by
      simpa [F,shift] using (card_biUnion_le (s:=old) (t:=fun l => shift (R l) (h₀ l)))
    _ = ∑ _l∈old, m := sum_congr rfl (fun l hl => sizes l (inS hl))
    _ = _ := by simp
  have fc : F.card*m+m*m ≤ 36 := by rcases par with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have pos : 0 < m*m := by rcases par with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  obtain ⟨u,v,noI,noJ,apart⟩ := exact_two F (R i) (R j) m (m*m) fc (sizes i hi) (sizes j (mem_of_mem_erase hj)) pos rfl mixed
  let h (l : I) := if l=i then u else if l=j then v else h₀ l
  have atI : h i=u := by simp [h]
  have atJ : h j=v := by simp [h,ne.symm]
  have oldAt (l) (hl : l∈old) : h l=h₀ l := by
    have p : l≠i := fun e => ni (e ▸ hl)
    have q : l≠j := fun e => nj (e ▸ hl)
    simp [h,p,q]
  have sub (l) (hl : l∈old) : shift (R l) (h l) ⊆ F := by
    rw [oldAt l hl]
    exact fun _ hz => mem_biUnion.mpr ⟨l,hl,hz⟩
  have cases (a) (ha : a∈s) : a=i ∨ a=j ∨ a∈old := by
    by_cases aI : a=i
    · exact Or.inl aI
    by_cases aJ : a=j
    · exact Or.inr (Or.inl aJ)
    exact Or.inr (Or.inr (mem_erase.mpr ⟨aJ,mem_erase.mpr ⟨aI,ha⟩⟩))
  refine ⟨h,?_⟩
  intro a ha b hb ab
  rcases cases a ha with rfl|rfl|ha <;> rcases cases b hb with rfl|rfl|hb
  · exact (ab rfl).elim
  · simpa only [atI,atJ] using apart
  · rw [atI]; exact noI.mono_right (sub _ hb)
  · simpa only [atI,atJ] using apart.symm
  · exact (ab rfl).elim
  · rw [atJ]; exact noJ.mono_right (sub _ hb)
  · rw [atI]; exact (noI.mono_right (sub _ ha)).symm
  · rw [atJ]; exact (noJ.mono_right (sub _ ha)).symm
  · rw [oldAt _ ha,oldAt _ hb]; exact placed _ ha _ hb ab
end ToroidalSide36Equal
namespace ToroidalSide36Equal
open Finset ToroidalThreeHorizontal ToroidalSide35Difference Fin.NatCast
def kernel (M : ℕ) : Finset K := univ.filter (fun x => M•x=0)
def shapes (m : ℕ) := ((kernel (m*m)).powersetCard m).filter (fun A => (0:K)∈A)
private noncomputable def step (A : Finset K) : K :=
  if h : ∃ d∈diff A A, d ≠ 0 then h.choose else 0
private theorem valid (A : Finset K) (size : 2 ≤ A.card) : step A∈diff A A ∧ step A ≠ 0 := by
  classical
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp size
  have existsD : ∃ d∈diff A A, d≠0 :=
    ⟨a-b,mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩,sub_ne_zero.mpr ne⟩
  simpa [step,existsD] using existsD.choose_spec
private def tag (d : K) : Fin 4 :=
  let k := min d.val (-d).val
  if k=4 ∨ k=9 then 0 else if k=8 ∨ k=18 then 1 else if k=12 then 2 else 3
noncomputable def kind (A : Finset K) := tag (step A)
private theorem tag4 : ∀ a b : K, (4:ℕ)•a=0 → 4•b=0 → a≠0 → b≠0 → tag a=tag b → a=b ∨ a= -b := by decide +kernel
private theorem tag9 : ∀ a b : K, (9:ℕ)•a=0 → 9•b=0 → a≠0 → b≠0 → tag a=tag b → a=b ∨ a= -b := by decide +kernel
private theorem in_kernel {m : ℕ} {A : Finset K} (h : A∈shapes m) {d : K} (hd : d∈diff A A) : (m*m)•d=0 := by
  have sub := (mem_powersetCard.mp (mem_filter.mp h).1).1
  obtain ⟨⟨x,y⟩,mem,eq⟩ := mem_image.mp hd
  obtain ⟨hx,hy⟩ := mem_product.mp mem
  change x-y=d at eq
  have xc := (mem_filter.mp (sub hx)).2
  have yc := (mem_filter.mp (sub hy)).2
  rw [←eq,nsmul_sub,xc,yc,sub_self]
private theorem diff_small {A B : Finset K} {d : K} (nonzero : d≠0) (da : d∈diff A A) (db : d∈diff B B) :
    (diff A B).card < A.card*B.card := by
  obtain ⟨⟨a₁,a₂⟩,ma,eA⟩ := mem_image.mp da
  obtain ⟨⟨b₁,b₂⟩,mb,eB⟩ := mem_image.mp db
  obtain ⟨h₁,h₂⟩ := mem_product.mp ma
  obtain ⟨h₃,h₄⟩ := mem_product.mp mb
  change a₁-a₂=d at eA
  change b₁-b₂=d at eB
  have same : a₁-b₁=a₂-b₂ := calc
    _ = (a₁-a₂)+(a₂-b₁) := by abel
    _ = (b₁-b₂)+(a₂-b₁) := by rw [eA,eB]
    _ = _ := by abel
  let f (p : K×K) := p.1-p.2
  have no : ¬ Set.InjOn f (A×ˢB : Finset (K×K)) := by
    intro inj
    have clash := inj (x₁:=(a₁,b₁)) (x₂:=(a₂,b₂)) (mem_product.mpr ⟨h₁,h₃⟩) (mem_product.mpr ⟨h₂,h₄⟩) same
    have first : a₁=a₂ := congrArg Prod.fst clash
    exact nonzero (by simpa [first] using eA.symm)
  have le := card_image_le (s:=A×ˢB) (f:=f)
  have strict := lt_of_le_of_ne le (fun eq => no (card_image_iff.mp eq))
  simpa [diff,f] using strict
theorem local_pair {m t : ℕ} (par : parameters m t) {A B : Finset K} (a : A∈shapes m) (b : B∈shapes m)
    (same : kind A=kind B) : ∃ z∈kernel (m*m), Disjoint A (shift B z) := by
  have ac := (mem_powersetCard.mp (mem_filter.mp a).1).2
  have bc := (mem_powersetCard.mp (mem_filter.mp b).1).2
  have large : 2 ≤ m := by rcases par with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  obtain ⟨da,an⟩ := valid A (by omega)
  obtain ⟨db,bn⟩ := valid B (by omega)
  have ak := in_kernel a da
  have bk := in_kernel b db
  have sign : step A=step B ∨ step A= -(step B) := by
    rcases par with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact tag4 _ _ ak bk an bn same
    · exact tag9 _ _ ak bk an bn same
  have common : step A∈diff B B := by
    rcases sign with p|p
    · rwa [p]
    · obtain ⟨⟨x,y⟩,mem,eq⟩ := mem_image.mp db
      change x-y=step B at eq
      exact mem_image.mpr ⟨(y,x),mem_product.mpr ⟨(mem_product.mp mem).2,(mem_product.mp mem).1⟩,
        by change y-x=step A; rw [p,←eq]; abel⟩
  have small := diff_small an da common
  have cap : (kernel (m*m)).card=m*m := by rcases par with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  rw [ac,bc,←cap] at small
  obtain ⟨z,hz,free⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨z,hz,disjoint_left.mpr ?_⟩
  intro x hx hb
  obtain ⟨v,hv,eq⟩ := mem_map.mp hb
  change v+z=x at eq
  apply free
  exact mem_image.mpr ⟨(x,v),mem_product.mpr ⟨hx,hv⟩,by change x-v=z; rw [←eq]; abel⟩
end ToroidalSide36Equal
namespace ToroidalSide36Equal
open Finset ToroidalThreeHorizontal Fin.NatCast
variable {I : Type*} [DecidableEq I]
private theorem labels2 : ∀ a b : Fin 9, (4:ℕ)•(a.val : K)=4•(b.val : K) → a=b := by decide +kernel
private theorem labels3 : ∀ a b : Fin 4, (9:ℕ)•(a.val : K)=9•(b.val : K) → a=b := by decide +kernel
private theorem pack_pure (R : I → Finset K) (s : Finset I) (m t : ℕ) (par : parameters m t)
    (count : s.card=t+1) (sizes : ∀ i∈s, (R i).card=m) (all : ∀ i∈s, pure (m*m) (R i)) :
    ∃ h : I → K, ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  let M := m*m
  have mp : 0 < m := by rcases par with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have tp : 4 ≤ t := by rcases par with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have existsMark (i : s) : ∃ x, x∈R i.val := card_pos.mp ((sizes i.val i.property).symm ▸ mp)
  choose point mark using existsMark
  let N (i : s) := shift (R i.val) (-point i)
  have normalized (i : s) : N i∈shapes m := by
    apply mem_filter.mpr
    refine ⟨mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
    · intro x hx
      obtain ⟨a,ha,eq⟩ := mem_map.mp hx
      change a+ -point i=x at eq
      rw [←eq]
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      rw [nsmul_add,smul_neg,all i.val i.property _ ha _ (mark i)]; simp
    · simpa [N,shift] using sizes i.val i.property
    · exact mem_map.mpr ⟨point i,mark i,by change point i + -point i = 0; simp⟩
  let color (i : s) := kind (N i)
  have noninj : ¬Function.Injective color := by
    intro inj
    have h := Fintype.card_le_of_injective color inj
    simp only [Fintype.card_coe,Fintype.card_fin] at h
    omega
  have duplicates : ∃ i j : s, color i=color j ∧ i≠j := by
    by_contra! none
    exact noninj (fun _ _ eq => none _ _ eq)
  obtain ⟨i,j,same,ne⟩ := duplicates
  obtain ⟨z,zk,apart⟩ := local_pair par (normalized i) (normalized j) same
  have killed : M•z=0 := (mem_filter.mp zk).2
  let others := (univ : Finset s).erase j
  have cs : others.card=t := by simp [others,count]
  let child (a : s) : others := if eq : a=j then ⟨i,mem_erase.mpr ⟨ne,mem_univ _⟩⟩ else ⟨a,mem_erase.mpr ⟨eq,mem_univ _⟩⟩
  let index : others ≃ Fin t := Finset.equivFinOfCardEq cs
  let label (a : s) : Fin t := index (child a)
  let base (a : s) : K := (label a).val
  let extra (a : s) : K := if a=j then z else 0
  have extraZero (a : s) : M•extra a=0 := by by_cases e:a=j <;> simp [extra,e,killed]
  let move (a : s) := base a + extra a - point a
  let h (a : I) := if ha : a∈s then move ⟨a,ha⟩ else 0
  have represent (a : s) (x : K) (hx : x∈shift (R a.val) (move a)) :
      ∃ l∈N a, x=l+extra a+base a := by
    obtain ⟨u,hu,eq⟩ := mem_map.mp hx
    change u+move a=x at eq
    refine ⟨u + -point a,mem_map.mpr ⟨u,hu,rfl⟩,?_⟩
    rw [←eq]; dsimp only [move]; abel
  have zeroPoint (a : s) (x) (hx : x∈N a) : M•x=0 :=
    (mem_filter.mp ((mem_powersetCard.mp (mem_filter.mp (normalized a)).1).1 hx)).2
  have key : ∀ a b : Fin t, M•(a.val : K)=M•(b.val : K) → a=b := by
    rcases par with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact labels2
    · exact labels3
  have pair_ok (a b : s) (ab : a≠b) : Disjoint (shift (R a.val) (move a)) (shift (R b.val) (move b)) := by
    apply disjoint_left.mpr
    intro x xa xb
    obtain ⟨u,hu,eu⟩ := represent a x xa
    obtain ⟨v,hv,ev⟩ := represent b x xb
    have eq := congrArg (fun y : K => M•y) (eu.symm.trans ev)
    simp only [nsmul_add,zeroPoint _ _ hu,zeroPoint _ _ hv,extraZero,zero_add] at eq
    have sameLabel := key (label a) (label b) eq
    have sameBase : base a=base b := congrArg (fun l : Fin t => (l.val : K)) sameLabel
    rw [sameBase] at eu
    have within := add_right_cancel (eu.symm.trans ev)
    have folded := congrArg Subtype.val (index.injective sameLabel)
    change (child a).val=(child b).val at folded
    by_cases aj : a=j <;> by_cases bj : b=j
    · exact ab (aj.trans bj.symm)
    · subst a
      have ib : i=b := by simpa [child,bj] using folded
      subst b
      have last : v=u+z := by simpa [extra,ne] using within.symm
      exact disjoint_left.mp apart hv (mem_map.mpr ⟨u,hu,last.symm⟩)
    · subst b
      have ai : a=i := by simpa [child,aj] using folded
      subst a
      have last : u=v+z := by simpa [extra,ne] using within
      exact disjoint_left.mp apart hu (mem_map.mpr ⟨v,hv,last.symm⟩)
    · exact ab (by simpa [child,aj,bj] using folded)
  refine ⟨h,?_⟩
  intro a ha b hb ne'
  simpa [h,ha,hb] using pair_ok ⟨a,ha⟩ ⟨b,hb⟩ (fun e => ne' (congrArg Subtype.val e))
theorem of_equal (R : I → Finset K) (s : Finset I) (m t : ℕ) (par : parameters m t)
    (count : s.card=t+1) (sizes : ∀ i∈s, (R i).card=m) :
    ∃ h : I → K, ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  by_cases all : ∀ i∈s, pure (m*m) (R i)
  · exact pack_pure R s m t par count sizes all
  · push Not at all
    obtain ⟨i,hi,bad⟩ := all
    exact pack_mixed R s m t par count sizes i hi bad
end ToroidalSide36Equal
namespace ToroidalSide36Sixes
open Finset ToroidalSmallColumns ToroidalThreeHorizontal
abbrev K := Fin 36
def active (R : K → Finset K) := univ.filter (fun y => 2≤(R y).card)
private theorem horizontal (T : K → Finset K) (i j : K) (ci : (T i).card=5) (cj : (T j).card=6)
    (light : ∀ y, y≠i → y≠j → (T y).card ≤ 2) (total : (∑ y∈active T, (T y).card) ≤ 17) :
    ∃ h : K → K, ∀ a∈active T, ∀ b∈active T, a≠b →
      Disjoint (shift (T a) (h a)) (shift (T b) (h b)) := by
  classical
  obtain ⟨h,placed⟩ := ToroidalPairPlacementBase.ordered_pack T (active T) (by
    intro s sub k hk least
    change _ < 36
    by_cases short : (T k).card ≤ 2
    · have inc : s.erase k ⊆ active T := (erase_subset _ _).trans sub
      have bound := (sum_le_sum_of_subset_of_nonneg (f:=fun y => (T y).card) inc (by intros; omega)).trans total
      rw [←Finset.mul_sum]
      exact (Nat.mul_le_mul short bound).trans_lt (by decide)
    · have which (y : K) (hy : y∈s) : y=i ∨ y=j := by
        by_contra! no
        have := light y no.1 no.2
        have := least y hy
        omega
      have two (u v : K) (only : ∀ y∈s, y=u ∨ y=v) (uv : (T u).card*(T v).card<36) :
          (∑ y∈s.erase u, (T u).card*(T y).card)<36 := by
        have inc : s.erase u ⊆ {v} := by
          intro y hy
          obtain ⟨ne,mem⟩ := mem_erase.mp hy
          exact mem_singleton.mpr ((only y mem).resolve_left ne)
        have b := sum_le_sum_of_subset_of_nonneg (f:=fun y => (T u).card*(T y).card) inc (by intros; omega)
        exact (by simpa using b : (∑ y∈s.erase u, (T u).card*(T y).card)≤(T u).card*(T v).card).trans_lt uv
      rcases which k hk with rfl|rfl
      · exact two _ _ which (by rw [ci,cj]; decide)
      · exact two _ _ (fun y hy => (which y hy).symm) (by rw [cj,ci]; decide))
  refine ⟨h,fun a ha b hb ne => disjoint_left.mpr ?_⟩
  intro x hx hy
  obtain ⟨u,hu,eu⟩ := mem_map.mp hx
  obtain ⟨v,hv,ev⟩ := mem_map.mp hy
  exact placed a ha b hb ne u hu v hv (eu.trans ev.symm)
private theorem move (A : K → Finset K) (v : K → K) (i j c : K) (ij : i≠j)
    (ci : (row A univ v i).card=6) (cj : (row A univ v j).card=6)
    (old : ∀ y, y≠i → y≠j → (row A univ v y).card ≤ 1)
    (atI : c∈row A univ v i) (offJ : c∉row A univ v j) (few : (A c).card ≤ 3) :
    ∃ w h : K → K, ∀ a∈active (row A univ w), ∀ b∈active (row A univ w), a≠b →
      Disjoint (shift (row A univ w a) (h a)) (shift (row A univ w b) (h b)) := by
  classical
  let R := row A univ v
  let bad := (({i,j} : Finset K) ×ˢ (A c)).image (fun p => p.1-p.2)
  have qb : bad.card ≤ 2*(A c).card := by
    simpa only [bad,card_product,card_pair ij] using
      (card_image_le (s:=({i,j}:Finset K) ×ˢ (A c)) (f:=fun p : K × K => p.1-p.2))
  obtain ⟨t,_,good⟩ := exists_mem_notMem_of_card_lt_card
    (show bad.card < (univ : Finset K).card by rw [card_univ,Fintype.card_fin]; omega)
  let L := (A c).image (fun x => x+t)
  have lcount : L.card=(A c).card := card_image_of_injective _ (fun _ _ eq => add_right_cancel eq)
  have avoid (y : K) (hy : y∈({i,j}:Finset K)) : y∉L := by
    intro hit
    obtain ⟨x,hx,eq⟩ := mem_image.mp hit
    apply good
    exact mem_image.mpr ⟨(y,x),mem_product.mpr ⟨hy,hx⟩,show y-x=t by rw [←eq]; abel⟩
  have il : i∉L := avoid i (by simp)
  have jl : j∉L := avoid j (by simp)
  let w := Function.update v c t
  let T := row A univ w
  have same (y d : K) (dc : d≠c) : d∈T y ↔ d∈R y := by simp [T,R,row,w,Function.update_of_ne dc]
  have changed (y : K) : c∈T y ↔ y∈L := by
    change c∈row A univ w y ↔ y∈(A c).image (fun x => x+t)
    simp only [row,mem_filter,mem_univ,true_and,w,Function.update_self,mem_image]
    constructor
    · intro hy; exact ⟨y-t,hy,sub_add_cancel _ _⟩
    · rintro ⟨x,hx,rfl⟩; simpa using hx
  have kept (y : K) (off : y∉L) : T y=(R y).erase c := by
    ext d
    by_cases dc : d=c
    · subst d; simp [changed,off]
    · simp [dc,same y d dc]
  have ci' : (T i).card=5 := by rw [kept i il,card_erase_of_mem atI,ci]
  have cj' : (T j).card=6 := by rw [kept j jl,erase_eq_of_notMem offJ,cj]
  have light (y : K) (yi : y≠i) (yj : y≠j) : (T y).card ≤ 2 := by
    have inc : T y ⊆ insert c (R y) := by
      intro d hd
      by_cases dc : d=c
      · simpa only [dc] using mem_insert_self c (R y)
      · exact mem_insert_of_mem ((same y d dc).mp hd)
    have b := (card_le_card inc).trans (card_insert_le _ _)
    have := old y yi yj
    change (row A univ v y).card + 1 ≥ (T y).card at b
    omega
  have incl : active T ⊆ insert i (insert j L) := by
    intro y hy
    by_contra! outside
    have h := (mem_filter.mp hy).2
    have none : y≠i ∧ y≠j ∧ y∉L := by simpa using outside
    rw [kept y none.2.2] at h
    have b := card_le_card (erase_subset c (R y))
    have o := old y none.1 none.2.1
    change (R y).card ≤ 1 at o
    omega
  have limited : (∑ y∈L, (T y).card) ≤ 2*L.card := by
    calc
      _ ≤ ∑ _y∈L, 2 := sum_le_sum (fun y hy => light y (fun e => il (e ▸ hy)) (fun e => jl (e ▸ hy)))
      _ = _ := by simp [Nat.mul_comm]
  have total := sum_le_sum_of_subset_of_nonneg (f:=fun y => (T y).card) incl (by intros; omega)
  rw [sum_insert (show i∉insert j L by simp [ij,il]),sum_insert jl,ci',cj'] at total
  exact ⟨w,horizontal T i j ci' cj' light (by omega)⟩
set_option maxHeartbeats 800000 in
theorem of_size_order (A : K → Finset K) (v : K → K) (mass : (∑ i, (A i).card)=36)
    (sizes : List ℕ) (order : sizes.Perm ((active (row A univ v)).toList.map (fun i => (row A univ v i).card)))
    (shape : sizes=[6,6]) :
    ∃ w h : K → K, ∀ a∈active (row A univ w), ∀ b∈active (row A univ w), a≠b →
      Disjoint (shift (row A univ w a) (h a)) (shift (row A univ w b) (h b)) := by
  classical
  let R := row A univ v
  let s := active R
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
  have member (l : K) : l∈s ↔ l=i ∨ l=j := by rw [←same]; simp
  have cards : (R i).card=6 ∧ (R j).card=6 := by simpa [size] using ord.symm.trans shape
  let U := R i ∪ R j
  by_cases cap : U.card ≤ 10
  · refine ⟨v,ToroidalSharedRows.of_size_order R s sizes order shape U (by omega) ?_⟩
    intro y hy
    rcases (member y).mp hy with rfl|rfl
    · exact subset_union_left
    · exact subset_union_right
  have light (y : K) (yi : y≠i) (yj : y≠j) : (R y).card ≤ 1 := by
    by_contra! big
    have hy : y∈s := mem_filter.mpr ⟨mem_univ _,big⟩
    exact ((member y).mp hy).elim yi yj
  let D := U \ (R i ∩ R j)
  have least : 10 ≤ D.card := by
    have inc : R i∩R j ⊆ U := (inter_subset_left).trans subset_union_left
    have a := card_sdiff_add_card_eq_card inc
    have b := card_union_add_card_inter (R i) (R j)
    change D.card+(R i∩R j).card=U.card at a
    change U.card+(R i∩R j).card=(R i).card+(R j).card at b
    omega
  obtain ⟨c,hc,small⟩ : ∃ c∈D, (A c).card ≤ 3 := by
    by_contra! many
    have b : 4*D.card ≤ ∑ c∈D, (A c).card := by
      calc
        _ = ∑ _c∈D, (4:ℕ) := by simp [Nat.mul_comm]
        _ ≤ _ := sum_le_sum (fun c h => Nat.succ_le_of_lt (many c h))
    have upper := (sum_le_sum_of_subset_of_nonneg (f:=fun c => (A c).card) (subset_univ D) (by intros; omega)).trans mass.le
    omega
  have pick : c∈R i∪R j ∧ c∉R i∩R j := mem_sdiff.mp hc
  obtain ⟨union,notBoth⟩ := pick
  rcases mem_union.mp union with left|right
  · have off : c∉R j := fun h => notBoth (mem_inter.mpr ⟨left,h⟩)
    exact move A v i j c ij cards.1 cards.2 light left off small
  · have off : c∉R i := fun h => notBoth (mem_inter.mpr ⟨h,right⟩)
    exact move A v j i c ij.symm cards.2 cards.1 (fun y a b => light y b a) right off small
end ToroidalSide36Sixes
namespace ToroidalSide36Maximum
open Finset ToroidalSmallColumns
abbrev K := Fin 36
theorem few_per_column (A : K → Finset K) (v : K → K)
    (optimal : ∀ w : K → K,
      (univ.filter (fun y => (row A univ v y).card=0)).card ≤
      (univ.filter (fun y => (row A univ w y).card=0)).card)
    (holes : (univ.filter (fun y => (row A univ v y).card=0)).card=11)
    (i : K) (nine : (A i).card=9) :
    ((univ.filter (fun y => 2 ≤ (row A univ v y).card)).filter
      (fun y => i∈row A univ v y)).card ≤ 5 := by
  classical
  let E := univ.filter (fun y => ∀ j : K, j≠i → y-v j∉A j)
  let U := univ.filter (fun y => (row A univ v y).card=0)
  let M := (univ.filter (fun y => 2 ≤ (row A univ v y).card)).filter (fun y => i∈row A univ v y)
  let T := (A i).map (Equiv.addRight (v i)).toEmbedding
  have memT (y : K) : y∈T ↔ i∈row A univ v y := by
    constructor
    · intro hy
      obtain ⟨x,hx,e⟩ := mem_map.mp hy
      change x+v i=y at e
      exact mem_filter.mpr ⟨mem_univ _,(eq_sub_iff_add_eq.mpr e) ▸ hx⟩
    · intro hi
      exact mem_map.mpr ⟨y-v i,(mem_filter.mp hi).2,sub_add_cancel _ _⟩
  have one (y : K) (he : y∈E) : row A univ v y ⊆ {i} := by
    intro j hj
    by_contra miss
    have ne : j≠i := fun e => miss (by simp [e])
    exact (mem_filter.mp he).2 j ne (mem_filter.mp hj).2
  have single (y : K) (hi : y∈T) (hl : ¬2 ≤ (row A univ v y).card) : y∈E := by
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    intro j ne hj
    have inc : ({i,j} : Finset K) ⊆ row A univ v y := by
      intro k hk
      simp only [mem_insert,mem_singleton] at hk
      rcases hk with rfl|rfl
      · exact (memT _).mp hi
      · exact mem_filter.mpr ⟨mem_univ _,hj⟩
    have c := card_le_card inc
    have two : ({i,j} : Finset K).card=2 := by simp [Ne.symm ne]
    omega
  have e : E=U ∪ (T \ M) := by
    ext y
    constructor
    · intro he
      by_cases hu : y∈U
      · exact mem_union_left _ hu
      · have notEmpty : (row A univ v y).Nonempty := by
          apply card_pos.mp
          have nz : (row A univ v y).card≠0 := fun h => hu (mem_filter.mpr ⟨mem_univ _,h⟩)
          omega
        obtain ⟨j,hj⟩ := notEmpty
        have ji := mem_singleton.mp (one _ he hj)
        have light := card_le_card (one _ he)
        exact mem_union_right _ (mem_sdiff.mpr ⟨(memT _).mpr (ji ▸ hj),fun hm =>
          (by simpa using light : (row A univ v y).card ≤ 1).not_gt ((mem_filter.mp (mem_filter.mp hm).1).2)⟩)
    · intro hy
      rcases mem_union.mp hy with hu|ht
      · have empty := card_eq_zero.mp (mem_filter.mp hu).2
        apply mem_filter.mpr ⟨mem_univ _,?_⟩
        intro j _ h
        have mem : j∈row A univ v y := mem_filter.mpr ⟨mem_univ _,h⟩
        simp [empty] at mem
      · obtain ⟨ht,hm⟩ := mem_sdiff.mp ht
        exact single _ ht (fun high => hm (mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,high⟩,(memT _).mp ht⟩))
  have dis : Disjoint U (T \ M) := by
    apply disjoint_left.mpr
    intro y hu ht
    have ht' := (memT _).mp (mem_sdiff.mp ht).1
    rw [card_eq_zero.mp (mem_filter.mp hu).2] at ht'
    exact notMem_empty _ ht'
  have inc : M ⊆ T := fun y hy => (memT _).mpr (mem_filter.mp hy).2
  have ct : T.card=9 := by simpa [T] using nine
  have c := card_sdiff_add_card_eq_card inc
  have ce : E.card + M.card=20 := by rw [e,card_union_of_disjoint dis]; change U.card=11 at holes; omega
  obtain ⟨z,hz⟩ := ToroidalSide35Empty.one_step E (A i)
  let w := Function.update v i z
  have empty_iff (a : K → K) (y : K) : (row A univ a y).card=0 ↔ ∀ j, y-a j∉A j := by
    constructor
    · intro h j hj
      have mem : j∈row A univ a y := mem_filter.mpr ⟨mem_univ _,hj⟩
      rw [card_eq_zero.mp h] at mem
      exact notMem_empty _ mem
    · intro h
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      exact h j (mem_filter.mp hj).2
  have eq : (univ.filter (fun y => (row A univ w y).card=0)) = E.filter (fun y => y-z∉A i) := by
    ext y
    simp only [E,mem_filter,mem_univ,true_and,empty_iff]
    constructor
    · intro h
      exact ⟨fun j ne hj => h j (by simpa [w,Function.update_of_ne ne] using hj),
        fun h' => h i (by simpa [w] using h')⟩
    · rintro ⟨h,g⟩ j hj
      by_cases ij : j=i
      · subst j; exact g (by simpa [w] using hj)
      · exact h j ij (by simpa [w,Function.update_of_ne ij] using hj)
  have opt := optimal w
  rw [holes,eq] at opt
  simp only [Fintype.card_fin,nine] at hz
  change M.card ≤ 5
  omega
theorem mass_at_eleven (A : K → Finset K) (v : K → K)
    (optimal : ∀ w : K → K,
      (univ.filter (fun y => (row A univ v y).card=0)).card ≤
      (univ.filter (fun y => (row A univ w y).card=0)).card)
    (holes : (univ.filter (fun y => (row A univ v y).card=0)).card=11)
    (C : Finset K) (four : C.card=4) (nine : ∀ i∈C, (A i).card=9)
    (inside : ∀ y, row A univ v y ⊆ C) :
    (∑ y∈univ.filter (fun y => 2 ≤ (row A univ v y).card), (row A univ v y).card) ≤ 20 := by
  classical
  let active := univ.filter (fun y => 2 ≤ (row A univ v y).card)
  have row_count (y : K) : (row A univ v y).card = ∑ i∈C, if i∈row A univ v y then 1 else 0 := by
    rw [←card_filter]
    exact congrArg Finset.card (by ext i; simp only [mem_filter]; exact ⟨fun h => ⟨inside y h,h⟩,And.right⟩)
  calc
    _ = ∑ y∈active, ∑ i∈C, if i∈row A univ v y then 1 else 0 :=
      sum_congr rfl (fun y _ => row_count y)
    _ = ∑ i∈C, ∑ y∈active, if i∈row A univ v y then 1 else 0 := sum_comm
    _ ≤ ∑ _i∈C, 5 := by
      apply sum_le_sum
      intro i hi
      rw [←card_filter]
      exact few_per_column A v optimal holes i (nine i hi)
    _ = 20 := by simp [four]
end ToroidalSide36Maximum
namespace ToroidalSide36FourRows
open Finset ToroidalThreeHorizontal ToroidalSide35Difference ToroidalSide36Profiles
abbrev K := Fin 36
variable {I : Type*} [DecidableEq I]
private def bill (a b : ℕ) := if a ≤ b then b*a-(a+b-5) else 0
private def fits (l : List ℕ) :=
  l.all fun a => decide ((l.map (bill a)).sum < 36+bill a a)
private def mixedShape : List ℕ := [3,3]++List.replicate 7 2
private def good (l : List ℕ) :=
  if l.Pairwise (·≥·) ∧ (∀ x∈l,x ≤ 4) ∧ (cost l=11 → l.sum ≤ 20) then
    fits l || decide (l=List.replicate 10 2 ∨ l=mixedShape) else true
private def audit : ℕ → ℕ → List ℕ → Bool
  | 0, _, acc => good acc.reverse
  | f+1, budget, acc => good acc.reverse && (List.range budget).all fun k =>
      audit f (budget-(k+1)) ((k+2)::acc)
private theorem audited : audit 11 11 []=true := by decide +kernel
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
private theorem classify (l : List ℕ) (small : ∀ x∈l, 2 ≤ x) (sorted : l.Pairwise (·≥·))
    (short : ∀ x∈l, x ≤ 4) (total : cost l ≤ 11) (mass : cost l=11 → l.sum ≤ 20) :
    fits l=true ∨ l=List.replicate 10 2 ∨ l=mixedShape := by
  have pos (x : ℕ) (hx : x∈l.map (·-1)) : 1 ≤ x := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    have := small a ha
    omega
  have len : l.length ≤ 11 := by
    have b := List.length_le_sum_of_one_le (l.map (·-1)) pos
    simp only [List.length_map] at b
    exact b.trans total
  have result := complete l [] 11 11 len small total audited
  change good l=true at result
  unfold good at result
  rw [if_pos ⟨sorted,short,mass⟩] at result
  exact (Bool.or_eq_true_iff.mp result).imp_right of_decide_eq_true
private theorem basic (A B : Finset K) : (diff A B).card ≤ A.card*B.card := by
  simpa only [diff,card_product] using card_image_le (s:=A×ˢB) (f:=fun z => z.1-z.2)
private theorem difference_cost (A B C : Finset K) (ac : A ⊆ C) (bc : B ⊆ C)
    (width : C.card ≤ 4) (ba : B.card ≤ A.card) : (diff A B).card ≤ bill B.card A.card := by
  have lim := (card_le_card (union_subset ac bc)).trans width
  have eq := card_union_add_card_inter A B
  have save := ToroidalSharedRows.overlap_saving A B
  have bound := basic A B
  rw [bill,if_pos ba]
  omega
private def Placed (R : I → Finset K) (s : Finset I) : Prop :=
  ∃ h : I → K, ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j))
private theorem extend (R : I → Finset K) (s : Finset I) (i : I) (fresh : i∉s)
    (old : Placed R s) (room : (∑ j∈s,(diff (R j) (R i)).card)<36) : Placed R (insert i s) := by
  classical
  obtain ⟨h,prev⟩ := old
  let D (j : I) := shift (diff (R j) (R i)) (h j)
  have enough : (s.biUnion D).card < (univ : Finset K).card := by
    have c := card_biUnion_le (s:=s) (t:=D)
    have lengths (j) : (D j).card=(diff (R j) (R i)).card := by simp [D,shift]
    simp only [lengths] at c
    rw [card_univ,Fintype.card_fin]
    exact c.trans_lt room
  obtain ⟨z,_,free⟩ := exists_mem_notMem_of_card_lt_card enough
  have separates (j : I) (hj : j∈s) : Disjoint (shift (R i) z) (shift (R j) (h j)) := by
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
  let w := Function.update h i z
  have atOld {j : I} (hj : j∈s) : w j=h j :=
    Function.update_of_ne (fun (eq:j=i) => fresh (eq ▸ hj)) _ _
  have atI : w i=z := by simp [w]
  refine ⟨w,fun a ha b hb ne => ?_⟩
  rcases mem_insert.mp ha with ai|ha'
  · subst a
    have oldb := (mem_insert.mp hb).resolve_left ne.symm
    simpa only [atI,atOld oldb] using separates b oldb
  rcases mem_insert.mp hb with bi|hb'
  · subst b
    simpa only [atI,atOld ha'] using (separates a ha').symm
  · simpa only [atOld ha',atOld hb'] using prev a ha' b hb' ne
private theorem greedy (R : I → Finset K) (s : Finset I) (C : Finset K) (width : C.card ≤ 4)
    (inside : ∀ i∈s, R i⊆C) (sizes : List ℕ) (ord : sizes.Perm (s.toList.map (fun i => (R i).card)))
    (ok : fits sizes=true) : Placed R s := by
  classical
  have sums (k : ℕ) : (∑ i∈s,bill k (R i).card)=(sizes.map (bill k)).sum := by
    simpa only [List.map_map,Function.comp_def,sum_map_toList] using (ord.map (bill k)).sum_eq.symm
  have run (t : Finset I) (sub : t⊆s) : Placed R t := by
    induction t using Finset.strongInductionOn with
    | _ t ih =>
      by_cases nz : t.Nonempty
      · obtain ⟨i,hi,least⟩ := t.exists_min_image (fun j => (R j).card) nz
        have old := ih (t.erase i) (erase_ssubset hi) ((erase_subset i t).trans sub)
        have inSizes : (R i).card∈sizes := ord.mem_iff.mpr (List.mem_map.mpr ⟨i,by simpa using sub hi,rfl⟩)
        have total := of_decide_eq_true (List.all_eq_true.mp ok _ inSizes)
        rw [←sums] at total
        have localBudget := sum_le_sum_of_subset_of_nonneg (f:=fun j => bill (R i).card (R j).card) sub
          (fun _ _ _ => Nat.zero_le _)
        have decomp := t.sum_erase_add (fun j => bill (R i).card (R j).card) hi
        have cap : (∑ j∈t.erase i,(diff (R j) (R i)).card)<36 := calc
          _ ≤ ∑ j∈t.erase i,bill (R i).card (R j).card := by
            apply sum_le_sum
            intro j hj
            have jt := mem_of_mem_erase hj
            exact difference_cost _ _ _ (inside j (sub jt)) (inside i (sub hi)) width (least j jt)
          _ < _ := by omega
        simpa only [insert_erase hi] using extend R (t.erase i) i (notMem_erase _ _) old cap
      · exact ⟨fun _ => 0,fun i hi => (nz ⟨i,hi⟩).elim⟩
  exact run s Subset.rfl
private theorem repeated (R : I → Finset K) (s : Finset I) (C : Finset K)
    (width : C.card ≤ 4) (inside : ∀ i∈s, R i⊆C) (sizes : List ℕ)
    (ord : sizes.Perm (s.toList.map (fun i => (R i).card)))
    (shape : sizes=mixedShape ∨ sizes=List.replicate 10 2) : Placed R s := by
  classical
  let P := s.filter (fun i => (R i).card=2)
  let f (k : ℕ) : ℕ := if k=2 then 1 else 0
  let target := if sizes=mixedShape then [3,3]++List.replicate 6 2 else List.replicate 9 2
  have facts : 7≤(sizes.map f).sum ∧ target.sum=18 ∧ (2::target).Perm sizes ∧ safe 0 target=true := by
    rcases shape with rfl|rfl <;> decide
  have sum : (∑ i∈s, f (R i).card) = (sizes.map f).sum := by
    simpa only [List.map_map,Function.comp_def,sum_map_toList] using (ord.map f).sum_eq.symm
  have count : 7 ≤ P.card := by
    rw [show P=s.filter (fun i => (R i).card=2) from rfl,card_filter]
    exact sum.symm ▸ facts.1
  have few : (P.image R).card ≤ 6 := calc
    _ ≤ (C.powersetCard 2).card := by
      apply card_le_card
      rintro T hT
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hT
      exact mem_powersetCard.mpr ⟨inside i (mem_filter.mp hi).1,(mem_filter.mp hi).2⟩
    _ ≤ 6 := by rw [card_powersetCard];interval_cases h : C.card <;> decide
  obtain ⟨i,hi,j,hj,ne,same⟩ : ∃ i∈P, ∃ j∈P,i≠j ∧ R i=R j := by
    by_contra! none
    have inj : Set.InjOn R (P : Set I) := fun x hx y hy eq => by
      by_contra ne
      exact none x hx y hy ne eq
    have eq := card_image_of_injOn inj
    omega
  have hs := (mem_filter.mp hi).1
  have two := (mem_filter.mp hi).2
  let t := s.erase i
  have jt : j∈t := mem_erase.mpr ⟨ne.symm,(mem_filter.mp hj).1⟩
  have insertPerm : (i::t.toList).Perm s.toList := by
    have nd : (i::t.toList).Nodup := List.nodup_cons.mpr ⟨by simp [t],t.nodup_toList⟩
    apply List.perm_of_nodup_nodup_toFinset_eq nd s.nodup_toList
    simpa only [List.toFinset_cons,Finset.toList_toFinset,t] using (Finset.insert_erase hs)
  have temp := (insertPerm.map (fun i => (R i).card)).trans ord.symm
  have desired := facts.2.2.1
  have sameTail : (2::t.toList.map (fun j => (R j).card)).Perm (2::target) := by
    simpa only [List.map_cons,two] using temp.trans desired.symm
  have p : target.Perm (t.toList.map (fun j => (R j).card)) := ((List.perm_cons _).mp sameTail).symm
  have works := ToroidalSide36Lists.of_size_order R t target p (Or.inl facts.2.2.2)
  have mt : (∑ a∈t, (R a).card)=18 := by
    have e := p.sum_eq.symm
    rw [sum_map_toList] at e
    exact e.trans facts.2.1
  have one (a : I) (ha : a∈t) : (diff (R a) (R i)).card + (if a=j then 1 else 0) ≤ 2*(R a).card := by
    by_cases aj : a=j
    · subst a
      have h := ToroidalSharedRows.overlap_saving (R i) (R i)
      rw [inter_self,two] at h
      simpa [←same,two] using (by omega : (diff (R i) (R i)).card+1 ≤ 2*2)
    · simpa [aj,two,Nat.mul_comm] using basic (R a) (R i)
  have total := sum_le_sum (s:=t) one
  simp only [sum_add_distrib,←Finset.mul_sum,mt] at total
  have saved : (∑ a∈t,if a=j then 1 else 0)=1 := by simp [jt]
  rw [saved] at total
  simpa only [t,insert_erase hs] using extend R t i (notMem_erase _ _) works (by omega)
theorem of_size_order (R : I → Finset K) (s : Finset I) (sizes : List ℕ)
    (order : sizes.Perm (s.toList.map (fun i => (R i).card))) (sorted : sizes.Pairwise (·≥·))
    (small : ∀ k∈sizes, 2 ≤ k) (total : cost sizes ≤ 11) (mass : cost sizes=11 → sizes.sum ≤ 20)
    (C : Finset K) (width : C.card ≤ 4) (inside : ∀ i∈s,R i⊆C) :
    ∃ h : I → K, ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  have short (k : ℕ) (hk : k∈sizes) : k ≤ 4 := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (order.mem_iff.mp hk)
    exact (card_le_card (inside _ (by simpa using hi))).trans width
  rcases classify sizes small sorted short total mass with good|ten|mix
  · exact greedy R s C width inside sizes order good
  · exact repeated R s C width inside sizes order (Or.inr ten)
  · exact repeated R s C width inside sizes order (Or.inl mix)
end ToroidalSide36FourRows
namespace ToroidalSide36
open Finset ToroidalSmallColumns ToroidalThreeHorizontal ToroidalSide36Profiles
abbrev K := Fin 36
theorem core (S : Finset (K × K)) (size : S.card=36)
    (paired : ∀ p∈S, ∃ q∈S, q.2=p.2 ∧ q≠p) :
    ∃ v h : K → K, ∀ j : K, ∃! p : K × K, p∈S ∧ p.2+h (p.1+v p.2)=j := by
  classical
  apply ToroidalProfileBoard.core _ S size paired
  intro A total cols
  let C := univ.filter (fun i => (A i).Nonempty)
  let columnSizes := C.toList.map (fun i => (A i).card)
  obtain ⟨colsum,coltwo⟩ := ToroidalProfilePacking.columns A total cols
  let empty (v : K → K) := (univ.filter (fun y => (row A univ v y).card=0)).card
  let attained (k : ℕ) := ∃ w : K → K, empty w=k
  have someCount : ∃ k, attained k := ⟨empty (fun _ => 0), fun _ => 0,rfl⟩
  obtain ⟨v,minimum⟩ := Nat.find_spec someCount
  have optimal (w : K → K) : empty v ≤ empty w := by
    rw [minimum]
    exact Nat.find_min' someCount ⟨w,rfl⟩
  have bound (l : List ℕ) (p : l.Perm columnSizes) : empty v ≤ ToroidalSide35Empty.curve 36 36 l := by
    obtain ⟨w,hw⟩ := ToroidalSide35Empty.of_support_order A C l
      (fun i hi => mem_filter.mpr ⟨mem_univ _, hi⟩) p
    exact (optimal w).trans hw
  let R := row A univ v
  let active := univ.filter (fun y => 2 ≤ (R y).card)
  obtain ⟨sizes,order,small,sorted,costEq⟩ := ToroidalProfilePacking.summarize
    (fun y => (R y).card) ((row_sum A univ v).trans total)
  change cost sizes=empty v at costEq
  by_cases nine : columnSizes.Perm [9,9,9,9]
  · have limit := bound _ nine.symm
    have val : ToroidalSide35Empty.curve 36 36 [9,9,9,9]=11 := by decide
    obtain ⟨four,allnine⟩ := ToroidalSide39.rows_of_replicate (count:=4) (size:=9) A C nine.symm
    have inside (y : K) : R y ⊆ C := by
      intro i hi
      exact mem_filter.mpr ⟨mem_univ _,⟨_,(mem_filter.mp hi).2⟩⟩
    have sum : sizes.sum = ∑ y∈active, (R y).card :=
      order.sum_eq.trans ((Multiset.sum_map_toList _ _).trans (Finset.sum_map_val _ _))
    have mass (hc : cost sizes=11) : sizes.sum ≤ 20 := by
      rw [sum]
      exact ToroidalSide36Maximum.mass_at_eleven A v optimal (costEq.symm.trans hc) C four allnine inside
    exact ⟨v,ToroidalSide36FourRows.of_size_order R active sizes order sorted small (by omega) mass
      C four.le (fun y _ => inside y)⟩
  · obtain ⟨o,p,low⟩ := ToroidalSide36Counts.choose columnSizes colsum coltwo nine
    have limit := bound o p
    change ToroidalSide35Empty.curve 36 36 o ≤ 10 at low
    rcases classify sizes small sorted (by omega) with fits|⟨_,ex⟩
    · exact ⟨v,ToroidalSide36Lists.of_size_order R active sizes order (Or.inl fits)⟩
    · simp only [exceptional,List.mem_cons,List.not_mem_nil,or_false] at ex
      rcases ex with sixes|fours|triples|pairs
      · exact ToroidalSide36Sixes.of_size_order A v total sizes order sixes
      · exact ⟨v,ToroidalSide36Lists.of_size_order R active sizes order (Or.inr fours)⟩
      · obtain ⟨num,sz⟩ := ToroidalSide39.rows_of_replicate R active (triples ▸ order)
        exact ⟨v,ToroidalSide36Equal.of_equal R active 3 4 (Or.inr ⟨rfl,rfl⟩) num sz⟩
      · obtain ⟨num,sz⟩ := ToroidalSide39.rows_of_replicate R active (pairs ▸ order)
        exact ⟨v,ToroidalSide36Equal.of_equal R active 2 9 (Or.inl ⟨rfl,rfl⟩) num sz⟩
end ToroidalSide36
end ToroidalR8FiniteBand

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H2_R1.H1 := by
  constructor
  · apply ToroidalR8FiniteBand.ToroidalSide50Restore.restore_from_core
    exact ToroidalR8FiniteBand.ToroidalSide35.core
  · apply ToroidalR8FiniteBand.ToroidalSide50Restore.restore_from_core
    exact ToroidalR8FiniteBand.ToroidalSide36.core
