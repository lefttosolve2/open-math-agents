import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H2_R1

/-! Board placements at sides 38 and 39.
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
private theorem counts (l : K → ℕ) (cap : ∀ y, l y ≤ 2) :
    (∑ y, l y) + (emptyRows l).card = Fintype.card K + (doubles l).card := by
  classical
  simp only [emptyRows,doubles,card_filter]
  rw [←sum_add_distrib,←card_univ,card_eq_sum_ones,←sum_add_distrib]
  apply sum_congr rfl
  intro y _
  have := cap y
  split <;> split <;> omega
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
namespace ToroidalSide38Counts
def bound (sizes : List ℕ) : ℕ := sizes.foldl (fun e s => e*(38-s)/38) 38
private def lastFirst (k : ℕ) (l : List ℕ) :=
  l.drop (l.length-k) ++ l.take (l.length-k)
private theorem lastFirst_perm (k : ℕ) (l : List ℕ) : (lastFirst k l).Perm l := by
  simpa only [lastFirst,List.take_append_drop] using
    (List.perm_append_comm (l₁ := l.drop (l.length-k)) (l₂ := l.take (l.length-k)))
private def accepts (l : List ℕ) := decide (bound l ≤ 11 ∧ (bound l = 11 → l.length ≤ 7))
private def candidates (l : List ℕ) :=
  (List.range l.length).flatMap (fun k => [lastFirst k l,lastFirst k l.reverse])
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
private theorem census_2_2_2_2_2_2_2_2_2 : audit 29 2 20 [2,2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_2_2_2_2_2 : audit 30 2 22 [2,2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2_2_2_2_2_2_2
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_2_2_2_2 : audit 31 2 24 [2,2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2_2_2_2_2_2
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_2_2_2 : audit 32 2 26 [2,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2_2_2_2_2
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_2_2_3 : audit 32 3 25 [3,2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_2_2 : audit 33 2 28 [2,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2_2_2_2
  · exact census_2_2_2_2_2_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_2_3 : audit 33 3 27 [3,2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_2 : audit 34 2 30 [2,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2_2_2
  · exact census_2_2_2_2_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_3_3 : audit 33 3 26 [3,3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2_3 : audit 34 3 29 [3,2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2_3_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_2 : audit 35 2 32 [2,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2_2
  · exact census_2_2_2_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_3_3_3 : audit 33 3 25 [3,3,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_3_3 : audit 34 3 28 [3,3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_3_3_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_3 : audit 35 3 31 [3,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_3_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2_4 : audit 35 4 30 [4,2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_2 : audit 36 2 34 [2,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2_2
  · exact census_2_2_3
  · exact census_2_2_4
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_3_3_3 : audit 34 3 27 [3,3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_3_3 : audit 35 3 30 [3,3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_3_3_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_3 : audit 36 3 33 [3,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_3_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2_4 : audit 36 4 32 [4,2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_2 : audit 37 2 36 [2]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_2_2
  · exact census_2_3
  · exact census_2_4
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_3_3_3_3 : audit 34 3 26 [3,3,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_3_3_3 : audit 35 3 29 [3,3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_3_3_3_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_3_3 : audit 36 3 32 [3,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_3_3_3
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_3_4 : audit 36 4 31 [4,3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_3 : audit 37 3 35 [3]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_3_3
  · exact census_3_4
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_4_4 : audit 36 4 30 [4,4]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem census_4 : audit 37 4 34 [4]=true := by
  apply split_positive (by decide)
  intro c lower upper
  interval_cases c
  · exact census_4_4
  all_goals decide +kernel
set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem audited : audit 38 2 38 []=true := by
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
theorem choose (l : List ℕ) (sum : l.sum=38) (parts : ∀ x∈l, 2 ≤ x) :
    ∃ o : List ℕ, o.Perm l ∧ bound o ≤ 11 ∧ (bound o=11 → o.length ≤ 7) := by
  let sorted := l.mergeSort (fun a b => decide (a ≤ b))
  have perm : sorted.Perm l := List.mergeSort_perm _ _
  have ss : sorted.sum=38 := perm.sum_eq.trans sum
  have ps (x : ℕ) (hx : x∈sorted) : 2 ≤ x := parts x (perm.mem_iff.mp hx)
  have len : sorted.length ≤ 38 := (List.length_le_sum_of_one_le sorted
    (fun x hx => (by omega : 1 ≤ 2).trans (ps x hx))).trans_eq ss
  have order : sorted.Pairwise (·≤·) := List.pairwise_mergeSort' (·≤·) l
  have check := audit_complete sorted [] 38 2 len (by decide) ps order (by simpa [ss] using audited)
  change succeeds sorted=true at check
  rcases Bool.or_eq_true_iff.mp check with yes|rest
  · exact ⟨_, (lastFirst_perm 2 sorted).trans perm, of_decide_eq_true yes⟩
  rcases Bool.or_eq_true_iff.mp rest with yes|other
  · exact ⟨_, (lastFirst_perm 1 sorted).trans perm, of_decide_eq_true yes⟩
  obtain ⟨o,_,yes⟩ := List.any_eq_true.mp other
  obtain ⟨fits,valid⟩ := Bool.and_eq_true_iff.mp yes
  exact ⟨o, (of_decide_eq_true valid).trans perm, of_decide_eq_true fits⟩
end ToroidalSide38Counts
namespace ToroidalSide38Profiles
def cost (l : List ℕ) := (l.map (·-1)).sum
def safe (used : ℕ) : List ℕ → Bool
  | [] => true
  | k::xs => decide (k*used<38) && safe (used+k) xs
def exceptional : List (List ℕ) :=
  [[8,5],[7,6],[6,4,4],[5,5,4],[4,3,3,3,3],3::List.replicate 9 2,List.replicate 11 2]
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
end ToroidalSide38Profiles
namespace ToroidalSide38Two
open Finset ToroidalThreeHorizontal ToroidalSide35Difference
abbrev K := Fin 38
def room (r m : ℕ) := (r=2 ∧ m ≤ 17) ∨ (r=3 ∧ m ≤ 10) ∨ (r=4 ∧ m ≤ 6)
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
    (exclude : ∀ k : Fin 39, k.val ∣ 38 → s ≤ k.val → k.val*u ≤ s*s → False) :
    t < (diff P Q).card := by
  by_contra! small
  obtain ⟨H,_,lo,hi⟩ := difference_subgroup_budget hp hq pos majority intersection small
  have dvd : Nat.card H ∣ 38 := by simpa using H.card_addSubgroup_dvd_card
  have le := Nat.le_of_dvd (show 0<38 by decide) dvd
  exact exclude ⟨Nat.card H,by omega⟩ dvd lo hi
private theorem two_from_sizes (F A B : Finset K) (r s u : ℕ)
    (ha : A.card=r) (hb : B.card=r) (pos : 0 < s) (majority : s<2*u)
    (intersection : u+r*r ≤ 2*s) (avail : s+F.card*r ≤ 38)
    (exclude : ∀ k : Fin 39, k.val ∣ 38 → s ≤ k.val → k.val*u ≤ s*s → False) :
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
  · exact two_from_sizes F A B 2 4 4 ha hb (by decide) (by decide) (by decide)
      (by omega) (by decide +kernel)
  · exact two_from_sizes F A B 3 8 7 ha hb (by decide) (by decide) (by decide)
      (by omega) (by decide +kernel)
  · exact two_from_sizes F A B 4 14 12 ha hb (by decide) (by decide) (by decide)
      (by omega) (by decide +kernel)
end ToroidalSide38Two
namespace ToroidalSide38Lists
open Finset ToroidalThreeHorizontal ToroidalSide38Profiles ToroidalSide38Two
variable {I : Type*} [DecidableEq I]
abbrev K := Fin 38
def supported (l : List ℕ) : Prop :=
  safe 0 l=true ∨ l=[6,4,4] ∨ l=[4,3,3,3,3] ∨ l=3::List.replicate 9 2
private inductive Plan : ℕ → List ℕ → Prop
  | done (used : ℕ) : Plan used []
  | step {used k : ℕ} {ks : List ℕ} (free : k*used<38) (rest : Plan (used+k) ks) :
      Plan used (k::ks)
  | both {used r : ℕ} (free : room r used) : Plan used [r,r]
private theorem of_safe (l : List ℕ) (used : ℕ) (ok : safe used l=true) : Plan used l := by
  induction l generalizing used with
  | nil => exact Plan.done _
  | cons k ks ih =>
    have parts : k*used<38 ∧ safe (used+k) ks=true := by simpa [safe] using ok
    exact Plan.step parts.1 (ih _ parts.2)
private theorem of_supported {l : List ℕ} (ok : supported l) :
    ∃ ordered : List ℕ, ordered.Perm l ∧ Plan 0 ordered := by
  rcases ok with greedy|rfl|rfl|rfl
  · exact ⟨l,.refl _,of_safe l 0 greedy⟩
  · exact ⟨_,.refl _,Plan.step (by decide) (Plan.both (by norm_num [room]))⟩
  · refine ⟨_,.refl _,?_⟩
    iterate 3 apply Plan.step (by decide)
    exact Plan.both (by norm_num [room])
  · refine ⟨_,.refl _,?_⟩
    iterate 8 apply Plan.step (by decide)
    exact Plan.both (by norm_num [room])
private theorem first (A F : Finset K) (small : A.card*F.card<38) :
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
end ToroidalSide38Lists
namespace ToroidalSide38Cluster
open Finset ToroidalSide35Difference ToroidalThreeHorizontal
abbrev K := Fin 38
private theorem five : ∀ d : K, d≠0 → d≠19 →
    ∀ i j : Fin 5, i.val • d=j.val • d → i=j := by decide +kernel
private theorem escapes (X : Finset K) (present : X.Nonempty) (small : X.card ≤ 4)
    (d : K) (pos : d≠0) (long : d≠19) : ∃ x∈X, x+d∉X := by
  classical
  by_contra! closed
  obtain ⟨b,hb⟩ := present
  have sequence (m : ℕ) : b+m • d∈X := by
    induction m with
    | zero => simpa using hb
    | succ m ih => simpa [succ_nsmul,add_assoc] using closed _ ih
  let f := fun i : Fin 5 => b+i.val • d
  have inj : Function.Injective f := fun i j h => five d pos long i j (add_left_cancel h)
  have sub : univ.image f ⊆ X := by
    rintro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact sequence _
  have c := card_le_card sub
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at c
  omega
theorem join_pairs (A B C : Finset K) (ha : A.card=2) (hb : B.card=2) (hc : C.card=2)
    (nonant : ¬ ∃ x : K, C={x,x+19}) :
    ∃ z : K, Disjoint A (shift B z) ∧ (diff (A ∪ shift B z) C).card ≤ 7 := by
  classical
  obtain ⟨u,v,ne,uv⟩ := card_eq_two.mp hc
  let d := v-u
  have h0 : d≠0 := fun e => ne (sub_eq_zero.mp e).symm
  have h19 : d≠19 := by
    intro e
    apply nonant
    refine ⟨u,?_⟩
    have ev : v=u+19 := by rw [←e]; dsimp [d]; abel
    simpa [ev] using uv
  let X := diff A B
  obtain ⟨a,aa⟩ := card_pos.mp (by omega : 0 < A.card)
  obtain ⟨b,bb⟩ := card_pos.mp (by omega : 0 < B.card)
  have present : X.Nonempty := ⟨a-b,mem_image_of_mem _
    (mem_product.mpr ⟨aa,bb⟩ : (a,b)∈A ×ˢ B)⟩
  have bound : X.card ≤ 4 := by
    have c : X.card ≤ (A ×ˢ B).card := card_image_le
    simpa [ha,hb] using c
  obtain ⟨x,hx,off⟩ := escapes X present bound d h0 h19
  let z := x+d
  have dis : Disjoint A (shift B z) := by
    apply disjoint_left.mpr
    intro y hy hz
    obtain ⟨b,hb,eq⟩ := mem_map.mp hz
    change b+z=y at eq
    have hz' : y-b=z := by rw [←eq]; abel
    apply off
    change z∈X
    rw [←hz']
    exact mem_image_of_mem _ (mem_product.mpr ⟨hy,hb⟩ : (y,b)∈A ×ˢ B)
  obtain ⟨⟨i,j⟩,hij,identity⟩ := mem_image.mp hx
  change i-j=x at identity
  have iA := (mem_product.mp hij).1
  have jB := (mem_product.mp hij).2
  let U := A ∪ shift B z
  have ip : i∈U := mem_union_left _ iA
  have jp : j+z∈U := mem_union_right _ (mem_map.mpr ⟨j,jB,rfl⟩)
  have hu : u∈C := by simp [uv]
  have hv : v∈C := by simp [uv]
  have collide : i-u=(j+z)-v := by dsimp [z,d]; rw [←identity]; abel
  have neq : (diff U C).card ≠ (U ×ˢ C).card := by
    intro he
    have one : Set.InjOn (fun p : K × K => p.1-p.2) (U ×ˢ C : Finset _) := card_image_iff.mp he
    have same := one (x₁:=(i,u)) (x₂:=(j+z,v)) (mem_product.mpr ⟨ip,hu⟩)
      (mem_product.mpr ⟨jp,hv⟩) collide
    exact ne (congrArg Prod.snd same)
  have upper : (diff U C).card ≤ (U ×ˢ C).card := card_image_le
  have exactSize : (U ×ˢ C).card = 8 := by
    rw [card_product,show U.card=A.card+(shift B z).card from card_union_of_disjoint dis]
    simp [shift,ha,hb,hc]
  exact ⟨z,dis,by change (diff U C).card ≤ 7; omega⟩
end ToroidalSide38Cluster
namespace ToroidalSide38Pairs
open Finset ToroidalThreeHorizontal ToroidalSide35Difference Fin.NatCast
abbrev K := Fin 38
private abbrev Block := Fin 3 ⊕ Fin 4
private abbrev Old := (Fin 3 × Bool) ⊕ Fin 4
private theorem shift_zero (A : Finset K) : shift A 0=A := by
  rw [shift,map_eq_image]
  change A.image (fun x : K => x+0)=A
  simp
private theorem shift_twice (A : Finset K) (u v : K) : shift (shift A u) v=shift A (u+v) := by
  classical
  simp only [shift,map_eq_image,image_image]
  apply image_congr
  intro x _
  exact add_assoc x u v
private theorem reserve (G : Block → Finset K) (w : Block → K) (C : Finset K)
    (cost : ∀ g : Block, (diff (G g) C).card ≤ Sum.elim (fun _ => 7) (fun _ => 4) g) :
    ∃ c : K, ∀ g : Block, Disjoint (shift C c) (shift (G g) (w g)) := by
  classical
  let bad (g : Block) := shift (diff (G g) C) (w g)
  have small : (univ.biUnion bad).card ≤ 37 := calc
    _ ≤ ∑ g : Block, (bad g).card := card_biUnion_le
    _ ≤ ∑ g : Block, Sum.elim (fun _ => 7) (fun _ => 4) g := by
      exact sum_le_sum (fun g _ => by simpa only [bad,shift,card_map] using cost g)
    _ = _ := by simp [Fintype.sum_sum_type]
  obtain ⟨c,_,free⟩ := exists_mem_notMem_of_card_lt_card
    (show (univ.biUnion bad).card < (univ : Finset K).card by rw [card_univ,Fintype.card_fin]; omega)
  refine ⟨c,fun g => disjoint_left.mpr ?_⟩
  intro y cy gy
  obtain ⟨a,ha,ay⟩ := mem_map.mp cy
  obtain ⟨b,hb,by'⟩ := mem_map.mp gy
  change a+c=y at ay
  change b+w g=y at by'
  apply free
  refine mem_biUnion.mpr ⟨g,mem_univ _,mem_map.mpr ⟨b-a,?_,?_⟩⟩
  · exact mem_image.mpr ⟨(b,a),mem_product.mpr ⟨hb,ha⟩,rfl⟩
  · change b-a+w g=c
    calc b-a+w g = b+w g-a := by abel
         _ = c := by rw [by',←ay]; abel
private theorem blocks (G : Block → Finset K)
    (sizes : ∀ g, (G g).card=Sum.elim (fun _ => 4) (fun _ => 2) g) :
    ∃ w : Block → K, ∀ a b : Block, a≠b → Disjoint (shift (G a) (w a)) (shift (G b) (w b)) := by
  classical
  let ids : List Block := [.inl 0,.inl 1,.inl 2,.inr 0,.inr 1,.inr 2,.inr 3]
  have nd : ids.Nodup := by decide
  have full : ids.toFinset=univ := by decide +kernel
  have perm := List.perm_of_nodup_nodup_toFinset_eq nd (univ : Finset Block).nodup_toList
    (full.trans (univ : Finset Block).toList_toFinset.symm)
  have exactSizes : ids.map (fun j => (G j).card)=[4,4,4,2,2,2,2] := by simp [ids,sizes]
  have order := perm.map (fun j => (G j).card)
  rw [exactSizes] at order
  obtain ⟨w,ok⟩ := ToroidalSide38Lists.of_size_order G univ _ order (Or.inl (by decide))
  exact ⟨w,fun a b => ok a (mem_univ _) b (mem_univ _)⟩
private theorem mixed (A : Old → Finset K) (C : Finset K)
    (sizes : ∀ i, (A i).card=2) (hc : C.card=2) (nonant : ¬ ∃ x : K, C={x,x+19}) :
    ∃ h : Old → K, ∃ c : K, (∀ i, Disjoint (shift C c) (shift (A i) (h i))) ∧
      ∀ i j, i≠j → Disjoint (shift (A i) (h i)) (shift (A j) (h j)) := by
  classical
  let L (g : Fin 3) := A (.inl (g,false))
  let T (g : Fin 3) := A (.inl (g,true))
  have cluster (g : Fin 3) := ToroidalSide38Cluster.join_pairs (L g) (T g) C
    (sizes _) (sizes _) hc nonant
  choose z separate cheap using cluster
  let G : Block → Finset K := Sum.elim (fun g => L g ∪ shift (T g) (z g)) (fun a => A (.inr a))
  have groupSizes (g : Block) : (G g).card=Sum.elim (fun _ => 4) (fun _ => 2) g := by
    cases g with
    | inl a =>
      change (L a ∪ shift (T a) (z a)).card=4
      rw [card_union_of_disjoint (separate a)]
      simp [L,T,shift,sizes]
    | inr a => exact sizes _
  obtain ⟨w,wgood⟩ := blocks G groupSizes
  have groupCost (g : Block) : (diff (G g) C).card ≤ Sum.elim (fun _ => 7) (fun _ => 4) g := by
    cases g with
    | inl a => exact cheap a
    | inr a =>
      have bound := card_image_le (s:=A (.inr a) ×ˢ C) (f:=fun p => p.1-p.2)
      simpa only [G,Sum.elim_inr,diff,card_product,sizes,hc] using bound
  obtain ⟨c,clear⟩ := reserve G w C groupCost
  let key : Old → Block := Sum.elim (fun v => .inl v.1) Sum.inr
  let v : Old → K := Sum.elim (fun q => if q.2 then z q.1 else 0) (fun _ => 0)
  have inside (i : Old) : shift (A i) (v i) ⊆ G (key i) := by
    rcases i with ⟨a,b⟩|a
    · cases b
      · simpa only [v,key,Sum.elim_inl,G,Bool.false_eq_true,if_false,shift_zero,L] using
          (show L a ⊆ L a ∪ shift (T a) (z a) from fun _ hx => mem_union_left _ hx)
      · exact fun _ hx => mem_union_right _ hx
    · simpa only [v,key,Sum.elim_inr,G,shift_zero] using (Subset.rfl : A (.inr a) ⊆ A (.inr a))
  have separateIn (i j : Old) (ne : i≠j) (same : key i=key j) :
      Disjoint (shift (A i) (v i)) (shift (A j) (v j)) := by
    rcases i with ⟨a,b⟩|a <;> rcases j with ⟨d,e⟩|d
    · have ad : a=d := Sum.inl.inj same
      subst d
      cases b <;> cases e
      · exact (ne rfl).elim
      · simpa [v,L,T,shift_zero] using separate a
      · simpa [v,L,T,shift_zero] using (separate a).symm
      · exact (ne rfl).elim
    · cases same
    · cases same
    · exact (ne (congrArg Sum.inr (Sum.inr.inj same))).elim
  let h (i : Old) := v i+w (key i)
  have inBlock (i : Old) : shift (A i) (h i) ⊆ shift (G (key i)) (w (key i)) := by
    rw [show h i=v i+w (key i) from rfl,←shift_twice]
    exact map_subset_map.mpr (inside i)
  refine ⟨h,c,fun i => (clear (key i)).mono_right (inBlock i),fun i j ne => ?_⟩
  by_cases same : key i=key j
  · change Disjoint (shift (A i) (v i+w (key i))) (shift (A j) (v j+w (key j)))
    rw [←shift_twice,←shift_twice,same]
    exact (disjoint_map _).mpr (separateIn i j ne same)
  · exact (wgood _ _ same).mono (inBlock i) (inBlock j)
variable {I : Type*} [DecidableEq I]
private theorem all_antipodal (R : I → Finset K) (s : Finset I) (count : s.card=11)
    (all : ∀ i∈s, ∃ x : K, R i={x,x+19}) :
    ∃ h : I → K, ∀ a∈s, ∀ b∈s, a≠b → Disjoint (shift (R a) (h a)) (shift (R b) (h b)) := by
  classical
  choose base shape using (fun i : s => all i i.property)
  let label : s ≃ Fin 11 := Fintype.equivOfCardEq (by simpa using count)
  let mask (a : Fin 11) : Finset K := {(a.val : K),(a.val : K)+19}
  have masks : ∀ a b : Fin 11, a≠b → Disjoint (mask a) (mask b) := by decide +kernel
  let h (i : I) := if hi : i∈s then ((label ⟨i,hi⟩).val : K)-base ⟨i,hi⟩ else 0
  have incl (i : s) : shift (R i) (h i) ⊆ mask (label i) := by
    intro x hx
    obtain ⟨a,ha,ae⟩ := mem_map.mp hx
    change a+h i=x at ae
    rw [shape i] at ha
    rcases mem_insert.mp ha with eq|eq
    · rw [←ae,eq]
      have e : base i+h i=((label i).val : K) := by simp [h,i.property]
      exact mem_insert.mpr (Or.inl e)
    · have aeq := mem_singleton.mp eq
      rw [←ae,aeq]
      have e : base i+19+h i=((label i).val : K)+19 := by simp [h,i.property]; abel
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr e))
  refine ⟨h,fun a ha b hb ne => ?_⟩
  have diff : label ⟨a,ha⟩ ≠ label ⟨b,hb⟩ := fun e => ne (congrArg Subtype.val (label.injective e))
  exact (masks _ _ diff).mono (incl ⟨a,ha⟩) (incl ⟨b,hb⟩)
theorem of_pairs (R : I → Finset K) (s : Finset I) (count : s.card=11)
    (pairs : ∀ i∈s, (R i).card=2) :
    ∃ h : I → K, ∀ a∈s, ∀ b∈s, a≠b → Disjoint (shift (R a) (h a)) (shift (R b) (h b)) := by
  classical
  by_cases all : ∀ i∈s, ∃ x : K, R i={x,x+19}
  · exact all_antipodal R s count all
  push Not at all
  obtain ⟨r,hr,bad⟩ := all
  let t := s.erase r
  have sz : t.card=10 := by simp [t,card_erase_of_mem hr,count]
  let e : t ≃ Old := Fintype.equivOfCardEq (by simp [Fintype.card_coe,sz,Old])
  let A (i : Old) := R (e.symm i).val
  obtain ⟨v,c,safe,apart⟩ := mixed A (R r) (fun i => pairs _ (mem_of_mem_erase (e.symm i).property))
    (pairs r hr) (by simpa using bad)
  let h (i : I) := if i=r then c else if hi : i∈t then v (e ⟨i,hi⟩) else 0
  have atR : h r=c := by simp [h]
  have geom (a : I) (ha : a∈t) : shift (R a) (h a) = shift (A (e ⟨a,ha⟩)) (v (e ⟨a,ha⟩)) := by
    simp [h,(mem_erase.mp ha).1,ha,A]
  refine ⟨h,fun a ha b hb ne => ?_⟩
  by_cases ar : a=r
  · subst a
    have bmem : b∈t := mem_erase.mpr ⟨ne.symm,hb⟩
    rw [atR,geom b bmem]
    exact safe _
  by_cases br : b=r
  · subst b
    have amem : a∈t := mem_erase.mpr ⟨ne,ha⟩
    rw [atR,geom a amem]
    exact (safe _).symm
  have amem : a∈t := mem_erase.mpr ⟨ar,ha⟩
  have bmem : b∈t := mem_erase.mpr ⟨br,hb⟩
  rw [geom a amem,geom b bmem]
  exact apart _ _ (fun eq => ne (congrArg Subtype.val (e.injective eq)))
end ToroidalSide38Pairs
namespace ToroidalSide38Parity
open Finset ToroidalSide35Difference
variable {K : Type*} [AddCommGroup K] [DecidableEq K] [Fintype K]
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
private theorem fiber (A B : Finset K) (w : K → ℕ) :
    (∑ d, reps A B d * w d) = ∑ a∈A, ∑ b∈B, w (a-b) := by
  simpa [reps,Finset.sum_product] using
    (Finset.sum_fiberwise' (A ×ˢ B) (fun p : K × K => p.1-p.2) w)
private theorem mass (A B : Finset K) : (∑ d, reps A B d) = A.card * B.card := by
  simpa using fiber A B (fun _ => 1)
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
namespace ToroidalSide38Triple
open Finset ToroidalSide35Difference ToroidalThreeHorizontal
abbrev K := Fin 38
private theorem separate (A B : Finset K) (u v : K) (off : v-u∉diff A B) :
    Disjoint (shift A u) (shift B v) := by
  apply disjoint_left.mpr
  intro x xa xb
  obtain ⟨a,ha,ea⟩ := mem_map.mp xa
  obtain ⟨b,hb,eb⟩ := mem_map.mp xb
  change a+u=x at ea
  change b+v=x at eb
  apply off
  refine mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,?_⟩
  change a-b=v-u
  exact (sub_eq_sub_iff_add_eq_add).mpr (by simpa only [add_comm b v] using ea.trans eb.symm)
private theorem unused (D : Finset K) (small : D.card<38) : ∃ x, x∉D := by
  obtain ⟨x,_,hx⟩ := exists_mem_notMem_of_card_lt_card
    (show D.card < (univ : Finset K).card by simpa using small)
  exact ⟨x,hx⟩
theorem place (A B C U : Finset K) (ca : A.card=5) (cb : B.card=5) (cc : C.card=4)
    (au : A⊆U) (bu : B⊆U) (cu : C⊆U) (cap : U.card ≤ 7) :
    ∃ t v : K, Disjoint (shift A 0) (shift B t) ∧ Disjoint (shift A 0) (shift C v) ∧
      Disjoint (shift B t) (shift C v) := by
  classical
  let X := diff A C
  let Y := diff B C
  let Z := diff A B
  have bounds (V : Finset K) (size : V.card=5) (vu : V⊆U) :
      2≤(V∩C).card ∧ (diff V C).card+(V∩C).card ≤ 21 := by
    have span := (card_le_card (union_subset vu cu)).trans cap
    have cnt := card_union_add_card_inter V C
    have save := ToroidalSharedRows.overlap_saving V C
    rw [size,cc] at cnt save
    omega
  obtain ⟨ac,xc⟩ := bounds A ca au
  obtain ⟨bc,yc⟩ := bounds B cb bu
  change X.card+(A∩C).card ≤ 21 at xc
  change Y.card+(B∩C).card ≤ 21 at yc
  have shcard (t : K) : (shift Y t).card=Y.card := card_map _
  have chosen : ∃ t : K, t∉Z ∧ (X∪shift Y t).card<38 := by
    by_cases tight : X.card=19 ∧ Y.card=19
    · obtain ⟨cx,cy⟩ := tight
      have ac2 : (A∩C).card=2 := by omega
      have bc2 : (B∩C).card=2 := by omega
      have bcfull : B∪C=U := by
        have cnt := card_union_add_card_inter B C
        exact eq_of_subset_of_card_le (union_subset bu cu) (by omega)
      have core : A\C ⊆ A∩B := by
        intro a ha
        obtain ⟨ha,hc⟩ := mem_sdiff.mp ha
        have hu := au ha
        rw [←bcfull] at hu
        exact mem_inter.mpr ⟨ha,(mem_union.mp hu).resolve_right hc⟩
      have ab : 3≤(A∩B).card := by
        have off := card_sdiff_add_card_inter A C
        have incl := card_le_card core
        omega
      obtain ⟨t,repr,clear⟩ := ToroidalSide38Parity.missing A B C ca cb cc ac2 bc2 ab cy
      have overlap : (X∩shift Y t).Nonempty := by
        obtain ⟨a,ha⟩ := card_pos.mp (show 0<(A∩B).card by omega)
        obtain ⟨⟨c',c⟩,hs,rfl⟩ := mem_image.mp repr
        obtain ⟨hc',hc⟩ := mem_product.mp hs
        obtain ⟨ai,bi⟩ := mem_inter.mp ha
        refine ⟨a-c,mem_inter.mpr ⟨mem_image.mpr ⟨(a,c),mem_product.mpr ⟨ai,hc⟩,rfl⟩,?_⟩⟩
        refine mem_map.mpr ⟨a-c',mem_image.mpr ⟨(a,c'),mem_product.mpr ⟨bi,hc'⟩,rfl⟩,?_⟩
        change a-c'+(c'-c)=a-c
        abel
      have capUnion := card_union_add_card_inter X (shift Y t)
      have countInter := card_pos.mpr overlap
      have moved := shcard t
      exact ⟨t,clear,by omega⟩
    · have sc : Z.card ≤ A.card*B.card := by
        simpa only [Z,diff,card_product] using
          (card_image_le (s:=A×ˢB) (f:=fun p : K × K => p.1-p.2))
      obtain ⟨t,clear⟩ := unused Z (by rw [ca,cb] at sc; omega)
      have capUnion := card_union_le X (shift Y t)
      have moved := shcard t
      exact ⟨t,clear,by omega⟩
  obtain ⟨t,ab,space⟩ := chosen
  obtain ⟨v,vc⟩ := unused _ space
  refine ⟨t,v,separate A B 0 t (by simpa using ab),separate A C 0 v ?_,separate B C t v ?_⟩
  · simpa using (show v∉X from fun h => vc (mem_union_left _ h))
  · intro h
    apply vc
    exact mem_union_right _ (mem_map.mpr ⟨v-t,h,show v-t+t=v by abel⟩)
theorem of_size_order {I : Type*} [DecidableEq I] (R : I → Finset K) (s : Finset I)
    (sizes : List ℕ) (order : sizes.Perm (s.toList.map (fun i => (R i).card)))
    (shape : sizes=[5,5,4]) (U : Finset K) (cap : U.card ≤ 7) (inside : ∀ i∈s, R i⊆U) :
    ∃ h : I → K, ∀ i∈s, ∀ j∈s, i≠j → Disjoint (shift (R i) (h i)) (shift (R j) (h j)) := by
  classical
  let size := fun i => (R i).card
  have lift : Relation.Comp (fun nums xs => nums=List.map size xs) List.Perm sizes s.toList := by
    rw [List.eq_map_comp_perm]
    exact order
  obtain ⟨ids,ord,perm⟩ := lift
  have lens : ids.length=3 := by
    have hs : sizes.length=3 := by rw [shape]; rfl
    simpa only [List.length_map] using (congrArg List.length ord).symm.trans hs
  obtain ⟨i,j,k,rfl⟩ : ∃ i j k, ids=[i,j,k] := by
    cases ids with
    | nil => simp at lens
    | cons i lots =>
      have lens' : lots.length=2 := by simpa using lens
      obtain ⟨j,k,rfl⟩ := List.length_eq_two.mp lens'
      exact ⟨i,j,k,rfl⟩
  have nd : [i,j,k].Nodup := perm.nodup_iff.mpr s.nodup_toList
  have distinct : (i≠j ∧ i≠k) ∧ j≠k := by simpa using nd
  have same : [i,j,k].toFinset=s := (List.toFinset_eq_of_perm _ _ perm).trans s.toList_toFinset
  have member (l : I) : l∈s ↔ l=i ∨ l=j ∨ l=k := by rw [←same]; simp
  have cards : (R i).card=5 ∧ (R j).card=5 ∧ (R k).card=4 := by
    simpa [size] using ord.symm.trans shape
  obtain ⟨t,v,ij,ik,jk⟩ := place (R i) (R j) (R k) U cards.1 cards.2.1 cards.2.2
    (inside _ ((member i).mpr (by simp))) (inside _ ((member j).mpr (by simp)))
    (inside _ ((member k).mpr (by simp))) cap
  let h (l : I) : K := if l=i then 0 else if l=j then t else v
  have hi : h i=0 := by simp [h]
  have hj : h j=t := by simp [h,distinct.1.1.symm]
  have hk : h k=v := by simp [h,distinct.1.2.symm,distinct.2.symm]
  refine ⟨h,?_⟩
  intro a ha b hb ne
  have am := (member a).mp ha
  have bm := (member b).mp hb
  rcases am with rfl|rfl|rfl <;> rcases bm with rfl|rfl|rfl <;>
    first | exact (ne rfl).elim | simpa only [hi,hj,hk] using ij | simpa only [hi,hj,hk] using ij.symm |
      simpa only [hi,hj,hk] using ik | simpa only [hi,hj,hk] using ik.symm |
      simpa only [hi,hj,hk] using jk | simpa only [hi,hj,hk] using jk.symm
end ToroidalSide38Triple
namespace ToroidalSide38
open Finset ToroidalSmallColumns ToroidalThreeHorizontal ToroidalSide38Profiles
theorem core (S : Finset (Fin 38 × Fin 38)) (size : S.card=38)
    (paired : ∀ p∈S, ∃ q∈S, q.2=p.2 ∧ q≠p) :
    ∃ v h : Fin 38 → Fin 38, ∀ j : Fin 38, ∃! p : Fin 38 × Fin 38,
      p∈S ∧ p.2+h (p.1+v p.2)=j := by
  apply ToroidalProfileBoard.core _ S size paired
  intro A total cols
  obtain ⟨v,sizes,perm,cases⟩ := ToroidalProfilePacking.arrange (emptyLimit:=11) (supportLimit:=7)
    (fun l => safe 0 l=true) exceptional ToroidalSide38Counts.choose classify A total cols
  let R := row A univ v
  let active := univ.filter (fun y => 2 ≤ (R y).card)
  refine ⟨v,?_⟩
  rcases cases with safe | ⟨ex,C,small,support⟩
  · exact ToroidalSide38Lists.of_size_order R active sizes perm (Or.inl safe)
  · simp only [exceptional,List.mem_cons,List.not_mem_nil,or_false] at ex
    rcases ex with h|h|h|h|h|h|h
    · exact ToroidalSharedRows.of_size_order R active sizes perm h C (by omega) (fun i _ => support i)
    · exact ToroidalSharedRows.of_size_order R active sizes perm h C (by omega) (fun i _ => support i)
    · exact ToroidalSide38Lists.of_size_order R active sizes perm (Or.inr (Or.inl h))
    · exact ToroidalSide38Triple.of_size_order R active sizes perm h C small (fun i _ => support i)
    · exact ToroidalSide38Lists.of_size_order R active sizes perm (Or.inr (Or.inr (Or.inl h)))
    · exact ToroidalSide38Lists.of_size_order R active sizes perm (Or.inr (Or.inr (Or.inr h)))
    · have result := ToroidalSide39.rows_of_replicate R active (h ▸ perm)
      exact ToroidalSide38Pairs.of_pairs R active result.1 result.2
end ToroidalSide38
end ToroidalR8FiniteBand

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H2_R1.H2 := by
  constructor
  · apply ToroidalR8FiniteBand.ToroidalSide50Restore.restore_from_core
    exact ToroidalR8FiniteBand.ToroidalSide38.core
  · apply ToroidalR8FiniteBand.ToroidalSide50Restore.restore_from_core
    exact ToroidalR8FiniteBand.ToroidalSide39.core
