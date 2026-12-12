import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1

/-! Vertical row counts and disjoint horizontal row translates on side 55.
Credit: @Katsurado
-/

namespace ToroidalR8FiniteBand
section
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
namespace Bridge
open Finset
section
variable {K I : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K] [DecidableEq I]
omit [DecidableEq I] in
theorem row_sum (R : I → Finset K) (s : Finset I) (v : I → K) :
    (∑ y, (s.filter (fun i => y-v i∈R i)).card) = ∑ i∈s, (R i).card := by
  classical
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  change (∑ y : K, (fun z => if z∈R i then 1 else 0) ((Equiv.subRight (v i)) y)) = _
  rw [(Equiv.subRight (v i)).sum_comp (fun z => if z∈R i then (1:ℕ) else 0)]
  simp
theorem finish (T : K → Finset K) (s : Finset K) (light : ∀ i∉s, (T i).card ≤ 1)
    (mass : (∑ y, (T y).card) ≤ Fintype.card K)
    (h₀ : K → K) (ok : ∀ i∈s, ∀ j∈s, i≠j → Disjoint ((fun (A : Finset K) (z : K) => A.map (Equiv.addRight z).toEmbedding) (T i) (h₀ i)) ((fun (A : Finset K) (z : K) => A.map (Equiv.addRight z).toEmbedding) (T j) (h₀ j))) :
    ∃ h : K → K, ∀ i j : K, i≠j → Disjoint ((fun (A : Finset K) (z : K) => A.map (Equiv.addRight z).toEmbedding) (T i) (h i)) ((fun (A : Finset K) (z : K) => A.map (Equiv.addRight z).toEmbedding) (T j) (h j)) := by
  classical
  let shift := (fun (A : Finset K) (z : K) => A.map (Equiv.addRight z).toEmbedding)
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
end
theorem column_sum {n : ℕ} (S : Finset (Fin n × Fin n)) :
    (∑ i, (univ.filter (fun a => (a,i)∈S)).card) = S.card := by
  classical
  simp only [card_filter]
  rw [sum_comm,← Fintype.sum_prod_type (fun p : Fin n × Fin n => if p∈S then (1:ℕ) else 0)]
  simp
theorem core {n : ℕ} [NeZero n]
    (prepare : ∀ A : Fin n → Finset (Fin n), (∑ i, (A i).card)=n →
      (∀ i, (A i).Nonempty → 2 ≤ (A i).card) →
      ∃ v h : Fin n → Fin n, ∀ i∈univ.filter (fun y => 2 ≤ (univ.filter (fun i => y-v i∈A i)).card),
        ∀ j∈univ.filter (fun y => 2 ≤ (univ.filter (fun i => y-v i∈A i)).card), i≠j →
        Disjoint ((univ.filter (fun c => i-v c∈A c)).map (Equiv.addRight (h i)).toEmbedding) ((univ.filter (fun c => j-v c∈A c)).map (Equiv.addRight (h j)).toEmbedding))
    (S : Finset (Fin n × Fin n)) (size : S.card = n)
    (paired : ∀ p∈S, ∃ q∈S, q.2=p.2 ∧ q≠p) :
    ∃ v h : Fin n → Fin n, ∀ j : Fin n, ∃! p : Fin n × Fin n,
      p ∈ S ∧ p.2+h (p.1+v p.2)=j := by
  classical
  let column := fun (T : Finset (Fin n × Fin n)) (i : Fin n) =>
    univ.filter (fun a => (a,i)∈T)
  let row := fun (B : Fin n → Finset (Fin n)) (s : Finset (Fin n)) (u : Fin n → Fin n) (y : Fin n) =>
    s.filter (fun i => y-u i∈B i)
  let shift := fun (B : Finset (Fin n)) (z : Fin n) => B.map (Equiv.addRight z).toEmbedding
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
  have mass : (∑ i, (R i).card) ≤ Fintype.card (Fin n) := by
    change (∑ y, (univ.filter (fun i => y-v i∈A i)).card) ≤ Fintype.card (Fin n)
    rw [row_sum,Fintype.card_fin]
    exact total.le
  obtain ⟨h,apart⟩ := finish R active light mass h₀ apart₀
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
end Bridge
end ToroidalSide50Restore
end
end ToroidalR8FiniteBand

namespace OMA.R_mo_271115_R8_H1_R1_H1_R1_H3_R1
open Finset OMA.S_mo_271115
open scoped Classical

def H1 : Prop := ∀ A : Fin 55 → Finset (Fin 55), (∑ i, (A i).card)=55 →
  (∀ i, (A i).Nonempty → 2 ≤ (A i).card) → ∃ v : Fin 55 → Fin 55, ∃ r : List ℕ,
    (let load := fun y : Fin 55 => (univ.filter (fun i => y-v i∈A i)).card
     r.Perm ((univ.filter (fun y => 2 ≤ load y)).toList.map load)) ∧
    (∀ k∈r, k=2 ∨ k=3) ∧ r.count 3 ≤ 7 ∧ r.count 2 ≤ ([18,18,16,14,11,9,7,4] : List ℕ).getD (r.count 3) 0

def H2 : Prop := ∀ (R : Fin 55 → Finset (Fin 55)) (s : Finset (Fin 55)) (r : List ℕ),
  r.Perm (s.toList.map (fun i => (R i).card)) → (∀ k∈r, k=2 ∨ k=3) →
  (r.count 3 ≤ 7 ∧ r.count 2 ≤ ([18,18,16,14,11,9,7,4] : List ℕ).getD (r.count 3) 0) → ∃ h : Fin 55 → Fin 55, ∀ i∈s, ∀ j∈s, i≠j → Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding) ((R j).map (Equiv.addRight (h j)).toEmbedding)

theorem main : H1 → H2 → OMA.R_mo_271115_R8_H1_R1_H1_R1.H3 := by
  intro vertical horizontal
  apply ToroidalR8FiniteBand.ToroidalSide50Restore.restore_from_core 55
  apply ToroidalR8FiniteBand.ToroidalSide50Restore.Bridge.core
  intro A mass two
  obtain ⟨v,r,ord,types,room⟩ := vertical A mass two
  let R := fun y : Fin 55 => univ.filter (fun i => y-v i∈A i)
  let s := univ.filter (fun y => 2 ≤ (R y).card)
  obtain ⟨h,apart⟩ := horizontal R s r ord types room
  exact ⟨v,h,fun i hi j hj ne => apart i hi j hj ne⟩
end OMA.R_mo_271115_R8_H1_R1_H1_R1_H3_R1
