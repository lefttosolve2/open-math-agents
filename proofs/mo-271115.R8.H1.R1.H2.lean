import OMAReductions.R_mo_271115_R8_H1_R1
import Mathlib

/-! The finite interval reduces to composite sides and one representative from
each class of boards under column rotations and horizontal translations.
Credit: @Katsurado
-/

/-! The two reduction lemmas below are copied from the pinned side-35 and side-48 reductions. -/
namespace ToroidalSide50Restore
open Finset OMA.S_mo_271115

/-- Restore marks from singleton columns without disturbing the packed core. -/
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

/-- Remove singleton columns, pad to n marks, then restore the removed marks. -/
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

namespace ToroidalEffectiveDecision
open Finset OMA.S_mo_271115

/-- Rotate the columns vertically and then translate the whole board horizontally. -/
def relabel {n : ℕ} [NeZero n] (v : Shifts n) (d : Fin n) : Cell n ≃ Cell n where
  toFun p := (p.1 + v p.2, p.2 + d)
  invFun p := (p.1 - v (p.2 - d), p.2 - d)
  left_inv p := by cases p; simp
  right_inv p := by cases p; simp

def rotated {n : ℕ} [NeZero n] (S : Finset (Cell n)) (v : Shifts n) (d : Fin n) :=
  S.map (relabel v d).toEmbedding

theorem rotated_twice {n : ℕ} [NeZero n] (S : Finset (Cell n)) (v w : Shifts n) (d e : Fin n) :
    rotated (rotated S v d) w e = rotated S (fun c => v c + w (c+d)) (d+e) := by
  unfold rotated
  rw [Finset.map_map]
  congr 1
  ext p : 1
  exact Prod.ext (add_assoc _ _ _) (add_assoc _ _ _)

/-- The integer whose binary digits record the marked cells, in column-major order. -/
def boardCode {n : ℕ} (S : Finset (Cell n)) : ℕ :=
  ∑ p ∈ S, 2^(n*p.2.val+p.1.val)

def paired {n : ℕ} (S : Finset (Cell n)) : Prop :=
  ∀ p ∈ S, ∃ q ∈ S, q.2=p.2 ∧ q≠p

def representative {n : ℕ} [NeZero n] (S : Finset (Cell n)) : Prop :=
  (∀ c z : Fin n, boardCode S ≤ boardCode (rotated S (Function.update 0 c z) 0)) ∧
  (∀ d : Fin n, boardCode S ≤ boardCode (rotated S 0 d))

def solves {n : ℕ} (S : Finset (Cell n)) : Prop :=
  ∃ v h : Shifts n, ∀ j : Fin n, ∃! p : Cell n,
    p ∈ S ∧ (shiftRows h (shiftColumns v p)).2=j

theorem paired_rotated {n : ℕ} [NeZero n] {S : Finset (Cell n)} (pairedS : paired S)
    (v : Shifts n) (d : Fin n) : paired (rotated S v d) := by
  intro x hx
  obtain ⟨p,hm,e⟩ := mem_map.mp hx
  subst x
  obtain ⟨q,hq,col,ne⟩ := pairedS p hm
  exact ⟨relabel v d q,mem_map.mpr ⟨q,hq,rfl⟩,congrArg (·+d) col,
    fun eq => ne ((relabel v d).injective eq)⟩

theorem pullback_solution {n : ℕ} [NeZero n] (S : Finset (Cell n)) (v : Shifts n) (d : Fin n)
    (good : solves (rotated S v d)) : solves S := by
  obtain ⟨w,h,all⟩ := good
  let E := relabel v d
  let u : Shifts n := fun c => v c + w (c+d)
  have eq (p : Cell n) : (shiftRows h (shiftColumns w (E p))).2 =
      (shiftRows h (shiftColumns u p)).2+d := by
    change (p.2+d)+h ((p.1+v p.2)+w (p.2+d)) = (p.2+h (p.1+(v p.2+w (p.2+d))))+d
    rw [add_assoc p.1]; abel
  refine ⟨u,h,fun j => ?_⟩
  obtain ⟨x,⟨hx,whereX⟩,uniq⟩ := all (j+d)
  obtain ⟨p,hp,rfl⟩ := mem_map.mp hx
  have pos : (shiftRows h (shiftColumns u p)).2=j := add_right_cancel ((eq p).symm.trans whereX)
  refine ⟨p,⟨hp,pos⟩,?_⟩
  rintro q ⟨hq,whereQ⟩
  apply E.injective
  apply uniq
  exact ⟨mem_map.mpr ⟨q,hq,rfl⟩,(eq q).trans (congrArg (·+d) whereQ)⟩

theorem solve_representatives {n : ℕ} [NeZero n] : hasColumnTransversal n ↔
    ∀ S : Finset (Cell n), S.card=n → paired S → representative S → solves S := by
  constructor
  · exact fun all S size _ _ => all S size
  · intro test
    apply ToroidalSide50Restore.restore_from_core n
    intro S size pairedS
    classical
    let occurs (k : ℕ) := ∃ v : Shifts n, ∃ d : Fin n, boardCode (rotated S v d)=k
    have any : ∃ k, occurs k := ⟨_,0,0,rfl⟩
    obtain ⟨v,d,best⟩ := Nat.find_spec any
    have bound (w : Shifts n) (e : Fin n) :
        boardCode (rotated S v d) ≤ boardCode (rotated (rotated S v d) w e) := by
      rw [best,rotated_twice]
      exact Nat.find_min' any ⟨_,_,rfl⟩
    apply pullback_solution S v d
    exact test _ (by simpa [rotated] using size) (paired_rotated pairedS v d)
      ⟨fun c z => bound (Function.update 0 c z) 0,fun e => bound 0 e⟩

end ToroidalEffectiveDecision

namespace ToroidalEffectiveDecision
open Finset OMA.S_mo_271115
theorem score_rotated {n : ℕ} [NeZero n] (S : Finset (Cell n)) (v : Shifts n) (d : Fin n) :
    boardCode (rotated S v d) = ∑p∈S,2^(n*(p.2+d).val+(p.1+v p.2).val) := by
  simp [boardCode,rotated,relabel]
end ToroidalEffectiveDecision

open ToroidalEffectiveDecision Finset OMA.S_mo_271115
theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1.H2 := by
  intro n inst test
  apply solve_representatives.mpr
  intro S size pairedS rep
  apply test S size pairedS
  · intro c z
    have h:=rep.1 c z
    rw [score_rotated] at h
    simpa only [Pi.zero_apply,add_zero,boardCode] using h
  · intro d
    have h:=rep.2 d
    rw [score_rotated] at h
    simpa only [Pi.zero_apply,add_zero,boardCode] using h
