import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1
import Mathlib

/-! Place the three large columns using two overlap averages.
Place all remaining pairs while preserving the triple rows.
Credit: @Katsurado
-/
namespace ToroidalSwitch
open Finset
variable {n : ℕ} [NeZero n]

/-- Reserve the pair {x-d,x}. Usually translating both old points by d works.
If y+d hits the reserved point, the old pair has separation 2d, so it can
use the two neighbours of any suitable centre. -/
private theorem move_right (U : Finset (Fin n)) (d x y : Fin n)
    (h2 : d ≠ -d) (hx : x ∉ U) (ha : x+d ∈ U) (hy : y+d ∈ U)
    (many : 2 < (univ.filter (fun z : Fin n => z+d ∈ U ∧ z-d ∈ U)).card) :
    ∃ a : Fin n, ({x+a,y+a} : Finset _) ⊆ U ∧
      Disjoint ({x+a,y+a} : Finset _) ({x-d,x} : Finset _) := by
  have finish (a : Fin n) (left : x+a ∈ U) (right : y+a ∈ U)
      (first : x+a ≠ x-d) (second : y+a ≠ x-d) :
      ({x+a,y+a} : Finset _) ⊆ U ∧
      Disjoint ({x+a,y+a} : Finset _) ({x-d,x} : Finset _) := by
    have sub : ({x+a,y+a} : Finset _) ⊆ U :=
      insert_subset left (singleton_subset_iff.mpr right)
    refine ⟨sub, disjoint_insert_right.mpr ⟨?_, disjoint_singleton_right.mpr (fun h => hx (sub h))⟩⟩
    intro h
    rcases mem_insert.mp h with hit | hit
    · exact first hit.symm
    · exact second (mem_singleton.mp hit).symm
  by_cases clash : y+d = x-d
  · let t := x-d
    have atMost : ({t-d,t+d} : Finset (Fin n)).card ≤ 2 := by
      simpa using card_insert_le (t-d) ({t+d} : Finset (Fin n))
    obtain ⟨z,hz,free⟩ := exists_mem_notMem_of_card_lt_card (atMost.trans_lt many)
    obtain ⟨plus,minus⟩ := (mem_filter.mp hz).2
    have left : x+(z+d-x) = z+d := by abel
    have right : y+(z+d-x) = z-d := by
      calc
        _ = z+(y+d)-x := by abel
        _ = z-d := by rw [clash]; abel
    refine ⟨z+d-x, finish (z+d-x) (by rwa [left]) (by rwa [right]) ?_ ?_⟩
    · rw [left]
      exact fun h => free (mem_insert.mpr (Or.inl (eq_sub_iff_add_eq.mpr h)))
    · rw [right]
      exact fun h => free (mem_insert.mpr (Or.inr (mem_singleton.mpr (sub_eq_iff_eq_add.mp h))))
  · refine ⟨d, finish d ha hy ?_ clash⟩
    intro h
    rw [sub_eq_add_neg] at h
    exact h2 (add_left_cancel h)

theorem rescue (U : Finset (Fin n)) (d x y : Fin n) (hne : x ≠ y)
    (hd : d ≠ 0) (h2 : d ≠ -d) (hx : x ∉ U) (ha : x+d ∈ U) (hb : x-d ∈ U)
    (hy : y+d ∈ U ∨ y-d ∈ U)
    (many : 2 < (univ.filter (fun z : Fin n => z+d ∈ U ∧ z-d ∈ U)).card) :
    ∃ a b : Fin n, ({x+a,y+a} : Finset _) ⊆ U ∧
      ({b,b+d} : Finset _) ⊆ insert x U ∧
      Disjoint ({x+a,y+a} : Finset _) ({b,b+d} : Finset _) := by
  clear hne hd
  rcases hy with right | left
  · obtain ⟨a,sub,apart⟩ := move_right U d x y h2 hx ha right many
    refine ⟨a,x-d,sub,?_,?_⟩
    · rw [sub_add_cancel]
      exact insert_subset (mem_insert_of_mem hb) (singleton_subset_iff.mpr (mem_insert_self ..))
    · rwa [sub_add_cancel]
  · have reverse : 2 < (univ.filter (fun z : Fin n => z + -d ∈ U ∧ z - -d ∈ U)).card := by
      simpa only [sub_eq_add_neg, neg_neg, and_comm] using many
    obtain ⟨a,sub,apart⟩ := move_right U (-d) x y (fun h => h2 (neg_injective h)) hx
      (by rwa [← sub_eq_add_neg]) (by rwa [← sub_eq_add_neg]) reverse
    rw [sub_neg_eq_add, Finset.pair_comm (x+d) x] at apart
    exact ⟨a,x,sub,insert_subset (mem_insert_self ..)
      (singleton_subset_iff.mpr (mem_insert_of_mem ha)),apart⟩

end ToroidalSwitch

namespace ToroidalSwitch
open Finset
variable {n : ℕ} [NeZero n] {I : Type} [DecidableEq I]

def edge (d x : Fin n) : Finset (Fin n) := {x,x+d}

private lemma half (d : Fin n) (nz : d ≠ 0) (inv : d = -d) : d.val+d.val = n := by
  have h : d+d=0 := by exact add_eq_zero_iff_eq_neg.mpr inv
  have v := congrArg Fin.val h
  rw [Fin.val_add_eq_ite,Fin.val_zero] at v
  have pos : d.val ≠ 0 := fun z => nz (Fin.ext z)
  split at v <;> omega

private lemma cuts (A F : Finset (Fin n)) (s : Finset I) (E : I → Finset (Fin n))
    (cover : A ⊆ F ∪ s.biUnion E) :
    A.card ≤ F.card + ∑ i ∈ s, ((E i) ∩ A).card := by
  have sub : A ⊆ F ∪ s.biUnion (fun i => E i ∩ A) := by
    intro a ha
    rcases mem_union.mp (cover ha) with h|h
    · exact mem_union_left _ h
    · obtain ⟨i,hi,e⟩ := mem_biUnion.mp h
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨e,ha⟩⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_biUnion_le _))

private lemma count_edge (A : Finset (Fin n)) (x y : Fin n) (ne : x≠y) :
    (({x,y} : Finset _) ∩ A).card = (if x∈A then 1 else 0) + (if y∈A then 1 else 0) := by
  by_cases h : x∈A <;> by_cases k : y∈A <;>
    simp [←filter_mem_eq_inter,h,k,ne,filter_insert,filter_singleton]

private lemma select_edge (A B F : Finset (Fin n)) (s : Finset I) (d r : I → Fin n)
    (nz : ∀ i∈s,d i ≠ 0) (a : A ⊆ F ∪ s.biUnion (fun i => edge (d i) (r i)))
    (b : B ⊆ F ∪ s.biUnion (fun i => edge (d i) (r i)))
    (large : 2*F.card+2*s.card < A.card+B.card) :
    ∃ i∈s, ∃ x y : Fin n, x≠y ∧ edge (d i) (r i) = {x,y} ∧
      x∈A ∧ x∈B ∧ (y∈A ∨ y∈B) := by
  let E := fun i => edge (d i) (r i)
  have ca := cuts A F s E a
  have cb := cuts B F s E b
  have pick : ∃ i∈s, 2 < ((E i) ∩ A).card + ((E i) ∩ B).card := by
    by_contra! h
    have total := sum_le_sum h
    rw [sum_add_distrib, sum_const, smul_eq_mul] at total
    omega
  obtain ⟨i,hi,big⟩ := pick
  let x := r i
  let y := r i+d i
  have ne : x≠y := by
    show r i ≠ r i+d i
    exact fun e => nz i hi (add_left_cancel (e.symm.trans (add_zero (r i)).symm))
  change (({x,y} : Finset _) ∩ A).card + (({x,y} : Finset _) ∩ B).card > 2 at big
  rw [count_edge A x y ne,count_edge B x y ne] at big
  refine ⟨i,hi,?_⟩
  by_cases h : x∈A ∧ x∈B
  · refine ⟨x,y,ne,rfl,h.1,h.2,?_⟩
    by_contra! k
    simp [h.1,h.2,k.1,k.2] at big
  · have g : y∈A ∧ y∈B ∧ (x∈A ∨ x∈B) := by
      by_cases u : x∈A <;> by_cases v : x∈B <;> by_cases w : y∈A <;> by_cases z : y∈B <;>
        simp [u,v,w,z] at big h ⊢
    exact ⟨y,x,ne.symm,pair_comm _ _,g⟩

private lemma translate_size (U : Finset (Fin n)) (d : Fin n) :
    (univ.filter (fun x : Fin n => x+d∈U)).card = U.card := by
  refine card_bij (fun x _ => x+d) (fun x h => (mem_filter.mp h).2) ?_ ?_
  · exact fun x _ y _ h => add_right_cancel h
  · intro y hy
    exact ⟨y-d,mem_filter.mpr ⟨mem_univ _,by simpa using hy⟩,sub_add_cancel ..⟩

def Packed (s : Finset I) (d : I → Fin n) (F : Finset (Fin n)) (r : I → Fin n) : Prop :=
  (∀ i∈s,Disjoint (edge (d i) (r i)) F) ∧
  ∀ i∈s,∀ j∈s,i≠j → Disjoint (edge (d i) (r i)) (edge (d j) (r j))
end ToroidalSwitch

namespace ToroidalSwitch
open Finset
variable {n : ℕ} [NeZero n] {I : Type} [DecidableEq I]
variable {d : I → Fin n} {s : Finset I} {r : I → Fin n} {F : Finset (Fin n)}

private lemma append_edge {k : I} (off : k∉s) (pack : Packed s d F r) (b : Fin n)
    (free : Disjoint (edge (d k) b) F)
    (ok : ∀ j∈s,Disjoint (edge (d k) b) (edge (d j) (r j))) :
    Packed (insert k s) d F (Function.update r k b) := by
  have skip (i) (hi : i∈s) : i≠k := by rintro rfl; contradiction
  constructor
  · intro i hi
    rcases mem_insert.mp hi with e|h
    · subst i; simpa using free
    · rw [Function.update_of_ne (skip i h)]
      exact pack.1 i h
  · intro i hi j hj ne
    rcases mem_insert.mp hi with e|h
    · subst i
      have h := (mem_insert.mp hj).resolve_left ne.symm
      rw [Function.update_self,Function.update_of_ne ne.symm]
      exact ok j h
    rw [Function.update_of_ne (skip i h)]
    rcases mem_insert.mp hj with e|u
    · subst j; rw [Function.update_self]; exact (ok i h).symm
    rw [Function.update_of_ne (skip j u)]
    exact pack.2 i h j u ne

private lemma exchange (k : I) (off : k∉s) (pack : Packed s d F r)
    (nz : ∀ i∈s,d i ≠ 0) (new : d k ≠ 0) (ord : d k = -d k → ∀ i∈s,d i = -d i)
    (room : 3*s.card+2*F.card+2 ≤ n) :
    ∃ w, Packed (insert k s) d F w := by
  let E := fun i => edge (d i) (r i)
  let M := F ∪ s.biUnion E
  let U := Mᶜ
  have small : M.card ≤ F.card + 2*s.card := by
    have aux : (s.biUnion E).card ≤ ∑ _∈s, 2 := by
      apply card_biUnion_le.trans
      apply sum_le_sum
      intro i _
      simpa [E,edge] using card_insert_le (r i) ({r i+d i} : Finset _)
    rw [sum_const,smul_eq_mul,mul_comm] at aux
    exact (card_union_le ..).trans (Nat.add_le_add_left aux _)
  have cu : U.card = n-M.card := by simp [U,card_compl]
  have old (i) (hi : i∈s) : E i ⊆ M :=
    fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨i,hi,h⟩)
  have forbid : F ⊆ M := subset_union_left
  have apart {D G : Finset (Fin n)} (u : D ⊆ U) (g : G ⊆ M) : Disjoint D G :=
    disjoint_left.mpr (fun _ hd hg => mem_compl.mp (u hd) (g hg))
  by_cases direct : ∃ b, edge (d k) b ⊆ U
  · obtain ⟨b,hb⟩ := direct
    exact ⟨_,append_edge off pack b (apart hb forbid) (fun j hj => apart hb (old j hj))⟩
  let A := univ.filter (fun z : Fin n => z+d k ∈ U)
  let B := univ.filter (fun z : Fin n => z-d k ∈ U)
  have ca : A.card=U.card := translate_size U (d k)
  have cb : B.card=U.card := by simpa only [B,sub_eq_add_neg] using translate_size U (-d k)
  have sa : A ⊆ M := by
    intro z hz
    by_contra h
    exact direct ⟨z,insert_subset (mem_compl.mpr h) (singleton_subset_iff.mpr (mem_filter.mp hz).2)⟩
  have sb : B ⊆ M := by
    intro z hz
    by_contra h
    apply direct
    refine ⟨z-d k,?_⟩
    rw [edge,sub_add_cancel]
    exact insert_subset (mem_filter.mp hz).2 (singleton_subset_iff.mpr (mem_compl.mpr h))
  have both : 2 < (univ.filter (fun z : Fin n => z+d k ∈ U ∧ z-d k ∈ U)).card := by
    have eq : univ.filter (fun z : Fin n => z+d k ∈ U ∧ z-d k ∈ U) = A ∩ B := by
      ext z; simp [A,B]
    rw [eq]
    have := card_union_add_card_inter A B
    have sub := card_le_card (union_subset sa sb)
    omega
  obtain ⟨i,hi,x,y,ne,eq,xa,xb,yn⟩ := select_edge A B F s d r nz sa sb (by omega)
  have hx : x∈E i := by simp [E,eq]
  have hy : y∈E i := by simp [E,eq]
  have outside : x∉U := fun h => mem_compl.mp h (old i hi hx)
  have extra : d k ≠ -d k := by
    intro halfturn
    have he : d i = d k := Fin.ext (by
      have := half (d k) new halfturn
      have := half (d i) (nz i hi) (ord halfturn i hi)
      omega)
    have mem : x+d k ∈ E i := by
      change x+d k ∈ edge (d i) (r i)
      rw [he, edge]
      change x∈edge (d i) (r i) at hx
      rw [he,edge] at hx
      rcases mem_insert.mp hx with e|e
      · rw [e]; simp
      rw [mem_singleton.mp e,add_assoc,add_eq_zero_iff_eq_neg.mpr halfturn,add_zero]
      exact mem_insert_self ..
    exact mem_compl.mp (mem_filter.mp xa).2 (old i hi mem)
  obtain ⟨a,b,left,right,sep⟩ := rescue U (d k) x y ne new extra outside
    (mem_filter.mp xa).2 (mem_filter.mp xb).2
    (by simpa [A,B] using yn) both
  have shifted : edge (d i) (r i+a) = {x+a,y+a} := by
    have e := congrArg (fun q : Finset (Fin n) => q.map (Equiv.addRight a).toEmbedding) eq
    simpa [edge,add_right_comm (r i) a (d i)] using e
  rw [←shifted] at left sep
  let t := s.erase i
  have relax {D G : Finset (Fin n)} (u : D ⊆ insert x U)
      (g : G ⊆ M) (exclude : x∉G) : Disjoint D G := by
    apply disjoint_left.mpr
    intro z hz hg
    rcases mem_insert.mp (u hz) with h|h
    · exact exclude (h ▸ hg)
    exact mem_compl.mp h (g hg)
  have sub : t ⊆ s := erase_subset .. 
  have part : Packed t d F r :=
    ⟨fun j h => pack.1 j (sub h),fun j h l u => pack.2 j (sub h) l (sub u)⟩
  have placed := append_edge (notMem_erase i s) part (r i+a) (apart left forbid)
    (fun j hj => apart left (old j (sub hj)))
  rw [insert_erase hi] at placed
  refine ⟨_,append_edge off placed b
    (relax right forbid (disjoint_left.mp (pack.1 i hi) hx)) ?_⟩
  intro j hj
  by_cases e : j=i
  · subst j; rw [Function.update_self]; exact sep.symm
  rw [Function.update_of_ne e]
  exact relax right (old j hj) (disjoint_left.mp (pack.2 i hi j hj (Ne.symm e)) hx)

theorem pack_differences (s : Finset I) (d : I → Fin n) (F : Finset (Fin n))
    (nz : ∀ i∈s,d i ≠ 0) (room : 3*s.card+2*F.card ≤ n+1) :
    ∃ r, Packed s d F r := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases empty : s = ∅
    · exact ⟨fun _ => 0, by simp [Packed,empty]⟩
    have pick : ∃ k∈s, d k = -d k → ∀ i∈s,d i = -d i := by
      by_cases every : ∀ i∈s,d i = -d i
      · obtain ⟨k,hk⟩ := nonempty_iff_ne_empty.mpr empty
        exact ⟨k,hk,fun _ => every⟩
      push Not at every
      obtain ⟨k,hk,h⟩ := every
      exact ⟨k,hk,fun p => (h p).elim⟩
    obtain ⟨k,hk,ord⟩ := pick
    have size := card_erase_add_one hk
    have good : ∀ i∈s.erase k,d i ≠ 0 := fun i h => nz i (mem_of_mem_erase h)
    obtain ⟨r,pack⟩ := ih _ (erase_ssubset hk) good (by omega)
    have next := exchange k (notMem_erase k s) pack good (nz _ hk)
      (fun e i h => ord e i (mem_of_mem_erase h)) (by omega)
    rwa [insert_erase hk] at next

end ToroidalSwitch

namespace ToroidalSwitch
open Finset
variable {n : ℕ} [NeZero n]

theorem pair_rows (R : Fin n → Finset (Fin n)) (s : Finset (Fin n)) (F : Finset (Fin n))
    (two : ∀ i∈s, (R i).card=2) (space : 3*s.card+2*F.card ≤ n+1) :
    ∃ h : Fin n → Fin n, (∀ i∈s, Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding) F) ∧
      ∀ i∈s,∀ j∈s, i≠j → Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding)
        ((R j).map (Equiv.addRight (h j)).toEmbedding) := by
  classical
  have rep : ∀ i, ∃ a b : Fin n, i∈s → a≠b ∧ R i={a,b} := by
    intro i
    by_cases hi : i∈s
    · obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp (two i hi)
      exact ⟨a,b,fun _ => ⟨ne,eq⟩⟩
    exact ⟨0,0,fun u => (hi u).elim⟩
  choose a b layout using rep
  let d := fun i => b i-a i
  have nz : ∀ i∈s,d i≠0 := fun i h e => (layout i h).1 (sub_eq_zero.mp e).symm
  obtain ⟨r,avoid,sep⟩ := pack_differences s d F nz space
  let h := fun i => r i-a i
  have at_i (i) (hi : i∈s) : (R i).map (Equiv.addRight (h i)).toEmbedding = edge (d i) (r i) := by
    have one : a i+h i = r i := by unfold h; abel
    have other : b i+h i = r i+d i := by unfold h d; abel
    simp [(layout i hi).2,edge,one,other]
  refine ⟨h,fun i hi => ?_,fun i hi j hj ne => ?_⟩
  · rw [at_i i hi]; exact avoid i hi
  rw [at_i i hi,at_i j hj]; exact sep i hi j hj ne

theorem attach_rows (R : Fin n → Finset (Fin n)) (s T : Finset (Fin n))
    (two : ∀ i∈s \ T, (R i).card=2)
    (g : Fin n → Fin n)
    (placed : ∀ i∈T, ∀ j∈T, i≠j → Disjoint ((R i).map (Equiv.addRight (g i)).toEmbedding)
        ((R j).map (Equiv.addRight (g j)).toEmbedding))
    (space : 3 * (s \ T).card +
      2 * (T.biUnion (fun i => (R i).map (Equiv.addRight (g i)).toEmbedding)).card ≤ n+1) :
    ∃ h : Fin n → Fin n, ∀ i∈s,∀ j∈s, i≠j → Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding)
        ((R j).map (Equiv.addRight (h j)).toEmbedding) := by
  let F := T.biUnion (fun i => (R i).map (Equiv.addRight (g i)).toEmbedding)
  obtain ⟨w,avoid,sep⟩ := pair_rows R (s \ T) F two space
  have sub (i) (hi : i∈T) : (R i).map (Equiv.addRight (g i)).toEmbedding ⊆ F :=
    fun _ h => mem_biUnion.mpr ⟨i,hi,h⟩
  refine ⟨fun i => if i∈T then g i else w i,?_⟩
  intro i hi j hj ne
  dsimp only
  by_cases a : i∈T
  · rw [if_pos a]
    by_cases b : j∈T
    · rw [if_pos b]; exact placed i a j b ne
    rw [if_neg b]
    exact ((avoid j (mem_sdiff.mpr ⟨hj,b⟩)).mono_right (sub i a)).symm
  rw [if_neg a]
  by_cases b : j∈T
  · rw [if_pos b]
    exact (avoid i (mem_sdiff.mpr ⟨hi,a⟩)).mono_right (sub j b)
  rw [if_neg b]
  exact sep i (mem_sdiff.mpr ⟨hi,a⟩) j (mem_sdiff.mpr ⟨hj,b⟩) ne
end ToroidalSwitch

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

end ToroidalSmallColumns


namespace ToroidalExtra

open Finset ToroidalSmallColumns

variable {n : ℕ} [NeZero n]

abbrev K (n : ℕ) := Fin n

private theorem source (E B : Finset (Fin n)) (lt : B.card < E.card) (d : Fin n) :
    ∃ x ∈ E, x+d∉B := by
  obtain ⟨y,mem,free⟩ := exists_mem_notMem_of_card_lt_card
    (show B.card < (E.map (Equiv.addRight d).toEmbedding).card by simpa using lt)
  obtain ⟨x,hx,rfl⟩ := mem_map.mp mem
  exact ⟨x,hx,free⟩

/-- Place both marks on empty rows while more than half the rows are empty.
Thereafter at most one mark lands on a row that already has one mark. -/
private theorem choose_pair (l : Fin n → ℕ) (A : Finset (Fin n)) (two : A.card = 2)
    (room : (∑ y, l y) + 2 ≤ n) :
    ∃ z : Fin n, ∃ q : Finset (Fin n), q.card ≤ 1 ∧
      (q.card = 0 ∨ n + 2*(∑ y, (l y-1)) ≤ 2*(∑ y, l y)) ∧
      ∀ y, y-z∈A → l y=0 ∨ (l y=1 ∧ y∈q) := by
  classical
  let E := univ.filter (fun y => l y=0)
  let B := univ.filter (fun y => 2 ≤ l y)
  have count : (∑ y, l y) + E.card = Fintype.card (Fin n) + (∑ y, (l y-1)) := by
    simp only [E, Finset.card_filter]
    rw [← Finset.card_univ, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    split <;> omega
  rw [Fintype.card_fin] at count
  have bad : B.card ≤ ∑ y, (l y-1) := by
    simp only [B, Finset.card_filter]
    apply Finset.sum_le_sum
    intro y _
    split <;> omega
  have more : B.card < E.card := by omega
  obtain ⟨a,b,_,shape⟩ := card_eq_two.mp two
  let d := b-a
  obtain ⟨x,hx,hz,limit⟩ : ∃ x, l x=0 ∧ l (x+d) ≤ 1 ∧
      (l (x+d)=0 ∨ n + 2*(∑ y, (l y-1)) ≤ 2*(∑ y, l y)) := by
    by_cases early : n < 2*E.card
    · have lt : Eᶜ.card < E.card := by rw [card_compl, Fintype.card_fin]; omega
      obtain ⟨x,he,h⟩ := source _ _ lt d
      have h0 := (mem_filter.mp (not_not.mp (fun hn => h (mem_compl.mpr hn)))).2
      exact ⟨x,(mem_filter.mp he).2,by omega,Or.inl h0⟩
    · obtain ⟨x,he,h⟩ := source _ _ more d
      have light : l (x+d) ≤ 1 := by
        by_contra! big
        exact h (mem_filter.mpr ⟨mem_univ _,big⟩)
      exact ⟨x,(mem_filter.mp he).2,light,Or.inr (by omega)⟩
  let q : Finset (Fin n) := if l (x+d)=0 then ∅ else {x+d}
  refine ⟨x-a,q,?_,?_,?_⟩
  · dsimp only [q]
    split <;> simp
  · rcases limit with empty | late
    · exact Or.inl (by simp [q,empty])
    · exact Or.inr late
  · intro y hy
    simp only [shape,mem_insert,mem_singleton] at hy
    rcases hy with hy|hy
    · have eq : y=x := by calc
        y = a+(x-a) := sub_eq_iff_eq_add.mp hy
        _ = x := by abel
      exact Or.inl (eq ▸ hx)
    · have eq : y=x+d := by calc
        y = b+(x-a) := sub_eq_iff_eq_add.mp hy
        _ = x+d := by dsimp [d]; abel
      rw [eq]
      by_cases empty : l (x+d)=0
      · exact Or.inl empty
      · exact Or.inr ⟨by omega,by simp [q,empty]⟩

/-- Add two-mark columns without changing any row of final size at least three.
The total excess above one mark per occupied row stays at most one third of n. -/
theorem extend {R : Fin n → Finset (Fin n)} (s t : Finset (Fin n)) (dis : Disjoint s t)
    (two : ∀ i∈t, (R i).card=2) (mass : (∑ i∈s∪t, (R i).card) ≤ n)
    (v₀ : Fin n → Fin n) (init : 6 * (∑ y, ((row R s v₀ y).card - 1)) ≤ n ∨
      6 * (∑ y, ((row R s v₀ y).card - 1)) + n ≤ 3 * (∑ i∈s, (R i).card)) :
    ∃ v : Fin n → Fin n, 3 * (∑ y, ((row R (s∪t) v y).card - 1)) ≤ n ∧
      (∀ y, 3 ≤ (row R (s∪t) v y).card → row R (s∪t) v y = row R s v₀ y) := by
  classical
  let initial := ∑ y, ((row R s v₀ y).card - 1)
  let load (u : Finset (Fin n)) := ∑ i∈s∪u, (R i).card
  let extra (u : Finset (Fin n)) (v : Fin n → Fin n) :=
    ∑ y, ((row R (s∪u) v y).card - 1)
  let base := ∑ i∈s, (R i).card
  change 6 * initial ≤ n ∨ 6 * initial + n ≤ 3 * base at init
  have run : ∀ u ⊆ t, ∃ v : Fin n → Fin n,
      (extra u v ≤ initial ∨ 4*extra u v+n ≤ 2*load u+2*initial) ∧
      2*extra u v + base ≤ 2*initial + load u ∧
      (∀ y, 3 ≤ (row R (s∪u) v y).card → row R (s∪u) v y = row R s v₀ y) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨v₀,Or.inl (by simp [extra,initial]),by simp [extra,initial,base,load],by simp⟩
    | @insert i u fresh ih =>
      intro incl
      have inc := insert_subset_iff.mp incl
      have hout : i∉s∪u := by
        simp only [mem_union,not_or]
        exact ⟨fun h => disjoint_left.mp dis h inc.1,fresh⟩
      obtain ⟨v,inv,stepBound,keep⟩ := ih inc.2
      let l := fun y => (row R (s∪u) v y).card
      have balance : (∑ y, l y) = load u := row_sum R _ v
      have key : s∪insert i u = insert i (s∪u) := by ext; simp
      have grow : load (insert i u) = load u+2 := by
        dsimp only [load]
        rw [key, sum_insert hout, two i inc.1, Nat.add_comm]
      have cap : load (insert i u) ≤ n :=
        (sum_le_sum_of_subset_of_nonneg (union_subset_union_right incl) (by intros; omega)).trans mass
      obtain ⟨z,q,qsize,late,ok⟩ := choose_pair l (R i) (two i inc.1) (by omega)
      change q.card=0 ∨ n+2*extra u v ≤ 2*(∑ y, l y) at late
      let w := Function.update v i z
      have next (y : Fin n) : row R (s∪insert i u) w y =
          if y-z∈R i then insert i (row R (s∪u) v y) else row R (s∪u) v y := by
        have rest : (s∪u).filter (fun j => y-w j∈R j) = row R (s∪u) v y := by
          apply filter_congr
          intro j hj
          have ne : j≠i := fun e => hout (e ▸ hj)
          simp [w,Function.update_of_ne ne]
        change (s∪insert i u).filter (fun j => y-w j∈R j) = _
        rw [key,filter_insert,rest]
        simp [w]
      have ni (y : Fin n) : i∉row R (s∪u) v y := fun h => hout (mem_filter.mp h).1
      have delta : extra (insert i u) w ≤ extra u v + q.card := by
        have cq : q.card = ∑ y : Fin n, if y∈q then (1:ℕ) else 0 := by
          rw [← Finset.sum_filter]
          simp
        dsimp only [extra]
        rw [cq, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro y _
        rw [next]
        by_cases hit : y-z∈R i
        · rw [if_pos hit, card_insert_of_notMem (ni y)]
          change l y + 1 - 1 ≤ l y - 1 + (if y∈q then 1 else 0)
          rcases ok y hit with zero|⟨one,inside⟩
          · simp [zero]
          · simp [one,inside]
        · rw [if_neg hit]
          exact Nat.le_add_right _ _
      refine ⟨w,by omega,by omega,?_⟩
      intro y
      rw [next]
      by_cases hit : y-z∈R i
      · rw [if_pos hit, card_insert_of_notMem (ni y)]
        have light : (row R (s∪u) v y).card ≤ 1 := by
          change l y ≤ 1
          rcases ok y hit with h|⟨h,_⟩ <;> omega
        intro high
        omega
      · rw [if_neg hit]
        exact keep y
  obtain ⟨v,inv,stepBound,keep⟩ := run t (by rfl)
  refine ⟨v,?_,keep⟩
  change 3*extra t v ≤ n
  change load t ≤ n at mass
  omega

end ToroidalExtra

namespace ToroidalExtra
open Finset ToroidalSmallColumns

private theorem start_bounds (n a b c x y : ℕ) (hn : 0 < n)
    (ac : a ≤ c) (bc : b ≤ c) (mass : a+b+c ≤ n)
    (hx : n*x ≤ a*b) (hy : n*y ≤ (a+b)*c) :
    9*x ≤ n ∧ 3*n*(x+y) ≤ (a+b+c)^2 := by
  have sq : 3*(a*b+(a+b)*c) ≤ (a+b+c)^2 := by
    have z : 3*((a : ℤ)*b+((a : ℤ)+b)*c) ≤ ((a : ℤ)+b+c)^2 := by
      nlinarith only [sq_nonneg ((a : ℤ)-b), sq_nonneg ((a : ℤ)-c),
        sq_nonneg ((b : ℤ)-c)]
    exact_mod_cast z
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hn
    nlinarith only [hx, sq, Nat.mul_le_mul mass mass,
      Nat.mul_le_mul_left a bc, Nat.mul_le_mul_right b ac]
  · nlinarith only [hx, hy, sq]

/-- Translate the two smaller columns first, then translate the largest
column against their union. -/
theorem start {n : ℕ} [NeZero n] (A : Fin n → Finset (Fin n)) (s : Finset (Fin n))
    (hs : s.card = 3) (mass : (∑ i∈s, (A i).card) ≤ n) :
    ∃ v : Fin n → Fin n, (∀ y, (row A s v y).card ≤ 3) ∧
      9 * (univ.filter (fun y => (row A s v y).card=3)).card ≤ n ∧
      3*n*(∑ y, ((row A s v y).card - 1)) ≤ (∑ i∈s, (A i).card)^2 := by
  classical
  obtain ⟨k,hk,largest⟩ := s.exists_max_image (fun i => (A i).card)
    (Finset.card_pos.mp (by omega : 0 < s.card))
  have two : (s.erase k).card = 2 := by rw [card_erase_of_mem hk, hs]
  obtain ⟨i,j,ij,labels⟩ := card_eq_two.mp two
  have hi : i ∈ s.erase k := by rw [labels]; simp
  have hj : j ∈ s.erase k := by rw [labels]; simp
  obtain ⟨ik,mi⟩ := mem_erase.mp hi
  obtain ⟨jk,mj⟩ := mem_erase.mp hj
  have shape : s = {i,j,k} := by
    calc
      s = insert k (s.erase k) := (insert_erase hk).symm
      _ = _ := by
        rw [labels]
        ext z
        simp only [mem_insert, mem_singleton]
        exact or_comm.trans or_assoc
  have total : (∑ u∈s, (A u).card) = (A i).card+(A j).card+(A k).card := by
    rw [shape]
    simp [ij,ik,jk,Nat.add_assoc]
  rw [total] at mass
  obtain ⟨b,hb⟩ := ToroidalPairPlacementBase.overlap (A i) (A j)
  let B := (A j).image (fun x => x+b)
  rw [Fintype.card_fin] at hb
  change n * (A i ∩ B).card ≤ (A i).card * (A j).card at hb
  obtain ⟨c,hc⟩ := ToroidalPairPlacementBase.overlap (A i ∪ B) (A k)
  let C := (A k).image (fun x => x+c)
  rw [Fintype.card_fin] at hc
  have bound : n * ((A i ∪ B) ∩ C).card ≤ ((A i).card+(A j).card)*(A k).card := by
    have bs : B.card ≤ (A j).card := Finset.card_image_le
    exact hc.trans (Nat.mul_le_mul_right _ ((card_union_le _ _).trans
      (Nat.add_le_add (le_refl _) bs)))
  obtain ⟨few,cost⟩ := start_bounds _ _ _ _ _ _ (NeZero.pos n)
    (largest i mi) (largest j mj) mass hb bound
  let v : Fin n → Fin n := fun u => if u=j then b else if u=k then c else 0
  have moved (X : Finset (Fin n)) (d y : Fin n) :
      y-d ∈ X ↔ y ∈ X.image (fun z => z+d) := by
    constructor
    · intro h
      exact mem_image.mpr ⟨y-d,h,sub_add_cancel y d⟩
    · intro h
      obtain ⟨z,hz,rfl⟩ := mem_image.mp h
      simpa using hz
  have count (y : Fin n) : (row A s v y).card =
      (if y∈A i then 1 else 0) + (if y∈B then 1 else 0) + (if y∈C then 1 else 0) := by
    rw [row, shape, card_filter, sum_insert (by simp [ij,ik]),
      sum_insert (by simp [jk]), sum_singleton]
    have mb : y-b ∈ A j ↔ y ∈ B := moved _ _ _
    have mc : y-c ∈ A k ↔ y ∈ C := moved _ _ _
    simp [v,ij,ik,jk,Ne.symm jk,mb,mc,Nat.add_assoc]
  refine ⟨v, ?_, ?_, ?_⟩
  · intro y
    exact (Finset.card_le_card (filter_subset (fun i => y-v i ∈ A i) s)).trans hs.le
  · have sub : univ.filter (fun y => (row A s v y).card=3) ⊆ A i ∩ B := by
      intro y hy
      have h := (mem_filter.mp hy).2
      rw [count] at h
      by_cases ha : y∈A i <;> by_cases hB : y∈B <;> by_cases hC : y∈C <;>
        simp [ha,hB,hC] at h ⊢
    exact (Nat.mul_le_mul_left 9 (card_le_card sub)).trans few
  · have card (U : Finset (Fin n)) : U.card = ∑ y, if y∈U then 1 else 0 := by simp
    have extra : (∑ y, ((row A s v y).card-1)) = (A i ∩ B).card + ((A i ∪ B) ∩ C).card := by
      rw [card (A i ∩ B), card ((A i ∪ B) ∩ C), ← sum_add_distrib]
      apply sum_congr rfl
      intro y _
      rw [count]
      by_cases ha : y∈A i <;> by_cases hB : y∈B <;> by_cases hC : y∈C <;>
        simp [ha,hB,hC]
    rw [extra, total]
    exact cost

end ToroidalExtra

namespace ToroidalExtra
open Finset

/-- First place the rows of size at least three. The excess bound then gives
enough space to attach the pairs. -/
theorem pack_three {n : ℕ} [NeZero n] (R : Fin n → Finset (Fin n)) (s : Finset (Fin n))
    (large : ∀ i∈s, 2 ≤ (R i).card)
    (excess : 3*(∑ i∈s, ((R i).card-1)) ≤ n)
    (limit : ∀ i∈s, (R i).card ≤ 3)
    (triples : 9 * (s.filter (fun i => 3 ≤ (R i).card)).card ≤ n) :
    ∃ h : Fin n → Fin n, ∀ i∈s, ∀ j∈s, i≠j →
      Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding)
        ((R j).map (Equiv.addRight (h j)).toEmbedding) := by
  classical
  let T := s.filter (fun i => 3 ≤ (R i).card)
  have sub : T ⊆ s := filter_subset _ _
  have big (i : Fin n) (hi : i ∈ T) : 3 ≤ (R i).card := (mem_filter.mp hi).2
  have two (i : Fin n) (hi : i ∈ s \ T) : (R i).card = 2 := by
    obtain ⟨hs,ht⟩ := mem_sdiff.mp hi
    have low := large i hs
    have small : ¬ 3 ≤ (R i).card := fun h => ht (mem_filter.mpr ⟨hs,h⟩)
    omega
  have budget (u : Finset (Fin n)) (incl : u ⊆ T) (i : Fin n) (_hi : i ∈ u)
      (least : ∀ j∈u, (R i).card ≤ (R j).card) :
      (∑ j∈u.erase i, (R i).card*(R j).card) < Fintype.card (Fin n) := by
    have tri (j) (hj : j∈u) : (R j).card=3 :=
      Nat.le_antisymm (limit j (sub (incl hj))) (big j (incl hj))
    have same : (∑ j∈u.erase i, (R i).card*(R j).card) = (u.erase i).card*9 :=
      sum_const_nat (fun j hj => by rw [tri i _hi,tri j (mem_of_mem_erase hj)])
    rw [same,Fintype.card_fin]
    have split := card_erase_add_one _hi
    have cnt := card_le_card incl
    change 9 * T.card ≤ n at triples
    omega
  obtain ⟨g,placed⟩ := ToroidalPairPlacementBase.ordered_pack R T budget
  refine ToroidalSwitch.attach_rows R s T two g ?_ ?_
  · intro i hi j hj ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,ea⟩ := mem_map.mp hx
    obtain ⟨b,hb,eb⟩ := mem_map.mp hy
    exact placed i hi j hj ne a ha b hb (ea.trans eb.symm)
  · have used : (T.biUnion (fun i => (R i).map (Equiv.addRight (g i)).toEmbedding)).card ≤
        ∑ i∈T, (R i).card := by
      refine card_biUnion_le.trans ?_
      simp only [card_map, le_refl]
    have cost : 2 * (∑ i∈T, (R i).card) ≤ 3 * (∑ i∈T, ((R i).card-1)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply sum_le_sum
      intro i hi
      have := big i hi
      omega
    have pairs : (∑ i∈s \ T, ((R i).card-1)) = (s \ T).card := by
      calc
        _ = (s \ T).card * 1 := sum_const_nat (fun i hi => by rw [two i hi])
        _ = _ := Nat.mul_one _
    have apart : Disjoint (s \ T) T :=
      disjoint_left.mpr (fun _ hi ht => (mem_sdiff.mp hi).2 ht)
    have inc : (s \ T) ∪ T ⊆ s := by
      intro i hi
      rcases mem_union.mp hi with h | h
      · exact (mem_sdiff.mp h).1
      · exact sub h
    have total : (∑ i∈(s \ T) ∪ T, ((R i).card-1)) ≤ ∑ i∈s, ((R i).card-1) :=
      sum_le_sum_of_subset inc
    rw [sum_union apart, pairs] at total
    omega

end ToroidalExtra

namespace ToroidalExtra
open Finset ToroidalSmallColumns

private theorem ready {n m x : ℕ} (hn : 0 < n) (hm : m ≤ n) (cap : 3*n*x ≤ m^2) :
    6*x ≤ n ∨ 6*x+n ≤ 3*m := by
  by_cases l : 2*m ≤ n
  · left
    apply Nat.le_of_mul_le_mul_left _ hn
    nlinarith only [cap,Nat.mul_le_mul_right m l,Nat.mul_le_mul_left n hm]
  · right
    apply Nat.le_of_mul_le_mul_left _ hn
    obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le hm
    have hd : d ≤ m := by omega
    rw [eq] at cap ⊢
    nlinarith only [cap,Nat.mul_le_mul_left d hd]
      
theorem place_three {n : ℕ} [NeZero n] (hn : 3 ≤ n) (A : Fin n → Finset (Fin n))
    (mass : (∑i,(A i).card)=n) (paired : ∀ i, (A i).Nonempty → 2 ≤ (A i).card)
    (few : (univ.filter (fun i => 3 ≤ (A i).card)).card ≤ 3) :
    ∃ v h : Fin n → Fin n, ∀ i∈univ.filter (fun y => 2 ≤ (row A univ v y).card),
      ∀ j∈univ.filter (fun y => 2 ≤ (row A univ v y).card), i≠j →
      Disjoint ((row A univ v i).map (Equiv.addRight (h i)).toEmbedding)
        ((row A univ v j).map (Equiv.addRight (h j)).toEmbedding) := by
  classical
  obtain ⟨s,contains,_,size⟩ := exists_subsuperset_card_eq (subset_univ _) few (by simpa using hn)
  let t := univ.filter (fun i => i∉s ∧ (A i).card = 2)
  have dis : Disjoint s t := disjoint_left.mpr fun i h hi => (mem_filter.mp hi).2.1 h
  have two (i) (hi : i∈t) := (mem_filter.mp hi).2.2
  have part (u : Finset (Fin n)) : (∑i∈u,(A i).card) ≤ n :=
    (sum_le_sum_of_subset (subset_univ u)).trans mass.le
  obtain ⟨v₀,lim,triples,score⟩ := start A s size (part s)
  obtain ⟨v,excess,kept⟩ := extend (R:=A) s t dis two (part _) v₀
    (ready (NeZero.pos n) (part s) score)
  have all (y) : row A univ v y = row A (s∪t) v y := by
    ext i
    simp only [row,mem_filter,mem_univ,true_and]
    refine ⟨fun h => ⟨?_,h⟩,fun h => h.2⟩
    have low := paired i ⟨_,h⟩
    by_cases hs : i∈s
    · exact mem_union_left _ hs
    have high : ¬3 ≤ (A i).card := fun le => hs (contains (mem_filter.mpr ⟨mem_univ _,le⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hs,by omega⟩)
  let R := row A univ v
  let active := univ.filter (fun i => 2 ≤ (R i).card)
  have old (i) (hi : 3 ≤ (R i).card) : R i = row A s v₀ i := by
    change 3 ≤ (row A univ v i).card at hi
    rw [all i] at hi
    exact (all i).trans (kept i hi)
  have sub : active.filter (fun i => 3 ≤ (R i).card) ⊆
      univ.filter (fun y => (row A s v₀ y).card=3) := by
    intro i hi
    have hit := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _,Nat.le_antisymm (lim i) ?_⟩
    rwa [← old i hit]
  have light (i) (hi : i∈active) : (R i).card ≤ 3 := by
    by_cases h : 3 ≤ (R i).card
    · rw [old i h]; exact lim i
    omega
  have spare : 3*(∑i∈active,((R i).card-1)) ≤ n := by
    have eq : R = row A (s∪t) v := funext all
    rw [eq]
    exact (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ active))).trans excess
  obtain ⟨h,apart⟩ := pack_three R active (fun i h => (mem_filter.mp h).2) spare light
    ((Nat.mul_le_mul_left 9 (card_le_card sub)).trans triples)
  exact ⟨v,h,apart⟩
end ToroidalExtra


open Finset OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1.Bridge
theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1.H2 := by
  classical
  intro n inst hn S size paired c few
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
  obtain ⟨v,h₀,apart₀⟩ := ToroidalExtra.place_three hn A total cols few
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
