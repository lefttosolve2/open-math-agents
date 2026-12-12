import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! A second-moment bound using only columns outside the two-mark class.
Insert the remaining columns while controlling the number of empty rows.
Place the larger rows first and use the pair exchange argument to finish.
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

namespace ToroidalDominantSat

open Finset ToroidalSmallColumns

variable {K I : Type*} [Fintype K] [AddCommGroup K] [DecidableEq K] [DecidableEq I]

private def mark (A : Finset K) (x : K) : ℕ := if x ∈ A then 1 else 0

private theorem mark_sum (A : Finset K) : (∑ y : K, mark A y) = A.card := by
  simp [mark]

/-- Some shift puts at most the average total row weight under the column. -/
private theorem choose_shift (f : K → ℕ) (A : Finset K) :
    ∃ z : K, Fintype.card K * (∑ y : K, f y * mark A (y-z)) ≤
      (∑ y : K, f y) * A.card := by
  classical
  let cost (z : K) := ∑ y : K, f y * mark A (y-z)
  have visit (y : K) : (∑ z : K, mark A (y-z)) = A.card :=
    ((Equiv.subLeft y).sum_comp (mark A)).trans (mark_sum A)
  have total : (∑ z : K, cost z) = (∑ y : K, f y) * A.card := by
    dsimp only [cost]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, visit]
    exact (Finset.sum_mul ..).symm
  obtain ⟨z, _, hmin⟩ := univ.exists_min_image cost (univ_nonempty (α := K))
  refine ⟨z, ?_⟩
  calc
    _ = ∑ _ : K, cost z := by simp [cost]
    _ ≤ ∑ w : K, cost w := Finset.sum_le_sum fun w hw => hmin _ hw
    _ = _ := total

/-- For any specified set of columns, one vertical shift per column bounds the
second moment of their row counts in terms of their total number of marks. -/
theorem choose_precise (R : I → Finset K) (s : Finset I) :
    ∃ v : I → K, Fintype.card K * (∑ y : K, (row R s v y).card ^ 2) + (∑ i ∈ s, (R i).card^2) ≤
      Fintype.card K * (∑ i ∈ s, (R i).card) + (∑ i ∈ s, (R i).card) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 0, by simp [row]⟩
  | @insert i s fresh ih =>
    obtain ⟨v, previous⟩ := ih
    let l (y : K) := (row R s v y).card
    let m := ∑ j ∈ s, (R j).card
    let a := (R i).card
    let n := Fintype.card K
    have mass : (∑ y : K, l y) = m := row_sum R s v
    obtain ⟨z, hz⟩ := choose_shift l (R i)
    rw [mass] at hz
    let w := Function.update v i z
    have hrow (y : K) : (row R (insert i s) w y).card = l y + mark (R i) (y-z) := by
      have old : s.filter (fun j => y-w j ∈ R j) = row R s v y := by
        apply filter_congr
        intro j hj
        have ne : j ≠ i := fun e => fresh (e ▸ hj)
        simp [w, Function.update_of_ne ne]
      have prior : i ∉ row R s v y := fun h => fresh (mem_filter.mp h).1
      change ((insert i s).filter (fun j => y-w j ∈ R j)).card = _
      rw [filter_insert, old]
      by_cases hit : y-z ∈ R i <;> simp [w, l, mark, hit, prior, Nat.add_comm]
    let c := ∑ y : K, l y * mark (R i) (y-z)
    have moved : (∑ y : K, mark (R i) (y-z)) = (R i).card :=
      ((Equiv.subRight z).sum_comp (mark (R i))).trans (mark_sum (R i))
    have squares : (∑ y : K, (row R (insert i s) w y).card ^ 2) =
        (∑ y : K, l y ^ 2) + 2*c + a := by
      calc
        _ = ∑ y : K, (l y ^ 2 + 2*(l y * mark (R i) (y-z)) + mark (R i) (y-z)) := by
          apply sum_congr rfl
          intro y _
          rw [hrow]
          by_cases hit : y-z ∈ R i <;> simp [mark, hit] <;> ring
        _ = _ := by
          rw [sum_add_distrib, sum_add_distrib, ← Finset.mul_sum, moved]
    refine ⟨w, ?_⟩
    simp only [squares, sum_insert fresh]
    change n * (∑ y : K, l y ^ 2) + (∑ j ∈ s, (R j).card^2) ≤ n*m + m^2 at previous
    change n*c ≤ m*a at hz
    change n * ((∑ y : K, l y ^ 2) + 2*c + a) + (a^2 + ∑ j ∈ s, (R j).card^2) ≤ n*(a+m) + (a+m)^2
    nlinarith only [previous, hz]
end ToroidalDominantSat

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
    (v₀ : Fin n → Fin n)
    (init : 6 * (∑ y, ((row R s v₀ y).card - 1)) + n ≤ 3 * (∑ i∈s, (R i).card)) :
    ∃ v : Fin n → Fin n, 3 * (∑ y, ((row R (s∪t) v y).card - 1)) ≤ n ∧
      (∀ y, 3 ≤ (row R (s∪t) v y).card → row R (s∪t) v y = row R s v₀ y) := by
  classical
  let load (u : Finset (Fin n)) := ∑ i∈s∪u, (R i).card
  let extra (u : Finset (Fin n)) (v : Fin n → Fin n) :=
    ∑ y, ((row R (s∪u) v y).card - 1)
  have run : ∀ u ⊆ t, ∃ v : Fin n → Fin n,
      (6 * extra u v + n ≤ 3 * load u) ∧
      (∀ y, 3 ≤ (row R (s∪u) v y).card → row R (s∪u) v y = row R s v₀ y) := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨v₀,by simpa only [extra, load, union_empty] using init,by simp⟩
    | @insert i u fresh ih =>
      intro incl
      have inc := insert_subset_iff.mp incl
      have hout : i∉s∪u := by
        simp only [mem_union,not_or]
        exact ⟨fun h => disjoint_left.mp dis h inc.1,fresh⟩
      obtain ⟨v,inv,keep⟩ := ih inc.2
      let l := fun y => (row R (s∪u) v y).card
      have balance : (∑ y, l y) = load u := row_sum R _ v
      have key : s∪insert i u = insert i (s∪u) := by ext; simp
      have grow : load (insert i u) = load u+2 := by
        dsimp only [load]
        rw [key, sum_insert hout, two i inc.1, Nat.add_comm]
      have cap : load (insert i u) ≤ n :=
        (sum_le_sum_of_subset_of_nonneg (union_subset_union_right incl) (by intros; omega)).trans mass
      obtain ⟨z,q,qsize,_,ok⟩ := choose_pair l (R i) (two i inc.1) (by omega)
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
      refine ⟨w,by omega,?_⟩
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
  obtain ⟨v,inv,keep⟩ := run t (by rfl)
  refine ⟨v,?_,keep⟩
  change 3*extra t v ≤ n
  change load t ≤ n at mass
  omega

end ToroidalExtra

namespace ToroidalExtra
open Finset

/-- First place the rows of size at least three. The excess bound then gives
enough space to attach the pairs. -/
theorem pack {n : ℕ} [NeZero n] (R : Fin n → Finset (Fin n)) (s : Finset (Fin n))
    (large : ∀ i∈s, 2 ≤ (R i).card)
    (excess : 3*(∑ i∈s, ((R i).card-1)) ≤ n)
    (energy : 3*(∑ i∈s, if 3 ≤ (R i).card then (R i).card*((R i).card-1) else 0) ≤ 2*n) :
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
    let E (j : Fin n) := if 3 ≤ (R j).card then (R j).card*((R j).card-1) else 0
    change 3 * (∑ j∈s, E j) ≤ 2*n at energy
    have bound : 2 * (∑ j∈u.erase i, (R i).card*(R j).card) ≤
        3 * (∑ j∈u.erase i, E j) := by
      rw [Finset.mul_sum,Finset.mul_sum]
      apply sum_le_sum
      intro j hj
      have mem := (mem_erase.mp hj).2
      have hj3 := big j (incl mem)
      have le := least j mem
      have h : 2*(R i).card ≤ 3*((R j).card-1) := by omega
      dsimp only [E]
      rw [if_pos hj3]
      calc
        _ = 2*(R i).card*(R j).card := (Nat.mul_assoc _ _ _).symm
        _ ≤ 3*((R j).card-1)*(R j).card := Nat.mul_le_mul_right _ h
        _ = _ := by rw [Nat.mul_assoc, Nat.mul_comm ((R j).card-1) (R j).card]
    have smaller : (∑ j∈u.erase i, E j) + E i ≤ ∑ j∈s, E j := by
      rw [u.sum_erase_add E _hi]
      exact sum_le_sum_of_subset (incl.trans sub)
    have pos : 0 < E i := by
      have hi3 := big i (incl _hi)
      dsimp only [E]
      rw [if_pos hi3]
      exact Nat.mul_pos (by omega) (by omega)
    rw [Fintype.card_fin]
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

theorem place {n : ℕ} [NeZero n] (A : Fin n → Finset (Fin n))
    (mass : (∑ i,(A i).card)=n)
    (D : Finset (Fin n)) (small : ∀ i∉D, (A i).card = 2)
    (bound : 3*(∑ i∈D,(A i).card)^2 + n^2 ≤
      3*n*(∑ i∈D,(A i).card) + 3*(∑ i∈D,(A i).card^2)) :
    ∃ v h : Fin n → Fin n, ∀ i∈univ.filter (fun y => 2 ≤ (row A univ v y).card),
      ∀ j∈univ.filter (fun y => 2 ≤ (row A univ v y).card), i≠j →
      Disjoint ((row A univ v i).map (Equiv.addRight (h i)).toEmbedding)
        ((row A univ v j).map (Equiv.addRight (h j)).toEmbedding) := by
  classical
  obtain ⟨v₀,choose⟩ := ToroidalDominantSat.choose_precise A D
  let t (y : Fin n) := (row A D v₀ y).card
  let M := ∑ i∈D, (A i).card
  let Q := ∑ i∈D, (A i).card ^ 2
  let C := ∑ y, t y*(t y-1)
  have mt : (∑ y, t y) = M := row_sum A D v₀
  have Csum : (∑ y, t y^2) = C+M := by
    rw [← mt, ← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    cases e : t y <;> simp [Nat.mul_add, pow_two,Nat.mul_succ]
  have h : n*(C+M)+Q ≤ n*M+M^2 := by
    simpa only [Fintype.card_fin,← Csum,t,M,Q] using choose
  change 3*M^2 + n^2 ≤ 3*n*M + 3*Q at bound
  have limit : M ≤ n := (sum_le_sum_of_subset (subset_univ D)).trans mass.le
  have upper : 3*C + n ≤ 3*M := by
    apply Nat.le_of_mul_le_mul_left _ (NeZero.pos n)
    nlinarith only [h,bound]
  have energy : 3*C ≤ 2*n := by omega
  have init : 6 * (∑ y, (t y-1)) + n ≤ 3*M := by
    have x : 2*(∑ y, (t y-1)) ≤ C := by
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro y _
      by_cases low : t y < 2
      · rw [show t y-1=0 by omega]; simp
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  have total : (∑ i∈D ∪ Dᶜ,(A i).card) ≤ n := by simpa using mass.le
  obtain ⟨v,extra,unchanged⟩ := extend (R:=A) D Dᶜ disjoint_compl_right
    (fun i hi => small i (mem_compl.mp hi)) total v₀ init
  rw [union_compl] at extra unchanged
  let T := row A univ v
  let s := univ.filter (fun i => 2 ≤ (T i).card)
  have e : 3*(∑ i∈s, ((T i).card-1)) ≤ n :=
    (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ s))).trans extra
  have points : (∑ i∈s, if 3 ≤ (T i).card then (T i).card*((T i).card-1) else 0) ≤ C := by
    apply le_trans _ (sum_le_sum_of_subset (f := fun y => t y*(t y-1)) (subset_univ s))
    apply sum_le_sum
    intro y _
    split
    · rename_i big
      exact le_of_eq (by unfold T t; rw [unchanged y big])
    · exact Nat.zero_le _
  obtain ⟨h,done⟩ := pack T s (fun i hi => (mem_filter.mp hi).2) e ((Nat.mul_le_mul_left 3 points).trans energy)
  exact ⟨v,h,done⟩
end ToroidalExtra


open Finset OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1.Bridge
theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro n inst S size c D condition
  let column := fun (T : Finset (Fin n × Fin n)) (i : Fin n) =>
    univ.filter (fun a => (a,i)∈T)
  let row := fun (B : Fin n → Finset (Fin n)) (s : Finset (Fin n)) (u : Fin n → Fin n) (y : Fin n) =>
    s.filter (fun i => y-u i∈B i)
  let shift := fun (B : Finset (Fin n)) (z : Fin n) => B.map (Equiv.addRight z).toEmbedding
  let A := column S
  have total : (∑ i, (A i).card)=n := (column_sum S).trans size
  have two (i : Fin n) (hi : i∉D) : (A i).card=2 := by
    by_contra ne
    exact hi (mem_filter.mpr ⟨mem_univ _,ne⟩)
  obtain ⟨v,h₀,apart₀⟩ := ToroidalExtra.place A total D two condition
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
