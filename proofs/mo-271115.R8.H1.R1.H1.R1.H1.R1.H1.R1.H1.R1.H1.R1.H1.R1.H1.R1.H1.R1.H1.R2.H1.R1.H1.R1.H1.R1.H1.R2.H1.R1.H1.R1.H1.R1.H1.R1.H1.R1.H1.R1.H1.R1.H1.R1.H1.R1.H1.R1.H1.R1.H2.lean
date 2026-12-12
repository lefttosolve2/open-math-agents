import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-! Cost bounds for boards with up to two fifths of their marks in
five-mark columns. Spread the fives over three stages. In the gaps
between stages, insert smaller columns in increasing order of size.
When the fives run out, the placement meets one of two bounds for the
remaining columns. The same pair-packing argument works in both cases.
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

namespace ToroidalCost
open Finset ToroidalSmallColumns

/-- The increase in ordered pairs is twice the total old load on the rows
hit by the new column. A shift of at most average cost gives an integer bound. -/
theorem step {n : ℕ} [NeZero n] (A : Fin n → Finset (Fin n)) (s : Finset (Fin n))
    (i : Fin n) (fresh : i ∉ s) (v : Fin n → Fin n) :
    ∃ w : Fin n → Fin n,
      (∑ y, (row A (insert i s) w y).card*((row A (insert i s) w y).card-1)) ≤
      (∑ y, (row A s v y).card*((row A s v y).card-1)) +
        2*((A i).card*(∑ j∈s, (A j).card)/n) := by
  classical
  let l (y : Fin n) := (row A s v y).card
  have mass : (∑ y, l y) = ∑ j∈s, (A j).card := row_sum A s v
  obtain ⟨z,hz⟩ := ToroidalDominantSat.choose_shift l (A i)
  let cost := ∑ y : Fin n, l y * ToroidalDominantSat.mark (A i) (y-z)
  have bound : cost ≤ (A i).card*(∑ j∈s, (A j).card)/n := by
    apply (Nat.le_div_iff_mul_le (NeZero.pos n)).mpr
    rw [Nat.mul_comm cost n, Nat.mul_comm (A i).card]
    rw [Fintype.card_fin, mass] at hz
    exact hz
  let w := Function.update v i z
  refine ⟨w, ?_⟩
  calc
    _ = (∑ y, l y*(l y-1)) + 2*cost := by
      dsimp only [cost]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply sum_congr rfl
      intro y _
      have old : s.filter (fun j => y-w j ∈ A j) = row A s v y := by
        apply filter_congr
        intro j hj
        have ne : j ≠ i := fun e => fresh (e ▸ hj)
        simp [w, Function.update_of_ne ne]
      have prior : i ∉ row A s v y := fun h => fresh (mem_filter.mp h).1
      have changeRow : (row A (insert i s) w y).card =
          l y + ToroidalDominantSat.mark (A i) (y-z) := by
        change ((insert i s).filter (fun j => y-w j ∈ A j)).card = _
        rw [filter_insert, old]
        by_cases hit : y-z ∈ A i <;>
          simp [w, l, ToroidalDominantSat.mark, hit, prior, Nat.add_comm]
      rw [changeRow]
      by_cases hit : y-z ∈ A i
      · simp only [ToroidalDominantSat.mark, if_pos hit, Nat.mul_one]
        cases l y with
        | zero => rfl
        | succ r =>
          rw [Nat.add_sub_cancel, Nat.succ_sub_one]
          ring
      · simp [ToroidalDominantSat.mark, hit]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left 2 bound) _

end ToroidalCost

namespace ToroidalCost
open Finset

private theorem tail_count (m u : ℕ) :
    (∑ j ∈ range m, if u ≤ j then (1 : ℕ) else 0) = m-u := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    split <;> omega

/-- Each triple costs at most two units. The first can occur only at
mass n/3 or above, the second only at mass 2n/3 or above. A pair can
cost one unit only when the remaining pairs occupy at most n/2 marks. -/
theorem cheap (n k b : ℕ) (size : 3*k+2*b=n) (pos : 0 < n) :
    3*((∑ j∈range k, 3*(3*j)/n)+(∑ j∈range b, 2*(3*k+2*j)/n)) ≤ n := by
  let u := (n+8)/9
  let v := (2*n+8)/9
  let w := b-n/4
  have triples : (∑ j∈range k, 3*(3*j)/n) ≤ (k-u)+(k-v) := by
    rw [← tail_count k u, ← tail_count k v, ← sum_add_distrib]
    apply sum_le_sum
    intro j hj
    have lt := mem_range.mp hj
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    dsimp only [u,v]
    split <;> split <;> norm_num <;> omega
  have pairs : (∑ j∈range b, 2*(3*k+2*j)/n) ≤ b-w := by
    rw [← tail_count b w]
    apply sum_le_sum
    intro j hj
    have lt := mem_range.mp hj
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    dsimp only [w]
    split <;> norm_num <;> omega
  have total : 3*((k-u)+(k-v)+(b-w)) ≤ n := by
    dsimp only [u,v,w]
    omega
  exact (Nat.mul_le_mul_left 3 (Nat.add_le_add triples pairs)).trans total

end ToroidalCost

namespace ToroidalCost
open Finset ToroidalSmallColumns

private theorem groupMass {n : ℕ} (A : Fin n → Finset (Fin n)) (s : Finset (Fin n))
    (d : ℕ) (fixed : ∀ i∈s, (A i).card=d) :
    (∑ i∈s, (A i).card) = d*s.card := by
  rw [Nat.mul_comm]
  exact sum_const_nat fixed

/-- In a group of columns of equal size, the mass before the next insertion
depends only on the number of columns already inserted. -/
private theorem groupSteps {n : ℕ} [NeZero n] (A : Fin n → Finset (Fin n))
    (s t : Finset (Fin n)) (d : ℕ) (v : Fin n → Fin n)
    (dis : Disjoint s t) (fixed : ∀ i∈t, (A i).card=d) :
    ∃ w : Fin n → Fin n,
      (∑ y, (row A (s∪t) w y).card*((row A (s∪t) w y).card-1)) ≤
      (∑ y, (row A s v y).card*((row A s v y).card-1)) +
        2*(∑ j∈range t.card, d*((∑ i∈s, (A i).card)+d*j)/n) := by
  classical
  revert dis fixed
  induction t using Finset.induction_on with
  | empty =>
    intro _ _
    exact ⟨v,by simp⟩
  | @insert i t fresh ih =>
    intro dis fixed
    have no : i∉s := fun hi => disjoint_left.mp dis hi (mem_insert_self _ _)
    have sub : Disjoint s t :=
      disjoint_left.mpr (fun _ hs ht => disjoint_left.mp dis hs (mem_insert_of_mem ht))
    have equal : ∀ j∈t, (A j).card=d := fun j hj => fixed j (mem_insert_of_mem hj)
    have out : i∉s∪t := by simp [no,fresh]
    obtain ⟨w,hw⟩ := ih sub equal
    obtain ⟨z,hz⟩ := step A (s∪t) i out w
    rw [fixed i (mem_insert_self _ _), sum_union sub, groupMass A t d equal] at hz
    have key : s∪insert i t = insert i (s∪t) := by ext; simp
    refine ⟨z,?_⟩
    rw [key, card_insert_of_notMem fresh, sum_range_succ]
    omega

end ToroidalCost

namespace ToroidalCost
open Finset ToroidalSmallColumns

variable {n : ℕ} [NeZero n]

def load (A : Fin n → Finset (Fin n)) (s : Finset (Fin n)) (v : Fin n → Fin n) : Fin n → ℕ :=
  fun y => (row A s v y).card
def E (l : Fin n → ℕ) := ∑ y, (l y-1)
def H (l : Fin n → ℕ) := ∑ y, l y*(l y-1)
def L (l : Fin n → ℕ) := ∑ y, if 3 ≤ l y then l y*(l y-1) else 0
def S (l : Fin n → ℕ) := ∑ y, if 2 ≤ l y then (1:ℕ) else 0
end ToroidalCost

namespace ToroidalCost
open Finset

private def F3 (n m : ℕ) := (3*m-n) + (3*m-2*n)
private def F4 (n m : ℕ) := (4*m-n) + (4*m-2*n) + (4*m-3*n)

/-- Every threshold already reached contributes nine units when adding a triple. -/
private theorem costTriple (n m : ℕ) (fit : m < n) :
    9*(3*m/n) + F3 n m ≤ F3 n (m+3) := by
  have pos : 0 < n := by omega
  unfold F3
  have hi : 3*m/n < 3 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  by_cases later : 2*n ≤ 3*m
  · omega
  have mid : 3*m/n < 2 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  by_cases early : n ≤ 3*m
  · omega
  have lo : 3*m/n < 1 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  omega

/-- When a pair has positive cost, two thresholds have already been reached. -/
private theorem costPair (n m : ℕ) (fit : m < n) :
    16*(2*m/n) + F4 n m ≤ F4 n (m+2) := by
  have pos : 0 < n := by omega
  unfold F4
  have hi : 2*m/n < 2 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  by_cases early : n ≤ 2*m
  · omega
  have lo : 2*m/n < 1 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  omega

private theorem costFour (n m : ℕ) (fit : m < n) :
    16*(4*m/n) + F4 n m ≤ F4 n (m+4) := by
  have pos : 0 < n := by omega
  unfold F4
  have hi : 4*m/n < 4 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  by_cases last : 3*n ≤ 4*m
  · omega
  have mid : 4*m/n < 3 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  by_cases later : 2*n ≤ 4*m
  · omega
  have low : 4*m/n < 2 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  by_cases early : n ≤ 4*m
  · omega
  have lo : 4*m/n < 1 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  omega

private theorem costSeries (n m d c : ℕ) (F : ℕ → ℕ)
    (rule : ∀ x, x < n → c*(d*x/n) + F x ≤ F (x+d)) (positive : 0 < d)
    (k : ℕ) (fit : m+d*k ≤ n) :
    c*(∑ j∈range k, d*(m+d*j)/n) + F m ≤ F (m+d*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc] at fit
    have first := ih (by omega)
    have last := rule (m+d*k) (by omega)
    rw [sum_range_succ, Nat.mul_add c, Nat.mul_succ, ← Nat.add_assoc]
    omega

end ToroidalCost

namespace ToroidalCost
open Finset

/-- Count the cost after any initial placement whose energy fits the
three-mark bound. The last r four-mark columns remain in reserve. -/
theorem saveAny (n m k b q r h : ℕ) (start : 9*h ≤ 2*F3 n m)
    (size : m+3*k+2*b+4*q=n) (le : r ≤ q) (few : r ≤ n/16) :
    4*(h+2*((∑ j∈range k,3*(m+3*j)/n)+(∑ j∈range b,2*(m+3*k+2*j)/n)+
      (∑ j∈range (q-r),4*(m+3*k+2*b+4*j)/n)+3*r)) ≤ 3*n := by
  have first := costSeries n m 3 9 (F3 n) (costTriple n) (by decide) k (by omega)
  have switch : 16*F3 n (m+3*k) ≤ 9*F4 n (m+3*k) := by
    unfold F3 F4
    omega
  have middle := costSeries n (m+3*k) 2 16 (F4 n) (costPair n) (by decide) b (by omega)
  have last := costSeries n (m+3*k+2*b) 4 16 (F4 n) (costFour n) (by decide) (q-r) (by omega)
  have endCost : F4 n (m+3*k+2*b+4*(q-r)) + 48*r ≤ 6*n := by
    unfold F4
    omega
  omega

private def F2 (n m : ℕ) := 2*m-n

private theorem costPair2 (n m : ℕ) (fit : m < n) :
    4*(2*m/n) + F2 n m ≤ F2 n (m+2) := by
  have pos : 0 < n := by omega
  unfold F2
  have hi : 2*m/n < 2 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  by_cases late : n ≤ 2*m
  · omega
  have lo : 2*m/n < 1 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  omega

/-- The same initial placement followed only by triples and pairs. -/
theorem cheapAny (n m k b h : ℕ) (start : 9*h ≤ 2*F3 n m) (size : m+3*k+2*b=n) :
    3*(h+2*((∑ j∈range k,3*(m+3*j)/n)+(∑ j∈range b,2*(m+3*k+2*j)/n))) ≤ 2*n := by
  have first := costSeries n m 3 9 (F3 n) (costTriple n) (by decide) k (by omega)
  have switch : 4*F3 n (m+3*k) ≤ 3*n + 9*F2 n (m+3*k) := by
    unfold F3 F2
    omega
  have last := costSeries n (m+3*k) 2 4 (F2 n) (costPair2 n) (by decide) b size.le
  have endCost : F2 n (m+3*k+2*b) = n := by
    unfold F2
    omega
  omega

end ToroidalCost

namespace ToroidalCost
open Finset ToroidalSmallColumns
variable {n : ℕ} [NeZero n]

private theorem oneRowFacts (a : ℕ) :
    2*(a-1) ≤ a*(a-1) ∧
    (if 3 ≤ a then a*(a-1) else 0) ≤ a*(a-1) ∧
    4*(a-1) ≤ 2*(if 2 ≤ a then (1:ℕ) else 0)+a*(a-1) ∧
    (if 3 ≤ a then a*(a-1) else 0)+6*(a-1) ≤ 3*(a*(a-1)) ∧
    6*(if 2 ≤ a then (1:ℕ) else 0)+2*(if 3 ≤ a then a*(a-1) else 0) ≤ 3*(a*(a-1)) := by
  by_cases big : 4 ≤ a
  · have bound := Nat.mul_le_mul_right (a-1) big
    rw [if_pos (show 3 ≤ a by omega), if_pos (show 2 ≤ a by omega)]
    omega
  · have low : a ≤ 3 := by omega
    interval_cases a <;> decide

theorem facts (l : Fin n → ℕ) :
    2*E l ≤ H l ∧ L l ≤ H l ∧ 4*E l ≤ 2*S l+H l ∧
    L l+6*E l ≤ 3*H l ∧ 6*S l+2*L l ≤ 3*H l := by
  simp only [E, H, L, S, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact ⟨sum_le_sum (fun y _ => (oneRowFacts (l y)).1),
    sum_le_sum (fun y _ => (oneRowFacts (l y)).2.1),
    sum_le_sum (fun y _ => (oneRowFacts (l y)).2.2.1),
    sum_le_sum (fun y _ => (oneRowFacts (l y)).2.2.2.1),
    sum_le_sum (fun y _ => (oneRowFacts (l y)).2.2.2.2)⟩

theorem beforePrice (l : Fin n → ℕ) (r : ℕ) (large : 84 ≤ n)
    (cap : H l+6*r ≤ 2*(3*n/8)) (switch : E l+2*r=n/3) :
    n ≤ 4*S l+8 ∧ L l+12*r ≤ 2*(n/3) := by
  obtain ⟨e,_,s,t,_⟩ := facts l
  omega

theorem beforeAvoid (l : Fin n → ℕ) (r : ℕ) (large : 84 ≤ n)
    (cap : H l+6*r ≤ 2*(3*n/8)) (switch : 2*(n/3) ≤ L l+5) :
    4*(S l+4*r) < n ∧ E l+4*r ≤ n/3 := by
  obtain ⟨_,h,_,e,s⟩ := facts l
  omega

end ToroidalCost

namespace ToroidalCost
open Finset ToroidalSmallColumns

/-- For the cost estimate, split each reserved column into two pairs. -/
private theorem virtualPairsAny (n m k b q h : ℕ) (start : 9*h ≤ 2*F3 n m)
    (size : m+3*k+2*b+4*q=n) (few : q ≤ n/16) (pos : 0 < n) :
    3*(h+2*((∑ j∈range k, 3*(m+3*j)/n)+(∑ j∈range b, 2*(m+3*k+2*j)/n)+2*q)) ≤ 2*n := by
  have extra (a : ℕ) : (∑ j∈range b, 2*(m+3*k+2*j)/n) + a ≤
      ∑ j∈range (b+a), 2*(m+3*k+2*j)/n := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [Nat.add_succ b a, sum_range_succ]
      have one : 1 ≤ 2*(m+3*k+2*(b+a))/n := (Nat.le_div_iff_mul_le pos).mpr (by omega)
      omega
  have full := cheapAny n m k (b+2*q) h start (by omega)
  have more := extra (2*q)
  omega

private theorem prefixLimitsAny (n m k b q r h cost : ℕ) (large : 84 ≤ n)
    (start : 9*h ≤ 2*F3 n m) (size : m+3*k+2*b+4*q=n) (count : r = min q (n/16))
    (paid : cost ≤ h+2*((∑ j∈range k, 3*(m+3*j)/n)+(∑ j∈range b, 2*(m+3*k+2*j)/n)+
      (∑ j∈range (q-r), 4*(m+3*k+2*b+4*j)/n))) :
    cost+6*r ≤ 3*n/4 ∧ 3*(cost+4*r) ≤ 2*n := by
  have le : r ≤ q := by rw [count]; exact min_le_left _ _
  have few : r ≤ n/16 := by rw [count]; exact min_le_right _ _
  have bound := saveAny n m k b q r h start size le few
  have first : cost+6*r ≤ 3*n/4 := by omega
  refine ⟨first,?_⟩
  by_cases small : q ≤ n/16
  · rw [min_eq_left small] at count
    have empty : q-r = 0 := by omega
    rw [empty, sum_range_zero, Nat.add_zero] at paid
    have cheapBound := virtualPairsAny n m k b q h start size small (by omega)
    omega
  · rw [min_eq_right (by omega : n/16 ≤ q)] at count
    omega

theorem startAny {n : ℕ} [NeZero n] (large : 84 ≤ n) (A : Fin n → Finset (Fin n))
    (size : (∑ i, (A i).card)=n) (D : Finset (Fin n))
    (tiny : ∀ i∉D, (A i).card=0 ∨ (A i).card=2 ∨ (A i).card=3 ∨ (A i).card=4)
    (v₀ : Fin n → Fin n) (initial : 9*H (load A D v₀) ≤ 2*F3 n (∑ i∈D, (A i).card)) :
    ∃ (s t : Finset (Fin n)) (v : Fin n → Fin n), Disjoint s t ∧ s ∪ t = univ ∧
      (∀ i∈t, (A i).card=4) ∧ H (load A s v)+6*t.card ≤ 3*n/4 ∧
      3*(H (load A s v)+4*t.card) ≤ 2*n := by
  classical
  let T := (Dᶜ).filter (fun i => (A i).card=3)
  let P := (Dᶜ).filter (fun i => (A i).card=2)
  let Z := (Dᶜ).filter (fun i => (A i).card=0)
  let U := ((D∪T)∪P)∪Z
  let Q := Uᶜ
  have triple : ∀ i∈T, (A i).card=3 := fun _ hi => (mem_filter.mp hi).2
  have pair : ∀ i∈P, (A i).card=2 := fun _ hi => (mem_filter.mp hi).2
  have zero : ∀ i∈Z, (A i).card=0 := fun _ hi => (mem_filter.mp hi).2
  have four : ∀ i∈Q, (A i).card=4 := by
    intro i hi
    have out : i∉U := mem_compl.mp hi
    have off : i∉D :=
      fun h => out (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
    have free : i∈Dᶜ := mem_compl.mpr off
    rcases tiny i off with h|h|h|h
    · exact False.elim (out (mem_union_right _ (mem_filter.mpr ⟨free,h⟩)))
    · exact False.elim (out (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨free,h⟩))))
    · exact False.elim (out (mem_union_left _ (mem_union_left _
        (mem_union_right _ (mem_filter.mpr ⟨free,h⟩)))))
    · exact h
  have dt : Disjoint D T :=
    disjoint_left.mpr fun _ hd ht => mem_compl.mp (mem_filter.mp ht).1 hd
  have dp : Disjoint (D∪T) P := by
    apply disjoint_left.mpr
    intro i hi hj
    rcases mem_union.mp hi with hd|ht
    · exact mem_compl.mp (mem_filter.mp hj).1 hd
    · have a := triple i ht
      have b := pair i hj
      omega
  have dz : Disjoint ((D∪T)∪P) Z := by
    apply disjoint_left.mpr
    intro i hi hj
    have hz := zero i hj
    rcases mem_union.mp hi with h|hp
    · rcases mem_union.mp h with hd|ht
      · exact mem_compl.mp (mem_filter.mp hj).1 hd
      · have := triple i ht
        omega
    · have := pair i hp
      omega
  have dq : Disjoint U Q := disjoint_compl_right
  have cover : U∪Q=univ := by dsimp only [Q]; rw [union_compl]
  have massDT : (∑ i∈D∪T, (A i).card) = (∑ i∈D, (A i).card)+3*T.card := by
    rw [sum_union dt, groupMass A T 3 triple]
  have massU : (∑ i∈U, (A i).card) = (∑ i∈D, (A i).card)+3*T.card+2*P.card := by
    dsimp only [U]
    rw [sum_union dz, sum_union dp, massDT, groupMass A P 2 pair,
      groupMass A Z 0 zero, Nat.zero_mul, Nat.add_zero]
  rw [← cover, sum_union dq, massU, groupMass A Q 4 four] at size
  obtain ⟨t,sub,tc⟩ := exists_subset_card_eq (min_le_left Q.card (n/16))
  let F := Q \ t
  have fc : F.card=Q.card-t.card := card_sdiff_of_subset sub
  have df : Disjoint U F :=
    disjoint_left.mpr fun _ hu hf => disjoint_left.mp dq hu (mem_sdiff.mp hf).1
  have split : Disjoint (U∪F) t := by
    apply disjoint_left.mpr
    intro i hi ht
    rcases mem_union.mp hi with hu|hf
    · exact disjoint_left.mp dq hu (sub ht)
    · exact (mem_sdiff.mp hf).2 ht
  have join : F∪t=Q := by
    ext i
    simp only [F, mem_union, mem_sdiff]
    constructor
    · rintro (⟨h,_⟩|h)
      · exact h
      · exact sub h
    · intro h
      by_cases hit : i∈t
      · exact Or.inr hit
      · exact Or.inl ⟨h,hit⟩
  have allCols : (U∪F)∪t=univ := by rw [union_assoc,join,cover]
  obtain ⟨v₁,h₁⟩ := groupSteps A D T 3 v₀ dt triple
  obtain ⟨w,hw⟩ := groupSteps A (D∪T) P 2 v₁ dp pair
  rw [massDT] at hw
  obtain ⟨z,hz⟩ := groupSteps A ((D∪T)∪P) Z 0 w dz zero
  simp only [Nat.zero_mul, Nat.zero_div, sum_const_zero, Nat.add_zero] at hz
  obtain ⟨v,hv⟩ := groupSteps A U F 4 z df (fun i hi => four i (mem_sdiff.mp hi).1)
  rw [massU,fc] at hv
  refine ⟨U∪F,t,v,split,allCols,(fun i hi => four i (sub hi)),?_⟩
  apply prefixLimitsAny n (∑ i∈D, (A i).card) T.card P.card Q.card t.card
    (H (load A D v₀)) _ large initial size tc
  unfold H load
  dsimp only [U] at hv ⊢
  omega

end ToroidalCost

namespace ToroidalCost
open Finset ToroidalSmallColumns
variable {n : ℕ} [NeZero n]

/-- Shift a four-mark column against an arbitrary nonnegative price on rows. -/
private theorem shiftFour (A : Fin n → Finset (Fin n)) (s : Finset (Fin n))
    (i : Fin n) (fresh : i ∉ s) (four : (A i).card = 4) (v : Fin n → Fin n)
    (p : Fin n → ℕ) (b : ℕ) (room : (∑ y, p y)*4 < n*(b+1)) :
    ∃ w : Fin n → Fin n, ∃ d : Fin n → ℕ,
      (∀ y, d y = 0 ∨ d y = 1) ∧ (∑ y, d y) = 4 ∧
      (∀ y, load A (insert i s) w y = load A s v y + d y) ∧
      (∑ y, p y * d y) ≤ b := by
  classical
  obtain ⟨z,hz⟩ := ToroidalDominantSat.choose_shift p (A i)
  rw [Fintype.card_fin, four] at hz
  let d (y : Fin n) := ToroidalDominantSat.mark (A i) (y-z)
  let w := Function.update v i z
  refine ⟨w,d,?_,?_,?_,?_⟩
  · intro y
    by_cases hit : y-z ∈ A i <;> simp [d,ToroidalDominantSat.mark,hit]
  · exact ((Equiv.subRight z).sum_comp (ToroidalDominantSat.mark (A i))).trans
      ((ToroidalDominantSat.mark_sum (A i)).trans four)
  · intro y
    have old : s.filter (fun j => y-w j ∈ A j) = row A s v y := by
      apply filter_congr
      intro j hj
      have ne : j ≠ i := fun e => fresh (e ▸ hj)
      simp [w, Function.update_of_ne ne]
    have prior : i ∉ row A s v y := fun h => fresh (mem_filter.mp h).1
    change ((insert i s).filter (fun j => y-w j ∈ A j)).card =
      (row A s v y).card + d y
    rw [filter_insert, old]
    by_cases hit : y-z ∈ A i <;>
      simp [w,d,ToroidalDominantSat.mark,hit,prior,Nat.add_comm]
  · by_contra! bad
    exact (not_lt_of_ge (Nat.mul_le_mul_left n bad)) (hz.trans_lt room)

private theorem riseOne (r : ℕ) : (r+1)*(r+1-1) = r*(r-1)+2*r := by
  cases r with
  | zero => rfl
  | succ t =>
    rw [Nat.add_sub_cancel, Nat.succ_sub_one]
    ring

private theorem riseE (x z d c : Fin n → ℕ)
    (one : ∀ y, d y = 0 ∨ d y = 1) (add : ∀ y, z y = x y + d y)
    (charge : ∀ y, d y = 1 → 1 ≤ x y → 1 ≤ c y) :
    E z ≤ E x + ∑ y, c y := by
  unfold E
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  rw [add y]
  rcases one y with h|h
  · omega
  · by_cases small : 1 ≤ x y
    · have := charge y h small
      omega
    · omega

/-- A hit on a pair costs six in L. A hit above a pair costs twice its old size. -/
private theorem riseL (x z d c : Fin n → ℕ)
    (one : ∀ y, d y = 0 ∨ d y = 1) (add : ∀ y, z y = x y + d y)
    (charge : ∀ y, d y = 1 → 2 ≤ x y → 1 ≤ c y ∧ x y ≤ 3*c y) :
    L z ≤ L x + 6*(∑ y, c y) := by
  unfold L
  rw [Finset.mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro y _
  rw [add y]
  rcases one y with h|h
  · rw [h, Nat.add_zero]
    exact Nat.le_add_right _ _
  · rw [h]
    by_cases high : 2 ≤ x y
    · obtain ⟨pos,bound⟩ := charge y h high
      rw [if_pos (show 3 ≤ x y+1 by omega)]
      by_cases eq : x y = 2
      · rw [if_neg (show ¬3 ≤ x y by omega),eq]
        change 6 ≤ 0 + 6*c y
        omega
      · rw [if_pos (show 3 ≤ x y by omega), riseOne]
        omega
    · rw [if_neg (show ¬3 ≤ x y+1 by omega), if_neg (show ¬3 ≤ x y by omega)]
      omega

theorem ordinary (A : Fin n → Finset (Fin n)) (s : Finset (Fin n))
    (i : Fin n) (fresh : i ∉ s) (four : (A i).card = 4) (v : Fin n → Fin n)
    (mass : (∑ j∈s, (A j).card)+4 ≤ n) :
    ∃ w : Fin n → Fin n,
      H (load A (insert i s) w) ≤ H (load A s v)+6 ∧
      E (load A (insert i s) w) ≤ E (load A s v)+3 ∧
      L (load A (insert i s) w) ≤ L (load A s v)+6 := by
  classical
  let x := load A s v
  have total : (∑ y, x y) = ∑ j∈s, (A j).card := row_sum A s v
  obtain ⟨w,d,one,_,add,limit⟩ := shiftFour A s i fresh four v x 3 (by omega)
  let z := load A (insert i s) w
  refine ⟨w,?_,?_,?_⟩
  · have eq : H z = H x + 2*(∑ y, x y * d y) := by
      unfold H
      rw [Finset.mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro y _
      change z y*(z y-1) = _
      rw [show z y = x y + d y from add y]
      rcases one y with h|h
      · simp [h]
      · rw [h,Nat.mul_one,riseOne]
    change H z ≤ H x + 6
    omega
  · have inc := riseE x z d (fun y => x y * d y) one add (by
      intro y h low
      simpa only [h,Nat.mul_one] using low)
    exact inc.trans (Nat.add_le_add_left limit _)
  · let c (y : Fin n) := if 2 ≤ x y then d y else 0
    have few : (∑ y, c y) ≤ 1 := by
      have le : 2*(∑ y, c y) ≤ ∑ y, x y * d y := by
        rw [Finset.mul_sum]
        apply sum_le_sum
        intro y _
        dsimp only [c]
        split
        · exact Nat.mul_le_mul_right _ (by assumption)
        · simp
      omega
    have inc := riseL x z d c one add (by
      intro y hit high
      have cell : x y * d y ≤ ∑ j, x j * d j :=
        single_le_sum (f := fun j => x j * d j) (fun _ _ => Nat.zero_le _) (mem_univ y)
      have cap := cell.trans limit
      rw [hit, Nat.mul_one] at cap
      simp [c,high,hit,cap])
    change L z ≤ L x + 6
    omega

theorem priced (A : Fin n → Finset (Fin n)) (s : Finset (Fin n))
    (i : Fin n) (fresh : i ∉ s) (four : (A i).card = 4) (v : Fin n → Fin n)
    (mass : (∑ j∈s, (A j).card)+4 ≤ n) (high : n ≤ 4*S (load A s v)+8) :
    ∃ w : Fin n → Fin n,
      S (load A s v) ≤ S (load A (insert i s) w) ∧
      E (load A (insert i s) w) ≤ E (load A s v)+2 ∧
      L (load A (insert i s) w) ≤ L (load A s v)+12 := by
  classical
  let x := load A s v
  let p (y : Fin n) := x y - (if 2 ≤ x y then 1 else 0)
  have total : (∑ y, p y) + S x = ∑ j∈s, (A j).card := by
    rw [← row_sum A s v]
    unfold S
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    change p y + (if 2 ≤ x y then 1 else 0) = x y
    dsimp only [p]
    split <;> omega
  change n ≤ 4*S x+8 at high
  obtain ⟨w,d,one,_,add,limit⟩ := shiftFour A s i fresh four v p 2 (by omega)
  let z := load A (insert i s) w
  refine ⟨w,?_,?_,?_⟩
  · unfold S
    apply sum_le_sum
    intro y _
    rw [add y]
    split <;> split <;> omega
  · have inc := riseE x z d (fun y => p y * d y) one add (by
      intro y hit low
      rw [hit, Nat.mul_one]
      dsimp only [p]
      split <;> omega)
    exact inc.trans (Nat.add_le_add_left limit _)
  · have inc := riseL x z d (fun y => p y * d y) one add (by
      intro y hit low
      rw [hit, Nat.mul_one]
      dsimp only [p]
      rw [if_pos low]
      omega)
    change L z ≤ L x + 12
    omega

theorem avoid (A : Fin n → Finset (Fin n)) (s : Finset (Fin n))
    (i : Fin n) (fresh : i ∉ s) (four : (A i).card = 4) (v : Fin n → Fin n)
    (few : 4*S (load A s v) < n) :
    ∃ w : Fin n → Fin n,
      S (load A (insert i s) w) ≤ S (load A s v)+4 ∧
      E (load A (insert i s) w) ≤ E (load A s v)+4 ∧
      L (load A (insert i s) w) ≤ L (load A s v) := by
  classical
  let x := load A s v
  let p (y : Fin n) := if 2 ≤ x y then 1 else 0
  have room : (∑ y, p y)*4 < n*(0+1) := by
    change 4*(∑ y, p y) < n at few
    omega
  obtain ⟨w,d,one,hits,add,limit⟩ := shiftFour A s i fresh four v p 0 room
  let z := load A (insert i s) w
  refine ⟨w,?_,?_,?_⟩
  · have inc : S z ≤ S x + ∑ y, d y := by
      unfold S
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro y _
      rw [show z y = x y + d y from add y]
      split <;> split <;> omega
    rw [hits] at inc
    exact inc
  · have inc := riseE x z d d one add (by
      intro y hit _
      exact hit.ge)
    rw [hits] at inc
    exact inc
  · have inc := riseL x z d (fun y => p y * d y) one add (by
      intro y hit high
      have cell : p y * d y ≤ ∑ j, p j * d j :=
        single_le_sum (f := fun j => p j * d j) (fun _ _ => Nat.zero_le _) (mem_univ y)
      have cap := cell.trans limit
      simp [p,high,hit] at cap)
    change L z ≤ L x
    omega

end ToroidalCost

namespace ToroidalCost
open Finset ToroidalSmallColumns

variable {n : ℕ} [NeZero n]

/-- The three alternatives describe the ordinary moves and the two ways
to finish once one of the bounds is close. H and L count ordered pairs. -/
def Ready (l : Fin n → ℕ) (r : ℕ) : Prop :=
  (E l+2*r ≤ n/3 ∧ L l ≤ 2*(n/3) ∧ H l+6*r ≤ 2*(3*n/8)) ∨
  (E l+2*r ≤ n/3 ∧ L l+12*r ≤ 2*(n/3) ∧ n ≤ 4*S l+8) ∨
  (E l+4*r ≤ n/3 ∧ L l ≤ 2*(n/3) ∧ 4*(S l+4*r) < n)

theorem advance (large : 84 ≤ n) (A : Fin n → Finset (Fin n)) (s : Finset (Fin n))
    (i : Fin n) (fresh : i ∉ s) (four : (A i).card=4) (v : Fin n → Fin n)
    (mass : (∑ j∈s,(A j).card)+4 ≤ n) (r : ℕ)
    (state : Ready (load A s v) (r+1)) :
    ∃ w, Ready (load A (insert i s) w) r := by
  let l := load A s v
  have usePrice (e : E l+2*(r+1) ≤ n/3) (bound : L l+12*(r+1) ≤ 2*(n/3))
      (many : n ≤ 4*S l+8) : ∃ w, Ready (load A (insert i s) w) r := by
    obtain ⟨w,more,ee,ll⟩ := priced A s i fresh four v mass many
    unfold l at *
    exact ⟨w,Or.inr (Or.inl (by omega))⟩
  have useAvoid (e : E l+4*(r+1) ≤ n/3) (bound : L l ≤ 2*(n/3))
      (few : 4*(S l+4*(r+1)) < n) : ∃ w, Ready (load A (insert i s) w) r := by
    unfold l at e bound few
    obtain ⟨w,more,ee,ll⟩ := avoid A s i fresh four v (by omega)
    exact ⟨w,Or.inr (Or.inr (by omega))⟩
  rcases state with ⟨e,bound,cap⟩|⟨e,bound,many⟩|⟨e,bound,few⟩
  · by_cases full : E (load A s v)+2*(r+1)=n/3
    · obtain ⟨many,price⟩ := beforePrice (load A s v) (r+1) large cap full
      exact usePrice e price many
    by_cases high : 2*(n/3) ≤ L (load A s v)+5
    · obtain ⟨few,cost⟩ := beforeAvoid (load A s v) (r+1) large cap high
      exact useAvoid cost bound few
    obtain ⟨w,hh,ee,ll⟩ := ordinary A s i fresh four v mass
    exact ⟨w,Or.inl (by omega)⟩
  · exact usePrice e bound many
  · exact useAvoid e bound few

theorem finishFour (large : 84 ≤ n) (A : Fin n → Finset (Fin n))
    (size : (∑ i,(A i).card)=n) (s t : Finset (Fin n))
    (dis : Disjoint s t) (all : s ∪ t = univ) (four : ∀ i∈t,(A i).card=4)
    (v : Fin n → Fin n) (ready : Ready (load A s v) t.card) :
    ∃ w, 3*E (load A univ w) ≤ n ∧ 3*L (load A univ w) ≤ 2*n := by
  classical
  induction t using Finset.induction_on generalizing s v with
  | empty =>
    rw [union_empty] at all
    subst s
    rw [card_empty] at ready
    refine ⟨v,?_⟩
    unfold Ready at ready
    omega
  | @insert i t fresh ih =>
    have out : i∉s := fun hi => disjoint_left.mp dis hi (mem_insert_self _ _)
    have count := four i (mem_insert_self _ _)
    have lim := (sum_le_sum_of_subset (f:=fun j => (A j).card) (subset_univ (insert i s))).trans size.le
    rw [sum_insert out, count] at lim
    rw [card_insert_of_notMem fresh] at ready
    obtain ⟨w,next⟩ := advance large A s i out count v (by omega) t.card ready
    have sub : Disjoint (insert i s) t := by
      apply disjoint_left.mpr
      intro j hj mem
      rcases mem_insert.mp hj with rfl|hs
      · exact fresh mem
      · exact disjoint_left.mp dis hs (mem_insert_of_mem mem)
    have eq : insert i s ∪ t = s ∪ insert i t := by ext; simp
    exact ih (insert i s) sub (eq.trans all) (fun j hj => four j (mem_insert_of_mem hj)) w next

private theorem parityH (l : Fin n → ℕ) : 2 ∣ H l := by
  apply Finset.dvd_sum
  intro y _
  by_cases even : 2 ∣ l y
  · exact dvd_mul_of_dvd_left even _
  exact dvd_mul_of_dvd_right (by omega : 2 ∣ l y-1) _

theorem withPrefix (large : 84 ≤ n) (A : Fin n → Finset (Fin n))
    (size : (∑ i,(A i).card)=n) (D : Finset (Fin n))
    (tiny : ∀ i∉D, (A i).card=0 ∨ (A i).card=2 ∨ (A i).card=3 ∨ (A i).card=4)
    (v₀ : Fin n → Fin n) (initial : 9*H (load A D v₀) ≤ 2*F3 n (∑ i∈D, (A i).card)) :
    ∃ w, 3*E (load A univ w) ≤ n ∧ 3*L (load A univ w) ≤ 2*n := by
  obtain ⟨s,t,v,dis,all,four,cap,room⟩ := startAny large A size D tiny v₀ initial
  have point := facts (load A s v)
  have even := parityH (load A s v)
  exact finishFour large A size s t dis all four v (Or.inl (by omega))

end ToroidalCost

namespace ToroidalCost
open Finset

/-- Fours occur in the first gap, so only fours fill the gap from y to z.
The final c marks in five-mark columns may cross the 3n/5 threshold. -/
theorem fiveEarly (n x y z c h : ℕ) (large : 84 ≤ n)
    (xlo : n ≤ 3*x) (xhi : 3*x < n+12)
    (ylo : 2*n ≤ 5*y) (yhi : 5*y < 2*n+25)
    (zlo : n ≤ 2*z) (zhi : 2*z < n+8)
    (left : 5*((y-x)+c) ≤ n)
    (paid : 200*h ≤ 25*(4*x-n) + 80*(y-x) + 100*(z-y) +
      160*c + 16*(5*(z+c)-3*n)) :
    8*h ≤ F4 n (z+c) ∧ 4*(z+c) ≤ 3*n := by
  have limit : 4*(z+c) ≤ 3*n := by omega
  refine ⟨?_,limit⟩
  unfold F4
  by_cases earlier : 5*(z+c) ≤ 3*n
  · rw [Nat.sub_eq_zero_of_le earlier] at paid
    omega
  · omega

/-- Only pairs and triples occur in the gaps. The larger of the all-triple
and all-pair bounds pays for any initial run of pairs followed by triples. -/
theorem fiveLate (n x y z c h : ℕ) (large : 84 ≤ n)
    (xlo : n ≤ 3*x) (xhi : 3*x < n+9)
    (ylo : 2*n ≤ 5*y) (yhi : 5*y < 2*n+25)
    (zlo : 2*n ≤ 3*z) (zhi : 3*z < 2*n+9)
    (left : 5*((y-x)+c) ≤ n)
    (paid : 150*h ≤ 60*(y-x) + max (100*(z-y)) (75*(2*z-n)) +
      180*c + 12*(5*(z+c)-4*n)) :
    9*h ≤ 2*F3 n (z+c) := by
  unfold F3
  by_cases pairs : 100*(z-y) ≤ 75*(2*z-n)
  · rw [max_eq_right pairs] at paid
    omega
  · rw [max_eq_left (by omega : 75*(2*z-n) ≤ 100*(z-y))] at paid
    omega

/-- Fours first occur in the second gap. The final reserve may consist of
all remaining fours if the placement has already passed mass 3n/4. -/
theorem fiveCross (n x y z c h : ℕ) (large : 84 ≤ n)
    (xlo : n ≤ 3*x) (xhi : 3*x < n+9)
    (ylo : 2*n ≤ 5*y) (yhi : 5*y < 2*n+25)
    (zlo : 2*n ≤ 3*z) (zhi : 3*z < 2*n+12)
    (left : 5*((y-x)+c) ≤ n)
    (paid : 150*h ≤ 60*(y-x) + 50*(n-2*y) + 75*(2*z-n) +
      180*c + 12*(5*(z+c)-4*n)) :
    8*h ≤ F4 n (z+c) ∧ 3*(h+(n-(z+c))) ≤ 2*n := by
  have short : 15*c ≤ 2*n+45 := by omega
  have over : 5*(z+c)-4*n ≤ 35 := by omega
  have cost : 150*h + 61*n ≤ 150*z + 180*c + 12*(5*(z+c)-4*n) := by omega
  constructor
  · unfold F4
    by_cases earlier : 5*(z+c) ≤ 4*n
    · rw [Nat.sub_eq_zero_of_le earlier] at cost
      omega
    · omega
  · omega

end ToroidalCost

namespace ToroidalCost
open Finset ToroidalSmallColumns

structure Pos {n : ℕ} [NeZero n] (A : Fin n → Finset (Fin n)) where
  s : Finset (Fin n)
  v : Fin n → Fin n

section
variable {n : ℕ} [NeZero n] {A : Fin n → Finset (Fin n)}

def Pos.m (p : Pos A) : ℕ := ∑ i∈p.s, (A i).card
def Pos.h (p : Pos A) : ℕ := H (load A p.s p.v)
def Pos.f (p : Pos A) : ℕ := ∑ i∈p.sᶜ, if (A i).card=5 then 5 else 0
def Pos.bare (p : Pos A) : Prop := ∀ i∉p.s, (A i).card=0 ∨ (A i).card=4 ∨ (A i).card=5
def Pos.noPair (p : Pos A) : Prop := ∀ i∉p.s, (A i).card≠2

end

structure Move {n : ℕ} [NeZero n] {A : Fin n → Finset (Fin n)}
    (p q : Pos A) (a : ℕ) : Prop where
  mass : q.m=p.m+a
  cost : q.h ≤ p.h+2*(a*p.m/n)
  rest : q.f + (if a=5 then 5 else 0)=p.f
  keep : p.bare → q.bare
  early : p.bare → a=4 ∨ a=5
  pair : p.noPair → a≠2
  triple : a=3 → q.noPair
  four : a=4 → q.bare

private def eligible (takeFive : Bool) (a : ℕ) : Prop :=
  if takeFive then a=5 else a=2 ∨ a=3 ∨ a=4

section
variable {n : ℕ} [NeZero n] {A : Fin n → Finset (Fin n)}

private theorem sweepDone (size : (∑ i,(A i).card)=n)
    (tiny : ∀ i,(A i).card=0 ∨ (A i).card=2 ∨ (A i).card=3 ∨
      (A i).card=4 ∨ (A i).card=5)
    (p : Pos A) (takeFive : Bool)
    (none : ∀ i∈p.sᶜ, ¬eligible takeFive (A i).card) :
    if takeFive then p.f=0 else p.m+p.f=n := by
  split
  · rename_i yes
    unfold Pos.f
    apply sum_eq_zero
    intro i hi
    have h : (A i).card ≠ 5 := by simpa [eligible,yes] using none i hi
    exact if_neg h
  · rename_i no
    have remaining : p.f = ∑ i∈p.sᶜ, (A i).card := by
      unfold Pos.f
      apply sum_congr rfl
      intro i hi
      have excluded : ¬((A i).card=2 ∨ (A i).card=3 ∨ (A i).card=4) := by
        simpa only [eligible,if_neg no] using none i hi
      have sizes := tiny i
      split <;> omega
    rw [remaining]
    unfold Pos.m
    rw [← sum_union disjoint_compl_right, union_compl]
    exact size

/-- A minimum eligible column costs at most its mean overlap. If it has
size three, no pair remains. If it has size four, no pair or triple remains. -/
private theorem sweepMove
    (tiny : ∀ i,(A i).card=0 ∨ (A i).card=2 ∨ (A i).card=3 ∨
      (A i).card=4 ∨ (A i).card=5)
    (p : Pos A) (takeFive : Bool) (i : Fin n) (off : i∉p.s)
    (pick : eligible takeFive (A i).card)
    (least : ∀ j∈p.sᶜ, eligible takeFive (A j).card → (A i).card ≤ (A j).card) :
    ∃ q : Pos A, (q.sᶜ).card < (p.sᶜ).card ∧ Move p q (A i).card := by
  classical
  obtain ⟨w,price⟩ := step A p.s i off p.v
  let q : Pos A := ⟨insert i p.s,w⟩
  have skip : i∉q.sᶜ := by simp [q]
  have join : insert i q.sᶜ = p.sᶜ := by
    ext j
    by_cases same : j=i
    · subst j
      simp [off]
    · simp [q,same]
  have decrease : (q.sᶜ).card < (p.sᶜ).card := by
    rw [← join,card_insert_of_notMem skip]
    omega
  have prior (j : Fin n) (hj : j∉q.s) : j∉p.s :=
    fun h => hj (mem_insert_of_mem h)
  have order (j : Fin n) (hj : j∉q.s) (small : (A j).card=2 ∨ (A j).card=3) :
      (A i).card=5 ∨ (A i).card ≤ (A j).card := by
    by_cases yes : takeFive=true
    · exact Or.inl (by simpa [eligible,yes] using pick)
    · refine Or.inr (least j (mem_compl.mpr (prior j hj)) ?_)
      rw [eligible,if_neg yes]
      rcases small with two|three
      · exact Or.inl two
      · exact Or.inr (Or.inl three)
  refine ⟨q,decrease,⟨?_,price,?_,?_,?_,?_,?_,?_⟩⟩
  · change (∑ j∈insert i p.s,(A j).card) = (∑ j∈p.s,(A j).card)+(A i).card
    rw [sum_insert off,Nat.add_comm]
  · unfold Pos.f
    rw [← join,sum_insert skip,Nat.add_comm]
  · exact fun h j hj => h j (prior j hj)
  · intro h
    have kinds := h i off
    unfold eligible at pick
    split at pick <;> omega
  · exact fun h => h i off
  · intro three j hj two
    have := order j hj (Or.inl two)
    omega
  · intro four j hj
    rcases tiny j with z|two|three|four'|five
    · exact Or.inl z
    · have := order j hj (Or.inl two)
      omega
    · have := order j hj (Or.inr three)
      omega
    · exact Or.inr (Or.inl four')
    · exact Or.inr (Or.inr five)

end

theorem sweep {n : ℕ} [NeZero n] {A : Fin n → Finset (Fin n)}
    (size : (∑ i,(A i).card)=n)
    (tiny : ∀ i,(A i).card=0 ∨ (A i).card=2 ∨ (A i).card=3 ∨ (A i).card=4 ∨ (A i).card=5)
    (takeFive : Bool) (need : ℕ → Prop) (I : Pos A → Prop) (start : Pos A) (base : I start)
    (advance : ∀ (p q : Pos A) (a : ℕ), I p → need p.m →
      (if takeFive then a=5 else a=2 ∨ a=3 ∨ a=4) → Move p q a → I q) :
    ∃ p, I p ∧ (need p.m → if takeFive then p.f=0 else p.m+p.f=n) := by
  classical
  suffices loop : ∀ k : ℕ, ∀ p : Pos A, (p.sᶜ).card ≤ k → I p →
      ∃ q, I q ∧ (need q.m → if takeFive then q.f=0 else q.m+q.f=n) from
    loop _ start le_rfl base
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro p bound inv
    by_cases cont : need p.m
    · let pending := (p.sᶜ).filter (fun i => eligible takeFive (A i).card)
      by_cases more : pending.Nonempty
      · obtain ⟨i,hi,minimum⟩ := pending.exists_min_image (fun j => (A j).card) more
        obtain ⟨out,pick⟩ := mem_filter.mp hi
        obtain ⟨q,less,mv⟩ := sweepMove tiny p takeFive i (mem_compl.mp out) pick
          (fun j hj ej => minimum j (mem_filter.mpr ⟨hj,ej⟩))
        exact ih _ (lt_of_lt_of_le less bound) q le_rfl (advance p q _ inv cont pick mv)
      · refine ⟨p,inv,fun _ => sweepDone size tiny p takeFive ?_⟩
        exact fun i hi yes => more ⟨i,mem_filter.mpr ⟨hi,yes⟩⟩
    · exact ⟨p,inv,fun h => (cont h).elim⟩

end ToroidalCost

namespace ToroidalCost
open Finset ToroidalSmallColumns

private theorem lastFourLimits (n m q r h cost : ℕ) (large : 84 ≤ n)
    (size : m+4*q=n) (count : r=min q (n/16))
    (budget : 8*h ≤ F4 n m) (room : 4*m ≤ 3*n ∨ 3*(h+(n-m)) ≤ 2*n)
    (paid : cost ≤ h+2*(∑ j∈range (q-r), 4*(m+4*j)/n)) :
    cost+6*r ≤ 3*n/4 ∧ 3*(cost+4*r) ≤ 2*n := by
  have le : r ≤ q := by rw [count]; exact min_le_left _ _
  have few : r ≤ n/16 := by rw [count]; exact min_le_right _ _
  have series := costSeries n m 4 16 (F4 n) (costFour n) (by decide) (q-r) (by omega)
  have ceiling : F4 n (m+4*(q-r)) + 48*r ≤ 6*n := by
    unfold F4
    omega
  have cap : cost+6*r ≤ 3*n/4 := by omega
  refine ⟨cap,?_⟩
  by_cases enough : n/16 ≤ q
  · rw [min_eq_right enough] at count
    omega
  · rw [min_eq_left (by omega : q ≤ n/16)] at count
    have empty : q-r=0 := by omega
    rw [empty, sum_range_zero, Nat.mul_zero, Nat.add_zero] at paid
    omega

/-- Extend a prescribed placement when all remaining nonempty columns have
four marks. Charge ordinary moves until the reserved final columns. -/
theorem endFours {n : ℕ} [NeZero n] (large : 84 ≤ n) (A : Fin n → Finset (Fin n))
    (size : (∑ i,(A i).card)=n) (D : Finset (Fin n))
    (four : ∀ i∉D, (A i).card=0 ∨ (A i).card=4)
    (v₀ : Fin n → Fin n)
    (budget : 8*H (load A D v₀) ≤ F4 n (∑ i∈D,(A i).card))
    (room : 4*(∑ i∈D,(A i).card) ≤ 3*n ∨
      3*(H (load A D v₀)+(n-(∑ i∈D,(A i).card))) ≤ 2*n) :
    ∃ w, 3*E (load A univ w) ≤ n ∧ 3*L (load A univ w) ≤ 2*n := by
  classical
  let Z := (Dᶜ).filter (fun i => (A i).card=0)
  let U := D∪Z
  let Q := Uᶜ
  have zero : ∀ i∈Z, (A i).card=0 := fun _ hi => (mem_filter.mp hi).2
  have dz : Disjoint D Z :=
    disjoint_left.mpr fun _ hd hz => mem_compl.mp (mem_filter.mp hz).1 hd
  have fourQ : ∀ i∈Q, (A i).card=4 := by
    intro i hi
    have out : i∉U := mem_compl.mp hi
    have off : i∉D := fun h => out (mem_union_left _ h)
    rcases four i off with h|h
    · exact False.elim (out (mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr off,h⟩)))
    · exact h
  have dq : Disjoint U Q := disjoint_compl_right
  have cover : U∪Q=univ := by dsimp only [Q]; rw [union_compl]
  have massU : (∑ i∈U,(A i).card) = ∑ i∈D,(A i).card := by
    dsimp only [U]
    rw [sum_union dz, groupMass A Z 0 zero, Nat.zero_mul, Nat.add_zero]
  have mass := size
  rw [← cover, sum_union dq, massU, groupMass A Q 4 fourQ] at mass
  obtain ⟨t,sub,tc⟩ := exists_subset_card_eq (min_le_left Q.card (n/16))
  let F := Q \ t
  have fc : F.card=Q.card-t.card := card_sdiff_of_subset sub
  have df : Disjoint U F :=
    disjoint_left.mpr fun _ hu hf => disjoint_left.mp dq hu (mem_sdiff.mp hf).1
  have split : Disjoint (U∪F) t := by
    apply disjoint_left.mpr
    intro i hi ht
    rcases mem_union.mp hi with hu|hf
    · exact disjoint_left.mp dq hu (sub ht)
    · exact (mem_sdiff.mp hf).2 ht
  have join : F∪t=Q := by
    ext i
    simp only [F, mem_union, mem_sdiff]
    constructor
    · rintro (⟨h,_⟩|h)
      · exact h
      · exact sub h
    · intro h
      by_cases hit : i∈t
      · exact Or.inr hit
      · exact Or.inl ⟨h,hit⟩
  have allCols : (U∪F)∪t=univ := by rw [union_assoc,join,cover]
  obtain ⟨z,hz⟩ := groupSteps A D Z 0 v₀ dz zero
  simp only [Nat.zero_mul, Nat.zero_div, sum_const_zero, Nat.add_zero] at hz
  obtain ⟨v,hv⟩ := groupSteps A U F 4 z df (fun i hi => fourQ i (mem_sdiff.mp hi).1)
  rw [massU,fc] at hv
  have paid : H (load A (U∪F) v) ≤ H (load A D v₀) +
      2*(∑ j∈range (Q.card-t.card), 4*((∑ i∈D,(A i).card)+4*j)/n) := by
    unfold H load
    dsimp only [U] at hv ⊢
    omega
  obtain ⟨cap,limit⟩ := lastFourLimits n _ Q.card t.card _ _ large mass tc budget room paid
  have point := facts (load A (U∪F) v)
  have even := parityH (load A (U∪F) v)
  exact finishFour large A size (U∪F) t split allCols (fun i hi => fourQ i (sub hi))
    v (Or.inl (by omega))

end ToroidalCost

namespace ToroidalCost
open Finset ToroidalSmallColumns

variable {n : ℕ} [NeZero n] {A : Fin n → Finset (Fin n)}
private def SmallFive {n : ℕ} (A : Fin n → Finset (Fin n)) :=
  ∀ i,(A i).card=0 ∨ (A i).card=2 ∨ (A i).card=3 ∨ (A i).card=4 ∨ (A i).card=5

/-- The total mass of five-mark columns placed before each boundary
is tracked separately from the mass of all columns. -/
private theorem firstFives (size : (∑ i,(A i).card)=n) (tiny : SmallFive A)
    (few : 5*(∑ i, if (A i).card=5 then 5 else 0) ≤ 2*n) :
    ∃ p : Pos A, p.h=0 ∧ 5*p.m < n+25 ∧ 5*(p.m+p.f) ≤ 2*n ∧
      (p.f=0 ∨ n ≤ 5*p.m) := by
  let start : Pos A := ⟨∅,0⟩
  let I := fun p : Pos A => p.h=0 ∧ 5*p.m < n+25 ∧ 5*(p.m+p.f) ≤ 2*n
  have base : I start := by
    simp [I,start,Pos.h,Pos.m,Pos.f,H,load,row]
    exact few
  have go (p q : Pos A) (a : ℕ) (inv : I p) (need : 5*p.m < n) (ha : a=5)
      (move : Move p q a) : I q := by
    subst a
    have m := move.mass
    have f := move.rest
    have h := move.cost
    rw [Nat.div_eq_of_lt need] at h
    dsimp only [I] at inv ⊢
    change q.f+5=p.f at f
    omega
  obtain ⟨p,h,r⟩ := sweep size tiny true (fun x => 5*x < n) I start base go
  change 5*p.m < n → p.f=0 at r
  exact ⟨p,h.1,h.2.1,h.2.2,by omega⟩

private theorem firstGap (large : 84 ≤ n) (size : (∑ i,(A i).card)=n)
    (tiny : SmallFive A) (u : Pos A) (free : u.h=0)
    (lo : n ≤ 5*u.m) (hi : 5*u.m < n+25) (few : 5*(u.m+u.f) ≤ 2*n) :
    ∃ x : Pos A, n ≤ 3*x.m ∧ 3*x.m < n+12 ∧ 5*x.f ≤ n ∧
      8*x.h ≤ 4*x.m-n ∧ (¬x.bare → x.h=0 ∧ 3*x.m < n+9) := by
  let I := fun p : Pos A => 3*p.m < n+12 ∧ 5*p.f ≤ n ∧
    8*p.h ≤ 4*p.m-n ∧ (¬p.bare → p.h=0 ∧ 3*p.m < n+9)
  have base : I u := by dsimp only [I]; omega
  have go (p q : Pos A) (a : ℕ) (inv : I p) (need : 3*p.m < n)
      (ha : a=2 ∨ a=3 ∨ a=4) (move : Move p q a) : I q := by
    have m := move.mass
    have h := move.cost
    have f := move.rest
    rw [if_neg (by omega : a≠5)] at f
    dsimp only [I] at inv ⊢
    by_cases big : a=4
    · subst a
      have bare := move.four rfl
      by_cases free : 4*p.m < n
      · rw [Nat.div_eq_of_lt free] at h
        exact ⟨by omega,by omega,by omega,fun no => (no bare).elim⟩
      have low : 4*p.m/n < 2 := (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr (by omega)
      exact ⟨by omega,by omega,by omega,fun no => (no bare).elim⟩
    have free : a*p.m < n := by rcases ha with rfl|rfl|rfl <;> omega
    rw [Nat.div_eq_of_lt free] at h
    refine ⟨by omega,by omega,by omega,fun no => ?_⟩
    have old := inv.2.2.2 (fun b => no (move.keep b))
    omega
  obtain ⟨p,h,r⟩ := sweep size tiny false (fun x => 3*x < n) I u base go
  change 3*p.m < n → p.m+p.f=n at r
  exact ⟨p,by have := h.2.1; omega,h⟩

private theorem middleFives (large : 84 ≤ n) (size : (∑ i,(A i).card)=n)
    (tiny : SmallFive A) (x : Pos A) (xlo : n ≤ 3*x.m)
    (xhi : 3*x.m < n+12) (few : 5*x.f ≤ n) :
    ∃ y : Pos A, x.m ≤ y.m ∧ 5*y.m < 2*n+25 ∧ 5*((y.m-x.m)+y.f) ≤ n ∧
      5*y.h ≤ 5*x.h+2*(y.m-x.m) ∧ (x.bare → y.bare) ∧ (y.f=0 ∨ 2*n ≤ 5*y.m) := by
  let I := fun y : Pos A => x.m ≤ y.m ∧ 5*y.m < 2*n+25 ∧ 5*((y.m-x.m)+y.f) ≤ n ∧
    5*y.h ≤ 5*x.h+2*(y.m-x.m) ∧ (x.bare → y.bare)
  have base : I x := by
    refine ⟨le_rfl,by omega,by omega,by omega,id⟩
  have go (p q : Pos A) (a : ℕ) (inv : I p) (need : 5*p.m < 2*n)
      (ha : a=5) (move : Move p q a) : I q := by
    subst a
    have m := move.mass
    have h := move.cost
    have f := move.rest
    change q.f+5=p.f at f
    have low : 5*p.m/n < 2 := (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr need
    obtain ⟨a,b,c,d,e⟩ := inv
    exact ⟨by omega,by omega,by omega,by omega,fun l => move.keep (e l)⟩
  obtain ⟨y,h,r⟩ := sweep size tiny true (fun x => 5*x < 2*n) I x base go
  change 5*y.m < 2*n → y.f=0 at r
  exact ⟨y,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2,by omega⟩

end ToroidalCost

namespace ToroidalCost
open Finset
variable {n : ℕ} [NeZero n] {A : Fin n → Finset (Fin n)}

private theorem earlyGap (large : 84 ≤ n) (size : (∑ i,(A i).card)=n)
    (tiny : SmallFive A) (y : Pos A) (bare : y.bare) (hi : 5*y.m < 2*n+25)
    (few : 5*y.f ≤ n) :
    ∃ z : Pos A, n ≤ 2*z.m ∧ 2*z.m < n+8 ∧ z.f=y.f ∧ z.bare ∧
      2*z.h ≤ 2*y.h+(z.m-y.m) := by
  let I := fun p : Pos A => y.m ≤ p.m ∧ 2*p.m < n+8 ∧ p.f=y.f ∧ p.bare ∧
    2*p.h ≤ 2*y.h+(p.m-y.m)
  have base : I y := ⟨le_rfl,by omega,rfl,bare,by omega⟩
  have go (p q : Pos A) (a : ℕ) (inv : I p) (need : 2*p.m < n)
      (ha : a=2 ∨ a=3 ∨ a=4) (move : Move p q a) : I q := by
    obtain ⟨start,_,remain,only,paid⟩ := inv
    have a4 := move.early only
    have four : a=4 := by omega
    subst a
    have m := move.mass
    have h := move.cost
    have f := move.rest
    rw [if_neg (by decide : (4:ℕ)≠5)] at f
    have low : 4*p.m/n < 2 := (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr (by omega)
    exact ⟨by omega,by omega,by omega,move.keep only,by omega⟩
  obtain ⟨z,h,r⟩ := sweep size tiny false (fun x => 2*x < n) I y base go
  change 2*z.m < n → z.m+z.f=n at r
  obtain ⟨_,a,b,c,d⟩ := h
  exact ⟨z,by omega,a,b,c,d⟩

private def Budget (y p : Pos A) : Prop :=
    y.m ≤ p.m ∧ 3*p.m < 2*n+12 ∧ p.f=y.f ∧
    6*p.h ≤ 6*y.h + 4*(p.m-y.m)+(2*p.m-n) ∧
    (¬p.bare → 3*p.m < 2*n+9 ∧
      6*p.h ≤ 6*y.h + max (4*(p.m-y.m)) (3*(2*p.m-n)) ∧
      (¬p.noPair → 2*p.h ≤ 2*y.h + (2*p.m-n)))

private theorem budgetStep (y p q : Pos A) (a : ℕ) (inv : Budget y p) (need : 3*p.m < 2*n)
    (ha : a=2 ∨ a=3 ∨ a=4) (move : Move p q a) : Budget y q := by
  obtain ⟨start,_,remain,paid,narrow⟩ := inv
  have m := move.mass
  have h := move.cost
  have f := move.rest
  rw [if_neg (by omega : a≠5)] at f
  have price : 6*q.h ≤ 6*y.h+4*(q.m-y.m)+(2*q.m-n) := by
    by_cases half : 2*p.m < n
    · rcases ha with rfl|rfl|rfl
      · rw [Nat.div_eq_of_lt half] at h
        omega
      · have low : 3*p.m/n < 2 := (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr need
        omega
      · have low : 4*p.m/n < 2 := (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr (by omega)
        omega
    rcases ha with rfl|rfl|rfl
    · have low : 2*p.m/n < 2 := (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr (by omega)
      omega
    · have low : 3*p.m/n < 2 := (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr need
      omega
    · have low : 4*p.m/n < 3 := (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr (by omega)
      omega
  refine ⟨by omega,by omega,by omega,price,fun no => ?_⟩
  obtain ⟨_,tight,twos⟩ := narrow (fun b => no (move.keep b))
  rcases ha with rfl|rfl|rfl
  · have extra := twos (fun np => move.pair np rfl)
    have bound : 2*q.h ≤ 2*y.h+(2*q.m-n) := by
      by_cases cheap : 2*p.m < n
      · rw [Nat.div_eq_of_lt cheap] at h
        omega
      have low : 2*p.m/n < 2 := (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr (by omega)
      omega
    exact ⟨by omega,by omega,fun _ => bound⟩
  · have low : 3*p.m/n < 2 := (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr need
    refine ⟨by omega,?_,fun np => (np (move.triple rfl)).elim⟩
    by_cases first : 3*(2*p.m-n) ≤ 4*(p.m-y.m)
    · rw [max_eq_left first] at tight
      omega
    rw [max_eq_right (by omega : 4*(p.m-y.m) ≤ 3*(2*p.m-n))] at tight
    omega
  · exact (no (move.four rfl)).elim

private theorem lateGap (large : 84 ≤ n) (size : (∑ i,(A i).card)=n)
    (tiny : SmallFive A) (y : Pos A) (hi : 5*y.m < 2*n+25)
    (few : 5*y.f ≤ n) :
    ∃ z : Pos A, 2*n ≤ 3*z.m ∧ Budget y z := by
  have base : Budget y y := by
    refine ⟨le_rfl,by omega,rfl,by omega,fun _ => ⟨by omega,by omega,fun _ => by omega⟩⟩
  obtain ⟨z,h,r⟩ := sweep size tiny false (fun x => 3*x < 2*n) (Budget y) y base (budgetStep y)
  change 3*z.m < 2*n → z.m+z.f=n at r
  have := h.2.2.1
  exact ⟨z,by omega,h⟩
end ToroidalCost

namespace ToroidalCost
open Finset
variable {n : ℕ} [NeZero n] {A : Fin n → Finset (Fin n)}

private theorem lastFives (size : (∑ i,(A i).card)=n) (tiny : SmallFive A)
    (z : Pos A) (k : ℕ) (lim : 5*(z.m+z.f) ≤ (k+1)*n) :
    ∃ w : Pos A, w.f=0 ∧ w.m=z.m+z.f ∧ (z.bare → w.bare) ∧
      25*w.h ≤ 25*z.h+10*(k-1)*z.f+2*(5*(z.m+z.f)-k*n) := by
  let I := fun p : Pos A => p.m+p.f=z.m+z.f ∧ (z.bare → p.bare) ∧
    25*p.h+10*(k-1)*p.f ≤ 25*z.h+10*(k-1)*z.f+2*(5*p.m-k*n)
  have base : I z := ⟨rfl,id,Nat.le_add_right _ _⟩
  have go (p q : Pos A) (a : ℕ) (inv : I p) (_ : True) (ha : a=5)
      (move : Move p q a) : I q := by
    subst a
    have m := move.mass
    have h := move.cost
    have f := move.rest
    change q.f+5=p.f at f
    obtain ⟨total,keep,paid⟩ := inv
    refine ⟨by omega,fun b => move.keep (keep b),?_⟩
    rw [← f,Nat.mul_add] at paid
    have mul : 10*(k-1)*5=50*(k-1) := by ring
    rw [mul] at paid
    by_cases cheap : 5*p.m < k*n
    · have low : 5*p.m/n < k := (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr cheap
      omega
    have low : 5*p.m/n < k+1 := (Nat.div_lt_iff_lt_mul (NeZero.pos n)).mpr (by omega)
    omega
  obtain ⟨w,⟨total,keep,paid⟩,r⟩ := sweep size tiny true (fun _ => True) I z base go
  have fw : w.f=0 := r trivial
  have result : w.m=z.m+z.f := by omega
  rw [fw,Nat.mul_zero,Nat.add_zero,result] at paid
  exact ⟨w,fw,result,keep,paid⟩

private def Won (A : Fin n → Finset (Fin n)) :=
  ∃ w, 3*E (load A univ w) ≤ n ∧ 3*L (load A univ w) ≤ 2*n

private theorem noFive (p : Pos A) (none : p.f=0) (i : Fin n) (hi : i∉p.s) :
    (A i).card ≠ 5 := by
  intro eq
  have lower := single_le_sum (f:=fun j => if (A j).card=5 then 5 else (0:ℕ))
    (fun _ _ => Nat.zero_le _) (mem_compl.mpr hi)
  rw [if_pos eq] at lower
  unfold Pos.f at none
  omega

private theorem viaSmall (large : 84 ≤ n) (size : (∑ i,(A i).card)=n)
    (tiny : SmallFive A) (p : Pos A) (none : p.f=0)
    (budget : 9*p.h ≤ 2*F3 n p.m) : Won A := by
  apply withPrefix large A size p.s _ p.v budget
  intro i hi
  have miss := noFive p none i hi
  have types := tiny i
  omega

private theorem viaFour (large : 84 ≤ n) (size : (∑ i,(A i).card)=n)
    (p : Pos A) (none : p.f=0) (bare : p.bare) (budget : 8*p.h ≤ F4 n p.m)
    (room : 4*p.m ≤ 3*n ∨ 3*(p.h+(n-p.m)) ≤ 2*n) : Won A := by
  apply endFours large A size p.s _ p.v budget room
  intro i hi
  have miss := noFive p none i hi
  have types := bare i hi
  omega

private theorem earlyEnd (large : 84 ≤ n) (size : (∑ i,(A i).card)=n)
    (tiny : SmallFive A) (x y : Pos A)
    (xlo : n ≤ 3*x.m) (xhi : 3*x.m < n+12) (hx : 8*x.h ≤ 4*x.m-n)
    (yhi : 5*y.m < 2*n+25) (few : 5*((y.m-x.m)+y.f) ≤ n)
    (paid : 5*y.h ≤ 5*x.h+2*(y.m-x.m)) (bare : y.bare)
    (xy : x.m ≤ y.m) (done : y.f=0 ∨ 2*n ≤ 5*y.m) : Won A := by
  rcases done with final|ylo
  · apply viaFour large size y final bare _ (Or.inl (by omega))
    unfold F4
    omega
  obtain ⟨z,zlo,zhi,remain,hz,gap⟩ := earlyGap large size tiny y bare yhi (by omega)
  obtain ⟨w,fw,mw,keep,last⟩ := lastFives size tiny z 3 (by omega)
  have lim := fiveEarly n x.m y.m z.m z.f w.h large xlo xhi ylo yhi zlo zhi (by omega) (by omega)
  rw [← mw] at lim
  exact viaFour large size w fw (keep hz) lim.1 (Or.inl lim.2)

private theorem lateEnd (large : 84 ≤ n) (size : (∑ i,(A i).card)=n)
    (tiny : SmallFive A) (x y : Pos A)
    (xlo : n ≤ 3*x.m) (xhi : 3*x.m < n+9) (hx : x.h=0)
    (yhi : 5*y.m < 2*n+25) (few : 5*((y.m-x.m)+y.f) ≤ n)
    (paid : 5*y.h ≤ 5*x.h+2*(y.m-x.m))
    (xy : x.m ≤ y.m) (done : y.f=0 ∨ 2*n ≤ 5*y.m) : Won A := by
  rcases done with final|ylo
  · apply viaSmall large size tiny y final
    unfold F3
    omega
  obtain ⟨z,zlo,_,zhi,remain,gap,tail⟩ := lateGap large size tiny y yhi (by omega)
  obtain ⟨w,fw,mw,keep,last⟩ := lastFives size tiny z 4 (by omega)
  by_cases early : z.bare
  · have lim := fiveCross n x.m y.m z.m z.f w.h large xlo xhi ylo yhi zlo zhi
      (by omega) (by omega)
    rw [← mw] at lim
    exact viaFour large size w fw (keep early) lim.1 (Or.inr lim.2)
  obtain ⟨cap,tight,_⟩ := tail early
  have better : 150*z.h ≤ 60*(y.m-x.m)+max (100*(z.m-y.m)) (75*(2*z.m-n)) := by
    by_cases left : 3*(2*z.m-n) ≤ 4*(z.m-y.m)
    · rw [max_eq_left left] at tight
      omega
    rw [max_eq_right (by omega : 4*(z.m-y.m) ≤ 3*(2*z.m-n))] at tight
    omega
  have lim := fiveLate n x.m y.m z.m z.f w.h large xlo xhi ylo yhi zlo cap (by omega) (by omega)
  rw [← mw] at lim
  exact viaSmall large size tiny w fw lim

theorem fewFives (large : 84 ≤ n) (A : Fin n → Finset (Fin n))
    (size : (∑ i,(A i).card)=n)
    (tiny : ∀ i,(A i).card=0 ∨ (A i).card=2 ∨ (A i).card=3 ∨ (A i).card=4 ∨ (A i).card=5)
    (few : 5*(∑ i, if (A i).card=5 then 5 else 0) ≤ 2*n) :
    ∃ v, 3*E (load A univ v) ≤ n ∧ 3*L (load A univ v) ≤ 2*n := by
  obtain ⟨u,free,hi,cap,final|lo⟩ := firstFives size tiny few
  · exact viaSmall large size tiny u final (by omega)
  obtain ⟨x,xlo,xhi,rest,hx,light⟩ := firstGap large size tiny u free lo hi cap
  obtain ⟨y,xy,yhi,remain,paid,bare,done⟩ := middleFives large size tiny x xlo xhi rest
  by_cases many : x.bare
  · exact earlyEnd large size tiny x y xlo xhi hx yhi remain paid (bare many) xy done
  have low := light many
  exact lateEnd large size tiny x y xlo low.2 low.1 yhi remain paid xy done

end ToroidalCost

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

open Finset OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1.Bridge
theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro n inst largeSide S size paired c ok
  obtain ⟨limit,few⟩ := ok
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
  have tiny (i : Fin n) : (A i).card=0 ∨ (A i).card=2 ∨ (A i).card=3 ∨ (A i).card=4 ∨ (A i).card=5 := by
    have upper : (A i).card ≤ 5 := limit i
    by_cases pos : 0 < (A i).card
    · have lower := cols i (card_pos.mp pos)
      omega
    omega
  obtain ⟨v,excess,bound⟩ := ToroidalCost.fewFives largeSide A total tiny few
  let B := ToroidalSmallColumns.row A univ v
  let T := univ.filter (fun y => 2 ≤ (B y).card)
  have big (i : Fin n) (hi : i∈T) : 2 ≤ (B i).card := (mem_filter.mp hi).2
  have cost : 3*(∑ i∈T, ((B i).card-1)) ≤ n :=
    (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ T))).trans excess
  have energy : 3*(∑ i∈T, if 3 ≤ (B i).card then (B i).card*((B i).card-1) else 0) ≤ 2*n :=
    (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ T))).trans bound
  obtain ⟨h₀,apart₀⟩ := ToroidalExtra.pack B T big cost energy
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
