import OMAReductions.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2
import Mathlib

/-! Place the largest rows first. To fit a pair, we may need to move
one earlier pair. The bound permits arbitrary pair differences and an
arbitrary set of columns already occupied by the larger rows.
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

namespace ToroidalSwitch
open Finset

/-- Pack the four-point rows first, then the three-point rows. The remaining
space bound counts all occupied columns twice and all remaining pairs thrice. -/
theorem large_rows {n : ℕ} [NeZero n] (R : Fin n → Finset (Fin n)) (s : Finset (Fin n))
    (r : List ℕ) (perm : r.Perm (s.toList.map (fun i => (R i).card)))
    (types : ∀ k ∈ r, k = 2 ∨ k = 3 ∨ k = 4)
    (four : 16 * r.count 4 ≤ n + 15)
    (three : 3 * (3 * r.count 3 + 4 * r.count 4) ≤ n + 8)
    (room : 3 * r.count 2 + 2 * (3 * r.count 3 + 4 * r.count 4) ≤ n + 1) :
    let T := s.filter (fun i => (R i).card ≠ 2)
    ∃ h : Fin n → Fin n,
      (∀ i ∈ T, ∀ j ∈ T, i ≠ j →
        Disjoint ((R i).map (Equiv.addRight (h i)).toEmbedding)
          ((R j).map (Equiv.addRight (h j)).toEmbedding)) ∧
      3 * (s \ T).card + 2 * (T.biUnion (fun i =>
        (R i).map (Equiv.addRight (h i)).toEmbedding)).card ≤ n + 1 := by
  classical
  intro T
  let rows (k : ℕ) := s.filter (fun i => (R i).card = k)
  have counts (k : ℕ) : (rows k).card = r.count k := by
    rw [perm.count_eq k]
    have e := s.nodup_toList.card_eq_countP (P := fun i => (R i).card = k)
    simpa [rows, List.count, List.countP_map, Function.comp_def, Bool.beq_eq_decide_eq] using e
  have mass (k : ℕ) : (∑ j ∈ rows k, (R j).card) = k * r.count k := by
    calc
      _ = (rows k).card * k := sum_const_nat (fun j hj => (mem_filter.mp hj).2)
      _ = _ := by rw [counts, Nat.mul_comm]
  have sizes (i : Fin n) (hi : i ∈ T) : (R i).card = 3 ∨ (R i).card = 4 := by
    obtain ⟨mem,ne⟩ := mem_filter.mp hi
    have inList : (R i).card ∈ r :=
      perm.mem_iff.mpr (List.mem_map_of_mem (f := fun j => (R j).card) (mem_toList.mpr mem))
    exact (types _ inList).resolve_left ne
  have split : T = rows 3 ∪ rows 4 := by
    ext i
    constructor
    · intro hi
      have mem := (mem_filter.mp hi).1
      rcases sizes i hi with a | b
      · exact mem_union_left _ (mem_filter.mpr ⟨mem,a⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem,b⟩)
    · intro hi
      rcases mem_union.mp hi with h | h <;>
        obtain ⟨mem,sz⟩ := mem_filter.mp h <;>
        exact mem_filter.mpr ⟨mem,by omega⟩
  have apart : Disjoint (rows 3) (rows 4) := by
    apply disjoint_left.mpr
    intro i ha hb
    have a : (R i).card = 3 := (mem_filter.mp ha).2
    have b : (R i).card = 4 := (mem_filter.mp hb).2
    omega
  have total : (∑ j ∈ T, (R j).card) = 3 * r.count 3 + 4 * r.count 4 := by
    rw [split, sum_union apart, mass, mass]
  have pairs : (s \ T).card = r.count 2 := by
    have eq : s \ T = rows 2 := by
      ext i
      by_cases hi : i ∈ s <;> simp [T,rows,hi]
    rw [eq,counts]
  have budget (u : Finset (Fin n)) (incl : u ⊆ T) (i : Fin n) (hi : i ∈ u)
      (least : ∀ j ∈ u, (R i).card ≤ (R j).card) :
      (∑ j ∈ u.erase i, (R i).card * (R j).card) < Fintype.card (Fin n) := by
    rw [← Finset.mul_sum, Fintype.card_fin]
    have remove := u.sum_erase_add (fun j => (R j).card) hi
    rcases sizes i (incl hi) with e | e
    · have bound : (∑ j ∈ u, (R j).card) ≤ ∑ j ∈ T, (R j).card :=
        sum_le_sum_of_subset incl
      rw [total] at bound
      rw [e]
      omega
    · have onlyFour : u ⊆ rows 4 := by
        intro j hj
        have mem := (mem_filter.mp (incl hj)).1
        have low := least j hj
        have high := sizes j (incl hj)
        exact mem_filter.mpr ⟨mem,by omega⟩
      have bound : (∑ j ∈ u, (R j).card) ≤ ∑ j ∈ rows 4, (R j).card :=
        sum_le_sum_of_subset onlyFour
      rw [mass] at bound
      rw [e]
      omega
  obtain ⟨h,placed⟩ := ToroidalPairPlacementBase.ordered_pack R T budget
  refine ⟨h,?_,?_⟩
  · intro i hi j hj ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a,ha,ea⟩ := mem_map.mp hx
    obtain ⟨b,hb,eb⟩ := mem_map.mp hy
    exact placed i hi j hj ne a ha b hb (ea.trans eb.symm)
  · have used : (T.biUnion (fun i => (R i).map (Equiv.addRight (h i)).toEmbedding)).card ≤
        3 * r.count 3 + 4 * r.count 4 := by
      refine card_biUnion_le.trans ?_
      simp only [card_map]
      exact total.le
    omega

end ToroidalSwitch

theorem OMA.solution : OMA.R_mo_271115_R8_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2.H3 := by
  intro n inst R s r perm types four three room
  let T := s.filter (fun i => (R i).card ≠ 2)
  have two : ∀ i∈s \ T, (R i).card=2 := by
    intro i hi
    obtain ⟨isin,out⟩ := Finset.mem_sdiff.mp hi
    by_contra ne
    exact out (Finset.mem_filter.mpr ⟨isin,ne⟩)
  obtain ⟨g,sep,space⟩ := ToroidalSwitch.large_rows R s r perm types four three room
  exact ToroidalSwitch.attach_rows R s T two g sep space
