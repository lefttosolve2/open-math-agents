import OMAReductions.R_UnionClosed_union_closed_variants_family_card_R1
import Mathlib

namespace OMA.UnionClosed50Structure
open Finset UnionClosed
open OMA.R_UnionClosed_union_closed_variants_family_card_R1
open scoped Classical

def q1 {α : Type*} (F : Finset (Finset α)) [DecidableEq α] (i : α) : ℕ :=
  (F.filter (i ∈ ·)).card

private theorem q2 {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (hc : IsUnionClosed F) (B : Finset (Finset α)) (z4 : B ⊆ F) (hn : B.Nonempty) :
    B.biUnion id ∈ F := by
  induction B using Finset.induction_on with
  | empty => simp at hn
  | @insert X B _ ih =>
    have hx : X ∈ F := z4 (mem_insert_self ..)
    by_cases nonempty : B.Nonempty
    · rw [biUnion_insert]
      exact hc _ hx _ (ih (fun _ h => z4 (mem_insert_of_mem h)) nonempty)
    · rw [Finset.not_nonempty_iff_eq_empty.mp nonempty]
      simpa using hx

/-- Choose a union-irreducible set having a prescribed coordinate, and contained
in a prescribed upper set. If it splits as a union, one factor still qualifies. -/
private theorem q3 {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    (hc : IsUnionClosed F) {U : Finset α} (hU : U ∈ F) {x : α} (hx : x ∈ U) :
    ∃ B ∈ F, x ∈ B ∧ B ⊆ U ∧ IsUnionClosed (F.erase B) := by
  classical
  let K := F.filter (fun B => x ∈ B ∧ B ⊆ U)
  have hK : K.Nonempty := ⟨U,mem_filter.mpr ⟨hU,hx,Subset.rfl⟩⟩
  obtain ⟨B,hB,least⟩ := K.exists_min_image Finset.card hK
  obtain ⟨bF,xb,bu⟩ := mem_filter.mp hB
  refine ⟨B,bF,xb,bu,?_⟩
  intro V hV W hW
  refine mem_erase.mpr ⟨?_,hc _ (mem_erase.mp hV).2 _ (mem_erase.mp hW).2⟩
  intro eq
  have z13 (T : Finset α) (hT : T ∈ F.erase B) (tB : T ⊆ B) (xt : x ∈ T) : False := by
    have lc := least T (mem_filter.mpr ⟨(mem_erase.mp hT).2,xt,tB.trans bu⟩)
    exact (mem_erase.mp hT).1 (eq_of_subset_of_card_le tB lc)
  have z37 := mem_union.mp (eq.symm ▸ xb : x ∈ V ∪ W)
  rcases z37 with xv | xw
  · exact z13 V hV (eq ▸ subset_union_left) xv
  · exact z13 W hW (eq ▸ subset_union_right) xw

private theorem q4 {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    {B : Finset α} (hb : B ∈ F) {x : α} (hx : x ∈ B) :
    q1 (F.erase B) x = q1 F x - 1 := by
  classical
  have h : (F.erase B).filter (x ∈ ·) = (F.filter (x ∈ ·)).erase B := by
    ext; simp [and_assoc]
  exact (congrArg Finset.card h).trans (card_erase_of_mem (mem_filter.mpr ⟨hb,hx⟩))

private theorem q5 {α : Type*} [DecidableEq α] {B F : Finset (Finset α)} (z4 : B ⊆ F)
    (x : α) : q1 B x ≤ q1 F x := card_le_card (filter_subset_filter _ z4)

lemma structural : H2 := by
  classical
  intro m n hm F z11 z23 hc z25 z8 z16 z9
  change ∀ i, q1 F i ≤ n at z8
  change ∃ i, q1 F i = n at z16
  let M (i : Fin m) := (F.filter (i ∉ ·)).biUnion id
  have z5 (i : Fin m) : i ∉ M i := by
    intro hi
    obtain ⟨X,hX,hix⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hX).2 hix
  have z3 (i : Fin m) (X : Finset (Fin m)) (hX : X ∈ F) (hi : i ∉ X) : X ⊆ M i :=
    fun _ hy => mem_biUnion.mpr ⟨X,mem_filter.mpr ⟨hX,hi⟩,hy⟩
  have z0 (i : Fin m) : M i ∈ F := by
    apply q2 hc _ (filter_subset ..)
    apply card_pos.mp
    have z28 := card_filter_add_card_filter_not (s := F) (p := fun X => i ∈ X)
    change q1 F i + (F.filter (i ∉ ·)).card = F.card at z28
    have := z8 i
    omega
  have z30 : Function.Injective M := by
    intro i j eq
    apply z23
    ext X
    simp only [mem_filter]
    by_cases hX : X ∈ F
    · simp only [hX,true_and]
      constructor
      · intro hi
        by_contra hj
        exact z5 i (eq.symm ▸ z3 j X hX hj hi)
      · intro hj
        by_contra hi
        exact z5 j (eq ▸ z3 i X hX hi hj)
    · simp [hX]
  have z19 : (univ : Finset (Fin m)) ∈ F := by
    have hn : F.Nonempty := card_pos.mp (by omega)
    have h := q2 hc F (fun _ h => h) hn
    have eq : F.biUnion id = univ := by
      apply eq_univ_of_forall
      intro i
      obtain ⟨X,hX,hi⟩ := z11 i
      exact mem_biUnion.mpr ⟨X,hX,hi⟩
    rwa [eq] at h
  let G := univ.image M
  let C : Finset (Finset (Fin m)) := insert univ G
  have gc : G.card = m := by simp [G,card_image_of_injective _ z30]
  have z15 : univ ∉ G := by
    intro h
    obtain ⟨i,_,eq⟩ := mem_image.mp h
    exact z5 i (eq.symm ▸ mem_univ i)
  have z4 : C ⊆ F := by
    intro U hu
    rcases mem_insert.mp hu with rfl | h
    · exact z19
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact z0 i
  have cb : C.card = m+1 := by change (insert univ G).card = _; rw [card_insert_of_notMem z15,gc]
  have z34 : 2 ≤ n := by have := card_le_card z4; omega
  have z10 (z i : Fin m) (hz : q1 F z = n) (z2 : z ≠ i) : z ∈ M i := by
    by_contra missing
    have z12 : F.filter (z ∈ ·) ⊆ F.filter (i ∈ ·) := by
      intro X hX
      have ⟨hX,hzX⟩ := mem_filter.mp hX
      refine mem_filter.mpr ⟨hX,?_⟩
      by_contra hi
      exact missing (z3 i X hX hi hzX)
    have z26 := eq_of_subset_of_card_le z12 (show q1 F i ≤ q1 F z by rw [hz]; exact z8 i)
    exact z2 (z23 z26)
  have z7 (i : Fin m) : ¬ IsUnionClosed (F.erase (M i)) := by
    intro z1
    let E := F.erase (M i)
    have Ecard : E.card = 2*n := by change (F.erase (M i)).card = _; rw [card_erase_of_mem (z0 i),z25]; omega
    have Esub : E ⊆ F := erase_subset .. 
    have Eproper : E.card < F.card := by omega
    by_cases hi : q1 F i = n
    · obtain ⟨U,hU,iu⟩ := z11 i
      obtain ⟨B,bF,ib,_,bc⟩ := q3 hc hU iu
      have z2 : B ≠ M i := fun eq => z5 i (eq ▸ ib)
      have bE : B ∈ E := mem_erase.mpr ⟨z2,bF⟩
      let V := E.erase B
      have vc : IsUnionClosed V := by
        intro X hx Y hy
        have ⟨nx,hxE⟩ := mem_erase.mp hx
        have ⟨ny,hyE⟩ := mem_erase.mp hy
        have v1 := z1 X hxE Y hyE
        have v2 := bc X (mem_erase.mpr ⟨nx,Esub hxE⟩) Y (mem_erase.mpr ⟨ny,Esub hyE⟩)
        exact mem_erase.mpr ⟨(mem_erase.mp v2).1,v1⟩
      have z39 : V.card = 2*n-1 := by change (E.erase B).card = _; rw [card_erase_of_mem bE,Ecard]
      have nt : V ≠ {∅} := by
        intro eq
        have : V.card = 1 := by rw [eq,card_singleton]
        omega
      obtain ⟨z,hz⟩ := z9 V ((erase_subset B E).trans Esub) (by omega) nt vc
      change V.card ≤ 2*q1 V z at hz
      have vb : q1 V z ≤ q1 E z := q5 (erase_subset ..) z
      have ef : q1 E z ≤ q1 F z := q5 Esub z
      have z6 : q1 F z = n := by have := z8 z; omega
      by_cases iz : z = i
      · subst z
        have h : q1 V i = q1 E i-1 := q4 E bE ib
        omega
      · have h : q1 E z = q1 F z-1 := q4 F (z0 i) (z10 z i z6 iz)
        omega
    · have nt : E ≠ {∅} := by
        intro eq
        have : E.card = 1 := by rw [eq,card_singleton]
        omega
      obtain ⟨z,hz⟩ := z9 E Esub Eproper nt z1
      change E.card ≤ 2*q1 E z at hz
      have ef : q1 E z ≤ q1 F z := q5 Esub z
      have z6 : q1 F z = n := by have := z8 z; omega
      have z2 : z ≠ i := fun eq => hi (eq ▸ z6)
      have h : q1 E z = q1 F z-1 := q4 F (z0 i) (z10 z i z6 z2)
      omega
  let D := F \ C
  obtain ⟨y,_,highest⟩ := univ.exists_max_image (q1 D) (show (univ : Finset (Fin m)).Nonempty from ⟨⟨0,by omega⟩,mem_univ _⟩)
  have z17 (i : Fin m) (z2 : y ≠ i) : y ∈ M i := by
    by_contra absent
    have z29 (X : Finset (Fin m)) (hX : X ∈ F) (hy : y ∈ X) : i ∈ X := by
      by_contra hi
      exact absent (z3 i X hX hi hy)
    have z14 : ∃ U ∈ F, i ∈ U ∧ y ∉ U := by
      by_contra! no
      apply z2
      apply z23
      ext U
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1,z29 U h.1 h.2⟩,fun h => ⟨h.1,no U h.1 h.2⟩⟩
    obtain ⟨U,hU,iu,ny⟩ := z14
    obtain ⟨B,bF,ib,bu,bc⟩ := q3 hc hU iu
    have yb : y ∉ B := fun hy => ny (bu hy)
    have bd : B ∈ D := by
      apply mem_sdiff.mpr
      refine ⟨bF,?_⟩
      intro h
      rcases mem_insert.mp h with eq | hG
      · exact yb (eq.symm ▸ mem_univ y)
      · obtain ⟨j,_,eq⟩ := mem_image.mp hG
        exact z7 j (eq.symm ▸ bc)
    have z36 : D.filter (y ∈ ·) ⊆ D.filter (i ∈ ·) := by
      intro X hX
      obtain ⟨hD,hy⟩ := mem_filter.mp hX
      exact mem_filter.mpr ⟨hD,z29 X (mem_sdiff.mp hD).1 hy⟩
    have z31 := eq_of_subset_of_card_le z36 (highest i (mem_univ _))
    have h : B ∈ D.filter (y ∈ ·) := z31.symm ▸ (mem_filter.mpr ⟨bd,ib⟩ : B ∈ D.filter (i ∈ ·))
    exact yb (mem_filter.mp h).2
  have z32 : m ≤ q1 C y := by
    let J := (univ.erase y).image M
    have z21 : J ⊆ G := image_subset_image (erase_subset ..)
    have z20 : J.card = m-1 := by
      change ((univ.erase y).image M).card = _
      rw [card_image_of_injective _ z30,card_erase_of_mem (mem_univ y),card_univ,Fintype.card_fin]
    have z33 : insert univ J ⊆ C.filter (y ∈ ·) := by
      intro X hX
      rcases mem_insert.mp hX with rfl | hj
      · exact mem_filter.mpr ⟨mem_insert_self ..,mem_univ _⟩
      · obtain ⟨i,hi,eq⟩ := mem_image.mp hj
        exact mem_filter.mpr ⟨mem_insert_of_mem (z21 hj),eq ▸ z17 i (mem_erase.mp hi).1.symm⟩
    have z27 := card_le_card z33
    have nj : univ ∉ J := fun h => z15 (z21 h)
    rw [card_insert_of_notMem nj,z20] at z27
    change m ≤ (C.filter (y ∈ ·)).card
    omega
  have z18 : q1 D y + q1 C y = q1 F y := by
    have eq : D.filter (y ∈ ·) = (F.filter (y ∈ ·)) \ (C.filter (y ∈ ·)) := by
      ext; simp [D]; tauto
    exact (congrArg (· + q1 C y) (congrArg Finset.card eq)).trans
      (card_sdiff_add_card_eq_card (filter_subset_filter _ z4))
  have z38 := z8 y
  obtain ⟨x,hx⟩ := z16
  refine ⟨x,hx,C,z4,by omega,?_,?_⟩
  · have z24 : (F.filter (x ∉ ·)) ∩ C ⊆ {M x} := by
      intro X hX
      obtain ⟨z35,hC⟩ := mem_inter.mp hX
      have z22 := (mem_filter.mp z35).2
      rcases mem_insert.mp hC with rfl | hG
      · exact (z22 (mem_univ _)).elim
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hG
        by_cases eq : x = i
        · simp [eq]
        · exact (z22 (z10 x i hx eq)).elim
    simpa using card_le_card z24
  · intro z
    have h := highest z (mem_univ _)
    change q1 D z ≤ n-m
    omega

end OMA.UnionClosed50Structure

theorem OMA.solution : OMA.R_UnionClosed_union_closed_variants_family_card_R1.H2 :=
  OMA.UnionClosed50Structure.structural
