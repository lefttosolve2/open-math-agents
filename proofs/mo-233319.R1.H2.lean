import OMAReductions.R_mo_233319_R1

namespace UnionClosedCompression
open Finset OMA.S_mo_233319

/-- To test a proposed threshold s, s chosen large members require ks
size witnesses and at most s² distinguishing coordinates. -/
theorem finite_check (c k s : ℕ) (hc : 0 < c)
    (test : ∀ F ∈ ((range (s*(k+s))).powerset).powerset,
      (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → s ≤ (F.filter fun A => k ≤ A.card).card →
      ∃ T ⊆ F, T.card = c ∧ ∃ S : Finset ℕ, k ≤ S.card ∧ ∀ A ∈ T, S ⊆ A) :
    Works c k s := by
  classical
  intro F closed many
  obtain ⟨T,hT,sz⟩ := exists_subset_card_eq many
  have large (A : ↥T) : k ≤ A.val.card := (mem_filter.mp (hT A.property)).2
  choose marks subs sizes using fun A : ↥T => exists_subset_card_eq (large A)
  let sep (ab : ↥T × ↥T) := if h : (ab.1.val \ ab.2.val).Nonempty then (ab.1.val \ ab.2.val).min' h else 0
  have mark (A B : ↥T) (hne : ¬ A.val ⊆ B.val) :
      sep (A,B) ∈ A.val \ B.val := by
    have non := sdiff_nonempty.mpr hne
    simpa only [sep, dif_pos non] using (min'_mem _ non)
  let U := (univ.biUnion marks) ∪ (univ.image sep)
  have bound : U.card ≤ s*(k+s) := by
    have hparts := @card_biUnion_le _ _ _ (univ : Finset ↥T) marks
    have hpair := card_image_le (s := univ) (f := sep)
    have hu := card_union_le (univ.biUnion marks) (univ.image sep)
    change (univ.biUnion marks ∪ univ.image sep).card ≤ _ 
    have hsum : (univ.biUnion marks).card ≤ s * k := hparts.trans_eq (by simp [sizes,sz])
    have hp : (univ.image sep).card ≤ s*s := hpair.trans_eq (by simp [sz])
    exact hu.trans ((Nat.add_le_add hsum hp).trans_eq (Nat.mul_add s k s).symm)
  let num (x : ℕ) := if h : x ∈ U then ((Fintype.equivFin ↥U) ⟨x,h⟩).val else 0
  have nu : Set.InjOn num (↑U : Set ℕ) := by
    intro x hx y hy eq
    simp only [num, dif_pos (show x ∈ U from hx), dif_pos (show y ∈ U from hy)] at eq
    exact congrArg Subtype.val ((Fintype.equivFin ↥U).injective (Fin.ext eq))
  let pr (A : Finset ℕ) := (U ∩ A).image num
  have has (x : ℕ) (hx : x ∈ U) (A : Finset ℕ) : num x ∈ pr A ↔ x ∈ A := by
    constructor
    · intro h
      obtain ⟨y,hy,he⟩ := mem_image.mp h
      exact nu (mem_inter.mp hy).1 hx he ▸ (mem_inter.mp hy).2
    · exact fun h => mem_image_of_mem _ (mem_inter.mpr ⟨hx,h⟩)
  have separates : Set.InjOn pr (↑T : Set (Finset ℕ)) := by
    intro A ha B hb eq
    have forward (X Y : ↥T) (hh : pr X.val = pr Y.val) : X.val ⊆ Y.val := by
      by_contra bad
      have xy := mem_sdiff.mp (mark X Y bad)
      have xu : sep (X,Y) ∈ U := mem_union_right _ (mem_image_of_mem _ (mem_univ _))
      exact xy.2 ((has _ xu Y.val).mp (hh ▸ (has _ xu X.val).mpr xy.1))
    exact Subset.antisymm (forward ⟨_,ha⟩ ⟨_,hb⟩ eq) (forward ⟨_,hb⟩ ⟨_,ha⟩ eq.symm)
  let G := F.image pr
  have ground : G ∈ ((range (s*(k+s))).powerset).powerset := by
    apply mem_powerset.mpr
    intro D hD
    obtain ⟨A,_,rfl⟩ := mem_image.mp hD
    apply mem_powerset.mpr
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    have xu := (mem_inter.mp hx).1
    apply mem_range.mpr
    simpa only [num,dif_pos xu,Fintype.card_coe] using
      lt_of_lt_of_le (((Fintype.equivFin ↥U) ⟨x,xu⟩).isLt) (by simpa using bound)
  have cl : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G := by
    rintro _ ha _ hb
    obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨A ∪ B,closed _ hA _ hB,by simp [pr,inter_union_distrib_left,image_union]⟩
  have incl : T.image pr ⊆ G.filter (fun A => k ≤ A.card) := by
    intro D hD
    obtain ⟨A,hA,rfl⟩ := mem_image.mp hD
    let a : ↥T := ⟨A,hA⟩
    have mu : marks a ⊆ U := fun x hx => mem_union_left _ (mem_biUnion.mpr ⟨a,mem_univ _,hx⟩)
    have msub := subset_inter mu (subs a)
    have cnt := card_le_card msub
    have ce : (pr A).card = (U ∩ A).card := card_image_of_injOn (nu.mono (by exact inter_subset_left))
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp (hT hA)).1,
      (sizes a) ▸ (ce ▸ cnt)⟩
  have enough := card_le_card incl
  rw [card_image_of_injOn separates,sz] at enough
  obtain ⟨D,hD,dc,S,hS,shared⟩ := test G ground cl enough
  have reps (B : ↥D) : ∃ A ∈ F, pr A=B.val := mem_image.mp (hD B.property)
  choose rep repmem repr using reps
  let E := univ.image rep
  have subEF : E ⊆ F := by rintro A h; obtain ⟨B,_,rfl⟩ := mem_image.mp h; exact repmem B
  have repinj : Function.Injective rep := by
    intro a b h
    exact Subtype.ext ((repr a).symm.trans ((congrArg pr h).trans (repr b)))
  have ec : E.card=c := by simp [E,card_image_of_injective _ repinj,dc]
  let V := U.filter fun x => num x ∈ S
  have sur : S ⊆ V.image num := by
    obtain ⟨B,hB⟩ := card_pos.mp (by omega : 0 < D.card)
    intro y hy
    have m := shared B hB hy
    change y ∈ (⟨B,hB⟩ : ↥D).val at m
    rw [← repr ⟨B,hB⟩] at m
    obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    exact mem_image_of_mem _ (mem_filter.mpr ⟨(mem_inter.mp hx).1,hy⟩)
  refine ⟨E,subEF,ec,V,hS.trans ((card_le_card sur).trans card_image_le),?_⟩
  intro A hA x hx
  obtain ⟨B,_,rfl⟩ := mem_image.mp hA
  have facts := mem_filter.mp hx
  apply (has x facts.1 _).mp
  rw [repr]
  exact shared _ B.property facts.2

end UnionClosedCompression

theorem OMA.solution : OMA.R_mo_233319_R1.H2 := UnionClosedCompression.finite_check
