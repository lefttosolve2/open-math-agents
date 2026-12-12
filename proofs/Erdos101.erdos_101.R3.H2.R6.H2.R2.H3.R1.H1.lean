import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H3_R1

-- Credit: @NathanNT
open Finset EuclideanGeometry

namespace SecantClasses
private abbrev Line := AffineSubspace ℝ ℝ²

-- For each line prescribe colors on at most sixteen anchors.
-- Overwriting those positions loses at most 4^16 choices.
private lemma color (A : Finset ℝ²) (K : Finset Line)
    (D : Line → Finset ℝ²) (t : Line → ℝ² → Fin 4)
    (sub : ∀ L ∈ K, D L ⊆ A) (small : ∀ L ∈ K, (D L).card ≤ 16) :
    ∃ (c : ℝ² → Fin 4) (F : Finset Line), F ⊆ K ∧ K.card ≤ 4 ^ 16 * F.card ∧
      ∀ L ∈ F, ∀ a ∈ D L, c a = t L a := by
  classical
  let C := ↥A → Fin 4
  let P := (univ : Finset C)
  let ext (c : C) (a : ℝ²) : Fin 4 := if ha : a ∈ A then c ⟨a,ha⟩ else 0
  let hit (L : Line) (c : C) := ∀ a ∈ D L, ext c a = t L a
  let G (c : C) := K.filter fun L => hit L c
  have count (L : Line) (hL : L ∈ K) : P.card ≤ 4 ^ 16 * (P.filter (hit L)).card := by
    let V := (univ : Finset (↥(D L) → Fin 4))
    have hv : V.card ≤ 4 ^ 16 := by
      simp only [V,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
      exact Nat.pow_le_pow_right (by decide) (small _ hL)
    let patch (c : C) : C := fun a => if a.val ∈ D L then t L a.val else c a
    let rest (c : C) := fun a : ↥(D L) => ext c a.val
    refine le_trans ?_ (Nat.mul_le_mul_right _ hv)
    rw [← card_product]
    refine card_le_card_of_injOn (fun c => (rest c,patch c)) ?_ ?_
    · intro c _
      refine mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      intro a ha
      simp [ext,sub L hL ha,patch,ha]
    intro c _ c' _ he
    obtain ⟨hr,hp⟩ := Prod.mk.inj he
    funext a
    by_cases h : a.val ∈ D L
    · simpa [rest,ext,a.property] using congrFun hr ⟨a.val,h⟩
    simpa [patch,h] using congrFun hp a
  have hp : P.Nonempty := ⟨fun _ => 0,mem_univ _⟩
  obtain ⟨c,hc,hm⟩ := exists_max_image P (fun c => (G c).card) hp
  refine ⟨ext c,G c,filter_subset _ _,?_,fun _ h => (mem_filter.mp h).2⟩
  have swap : (∑ L ∈ K, (P.filter (hit L)).card) = ∑ c ∈ P, (G c).card := by
    simp only [G,card_filter]
    rw [sum_comm]
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hp)
  calc
    _ = ∑ _L ∈ K, P.card := by simp [mul_comm]
    _ ≤ ∑ L ∈ K, 4 ^ 16 * (P.filter (hit L)).card := sum_le_sum count
    _ = 4 ^ 16 * ∑ c ∈ P, (G c).card := by rw [← mul_sum,swap]
    _ ≤ 4 ^ 16 * ∑ _c ∈ P, (G c).card := Nat.mul_le_mul_left _ (sum_le_sum hm)
    _ = _ := by simp [mul_left_comm]

-- A cover of bounded multiplicity will be used twice for the discarded lines.
private lemma cover {α β : Type} [DecidableEq β] (T : Finset α) (U : α → Finset β) (m : ℕ)
    (h : ∀ a ∈ T, (U a).card ≤ m) : (T.biUnion U).card ≤ T.card * m := by
  refine card_biUnion_le.trans ((sum_le_sum h).trans ?_)
  simp

private def generates (z : ℝ²) (W : Finset ℝ²) :=
  ∃ a ∈ W, ∃ b ∈ W, ∃ c ∈ W, ∃ e ∈ W,
    a ≠ b ∧ c ≠ e ∧ line[ℝ,a,b] ≠ line[ℝ,c,e] ∧
      z ∈ line[ℝ,a,b] ∧ z ∈ line[ℝ,c,e]

private lemma cert (z : ℝ²) (A : Finset ℝ²) (h : generates z A) :
    ∃ U ⊆ A, U.card ≤ 4 ∧ generates z U ∧
      ∀ p ∈ U, ∃ q ∈ A, z ∈ line[ℝ,p,q] := by
  classical
  obtain ⟨a,ha,b,hb,c,hc,e,he,hab,hce,hne,h₁,h₂⟩ := h
  refine ⟨{a,b,c,e},insert_subset ha (insert_subset hb (insert_subset hc (singleton_subset_iff.mpr he))),?_,?_,?_⟩
  · have h' := card_insert_le a ({b,c,e} : Finset ℝ²)
    have h'' := card_insert_le b ({c,e} : Finset ℝ²)
    have h''' := card_insert_le c ({e} : Finset ℝ²)
    rw [card_singleton] at h'''
    omega
  · exact ⟨a,by simp,b,by simp,c,by simp,e,by simp,hab,hce,hne,h₁,h₂⟩
  intro p hp
  simp only [mem_insert,mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨b,hb,h₁⟩
  · exact ⟨a,ha,by rw [Set.pair_comm]; exact h₁⟩
  · exact ⟨e,he,h₂⟩
  exact ⟨c,hc,by rw [Set.pair_comm]; exact h₂⟩

open scoped Classical in
private lemma cap (S : Finset ℝ²) (h5 : NonCollinearFor 5 (S : Set ℝ²)) (p q : ℝ²) :
    (S.filter fun z => z ∈ line[ℝ,p,q]).card ≤ 4 := by
  by_contra! h
  obtain ⟨D,hD,hc⟩ := exists_subset_card_eq (show 5 ≤ _ from h)
  apply h5 ↑D (show D ⊆ S from hD.trans (filter_subset _ _)) (finite_toSet D)
    (by rw [Set.ncard_coe_finset,hc])
  have hl : (D : Set ℝ²) ⊆ (line[ℝ,p,q] : Set ℝ²) :=
    fun _ hz => (mem_filter.mp (hD hz)).2
  apply Collinear.subset hl
  rw [collinear_iff_finrank_le_one,← direction_affineSpan,AffineSubspace.affineSpan_coe,
    direction_affineSpan]
  exact (collinear_pair ℝ p q).finrank_le_one

private lemma four (S : Finset ℝ²) (L : Line) (hl : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    ∃ x : Fin 4 → ℝ², Function.Injective x ∧ ∀ i, x i ∈ S ∧ x i ∈ L := by
  classical
  let V := S.filter fun z => z ∈ L
  have hh := hl.2
  have he : ((L : Set ℝ²) ∩ ↑S) = (V : Set ℝ²) := by
    ext x
    simp [V,and_comm]
  rw [he,Set.ncard_coe_finset] at hh
  let e := (Fintype.equivFinOfCardEq (α := ↥V) (by rwa [Fintype.card_coe] : Fintype.card ↥V = 4)).symm
  exact ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,
    fun i => mem_filter.mp (e i).property⟩

private lemma through {U : Finset ℝ²} {L : Line} (hl : L ∈ linesWithPointsFor 4 (U : Set ℝ²))
    {x y : ℝ²} (hx : x ∈ L) (hy : y ∈ L) (hn : x ≠ y) : line[ℝ,x,y] = L := by
  obtain ⟨a,_,b,_,_,he⟩ := hl.1
  rw [← he] at hx hy ⊢
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hn

end SecantClasses
open SecantClasses

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H3_R1.H1 := by
  classical
  refine ⟨4 ^ 16,by decide,?_⟩
  intro S A J _ h5 hgen hj
  let W := S \ A
  have hc (z : ℝ²) (hz : z ∈ W) := cert z A
    ((hgen z (mem_sdiff.mp hz).1).resolve_left (mem_sdiff.mp hz).2)
  choose! U hU h4 gen incidence using hc
  -- For a fixed anchor, every cell containing it lies on a secant to some other anchor.
  let R (p : ℝ²) := W.filter fun z => p ∈ U z
  have hR (p : ℝ²) : (R p).card ≤ A.card * 4 := by
    let V (q : ℝ²) := S.filter fun z => z ∈ line[ℝ,p,q]
    refine le_trans (card_le_card ?_) (cover A V 4 (fun q _ => cap S h5 p q))
    intro z hz
    obtain ⟨hz,hp⟩ := mem_filter.mp hz
    obtain ⟨q,hq,hl⟩ := incidence z hz p hp
    exact mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨(mem_sdiff.mp hz).1,hl⟩⟩
  let V (z : ℝ²) := (U z).biUnion R
  let Y (z : ℝ²) := (V z).image fun w => line[ℝ,z,w]
  have hY (z : ℝ²) (hz : z ∈ W) : (Y z).card ≤ 4 * (A.card * 4) :=
    card_image_le.trans ((cover (U z) R _ (fun p _ => hR p)).trans
      (Nat.mul_le_mul_right _ (h4 z hz)))
  let X := (A ×ˢ S).image fun z => line[ℝ,z.1,z.2]
  let bad := X ∪ W.biUnion Y
  have bound : bad.card ≤ 4 ^ 16 * A.card * S.card := by
    have hx : X.card ≤ A.card * S.card := card_image_le.trans_eq (card_product A S)
    have hw : W.card ≤ S.card := card_le_card sdiff_subset
    have hy := (cover W Y _ hY).trans (Nat.mul_le_mul_right _ hw)
    refine (card_union_le _ _).trans ((Nat.add_le_add hx hy).trans ?_)
    nlinarith
  let K := J \ bad
  have hj' (L : Line) (hl : L ∈ K) := hj (mem_sdiff.mp hl).1
  choose! x inj mem using fun L hl => four S L (hj' L hl)
  have nonanchor (L : Line) (hl : L ∈ K) (i : Fin 4) : x L i ∈ W := by
    refine mem_sdiff.mpr ⟨(mem L hl i).1,?_⟩
    intro h
    obtain ⟨j,hj₀⟩ := exists_ne i
    have he := through (hj' L hl) (mem L hl i).2 (mem L hl j).2 ((inj L hl).ne hj₀.symm)
    exact (mem_sdiff.mp hl).2 (mem_union.mpr (.inl
      (mem_image.mpr ⟨(x L i,x L j),mem_product.mpr ⟨h,(mem L hl j).1⟩,he⟩)))
  have unique (L : Line) (hl : L ∈ K) (p : ℝ²) {i j : Fin 4}
      (hi : p ∈ U (x L i)) (hj₂ : p ∈ U (x L j)) : i = j := by
    by_contra hn
    have he := through (hj' L hl) (mem L hl i).2 (mem L hl j).2 ((inj L hl).ne hn)
    have hv : x L j ∈ V (x L i) := mem_biUnion.mpr
      ⟨p,hi,mem_filter.mpr ⟨nonanchor L hl j,hj₂⟩⟩
    exact (mem_sdiff.mp hl).2 (mem_union.mpr (.inr (mem_biUnion.mpr
      ⟨x L i,nonanchor L hl i,mem_image.mpr ⟨x L j,hv,he⟩⟩)))
  let D (L : Line) := univ.biUnion fun i => U (x L i)
  have sub (L : Line) (hl : L ∈ K) : D L ⊆ A := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    exact hU _ (nonanchor L hl i) hi
  have small (L : Line) (hl : L ∈ K) : (D L).card ≤ 16 := by
    refine le_trans (cover univ (fun i => U (x L i)) 4 (fun i _ => h4 _ (nonanchor L hl i))) ?_
    simp
  let t (L : Line) (p : ℝ²) : Fin 4 :=
    if h : ∃ i, p ∈ U (x L i) then h.choose else 0
  obtain ⟨c,F,hF,large,hit⟩ := color A K D t sub small
  let B (i : Fin 4) := A.filter fun p => c p = i
  refine ⟨B,fun _ => filter_subset _ _,?_,F,hF.trans sdiff_subset,?_,?_⟩
  · intro i j h
    exact disjoint_left.mpr fun _ hi hj₁ =>
      h ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj₁).2)
  · have le : J.card ≤ K.card + bad.card := by
      have h : J ⊆ K ∪ bad := by
        intro L hl
        by_cases e : L ∈ bad
        · exact mem_union_right _ e
        exact mem_union_left _ (mem_sdiff.mpr ⟨hl,e⟩)
      exact (card_le_card h).trans (card_union_le _ _)
    exact le.trans (Nat.add_le_add large bound)
  intro L hl
  have hL := hF hl
  refine ⟨x L,inj L hL,?_⟩
  intro i
  have hz := nonanchor L hL i
  have inside : U (x L i) ⊆ B i := by
    intro p hp
    refine mem_filter.mpr ⟨hU _ hz hp,?_⟩
    rw [hit L hl p (mem_biUnion.mpr ⟨i,mem_univ _,hp⟩)]
    have hi : ∃ j, p ∈ U (x L j) := ⟨i,hp⟩
    unfold t
    rw [dif_pos hi]
    exact unique L hL p hi.choose_spec hp
  obtain ⟨a,ha,b,hb,u,hu,v,hv,rest⟩ := gen _ hz
  exact ⟨(mem L hL i).1,(mem L hL i).2,a,inside ha,b,inside hb,u,inside hu,v,inside hv,rest⟩
