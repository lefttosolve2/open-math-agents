import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib


/-! Two-pivot extraction for four-point blocks. Problem and counting plan by
@bennybuoy (#75910). The triangle packing adapts the selected-triangle argument
from Erdos101.erdos_101.R3.H2.R2.H2.R1 and uses Mathlib triangle removal. -/
open Finset SimpleGraph
namespace Blocks75910
open scoped Classical

theorem many {α β : Type} [Fintype α] [DecidableEq α] (C : Finset β)
    (B : β → Finset α) (G : SimpleGraph α) [DecidableRel G.Adj] (ε : ℝ)
    (dense : ε * (Fintype.card α : ℝ)^2 ≤ C.card)
    (size : ∀ i ∈ C, (B i).card = 4)
    (complete : ∀ i ∈ C, (B i : Set α).Pairwise G.Adj)
    (linear : ∀ i ∈ C, ∀ j ∈ C, ∀ x ∈ B i, ∀ y ∈ B i,
      x ≠ y → x ∈ B j → y ∈ B j → i = j) :
    triangleRemovalBound ε * (Fintype.card α : ℝ)^3 ≤ (G.cliqueFinset 3).card := by
  classical
  choose triangle sub size3 using fun i : C => exists_subset_card_eq
    (show 3 ≤ (B i.val).card by rw [size _ i.prop]; decide)
  have common {i j : C} {x y : α} (hx : x ∈ triangle i) (hy : y ∈ triangle i)
      (hx' : x ∈ triangle j) (hy' : y ∈ triangle j) (ne : x ≠ y) : i = j :=
    Subtype.ext (linear _ i.prop _ j.prop _ (sub i hx) _ (sub i hy) ne (sub j hx') (sub j hy'))
  have inject : Function.Injective triangle := by
    intro i j eq
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (show 1 < (triangle i).card by rw [size3]; decide)
    exact common hx hy (eq ▸ hx) (eq ▸ hy) ne
  apply FarFromTriangleFree.le_card_cliqueFinset
  apply farFromTriangleFree_of_disjoint_triangles (univ.image triangle)
  · intro A hA
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    exact mem_cliqueFinset_iff.mpr ⟨fun _ hx _ hy ne => complete _ i.prop (sub i hx) (sub i hy) ne,size3 i⟩
  · intro A hA D hD ne x hx y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hA
    obtain ⟨j,_,rfl⟩ := mem_image.mp hD
    by_contra h
    exact ne (congrArg triangle (common hx.1 hy.1 hx.2 hy.2 h))
  · simpa [card_image_of_injective _ inject] using dense
end Blocks75910
namespace Blocks75910
open Finset SimpleGraph
open scoped Classical

private theorem extract {α β : Type} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (E : Finset β) (D : β → Finset α) (t : ℝ)
    (hn : 0 < (U.card : ℝ)) (ht : 0 < t)
    (lim : 2 ≤ t^2 * U.card)
    (sub : ∀ e ∈ E, D e ⊆ U) (size : E.card ≤ U.card^2)
    (density : t * (U.card : ℝ)^3 ≤ ∑ e ∈ E, ((D e).card : ℝ)) :
    ∃ k ∈ U.offDiag, t^2 / 2 * (U.card : ℝ)^2 ≤
       (E.filter (fun e => k.1 ∈ D e ∧ k.2 ∈ D e)).card := by
  classical
  let n : ℝ := U.card
  let d := fun e => ((D e).card : ℝ)
  have hsize : (E.card : ℝ) ≤ n^2 := by dsimp [n]; exact_mod_cast size
  have cs := sq_sum_le_card_mul_sum_sq (s := E) (f := d)
  have ss : t^2 * n^4 ≤ ∑ e ∈ E, d e ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hsize (show 0 ≤ ∑ e ∈ E, d e ^ 2 by positivity)
    have h' := pow_le_pow_left₀ (show 0 ≤ t*n^3 by positivity) density 2
    apply le_of_mul_le_mul_left (a := n^2) _ (by positivity)
    nlinarith only [h'.trans (cs.trans h)]
  have sd : ∑ e ∈ E, d e ≤ n^3 := calc
    _ ≤ ∑ _e ∈ E, n := sum_le_sum fun e he => by dsimp [d,n]; exact_mod_cast card_le_card (sub e he)
    _ = (E.card : ℝ)*n := by simp
    _ ≤ n^2*n := mul_le_mul_of_nonneg_right hsize hn.le
    _ = _ := by ring
  let F := fun k : α × α => E.filter (fun e => k.1 ∈ D e ∧ k.2 ∈ D e)
  have swap : ∑ e ∈ E, (D e).offDiag.card = ∑ k ∈ U.offDiag, (F k).card := by
    have h := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := E) (t := U.offDiag) (fun e (k : α × α) => k.1 ∈ D e ∧ k.2 ∈ D e)
    refine Eq.trans (sum_congr rfl fun e he => congrArg card ?_) h
    ext k
    simp only [bipartiteAbove,mem_filter,mem_offDiag]
    constructor
    · rintro ⟨a,b,c⟩
      exact ⟨⟨sub e he a,sub e he b,c⟩,a,b⟩
    · rintro ⟨⟨_,_,c⟩,a,b⟩
      exact ⟨a,b,c⟩
  have ident (e) : d e ^ 2 = ((D e).offDiag.card : ℝ) + d e := by
    have h := offDiag_card (s := D e)
    have le : (D e).card ≤ (D e).card * (D e).card := Nat.le_mul_self _
    have eqn : (D e).card ^ 2 = (D e).offDiag.card + (D e).card := by rw [h,pow_two]; omega
    dsimp [d]; exact_mod_cast eqn
  have sums : (∑ e ∈ E, d e ^ 2) = (∑ k ∈ U.offDiag, ((F k).card : ℝ)) + ∑ e ∈ E, d e := by
    simp_rw [ident, sum_add_distrib]
    congr 1
    exact_mod_cast swap
  have off : U.offDiag.card ≤ U.card^2 := by rw [offDiag_card,pow_two]; omega
  by_contra! no
  have ub : ∑ k ∈ U.offDiag, ((F k).card : ℝ) ≤ (U.offDiag.card : ℝ)*(t^2/2*n^2) := by
    simpa using (sum_le_sum (s := U.offDiag) (g := fun _ => t^2/2*n^2) fun k hk => (no k hk).le)
  have nn : 0 < n := hn
  have hlim : 2 ≤ t^2*n := lim
  have strict : ∑ k ∈ U.offDiag, ((F k).card : ℝ) < n^2*(t^2/2*n^2) := by
    by_cases hnon : U.offDiag.Nonempty
    · apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (show (U.offDiag.card : ℝ) ≤ n^2 by dsimp [n]; exact_mod_cast off) (by positivity))
      simpa using sum_lt_sum_of_nonempty hnon (fun k hk => no k hk)
    · simp [not_nonempty_iff_eq_empty.mp hnon]; positivity
  nlinarith only [ss, sums, sd, strict, mul_nonneg (sub_nonneg.mpr hlim) (show 0 ≤ n^3 by positivity)]
end Blocks75910
namespace Blocks75910
open Finset SimpleGraph
open scoped Classical

private theorem avoid {α β : Type} [DecidableEq α] [DecidableEq β] (U : Finset α) (C : Finset β)
    (B : β → Finset α) (hB : ∀ i ∈ C, B i ⊆ U ∧ (B i).card = 4)
    (lin : ∀ i ∈ C, ∀ j ∈ C, ∀ x ∈ B i, ∀ y ∈ B i, x ≠ y → x ∈ B j → y ∈ B j → i=j)
    (T : Finset α) : (C.filter (fun i => ¬Disjoint (B i) T)).card ≤ T.card * U.card := by
  classical
  let hits := fun x => C.filter (fun i => x ∈ B i)
  have each x : (hits x).card ≤ U.card := by
    have partner (i) (hi : i ∈ hits x) : ∃ y ∈ B i, y ≠ x := by
      obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp (show 1 < (B i).card by rw [(hB _ (mem_filter.mp hi).1).2]; decide)
      by_cases eq : y = x
      · exact ⟨z,hz,eq ▸ ne.symm⟩
      · exact ⟨y,hy,eq⟩
    let : Nonempty α := ⟨x⟩
    choose! f hf hn using partner
    apply card_le_card_of_injOn f (fun i hi => (hB _ (mem_filter.mp hi).1).1 (hf i hi))
    intro i hi j hj eq
    exact lin _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1 _ (hf i hi) _
      (mem_filter.mp hi).2 (hn i hi) (eq ▸ hf j hj) (mem_filter.mp hj).2
  apply (card_le_card (t := T.biUnion hits) ?_).trans (card_biUnion_le_card_mul _ _ _ (fun x _ => each x))
  intro i hi
  obtain ⟨x,hx,ht⟩ := not_disjoint_iff.mp (mem_filter.mp hi).2
  exact mem_biUnion.mpr ⟨x,ht,mem_filter.mpr ⟨(mem_filter.mp hi).1,hx⟩⟩

end Blocks75910


open Finset SimpleGraph Blocks75910
open scoped Classical
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1.H1 := by
  classical
  intro ε hε
  let t := triangleRemovalBound ε
  have ht : 0 < t := triangleRemovalBound_pos hε
  obtain ⟨N,hN⟩ := exists_nat_gt (256/t^2)
  refine ⟨t^2/64,by positivity,N,?_⟩
  intro α β _ _ U C B hn dense hB lin
  let n : ℝ := U.card
  have lim : 256 < t^2*n := by
    have h := (div_lt_iff₀ (sq_pos_of_pos ht)).mp (hN.trans_le (by exact_mod_cast hn : (N:ℝ) ≤ U.card))
    simpa [n,mul_comm] using h
  have pos : 0 < n := by by_contra! h; nlinarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) h]
  let adj := fun x y => x ≠ y ∧ ∃ i ∈ C, x ∈ B i ∧ y ∈ B i
  have symm {x y} (h : adj x y) : adj y x := by
    obtain ⟨ne,i,hi,hx,hy⟩ := h
    exact ⟨ne.symm,i,hi,hy,hx⟩
  let G : SimpleGraph U := {Adj := fun x y => adj x.val y.val, symm := ⟨fun _ _ h => symm h⟩,
                             loopless := ⟨fun _ h => h.1 rfl⟩}
  let b := fun i => (B i).subtype (· ∈ U)
  have tri := many C b G ε (by simpa using dense)
    (fun i hi => by simpa [b,card_subtype,filter_eq_self.mpr (hB i hi).1] using (hB i hi).2)
    (fun i hi x hx y hy ne => ⟨Subtype.val_injective.ne ne,i,hi,mem_subtype.mp hx,mem_subtype.mp hy⟩)
    (fun i hi j hj x hx y hy ne hxx hyy => lin i hi j hj _ (mem_subtype.mp hx) _ (mem_subtype.mp hy)
      (Subtype.val_injective.ne ne) (mem_subtype.mp hxx) (mem_subtype.mp hyy))
  let E := (U ×ˢ U).filter (fun e => adj e.1 e.2)
  let D := fun e : α × α => U.filter (fun z => adj z e.1 ∧ adj z e.2)
  let triples := E.biUnion (fun e => (D e).image (fun z => ({e.1,e.2,z} : Finset α)))
  let down := fun A : Finset U => A.map (Function.Embedding.subtype _)
  have downinj : Function.Injective down := Finset.map_injective _
  have bound : (G.cliqueFinset 3).card ≤ ∑ e ∈ E, (D e).card := calc
    _ ≤ triples.card := by
      apply card_le_card_of_injOn down _ downinj.injOn
      intro A hA
      obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp hA)
      apply mem_biUnion.mpr
      refine ⟨(x.val,y.val),mem_filter.mpr ⟨mem_product.mpr ⟨x.prop,y.prop⟩,xy⟩,mem_image.mpr ?_⟩
      exact ⟨z.val,mem_filter.mpr ⟨z.prop,symm xz,symm yz⟩,by simp [down]⟩
    _ ≤ _ := card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  have edgecap : E.card ≤ U.card^2 := by simpa [pow_two] using card_filter_le (s := U ×ˢ U) (fun e => adj e.1 e.2)
  obtain ⟨k,hk,rich⟩ := Blocks75910.extract U E D t pos ht (by change 2 ≤ t^2*n; linarith)
    (fun _ _ => filter_subset ..) edgecap (by
      have hb : ((G.cliqueFinset 3).card : ℝ) ≤ ∑ e ∈ E, ((D e).card : ℝ) := by exact_mod_cast bound
      exact (by simpa [t] using tri : t*(U.card:ℝ)^3 ≤ _).trans hb)
  obtain ⟨kp,kq,ne⟩ := mem_offDiag.mp hk
  refine ⟨k.1,kp,k.2,kq,ne,?_⟩
  intro T hT
  let good := fun i => 2 ≤ ((B i).filter (fun x => adj k.1 x ∧ adj k.2 x)).card
  let J := C.filter good
  let F := E.filter (fun e => k.1 ∈ D e ∧ k.2 ∈ D e)
  have pairs : F ⊆ J.biUnion (fun i => (B i) ×ˢ (B i)) := by
    intro e he
    obtain ⟨he,hp,hq⟩ := mem_filter.mp he
    obtain ⟨neq,i,hi,hx,hy⟩ := (mem_filter.mp he).2
    apply mem_biUnion.mpr
    refine ⟨i,mem_filter.mpr ⟨hi,?_⟩,mem_product.mpr ⟨hx,hy⟩⟩
    apply one_lt_card.mpr
    exact ⟨e.1,mem_filter.mpr ⟨hx,(mem_filter.mp hp).2.1,(mem_filter.mp hq).2.1⟩,
      e.2,mem_filter.mpr ⟨hy,(mem_filter.mp hp).2.2,(mem_filter.mp hq).2.2⟩,neq⟩
  have fc : F.card ≤ J.card * 16 := (card_le_card pairs).trans
    (card_biUnion_le_card_mul _ _ _ (fun i hi => by simp [(hB i (mem_filter.mp hi).1).2]))
  let K := C.filter (fun i => Disjoint (B i) T ∧ good i)
  have js : J ⊆ K ∪ C.filter (fun i => ¬Disjoint (B i) T) := by
    intro i hi
    obtain ⟨hc,hg⟩ := mem_filter.mp hi
    by_cases hh : Disjoint (B i) T
    · exact mem_union_left _ (mem_filter.mpr ⟨hc,hh,hg⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hc,hh⟩)
  have jb : J.card ≤ K.card + 4*U.card := (card_le_card js).trans
    ((card_union_le ..).trans (Nat.add_le_add_left ((Blocks75910.avoid U C B hB lin T).trans (Nat.mul_le_mul_right _ hT)) _))
  have hfc : (F.card:ℝ) ≤ J.card * (16:ℝ) := by exact_mod_cast fc
  have hjb : (J.card:ℝ) ≤ K.card + 4*n := by dsimp [n]; exact_mod_cast jb
  change t^2/64*n^2 ≤ (K.card:ℝ)
  change t^2/2*n^2 ≤ (F.card:ℝ) at rich
  nlinarith [mul_nonneg (sub_nonneg.mpr lim.le) pos.le]
