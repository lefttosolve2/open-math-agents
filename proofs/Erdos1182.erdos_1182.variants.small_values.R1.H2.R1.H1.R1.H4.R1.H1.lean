import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1
import Mathlib

open Finset SimpleGraph
open scoped Classical

namespace ElevenEmbedding

abbrev V := Fin 21
abbrev W := Fin 11
abbrev mask := (158495020111019088292975255562 : Nat)
def allowed (i j : W) : Bool :=
  mask.testBit ((min i j).val * 11 + (max i j).val)

def endpoint (k : Fin 5) (b : Bool) : W :=
  if b then (![2,4,0,6,8] : Fin 5 → W) k
  else (![1,5,3,7,9] : Fin 5 → W) k

private theorem endpoints_inj : Function.Injective (fun p : Fin 5 × Bool => endpoint p.1 p.2) := by
  decide +kernel
private theorem endpoints_adj : ∀ k b, allowed (endpoint k b) (endpoint k (!b)) = true := by
  decide +kernel

/-- A matching on eleven vertices can be placed on five disjoint edges of the mask. -/
theorem place_matching (D : SimpleGraph W)
    (hd : ∀ x y z, D.Adj x y → D.Adj x z → y = z) :
    ∃ e : Equiv.Perm W, ∀ x y, D.Adj x y → allowed (e x) (e y) = true := by
  classical
  let E := {p : W × W // p.1 < p.2 ∧ D.Adj p.1 p.2}
  let side : E × Bool → W := fun t => if t.2 then t.1.val.2 else t.1.val.1
  have sideInj : Function.Injective side := by
    rintro ⟨⟨⟨i,j⟩, hij, eij⟩, b⟩ ⟨⟨⟨k,l⟩, hkl, ekl⟩, c⟩ h
    cases b <;> cases c <;> simp [side] at h ⊢
    · subst k
      exact Subtype.ext (Prod.ext rfl (hd i j l eij ekl))
    · subst l
      have : j = k := hd i j k eij ekl.symm
      subst k
      exact (lt_asymm hij hkl).elim
    · subst k
      have : i = l := hd j i l eij.symm ekl
      subst l
      exact (lt_asymm hij hkl).elim
    · subst l
      exact Subtype.ext (Prod.ext (hd j i k eij.symm ekl.symm) rfl)
  have hcard := Fintype.card_le_of_injective side sideInj
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at hcard
  have h5 : Fintype.card E ≤ 5 := by omega
  let tag : E ↪ Fin 5 := (Fintype.equivFin E).toEmbedding.trans (Fin.castLEEmb h5)
  let dst : E × Bool → W := fun z => endpoint (tag z.1) z.2
  have dstInj : Function.Injective dst := by
    intro x y h
    have h' := endpoints_inj (a₁ := (tag x.1, x.2)) (a₂ := (tag y.1, y.2)) h
    exact Prod.ext (tag.injective (congrArg Prod.fst h')) (congrArg (fun z : Fin 5 × Bool => z.2) h')
  obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair side dst sideInj dstInj
  refine ⟨e, ?_⟩
  intro x y h
  rcases lt_or_gt_of_ne h.ne with hlt | hgt
  · let p : E := ⟨(x,y), hlt,h⟩
    rw [show e x = endpoint (tag p) false from he (p,false), show e y = endpoint (tag p) true from he (p,true)]
    exact endpoints_adj (tag p) false
  · let p : E := ⟨(y,x), hgt,h.symm⟩
    rw [show e x = endpoint (tag p) true from he (p,true), show e y = endpoint (tag p) false from he (p,false)]
    exact endpoints_adj (tag p) true
def Goal (C : SimpleGraph V) : Prop :=
  ∃ f : W ↪ V, ∀ i j, i < j → mask.testBit (i.val*11+j.val) = false → ¬ C.Adj (f i) (f j)

private lemma finish {C : SimpleGraph V} {T : Finset V} (e : T ≃ W)
    (h : ∀ x y : T, C.Adj x.val y.val → allowed (e x) (e y) = true) : Goal C := by
  refine ⟨e.symm.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  intro i j hij hb ha
  have hc := h (e.symm i) (e.symm j) ha
  simp [allowed, min_eq_left hij.le, max_eq_right hij.le, hb] at hc

private lemma pack_biclique {C : SimpleGraph V} (A B D : Finset V)
    (hdis : Disjoint A B) (hD : D ⊆ B)
    (hsize : A.card + B.card = 11) (hA : A.card ≤ 2) (hB : D.card ≤ 4)
    (hedge : ∀ x ∈ A ∪ B, ∀ y ∈ A ∪ B, C.Adj x y →
      (x ∈ A ∧ y ∈ D) ∨ (y ∈ A ∧ x ∈ D)) : Goal C := by
  classical
  let T := A ∪ B
  let e : T ≃ W := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_fin]; exact (Finset.card_union_of_disjoint hdis).trans hsize)
  let tagA : A ↪ Fin 2 := (Fintype.equivFin A).toEmbedding.trans (Fin.castLEEmb (by simpa using hA))
  let tagD : D ↪ Fin 4 := (Fintype.equivFin D).toEmbedding.trans (Fin.castLEEmb (by simpa using hB))
  let lab : Fin 2 ⊕ Fin 4 → W := Sum.elim (![1,3] : Fin 2 → W) (![0,2,4,7] : Fin 4 → W)
  have hli : Function.Injective lab := by decide +kernel
  have hla : ∀ i j, allowed (lab (.inl i)) (lab (.inr j)) = true := by decide +kernel
  have hlb : ∀ i j, allowed (lab (.inr j)) (lab (.inl i)) = true := by decide +kernel
  let host : A ⊕ D → W := Sum.elim (fun x => e ⟨x.1, Finset.mem_union_left B x.2⟩)
    (fun y => e ⟨y.1, Finset.mem_union_right A (hD y.2)⟩)
  let dest : A ⊕ D → W := lab ∘ Sum.map tagA tagD
  have hh : Function.Injective host := by
    rintro (x|x) (y|y) h <;> have q := congrArg Subtype.val (e.injective h)
    · exact congrArg Sum.inl (Subtype.ext q)
    · exact (Finset.disjoint_left.mp hdis x.2 (q ▸ hD y.2)).elim
    · exact (Finset.disjoint_left.mp hdis y.2 (q ▸ hD x.2)).elim
    · exact congrArg Sum.inr (Subtype.ext q)
  have hd : Function.Injective dest := hli.comp (Sum.map_injective.mpr ⟨tagA.injective,tagD.injective⟩)
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair host dest hh hd
  apply finish (e.trans p)
  intro x y hadj
  rcases hedge x x.2 y y.2 hadj with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · change allowed (p (e x)) (p (e y)) = true
    rw [show p (e x) = lab (.inl (tagA ⟨x,hx⟩)) from hp (.inl ⟨x,hx⟩),
        show p (e y) = lab (.inr (tagD ⟨y,hy⟩)) from hp (.inr ⟨y,hy⟩)]
    exact hla _ _
  · change allowed (p (e x)) (p (e y)) = true
    rw [show p (e x) = lab (.inr (tagD ⟨x,hx⟩)) from hp (.inr ⟨x,hx⟩),
        show p (e y) = lab (.inl (tagA ⟨y,hy⟩)) from hp (.inl ⟨y,hy⟩)]
    exact hlb _ _
private lemma use_blocks {C : SimpleGraph V} (A B D : Finset V)
    (hdis : Disjoint A B) (hD : D ⊆ B)
    (hsize : A.card + B.card = 11) (hA : A.card ≤ 2) (hD4 : D.card ≤ 4)
    (hAA : ∀ x ∈ A, ∀ y ∈ A, ¬ C.Adj x y) (hBB : ∀ x ∈ B, ∀ y ∈ B, ¬ C.Adj x y)
    (hAB : ∀ x ∈ A, ∀ y ∈ B, C.Adj x y → y ∈ D) : Goal C := by
  apply pack_biclique A B D hdis hD hsize hA hD4
  intro x hx y hy ha
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
  · exact (hAA _ hx _ hy ha).elim
  · exact Or.inl ⟨hx,hAB _ hx _ hy ha⟩
  · exact Or.inr ⟨hy,hAB _ hy _ hx ha.symm⟩
  · exact (hBB _ hx _ hy ha).elim

theorem from_ten (C : SimpleGraph V) (ht : C.CliqueFree 3) (S : Finset V)
    (hS : S.card = 10) (hSS : ∀ x ∈ S, ∀ y ∈ S, ¬ C.Adj x y) : Goal C := by
  classical
  let H (x : V) := S.filter (C.Adj x)
  have hsub (x) : H x ⊆ S := filter_subset _ _
  by_cases low : ∃ y ∉ S, (H y).card ≤ 4
  · obtain ⟨y,hy,hle⟩ := low
    apply use_blocks {y} S (H y) (by simpa) (hsub y) (by simp [hS]) (by simp) hle
    · simp
    · exact hSS
    · intro x hx z hz ha
      obtain rfl := mem_singleton.mp hx
      exact mem_filter.mpr ⟨hz,ha⟩
  have heavy (v : V) (hv : v ∉ S) : 5 ≤ (H v).card := by
    by_contra! hh
    exact low ⟨v,hv,by omega⟩
  have side {x y : V} (hx : x ∉ S) (hy : y ∉ S) (hxy : C.Adj x y) :
      H y = S \ H x ∧ (H y).card = 5 := by
    have hin : H y ⊆ S \ H x := by
      intro z hz
      refine mem_sdiff.mpr ⟨hsub _ hz, ?_⟩
      intro hw
      exact C.isIndepSet_neighborSet_of_triangleFree ht z
        (mem_filter.mp hw).2.symm (mem_filter.mp hz).2.symm hxy.ne hxy
    have eqcard := card_sdiff_of_subset (hsub x)
    rw [hS] at eqcard
    have c := card_le_card hin
    have hx5 := heavy x hx
    have hy5 := heavy y hy
    exact ⟨eq_of_subset_of_card_le hin (by omega),by omega⟩
  by_cases fork : ∃ x ∉ S, ∃ y ∉ S, ∃ z ∉ S, y ≠ z ∧ C.Adj x y ∧ C.Adj x z
  · obtain ⟨x,hx,y,hy,z,hz,hyz,hxy,hxz⟩ := fork
    obtain ⟨ey,cy⟩ := side hx hy hxy
    obtain ⟨ez,_⟩ := side hx hz hxz
    have eqH := ez.trans ey.symm
    obtain ⟨t,hty⟩ := card_pos.mp (show 0 < (H y).card by omega)
    have hts := hsub y hty
    have hns : ¬C.Adj y z := C.isIndepSet_neighborSet_of_triangleFree ht x hxy hxz hyz
    apply use_blocks {y,z} (S.erase t) ((H y).erase t)
    · refine disjoint_left.mpr ?_
      intro b hb hc
      rcases mem_insert.mp hb with rfl|hh
      · exact hy (mem_of_mem_erase hc)
      · exact hz ((mem_singleton.mp hh) ▸ mem_of_mem_erase hc)
    · exact erase_subset_erase t (hsub y)
    · rw [card_erase_of_mem hts,hS]; simp [hyz]
    · simp [hyz]
    · rw [card_erase_of_mem hty,cy]
    · intro a ha b hb
      simp only [mem_insert,mem_singleton] at ha hb
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp_all [adj_comm]
    · intro a ha b hb
      exact hSS _ (mem_of_mem_erase ha) _ (mem_of_mem_erase hb)
    · intro a ha b hb hab
      refine mem_erase.mpr ⟨(mem_erase.mp hb).1, ?_⟩
      rcases mem_insert.mp ha with rfl|ha
      · exact mem_filter.mpr ⟨mem_of_mem_erase hb,hab⟩
      · obtain rfl := mem_singleton.mp ha
        rw [← eqH]
        exact mem_filter.mpr ⟨mem_of_mem_erase hb,hab⟩
  · let T := Sᶜ
    let e : T ≃ W := Fintype.equivOfCardEq (by
      rw [Fintype.card_coe,Fintype.card_fin]
      change Sᶜ.card = 11
      rw [card_compl,Fintype.card_fin,hS])
    let D := C.comap (fun i : W => (e.symm i).val)
    have matching : ∀ x y z, D.Adj x y → D.Adj x z → y = z := by
      intro x y z hy hz
      by_contra hn
      have hne : (e.symm y).1 ≠ (e.symm z).1 :=
        fun he => hn (e.symm.injective (Subtype.ext he))
      exact fork ⟨_,mem_compl.mp (e.symm x).2,_,mem_compl.mp (e.symm y).2,
        _,mem_compl.mp (e.symm z).2,hne,hy,hz⟩
    obtain ⟨p,hp⟩ := place_matching D matching
    apply finish (e.trans p)
    intro x y ha
    apply hp
    change C.Adj (e.symm (e x)).val (e.symm (e y)).val
    simpa using ha
end ElevenEmbedding

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1.H1 := by
  classical
  intro C ht _hdegree _hmax hi _hfour
  let S : Finset (Fin 21) := Finset.univ.filter (fun i => i.val < 10)
  apply ElevenEmbedding.from_ten C ht S (by decide +kernel)
  intro x hx y hy
  exact hi x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
