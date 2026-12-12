import OMAReductions.R_oeis_a320422_R1
import Mathlib

-- Credit: @treybeathard-jpg
-- The interval component argument reused in the Euler theorem is due to @rongou.
-- The exact reduction is by @SML1988. Incremental splitting was also proposed
-- by @ordinarybob in note 2381529.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/261581


namespace ThreeRays.Edges
open Set
lemma partition_complement {X I : Type*} (U : I→Set X)
    (cover : ∀ x, ∃ i, x∈U i)
    (unique : ∀ x i j, x∈U i → x∈U j → i=j) (i : I) :
    (U i)ᶜ=⋃ j : {j : I // j≠i}, U j.val := by
  ext x
  constructor
  · intro h
    obtain ⟨j,hj⟩:=cover x
    have d : j≠i:=by rintro rfl;exact h hj
    exact mem_iUnion.mpr ⟨⟨j,d⟩,hj⟩
  · intro h hx
    obtain ⟨j,hj⟩:=mem_iUnion.mp h
    exact j.property (unique x j.val i hj hx)

lemma clopen_of_open_partition {X I : Type*} [TopologicalSpace X] (U : I→Set X)
    (cover : ∀ x, ∃ i, x∈U i) (unique : ∀ x i j, x∈U i → x∈U j → i=j)
    (op : ∀ i, IsOpen (U i)) (i : I) : IsClopen (U i) := by
  refine ⟨isOpen_compl_iff.mp ?_,op i⟩
  rw [partition_complement U cover unique]
  exact isOpen_iUnion (fun j=>op _)

lemma clopen_of_closed_partition {X I : Type*} [TopologicalSpace X] [Finite I] (U : I→Set X)
    (cover : ∀ x, ∃ i, x∈U i) (unique : ∀ x i j, x∈U i → x∈U j → i=j)
    (closed : ∀ i, IsClosed (U i)) (i : I) : IsClopen (U i) := by
  refine ⟨closed i,isClosed_compl_iff.mp ?_⟩
  rw [partition_complement U cover unique]
  exact isClosed_iUnion_of_finite (fun j=>closed _)

noncomputable def open_partition_components {X I : Type*} [TopologicalSpace X] (U : I→Set X)
    (cover : ∀ x, ∃ i, x∈U i) (unique : ∀ x i j, x∈U i → x∈U j → i=j)
    (op : ∀ i, IsOpen (U i)) (conn : ∀ i, IsConnected (U i)) :
    ConnectedComponents X ≃ I := by
  apply ConnectedComponents.equivOfIsClopenOfIsConnected (clopen_of_open_partition U cover unique op)
  · intro i j h;exact Set.disjoint_left.mpr (fun x hi hj=>h (unique x i j hi hj))
  · exact iUnion_eq_univ_iff.mpr cover
  · exact conn

end ThreeRays.Edges


namespace ThreeRays.Edges
open Set Topology

def aboveCuts (F : Finset ℝ) : Set ℝ := ⋂ y∈F, Ioi y

lemma mem_above (F : Finset ℝ) (x : ℝ) : x∈aboveCuts F ↔ ∀ y∈F, y<x := by simp [aboveCuts]

lemma above_open (F : Finset ℝ) : IsOpen (aboveCuts F) := isOpen_biInter_finset (fun _ _=>isOpen_Ioi)

noncomputable def gap (U : Set ℝ) (F : Finset ℝ) : Option ↥F → Set ℝ
  | none=>U∩aboveCuts F
  | some b=>(U∩aboveCuts (F.filter (·<b.val)))∩Iio b.val

lemma gap_none (U : Set ℝ) (F : Finset ℝ) (x : ℝ) :
    x∈gap U F none ↔ x∈U ∧ ∀ y∈F, y<x := by exact and_congr_right (fun _=>mem_above F x)

lemma gap_some (U : Set ℝ) (F : Finset ℝ) (x : ℝ) (b : ↥F) :
    x∈gap U F (some b) ↔ (x∈U ∧ ∀ y∈F, y<b.val → y<x) ∧ x<b.val := by
  simp [gap,mem_above,and_imp]

lemma gap_open (U : Set ℝ) (op : IsOpen U) (F : Finset ℝ) (k : Option ↥F) : IsOpen (gap U F k) := by
  cases k with
  | none=>exact op.inter (above_open F)
  | some b=>exact (op.inter (above_open _)).inter isOpen_Iio

lemma gap_connected (U : Set ℝ) (oc : OrdConnected U) (F : Finset ℝ) (k : Option ↥F) :
    IsPreconnected (gap U F k) := by
  have a (A : Finset ℝ) : OrdConnected (aboveCuts A) :=
    ordConnected_biInter (fun _ _=>ordConnected_Ioi)
  apply OrdConnected.isPreconnected
  cases k with
  | none=>exact oc.inter (a _)
  | some b=>exact (oc.inter (a _)).inter ordConnected_Iio

lemma gap_nonempty (U : Set ℝ) (ne : U.Nonempty) (op : IsOpen U) (F : Finset ℝ)
    (sub : (F:Set ℝ)⊆U) (k : Option ↥F) : (gap U F k).Nonempty := by
  classical
  cases k with
  | none=>
    by_cases h : F.Nonempty
    · let m:=F.max' h
      have mu : m∈U:=sub (F.max'_mem h)
      obtain ⟨x,hx,hx'⟩:=nonempty_nhds_inter_Ioi (op.mem_nhds mu) (not_isMax m)
      exact ⟨x,(gap_none U F x).2 ⟨hx,fun y hy=>(F.le_max' y hy).trans_lt hx'⟩⟩
    · obtain ⟨x,hx⟩:=ne
      exact ⟨x,(gap_none U F x).2 ⟨hx,fun y hy=>False.elim (h ⟨y,hy⟩)⟩⟩
  | some b=>
    let A:=F.filter (·<b.val)
    have bu : b.val∈U∩aboveCuts A :=
      ⟨sub b.property,(mem_above _ _).2 (fun _ h=>(Finset.mem_filter.mp h).2)⟩
    exact nonempty_nhds_inter_Iio ((op.inter (above_open A)).mem_nhds bu) (not_isMin b.val)

lemma gap_subset (U : Set ℝ) (F : Finset ℝ) (k : Option ↥F) : gap U F k⊆U\(F:Set ℝ) := by
  intro x hx
  cases k with
  | none=>
    obtain ⟨hu,above⟩:=(gap_none U F x).1 hx
    exact ⟨hu,fun h=>(lt_irrefl x) (above x h)⟩
  | some b=>
    obtain ⟨⟨hu,above⟩,hb⟩:=(gap_some U F x b).1 hx
    exact ⟨hu,fun h=>(lt_irrefl x) (above x h hb)⟩

lemma gap_cover (U : Set ℝ) (F : Finset ℝ) {x : ℝ} (hx : x∈U\(F:Set ℝ)) :
    ∃ k, x∈gap U F k := by
  classical
  let A:=F.filter (x<·)
  by_cases h : A.Nonempty
  · let b:=A.min' h
    have mb : b∈A:=A.min'_mem h
    have e:=Finset.mem_filter.mp mb
    let t : ↥F:=⟨b,e.1⟩
    refine ⟨some t,(gap_some U F x t).2 ⟨⟨hx.1,?_⟩,e.2⟩⟩
    intro y hy lt
    have ne : x≠y:=by rintro rfl;exact hx.2 hy
    by_contra! ge
    have ya : y∈A:=Finset.mem_filter.mpr ⟨hy,lt_of_le_of_ne ge ne⟩
    exact (not_lt_of_ge (A.min'_le y ya)) lt
  · refine ⟨none,(gap_none _ _ _).2 ⟨hx.1,?_⟩⟩
    intro y hy
    have ne : x≠y:=by rintro rfl;exact hx.2 hy
    by_contra! ge
    exact h ⟨y,Finset.mem_filter.mpr ⟨hy,lt_of_le_of_ne ge ne⟩⟩

lemma gap_unique (U : Set ℝ) (F : Finset ℝ) (x : ℝ) (i j : Option ↥F)
    (hi : x∈gap U F i) (hj : x∈gap U F j) : i=j := by
  cases i with
  | none=>cases j with
    | none=>rfl
    | some b=>exact False.elim ((not_lt_of_gt (((gap_none _ _ _).1 hi).2 b.val b.property)) ((gap_some _ _ _ _).1 hj).2)
  | some a=>cases j with
    | none=>exact False.elim ((not_lt_of_gt (((gap_none _ _ _).1 hj).2 a.val a.property)) ((gap_some _ _ _ _).1 hi).2)
    | some b=>
      obtain ⟨⟨_,al⟩,ah⟩:=(gap_some _ _ _ _).1 hi
      obtain ⟨⟨_,bl⟩,bh⟩:=(gap_some _ _ _ _).1 hj
      apply congrArg some
      apply Subtype.ext
      rcases lt_trichotomy a.val b.val with ab|ab|ab
      · exact False.elim ((not_lt_of_gt ah) (bl a.val a.property ab))
      · exact ab
      · exact False.elim ((not_lt_of_gt bh) (al b.val b.property ab))

/-- Removing finitely many interior points from an open interval gives one
component for each possible next cut, including its final gap. -/
noncomputable def cutComponents (U : Set ℝ) (ne : U.Nonempty) (op : IsOpen U)
    (oc : OrdConnected U) (F : Finset ℝ) (sub : (F:Set ℝ)⊆U) :
    ConnectedComponents ↥(U\(F:Set ℝ)) ≃ Option ↥F := by
  let V (k : Option ↥F) : Set ↥(U\(F:Set ℝ)):=Subtype.val ⁻¹' gap U F k
  apply open_partition_components V (fun x=>gap_cover _ _ x.property)
    (fun x=>gap_unique _ _ x.val) (fun k=>(gap_open U op F k).preimage continuous_subtype_val)
  intro k
  obtain ⟨x,hx⟩:=gap_nonempty U ne op F sub k
  refine ⟨⟨⟨x,gap_subset _ _ _ hx⟩,hx⟩,IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
  have im : Subtype.val '' V k=gap U F k := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩;exact hq
    · intro hp;exact ⟨⟨p,gap_subset _ _ _ hp⟩,hp,rfl⟩
  rw [im]
  exact gap_connected _ oc _ _

theorem cut_component_count (U : Set ℝ) (ne : U.Nonempty) (op : IsOpen U)
    (oc : OrdConnected U) (F : Finset ℝ) (sub : (F:Set ℝ)⊆U) :
    Nat.card (ConnectedComponents ↥(U\(F:Set ℝ)))=F.card+1 := by
  rw [Nat.card_congr (cutComponents U ne op oc F sub),Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_coe]

end ThreeRays.Edges




open Set

namespace A338122Cells

/-- On a convex set, a continuous real function with no zero has constant sign. -/
theorem constantSign {C : Set ℂ} (hC : Convex ℝ C) {f : ℂ → ℝ}
    (hf : Continuous f) (hn : ∀ x ∈ C, f x ≠ 0)
    {x y : ℂ} (hx : x ∈ C) (hy : y ∈ C) :
    (0 < f x ↔ 0 < f y) := by
  have hc := (hC.isPreconnected.image f hf.continuousOn).ordConnected
  have hx' : f x ∈ f '' C := mem_image_of_mem f hx
  have hy' : f y ∈ f '' C := mem_image_of_mem f hy
  constructor
  · intro h
    by_contra! h'
    obtain ⟨z,hz,he⟩ := hc.out hy' hx' ⟨h', h.le⟩
    exact hn z hz he
  · intro h
    by_contra! h'
    obtain ⟨z,hz,he⟩ := hc.out hx' hy' ⟨h', h.le⟩
    exact hn z hz he

/-- A family of nonempty disjoint open convex cells. -/
def Partition (P : Finset (Set ℂ)) (U : Set ℂ) : Prop :=
  (∀ A ∈ P, A.Nonempty ∧ IsOpen A ∧ Convex ℝ A) ∧
  (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
  (∀ x : ℂ, x ∈ U ↔ ∃ A ∈ P, x ∈ A)

/-- A signed affine equation whose zero set is a line. -/
structure LineCut where
  f : ℂ → ℝ
  continuous : Continuous f
  convexNeg : Convex ℝ {x | f x < 0}
  convexPos : Convex ℝ {x | 0 < f x}
  convexZero : Convex ℝ {x | f x = 0}
  crosses : ∀ (C : Set ℂ), IsOpen C → (∃ x ∈ C, f x = 0) →
    (C ∩ {x | f x < 0}).Nonempty ∧ (C ∩ {x | 0 < f x}).Nonempty

def cut (L : LineCut) : Set ℂ := {x | L.f x = 0}

/-- A preconnected subset of the union of the cells stays in one cell. -/
theorem oneCell {P : Finset (Set ℂ)} {U C : Set ℂ} (hP : Partition P U)
    (hn : C.Nonempty) (hc : IsPreconnected C) (hs : C ⊆ U) :
    ∃ A ∈ P, C ⊆ A := by
  classical
  obtain ⟨props, disjoint, cover⟩ := hP
  obtain ⟨x,hx⟩ := hn
  obtain ⟨A,hA,hxA⟩ := (cover x).mp (hs hx)
  let V : Set ℂ := ⋃ B ∈ P.erase A, B
  have coverV (z : ℂ) : z ∈ V ↔ ∃ B ∈ P.erase A, z ∈ B := by simp [V]
  have hopen : IsOpen V := isOpen_iUnion (fun B => isOpen_iUnion (fun hB =>
    (props B (Finset.mem_of_mem_erase hB)).2.1))
  have hcover : C ⊆ A ∪ V := by
    intro z hz
    obtain ⟨B,hB,hzB⟩ := (cover z).mp (hs hz)
    by_cases h : B = A
    · exact Or.inl (h ▸ hzB)
    · exact Or.inr ((coverV z).mpr ⟨B, Finset.mem_erase.mpr ⟨h,hB⟩, hzB⟩)
  have notBoth : Disjoint A V := by
    refine Set.disjoint_left.mpr (fun z ha hv => ?_)
    obtain ⟨B,hB,hz⟩ := (coverV z).mp hv
    exact Set.disjoint_left.mp (disjoint A hA B (Finset.mem_of_mem_erase hB)
      (Ne.symm (Finset.ne_of_mem_erase hB))) ha hz
  have hempty : C ∩ (A ∩ V) = ∅ := by rw [Set.disjoint_iff_inter_eq_empty.mp notBoth, inter_empty]
  rcases isPreconnected_iff_subset_of_disjoint.mp hc A V (props A hA).2.1 hopen hcover hempty with
    hA' | hV
  · exact ⟨A,hA,hA'⟩
  · exact False.elim (Set.disjoint_left.mp notBoth hxA (hV hx))


end A338122Cells

namespace YoungArrangement

open Set Topology ThreeRays.Edges A338122Cells
open scoped Classical

/-- Each cell either survives or splits into two open convex cells. -/
noncomputable def refineCell (L : LineCut) (A : Set ℂ) : Finset (Set ℂ) := by
  classical
  exact if (A ∩ cut L).Nonempty then
    {A ∩ {x | L.f x < 0}, A ∩ {x | 0 < L.f x}} else {A}

theorem refineCell_subset (L : LineCut) {A B : Set ℂ} (h : B ∈ refineCell L A) : B ⊆ A := by
  classical
  unfold refineCell at h
  split at h
  · rcases (by simpa using h : B = _ ∨ B = _) with rfl | rfl <;> exact inter_subset_left
  · have e : B = A := by simpa using h
    exact e ▸ subset_rfl

theorem refineCell_data (L : LineCut) {A : Set ℂ} (Ane : A.Nonempty) (Aop : IsOpen A)
    (Acv : Convex ℝ A) :
    (∀ B ∈ refineCell L A, B.Nonempty ∧ IsOpen B ∧ Convex ℝ B) ∧
    (∀ x, x ∈ A \ cut L ↔ ∃ B ∈ refineCell L A, x ∈ B) ∧
    (∀ B ∈ refineCell L A, ∀ C ∈ refineCell L A, B ≠ C → Disjoint B C) ∧
    (refineCell L A).card = 1 + if (A ∩ cut L).Nonempty then 1 else 0 := by
  classical
  by_cases he : (A ∩ cut L).Nonempty
  · let N : Set ℂ := A ∩ {x | L.f x < 0}
    let P : Set ℂ := A ∩ {x | 0 < L.f x}
    have en : refineCell L A = {N,P} := by simp [refineCell,he,N,P]
    obtain ⟨hn,hp⟩ := L.crosses A Aop he
    have hd : Disjoint N P := Set.disjoint_left.mpr (fun x hx hy =>
      (not_lt_of_gt (show 0 < L.f x from hy.2)) hx.2)
    have hne : N ≠ P := by
      intro e
      obtain ⟨x,hx⟩ := hn
      exact Set.disjoint_left.mp hd hx (e ▸ hx)
    rw [en,if_pos he]
    refine ⟨?_,?_,?_,by simp [hne]⟩
    · intro B hB
      rcases (by simpa using hB : B = N ∨ B = P) with rfl | rfl
      · exact ⟨hn,Aop.inter (isOpen_lt L.continuous continuous_const),Acv.inter L.convexNeg⟩
      · exact ⟨hp,Aop.inter (isOpen_lt continuous_const L.continuous),Acv.inter L.convexPos⟩
    · intro x
      constructor
      · rintro ⟨hx,hf⟩
        rcases lt_or_gt_of_ne hf with hl | hh
        · exact ⟨N,by simp,hx,hl⟩
        · exact ⟨P,by simp,hx,hh⟩
      · rintro ⟨B,hB,hx⟩
        rcases (by simpa using hB : B = N ∨ B = P) with rfl | rfl
        · exact ⟨hx.1,ne_of_lt hx.2⟩
        · exact ⟨hx.1,ne_of_gt hx.2⟩
    · intro B hB C hC hn'
      rcases (by simpa using hB : B = N ∨ B = P) with rfl | rfl <;>
        rcases (by simpa using hC : C = N ∨ C = P) with rfl | rfl
      · contradiction
      · exact hd
      · exact hd.symm
      · contradiction
  · have eq : A \ cut L = A := by
      ext x
      exact ⟨fun h => h.1,fun h => ⟨h,fun e => he ⟨x,h,e⟩⟩⟩
    simp only [refineCell,if_neg he,eq,Finset.mem_singleton,forall_eq,
      exists_eq_left,ne_eq,not_true_eq_false,IsEmpty.forall_iff,Finset.card_singleton,add_zero]
    exact ⟨⟨Ane,Aop,Acv⟩,fun _ => trivial,trivial,trivial⟩

theorem refinePartition {U : Set ℂ} {P : Finset (Set ℂ)} (h : Partition P U) (L : LineCut) :
    ∃ Q, Partition Q (U \ cut L) ∧
      Q.card = P.card + (P.filter (fun A => (A ∩ cut L).Nonempty)).card := by
  classical
  let Q := P.biUnion (refineCell L)
  have dat (A : Set ℂ) (hA : A ∈ P) :=
    refineCell_data L (h.1 A hA).1 (h.1 A hA).2.1 (h.1 A hA).2.2
  have separated (A : Set ℂ) (hA : A ∈ P) (B : Set ℂ) (hB : B ∈ P) (hne : A ≠ B) :
      Disjoint (refineCell L A) (refineCell L B) := by
    refine Finset.disjoint_left.mpr (fun T ht₁ ht₂ => ?_)
    obtain ⟨x,hx⟩ := (dat A hA).1 T ht₁ |>.1
    exact Set.disjoint_left.mp (h.2.1 A hA B hB hne)
      (refineCell_subset L ht₁ hx) (refineCell_subset L ht₂ hx)
  have coverQ (B : Set ℂ) : B ∈ Q ↔ ∃ A ∈ P, B ∈ refineCell L A := Finset.mem_biUnion
  refine ⟨Q,⟨?_,?_,?_⟩,?_⟩
  · intro B hB
    obtain ⟨A,hA,hBA⟩ := (coverQ B).mp hB
    exact (dat A hA).1 B hBA
  · intro A hA B hB hne
    obtain ⟨T,hT,hAT⟩ := (coverQ A).mp hA
    obtain ⟨V,hV,hBV⟩ := (coverQ B).mp hB
    by_cases e : T = V
    · subst V
      exact (dat T hT).2.2.1 A hAT B hBV hne
    · exact (h.2.1 T hT V hV e).mono (refineCell_subset L hAT) (refineCell_subset L hBV)
  · intro x
    constructor
    · rintro ⟨hU,hx⟩
      obtain ⟨A,hA,hxa⟩ := (h.2.2 x).mp hU
      obtain ⟨B,hB,hxb⟩ := ((dat A hA).2.1 x).mp ⟨hxa,hx⟩
      exact ⟨B,(coverQ B).mpr ⟨A,hA,hB⟩,hxb⟩
    · rintro ⟨B,hB,hx⟩
      obtain ⟨A,hA,hba⟩ := (coverQ B).mp hB
      have hs := ((dat A hA).2.1 x).mpr ⟨B,hba,hx⟩
      exact ⟨(h.2.2 x).mpr ⟨A,hA,hs.1⟩,hs.2⟩
  · dsimp [Q]
    rw [Finset.card_biUnion]
    · calc
        ∑ A ∈ P, (refineCell L A).card =
          ∑ A ∈ P, (1 + if (A ∩ cut L).Nonempty then 1 else 0) :=
          Finset.sum_congr rfl (fun A hA => (dat A hA).2.2.2)
        _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_boole]
    · exact separated

/-- The components of a partition by nonempty disjoint open convex cells. -/
noncomputable def partitionComponents {P : Finset (Set ℂ)} {U : Set ℂ} (h : Partition P U) :
    ConnectedComponents U ≃ ↥P := by
  classical
  let V (i : ↥P) : Set U := Subtype.val ⁻¹' i.val
  have hs (i : ↥P) : i.val ⊆ U :=
    fun x hx => (h.2.2 x).mpr ⟨i.val,i.property,hx⟩
  apply open_partition_components V
  · intro x
    obtain ⟨B,hB,hm⟩ := (h.2.2 x.val).mp x.property
    exact ⟨⟨B,hB⟩,hm⟩
  · intro x i j hi hj
    apply Subtype.ext
    by_contra hne
    exact Set.disjoint_left.mp (h.2.1 i.val i.property j.val j.property hne) hi hj
  · intro i
    exact (h.1 i.val i.property).2.1.preimage continuous_subtype_val
  · intro i
    have he : Subtype.val '' V i = i.val := by
      ext x
      exact ⟨fun ⟨y,hy,ey⟩ => ey ▸ hy, fun hx => ⟨⟨x,hs i hx⟩,hx,rfl⟩⟩
    obtain ⟨x,hx⟩ := (h.1 i.val i.property).1
    refine ⟨⟨⟨x,hs i hx⟩,hx⟩, IsInducing.subtypeVal.isPreconnected_image.mp ?_⟩
    rw [he]
    exact (h.1 i.val i.property).2.2.isPreconnected

end YoungArrangement

namespace YoungArrangement

open Set Topology ThreeRays.Edges A338122Cells
open scoped Classical

/-- A parametrization of a line by a continuous injective affine map. -/
structure Chart (L : LineCut) where
  point : ℝ → ℂ
  continuous : Continuous point
  injective : Function.Injective point
  combo : ∀ a b x y : ℝ, a + b = 1 → point (a*x+b*y) = a • point x + b • point y
  covers : Set.range point = cut L

theorem chartOrdConnected {L : LineCut} (param : Chart L) {S : Set ℂ} (hS : Convex ℝ S) :
    OrdConnected (param.point ⁻¹' S) := by
  apply Convex.ordConnected
  intro x hx y hy a b ha hb he
  change param.point (a*x+b*y) ∈ S
  rw [param.combo _ _ _ _ he]
  exact hS hx hy ha hb he

/-- A partition of a line interval minus finitely many cuts counts one part
for each gap. Every part is required to be a subset of the uncovered interval. -/
theorem cutParts {I : Type} {U : Set ℝ} (hU : U.Nonempty) (ho : IsOpen U)
    (hc : OrdConnected U) (B : Finset ℝ) (hB : (B : Set ℝ) ⊆ U) (A : I → Set ℝ)
    (op : ∀ i, IsOpen (A i)) (oc : ∀ i, OrdConnected (A i))
    (cov : ∀ y : ℝ, y ∈ U \ (B : Set ℝ) ↔ ∃ i, y ∈ A i)
    (unique : ∀ i j y, y ∈ A i → y ∈ A j → i = j) :
    Nat.card {i // (A i).Nonempty} = B.card + 1 := by
  classical
  let D := U \ (B : Set ℝ)
  let V (j : {i // (A i).Nonempty}) : Set D := Subtype.val ⁻¹' A j.val
  let eq : ConnectedComponents D ≃ {i // (A i).Nonempty} := by
    apply open_partition_components V
    · intro x
      obtain ⟨i,hi⟩ := (cov x.val).mp x.property
      exact ⟨⟨i,x.val,hi⟩,hi⟩
    · intro x i j hi hj
      exact Subtype.ext (unique i.val j.val x.val hi hj)
    · intro i
      exact (op i.val).preimage continuous_subtype_val
    · intro i
      have eq : Subtype.val '' V i = A i.val := by
        ext y
        constructor
        · rintro ⟨x,hx,rfl⟩
          exact hx
        · intro hy
          exact ⟨⟨y,(cov y).mpr ⟨i.val,hy⟩⟩,hy,rfl⟩
      obtain ⟨y,hy⟩ := i.property
      refine ⟨⟨⟨y,(cov y).mpr ⟨i.val,hy⟩⟩,hy⟩, ?_⟩
      apply IsInducing.subtypeVal.isPreconnected_image.mp
      rw [eq]
      exact (oc i.val).isPreconnected
  rw [← Nat.card_congr eq]
  exact cut_component_count U hU ho hc B hB

/-- The affected old cells along a new cut are the gaps left by the intersection
points on that line. The chart allows the entire argument to take place on ℝ. -/
theorem hitCells {D U : Set ℂ} (dOpen : IsOpen D) (dConvex : Convex ℝ D)
    {P : Finset (Set ℂ)} (hP : Partition P U) (L : LineCut) (ch : Chart L)
    (meets : (D ∩ cut L).Nonempty) (Z : Finset ℂ)
    (hZ : ∀ z ∈ Z, z ∈ D ∧ z ∈ cut L)
    (remove : ∀ z ∈ cut L, z ∈ U ↔ z ∈ D ∧ z ∉ Z) :
    (P.filter (fun A => (A ∩ cut L).Nonempty)).card = Z.card + 1 := by
  classical
  let pre (z : ↥Z) : ℝ := ((Set.mem_range.mp (ch.covers.symm ▸ (hZ z.val z.property).2))).choose
  have preP (z : ↥Z) : ch.point (pre z) = z.val :=
    (Set.mem_range.mp (ch.covers.symm ▸ (hZ z.val z.property).2)).choose_spec
  let B := (Finset.univ : Finset ↥Z).image pre
  have hc : B.card = Z.card := by
    rw [Finset.card_image_of_injective,Finset.card_univ,Fintype.card_coe]
    intro x y eq
    apply Subtype.ext
    rw [← preP x,← preP y,eq]
  have memB (y : ℝ) : y ∈ B ↔ ch.point y ∈ Z := by
    constructor
    · rintro h
      obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
      rw [preP]
      exact z.property
    · intro h
      let z : ↥Z := ⟨_,h⟩
      exact Finset.mem_image.mpr ⟨z,Finset.mem_univ _,ch.injective (preP z)⟩
  let J := ch.point ⁻¹' D
  have hJ : J.Nonempty := by
    obtain ⟨z,hz,hl⟩ := meets
    rw [← ch.covers] at hl
    obtain ⟨y,rfl⟩ := hl
    exact ⟨y,hz⟩
  let A (i : ↥P) := ch.point ⁻¹' i.val
  have eq (i : ↥P) : (A i).Nonempty ↔ (i.val ∩ cut L).Nonempty := by
    constructor
    · rintro ⟨x,hx⟩
      exact ⟨ch.point x,hx,by rw [← ch.covers]; exact mem_range_self x⟩
    · rintro ⟨z,hz,hzL⟩
      rw [← ch.covers] at hzL
      obtain ⟨x,rfl⟩ := hzL
      exact ⟨x,hz⟩
  have cov (y : ℝ) : y ∈ J \ (B : Set ℝ) ↔ ∃ i : ↥P, y ∈ A i := by
    have hy : ch.point y ∈ cut L := by rw [← ch.covers]; exact mem_range_self y
    change (ch.point y ∈ D ∧ y ∉ B) ↔ _
    rw [memB, ← remove _ hy, hP.2.2]
    exact ⟨fun ⟨a,ha,hm⟩ => ⟨⟨a,ha⟩,hm⟩, fun ⟨i,hm⟩ => ⟨i.val,i.property,hm⟩⟩
  have uq (i j : ↥P) (y : ℝ) (hi : y ∈ A i) (hj : y ∈ A j) : i = j := by
    apply Subtype.ext
    by_contra hn
    exact Set.disjoint_left.mp (hP.2.1 i.val i.property j.val j.property hn) hi hj
  have hcov := cutParts hJ (dOpen.preimage ch.continuous) (chartOrdConnected ch dConvex)
    B (fun y hy => (hZ _ ((memB y).mp hy)).1) A
    (fun i => (hP.1 i.val i.property).2.1.preimage ch.continuous)
    (fun i => chartOrdConnected ch (hP.1 i.val i.property).2.2) cov uq
  let e : {i : ↥P // (A i).Nonempty} ≃ ↥(P.filter (fun A => (A ∩ cut L).Nonempty)) :=
    { toFun := fun i => ⟨i.val.val,Finset.mem_filter.mpr ⟨i.val.property,(eq i.val).mp i.property⟩⟩
      invFun := fun i => ⟨⟨i.val,(Finset.mem_filter.mp i.property).1⟩,
        (eq _).mpr (Finset.mem_filter.mp i.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rwa [Nat.card_congr e,Nat.card_eq_finsetCard,hc] at hcov

end YoungArrangement

namespace YoungArrangement
open Set Topology ThreeRays.Edges A338122Cells
open scoped Classical

def covered {ι : Type} (L : ι → LineCut) (F : Finset ι) : Set ℂ :=
  ⋃ i ∈ F, cut (L i)

theorem mem_covered {ι : Type} (L : ι → LineCut) (F : Finset ι) (z : ℂ) :
    z ∈ covered L F ↔ ∃ i ∈ F, z ∈ cut (L i) := by simp [covered]

noncomputable def degree {ι : Type} (L : ι → LineCut) (F : Finset ι) (z : ℂ) : ℕ :=
  (F.filter (fun i => z ∈ cut (L i))).card

theorem degree_pos {ι : Type} (L : ι → LineCut) (F : Finset ι) (z : ℂ) :
    0 < degree L F z ↔ z ∈ covered L F := by
  rw [degree,Finset.card_pos,Finset.Nonempty,mem_covered]
  simp only [Finset.mem_filter]

theorem degree_increment {ι : Type} (L : ι → LineCut) {F : Finset ι} {i : ι}
    (hi : i ∉ F) (z : ℂ) :
    degree L (insert i F) z = degree L F z + if z ∈ cut (L i) then 1 else 0 := by
  classical
  unfold degree
  rw [Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem (fun h => hi (Finset.mem_filter.mp h).1)]
  · simp

theorem excess_increment {ι : Type} (L : ι → LineCut) {F : Finset ι} {i : ι}
    (hi : i ∉ F) (Z : Finset ℂ) :
    (∑ z ∈ Z, (degree L (insert i F) z - 1)) =
      (∑ z ∈ Z, (degree L F z - 1)) +
        (Z.filter (fun z => z ∈ cut (L i) ∧ z ∈ covered L F)).card := by
  classical
  have step (z : ℂ) :
      degree L (insert i F) z - 1 =
        degree L F z - 1 + if z ∈ cut (L i) ∧ z ∈ covered L F then 1 else 0 := by
    rw [degree_increment L hi]
    rw [← degree_pos]
    by_cases h₁ : z ∈ cut (L i) <;> by_cases h₂ : 0 < degree L F z <;>
      simp [h₁,h₂] <;> omega
  simp only [step,Finset.sum_add_distrib,Finset.sum_boole]
  norm_cast

/-- Euler's number of faces of an open convex domain cut by finitely many
lines. The finite census need only contain all interior pair intersections. -/
theorem arrangementEuler {ι : Type} (D : Set ℂ) (dne : D.Nonempty) (dop : IsOpen D)
    (dcv : Convex ℝ D) (L : ι → LineCut) (ch : ∀ i, Chart (L i)) (F : Finset ι)
    (meets : ∀ i ∈ F, (D ∩ cut (L i)).Nonempty) (Z : Finset ℂ)
    (inside : (Z : Set ℂ) ⊆ D)
    (all : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → ∀ z ∈ D, z ∈ cut (L i) → z ∈ cut (L j) → z ∈ Z) :
    Nat.card (ConnectedComponents ↥(D \ covered L F)) =
      1 + F.card + ∑ z ∈ Z, (degree L F z - 1) := by
  classical
  suffices ∃ P, Partition P (D \ covered L F) ∧
      P.card = 1 + F.card + ∑ z ∈ Z, (degree L F z - 1) by
    obtain ⟨P,hp,hc⟩ := this
    rw [Nat.card_congr (partitionComponents hp),Nat.card_eq_finsetCard,hc]
  induction F using Finset.induction_on with
  | empty =>
    have he : D \ covered L ∅ = D := by ext x; simp [covered]
    rw [he]
    refine ⟨{D}, ⟨?_,?_,?_⟩,?_⟩
    · simpa using (show D.Nonempty ∧ IsOpen D ∧ Convex ℝ D from ⟨dne,dop,dcv⟩)
    · simp
    · simp
    · simp [degree]
  | insert i F hi ih =>
    obtain ⟨P,hP,hPc⟩ := ih (fun j hj => meets j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk => all j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
    let Xi := Z.filter (fun z => z ∈ cut (L i) ∧ z ∈ covered L F)
    have hXi (z : ℂ) (hz : z ∈ Xi) : z ∈ D ∧ z ∈ cut (L i) :=
      ⟨inside (Finset.mem_filter.mp hz).1,(Finset.mem_filter.mp hz).2.1⟩
    have remove (z : ℂ) (hz : z ∈ cut (L i)) :
        z ∈ D \ covered L F ↔ z ∈ D ∧ z ∉ Xi := by
      constructor
      · rintro ⟨hD,hf⟩
        exact ⟨hD,fun hh => hf (Finset.mem_filter.mp hh).2.2⟩
      · rintro ⟨hD,hf⟩
        refine ⟨hD,fun hh => hf (Finset.mem_filter.mpr ⟨?_,hz,hh⟩)⟩
        obtain ⟨j,hj,hzj⟩ := (mem_covered L F z).mp hh
        exact all i (Finset.mem_insert_self i F) j (Finset.mem_insert_of_mem hj)
          (fun h => hi (h ▸ hj)) z hD hz hzj
    have cuts := hitCells dop dcv hP (L i) (ch i) (meets i (Finset.mem_insert_self i F)) Xi hXi remove
    obtain ⟨Q,hQ,hQc⟩ := refinePartition hP (L i)
    refine ⟨Q, ?_, ?_⟩
    · convert hQ using 1
      ext x
      simp only [mem_sdiff,mem_covered,Finset.mem_insert]
      constructor
      · rintro ⟨hD,hf⟩
        refine ⟨⟨hD,fun ⟨j,hj,hz⟩ => hf ⟨j,Or.inr hj,hz⟩⟩,?_⟩
        intro hz
        exact hf ⟨i,Or.inl rfl,hz⟩
      · rintro ⟨⟨hD,hf⟩,hz⟩
        refine ⟨hD,?_⟩
        rintro ⟨j,rfl|hj,hx⟩
        · exact hz hx
        · exact hf ⟨j,hj,hx⟩
    · rw [hQc,hPc,cuts,Finset.card_insert_of_notMem hi,excess_increment L hi]
      change _ = 1 + (F.card+1) + (_ + Xi.card)
      omega

end YoungArrangement

namespace YoungGeometry

open Set Topology Real Complex
open scoped ComplexConjugate Classical

def wedge (a b : ℂ) : ℝ := a.re*b.im - a.im*b.re

def orient (p q r : ℂ) : ℝ := wedge (q-p) (r-p)

noncomputable def polar (t : ℝ) : ℂ := Complex.exp ((t : ℂ)*Complex.I)

@[simp] theorem polar_re (t : ℝ) : (polar t).re = Real.cos t :=
  Complex.exp_ofReal_mul_I_re t

@[simp] theorem polar_im (t : ℝ) : (polar t).im = Real.sin t :=
  Complex.exp_ofReal_mul_I_im t

theorem polar_add (t u : ℝ) : polar (t+u) = polar t * polar u := by
  simp only [polar,Complex.ofReal_add,add_mul,Complex.exp_add]

@[simp] theorem polar_zero : polar 0 = 1 := by simp [polar]

theorem polar_period (t : ℝ) : polar (t+2*Real.pi) = polar t := by
  rw [polar_add]
  simp [polar,Complex.exp_two_pi_mul_I]

theorem polar_diff (t : ℝ) : polar (2*t) - 1 = ((2*Real.sin t : ℝ) : ℂ) * Complex.I * polar t := by
  apply Complex.ext
  · simp only [Complex.sub_re,polar_re,Complex.one_re,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,
      sub_zero,zero_sub,zero_add,add_zero,polar_im,Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq t]
  · simp only [Complex.sub_im,polar_im,Complex.one_im,sub_zero,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,mul_one,
      sub_zero,zero_sub,zero_add,add_zero,polar_re,Real.sin_two_mul]

theorem wedge_mul (u a b : ℂ) :
    wedge (u*a) (u*b) = (u.re^2+u.im^2)*wedge a b := by
  simp only [wedge,Complex.mul_re,Complex.mul_im]
  ring

theorem wedge_scale (t u : ℝ) (a b : ℂ) :
    wedge ((t:ℂ)*a) ((u:ℂ)*b) = t*u*wedge a b := by
  simp only [wedge,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem wedge_polar (t u : ℝ) : wedge (polar t) (polar u) = Real.sin (u-t) := by
  simp only [wedge,polar_re,polar_im,Real.sin_sub]
  ring

theorem orient_shift (p q r : ℂ) : orient p q r = orient q r p := by
  simp only [orient,wedge,Complex.sub_re,Complex.sub_im]
  ring

theorem orient_swap (p q r : ℂ) : orient p q r = -orient p r q := by
  simp only [orient,wedge]
  ring

theorem orient_rotate (t : ℝ) (p q r : ℂ) :
    orient (polar t*p) (polar t*q) (polar t*r) = orient p q r := by
  unfold orient
  rw [← mul_sub,← mul_sub,wedge_mul]
  simp [Real.sin_sq_add_cos_sq, add_comm]

theorem orient_polar (t u : ℝ) :
    orient 1 (polar (2*t)) (polar (2*u)) =
      4 * Real.sin t * Real.sin u * Real.sin (u-t) := by
  unfold orient
  rw [polar_diff,polar_diff,mul_comm (((2 * Real.sin t : ℝ) : ℂ)) Complex.I,
    mul_comm (((2 * Real.sin u : ℝ) : ℂ)) Complex.I, mul_assoc, mul_assoc,
    wedge_mul]
  have hi : Complex.I.re ^ 2 + Complex.I.im ^ 2 = 1 := by norm_num
  rw [hi,one_mul,wedge_scale,wedge_polar]
  ring

noncomputable def angular (n i : ℕ) : ℝ := Real.pi * (i:ℝ) / n

theorem vertex_polar (n i : ℕ) :
    OMA.S_oeis_a320422.vertex n i = polar (2 * angular n i) := by
  unfold OMA.S_oeis_a320422.vertex polar angular
  congr 1
  push_cast
  ring

theorem vertex_add (n i j : ℕ) :
    OMA.S_oeis_a320422.vertex n (i+j) =
      OMA.S_oeis_a320422.vertex n i * OMA.S_oeis_a320422.vertex n j := by
  rw [vertex_polar,vertex_polar,vertex_polar,←polar_add]
  congr 1
  push_cast [angular]
  ring

theorem vertex_period {n : ℕ} (hn : 0 < n) (i : ℕ) :
    OMA.S_oeis_a320422.vertex n (i+n) = OMA.S_oeis_a320422.vertex n i := by
  rw [vertex_add,vertex_polar n n]
  have h : angular n n = Real.pi := by
    unfold angular
    exact mul_div_cancel_right₀ _ (by exact_mod_cast hn.ne')
  rw [h,← add_zero (2*Real.pi)]
  have hp := polar_period 0
  rw [zero_add,polar_zero] at hp
  simpa [hp]

/-- Three vertices indexed counterclockwise in less than a full turn have positive area. -/
theorem vertex_orient {n a b c : ℕ} (ab : a < b) (bc : b < c) (hc : c < a+n) :
    0 < orient (OMA.S_oeis_a320422.vertex n a) (OMA.S_oeis_a320422.vertex n b)
      (OMA.S_oeis_a320422.vertex n c) := by
  have hn : 0 < n := by omega
  obtain ⟨j,rfl⟩ : ∃ j, b=a+j := ⟨b-a,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ k, c=a+k := ⟨c-a,by omega⟩
  rw [vertex_add,vertex_add,vertex_polar n a, ← mul_one (polar (2*angular n a)),
    mul_one] -- The shared phase is removed using orient_rotate below.
  have eq := orient_rotate (2*angular n a) 1
    (OMA.S_oeis_a320422.vertex n j) (OMA.S_oeis_a320422.vertex n k)
  rw [mul_one] at eq
  rw [eq,vertex_polar,vertex_polar,orient_polar]
  have pos (r : ℕ) (hr : 0 < r) : 0 < angular n r := by
    unfold angular
    positivity
  have diff : angular n k - angular n j = angular n (k-j) := by
    unfold angular
    push_cast [Nat.cast_sub (show j ≤ k by omega)]
    ring
  have lt (r : ℕ) (hr : r < n) : angular n r < Real.pi := by
    unfold angular
    rw [div_lt_iff₀ (by exact_mod_cast hn)]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hr) Real.pi_pos
  rw [diff]
  exact mul_pos (mul_pos (mul_pos (by norm_num)
    (Real.sin_pos_of_pos_of_lt_pi (pos _ (by omega)) (lt _ (by omega))))
    (Real.sin_pos_of_pos_of_lt_pi (pos _ (by omega)) (lt _ (by omega))))
    (Real.sin_pos_of_pos_of_lt_pi (pos _ (by omega)) (lt _ (by omega)))

end YoungGeometry

namespace YoungGeometry

open Set Topology A338122Cells YoungArrangement
open scoped Classical

theorem orient_combo (p q x y : ℂ) (a b : ℝ) (hab : a+b=1) :
    orient p q (a • x+b • y) = a*orient p q x+b*orient p q y := by
  simp only [orient,wedge,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.smul_re,Complex.smul_im]
  linear_combination ((q.re-p.re)*p.im - (q.im-p.im)*p.re)*hab

theorem orient_mid (p q x y : ℂ) :
    orient p q ((x+y)/2) = (orient p q x + orient p q y) / 2 := by
  have eq : (x+y)/2 = (1/2:ℝ) • x + (1/2:ℝ) • y := by
    simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  rw [eq,orient_combo _ _ _ _ _ _ (by norm_num)]
  ring

theorem orient_left_mid (p x y z : ℂ) :
    orient p ((x+y)/2) z = (orient p x z + orient p y z) / 2 := by
  rw [orient_swap,orient_mid,orient_swap p z x,orient_swap p z y]
  ring

theorem orient_self_left (p q : ℂ) : orient p p q = 0 := by simp [orient,wedge]

theorem orient_self_right (p q : ℂ) : orient p q p = 0 := by simp [orient,wedge]

theorem orient_self (p q : ℂ) : orient p q q = 0 := by unfold orient wedge; ring

theorem orient_continuous (p q : ℂ) : Continuous (orient p q) := by
  unfold orient wedge
  fun_prop

theorem orient_displace (p q z : ℂ) (t : ℝ) :
    orient p q (z + (t : ℂ) * (Complex.I * (q-p))) =
      orient p q z + t * (((q-p).re)^2 + ((q-p).im)^2) := by
  simp only [orient,wedge,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im]
  ring

theorem line_crosses (p q : ℂ) (hne : p ≠ q) (D : Set ℂ) (op : IsOpen D)
    (hz : ∃ z ∈ D, orient p q z = 0) :
    (D ∩ {z | orient p q z < 0}).Nonempty ∧ (D ∩ {z | 0 < orient p q z}).Nonempty := by
  obtain ⟨z,hz,zero⟩ := hz
  obtain ⟨e,he,hball⟩ := Metric.isOpen_iff.mp op z hz
  let t := e / (2 * (‖q-p‖+1))
  have hpos : 0 < t := by positivity
  have hnorm (s : ℝ) (hs : |s| = t) : z + (s:ℂ)*(Complex.I*(q-p)) ∈ Metric.ball z e := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,norm_mul,Complex.norm_I,
      one_mul,Complex.norm_real,Real.norm_eq_abs,hs]
    dsimp [t]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg (q-p)]
  have hlength : 0 < (q-p).re^2+(q-p).im^2 := by
    rw [pow_two,pow_two,← Complex.normSq_apply,Complex.normSq_eq_norm_sq]
    exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm))
  refine ⟨⟨z+((-t:ℝ):ℂ)*(Complex.I*(q-p)),hball (hnorm _ (by simp [abs_of_pos hpos])),?_⟩,
    ⟨z+(t:ℂ)*(Complex.I*(q-p)),hball (hnorm _ (abs_of_pos hpos)),?_⟩⟩
  · change orient _ _ _ < 0
    rw [orient_displace,zero,zero_add]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hpos) hlength
  · change 0 < orient _ _ _
    rw [orient_displace,zero,zero_add]
    exact mul_pos hpos hlength

def cutLine (p q : ℂ) (hne : p ≠ q) : LineCut where
  f := orient p q
  continuous := orient_continuous p q
  convexNeg := by
    intro x hx y hy a b ha hb hab
    change orient p q (a • x+b • y) < 0
    rw [orient_combo _ _ _ _ _ _ hab]
    have hx' : orient p q x < 0 := hx
    have hy' : orient p q y < 0 := hy
    rcases ha.eq_or_lt with h|h
    · have hb' : 0 < b := by linarith
      subst a
      simpa using mul_neg_of_pos_of_neg hb' hy'
    · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg h hx') (mul_nonpos_of_nonneg_of_nonpos hb hy'.le)
  convexPos := by
    intro x hx y hy a b ha hb hab
    change 0 < orient p q (a • x+b • y)
    rw [orient_combo _ _ _ _ _ _ hab]
    have hx' : 0 < orient p q x := hx
    have hy' : 0 < orient p q y := hy
    rcases ha.eq_or_lt with h|h
    · have hb' : 0 < b := by linarith
      subst a
      simpa using mul_pos hb' hy'
    · exact add_pos_of_pos_of_nonneg (mul_pos h hx') (mul_nonneg hb hy'.le)
  convexZero := by
    intro x hx y hy a b ha hb hab
    change orient p q (a • x+b • y) = 0
    rw [orient_combo _ _ _ _ _ _ hab,show orient p q x=0 from hx,show orient p q y=0 from hy]
    ring
  crosses := line_crosses p q hne

def linePoint (p q : ℂ) (x : ℝ) : ℂ := p+(x:ℂ)*(q-p)

theorem linePoint_inj {p q : ℂ} (hne : p ≠ q) : Function.Injective (linePoint p q) := by
  intro u v e
  unfold linePoint at e
  exact_mod_cast mul_right_cancel₀ (sub_ne_zero.mpr hne.symm) (add_left_cancel e)

theorem linePoint_orient (p q : ℂ) (t : ℝ) : orient p q (linePoint p q t) = 0 := by
  simp only [orient,linePoint,add_sub_cancel_left,wedge,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem linePoint_exists {p q z : ℂ} (hne : p ≠ q) (hz : orient p q z = 0) :
    ∃ t, linePoint p q t = z := by
  have one (t : ℝ) : (linePoint p q t).re = p.re + t*(q.re-p.re) := by simp [linePoint,Complex.mul_re]
  have two (t : ℝ) : (linePoint p q t).im = p.im + t*(q.im-p.im) := by simp [linePoint,Complex.mul_im]
  simp only [orient,wedge,Complex.sub_re,Complex.sub_im] at hz
  by_cases h : q.re-p.re=0
  · have h' : q.im-p.im ≠ 0 := by
      intro z
      exact hne (Complex.ext (by linarith) (by linarith))
    refine ⟨(z.im-p.im)/(q.im-p.im), Complex.ext ?_ ?_⟩
    · rw [one,h,mul_zero,add_zero]
      have hzero : (q.im-p.im)*(z.re-p.re)=0 := by rwa [h,zero_mul,zero_sub,neg_eq_zero] at hz
      linarith [ (mul_eq_zero.mp hzero).resolve_left h' ]
    · rw [two,div_mul_cancel₀ _ h']
      ring
  · refine ⟨(z.re-p.re)/(q.re-p.re), Complex.ext ?_ ?_⟩
    · rw [one,div_mul_cancel₀ _ h]
      ring
    · rw [two]
      apply (eq_of_sub_eq_zero)
      field_simp
      linear_combination -hz

def lineChart (p q : ℂ) (hne : p ≠ q) : Chart (cutLine p q hne) where
  point := linePoint p q
  continuous := by unfold linePoint; fun_prop
  injective := linePoint_inj hne
  combo := by
    intro a b x y h
    unfold linePoint
    simp only [Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul]
    have h' : (a : ℂ)+b = 1 := by exact_mod_cast h
    linear_combination -p*h'
  covers := by
    ext z
    exact ⟨fun ⟨t,ht⟩ => ht ▸ linePoint_orient p q t, linePoint_exists hne⟩


end YoungGeometry

namespace YoungGeometry

open Set Topology OMA.S_oeis_a320422 A338122Cells YoungArrangement
open scoped Classical

theorem orient_param (p q a b : ℂ) (t : ℝ) :
    orient p q (linePoint a b t) = (1-t)*orient p q a + t*orient p q b := by
  unfold linePoint orient wedge
  simp only [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem vertex_ne {n i j : ℕ} (hi : i<n) (hj : j<n) (hij : i ≠ j) :
    vertex n i ≠ vertex n j := by
  intro e
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have xlo : 0 ≤ (i:ℝ)/n := by positivity
  have ylo : 0 ≤ (j:ℝ)/n := by positivity
  have xhi : (i:ℝ)/n < 1 := (div_lt_iff₀ hn).mpr (by simpa using (show (i:ℝ)<n by exact_mod_cast hi))
  have yhi : (j:ℝ)/n < 1 := (div_lt_iff₀ hn).mpr (by simpa using (show (j:ℝ)<n by exact_mod_cast hj))
  rw [vertex_polar,vertex_polar] at e
  unfold polar angular at e
  obtain ⟨z,hz⟩ := Complex.exp_eq_exp_iff_exists_int.mp e
  have y := congrArg Complex.im hz
  simp [Complex.mul_im] at y
  have frac : (i:ℝ)/n=(j:ℝ)/n+z := by
    apply mul_left_cancel₀ (a:=2*Real.pi) (by positivity)
    linear_combination y
  have zlo : (-1:ℝ) < z := by linarith
  have zhi : (z:ℝ) < 1 := by linarith
  norm_cast at zlo zhi
  have hz0 : z=0 := by omega
  rw [hz0,Int.cast_zero,add_zero] at frac
  exact hij (by exact_mod_cast ((div_eq_div_iff hn.ne' hn.ne').mp frac |> fun eq => mul_right_cancel₀ hn.ne' eq))

theorem vertex_mod (n i : ℕ) (hn : 0<n) : vertex n (i%n) = vertex n i := by
  have hp (a : ℕ) : ∀ k, vertex n (a+k*n) = vertex n a := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,←add_assoc,vertex_period hn,ih]
  conv_rhs => rw [← Nat.mod_add_div i n, mul_comm n]
  exact (hp (i%n) (i/n)).symm

theorem side_strict {n i j : ℕ} (hi : i<n) (hj : j<n)
    (h0 : j≠i) (h1 : j≠(i+1)%n) :
    0 < orient (vertex n i) (vertex n ((i+1)%n)) (vertex n j) := by
  have hn : 0<n := by omega
  rw [vertex_mod n _ hn]
  by_cases h : i ≤ j
  · have hj' : i+1 < j := by
      by_contra! b
      have e : j=i ∨ j=i+1 := by omega
      rcases e with e|e
      · exact h0 e
      · exact h1 (e.trans (Nat.mod_eq_of_lt (e ▸ hj)).symm)
    exact vertex_orient (by omega) hj' (by omega)
  · rw [← vertex_period hn j]
    apply vertex_orient (by omega)
    · by_contra! h'
      have eq : i+1=j+n := by omega
      have e : (i+1)%n=j := by rw [eq,Nat.add_mod_right,Nat.mod_eq_of_lt hj]
      exact h1 e.symm
    · omega

def hull (n : ℕ) : Set ℂ := convexHull ℝ (range (fun k : Fin n => vertex n k.val))

theorem vertex_hull {n i : ℕ} (hi : i<n) : vertex n i ∈ hull n :=
  subset_convexHull ℝ _ ⟨⟨i,hi⟩,rfl⟩

theorem midpoint_hull {n i : ℕ} (hi : i<n) : edgeMidpoint n i ∈ hull n := by
  have eq : edgeMidpoint n i = (1/2:ℝ) • vertex n i + (1/2:ℝ) • vertex n ((i+1)%n) := by
    unfold edgeMidpoint
    simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    ring
  rw [eq]
  exact (convex_convexHull ℝ _) (vertex_hull hi) (vertex_hull (Nat.mod_lt _ (by omega)))
    (by norm_num) (by norm_num) (by norm_num)

theorem side_nonneg {n i : ℕ} (hi : i<n) :
    hull n ⊆ {z | 0 ≤ orient (vertex n i) (vertex n ((i+1)%n)) z} := by
  apply convexHull_min
  · rintro _ ⟨j,rfl⟩
    change 0 ≤ orient (vertex n i) (vertex n ((i+1)%n)) (vertex n j.val)
    by_cases h0 : j.val=i
    · rw [h0,orient_self_right]
    · by_cases h1 : j.val=(i+1)%n
      · rw [h1,orient_self]
      · exact (side_strict hi j.isLt h0 h1).le
  · intro x hx y hy a b ha hb hab
    change 0 ≤ orient _ _ _
    rw [orient_combo _ _ _ _ _ _ hab]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)

theorem side_ne {n i : ℕ} (hn : 3 ≤ n) (hi : i<n) :
    vertex n i ≠ vertex n ((i+1)%n) := by
  apply vertex_ne hi (Nat.mod_lt _ (by omega))
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hi) with h | h
  · rw [Nat.mod_eq_of_lt h]
    omega
  · change i+1=n at h
    rw [h,Nat.mod_self]
    omega

theorem interior_side {n i : ℕ} (hn : 3 ≤ n) (hi : i<n) {z : ℂ} (hz : z ∈ gonInterior n) :
    0 < orient (vertex n i) (vertex n ((i+1)%n)) z := by
  have hz' : 0 ≤ orient (vertex n i) (vertex n ((i+1)%n)) z :=
    side_nonneg hi (show z ∈ hull n from interior_subset hz)
  rcases hz'.eq_or_lt with h | h
  · obtain ⟨w,hw,hw'⟩ := (line_crosses _ _ (side_ne hn hi) (gonInterior n)
        isOpen_interior ⟨z,hz,h.symm⟩).1
    change orient _ _ _ < 0 at hw'
    exact False.elim ((not_lt_of_ge (side_nonneg hi (interior_subset hw))) hw')
  · exact h

theorem midpoint_on_side (n i : ℕ) :
    orient (vertex n i) (vertex n ((i+1)%n)) (edgeMidpoint n i) = 0 := by
  rw [edgeMidpoint,orient_mid,orient_self,orient_self_right]
  ring

theorem triangle_open_median {p q r : ℂ} (hne : orient p q r ≠ 0) {t : ℝ}
    (ht : 0<t) (htt : t<1) :
    linePoint p ((q+r)/2) t ∈ interior (convexHull ℝ ({p,q,r} : Set ℂ)) := by
  let u (z : ℂ) : ℝ := wedge (z-p) (r-p) / orient p q r
  let v (z : ℂ) : ℝ := wedge (q-p) (z-p) / orient p q r
  let D : Set ℂ := {z | 0<u z ∧ 0<v z ∧ u z + v z < 1}
  have hu : Continuous u := by unfold u wedge; fun_prop
  have hv : Continuous v := by unfold v wedge; fun_prop
  have op : IsOpen D :=
    (isOpen_lt continuous_const hu).inter ((isOpen_lt continuous_const hv).inter
      (isOpen_lt (hu.add hv) continuous_const))
  have rep (z : ℂ) :
      z = (1-u z-v z) • p + u z • q + v z • r := by
    have du : u z * orient p q r = wedge (z-p) (r-p) :=
      div_mul_cancel₀ _ hne
    have dv : v z * orient p q r = wedge (q-p) (z-p) :=
      div_mul_cancel₀ _ hne
    apply Complex.ext
    · apply mul_right_cancel₀ hne
      simp only [Complex.add_re,Complex.smul_re]
      simp only [add_mul,smul_eq_mul,sub_mul,one_mul] at *
      linear_combination (norm := skip) (p.re-q.re)*du+(p.re-r.re)*dv
      simp only [orient,wedge,Complex.sub_re,Complex.sub_im]
      ring
    · apply mul_right_cancel₀ hne
      simp only [Complex.add_im,Complex.smul_im]
      simp only [add_mul,smul_eq_mul,sub_mul,one_mul] at *
      linear_combination (norm := skip) (p.im-q.im)*du+(p.im-r.im)*dv
      simp only [orient,wedge,Complex.sub_re,Complex.sub_im]
      ring
  have sub : D ⊆ convexHull ℝ ({p,q,r} : Set ℂ) := by
    rintro z ⟨hz₁,hz₂,hz₃⟩
    have c1 (x : ℂ) (hx : x∈({p,q,r} : Set ℂ)) : x ∈ convexHull ℝ ({p,q,r} : Set ℂ) :=
      subset_convexHull ℝ _ hx
    have hc := convex_convexHull ℝ ({p,q,r} : Set ℂ)
    have w : (u z/(u z+v z)) • q + (v z/(u z+v z)) • r ∈
        convexHull ℝ ({p,q,r} : Set ℂ) := by
      apply hc (c1 q (by simp)) (c1 r (by simp)) (by positivity) (by positivity)
      rw [←add_div,div_self (by positivity)]
    have z' := hc (c1 p (by simp)) w (by linarith) (by positivity)
      (show 1-u z-v z+(u z+v z)=1 by ring)
    have hz : u z+v z ≠ 0 := by positivity
    simp only [smul_add,smul_smul,mul_div_cancel₀ _ hz] at z'
    rw [← add_assoc,← rep z] at z'
    exact z'
  have ds : D ⊆ interior (convexHull ℝ ({p,q,r} : Set ℂ)) := by
    rw [← op.interior_eq]
    exact interior_mono sub
  apply ds
  change 0 < u _ ∧ 0 < v _ ∧ u _ + v _ < 1
  have hh : u (linePoint p ((q+r)/2) t) = t/2 ∧
      v (linePoint p ((q+r)/2) t) = t/2 := by
    constructor <;> dsimp [u,v] <;> apply (div_eq_iff hne).mpr <;>
        simp [linePoint,orient,wedge,div_eq_mul_inv,Complex.add_re,Complex.sub_re,
          Complex.add_im,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
          Complex.ofReal_im] <;> ring
  rw [hh.1,hh.2]
  constructor
  · positivity
  · constructor
    · positivity
    · linarith

end YoungGeometry

namespace YoungGeometry

open Set Topology OMA.S_oeis_a320422 A338122Cells YoungArrangement
open scoped Classical

abbrev Chord (n : ℕ) :=
  {p : Fin n × Fin n // p.1.val ≠ p.2.val ∧ p.1.val ≠ (p.2.val + 1) % n}

noncomputable abbrev start {n : ℕ} (c : Chord n) : ℂ := vertex n c.val.1.val
noncomputable abbrev finish {n : ℕ} (c : Chord n) : ℂ := edgeMidpoint n c.val.2.val

theorem chord_orient {n : ℕ} (c : Chord n) :
    0 < orient (start c) (vertex n c.val.2.val) (vertex n ((c.val.2.val+1)%n)) := by
  rw [orient_shift]
  exact side_strict c.val.2.isLt c.val.1.isLt c.property.1 c.property.2

theorem chord_ne {n : ℕ} (c : Chord n) : start c ≠ finish c := by
  intro h
  have s := chord_orient c
  rw [orient_shift, h, midpoint_on_side] at s
  exact (lt_irrefl _ s)

noncomputable def chordLine {n : ℕ} (c : Chord n) : LineCut := cutLine (start c) (finish c) (chord_ne c)

theorem chord_open {n : ℕ} (c : Chord n) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    linePoint (start c) (finish c) t ∈ gonInterior n := by
  apply interior_mono (convexHull_mono ?_) (triangle_open_median (chord_orient c).ne' ht.1 ht.2)
  have hp := (show c.val.1.val < n from c.val.1.isLt)
  intro z hz
  rcases (show z=start c ∨ z=vertex n c.val.2.val ∨ z=vertex n ((c.val.2.val+1)%n) by
    simpa only [mem_insert_iff,mem_singleton_iff] using hz) with h|h|h
  · exact ⟨c.val.1,h.symm⟩
  · exact ⟨c.val.2,h.symm⟩
  · exact ⟨⟨_,Nat.mod_lt _ (by omega)⟩,h.symm⟩

theorem chord_middle {n : ℕ} (c : Chord n) :
    (gonInterior n ∩ cut (chordLine c)).Nonempty := by
  refine ⟨linePoint (start c) (finish c) (1/2), chord_open c (by constructor <;> norm_num),?_⟩
  exact linePoint_orient _ _ _

theorem chord_param_of_interior {n : ℕ} (hn : 3 ≤ n) (c : Chord n) {t : ℝ}
    (hz : linePoint (start c) (finish c) t ∈ gonInterior n) : t ∈ Ioo 0 1 := by
  have hs := interior_side hn c.val.1.isLt hz
  have hf := interior_side hn c.val.2.isLt hz
  rw [orient_param,orient_self_right, mul_zero,zero_add] at hs
  rw [orient_param,midpoint_on_side,mul_zero,add_zero] at hf
  have hs' := side_nonneg c.val.1.isLt (midpoint_hull c.val.2.isLt)
  have hf' := side_strict c.val.2.isLt c.val.1.isLt c.property.1 c.property.2
  change 0 ≤ orient _ _ _ at hs'
  constructor
  · by_contra! ht
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg ht hs')) hs
  · by_contra! ht
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith) hf'.le)) hf

theorem linePoint_combo (p q : ℂ) (t : ℝ) : linePoint p q t = (1-t) • p+t • q := by
  simp only [linePoint,Complex.real_smul,Complex.ofReal_sub,Complex.ofReal_one]
  ring

theorem linePoint_zero (p q : ℂ) : linePoint p q 0 = p := by simp [linePoint]

theorem linePoint_one (p q : ℂ) : linePoint p q 1 = q := by simp [linePoint]

theorem chord_cut_iff_segment {n : ℕ} (hn : 3 ≤ n) (c : Chord n) {z : ℂ}
    (hz : z ∈ gonInterior n) : z ∈ cut (chordLine c) ↔ z ∈ segment ℝ (start c) (finish c) := by
  constructor
  · intro hl
    obtain ⟨t,rfl⟩ := linePoint_exists (chord_ne c) hl
    have ht := chord_param_of_interior hn c hz
    rw [linePoint_combo]
    exact ⟨1-t,t,sub_nonneg.mpr ht.2.le,ht.1.le,by ring,rfl⟩
  · rintro ⟨s,t,hs,ht,hst,rfl⟩
    change orient (start c) (finish c) _ = 0
    rw [orient_combo _ _ _ _ _ _ hst,orient_self,orient_self_right]
    ring

theorem vertex_fin_add {n : ℕ} (i j : Fin n) :
    vertex n (i+j).val = vertex n i.val * vertex n j.val := by
  rw [Fin.val_add,vertex_mod n _ (Nat.zero_lt_of_lt i.isLt),vertex_add]

theorem step_fin_val {n : ℕ} [NeZero n] (i : Fin n) :
    (i+1).val=(i.val+1)%n := by
  rw [Fin.val_add]
  change (i.val+(1%n))%n = _
  rw [Nat.add_mod_mod]

theorem midpoint_fin_add {n : ℕ} [NeZero n] (i j : Fin n) :
    edgeMidpoint n (i+j).val = vertex n i.val * edgeMidpoint n j.val := by
  unfold edgeMidpoint
  rw [←step_fin_val,←step_fin_val,add_assoc,vertex_fin_add,vertex_fin_add]
  ring

theorem orient_fin_rotate {n : ℕ} [NeZero n] (i : Fin n) (p q r : ℂ) :
    orient (vertex n i.val * p) (vertex n i.val * q) (vertex n i.val * r) =
      orient p q r := by
  rw [vertex_polar,orient_rotate]

theorem legal_offset {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i k : Fin n) :
    i.val ≠ k.val ∧ i.val ≠ (k.val+1)%n ↔ 0 < (k-i).val ∧ (k-i).val+1<n := by
  rw [←step_fin_val]
  simp only [ne_eq,Fin.val_inj]
  have h0 : i = k ↔ (k-i).val=0 := by
    rw [←(show (0 : Fin n).val = 0 from rfl), Fin.val_inj,sub_eq_zero,eq_comm]
  have h1 : i = k+1 ↔ (k-i).val+1 = n := by
    have e : i=k+1 ↔ (k-i)+1=0 := by
      constructor <;> intro h
      · rw [h]; abel
      · calc i = i+((k-i)+1) := by rw [h,add_zero]
             _ = k+1 := by abel
    rw [e,←Fin.val_inj,step_fin_val]
    change ((k-i).val+1)%n = 0 ↔ _
    have h := (k-i).isLt
    rcases lt_or_eq_of_le (show (k-i).val+1≤n by omega) with hb|hb
    · rw [Nat.mod_eq_of_lt hb]
      omega
    · simp [hb]
  rw [h0,h1]
  have h := (k-i).isLt
  omega

theorem vertex_zero_sign {n k j : ℕ} (hk : 0<k) (hk' : k+1<n)
    (hj : j<n) : let w := orient (vertex n 0) (edgeMidpoint n k) (vertex n j)
      (w = 0 ↔ j=0) ∧ (0<w ↔ k<j) ∧ (w<0 ↔ 0<j ∧ j≤k) := by
  dsimp
  by_cases h0 : j=0
  · subst j
    simp [orient_self_right]
  have npos : 0<n := by omega
  have mid : orient (vertex n 0) (edgeMidpoint n k) (vertex n j) =
      (orient (vertex n 0) (vertex n k) (vertex n j) +
        orient (vertex n 0) (vertex n (k+1)) (vertex n j))/2 := by
    rw [edgeMidpoint,vertex_mod _ _ npos,orient_left_mid]
  rcases lt_or_ge k j with h|h
  · have hp := vertex_orient (n:=n) hk h (by omega)
    have hw : 0 ≤ orient (vertex n 0) (vertex n (k+1)) (vertex n j) := by
      rcases lt_or_eq_of_le (show k+1≤j by omega) with hlt|he
      · exact (vertex_orient (by omega) hlt (by omega)).le
      · rw [he,orient_self]
    have s : 0 < orient (vertex n 0) (edgeMidpoint n k) (vertex n j) := by rw [mid]; linarith
    simp [s,s.ne',not_lt_of_ge s.le,h,not_le_of_gt h,h0]
  · have hw : orient (vertex n 0) (vertex n k) (vertex n j) ≤ 0 := by
      rcases lt_or_eq_of_le h with hlt|he
      · have hp := vertex_orient (n:=n) (a:=0) (by omega) hlt (by omega)
        rw [orient_swap]
        linarith
      · rw [he,orient_self]
    have hp := vertex_orient (n:=n) (a:=0) (show 0<j by omega) (show j<k+1 by omega) (by omega)
    have s : orient (vertex n 0) (edgeMidpoint n k) (vertex n j) < 0 := by
      rw [mid,orient_swap (vertex n 0) (vertex n (k+1))]
      linarith
    simp [s,s.ne,not_lt_of_ge s.le,h,not_lt_of_ge h,h0,show 0<j by omega]

theorem midpoint_zero_sign {n k l : ℕ} (hk : 0<k) (hk' : k+1<n)
    (hl : l<n) : let w := orient (vertex n 0) (edgeMidpoint n k) (edgeMidpoint n l)
      (w = 0 ↔ l=k) ∧ (0<w ↔ k<l) ∧ (w<0 ↔ l<k) := by
  dsimp
  by_cases h0 : l=k
  · subst l
    simp [orient_self]
  have npos : 0<n := by omega
  have mid : orient (vertex n 0) (edgeMidpoint n k) (edgeMidpoint n l) =
      (orient (vertex n 0) (edgeMidpoint n k) (vertex n l) +
        orient (vertex n 0) (edgeMidpoint n k) (vertex n ((l+1)%n)))/2 := by
    exact orient_mid _ _ _ _
  rcases lt_or_gt_of_ne h0 with h|h
  · have hp : orient (vertex n 0) (edgeMidpoint n k) (vertex n l) ≤ 0 := by
      by_cases hl0 : l=0
      · rw [hl0,orient_self_right]
      · exact ((vertex_zero_sign hk hk' hl).2.2.mpr ⟨by omega,h.le⟩).le
    have hw : orient (vertex n 0) (edgeMidpoint n k) (vertex n ((l+1)%n)) < 0 := by
      rw [Nat.mod_eq_of_lt (show l+1<n by omega)]
      exact (vertex_zero_sign hk hk' (by omega)).2.2.mpr ⟨by omega,by omega⟩
    have s : orient (vertex n 0) (edgeMidpoint n k) (edgeMidpoint n l) < 0 := by rw [mid]; linarith
    simp [s,s.ne,not_lt_of_ge s.le,h,not_lt_of_ge h.le,h0]
  · have hp := (vertex_zero_sign hk hk' hl).2.1.mpr h
    have hw : 0 ≤ orient (vertex n 0) (edgeMidpoint n k) (vertex n ((l+1)%n)) := by
      rcases lt_or_eq_of_le (show l+1≤n by omega) with hlt|he
      · rw [Nat.mod_eq_of_lt hlt]
        exact ((vertex_zero_sign hk hk' hlt).2.1.mpr (by omega)).le
      · rw [he,Nat.mod_self,orient_self_right]
    have s : 0 < orient (vertex n 0) (edgeMidpoint n k) (edgeMidpoint n l) := by rw [mid]; linarith
    simp [s,s.ne',not_lt_of_ge s.le,h,not_lt_of_ge h.le,h0]

theorem vertex_sign {n : ℕ} [NeZero n] (hn : 3≤n) (c : Chord n) (j : Fin n) :
    let i := c.val.1
    let k := c.val.2
    let w := orient (start c) (finish c) (vertex n j.val)
    (w = 0 ↔ j=i) ∧ (0<w ↔ (k-i).val<(j-i).val) ∧
      (w<0 ↔ 0<(j-i).val ∧ (j-i).val≤(k-i).val) := by
  dsimp
  obtain ⟨h0,h1⟩ := (legal_offset hn _ _).mp c.property
  have hs := vertex_zero_sign h0 h1 (j-c.val.1).isLt
  have rot := orient_fin_rotate c.val.1 (vertex n (0:Fin n).val)
    (edgeMidpoint n (c.val.2-c.val.1).val) (vertex n (j-c.val.1).val)
  simp only [←vertex_fin_add,←midpoint_fin_add,add_comm c.val.1,zero_add,sub_add_cancel] at rot
  rw [rot]
  dsimp at hs
  have equ : (j-c.val.1).val=0 ↔ j=c.val.1 := by
    rw [←(show (0:Fin n).val=0 from rfl),Fin.val_inj,sub_eq_zero]
  rwa [equ] at hs

theorem midpoint_sign {n : ℕ} [NeZero n] (hn : 3≤n) (c : Chord n) (l : Fin n) :
    let i := c.val.1
    let k := c.val.2
    let w := orient (start c) (finish c) (edgeMidpoint n l.val)
    (w = 0 ↔ l=k) ∧ (0<w ↔ (k-i).val<(l-i).val) ∧ (w<0 ↔ (l-i).val<(k-i).val) := by
  dsimp
  obtain ⟨h0,h1⟩ := (legal_offset hn _ _).mp c.property
  have hs := midpoint_zero_sign h0 h1 (l-c.val.1).isLt
  have rot := orient_fin_rotate c.val.1 (vertex n (0:Fin n).val)
    (edgeMidpoint n (c.val.2-c.val.1).val) (edgeMidpoint n (l-c.val.1).val)
  simp only [←vertex_fin_add,←midpoint_fin_add,add_comm c.val.1,zero_add,sub_add_cancel] at rot
  rw [rot]
  dsimp at hs
  have equ : (l-c.val.1).val=(c.val.2-c.val.1).val ↔ l=c.val.2 := by
    rw [Fin.val_inj,sub_left_inj]
  rwa [equ] at hs

end YoungGeometry

namespace YoungGeometry

open Set Topology OMA.S_oeis_a320422 A338122Cells YoungArrangement
open scoped Classical

def CrossAt {n : ℕ} (c e : Chord n) (z : ℂ) : Prop :=
  z ∈ gonInterior n ∧ z ∈ cut (chordLine c) ∧ z ∈ cut (chordLine e)

def Cross {n : ℕ} (c e : Chord n) : Prop := c ≠ e ∧ ∃ z, CrossAt c e z

theorem cross_symm {n : ℕ} {c e : Chord n} (h : Cross c e) : Cross e c :=
  ⟨h.1.symm, let ⟨z,hz,h₁,h₂⟩ := h.2; ⟨z,hz,h₂,h₁⟩⟩

theorem chord_of_collinear {n : ℕ} [NeZero n] (hn : 3≤n) {c e : Chord n}
    (h₁ : orient (start c) (finish c) (start e)=0)
    (h₂ : orient (start c) (finish c) (finish e)=0) : e=c := by
  apply Subtype.ext (Prod.ext ((vertex_sign hn c e.val.1).1.mp h₁)
    ((midpoint_sign hn c e.val.2).1.mp h₂))

theorem crossAt_unique {n : ℕ} [NeZero n] (hn : 3≤n) {c e : Chord n} (hne : c≠e)
    {z w : ℂ} (hz : CrossAt c e z) (hw : CrossAt c e w) : z=w := by
  obtain ⟨s,hs⟩ := linePoint_exists (chord_ne e) hz.2.2
  obtain ⟨t,ht⟩ := linePoint_exists (chord_ne e) hw.2.2
  by_contra! neq
  have nst : s-t ≠ 0 := by
    intro e
    have ee : s=t := sub_eq_zero.mp e
    exact neq (hs.symm.trans (ee ▸ ht))
  have A : (1-s)*orient (start c) (finish c) (start e) +
      s*orient (start c) (finish c) (finish e)=0 := by
    rw [←orient_param,hs]
    exact hz.2.1
  have B : (1-t)*orient (start c) (finish c) (start e) +
      t*orient (start c) (finish c) (finish e)=0 := by
    rw [←orient_param,ht]
    exact hw.2.1
  have x : (s-t)*(orient (start c) (finish c) (start e) -
      orient (start c) (finish c) (finish e))=0 := by linear_combination B-A
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp x).resolve_left nst)
  rw [←eq] at A
  have z₁ : orient (start c) (finish c) (start e)=0 := by linear_combination A
  exact hne (chord_of_collinear hn z₁ (eq ▸ z₁)).symm

theorem affine_sign {A B t : ℝ} (ht : 0<t) (ht' : t<1)
    (h : (1-t)*A+t*B=0) (hn : A≠0 ∨ B≠0) :
    (0<A ∧ B<0) ∨ (A<0 ∧ 0<B) := by
  have ht₁ : 0 < 1-t := by linarith
  rcases lt_trichotomy A 0 with hA|hA|hA
  · right
    refine ⟨hA,?_⟩
    by_contra! hB
    linarith [mul_neg_of_pos_of_neg ht₁ hA,mul_nonpos_of_nonneg_of_nonpos ht.le hB]
  · subst A
    simp only [ne_eq,not_true_eq_false,false_or] at hn
    simp only [mul_zero,zero_add] at h
    exact False.elim (hn ((mul_eq_zero.mp h).resolve_left ht.ne'))
  · left
    refine ⟨hA,?_⟩
    by_contra! hB
    linarith [mul_pos ht₁ hA,mul_nonneg ht.le hB]

theorem affine_zero {A B : ℝ} (h : (0<A ∧ B<0) ∨ (A<0 ∧ 0<B)) :
    ∃ t ∈ Ioo (0:ℝ) 1, (1-t)*A+t*B=0 := by
  have neg_pos (a b : ℝ) (ha : a<0) (hb : 0<b) :
      ∃ t ∈ Ioo (0:ℝ) 1, (1-t)*a+t*b=0 := by
    have pos : 0 < b-a := by linarith
    refine ⟨-a/(b-a),⟨div_pos (neg_pos.mpr ha) pos, (div_lt_one pos).mpr (by linarith)⟩,?_⟩
    field_simp
    ring
  rcases h with ⟨hA,hB⟩|⟨hA,hB⟩
  · obtain ⟨s,hs,he⟩ := neg_pos B A hB hA
    refine ⟨1-s,⟨by linarith [hs.2], by linarith [hs.1]⟩,?_⟩
    linear_combination he
  · exact neg_pos A B hA hB

def Forward {n : ℕ} (c e : Chord n) : Prop :=
  (e.val.2-c.val.1).val < (c.val.2-c.val.1).val ∧
  (c.val.2-c.val.1).val < (e.val.1-c.val.1).val

def Reverse {n : ℕ} (c e : Chord n) : Prop :=
  0 < (e.val.1-c.val.1).val ∧
  (e.val.1-c.val.1).val ≤ (c.val.2-c.val.1).val ∧
  (c.val.2-c.val.1).val < (e.val.2-c.val.1).val

theorem cross_iff_orientation {n : ℕ} [NeZero n] (hn : 3≤n) (c e : Chord n) :
    Cross c e ↔ Forward c e ∨ Reverse c e := by
  let A := orient (start c) (finish c) (start e)
  let B := orient (start c) (finish c) (finish e)
  have sign : Cross c e ↔ (0<A ∧ B<0) ∨ (A<0 ∧ 0<B) := by
    constructor
    · rintro ⟨hne,z,hz,hc,he⟩
      obtain ⟨t,ht⟩ := linePoint_exists (chord_ne e) he
      have hJ := chord_param_of_interior hn e (ht ▸ hz)
      apply affine_sign hJ.1 hJ.2
      · rw [←orient_param,ht]
        exact hc
      · by_contra! hz
        exact hne (chord_of_collinear hn hz.1 hz.2).symm
    · intro h
      have hne : c≠e := by
        intro e'
        subst e
        rcases h with h|h <;> have he : A=0 := orient_self_right _ _ <;> linarith
      obtain ⟨t,ht,he⟩ := affine_zero h
      refine ⟨hne,linePoint (start e) (finish e) t,chord_open e ht,?_,linePoint_orient _ _ _⟩
      change orient _ _ _=0
      rw [orient_param]
      exact he
  rw [sign]
  dsimp [A,B]
  rw [(vertex_sign hn c e.val.1).2.1,(vertex_sign hn c e.val.1).2.2,
    (midpoint_sign hn c e.val.2).2.1,(midpoint_sign hn c e.val.2).2.2]
  unfold Forward Reverse
  tauto

theorem reverse_iff_swap {n : ℕ} [NeZero n] (c e : Chord n) :
    Reverse c e ↔ Forward e c := by
  let a := e.val.2-c.val.1
  let b := c.val.2-c.val.1
  let d := e.val.1-c.val.1
  have x₁ : c.val.2-e.val.1 = b-d := by dsimp [b,d]; abel
  have x₂ : e.val.2-e.val.1 = a-d := by dsimp [a,d]; abel
  have x₃ : c.val.1-e.val.1 = 0-d := by dsimp [d]; abel
  have key {a b d : Fin n} :
      0<d.val ∧ d.val≤b.val ∧ b.val<a.val ↔
      (b-d).val < (a-d).val ∧ (a-d).val < ((0:Fin n)-d).val := by
    have e₁ := Fin.intCast_val_sub_eq_sub_add_ite b d
    have e₂ := Fin.intCast_val_sub_eq_sub_add_ite a d
    have e₃ := Fin.intCast_val_sub_eq_sub_add_ite (0:Fin n) d
    change ↑(((0:Fin n)-d).val) = (0:ℤ)-d.val + if d≤0 then 0 else n at e₃
    simp only [Fin.le_iff_val_le_val] at e₁ e₂ e₃
    simp only [Fin.val_zero] at e₃
    by_cases ha : d.val≤a.val <;> by_cases hb : d.val≤b.val <;> by_cases hd : d.val≤0 <;>
      simp only [ha,hb,hd,if_true,if_false,Nat.cast_zero] at e₁ e₂ e₃ <;>
      omega
  unfold Reverse Forward
  rw [x₁,x₂,x₃]
  exact key

theorem cross_iff_forward {n : ℕ} [NeZero n] (hn : 3≤n) (c e : Chord n) :
    Cross c e ↔ Forward c e ∨ Forward e c := by
  rw [cross_iff_orientation hn,reverse_iff_swap]

theorem forward_disj {n : ℕ} [NeZero n] (c e : Chord n) :
    Forward c e → ¬ Forward e c := by
  intro h h'
  have hr := (reverse_iff_swap c e).mpr h'
  exact (not_lt_of_ge hr.2.1) h.2

end YoungGeometry

namespace YoungGeometry

open Set Topology OMA.S_oeis_a320422 A338122Cells YoungArrangement
open scoped Classical BigOperators

noncomputable def chordEquiv {n : ℕ} [NeZero n] (hn : 3≤n) :
    Chord n ≃ Fin n × Fin (n-2) where
  toFun c :=
    have h := (legal_offset hn _ _).mp c.property
    ⟨c.val.1,⟨(c.val.2-c.val.1).val-1,by omega⟩⟩
  invFun p :=
    let d : Fin n := ⟨p.2.val+1, by have := p.2.isLt; omega⟩
    ⟨(p.1,d+p.1),(legal_offset hn _ _).mpr (by
      simp only [add_sub_cancel_right]
      change 0<p.2.val+1 ∧ p.2.val+1+1<n
      have := p.2.isLt
      omega)⟩
  left_inv c := by
    have h := (legal_offset hn _ _).mp c.property
    apply Subtype.ext
    refine Prod.ext (by rfl) ?_
    change (⟨(c.val.2-c.val.1).val-1+1,_⟩:Fin n)+c.val.1 = c.val.2
    have e : (⟨(c.val.2-c.val.1).val-1+1,by have := (c.val.2-c.val.1).isLt; omega⟩:Fin n) =
        c.val.2-c.val.1 := Fin.ext (by dsimp; omega)
    rw [e,sub_add_cancel]
  right_inv p := by
    refine Prod.ext (by rfl) ?_
    apply Fin.ext
    change ((⟨p.2.val+1,_⟩:Fin n)+p.1-p.1).val-1=p.2.val
    rw [add_sub_cancel_right]
    simp

theorem chord_card {n : ℕ} [NeZero n] (hn : 3≤n) :
    Fintype.card (Chord n) = n*(n-2) := by
  rw [Fintype.card_congr (chordEquiv hn)]
  simp

abbrev Triple (n : ℕ) := {p : Fin n × Fin n × Fin n // p.1<p.2.1 ∧ p.2.1<p.2.2}

noncomputable def tripleEquiv (n : ℕ) :
    Triple n ≃ {s : Finset (Fin n) // s.card=3} := by
  let f (p : Triple n) : Fin 3 → Fin n := ![p.val.1,p.val.2.1,p.val.2.2]
  have mf (p : Triple n) : StrictMono (f p) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [Fin.lt_def] at hij
    · exact p.property.1
    · exact p.property.1.trans p.property.2
    · exact p.property.2
  let g (s : {s : Finset (Fin n) // s.card=3}) : Fin 3 ↪o Fin n := s.val.orderEmbOfFin s.property
  refine {
    toFun := fun p => ⟨{p.val.1,p.val.2.1,p.val.2.2},?_⟩
    invFun := fun s => ⟨(g s 0,g s 1,g s 2), ⟨(g s).strictMono (by decide),(g s).strictMono (by decide)⟩⟩
    left_inv := ?_
    right_inv := ?_ }
  · simp [Finset.card_insert_of_notMem,p.property.1.ne,p.property.2.ne,
      (p.property.1.trans p.property.2).ne]
  · intro p
    have h : f p = ({p.val.1,p.val.2.1,p.val.2.2} : Finset (Fin n)).orderEmbOfFin
        (by simp [Finset.card_insert_of_notMem,p.property.1.ne,p.property.2.ne,
          (p.property.1.trans p.property.2).ne]) :=
      Finset.orderEmbOfFin_unique _ (by intro x; fin_cases x <;> simp [f]) (mf p)
    apply Subtype.ext
    apply Prod.ext
    · exact (congrFun h 0).symm
    · exact Prod.ext (congrFun h 1).symm (congrFun h 2).symm
  · intro s
    apply Subtype.ext
    change {g s 0,g s 1,g s 2} = s.val
    rw [←Finset.image_orderEmbOfFin_univ s.val s.property]
    ext i
    rw [Finset.mem_image]
    constructor
    · intro h
      rcases (show i=g s 0 ∨ i=g s 1 ∨ i=g s 2 by simpa using h) with h|h|h
      · exact ⟨0,Finset.mem_univ _,h.symm⟩
      · exact ⟨1,Finset.mem_univ _,h.symm⟩
      · exact ⟨2,Finset.mem_univ _,h.symm⟩
    · rintro ⟨j,-,rfl⟩
      fin_cases j <;> simp [g]

theorem triple_card (n : ℕ) : Fintype.card (Triple n) = n.choose 3 := by
  rw [Fintype.card_congr (tripleEquiv n),Fintype.card_finset_len,Fintype.card_fin]

abbrev ForwardPair (n : ℕ) := {p : Chord n × Chord n // Forward p.1 p.2}
abbrev CrossPair (n : ℕ) := {p : Chord n × Chord n // Cross p.1 p.2}

noncomputable def forwardEquiv {n : ℕ} [NeZero n] (hn : 3≤n) :
    ForwardPair n ≃ Fin n × Triple n := by
  let build (i a b d : Fin n) (h₁ : a<b) (h₂ : b<d) : ForwardPair n := by
    have a_lt : a.val<b.val := h₁
    have b_lt : b.val<d.val := h₂
    let c : Chord n := ⟨(i,b+i),(legal_offset hn _ _).mpr (by
      simpa only [add_sub_cancel_right] using
        (show 0<b.val ∧ b.val+1<n by have := d.isLt; omega))⟩
    have hd : ¬ d ≤ a := not_le.mpr (h₁.trans h₂)
    have val := Fin.intCast_val_sub_eq_sub_add_ite a d
    simp only [if_neg hd] at val
    let e : Chord n := ⟨(d+i,a+i),(legal_offset hn _ _).mpr (by
      have sub : a+i-(d+i)=a-d := by abel
      rw [sub]
      have := d.isLt
      omega)⟩
    exact ⟨(c,e),by simpa only [Forward,c,e,add_sub_cancel_right] using And.intro a_lt b_lt⟩
  refine {
    toFun := fun p =>
      ⟨p.val.1.val.1,⟨(p.val.2.val.2-p.val.1.val.1,p.val.1.val.2-p.val.1.val.1,
        p.val.2.val.1-p.val.1.val.1),p.property⟩⟩
    invFun := fun ⟨i,t⟩ => build i t.val.1 t.val.2.1 t.val.2.2 t.property.1 t.property.2
    left_inv := ?_
    right_inv := ?_ }
  · intro p
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · refine Prod.ext (by rfl) ?_
      exact sub_add_cancel _ _
    · exact Prod.ext (sub_add_cancel _ _) (sub_add_cancel _ _)
  · rintro ⟨i,t⟩
    refine Prod.ext (by rfl) ?_
    apply Subtype.ext
    exact Prod.ext (add_sub_cancel_right _ _) (Prod.ext (add_sub_cancel_right _ _)
      (add_sub_cancel_right _ _))

noncomputable def crossEquiv {n : ℕ} [NeZero n] (hn : 3≤n) :
    CrossPair n ≃ (ForwardPair n ⊕ ForwardPair n) := by
  classical
  refine {
    toFun := fun p => if h : Forward p.val.1 p.val.2 then Sum.inl ⟨p.val,h⟩
      else Sum.inr ⟨p.val.swap,((cross_iff_forward hn _ _).mp p.property).resolve_left h⟩
    invFun := fun p => match p with
      | Sum.inl q => ⟨q.val,(cross_iff_forward hn _ _).mpr (Or.inl q.property)⟩
      | Sum.inr q => ⟨q.val.swap,(cross_iff_forward hn _ _).mpr (Or.inr q.property)⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro p
    by_cases h : Forward p.val.1 p.val.2 <;> simp only [h,dite_true,dite_false] <;> rfl
  · intro p
    cases p with
    | inl p => simp only [p.property,dite_true]
    | inr p =>
      have h := forward_disj _ _ p.property
      simp only [Prod.fst_swap,Prod.snd_swap,h,dite_false]
      rfl

/-- The ordered crossing pairs of vertex-to-midpoint chords number twice
the number of choices of a start vertex and three increasing cyclic offsets. -/
theorem crossingPairCount {n : ℕ} [NeZero n] (hn : 3≤n) :
    Nat.card (CrossPair n) = 2*n*n.choose 3 := by
  classical
  have h : Fintype.card (ForwardPair n) = n*n.choose 3 := by
    rw [Fintype.card_congr (forwardEquiv hn),Fintype.card_prod,Fintype.card_fin,triple_card]
  rw [Nat.card_congr (crossEquiv hn),Nat.card_eq_fintype_card,Fintype.card_sum,h]
  ring

end YoungGeometry

namespace YoungGeometry

open Set Topology OMA.S_oeis_a320422 A338122Cells YoungArrangement
open scoped Classical BigOperators

noncomputable def crossPoint {n : ℕ} (p : CrossPair n) : ℂ :=
  Classical.choose p.property.2

theorem crossPoint_spec {n : ℕ} (p : CrossPair n) :
    CrossAt p.val.1 p.val.2 (crossPoint p) := Classical.choose_spec p.property.2

noncomputable def crossSet (n : ℕ) : Finset ℂ := Finset.univ.image (@crossPoint n)

theorem in_crossSet {n : ℕ} {z : ℂ} (hz : z ∈ crossSet n) : z ∈ gonInterior n := by
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hz
  exact (crossPoint_spec p).1

theorem mem_crossSet_of_crossAt {n : ℕ} [NeZero n] (hn : 3≤n) {c e : Chord n}
    (hne : c≠e) {z : ℂ} (hz : CrossAt c e z) : z∈crossSet n := by
  let p : CrossPair n := ⟨(c,e),hne,z,hz⟩
  exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,crossAt_unique hn hne (crossPoint_spec p) hz⟩

noncomputable def incidence (n : ℕ) (z : ℂ) : Finset (Chord n) :=
  Finset.univ.filter (fun c => z ∈ cut (chordLine c))

theorem mem_incidence {n : ℕ} {z : ℂ} {c : Chord n} :
    c ∈ incidence n z ↔ z ∈ cut (chordLine c) := by simp [incidence]

theorem crossSet_degree {n : ℕ} [NeZero n] (hn : 3≤n) {z : ℂ} (hz : z∈gonInterior n) :
    z∈crossSet n ↔ 1 < (incidence n z).card := by
  rw [Finset.one_lt_card_iff]
  constructor
  · intro h
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨p.val.1,p.val.2,mem_incidence.mpr (crossPoint_spec p).2.1,
      mem_incidence.mpr (crossPoint_spec p).2.2,p.property.1⟩
  · rintro ⟨c,e,hc,he,hne⟩
    exact mem_crossSet_of_crossAt hn hne ⟨hz,mem_incidence.mp hc,mem_incidence.mp he⟩

noncomputable def pointsEquiv {n : ℕ} [NeZero n] (hn : 3≤n) :
    CrossPair n ≃ (z : ↥(crossSet n)) × ↥((incidence n z.val).offDiag) := by
  let f (p : CrossPair n) : (z : ↥(crossSet n)) × ↥((incidence n z.val).offDiag) :=
    ⟨⟨crossPoint p,Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩⟩,
      ⟨p.val,Finset.mem_offDiag.mpr ⟨mem_incidence.mpr (crossPoint_spec p).2.1,
        mem_incidence.mpr (crossPoint_spec p).2.2,p.property.1⟩⟩⟩
  let g (q : (z : ↥(crossSet n)) × ↥((incidence n z.val).offDiag)) : CrossPair n :=
    have h := Finset.mem_offDiag.mp q.2.property
    ⟨q.2.val,h.2.2,q.1.val,in_crossSet q.1.property,mem_incidence.mp h.1,mem_incidence.mp h.2.1⟩
  refine ⟨f,g,fun p => rfl,?_⟩
  rintro ⟨z,q⟩
  have h : (f (g ⟨z,q⟩)).1 = z := by
    apply Subtype.ext
    have hz := Finset.mem_offDiag.mp q.property
    exact crossAt_unique hn hz.2.2 (crossPoint_spec (g ⟨z,q⟩))
      ⟨in_crossSet z.property,mem_incidence.mp hz.1,mem_incidence.mp hz.2.1⟩
  exact Sigma.subtype_ext h rfl

theorem crossing_census {n : ℕ} [NeZero n] (hn : 3≤n) :
    (∑ z ∈ crossSet n, (incidence n z).card*((incidence n z).card-1)) =
      2*n*n.choose 3 := by
  have h := crossingPairCount hn
  rw [Nat.card_congr (pointsEquiv hn),Nat.card_eq_fintype_card,Fintype.card_sigma] at h
  simp only [Fintype.card_coe,Finset.offDiag_card] at h
  change (∑ z ∈ (crossSet n).attach, ((incidence n z.val).card*(incidence n z.val).card -
    (incidence n z.val).card)) = _ at h
  rw [Finset.sum_attach (crossSet n) (fun z =>
    (incidence n z).card*(incidence n z).card-(incidence n z).card)] at h
  simpa only [Nat.mul_sub_left_distrib,mul_one] using h

theorem diagonalSet_contains {n : ℕ} (c : Chord n) {z : ℂ}
    (hz : z ∈ segment ℝ (start c) (finish c)) : z∈diagonalSet n := by
  simp only [diagonalSet,mem_iUnion,Finset.mem_range]
  exact ⟨c.val.1.val,c.val.1.isLt,c.val.2.val,c.val.2.isLt,c.property,hz⟩

theorem inside_minus_chords {n : ℕ} (hn : 3≤n) :
    gonInterior n \ diagonalSet n =
      gonInterior n \ covered (@chordLine n) Finset.univ := by
  ext z
  constructor
  · rintro ⟨hz,h⟩
    refine ⟨hz,?_⟩
    intro he
    obtain ⟨c,_,hc⟩ := (mem_covered _ _ _).mp he
    exact h (diagonalSet_contains c ((chord_cut_iff_segment hn c hz).mp hc))
  · rintro ⟨hz,h⟩
    refine ⟨hz,?_⟩
    simp only [diagonalSet,mem_iUnion,Finset.mem_range]
    rintro ⟨i,hi,k,hk,prop,seg⟩
    let c : Chord n := ⟨(⟨i,hi⟩,⟨k,hk⟩),prop⟩
    exact h ((mem_covered _ _ _).mpr ⟨c,Finset.mem_univ _,
      (chord_cut_iff_segment hn c hz).mpr seg⟩)

theorem ncard_components {X : Type*} [TopologicalSpace X] (U : Set X) :
    (connectedComponentIn U '' U).ncard = Nat.card (ConnectedComponents ↥U) := by
  let v (x : U) : {s : Set X // s ∈ connectedComponentIn U '' U} :=
    ⟨connectedComponentIn U x.val,⟨x.val,x.property,rfl⟩⟩
  have hv (x y : U) : v x = v y ↔ ConnectedComponents.mk x = ConnectedComponents.mk y := by
    rw [show ConnectedComponents.mk x = ConnectedComponents.mk y ↔
      connectedComponent x = connectedComponent y from ConnectedComponents.coe_eq_coe]
    rw [Subtype.ext_iff]
    change connectedComponentIn U x.val = connectedComponentIn U y.val ↔ _
    rw [connectedComponentIn_eq_image x.property,connectedComponentIn_eq_image y.property]
    exact Subtype.val_injective.image_injective.eq_iff
  let v' : ConnectedComponents ↥U → {s : Set X // s ∈ connectedComponentIn U '' U} :=
    Quotient.lift v (fun x y h => (hv x y).mpr (Quotient.sound h))
  have b : Function.Bijective v' := by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with
      | _ x =>
        induction y using Quotient.inductionOn with
        | _ y =>
          exact (hv x y).mp
    · rintro ⟨s,x,hx,rfl⟩
      exact ⟨ConnectedComponents.mk ⟨x,hx⟩,rfl⟩
  exact Nat.card_congr (Equiv.ofBijective v' b).symm

theorem faces_census {n : ℕ} [NeZero n] (hn : 3≤n) :
    a n = 1+n*(n-2)+∑ z ∈ crossSet n, ((incidence n z).card-1) := by
  have h := arrangementEuler (gonInterior n) ?_ isOpen_interior
    (convex_convexHull ℝ _).interior (@chordLine n)
    (fun c => lineChart (start c) (finish c) (chord_ne c)) Finset.univ
    (fun c _ => chord_middle c) (crossSet n) (fun _ => in_crossSet)
    (fun c _ e _ h z hz hc he => mem_crossSet_of_crossAt hn h ⟨hz,hc,he⟩)
  · rw [← inside_minus_chords hn] at h
    simpa only [a,tiles,ncard_components,Finset.card_univ,chord_card hn,degree,incidence] using h
  · have hcard := chord_card (n:=n) hn
    have hpos : 0 < Fintype.card (Chord n) := by rw [hcard]; exact Nat.mul_pos (by omega) (by omega)
    haveI : Nonempty (Chord n) := Fintype.card_pos_iff.mp hpos
    obtain ⟨z,hz,_⟩ := chord_middle (Classical.choice (inferInstance : Nonempty (Chord n)))
    exact ⟨z,hz⟩

noncomputable def codeIncidence (n : ℕ) (z : ℂ) : Finset (ℕ × ℕ) :=
  ((Finset.range n).product (Finset.range n)).filter (fun ij =>
    ij.1 ≠ ij.2 ∧ ij.1 ≠ (ij.2+1)%n ∧ z∈segment ℝ (vertex n ij.1) (edgeMidpoint n ij.2))

theorem incidence_exact {n : ℕ} (hn : 3≤n) {z : ℂ} (hz : z∈gonInterior n) :
    (incidence n z).card = (codeIncidence n z).card := by
  apply Finset.card_bij (fun c _ => (c.val.1.val,c.val.2.val))
  · intro c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr c.val.1.isLt,Finset.mem_range.mpr c.val.2.isLt⟩,
      c.property.1,c.property.2,(chord_cut_iff_segment hn c hz).mp (mem_incidence.mp hc)⟩
  · intro c hc e he eq
    apply Subtype.ext
    exact Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))
  · intro p hp
    obtain ⟨hmem,h₁,h₂,hseg⟩ := Finset.mem_filter.mp hp
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp hmem
    let c : Chord n := ⟨(⟨p.1,Finset.mem_range.mp hi⟩,⟨p.2,Finset.mem_range.mp hj⟩),h₁,h₂⟩
    exact ⟨c,mem_incidence.mpr ((chord_cut_iff_segment hn c hz).mpr hseg),rfl⟩

theorem incidence_bound {n : ℕ} (z : ℂ) : (incidence n z).card ≤ n^2 := by
  calc
    _ ≤ Fintype.card (Chord n) := by simp only [incidence,← Finset.card_univ]; exact Finset.card_filter_le _ _
    _ ≤ Fintype.card (Fin n × Fin n) := Fintype.card_le_of_injective _ Subtype.val_injective
    _ = _ := by simp [pow_two]

theorem degree_fiber {n : ℕ} [NeZero n] (hn : 3≤n) (d : ℕ) (hd : 3≤d) :
    {z ∈ gonInterior n | (codeIncidence n z).card=d}.ncard =
      ((crossSet n).filter (fun z => (incidence n z).card=d)).card := by
  have he : {z ∈ gonInterior n | (codeIncidence n z).card=d} =
      ↑((crossSet n).filter (fun z => (incidence n z).card=d)) := by
    ext z
    simp only [mem_setOf_eq,Finset.mem_coe,Finset.mem_filter]
    constructor
    · rintro ⟨hz,h⟩
      rw [←incidence_exact hn hz] at h
      exact ⟨(crossSet_degree hn hz).mpr (by omega),h⟩
    · rintro ⟨hz,h⟩
      exact ⟨in_crossSet hz, (incidence_exact hn (in_crossSet hz)).symm.trans h⟩
  rw [he]
  exact Set.ncard_coe_finset _

end YoungGeometry

namespace YoungGeometry

open Set Topology OMA.S_oeis_a320422 A338122Cells YoungArrangement
open scoped Classical BigOperators

theorem weight_census {n : ℕ} [NeZero n] (hn : 3≤n) (f : ℕ → ℤ)
    (hf : ∀ d : ℕ, 3 ≤ d → ({z ∈ gonInterior n | (codeIncidence n z).card=d}.ncard : ℤ)=f d) :
    (∑ d ∈ Finset.Icc (3:ℕ) (n^2+3), ((d:ℤ)-1)*((d:ℤ)-2)*f d) =
      ∑ z ∈ crossSet n, (((incidence n z).card:ℤ)-1)*(((incidence n z).card:ℤ)-2) := by
  let deg (z : ℂ) := (incidence n z).card
  let w (d : ℕ) : ℤ := ((d:ℤ)-1)*((d:ℤ)-2)
  let I := Finset.Icc (3:ℕ) (n^2+3)
  change ∑ d ∈ I, w d*f d = ∑ z ∈ crossSet n, w (deg z)
  calc
    _ = ∑ d ∈ I, ∑ z ∈ (crossSet n).filter (fun z => deg z=d), w (deg z) := by
      apply Finset.sum_congr rfl
      intro d hd
      have h₃ : 3≤d := (Finset.mem_Icc.mp hd).1
      rw [← hf d h₃,degree_fiber hn d h₃]
      symm
      calc
        _ = ∑ _ ∈ (crossSet n).filter (fun z => deg z=d), w d :=
          Finset.sum_congr rfl (fun z hz => congrArg w (Finset.mem_filter.mp hz).2)
        _ = _ := by simp [deg,mul_comm]
    _ = ∑ z ∈ (crossSet n).filter (fun z => deg z∈I), w (deg z) :=
      Finset.sum_fiberwise_eq_sum_filter _ _ _ _
    _ = _ := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z hz
      by_cases hi : deg z∈I
      · simp [hi]
      · have h := incidence_bound (n:=n) z
        have hlo := (crossSet_degree hn (in_crossSet hz)).mp hz
        have hz2 : deg z=2 := by
          simp only [I,Finset.mem_Icc,not_and_or] at hi
          dsimp [deg] at *
          omega
        simp [hi,hz2,w]

/-- Euler's relation and the crossing count give the weighted region formula
for every regular polygon with at least three sides. -/
theorem youngWeighted {n : ℕ} (hn : 3≤n) (f : ℕ → ℤ)
    (hf : ∀ d : ℕ, 3 ≤ d → ({z ∈ gonInterior n | (codeIncidence n z).card=d}.ncard : ℤ)=f d) :
    6*(a n:ℤ) + 3*(∑ d ∈ Finset.Icc (3:ℕ) (n^2+3), ((d:ℤ)-1)*((d:ℤ)-2)*f d) =
      6*(1+(n:ℤ)*(n-2))+(n:ℤ)^2*(n-1)*(n-2) := by
  letI : NeZero n := ⟨by omega⟩
  let deg (z : ℂ) := (incidence n z).card
  let Z := crossSet n
  have pos (z : ℂ) (hz : z ∈ Z) : 1≤deg z :=
    ((crossSet_degree hn (in_crossSet hz)).mp hz).le
  have hs :
      ((∑ z ∈ Z, (deg z-1) : ℕ) : ℤ) = ∑ z ∈ Z, ((deg z:ℤ)-1) := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl (fun z hz => Nat.cast_sub (pos z hz))
  have hF : (a n:ℤ) = 1+(n:ℤ)*(n-2)+∑ z ∈ Z, ((deg z:ℤ)-1) := by
    have e := congrArg (fun x : ℕ => (x:ℤ)) (faces_census hn)
    change (a n:ℤ) = ((1+n*(n-2)+∑ z ∈ Z, (deg z-1) : ℕ):ℤ) at e
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_sub (show 2≤n by omega),hs] at e
    exact e
  have hP : (∑ z ∈ Z, (deg z:ℤ)*((deg z:ℤ)-1)) = 2*(n:ℤ)*(n.choose 3:ℤ) := by
    have e := congrArg (fun x : ℕ => (x:ℤ)) (crossing_census hn)
    change ((∑ z ∈ Z, (deg z)*(deg z-1) : ℕ):ℤ) = _ at e
    push_cast at e
    rw [←e]
    exact Finset.sum_congr rfl (fun z hz => by rw [Nat.cast_sub (pos z hz),Nat.cast_one])
  have hW : (∑ z ∈ Z, ((deg z:ℤ)-1)*((deg z:ℤ)-2)) =
      (∑ z ∈ Z, (deg z:ℤ)*((deg z:ℤ)-1)) - 2*(∑ z ∈ Z, ((deg z:ℤ)-1)) := by
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  have h₃ : (n.choose 3:ℤ)*3=(n.choose 2:ℤ)*((n:ℤ)-2) := by
    have h := Nat.choose_succ_right_eq n 2
    have e := congrArg (fun x : ℕ => (x:ℤ)) h
    norm_num [Nat.cast_sub (show 2≤n by omega)] at e
    exact e
  have h₂ : (n.choose 2:ℤ)*2=(n:ℤ)*((n:ℤ)-1) := by
    have h := Nat.choose_succ_right_eq n 1
    rw [Nat.choose_one_right] at h
    have e := congrArg (fun x : ℕ => (x:ℤ)) h
    norm_num [Nat.cast_sub (show 1≤n by omega)] at e
    exact e
  rw [weight_census hn f hf,hW,hP]
  linear_combination 6*hF + 2*(n:ℤ)*h₃ + (n:ℤ)*((n:ℤ)-2)*h₂

end YoungGeometry

open OMA.S_oeis_a320422 in
theorem OMA.solution : OMA.R_oeis_a320422_R1.H1 := by
  intro k hk
  exact YoungGeometry.youngWeighted (n:=2*k+1) (by omega)

