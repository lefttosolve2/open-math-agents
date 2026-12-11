import OMAStatements.S_mo_314887
import Mathlib

/-!
The countable real box is a closed subspace of a countable compact-interval box.
On the compact-interval box, the quotient identifying eventually equal sequences
has sigma-compact fibres. Closedness of the quotient map and paracompactness of
its range suffice to separate disjoint closed sets in the box.

The eventual-equality quotient is the nabla product. See K. Kunen,
*On the topological properties of box products*, Trans. AMS 240 (1978), 307–316.
-/

namespace OMA.R_mo_314887_R2

open Set Topology

/-- The eventual-equality quotient map on the countable compact-interval box is closed. -/
def H1 : Prop :=
  let X := ℕ → Set.Icc (-1 : ℝ) 1
  let t : TopologicalSpace X := TopologicalSpace.generateFrom
    {B | ∃ U : ℕ → Set (Set.Icc (-1 : ℝ) 1), (∀ n, IsOpen (U n)) ∧ B = Set.pi Set.univ U}
  let r := fun x y : X => ∃ k : ℕ, ∀ n ≥ k, x n = y n
  @IsClosedMap X (Quot r) t (TopologicalSpace.coinduced (Quot.mk r) t) (Quot.mk r)

/-- The compact-interval nabla product is regular and paracompact. -/
def H2 : Prop :=
  let X := ℕ → Set.Icc (-1 : ℝ) 1
  let t : TopologicalSpace X := TopologicalSpace.generateFrom
    {B | ∃ U : ℕ → Set (Set.Icc (-1 : ℝ) 1), (∀ n, IsOpen (U n)) ∧ B = Set.pi Set.univ U}
  let r := fun x y : X => ∃ k : ℕ, ∀ n ≥ k, x n = y n
  @RegularSpace (Quot r) (TopologicalSpace.coinduced (Quot.mk r) t) ∧
    @ParacompactSpace (Quot r) (TopologicalSpace.coinduced (Quot.mk r) t)

section Box

variable {ι α β : Type} [TopologicalSpace α] [TopologicalSpace β]

private lemma box_basis (α : Type) [TopologicalSpace α] (ι : Type) :
    @TopologicalSpace.IsTopologicalBasis (ι → α)
      (TopologicalSpace.generateFrom {B | ∃ U : ι → Set α, (∀ i, IsOpen (U i)) ∧ B = pi univ U})
      {B | ∃ U : ι → Set α, (∀ i, IsOpen (U i)) ∧ B = pi univ U} := by
  let S : Set (Set (ι → α)) := {B | ∃ U : ι → Set α, (∀ i, IsOpen (U i)) ∧ B = pi univ U}
  letI : TopologicalSpace (ι → α) := TopologicalSpace.generateFrom S
  have hU : univ ∈ S := ⟨fun _ => univ, fun _ => isOpen_univ, by simp⟩
  change @TopologicalSpace.IsTopologicalBasis _ (TopologicalSpace.generateFrom S) S
  have hb : @TopologicalSpace.IsTopologicalBasis _ (TopologicalSpace.generateFrom S) (insert univ S) :=
    TopologicalSpace.isTopologicalBasis_of_subbasis_of_inter rfl (by
      rintro _ ⟨U, hU, rfl⟩ _ ⟨V, hV, rfl⟩
      refine ⟨fun i => U i ∩ V i, fun i => (hU i).inter (hV i), ?_⟩
      ext x
      simp only [mem_inter_iff, mem_pi, mem_univ, forall_const]
      exact forall_and.symm)
  simpa only [insert_eq_of_mem hU] using hb

variable [tα : TopologicalSpace (ι → α)] [tβ : TopologicalSpace (ι → β)]
variable (bα : tα.IsTopologicalBasis {B | ∃ U : ι → Set α, (∀ i, IsOpen (U i)) ∧ B = pi univ U})
variable (bβ : tβ.IsTopologicalBasis {B | ∃ U : ι → Set β, (∀ i, IsOpen (U i)) ∧ B = pi univ U})

include bα in
private lemma box_open (U : ι → Set α) (hU : ∀ i, IsOpen (U i)) : IsOpen (pi univ U) :=
  bα.isOpen ⟨U, hU, rfl⟩

include bα in
private lemma box_eval (i : ι) : Continuous (fun x : ι → α => x i) := by
  classical
  refine continuous_def.mpr fun U hU => ?_
  convert box_open bα (fun j => if j = i then U else univ) (fun j => by split <;> simp_all) using 1
  ext x
  simp only [mem_preimage, mem_pi, mem_univ, forall_const]
  exact ⟨fun h j => by by_cases he : j = i <;> simp_all, fun h => by simpa using h i⟩

include bα in
private lemma box_regular [RegularSpace α] : RegularSpace (ι → α) := by
  refine ((regularSpace_TFAE (ι → α)).out 0 3).mpr fun x s hs => ?_
  obtain ⟨_, ⟨U, ho, rfl⟩, hx, hsub⟩ := bα.mem_nhds_iff.mp hs
  have h (i : ι) : ∃ V ∈ 𝓝 (x i), IsClosed V ∧ V ⊆ U i :=
    exists_mem_nhds_isClosed_subset ((ho i).mem_nhds (hx i trivial))
  choose V hV hc hsubV using h
  have hclosed : IsClosed (pi univ V) := by
    have e : pi univ V = ⋂ i, (fun x : ι → α => x i) ⁻¹' V i := by ext; simp
    rw [e]
    exact isClosed_iInter fun i => (hc i).preimage (box_eval bα i)
  have hn : pi univ (fun i => interior (V i)) ∈ 𝓝 x :=
    (box_open bα _ fun _ => isOpen_interior).mem_nhds
      (fun i _ => mem_interior_iff_mem_nhds.mpr (hV i))
  exact ⟨_, Filter.mem_of_superset hn (fun _ hy i hi => interior_subset (hy i hi)), hclosed,
    fun _ hy => hsub (fun i hi => hsubV i (hy i hi))⟩

include bα in
private lemma box_t2 [T2Space α] : T2Space (ι → α) := by
  refine ⟨fun x y hxy => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra! h
    exact hxy (funext h)
  obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := t2_separation hi
  exact ⟨_, _, hU.preimage (box_eval bα i), hV.preimage (box_eval bα i), hx, hy,
    disjoint_left.mpr fun _ hx hy => disjoint_left.mp hd hx hy⟩

include bα bβ in
private lemma box_map_embedding (f : α → β) (hf : IsEmbedding f) :
    IsEmbedding (fun x : ι → α => f ∘ x) := by
  let F (x : ι → α) := f ∘ x
  have hpre (U : ι → Set β) : F ⁻¹' pi univ U = pi univ (fun i => f ⁻¹' U i) := rfl
  have hF : Continuous F := by
    rw [bβ.eq_generateFrom, continuous_generateFrom_iff]
    rintro _ ⟨U, ho, rfl⟩
    rw [hpre]
    exact box_open bα _ (fun i => (ho i).preimage hf.continuous)
  refine ⟨⟨le_antisymm hF.le_induced ?_⟩, fun x y h => funext fun i => hf.injective (congrFun h i)⟩
  rw [bα.eq_generateFrom, TopologicalSpace.le_generateFrom_iff_subset_isOpen]
  rintro _ ⟨U, ho, rfl⟩
  have h (i : ι) : ∃ V : Set β, IsOpen V ∧ f ⁻¹' V = U i := by
    have hi := ho i
    rw [hf.isInducing.eq_induced] at hi
    exact isOpen_induced_iff.mp hi
  choose V hV hUV using h
  refine isOpen_induced_iff.mpr ⟨_, box_open bβ V hV, ?_⟩
  rw [hpre]
  simp only [hUV]

include bα bβ in
private lemma box_map_closed_embedding (f : α → β) (hf : IsClosedEmbedding f) :
    IsClosedEmbedding (fun x : ι → α => f ∘ x) := by
  refine ⟨box_map_embedding bα bβ f hf.isEmbedding, ?_⟩
  have h : range (fun x : ι → α => f ∘ x) = ⋂ i, (fun y : ι → β => y i) ⁻¹' range f := by
    ext y
    simp only [mem_iInter, mem_preimage, mem_range]
    exact ⟨fun ⟨x, hx⟩ i => ⟨x i, congrFun hx i⟩,
      fun h => by choose x hx using h; exact ⟨x, funext hx⟩⟩
  rw [h]
  exact isClosed_iInter fun i => hf.isClosed_range.preimage (box_eval bβ i)

end Box

/-- Every real has a signed coordinate and a sequence of coordinates that escape to 1 as
its magnitude grows. The latter coordinates vanish locally beyond a finite index. -/
private lemma real_box_embedding :
    ∃ f : ℝ → Option ℕ → Set.Icc (-1 : ℝ) 1,
      @IsClosedEmbedding ℝ (Option ℕ → Set.Icc (-1 : ℝ) 1) inferInstance
        (TopologicalSpace.generateFrom {B | ∃ U : Option ℕ → Set (Set.Icc (-1 : ℝ) 1),
          (∀ i, IsOpen (U i)) ∧ B = pi univ U}) f := by
  let I := Set.Icc (-1 : ℝ) 1
  letI : TopologicalSpace (Option ℕ → I) := TopologicalSpace.generateFrom
    {B | ∃ U : Option ℕ → Set I, (∀ i, IsOpen (U i)) ∧ B = pi univ U}
  have basis := box_basis I (Option ℕ)
  let e := orderIsoIooNegOneOne ℝ
  let a (x : ℝ) : I := ⟨(e x).val, le_of_lt (e x).prop.1, le_of_lt (e x).prop.2⟩
  let m (n : ℕ) (x : ℝ) : I := ⟨min 1 (max 0 (|x| - n)), by
    constructor
    · exact le_min (by norm_num) ((by norm_num : (-1 : ℝ) ≤ 0).trans (le_max_left _ _))
    · exact min_le_left _ _⟩
  let f (x : ℝ) (i : Option ℕ) : I := i.elim (a x) (fun n => m n x)
  have hea : IsEmbedding a := by
    let g : Set.Ioo (-1 : ℝ) 1 → I := fun y => ⟨y.val, y.prop.1.le, y.prop.2.le⟩
    have hg : IsEmbedding g := by
      refine ⟨(IsInducing.subtypeVal.of_comp_iff).mp ?_, ?_⟩
      · exact IsInducing.subtypeVal
      · intro x y h
        exact Subtype.ext (congrArg (fun z : I => z.val) h)
    exact hg.comp e.toHomeomorph.isEmbedding
  have hm (n : ℕ) : Continuous (m n) := by
    apply Continuous.subtype_mk
    fun_prop
  have hzero (n : ℕ) (x : ℝ) (hx : |x| ≤ (n : ℝ)) : (m n x).val = 0 := by
    change min 1 (max 0 (|x| - n)) = 0
    rw [max_eq_left (sub_nonpos.mpr hx), min_eq_right (by norm_num)]
  have hc : Continuous f := by
    apply basis.continuous_iff.mpr
    rintro _ ⟨U, hU, rfl⟩
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    obtain ⟨N, hN⟩ := exists_nat_gt |x|
    let V : Set ℝ := {y | |y| < N} ∩ a ⁻¹' U none ∩ ⋂ n ∈ Finset.range N, m n ⁻¹' U (some n)
    have hv : IsOpen V := ((isOpen_lt continuous_abs continuous_const).inter
      ((hU none).preimage hea.continuous)).inter (isOpen_biInter_finset fun n _ => (hU _).preimage (hm n))
    have hxV : x ∈ V := ⟨⟨hN, hx none trivial⟩, mem_iInter₂.mpr fun n _ => hx (some n) trivial⟩
    refine Filter.mem_of_superset (hv.mem_nhds hxV) fun y hy i _ => ?_
    cases i with
    | none => exact hy.1.2
    | some n =>
      by_cases hn : n < N
      · exact mem_iInter₂.mp hy.2 n (Finset.mem_range.mpr hn)
      · have hn' : (N : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_not_gt hn)
        have hsame : m n y = m n x := Subtype.ext
          ((hzero n y (hy.1.1.le.trans hn')).trans (hzero n x (hN.le.trans hn')).symm)
        change m n y ∈ U (some n)
        rw [hsame]
        exact hx (some n) trivial
  refine ⟨f, ⟨⟨IsInducing.of_comp hc (box_eval basis none) hea.isInducing,
    fun x y h => hea.injective (congrFun h none)⟩, ?_⟩⟩
  letI : T2Space (Option ℕ → I) := box_t2 basis
  rw [← closure_subset_iff_isClosed]
  intro y hy
  by_cases hy1 : ∃ n : ℕ, (y (some n)).val < 1
  · obtain ⟨n, hn⟩ := hy1
    let K : Set ℝ := Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1)
    let W : Set (Option ℕ → I) := {z | (z (some n)).val < 1}
    have hoW : IsOpen W := isOpen_lt (continuous_subtype_val.comp (box_eval basis _)) continuous_const
    have hsub : W ∩ range f ⊆ f '' K := by
      rintro _ ⟨hw, x, rfl⟩
      have hbound : |x| ≤ (n : ℝ) + 1 := by
        by_contra! h
        change min 1 (max 0 (|x| - n)) < 1 at hw
        rw [min_eq_left ((by linarith : (1 : ℝ) ≤ |x| - n).trans (le_max_right _ _))] at hw
        exact lt_irrefl _ hw
      exact ⟨x, abs_le.mp hbound, rfl⟩
    have hy' : y ∈ closure (W ∩ range f) := by
      apply mem_closure_iff.mpr
      intro O hoO hyO
      obtain ⟨z, ⟨hzO, hzW⟩, hz⟩ := mem_closure_iff.mp hy (O ∩ W) (hoO.inter hoW) ⟨hyO, hn⟩
      exact ⟨z, hzO, hzW, hz⟩
    exact image_subset_range _ _ (closure_minimal hsub (isCompact_Icc.image hc).isClosed hy')
  · exfalso
    let U (i : Option ℕ) : Set I := i.elim univ (fun _ => {z | (1 / 2 : ℝ) < z.val})
    have ho : IsOpen (pi univ U) := box_open basis U (by
      intro i; cases i with
      | none => exact isOpen_univ
      | some n => exact isOpen_lt continuous_const continuous_subtype_val)
    have hym : y ∈ pi univ U := by
      intro i _
      cases i with
      | none => exact mem_univ _
      | some n =>
        change (1 / 2 : ℝ) < (y (some n)).val
        have h := le_of_not_gt (fun hn => hy1 ⟨n, hn⟩)
        linarith
    obtain ⟨_, hz, x, rfl⟩ := mem_closure_iff.mp hy _ ho hym
    obtain ⟨N, hN⟩ := exists_nat_gt |x|
    have h : (1 / 2 : ℝ) < (m N x).val := hz (some N) trivial
    rw [hzero N x hN.le] at h
    norm_num at h

/-- A finite initial segment may vary freely inside a single eventual-equality class. -/
private lemma tail_compact {I : Type} [TopologicalSpace I] [CompactSpace I]
    [t : TopologicalSpace (ℕ → I)]
    (b : t.IsTopologicalBasis {B | ∃ U : ℕ → Set I, (∀ n, IsOpen (U n)) ∧ B = pi univ U})
    (x : ℕ → I) (k : ℕ) : IsCompact {y : ℕ → I | ∀ n ≥ k, y n = x n} := by
  let F (z : Fin k → I) (n : ℕ) : I := if h : n < k then z ⟨n, h⟩ else x n
  have hF : Continuous F := by
    rw [b.eq_generateFrom, continuous_generateFrom_iff]
    rintro _ ⟨U, ho, rfl⟩
    by_cases hx : ∀ n ≥ k, x n ∈ U n
    · have he : F ⁻¹' pi univ U = ⋂ i : Fin k, (fun z : Fin k → I => z i) ⁻¹' U i := by
        ext z
        simp only [mem_preimage, mem_pi, mem_univ, forall_const, mem_iInter]
        refine ⟨fun h i => by simpa [F, i.isLt] using h i, fun h n => ?_⟩
        by_cases hn : n < k
        · simpa [F, hn] using h ⟨n, hn⟩
        · simpa [F, hn] using hx n (Nat.le_of_not_gt hn)
      rw [he]
      exact isOpen_iInter_of_finite fun i => (ho i).preimage (continuous_apply i)
    · have he : F ⁻¹' pi univ U = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun z hz => hx fun n hn => ?_
        simpa [F, Nat.not_lt_of_ge hn] using hz n trivial
      rw [he]
      exact isOpen_empty
  have he : range F = {y | ∀ n ≥ k, y n = x n} := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨z, rfl⟩ n hn
      simp [F, Nat.not_lt_of_ge hn]
    · intro hy
      refine ⟨fun i => y i, funext fun n => ?_⟩
      by_cases hn : n < k
      · simp [F, hn]
      · simpa [F, hn] using (hy n (Nat.le_of_not_gt hn)).symm
  exact he ▸ isCompact_range hF

/-- A paracompact base permits these fibrewise separations to patch locally finitely. -/
private lemma normal_of_closed_paracompact_quotient {X Y : Type}
    [TopologicalSpace X] [RegularSpace X] [TopologicalSpace Y] [RegularSpace Y] [ParacompactSpace Y]
    {q : X → Y} (hc : Continuous q) (hq : IsClosedMap q)
    (hf : ∀ y, ∃ K : ℕ → Set X, (∀ n, IsCompact (K n)) ∧ q ⁻¹' {y} = ⋃ n, K n) :
    NormalSpace X := by
  classical
  refine ⟨fun A B hA hB hd => ?_⟩
  have localSep (y : Y) : ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ ∃ U : Set X,
      IsOpen U ∧ A ∩ q ⁻¹' V ⊆ U ∧ Disjoint (closure U) (B ∩ q ⁻¹' V) := by
    obtain ⟨K, hK, hEq⟩ := hf y
    have cover (S T : Set X) (hS : IsClosed S) (hT : IsClosed T) (hST : Disjoint S T) :
        HasSeparatingCover (S ∩ q ⁻¹' {y}) T := by
      have h (n : ℕ) : ∃ U, IsOpen U ∧ K n ∩ S ⊆ U ∧ Disjoint (closure U) T := by
        have sep := SeparatedNhds.of_isCompact_isClosed ((hK n).inter_right hS) hT
          (hST.mono_left inter_subset_right)
        obtain ⟨U, _, hU, hW, hSU, hTW, hUW⟩ := sep
        exact ⟨U, hU, hSU, (hUW.closure_left hW).mono_right hTW⟩
      choose U hU hSU hUT using h
      refine ⟨U, ?_, fun n => ⟨hU n, hUT n⟩⟩
      intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hEq ▸ hx.2)
      exact mem_iUnion.mpr ⟨n, hSU n ⟨hn, hx.1⟩⟩
    obtain ⟨U, hUcov, hU⟩ := cover A B hA hB hd
    -- Separate the compact layers from B, then patch within the fibre to avoid B in the closure.
    have sep : SeparatedNhds (A ∩ q ⁻¹' {y}) (B ∩ q ⁻¹' {y}) :=
      hasSeparatingCovers_iff_separatedNhds.mp
        ⟨⟨U, hUcov, fun n => ⟨(hU n).1, (hU n).2.mono_right inter_subset_left⟩⟩,
          let ⟨W, hWcov, hW⟩ := cover B A hB hA hd.symm
          ⟨W, hWcov, fun n => ⟨(hW n).1, (hW n).2.mono_right inter_subset_left⟩⟩⟩
    obtain ⟨O, P, hO, hP, hAO, hBP, hOP⟩ := sep
    let V := (q '' ((A \ O) ∪ (B \ P)))ᶜ
    have hV : IsOpen V := (hq _ ((hA.sdiff hO).union (hB.sdiff hP))).isOpen_compl
    have hyV : y ∈ V := by
      rintro ⟨x, (hx | hx), he⟩
      · exact hx.2 (hAO ⟨hx.1, he⟩)
      · exact hx.2 (hBP ⟨hx.1, he⟩)
    have hAV : A ∩ q ⁻¹' V ⊆ O := fun x hx => by
      by_contra h
      exact hx.2 ⟨x, Or.inl ⟨hx.1, h⟩, rfl⟩
    have hBV : B ∩ q ⁻¹' V ⊆ P := fun x hx => by
      by_contra h
      exact hx.2 ⟨x, Or.inr ⟨hx.1, h⟩, rfl⟩
    -- Shrinking the refinement in the base below keeps each closure inside q⁻¹(V).
    exact ⟨V, hV, hyV, O, hO, hAV, (hOP.closure_left hP).mono_right hBV⟩
  choose V hV hyV U hU hAU hUB using localSep
  have shrink (y : Y) : ∃ K ∈ 𝓝 y, IsClosed K ∧ K ⊆ V y :=
    exists_mem_nhds_isClosed_subset ((hV y).mem_nhds (hyV y))
  choose K hKy hK hKV using shrink
  have hcov : ⋃ y, interior (K y) = univ :=
    eq_univ_of_forall fun y => mem_iUnion.mpr ⟨y, mem_interior_iff_mem_nhds.mpr (hKy y)⟩
  obtain ⟨W, hW, hWcov, hWF, hsub⟩ := precise_refinement (fun y => interior (K y))
    (fun _ => isOpen_interior) hcov
  have ha (y : Y) : W y ⊆ V y := (hsub y).trans (interior_subset.trans (hKV y))
  let O (i : Y) := q ⁻¹' W i ∩ U i
  have hOF : LocallyFinite O := (hWF.preimage_continuous hc).subset fun _ => inter_subset_left
  have hO : IsOpen (⋃ i, O i) := isOpen_iUnion fun i => ((hW i).preimage hc).inter (hU _)
  have hAcov : A ⊆ ⋃ i, O i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hWcov.symm ▸ mem_univ (q x))
    exact mem_iUnion.mpr ⟨i, hi, hAU _ ⟨hx, ha i hi⟩⟩
  refine ⟨_, _, hO, isClosed_closure.isOpen_compl, hAcov, ?_, disjoint_compl_right.mono_left subset_closure⟩
  rw [hOF.closure_iUnion]
  intro x hx hxO
  obtain ⟨i, hi⟩ := mem_iUnion.mp hxO
  have hk : x ∈ q ⁻¹' K i := closure_minimal (t := q ⁻¹' K i)
    (fun z (hz : z ∈ O i) => show q z ∈ K i from interior_subset (hsub i hz.1))
    ((hK i).preimage hc) hi
  exact disjoint_left.mp (hUB i) (closure_mono inter_subset_right hi) ⟨hx, hKV i hk⟩

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → type_of% @OMA.S_mo_314887.main := by
  classical
  intro h1 h2
  let I := Set.Icc (-1 : ℝ) 1
  let X := ℕ → I
  let t : TopologicalSpace X := TopologicalSpace.generateFrom
    {B | ∃ U : ℕ → Set I, (∀ i, IsOpen (U i)) ∧ B = pi univ U}
  letI : TopologicalSpace X := t
  let r (x y : X) := ∃ k : ℕ, ∀ n ≥ k, x n = y n
  let q : X → Quot r := Quot.mk r
  letI : TopologicalSpace (Quot r) := TopologicalSpace.coinduced q t
  have bx := box_basis I ℕ
  letI : RegularSpace X := box_regular bx
  letI : RegularSpace (Quot r) := h2.1
  letI : ParacompactSpace (Quot r) := h2.2
  have hq : Continuous q := continuous_coinduced_rng
  have hre : Equivalence r := ⟨fun _ => ⟨0, fun _ _ => rfl⟩,
    fun ⟨k, hk⟩ => ⟨k, fun n hn => (hk n hn).symm⟩,
    fun ⟨j, hj⟩ ⟨k, hk⟩ => ⟨max j k, fun n hn =>
      (hj n ((le_max_left _ _).trans hn)).trans (hk n ((le_max_right _ _).trans hn))⟩⟩
  have hr (x z : X) (h : q x = q z) : r x z :=
    hre.eqvGen_iff.mp (Quot.eqvGen_exact (show Quot.mk r x = Quot.mk r z from h))
  letI : NormalSpace X := normal_of_closed_paracompact_quotient hq h1 (by
    intro y
    obtain ⟨z, rfl⟩ := Quot.exists_rep y
    refine ⟨fun k => {x | ∀ n ≥ k, x n = z n}, tail_compact bx z, ?_⟩
    ext x
    simp only [mem_preimage, mem_singleton_iff, mem_iUnion, mem_ofPred_eq]
    exact ⟨hr x z, fun he => Quot.sound (r := r) he⟩)
  obtain ⟨f, hf⟩ := real_box_embedding
  let J := Option ℕ
  letI : TopologicalSpace (J → I) := TopologicalSpace.generateFrom
    {B | ∃ U : J → Set I, (∀ i, IsOpen (U i)) ∧ B = pi univ U}
  letI : TopologicalSpace (ℕ → J → I) := TopologicalSpace.generateFrom
    {B | ∃ U : ℕ → Set (J → I), (∀ i, IsOpen (U i)) ∧ B = pi univ U}
  letI : TopologicalSpace (ℕ → ℝ) := OMA.S_mo_314887.boxTopology
  have hB : (inferInstance : TopologicalSpace (ℕ → ℝ)).IsTopologicalBasis
      {B | ∃ U : ℕ → Set ℝ, (∀ i, IsOpen (U i)) ∧ B = pi univ U} := box_basis ℝ ℕ
  have hbJ := box_basis (J → I) ℕ
  suffices NormalSpace (ℕ → J → I) from (box_map_closed_embedding hB hbJ f hf).normalSpace
  let e := Denumerable.eqv (ℕ × J)
  let F (x : ℕ → J → I) (n : ℕ) := x (e.symm n).1 (e.symm n).2
  let G (y : ℕ → I) (i : ℕ) (j : J) := y (e (i, j))
  have hg : Function.LeftInverse G F := fun x => funext fun i => funext fun j => by simp [F, G]
  have hf' : Function.LeftInverse F G := fun y => funext fun n => by
    change y (e ((e.symm n).1, (e.symm n).2)) = y n
    rw [Prod.eta, e.apply_symm_apply]
  have hG : Continuous G := by
    apply hbJ.continuous_iff.mpr
    rintro _ ⟨U, hU, rfl⟩
    apply bx.isOpen_iff.mpr
    intro y hy
    have h (i : ℕ) := (box_basis I J).isOpen_iff.mp (hU i) (G y i) (hy i trivial)
    choose B hB hmem hsub using h
    choose V ho he using hB
    refine ⟨pi univ (fun n => V (e.symm n).1 (e.symm n).2), ⟨_, fun n => ho _ _, rfl⟩,
      ?_, ?_⟩
    · intro n _
      have hh := hmem (e.symm n).1
      rw [he (e.symm n).1] at hh
      simpa [G] using hh (e.symm n).2 trivial
    · intro z hz i _
      apply hsub i
      rw [he i]
      intro j _
      simpa [G] using hz (e (i, j)) trivial
  have hF : Continuous F := by
    apply bx.continuous_iff.mpr
    rintro _ ⟨U, hU, rfl⟩
    have he : F ⁻¹' pi univ U = pi univ (fun i => pi univ (fun j => U (e (i, j)))) := by
      ext x
      simp only [mem_preimage, mem_pi, mem_univ, forall_const]
      constructor
      · intro h i j
        simpa [F] using h (e (i, j))
      · intro h n
        simpa [F] using h (e.symm n).1 (e.symm n).2
    rw [he]
    exact box_open hbJ _ (fun i => box_open (box_basis I J) _ fun _ => hU _)
  let homeo : (ℕ → J → I) ≃ₜ X := ⟨⟨F, G, hg, hf'⟩, hF, hG⟩
  exact homeo.isClosedEmbedding.normalSpace

end OMA.R_mo_314887_R2
