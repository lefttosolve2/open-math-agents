import OMAStatements.S_mo_492011
import Mathlib

/-!
# Disproof of MO 492011: Not every admissible topological ring is compactly generated

We construct a separated, complete, commutative admissible topological ring `CounterRing` which is
not compactly generated (and in fact has a principal nilpotent ideal of definition `I = (ε)` with
`I ^ 2 = 0`):

* `CounterRing := DualNumber (ℝ → ℤ)` (dual numbers `(ℝ → ℤ)[ε] / (ε²)`).
* For every countable subset `C ⊆ ℝ`, `openIdeal C := {x | x.fst = 0 ∧ ∀ r ∈ C, x.snd r = 0}` is an
  ideal of `CounterRing`. These ideals form a `RingSubgroupsBasis`, equipping `CounterRing` with a
  Hausdorff, complete, linear ring topology in which `I = openIdeal ∅ = (ε)` is an open ideal of
  definition with `I ^ 2 = ⊥`.
* Every compact subset of `CounterRing` is finite: any infinite subset yields a sequence of
  distinct elements separated by a countable set of coordinates `C`, whose open cosets form a
  disjoint open cover with no finite subcover.
* Consequently `{0}` is open in `TopologicalSpace.compactlyGenerated CounterRing` (its preimage
  under any continuous map from a compact Hausdorff space is the complement of the preimage of a
  finite closed set), whereas `{0}` is not open in `CounterRing` because `ℝ` is uncountable.
-/

namespace OMA.P_mo_492011

open OMA.S_mo_492011

/-- The dual numbers `(ℝ → ℤ)[ε] / (ε²)`. -/
abbrev CounterRing : Type := DualNumber (ℝ → ℤ)

/-- Countable subsets of `ℝ`, indexing our filter basis of open ideals. -/
abbrev CountableSet : Type := {C : Set ℝ // C.Countable}

private def emptyCountable : CountableSet := ⟨∅, Set.countable_empty⟩

private def singletonCountable (r : ℝ) : CountableSet := ⟨{r}, Set.countable_singleton r⟩

private instance : Nonempty CountableSet := ⟨emptyCountable⟩

private lemma openIdeal_add_mem {C : CountableSet} {a b : CounterRing}
    (ha : a.fst = 0 ∧ ∀ r ∈ C.1, a.snd r = 0)
    (hb : b.fst = 0 ∧ ∀ r ∈ C.1, b.snd r = 0) :
    (a + b).fst = 0 ∧ ∀ r ∈ C.1, (a + b).snd r = 0 := by
  refine ⟨?_, ?_⟩
  · simp [ha.1, hb.1]
  · intro r hr
    simp [ha.2 r hr, hb.2 r hr]

private lemma openIdeal_smul_mem {C : CountableSet} (c : CounterRing) {x : CounterRing}
    (hx : x.fst = 0 ∧ ∀ r ∈ C.1, x.snd r = 0) :
    (c • x).fst = 0 ∧ ∀ r ∈ C.1, (c • x).snd r = 0 := by
  refine ⟨?_, ?_⟩
  · change (c * x).fst = 0
    simp [hx.1]
  · intro r hr
    change (c * x).snd r = 0
    simp [hx.1, hx.2 r hr]

/-- For each countable `C ⊆ ℝ`, the ideal of elements `(0, f)` vanishing on `C`. -/
private def openIdeal (C : CountableSet) : Ideal CounterRing where
  carrier := {x : CounterRing | x.fst = 0 ∧ ∀ r ∈ C.1, x.snd r = 0}
  add_mem' := openIdeal_add_mem
  zero_mem' := ⟨rfl, fun _ _ => rfl⟩
  smul_mem' := openIdeal_smul_mem

private lemma mem_openIdeal_iff {C : CountableSet} {x : CounterRing} :
    x ∈ openIdeal C ↔ x.fst = 0 ∧ ∀ r ∈ C.1, x.snd r = 0 := Iff.rfl

private def basisSubgroups (C : CountableSet) : AddSubgroup CounterRing :=
  (openIdeal C).toAddSubgroup

private lemma ringSubgroupsBasis : RingSubgroupsBasis basisSubgroups where
  inter C₁ C₂ := by
    refine ⟨⟨C₁.1 ∪ C₂.1, C₁.2.union C₂.2⟩, ?_⟩
    intro x hx
    exact ⟨⟨hx.1, fun r hr => hx.2 r (Or.inl hr)⟩, ⟨hx.1, fun r hr => hx.2 r (Or.inr hr)⟩⟩
  mul C := by
    refine ⟨C, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    exact (openIdeal C).mul_mem_left a hb
  leftMul a C := by
    refine ⟨C, ?_⟩
    intro x hx
    exact (openIdeal C).mul_mem_left a hx
  rightMul a C := by
    refine ⟨C, ?_⟩
    intro x hx
    exact (openIdeal C).mul_mem_right a hx

private def counterTopology : TopologicalSpace CounterRing :=
  ringSubgroupsBasis.topology

private lemma counterIsTopologicalRing :
    @IsTopologicalRing CounterRing counterTopology _ :=
  ringSubgroupsBasis.toRingFilterBasis.isTopologicalRing

private lemma nhds_zero_hasBasis :
    (@nhds CounterRing counterTopology 0).HasBasis
      (fun _ : CountableSet => True) (fun C => (openIdeal C : Set CounterRing)) :=
  ringSubgroupsBasis.hasBasis_nhds_zero

private lemma mem_nhds_zero_openIdeal (C : CountableSet) :
    (openIdeal C : Set CounterRing) ∈ @nhds CounterRing counterTopology 0 :=
  nhds_zero_hasBasis.mem_of_mem trivial

private lemma isOpen_openIdeal (C : CountableSet) :
    @IsOpen CounterRing counterTopology (openIdeal C : Set CounterRing) := by
  let : TopologicalSpace CounterRing := counterTopology
  let : IsTopologicalRing CounterRing := counterIsTopologicalRing
  exact AddSubgroup.isOpen_of_mem_nhds (openIdeal C).toAddSubgroup (mem_nhds_zero_openIdeal C)

private lemma isOpen_coset (x : CounterRing) (C : CountableSet) :
    @IsOpen CounterRing counterTopology {y : CounterRing | y - x ∈ openIdeal C} := by
  let : TopologicalSpace CounterRing := counterTopology
  let : IsTopologicalRing CounterRing := counterIsTopologicalRing
  exact (isOpen_openIdeal C).preimage (continuous_id.sub continuous_const)

private lemma counterT2Space : @T2Space CounterRing counterTopology := by
  let : TopologicalSpace CounterRing := counterTopology
  let : IsTopologicalRing CounterRing := counterIsTopologicalRing
  rw [t2Space_iff]
  intro x y hxy
  by_cases hfst : x.fst = y.fst
  · have hsnd : x.snd ≠ y.snd := by
      intro hsnd
      apply hxy
      exact TrivSqZeroExt.ext hfst hsnd
    have hne : ∃ r : ℝ, x.snd r ≠ y.snd r := by
      by_contra hall
      push Not at hall
      exact hsnd (funext hall)
    rcases hne with ⟨r, hr⟩
    refine ⟨{z | z - x ∈ openIdeal (singletonCountable r)},
      {z | z - y ∈ openIdeal (singletonCountable r)},
      isOpen_coset x _, isOpen_coset y _, ?_, ?_, ?_⟩
    · simp [mem_openIdeal_iff]
    · simp [mem_openIdeal_iff]
    · rw [Set.disjoint_left]
      intro z hzx hzy
      have h1 : (z - x).snd r = 0 := hzx.2 r rfl
      have h2 : (z - y).snd r = 0 := hzy.2 r rfl
      have hx' : z.snd r = x.snd r := sub_eq_zero.mp h1
      have hy' : z.snd r = y.snd r := sub_eq_zero.mp h2
      exact hr (hx'.symm.trans hy')
  · refine ⟨{z | z - x ∈ openIdeal emptyCountable},
      {z | z - y ∈ openIdeal emptyCountable},
      isOpen_coset x _, isOpen_coset y _, ?_, ?_, ?_⟩
    · simp [mem_openIdeal_iff]
    · simp [mem_openIdeal_iff]
    · rw [Set.disjoint_left]
      intro z hzx hzy
      have hx' : z.fst = x.fst := sub_eq_zero.mp hzx.1
      have hy' : z.fst = y.fst := sub_eq_zero.mp hzy.1
      exact hfst (hx'.symm.trans hy')

private lemma counterIsLinearTopology :
    @IsLinearTopology CounterRing CounterRing _ _ _ counterTopology := by
  let : TopologicalSpace CounterRing := counterTopology
  refine ⟨⟨fun U => ?_⟩⟩
  constructor
  · intro hU
    rcases nhds_zero_hasBasis.mem_iff.mp hU with ⟨C, -, hCU⟩
    exact ⟨openIdeal C, mem_nhds_zero_openIdeal C, hCU⟩
  · rintro ⟨N, hN, hNU⟩
    exact Filter.mem_of_superset hN hNU

private lemma openIdeal_empty_sq :
    (openIdeal emptyCountable) ^ 2 = ⊥ := by
  rw [sq, eq_bot_iff, Ideal.mul_le]
  intro a ha b hb
  rw [Ideal.mem_bot]
  apply TrivSqZeroExt.ext
  · change (a * b).fst = 0
    simp [ha.1, hb.1]
  · change (a * b).snd = 0
    simp [ha.1, hb.1]

private lemma counterIsAdmissible :
    @IsAdmissibleRing CounterRing _ counterTopology := by
  let : TopologicalSpace CounterRing := counterTopology
  refine ⟨counterIsLinearTopology, openIdeal emptyCountable, isOpen_openIdeal emptyCountable, ?_⟩
  intro U hU
  refine ⟨2, by omega, ?_⟩
  rw [openIdeal_empty_sq]
  intro x hx
  have hx0 : x = 0 := Ideal.mem_bot.mp hx
  subst hx0
  exact mem_of_mem_nhds hU

private lemma cauchy_exists_mem_openIdeal {l : Filter CounterRing}
    (hl : @Cauchy CounterRing
      (@IsTopologicalAddGroup.rightUniformSpace CounterRing _ counterTopology
        (@IsTopologicalRing.to_topologicalAddGroup CounterRing _ counterTopology
          counterIsTopologicalRing)) l)
    (C : CountableSet) :
    ∃ S ∈ l, ∀ a ∈ S, ∀ b ∈ S, b - a ∈ openIdeal C := by
  let : TopologicalSpace CounterRing := counterTopology
  let : IsTopologicalRing CounterRing := counterIsTopologicalRing
  let : UniformSpace CounterRing := IsTopologicalAddGroup.rightUniformSpace CounterRing
  have hmem : {p : CounterRing × CounterRing | p.2 - p.1 ∈ openIdeal C} ∈
      uniformity CounterRing := by
    rw [uniformity_eq_comap_nhds_zero' CounterRing]
    exact ⟨(openIdeal C : Set CounterRing), mem_nhds_zero_openIdeal C, fun p hp => by
      simpa [sub_eq_add_neg] using hp⟩
  have hprod : {p : CounterRing × CounterRing | p.2 - p.1 ∈ openIdeal C} ∈ l ×ˢ l := hl.2 hmem
  rcases Filter.mem_prod_iff.mp hprod with ⟨S₁, hS₁, S₂, hS₂, hsub⟩
  refine ⟨S₁ ∩ S₂, Filter.inter_mem hS₁ hS₂, fun a ha b hb => ?_⟩
  exact hsub (Set.mk_mem_prod ha.1 hb.2)

private lemma counterCompleteSpace :
    @CompleteSpace CounterRing
      (@IsTopologicalAddGroup.rightUniformSpace CounterRing _ counterTopology
        (@IsTopologicalRing.to_topologicalAddGroup CounterRing _ counterTopology
          counterIsTopologicalRing)) := by
  let : TopologicalSpace CounterRing := counterTopology
  let : IsTopologicalRing CounterRing := counterIsTopologicalRing
  let : UniformSpace CounterRing := IsTopologicalAddGroup.rightUniformSpace CounterRing
  rw [completeSpace_iff_isComplete_univ]
  intro l hl _
  have : l.NeBot := hl.1
  have h0 := cauchy_exists_mem_openIdeal hl emptyCountable
  let S₀ : Set CounterRing := Classical.choose h0
  have hS₀_mem : S₀ ∈ l := (Classical.choose_spec h0).1
  have hS₀_diff : ∀ a ∈ S₀, ∀ b ∈ S₀, b - a ∈ openIdeal emptyCountable :=
    (Classical.choose_spec h0).2
  have hS₀_ne : S₀.Nonempty := Filter.nonempty_of_mem hS₀_mem
  let a₀ : CounterRing := Classical.choose hS₀_ne
  have ha₀ : a₀ ∈ S₀ := Classical.choose_spec hS₀_ne
  have hr_ex : ∀ r : ℝ, ∃ S ∈ l, ∀ a ∈ S, ∀ b ∈ S, b - a ∈ openIdeal (singletonCountable r) :=
    fun r => cauchy_exists_mem_openIdeal hl (singletonCountable r)
  let Sr : ℝ → Set CounterRing := fun r => Classical.choose (hr_ex r)
  have hSr_mem : ∀ r : ℝ, Sr r ∈ l := fun r => (Classical.choose_spec (hr_ex r)).1
  have hSr_diff : ∀ r : ℝ, ∀ a ∈ Sr r, ∀ b ∈ Sr r, b - a ∈ openIdeal (singletonCountable r) :=
    fun r => (Classical.choose_spec (hr_ex r)).2
  have hSr_ne : ∀ r : ℝ, (Sr r).Nonempty := fun r => Filter.nonempty_of_mem (hSr_mem r)
  let ar : ℝ → CounterRing := fun r => Classical.choose (hSr_ne r)
  have har : ∀ r : ℝ, ar r ∈ Sr r := fun r => Classical.choose_spec (hSr_ne r)
  let x : CounterRing := TrivSqZeroExt.inl a₀.fst + TrivSqZeroExt.inr (fun r => (ar r).snd r)
  have hx_fst : x.fst = a₀.fst := by simp [x]
  have hx_snd : ∀ r : ℝ, x.snd r = (ar r).snd r := by intro r; simp [x]
  refine ⟨x, Set.mem_univ x, ?_⟩
  intro U hU
  have hU' : (fun y => x + y) ⁻¹' U ∈ nhds (0 : CounterRing) := by
    have hcont : Continuous (fun y : CounterRing => x + y) := continuous_const.add continuous_id
    have hx0 : (fun y : CounterRing => x + y) 0 = x := add_zero x
    exact hcont.continuousAt.preimage_mem_nhds (by simpa [hx0] using hU)
  rcases nhds_zero_hasBasis.mem_iff.mp hU' with ⟨C, -, hCU⟩
  rcases cauchy_exists_mem_openIdeal hl C with ⟨SC, hSC_mem, hSC_diff⟩
  refine Filter.mem_of_superset hSC_mem ?_
  intro y hy
  have hyx : y - x ∈ openIdeal C := by
    refine ⟨?_, ?_⟩
    · rcases Filter.nonempty_of_mem (Filter.inter_mem hSC_mem hS₀_mem) with ⟨z, hzC, hz0⟩
      have h1 : y.fst = z.fst := sub_eq_zero.mp (hSC_diff z hzC y hy).1
      have h2 : z.fst = a₀.fst := sub_eq_zero.mp (hS₀_diff a₀ ha₀ z hz0).1
      change y.fst - x.fst = 0
      rw [h1, h2, hx_fst, sub_self]
    · intro r hr
      rcases Filter.nonempty_of_mem (Filter.inter_mem hSC_mem (hSr_mem r)) with ⟨z, hzC, hzr⟩
      have h1 : y.snd r = z.snd r := sub_eq_zero.mp ((hSC_diff z hzC y hy).2 r hr)
      have h2 : z.snd r = (ar r).snd r := sub_eq_zero.mp ((hSr_diff r (ar r) (har r) z hzr).2 r rfl)
      change y.snd r - x.snd r = 0
      rw [h1, h2, hx_snd r, sub_self]
  have hmemU : x + (y - x) ∈ U := hCU hyx
  simpa [add_sub_cancel] using hmemU

private lemma finite_of_isCompact {K : Set CounterRing}
    (hK : @IsCompact CounterRing counterTopology K) : K.Finite := by
  classical
  let : TopologicalSpace CounterRing := counterTopology
  let : IsTopologicalRing CounterRing := counterIsTopologicalRing
  by_contra hinf
  have hKinf : K.Infinite := hinf
  let seq : ℕ ↪ K := hKinf.natEmbedding
  let s : ℕ → CounterRing := fun n => (seq n).1
  have hs_mem : ∀ n : ℕ, s n ∈ K := fun n => (seq n).2
  have hs_inj : Function.Injective s := fun i j hij =>
    seq.injective (Subtype.ext hij)
  let diffCoord : ℕ × ℕ → Set ℝ := fun p =>
    if h : ∃ r : ℝ, (s p.1).snd r ≠ (s p.2).snd r then {Classical.choose h} else ∅
  have hdiff_cnt : ∀ p : ℕ × ℕ, (diffCoord p).Countable := by
    intro p
    dsimp only [diffCoord]
    split_ifs
    · exact Set.countable_singleton _
    · exact Set.countable_empty
  let C : CountableSet := ⟨⋃ p : ℕ × ℕ, diffCoord p, Set.countable_iUnion hdiff_cnt⟩
  have hcov : K ⊆ ⋃ x ∈ K, {y : CounterRing | y - x ∈ openIdeal C} := by
    intro x hx
    exact Set.mem_biUnion hx (by simp [mem_openIdeal_iff])
  rcases hK.elim_finite_subcover_image (fun x _ => isOpen_coset x C) hcov with
    ⟨F, -, hF_fin, hF_cov⟩
  have hchoose : ∀ n : ℕ, ∃ x ∈ F, s n - x ∈ openIdeal C := by
    intro n
    rcases Set.mem_iUnion₂.mp (hF_cov (hs_mem n)) with ⟨x, hxF, hmem⟩
    exact ⟨x, hxF, hmem⟩
  let g : ℕ → F := fun n => ⟨Classical.choose (hchoose n), (Classical.choose_spec (hchoose n)).1⟩
  have hg_mem : ∀ n : ℕ, s n - (g n).1 ∈ openIdeal C :=
    fun n => (Classical.choose_spec (hchoose n)).2
  have hg_inj : Function.Injective g := by
    intro i j hij
    have hgi : (g i).1 = (g j).1 := congrArg Subtype.val hij
    have hdiff : s i - s j ∈ openIdeal C := by
      have hsub : (s i - (g i).1) - (s j - (g j).1) ∈ openIdeal C :=
        (openIdeal C).sub_mem (hg_mem i) (hg_mem j)
      simpa [hgi] using hsub
    have hfst : (s i).fst = (s j).fst := sub_eq_zero.mp hdiff.1
    have hsnd : (s i).snd = (s j).snd := by
      by_contra hne
      have hex : ∃ r : ℝ, (s i).snd r ≠ (s j).snd r := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      let r₀ : ℝ := Classical.choose hex
      have hr₀_ne : (s i).snd r₀ ≠ (s j).snd r₀ := Classical.choose_spec hex
      have hr₀_C : r₀ ∈ C.1 := by
        refine Set.mem_iUnion.mpr ⟨(i, j), ?_⟩
        dsimp only [diffCoord]
        rw [dif_pos hex]
        exact Set.mem_singleton r₀
      have hr₀_eq : (s i).snd r₀ = (s j).snd r₀ := sub_eq_zero.mp (hdiff.2 r₀ hr₀_C)
      exact hr₀_ne hr₀_eq
    exact hs_inj (TrivSqZeroExt.ext hfst hsnd)
  have : Finite F := hF_fin.to_subtype
  have : Finite ℕ := Finite.of_injective g hg_inj
  exact not_finite ℕ

private lemma not_isOpen_singleton_zero :
    ¬ @IsOpen CounterRing counterTopology ({(0 : CounterRing)} : Set CounterRing) := by
  let : TopologicalSpace CounterRing := counterTopology
  intro hopen
  have hmem : ({(0 : CounterRing)} : Set CounterRing) ∈ nhds (0 : CounterRing) :=
    hopen.mem_nhds rfl
  rcases nhds_zero_hasBasis.mem_iff.mp hmem with ⟨C, -, hCsub⟩
  have hnotuniv : C.1 ≠ Set.univ := fun huniv => Cardinal.not_countable_real (huniv ▸ C.2)
  have hex : ∃ r : ℝ, r ∉ C.1 := by
    by_contra hall
    push Not at hall
    exact hnotuniv (Set.eq_univ_of_forall hall)
  rcases hex with ⟨r₀, hr₀⟩
  let w : CounterRing := TrivSqZeroExt.inr (fun r => if r = r₀ then (1 : ℤ) else 0)
  have hw_mem : w ∈ openIdeal C := by
    refine ⟨by simp [w], fun r hr => ?_⟩
    have hne : r ≠ r₀ := fun heq => hr₀ (heq ▸ hr)
    simp [w, hne]
  have hw0 : w = 0 := Set.mem_singleton_iff.mp (hCsub hw_mem)
  have hval : w.snd r₀ = 0 := by simp [hw0]
  simp [w] at hval

private lemma not_compactlyGenerated :
    ¬ @CompactlyGeneratedSpace CounterRing counterTopology := by
  let : TopologicalSpace CounterRing := counterTopology
  let : IsTopologicalRing CounterRing := counterIsTopologicalRing
  let : T2Space CounterRing := counterT2Space
  intro hCG
  apply not_isOpen_singleton_zero
  apply hCG.le_compactlyGenerated
  rw [TopologicalSpace.compactlyGenerated, isOpen_coinduced, isOpen_sigma_iff]
  rintro ⟨S, f⟩
  have hK_fin : (Set.range f).Finite := finite_of_isCompact (isCompact_range f.continuous)
  have hclosed : IsClosed (Set.range f \ {(0 : CounterRing)}) :=
    hK_fin.sdiff.isClosed
  have hpre_closed : IsClosed (f ⁻¹' (Set.range f \ {(0 : CounterRing)})) :=
    hclosed.preimage f.continuous
  have hpre_eq : f ⁻¹' {(0 : CounterRing)} = (f ⁻¹' (Set.range f \ {(0 : CounterRing)}))ᶜ := by
    ext s
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_sdiff,
      Set.mem_range, not_and, not_not]
    exact ⟨fun h _ => h, fun h => h ⟨s, rfl⟩⟩
  change IsOpen (f ⁻¹' {(0 : CounterRing)})
  rw [hpre_eq]
  exact hpre_closed.isOpen_compl

end OMA.P_mo_492011

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_492011.main) := by
  intro h
  have hCG : @CompactlyGeneratedSpace OMA.P_mo_492011.CounterRing
      OMA.P_mo_492011.counterTopology :=
    @h OMA.P_mo_492011.CounterRing _ OMA.P_mo_492011.counterTopology
      OMA.P_mo_492011.counterIsTopologicalRing OMA.P_mo_492011.counterT2Space
      OMA.P_mo_492011.counterIsAdmissible OMA.P_mo_492011.counterCompleteSpace
  exact OMA.P_mo_492011.not_compactlyGenerated hCG
