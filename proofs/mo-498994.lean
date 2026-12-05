import OMAStatements.S_mo_498994

/-!
# Disproof of mo-498994 (Connected non-locally-compact subgroup of ℝ × ℝ)

Following F. B. Jones (1942), we construct a `ℚ`-linear map `f : ℝ →ₗ[ℚ] ℝ` whose graph
`Γ = {(x, f x) | x : ℝ}` meets every closed subset `F ⊆ ℝ × ℝ` whose first projection
contains a nonempty open interval.

1. Any closed separator `F` of `ℝ × ℝ` either contains an entire vertical line `{x₀} × ℝ`
   (which already meets `Γ` at `(x₀, f x₀)`) or has a first projection containing a nonempty
   open interval (proved directly from connectedness of closed intervals `[a, b]`).
2. Intersecting every closed ball shows `Γ` is dense in `ℝ × ℝ`; combined with the separator
   property, `Γ` is connected.
3. Because `Γ` is dense and omits `(0, 1)`, `Γ` is not locally compact, whereas all five
   target spaces (`ℝ`, `Circle`, `ℝ × ℝ`, `{p : ℝ × ℝ // p ≠ 0}`, `Unit`) are locally compact.
-/

namespace OMA.P_mo_498994

open Set Cardinal TopologicalSpace

private abbrev BigClosed : Type :=
  {F : Set (ℝ × ℝ) // IsClosed F ∧ ∃ c d : ℝ, c < d ∧ Ioo c d ⊆ Prod.fst '' F}

private lemma card_closed_le_continuum :
    Cardinal.mk {F : Set (ℝ × ℝ) // IsClosed F} ≤ continuum := by
  let B : Set (Set (ℝ × ℝ)) := countableBasis (ℝ × ℝ)
  have hBasis : IsTopologicalBasis B := isBasis_countableBasis (ℝ × ℝ)
  have hCount : Countable B := (countable_countableBasis (ℝ × ℝ)).to_subtype
  obtain ⟨e, he⟩ := exists_injective_nat B
  let φ : {F : Set (ℝ × ℝ) // IsClosed F} → Set ℕ :=
    fun F => e '' {b : B | (b : Set (ℝ × ℝ)) ⊆ F.1ᶜ}
  have hφ : Function.Injective φ := by
    intro F₁ F₂ hEq
    have hSub : {b : B | (b : Set (ℝ × ℝ)) ⊆ F₁.1ᶜ} = {b : B | (b : Set (ℝ × ℝ)) ⊆ F₂.1ᶜ} :=
      Set.image_injective.mpr he hEq
    have hUnion : ∀ F : {F : Set (ℝ × ℝ) // IsClosed F},
        F.1ᶜ = ⋃ b ∈ {b : B | (b : Set (ℝ × ℝ)) ⊆ F.1ᶜ}, (b : Set (ℝ × ℝ)) := by
      intro F
      apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨S, hSB, hEqU⟩ := hBasis.open_iff_eq_sUnion.mp F.2.isOpen_compl
        rw [hEqU] at hx
        obtain ⟨s, hsS, hxs⟩ := hx
        refine Set.mem_biUnion (show ⟨s, hSB hsS⟩ ∈ {b : B | (b : Set (ℝ × ℝ)) ⊆ F.1ᶜ} from ?_) hxs
        rw [hEqU]
        exact Set.subset_sUnion_of_mem hsS
      · exact Set.iUnion₂_subset fun b hb => hb
    have hC : F₁.1ᶜ = F₂.1ᶜ := by rw [hUnion F₁, hUnion F₂, hSub]
    exact Subtype.ext (compl_injective hC)
  calc
    Cardinal.mk {F : Set (ℝ × ℝ) // IsClosed F} ≤ Cardinal.mk (Set ℕ) :=
      Cardinal.mk_le_of_injective hφ
    _ = 2 ^ Cardinal.mk ℕ := Cardinal.mk_set
    _ = 2 ^ aleph0 := by rw [Cardinal.mk_nat]
    _ = continuum := two_power_aleph0

private lemma continuum_le_card_bigClosed_aux :
    Cardinal.mk BigClosed ≤ continuum := by
  let ψ : BigClosed → {F : Set (ℝ × ℝ) // IsClosed F} := fun F => ⟨F.1, F.2.1⟩
  have hInj : Function.Injective ψ := by
    intro F₁ F₂ h
    exact Subtype.ext (congrArg (Subtype.val : {F : Set (ℝ × ℝ) // IsClosed F} → Set (ℝ × ℝ)) h)
  exact (Cardinal.mk_le_of_injective hInj).trans card_closed_le_continuum

private abbrev InitSeg : Set ℝ :=
  {x : ℝ | Ordinal.typein WellOrderingRel x < continuum.ord}

private lemma continuum_le_card_initSeg : continuum ≤ Cardinal.mk InitSeg := by
  by_contra hlt
  rw [not_le] at hlt
  have hne : InitSegᶜ.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
    have hEq : Cardinal.mk InitSeg = Cardinal.mk ℝ := by
      rw [hemp, Cardinal.mk_univ]
    rw [hEq, Cardinal.mk_real] at hlt
    exact lt_irrefl _ hlt
  let wf : WellFounded (WellOrderingRel : ℝ → ℝ → Prop) := @IsWellFounded.wf ℝ WellOrderingRel _
  let x₀ : ℝ := wf.min InitSegᶜ hne
  have hx₀_mem : x₀ ∈ InitSegᶜ := wf.min_mem InitSegᶜ hne
  have hsub : ∀ y : {y : ℝ // WellOrderingRel y x₀}, y.1 ∈ InitSeg := by
    intro y
    by_contra hy
    exact wf.not_lt_min InitSegᶜ hy y.2
  let f : {y : ℝ // WellOrderingRel y x₀} → InitSeg := fun y => ⟨y.1, hsub y⟩
  have hf : Function.Injective f := by
    intro a b h
    exact Subtype.ext (congrArg (Subtype.val : InitSeg → ℝ) h)
  have hcard : (Ordinal.typein WellOrderingRel x₀).card < continuum := by
    rw [Ordinal.card_typein]
    exact (Cardinal.mk_le_of_injective hf).trans_lt hlt
  exact hx₀_mem (Cardinal.lt_ord.mpr hcard)

private lemma card_span_lt_continuum (S : Set ℝ) (hS : Cardinal.mk S < continuum) :
    Cardinal.mk (Submodule.span ℚ S) < continuum := by
  have hS_add : Cardinal.mk (S ⊕ ℕ) < continuum := by
    simp only [Cardinal.mk_sum, Cardinal.mk_nat, Cardinal.lift_id]
    exact Cardinal.add_lt_of_lt aleph0_lt_continuum.le hS aleph0_lt_continuum
  have hQ : Cardinal.mk ℚ < continuum :=
    Cardinal.mk_le_aleph0.trans_lt aleph0_lt_continuum
  have hFin : Cardinal.mk (S →₀ ℚ) < continuum := by
    have hinj : Function.Injective
        (Finsupp.mapDomain (Sum.inl : S → S ⊕ ℕ) : (S →₀ ℚ) → ((S ⊕ ℕ) →₀ ℚ)) :=
      Finsupp.mapDomain_injective Sum.inl_injective
    calc
      Cardinal.mk (S →₀ ℚ) ≤ Cardinal.mk ((S ⊕ ℕ) →₀ ℚ) := Cardinal.mk_le_of_injective hinj
      _ = max (Cardinal.mk (S ⊕ ℕ)) (Cardinal.mk ℚ) := Cardinal.mk_finsupp_of_infinite _ _
      _ < continuum := max_lt hS_add hQ
  let φ : (S →₀ ℚ) → Submodule.span ℚ S :=
    fun l => ⟨Finsupp.linearCombination ℚ ((↑) : S → ℝ) l,
      (Finsupp.mem_span_iff_linearCombination ℚ S _).mpr ⟨l, rfl⟩⟩
  have hφ : Function.Surjective φ := by
    rintro ⟨x, hx⟩
    obtain ⟨l, hl⟩ := (Finsupp.mem_span_iff_linearCombination ℚ S x).mp hx
    exact ⟨l, Subtype.ext hl⟩
  exact (Cardinal.mk_le_of_surjective hφ).trans_lt hFin

private lemma finset_has_max_of_order {ι : Type*} [DecidableEq ι]
    (r : ι → ι → Prop)
    (htri : ∀ a b : ι, r a b ∨ a = b ∨ r b a)
    (htrans : ∀ a b c : ι, r a b → r b c → r a c)
    (s : Finset ι) (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ b ∈ s, b ≠ m → r b m := by
  induction s using Finset.induction with
  | empty => simp at hs
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨m, hm, hm_max⟩ := ih ht
      rcases htri a m with h_am | rfl | h_ma
      · refine ⟨m, Finset.mem_insert_of_mem hm, ?_⟩
        intro b hb hbm
        rcases Finset.mem_insert.mp hb with rfl | hbt
        · exact h_am
        · exact hm_max b hbt hbm
      · exact (ha hm).elim
      · refine ⟨a, Finset.mem_insert_self a t, ?_⟩
        intro b hb hba
        rcases Finset.mem_insert.mp hb with rfl | hbt
        · exact (hba rfl).elim
        · by_cases hbm : b = m
          · subst hbm; exact h_ma
          · exact htrans b m a (hm_max b hbt hbm) h_ma
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      refine ⟨a, Finset.mem_singleton_self a, ?_⟩
      intro b hb hba
      simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hb
      exact (hba hb).elim

private lemma exists_pt_notin_span (F : BigClosed) (S : Set ℝ)
    (hSpan_lt : Cardinal.mk (Submodule.span ℚ S) < continuum) :
    ∃ p ∈ F.1, p.1 ∉ Submodule.span ℚ S := by
  have hProj_ge : continuum ≤ Cardinal.mk (Prod.fst '' F.1) := by
    obtain ⟨c, d, hcd, hsub⟩ := F.2.2
    rw [← Cardinal.mk_Ioo_real hcd]
    exact Cardinal.mk_le_mk_of_subset hsub
  have hEx : ∃ x ∈ Prod.fst '' F.1, x ∉ (Submodule.span ℚ S : Set ℝ) := by
    by_contra hAll
    push Not at hAll
    have hle' : continuum ≤ Cardinal.mk (Submodule.span ℚ S) :=
      hProj_ge.trans (Cardinal.mk_le_mk_of_subset hAll)
    exact hSpan_lt.not_ge hle'
  obtain ⟨x, ⟨p, hpF, hpx⟩, hxNot⟩ := hEx
  exact ⟨p, hpF, hpx ▸ hxNot⟩

private noncomputable def choosePt (F : BigClosed) (S : Set ℝ)
    (hS : Cardinal.mk S < continuum) : ℝ × ℝ :=
  Classical.choose (exists_pt_notin_span F S (card_span_lt_continuum S hS))

private lemma choosePt_mem (F : BigClosed) (S : Set ℝ) (hS : Cardinal.mk S < continuum) :
    choosePt F S hS ∈ F.1 :=
  (Classical.choose_spec (exists_pt_notin_span F S (card_span_lt_continuum S hS))).1

private lemma choosePt_notin (F : BigClosed) (S : Set ℝ) (hS : Cardinal.mk S < continuum) :
    (choosePt F S hS).1 ∉ Submodule.span ℚ S :=
  (Classical.choose_spec (exists_pt_notin_span F S (card_span_lt_continuum S hS))).2

private lemma exists_jones_linearMap :
    ∃ f : ℝ →ₗ[ℚ] ℝ, ∀ F : BigClosed, ∃ x : ℝ, (x, f x) ∈ F.1 := by
  have hNonempty : Nonempty BigClosed := ⟨⟨Set.univ, isClosed_univ, 0, 1, zero_lt_one, by simp⟩⟩
  have hle : Cardinal.mk BigClosed ≤ Cardinal.mk InitSeg :=
    continuum_le_card_bigClosed_aux.trans continuum_le_card_initSeg
  rw [Cardinal.le_def] at hle
  obtain ⟨emb⟩ := hle
  let enumF : InitSeg → BigClosed := @Function.invFun BigClosed InitSeg hNonempty emb
  have henum : Function.Surjective enumF := Function.invFun_surjective emb.injective
  let rI : InitSeg → InitSeg → Prop := fun a b => WellOrderingRel a.1 b.1
  have wfI : WellFounded rI := InvImage.wf Subtype.val (@IsWellFounded.wf ℝ WellOrderingRel _)
  let stepS : ∀ a : InitSeg, (∀ b : InitSeg, rI b a → ℝ × ℝ) → Set ℝ := fun a prev =>
    Set.range (fun b : {b : InitSeg // rI b a} => (prev b.1 b.2).1)
  have hstepS_lt : ∀ (a : InitSeg) (prev : ∀ b : InitSeg, rI b a → ℝ × ℝ),
      Cardinal.mk (stepS a prev) < continuum := by
    intro a prev
    have hS_le : Cardinal.mk (stepS a prev) ≤ (Ordinal.typein WellOrderingRel a.1).card := by
      rw [Ordinal.card_typein]
      let ψ : {b : InitSeg // rI b a} → {y : ℝ // WellOrderingRel y a.1} := fun b => ⟨b.1.1, b.2⟩
      have hψ : Function.Injective ψ := by
        intro b₁ b₂ h
        exact Subtype.ext (Subtype.ext (congrArg (Subtype.val : {y : ℝ // WellOrderingRel y a.1} → ℝ) h))
      exact Cardinal.mk_range_le.trans (Cardinal.mk_le_of_injective hψ)
    exact hS_le.trans_lt (Cardinal.lt_ord.mp a.2)
  let step : ∀ a : InitSeg, (∀ b : InitSeg, rI b a → ℝ × ℝ) → ℝ × ℝ := fun a prev =>
    choosePt (enumF a) (stepS a prev) (hstepS_lt a prev)
  let pts : InitSeg → ℝ × ℝ := wfI.fix step
  have hpts_eq : ∀ a : InitSeg, pts a = step a (fun b _ => pts b) :=
    fun a => wfI.fix_eq step a
  have hpts_mem : ∀ a : InitSeg, pts a ∈ (enumF a).1 := by
    intro a
    rw [hpts_eq a]
    exact choosePt_mem (enumF a) (stepS a (fun b _ => pts b)) (hstepS_lt a (fun b _ => pts b))
  have hpts_notin : ∀ a : InitSeg,
      (pts a).1 ∉ Submodule.span ℚ (Set.range (fun b : {b : InitSeg // rI b a} => (pts b.1).1)) := by
    intro a
    rw [hpts_eq a]
    exact choosePt_notin (enumF a) (stepS a (fun b _ => pts b)) (hstepS_lt a (fun b _ => pts b))
  let v : InitSeg → ℝ := fun a => (pts a).1
  have hli : LinearIndependent ℚ v := by
    classical
    rw [linearIndependent_iff']
    intro s g hsum
    by_contra hnz
    push Not at hnz
    let s' := s.filter (fun i => g i ≠ 0)
    have hs' : s'.Nonempty := by
      obtain ⟨i, hi, hgi⟩ := hnz
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hgi⟩⟩
    have hTri : ∀ a b : InitSeg, rI a b ∨ a = b ∨ rI b a := by
      intro a b
      rcases trichotomous_of WellOrderingRel a.1 b.1 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr h)
    have hTrans : ∀ a b c : InitSeg, rI a b → rI b c → rI a c :=
      fun _ _ _ => trans_of WellOrderingRel
    obtain ⟨m, hm_mem, hm_max⟩ := finset_has_max_of_order rI hTri hTrans s' hs'
    have hgm : g m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
    have hsum' : ∑ i ∈ s', g i • v i = 0 := by
      rw [← hsum]
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro i hi hi'
      rw [Finset.mem_filter] at hi'
      have hgi : g i = 0 := not_not.mp fun h => hi' ⟨hi, h⟩
      rw [hgi, zero_smul]
    have hsplit : g m • v m + ∑ i ∈ s'.erase m, g i • v i = 0 := by
      rw [Finset.add_sum_erase s' (fun i => g i • v i) hm_mem]
      exact hsum'
    have hvm : v m = -(g m)⁻¹ • ∑ i ∈ s'.erase m, g i • v i := by
      have h1 : g m • v m = -∑ i ∈ s'.erase m, g i • v i := eq_neg_of_add_eq_zero_left hsplit
      calc
        v m = (g m)⁻¹ • (g m • v m) := by rw [smul_smul, inv_mul_cancel₀ hgm, one_smul]
        _ = (g m)⁻¹ • (-∑ i ∈ s'.erase m, g i • v i) := by rw [h1]
        _ = -(g m)⁻¹ • ∑ i ∈ s'.erase m, g i • v i := by rw [smul_neg, neg_smul]
    have hmem_span : v m ∈ Submodule.span ℚ
        (Set.range (fun b : {b : InitSeg // rI b m} => (pts b.1).1)) := by
      rw [hvm]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ ?_)
      intro b hb
      have hbs' : b ∈ s' := Finset.mem_of_mem_erase hb
      have hbm : b ≠ m := Finset.ne_of_mem_erase hb
      refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨⟨b, hm_max b hbs' hbm⟩, rfl⟩
    exact hpts_notin m hmem_span
  let b := Module.Basis.span hli
  let h := b.constr ℚ (fun a : InitSeg => (pts a).2)
  obtain ⟨f, hf⟩ := LinearMap.exists_extend h
  refine ⟨f, fun F => ?_⟩
  obtain ⟨a, rfl⟩ := henum F
  refine ⟨v a, ?_⟩
  have hfx : f (v a) = (pts a).2 := by
    have hsub : ((Submodule.span ℚ (Set.range v)).subtype (b a) : ℝ) = v a := by
      rw [Module.Basis.span_apply]
      rfl
    have h1 : f (v a) = (f ∘ₗ (Submodule.span ℚ (Set.range v)).subtype) (b a) := by
      rw [LinearMap.comp_apply, hsub]
    rw [h1, hf]
    exact Module.Basis.constr_basis b ℚ (fun i => (pts i).2) a
  rw [hfx]
  exact hpts_mem a

private structure GraphGroup (f : ℝ →ₗ[ℚ] ℝ) where
  val : ℝ × ℝ
  prop : val.2 = f val.1

private lemma graphGroup_ext {f : ℝ →ₗ[ℚ] ℝ} {x y : GraphGroup f} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  subst h
  rfl

private instance (f : ℝ →ₗ[ℚ] ℝ) : TopologicalSpace (GraphGroup f) :=
  TopologicalSpace.induced GraphGroup.val inferInstance

private instance (f : ℝ →ₗ[ℚ] ℝ) : Group (GraphGroup f) where
  mul x y := ⟨x.val + y.val, by simp [x.prop, y.prop, map_add]⟩
  one := ⟨0, by simp⟩
  inv x := ⟨-x.val, by simp [x.prop, map_neg]⟩
  mul_assoc x y z := graphGroup_ext (add_assoc x.val y.val z.val)
  one_mul x := graphGroup_ext (zero_add x.val)
  mul_one x := graphGroup_ext (add_zero x.val)
  inv_mul_cancel x := graphGroup_ext (neg_add_cancel x.val)

private instance (f : ℝ →ₗ[ℚ] ℝ) : IsTopologicalGroup (GraphGroup f) where
  continuous_mul := by
    rw [continuous_induced_rng]
    exact (continuous_induced_dom.comp continuous_fst).add
      (continuous_induced_dom.comp continuous_snd)
  continuous_inv := by
    rw [continuous_induced_rng]
    exact continuous_induced_dom.neg

private lemma graphGroup_isEmbedding (f : ℝ →ₗ[ℚ] ℝ) :
    Topology.IsEmbedding (GraphGroup.val : GraphGroup f → ℝ × ℝ) where
  eq_induced := rfl
  injective x y h := by cases x; cases y; subst h; rfl

private lemma dense_graph (f : ℝ →ₗ[ℚ] ℝ)
    (hf : ∀ F : BigClosed, ∃ x : ℝ, (x, f x) ∈ F.1) :
    Dense {p : ℝ × ℝ | p.2 = f p.1} := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨p, hp⟩ := hUne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU p hp
  let F : BigClosed :=
    ⟨Metric.closedBall p (ε / 2), Metric.isClosed_closedBall, p.1 - ε / 4, p.1 + ε / 4,
      by linarith, by
        intro x hx
        refine ⟨(x, p.2), ?_, rfl⟩
        rw [Metric.mem_closedBall, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq]
        have habs : |x - p.1| < ε / 4 := abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
        linarith⟩
  obtain ⟨x, hx⟩ := hf F
  refine ⟨(x, f x), hball (Metric.closedBall_subset_ball (by linarith) hx), rfl⟩

private lemma not_locallyCompact_graph (f : ℝ →ₗ[ℚ] ℝ)
    (hd : Dense {p : ℝ × ℝ | p.2 = f p.1}) :
    ¬ LocallyCompactSpace (GraphGroup f) := by
  intro hLC
  obtain ⟨K, hK_comp, hK_mem⟩ := exists_compact_mem_nhds (1 : GraphGroup f)
  rw [nhds_induced, Filter.mem_comap] at hK_mem
  obtain ⟨U, hU_nhds, hUK⟩ := hK_mem
  obtain ⟨W, hW_sub, hW_open, hW_0⟩ := mem_nhds_iff.mp hU_nhds
  have hK_img_closed : IsClosed (GraphGroup.val '' K) :=
    (hK_comp.image continuous_induced_dom).isClosed
  have hW_sub_img : W ⊆ GraphGroup.val '' K := by
    have hcl : W ⊆ closure (W ∩ {p : ℝ × ℝ | p.2 = f p.1}) := by
      intro z hzW
      rw [mem_closure_iff]
      intro O hO hzO
      obtain ⟨q, hqOW, hqG⟩ := hd.inter_open_nonempty (O ∩ W) (hO.inter hW_open) ⟨z, hzO, hzW⟩
      exact ⟨q, hqOW.1, hqOW.2, hqG⟩
    have hsub1 : W ∩ {p : ℝ × ℝ | p.2 = f p.1} ⊆ GraphGroup.val '' K := by
      rintro ⟨x, y⟩ ⟨hxyW, hxyG⟩
      exact ⟨⟨(x, y), hxyG⟩, hUK (hW_sub hxyW), rfl⟩
    calc
      W ⊆ closure (W ∩ {p : ℝ × ℝ | p.2 = f p.1}) := hcl
      _ ⊆ closure (GraphGroup.val '' K) := closure_mono hsub1
      _ = GraphGroup.val '' K := hK_img_closed.closure_eq
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hW_open (0 : ℝ × ℝ) hW_0
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hr
  have hmem : ((0 : ℝ), (1 : ℝ) / ((k : ℝ) + 1)) ∈ Metric.ball (0 : ℝ × ℝ) r := by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, dist_self]
    refine max_lt hr ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact hk
  obtain ⟨g, _, hg⟩ := hW_sub_img (hball hmem)
  have h1 : g.val.1 = 0 := congrArg Prod.fst hg
  have h2 : g.val.2 = (1 : ℝ) / ((k : ℝ) + 1) := congrArg Prod.snd hg
  have hprop := g.prop
  rw [h1, h2, map_zero] at hprop
  exact absurd hprop.symm (by positivity)

private lemma vertical_line_subset_of_not_mem_proj
    (F U V : Set (ℝ × ℝ)) (hU : IsOpen U) (hV : IsOpen V)
    (hUV_disj : U ∩ V = ∅) (hUV_cov : U ∪ V = Fᶜ)
    {x y : ℝ} (hxF : x ∉ Prod.fst '' F) (hxyU : (x, y) ∈ U) :
    ∀ z : ℝ, (x, z) ∈ U := by
  intro z
  have hconn : IsPreconnected (Set.range (fun t : ℝ => (x, t))) := by
    rw [← Set.image_univ]
    exact isPreconnected_univ.image _ (Continuous.prodMk_right x).continuousOn
  have hsub : Set.range (fun t : ℝ => (x, t)) ⊆ U ∪ V := by
    rintro ⟨x', t⟩ ⟨t', ht'⟩
    have hx' : x' = x := congrArg Prod.fst ht'.symm
    rw [hUV_cov]
    intro hmem
    exact hxF ⟨(x', t), hmem, hx'⟩
  have hdisj : Disjoint U V := Set.disjoint_iff_inter_eq_empty.mpr hUV_disj
  rcases hconn.subset_or_subset hU hV hdisj hsub with hSU | hSV
  · exact hSU ⟨z, rfl⟩
  · exfalso
    have : (x, y) ∈ U ∩ V := ⟨hxyU, hSV ⟨y, rfl⟩⟩
    rw [hUV_disj] at this
    exact this

private lemma closed_separator_has_interval_or_line
    (F : Set (ℝ × ℝ)) (_hF : IsClosed F)
    (U V : Set (ℝ × ℝ)) (hU : IsOpen U) (hV : IsOpen V)
    (hUne : U.Nonempty) (hVne : V.Nonempty)
    (hUV_disj : U ∩ V = ∅) (hUV_cov : U ∪ V = Fᶜ)
    (hNoLine : ∀ x : ℝ, ¬ ({p : ℝ × ℝ | p.1 = x} ⊆ F)) :
    ∃ c d : ℝ, c < d ∧ Ioo c d ⊆ Prod.fst '' F := by
  by_contra hNoIoo
  have hDenseCompl : Dense (Prod.fst '' F)ᶜ := by
    rw [dense_iff_inter_open]
    intro W hW hWne
    obtain ⟨x, hxW⟩ := hWne
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW x hxW
    have hnot : ¬ Ioo (x - δ) (x + δ) ⊆ Prod.fst '' F :=
      fun h => hNoIoo ⟨x - δ, x + δ, by linarith, h⟩
    rw [Set.not_subset] at hnot
    obtain ⟨z, hzI, hzF⟩ := hnot
    refine ⟨z, hball ?_, hzF⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hzI.1, hzI.2]
  obtain ⟨p₁, hp₁⟩ := hUne
  obtain ⟨p₂, hp₂⟩ := hVne
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.mp hU p₁ hp₁
  obtain ⟨ε₂, hε₂, hball₂⟩ := Metric.isOpen_iff.mp hV p₂ hp₂
  obtain ⟨a, ha_ball, ha_not⟩ :=
    dense_iff_inter_open.mp hDenseCompl (Metric.ball p₁.1 ε₁) Metric.isOpen_ball
      ⟨p₁.1, Metric.mem_ball_self hε₁⟩
  obtain ⟨b, hb_ball, hb_not⟩ :=
    dense_iff_inter_open.mp hDenseCompl (Metric.ball p₂.1 ε₂) Metric.isOpen_ball
      ⟨p₂.1, Metric.mem_ball_self hε₂⟩
  have haU : (a, p₁.2) ∈ U := by
    refine hball₁ ?_
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact ha_ball
  have hbV : (b, p₂.2) ∈ V := by
    refine hball₂ ?_
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact hb_ball
  have hLineU : ∀ {x y : ℝ}, x ∉ Prod.fst '' F → (x, y) ∈ U → ∀ z : ℝ, (x, z) ∈ U :=
    fun hxF hxyU => vertical_line_subset_of_not_mem_proj F U V hU hV hUV_disj hUV_cov hxF hxyU
  have hLineV : ∀ {x y : ℝ}, x ∉ Prod.fst '' F → (x, y) ∈ V → ∀ z : ℝ, (x, z) ∈ V :=
    fun hxF hxyV => vertical_line_subset_of_not_mem_proj F V U hV hU
      (by rw [Set.inter_comm]; exact hUV_disj)
      (by rw [Set.union_comm]; exact hUV_cov) hxF hxyV
  have hab : a ≠ b := by
    rintro rfl
    have h1 := hLineU ha_not haU p₂.2
    have : (a, p₂.2) ∈ U ∩ V := ⟨h1, hbV⟩
    rw [hUV_disj] at this
    exact this
  let lo := min a b
  let hi := max a b
  have hlohi : lo < hi := min_lt_max.mpr hab
  let A : Set ℝ := {x ∈ Icc lo hi \ Prod.fst '' F | ∀ z : ℝ, (x, z) ∈ U}
  let B : Set ℝ := {x ∈ Icc lo hi \ Prod.fst '' F | ∀ z : ℝ, (x, z) ∈ V}
  have hAB_eq : A ∪ B = Icc lo hi \ Prod.fst '' F := by
    ext x
    simp only [A, B, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      have h0 : (x, (0 : ℝ)) ∈ U ∪ V := by
        rw [hUV_cov]
        intro hmem
        exact hx.2 ⟨(x, 0), hmem, rfl⟩
      rcases h0 with h0U | h0V
      · exact Or.inl ⟨hx, hLineU hx.2 h0U⟩
      · exact Or.inr ⟨hx, hLineV hx.2 h0V⟩
  have hcl_cov : Icc lo hi ⊆ closure A ∪ closure B := by
    rw [← closure_union, hAB_eq]
    intro x hx
    rw [Metric.mem_closure_iff]
    intro δ hδ
    let l := max lo (x - δ / 2)
    let r := min hi (x + δ / 2)
    have hlr : l < r := by
      dsimp [l, r]
      simp only [max_lt_iff, lt_min_iff]
      refine ⟨⟨hlohi, by linarith [hx.1, hx.2]⟩, ⟨by linarith [hx.1, hx.2], by linarith⟩⟩
    obtain ⟨z, hzIoo, hzF⟩ :=
      dense_iff_inter_open.mp hDenseCompl (Ioo l r) isOpen_Ioo ⟨(l + r) / 2, by constructor <;> linarith⟩
    have hzIcc : z ∈ Icc lo hi := by
      constructor
      · exact (le_max_left lo (x - δ / 2)).trans hzIoo.1.le
      · exact hzIoo.2.le.trans (min_le_left hi (x + δ / 2))
    refine ⟨z, ⟨hzIcc, hzF⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    have hzx1 : x - δ / 2 < z := (le_max_right lo (x - δ / 2)).trans_lt hzIoo.1
    have hzx2 : z < x + δ / 2 := hzIoo.2.trans_le (min_le_right hi (x + δ / 2))
    constructor <;> linarith
  have ha_mem_A : a ∈ A := ⟨⟨⟨min_le_left a b, le_max_left a b⟩, ha_not⟩, hLineU ha_not haU⟩
  have hb_mem_B : b ∈ B := ⟨⟨⟨min_le_right a b, le_max_right a b⟩, hb_not⟩, hLineV hb_not hbV⟩
  have hInter_ne : (closure A ∩ closure B).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hUV'_cov : Icc lo hi ⊆ (closure A)ᶜ ∪ (closure B)ᶜ := by
      intro x _
      by_contra hnot
      simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
      have : x ∈ closure A ∩ closure B := hnot
      rw [hemp] at this
      exact this
    have ha_V' : a ∈ Icc lo hi ∩ (closure B)ᶜ := by
      refine ⟨⟨min_le_left a b, le_max_left a b⟩, fun haB => ?_⟩
      have : a ∈ closure A ∩ closure B := ⟨subset_closure ha_mem_A, haB⟩
      rw [hemp] at this
      exact this
    have hb_U' : b ∈ Icc lo hi ∩ (closure A)ᶜ := by
      refine ⟨⟨min_le_right a b, le_max_right a b⟩, fun hbA => ?_⟩
      have : b ∈ closure A ∩ closure B := ⟨hbA, subset_closure hb_mem_B⟩
      rw [hemp] at this
      exact this
    obtain ⟨x, hxIcc, hxU', hxV'⟩ :=
      isPreconnected_Icc (closure A)ᶜ (closure B)ᶜ
        isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl
        hUV'_cov ⟨b, hb_U'⟩ ⟨a, ha_V'⟩
    rcases hcl_cov hxIcc with hxA | hxB
    · exact hxU' hxA
    · exact hxV' hxB
  obtain ⟨x₀, hx₀A, hx₀B⟩ := hInter_ne
  have hnotSub := hNoLine x₀
  rw [Set.not_subset] at hnotSub
  obtain ⟨p₀, hp₀_eq, hp₀_F⟩ := hnotSub
  have hp₀_x : p₀.1 = x₀ := hp₀_eq
  have hp₀_UV : p₀ ∈ U ∪ V := by rw [hUV_cov]; exact hp₀_F
  rcases hp₀_UV with hp₀U | hp₀V
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU p₀ hp₀U
    obtain ⟨x, hxB, hxd⟩ := Metric.mem_closure_iff.mp hx₀B δ hδ
    have hx_ball : (x, p₀.2) ∈ Metric.ball p₀ δ := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      change dist x p₀.1 < δ
      rw [hp₀_x, dist_comm]
      exact hxd
    have hxU : (x, p₀.2) ∈ U := hball hx_ball
    have hxV : (x, p₀.2) ∈ V := hxB.2 p₀.2
    have : (x, p₀.2) ∈ U ∩ V := ⟨hxU, hxV⟩
    rw [hUV_disj] at this
    exact this
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hV p₀ hp₀V
    obtain ⟨x, hxA, hxd⟩ := Metric.mem_closure_iff.mp hx₀A δ hδ
    have hx_ball : (x, p₀.2) ∈ Metric.ball p₀ δ := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      change dist x p₀.1 < δ
      rw [hp₀_x, dist_comm]
      exact hxd
    have hxV : (x, p₀.2) ∈ V := hball hx_ball
    have hxU : (x, p₀.2) ∈ U := hxA.2 p₀.2
    have : (x, p₀.2) ∈ U ∩ V := ⟨hxU, hxV⟩
    rw [hUV_disj] at this
    exact this

private lemma connected_graph (f : ℝ →ₗ[ℚ] ℝ)
    (hf : ∀ F : BigClosed, ∃ x : ℝ, (x, f x) ∈ F.1) :
    ConnectedSpace (GraphGroup f) := by
  let Γ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 = f p.1}
  have hd : Dense Γ := dense_graph f hf
  have hPre : IsPreconnected Γ := by
    intro U V hU hV hcov hUne hVne
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hUV_disj : U ∩ V = ∅ := by
      by_contra hne
      obtain ⟨p, hpUV, hpΓ⟩ := hd.inter_open_nonempty (U ∩ V) (hU.inter hV) (Set.nonempty_iff_ne_empty.mpr hne)
      have : p ∈ Γ ∩ (U ∩ V) := ⟨hpΓ, hpUV⟩
      rw [hemp] at this
      exact this
    let F : Set (ℝ × ℝ) := (U ∪ V)ᶜ
    have hF_closed : IsClosed F := (hU.union hV).isClosed_compl
    have hUV_cov : U ∪ V = Fᶜ := (compl_compl (U ∪ V)).symm
    have hU_non : U.Nonempty := ⟨hUne.some, hUne.some_mem.2⟩
    have hV_non : V.Nonempty := ⟨hVne.some, hVne.some_mem.2⟩
    have hDisj_F : ∀ p ∈ Γ, p ∉ F := fun p hpΓ hpF => hpF (hcov hpΓ)
    have hNoLine : ∀ x : ℝ, ¬ ({p : ℝ × ℝ | p.1 = x} ⊆ F) := by
      intro x hxSub
      exact hDisj_F (x, f x) rfl (hxSub rfl)
    obtain ⟨c, d, hcd, hsub⟩ :=
      closed_separator_has_interval_or_line F hF_closed U V hU hV hU_non hV_non hUV_disj hUV_cov hNoLine
    obtain ⟨x, hx⟩ := hf ⟨F, hF_closed, c, d, hcd, hsub⟩
    exact hDisj_F (x, f x) rfl hx
  have hPreSub : PreconnectedSpace Γ := isPreconnected_iff_preconnectedSpace.mp hPre
  have hConnSub : ConnectedSpace Γ := ⟨⟨(0, 0), by simp [Γ]⟩⟩
  let e : Γ ≃ₜ GraphGroup f :=
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun g => ⟨g.val, g.prop⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      continuous_toFun := by
        rw [continuous_induced_rng]
        exact continuous_subtype_val
      continuous_invFun := continuous_induced_dom.subtype_mk _ }
  exact e.surjective.connectedSpace e.continuous

theorem main_disproof : ¬ (type_of% @OMA.S_mo_498994.main) := by
  intro hAll
  obtain ⟨f, hf⟩ := exists_jones_linearMap
  have hd : Dense {p : ℝ × ℝ | p.2 = f p.1} := dense_graph f hf
  have hConn : ConnectedSpace (GraphGroup f) := connected_graph f hf
  have hNotLC : ¬ LocallyCompactSpace (GraphGroup f) := not_locallyCompact_graph f hd
  rcases hAll (GraphGroup f) ⟨GraphGroup.val, graphGroup_isEmbedding f⟩ with
    h1 | h2 | h3 | h4 | h5
  · obtain ⟨h⟩ := h1
    exact hNotLC h.isOpenEmbedding.locallyCompactSpace
  · obtain ⟨h⟩ := h2
    exact hNotLC h.isOpenEmbedding.locallyCompactSpace
  · obtain ⟨h⟩ := h3
    exact hNotLC h.isOpenEmbedding.locallyCompactSpace
  · obtain ⟨h⟩ := h4
    letI : LocallyCompactSpace {p : ℝ × ℝ // p ≠ 0} := isOpen_ne.locallyCompactSpace
    exact hNotLC h.isOpenEmbedding.locallyCompactSpace
  · obtain ⟨h⟩ := h5
    exact hNotLC h.isOpenEmbedding.locallyCompactSpace

end OMA.P_mo_498994

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498994.main) :=
  OMA.P_mo_498994.main_disproof
