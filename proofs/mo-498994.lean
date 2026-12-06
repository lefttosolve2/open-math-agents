import OMAStatements.S_mo_498994
import Mathlib

namespace OMA.MO498994

open Cardinal

/-- The rational span of a set of reals of cardinality below the continuum has cardinality below
the continuum. -/
lemma card_span_lt (S : Set ℝ) (hS : #S < 𝔠) : #(Submodule.span ℚ S : Set ℝ) < 𝔠 := by
  have hT : #(insert (0 : ℝ) S : Set ℝ) < 𝔠 :=
    lt_of_le_of_lt mk_insert_le (add_lt_of_lt aleph0_le_continuum hS (nat_lt_continuum 1))
  have hsub : (Submodule.span ℚ S : Set ℝ) ⊆
      Set.range (Finsupp.linearCombination ℚ (Subtype.val : (insert (0 : ℝ) S : Set ℝ) → ℝ)) := by
    intro t ht
    have h1 : t ∈ Submodule.span ℚ (insert (0 : ℝ) S : Set ℝ) :=
      Submodule.span_mono (Set.subset_insert _ _) ht
    have h2 : t ∈ LinearMap.range
        (Finsupp.linearCombination ℚ (Subtype.val : (insert (0 : ℝ) S : Set ℝ) → ℝ)) := by
      rw [Finsupp.range_linearCombination, Subtype.range_coe]
      exact h1
    exact h2
  have : Nonempty (insert (0 : ℝ) S : Set ℝ) := ⟨⟨0, Set.mem_insert _ _⟩⟩
  have h3 : #((insert (0 : ℝ) S : Set ℝ) →₀ ℚ) < 𝔠 := by
    rw [mk_finsupp_of_infinite', Cardinal.mkRat]
    exact max_lt hT aleph0_lt_continuum
  exact lt_of_le_of_lt ((mk_le_mk_of_subset hsub).trans mk_range_le) h3

/-- Transfinite choice of a `ℚ`-linearly independent transversal of a family of large sets. -/
lemma exists_seq (ι : Type) [LinearOrder ι] [WellFoundedLT ι] (hι : ∀ i : ι, #(Set.Iio i) < 𝔠)
    (P : ι → Set ℝ) (hP : ∀ i, ¬ #(P i) < 𝔠) :
    ∃ x : ι → ℝ, (∀ i, x i ∈ P i) ∧ LinearIndependent ℚ x := by
  have step : ∀ (i : ι) (prev : ∀ j, j < i → ℝ), ∃ t, t ∈ P i ∧
      t ∉ Submodule.span ℚ {t' : ℝ | ∃ j, ∃ h : j < i, prev j h = t'} := by
    intro i prev
    by_contra hcon
    push Not at hcon
    have hS : #{t' : ℝ | ∃ j, ∃ h : j < i, prev j h = t'} < 𝔠 := by
      have hr : {t' : ℝ | ∃ j, ∃ h : j < i, prev j h = t'} =
          Set.range (fun j : Set.Iio i => prev j.1 j.2) := by
        ext t'
        constructor
        · rintro ⟨j, h, rfl⟩
          exact ⟨⟨j, h⟩, rfl⟩
        · rintro ⟨⟨j, h⟩, rfl⟩
          exact ⟨j, h, rfl⟩
      rw [hr]
      exact lt_of_le_of_lt mk_range_le (hι i)
    have hsp := card_span_lt _ hS
    exact hP i (lt_of_le_of_lt (mk_le_mk_of_subset (fun t ht => hcon t ht)) hsp)
  let x : ι → ℝ := wellFounded_lt.fix (fun i prev => Classical.choose (step i prev))
  have hx : ∀ i, x i ∈ P i ∧ x i ∉ Submodule.span ℚ {t' : ℝ | ∃ j, ∃ _ : j < i, x j = t'} := by
    intro i
    have hsp := Classical.choose_spec (step i (fun j _ => x j))
    have e : x i = Classical.choose (step i (fun j _ => x j)) := wellFounded_lt.fix_eq _ i
    rw [← e] at hsp
    exact hsp
  refine ⟨x, fun i => (hx i).1, ?_⟩
  rw [linearIndependent_iff']
  intro s g hsum
  by_contra hne
  push Not at hne
  obtain ⟨i0, hi0, hgi0⟩ := hne
  have hne' : (s.filter (fun i => g i ≠ 0)).Nonempty := ⟨i0, Finset.mem_filter.mpr ⟨hi0, hgi0⟩⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ id hne'
  have hm' := Finset.mem_filter.mp hm
  have hsum' : ∑ i ∈ s.filter (fun i => g i ≠ 0), g i • x i = 0 := by
    rw [Finset.sum_filter_of_ne, hsum]
    intro i _ hi hgi
    rw [hgi, zero_smul] at hi
    exact hi rfl
  rw [← Finset.add_sum_erase _ _ hm] at hsum'
  have h1 : g m • x m = -∑ i ∈ (s.filter (fun i => g i ≠ 0)).erase m, g i • x i :=
    eq_neg_of_add_eq_zero_left hsum'
  have hxm : x m = (g m)⁻¹ • (-∑ i ∈ (s.filter (fun i => g i ≠ 0)).erase m, g i • x i) := by
    rw [← h1, smul_smul, inv_mul_cancel₀ hm'.2, one_smul]
  apply (hx m).2
  rw [hxm]
  apply Submodule.smul_mem
  apply Submodule.neg_mem
  apply Submodule.sum_mem
  intro i hi
  apply Submodule.smul_mem
  apply Submodule.subset_span
  have hi' := Finset.mem_erase.mp hi
  exact ⟨i, lt_of_le_of_ne (hmax i hi'.2) hi'.1, rfl⟩

/-- There are at most continuum many closed subsets of the plane. -/
lemma card_closed_le : #{K : Set (ℝ × ℝ) | IsClosed K} ≤ 𝔠 := by
  have hb := (TopologicalSpace.isBasis_countableBasis (ℝ × ℝ)).borel_eq_generateFrom
  have h1 : #(TopologicalSpace.countableBasis (ℝ × ℝ)) ≤ 𝔠 :=
    (TopologicalSpace.countable_countableBasis (ℝ × ℝ)).le_aleph0.trans aleph0_le_continuum
  refine (mk_le_mk_of_subset ?_).trans (MeasurableSpace.cardinal_measurableSet_le_continuum h1)
  intro K hK
  have h2 : @MeasurableSet _ (borel (ℝ × ℝ)) Kᶜ :=
    MeasurableSpace.measurableSet_generateFrom hK.isOpen_compl
  have h3 : @MeasurableSet _ (borel (ℝ × ℝ)) K := @MeasurableSet.of_compl _ _ (borel (ℝ × ℝ)) h2
  rw [hb] at h3
  exact h3

/-- A `ℚ`-linear map whose graph meets every closed set of the plane with a projection to the
first axis of cardinality continuum. -/
lemma exists_fun : ∃ f : ℝ →ₗ[ℚ] ℝ, ∀ K : Set (ℝ × ℝ), IsClosed K →
    ¬ #(Prod.fst '' K) < 𝔠 → ∃ t : ℝ, (t, f t) ∈ K := by
  let Kc : Type := {K : Set (ℝ × ℝ) // IsClosed K ∧ ¬ #(Prod.fst '' K) < 𝔠}
  have hcard : #Kc ≤ #((𝔠 : Cardinal.{0}).ord.ToType) := by
    rw [mk_toType, card_ord]
    refine le_trans ?_ card_closed_le
    exact mk_le_of_injective (f := fun k : Kc => (⟨k.1, k.2.1⟩ : {K : Set (ℝ × ℝ) | IsClosed K}))
      (fun a b hab => by
        have hval := congrArg Subtype.val hab
        exact Subtype.ext hval)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hcard
  let P : (𝔠 : Cardinal.{0}).ord.ToType → Set ℝ :=
    fun i => {t | ∀ k : Kc, e k = i → t ∈ Prod.fst '' k.1}
  have hP : ∀ i, ¬ #(P i) < 𝔠 := by
    intro i
    by_cases h : ∃ k, e k = i
    · obtain ⟨k, rfl⟩ := h
      have hPk : P (e k) = Prod.fst '' k.1 := by
        ext t
        constructor
        · intro ht
          exact ht k rfl
        · intro ht k' hk'
          rw [e.injective hk']
          exact ht
      rw [hPk]
      exact k.2.2
    · have hPu : P i = Set.univ := by
        ext t
        simp only [Set.mem_univ, iff_true]
        intro k hk
        exact absurd ⟨k, hk⟩ h
      rw [hPu, mk_univ, mk_real]
      exact lt_irrefl _
  obtain ⟨x, hxP, hxli⟩ := exists_seq _ (fun i => mk_Iio_toType_ord_lt i) P hP
  have hy : ∀ k : Kc, ∃ y : ℝ, (x (e k), y) ∈ k.1 := by
    intro k
    obtain ⟨⟨a, b⟩, hab, h1⟩ := hxP (e k) k rfl
    have h1' : a = x (e k) := h1
    rw [h1'] at hab
    exact ⟨b, hab⟩
  choose y hy using hy
  have hli : LinearIndependent ℚ (fun k : Kc => x (e k)) := hxli.comp e e.injective
  obtain ⟨f, hf⟩ := LinearMap.exists_extend ((Finsupp.linearCombination ℚ y) ∘ₗ hli.repr)
  refine ⟨f, fun K hK hKc => ⟨x (e ⟨K, hK, hKc⟩), ?_⟩⟩
  have hmem : x (e ⟨K, hK, hKc⟩) ∈ Submodule.span ℚ (Set.range (fun k : Kc => x (e k))) :=
    Submodule.subset_span ⟨⟨K, hK, hKc⟩, rfl⟩
  have h1 := LinearMap.congr_fun hf ⟨x (e ⟨K, hK, hKc⟩), hmem⟩
  simp only [LinearMap.comp_apply, Submodule.subtype_apply] at h1
  rw [hli.repr_eq_single ⟨K, hK, hKc⟩ ⟨x (e ⟨K, hK, hKc⟩), hmem⟩ rfl] at h1
  simp only [Finsupp.linearCombination_single, one_smul] at h1
  rw [h1]
  exact hy ⟨K, hK, hKc⟩

/-- The graph of an additive map, as a subgroup of the plane. -/
def graph (f : ℝ →ₗ[ℚ] ℝ) : AddSubgroup (ℝ × ℝ) where
  carrier := {p | p.2 = f p.1}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [Prod.snd_add, Prod.fst_add, map_add, ha, hb]
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [Prod.snd_neg, Prod.fst_neg, map_neg, ha]

lemma mem_graph (f : ℝ →ₗ[ℚ] ℝ) (p : ℝ × ℝ) : p ∈ (graph f : Set (ℝ × ℝ)) ↔ p.2 = f p.1 :=
  Iff.rfl

section
variable (f : ℝ →ₗ[ℚ] ℝ)
  (hf : ∀ K : Set (ℝ × ℝ), IsClosed K → ¬ #(Prod.fst '' K) < 𝔠 → ∃ t : ℝ, (t, f t) ∈ K)

include hf

lemma graph_dense : Dense (graph f : Set (ℝ × ℝ)) := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨p, hp⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU p hp
  have hK : IsClosed (Metric.closedBall p (r / 2)) := Metric.isClosed_closedBall
  have hbig : ¬ #(Prod.fst '' Metric.closedBall p (r / 2)) < 𝔠 := by
    have hsub : Set.Ioo p.1 (p.1 + r / 2) ⊆ Prod.fst '' Metric.closedBall p (r / 2) := by
      intro t ht
      refine ⟨(t, p.2), ?_, rfl⟩
      rw [Metric.mem_closedBall, Prod.dist_eq]
      simp only [dist_self, Real.dist_eq]
      rw [abs_of_pos (by linarith [ht.1])]
      apply max_le
      · linarith [ht.2]
      · linarith
    have hle := mk_le_mk_of_subset hsub
    rw [mk_Ioo_real (by linarith)] at hle
    exact not_lt.mpr hle
  obtain ⟨t, ht⟩ := hf _ hK hbig
  exact ⟨(t, f t), hball (Metric.closedBall_subset_ball (by linarith) ht), rfl⟩

lemma graph_preconnected : IsPreconnected (graph f : Set (ℝ × ℝ)) := by
  rw [isPreconnected_iff_subset_of_disjoint_closed]
  intro u v hu hv huv hdisj
  by_contra hcon
  push Not at hcon
  obtain ⟨hnu, hnv⟩ := hcon
  obtain ⟨p, hpG, hpu⟩ := Set.not_subset.mp hnu
  obtain ⟨q, hqG, hqv⟩ := Set.not_subset.mp hnv
  have hcover : u ∪ v = Set.univ := by
    have hcl : closure (graph f : Set (ℝ × ℝ)) ⊆ u ∪ v := closure_minimal huv (hu.union hv)
    rw [(graph_dense f hf).closure_eq] at hcl
    exact Set.eq_univ_of_univ_subset hcl
  have hd : Disjoint uᶜ vᶜ := by
    rw [Set.disjoint_iff_inter_eq_empty, ← Set.compl_union, hcover, Set.compl_univ]
  have hKG : ∀ t : ℝ, (t, f t) ∉ u ∩ v := by
    intro t ht
    have hmem : (t, f t) ∈ (graph f : Set (ℝ × ℝ)) ∩ (u ∩ v) := ⟨rfl, ht⟩
    rw [hdisj] at hmem
    exact hmem
  have hsmall : #(Prod.fst '' (u ∩ v)) < 𝔠 := by
    by_contra h
    obtain ⟨t, ht⟩ := hf _ (hu.inter hv) h
    exact hKG t ht
  have hT : ∀ (a δ : ℝ), 0 < δ → ∃ t, |t - a| < δ ∧ t ∉ Prod.fst '' (u ∩ v) := by
    intro a δ hδ
    by_contra h
    push Not at h
    have hsub : Set.Ioo a (a + δ) ⊆ Prod.fst '' (u ∩ v) := fun t ht =>
      h t (by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2])
    have hlt := lt_of_le_of_lt (mk_le_mk_of_subset hsub) hsmall
    rw [mk_Ioo_real (by linarith)] at hlt
    exact lt_irrefl _ hlt
  have hline : ∀ t, t ∉ Prod.fst '' (u ∩ v) → (∀ y, (t, y) ∈ uᶜ) ∨ (∀ y, (t, y) ∈ vᶜ) := by
    intro t ht
    have hpre : IsPreconnected (Set.range (fun y : ℝ => (t, y))) :=
      isPreconnected_range (by fun_prop)
    have hsub : Set.range (fun y : ℝ => (t, y)) ⊆ uᶜ ∪ vᶜ := by
      rintro _ ⟨y, rfl⟩
      by_contra hc
      rw [← Set.compl_inter, Set.notMem_compl_iff] at hc
      exact ht ⟨(t, y), hc, rfl⟩
    rcases hpre.subset_or_subset hu.isOpen_compl hv.isOpen_compl hd hsub with h | h
    · left
      intro y
      exact h ⟨y, rfl⟩
    · right
      intro y
      exact h ⟨y, rfl⟩
  -- the two open sets of abscissas
  have key : ∀ (w w' : Set (ℝ × ℝ)), IsOpen w → Disjoint w w' →
      (∀ t, t ∉ Prod.fst '' (u ∩ v) → (∀ y, (t, y) ∈ w) ∨ (∀ y, (t, y) ∈ w')) →
      ∀ z ∈ w, ∃ δ > 0, ∀ t, |t - z.1| < δ → t ∉ Prod.fst '' (u ∩ v) → ∀ y, (t, y) ∈ w := by
    intro w w' hw hww' hl z hz
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hw z hz
    refine ⟨δ, hδ, fun t ht hnt => ?_⟩
    have hin : (t, z.2) ∈ w := by
      apply hball
      rw [Metric.mem_ball, Prod.dist_eq]
      simp only [dist_self, Real.dist_eq]
      exact max_lt ht hδ
    rcases hl t hnt with h | h
    · exact h
    · exact absurd (h z.2) (Set.disjoint_left.mp hww' hin)
  have hopen : ∀ (w : Set (ℝ × ℝ)), IsOpen {a : ℝ | ∃ δ > 0, ∀ t, |t - a| < δ →
      t ∉ Prod.fst '' (u ∩ v) → ∀ y, (t, y) ∈ w} := by
    intro w
    rw [Metric.isOpen_iff]
    rintro a ⟨δ, hδ, h⟩
    refine ⟨δ / 2, by positivity, fun a' ha' => ⟨δ / 2, by positivity, fun t ht hnt => h t ?_ hnt⟩⟩
    rw [Metric.mem_ball, Real.dist_eq] at ha'
    have habs : |t - a| ≤ |t - a'| + |a' - a| := by
      have h3 : t - a = (t - a') + (a' - a) := by ring
      rw [h3]
      exact abs_add_le _ _
    linarith
  have hpA := key uᶜ vᶜ hu.isOpen_compl hd hline p hpu
  have hqB := key vᶜ uᶜ hv.isOpen_compl hd.symm (fun t ht => (hline t ht).symm) q hqv
  have hAB : (Set.univ : Set ℝ) ⊆
      {a : ℝ | ∃ δ > 0, ∀ t, |t - a| < δ → t ∉ Prod.fst '' (u ∩ v) → ∀ y, (t, y) ∈ uᶜ} ∪
      {a : ℝ | ∃ δ > 0, ∀ t, |t - a| < δ → t ∉ Prod.fst '' (u ∩ v) → ∀ y, (t, y) ∈ vᶜ} := by
    intro a _
    by_cases hau : (a, f a) ∈ u
    · right
      have hav : (a, f a) ∈ vᶜ := fun hav => hKG a ⟨hau, hav⟩
      exact key vᶜ uᶜ hv.isOpen_compl hd.symm (fun t ht => (hline t ht).symm) (a, f a) hav
    · left
      exact key uᶜ vᶜ hu.isOpen_compl hd hline (a, f a) hau
  obtain ⟨a, _, ⟨δ1, hδ1, h1⟩, ⟨δ2, hδ2, h2⟩⟩ :=
    isPreconnected_univ _ _ (hopen uᶜ) (hopen vᶜ) hAB ⟨p.1, trivial, hpA⟩ ⟨q.1, trivial, hqB⟩
  obtain ⟨t, ht, hnt⟩ := hT a (min δ1 δ2) (lt_min hδ1 hδ2)
  exact Set.disjoint_left.mp hd (h1 t (lt_of_lt_of_le ht (min_le_left _ _)) hnt 0)
    (h2 t (lt_of_lt_of_le ht (min_le_right _ _)) hnt 0)

lemma graph_not_lc : ¬ LocallyCompactSpace (graph f) := by
  intro hlc
  obtain ⟨N, hNc, hN⟩ := exists_compact_mem_nhds (0 : graph f)
  have hN' : IsClosed (Subtype.val '' N) := (hNc.image continuous_subtype_val).isClosed
  rw [mem_nhds_subtype] at hN
  obtain ⟨O', hO', hsub⟩ := hN
  obtain ⟨O, hOO', hOopen, h0O⟩ := mem_nhds_iff.mp hO'
  have h1 : O ⊆ closure (O ∩ (graph f : Set (ℝ × ℝ))) :=
    (graph_dense f hf).open_subset_closure_inter hOopen
  have h2 : O ∩ (graph f : Set (ℝ × ℝ)) ⊆ Subtype.val '' N := by
    rintro z ⟨hzO, hzG⟩
    exact ⟨⟨z, hzG⟩, hsub (hOO' hzO), rfl⟩
  have h3 : O ⊆ (graph f : Set (ℝ × ℝ)) := by
    intro z hz
    obtain ⟨w, _, rfl⟩ := closure_minimal h2 hN' (h1 hz)
    exact w.2
  have h0O' : ((0 : ℝ), (0 : ℝ)) ∈ O := h0O
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hOopen _ h0O'
  have h4 : ((0 : ℝ), r / 2) ∈ (graph f : Set (ℝ × ℝ)) := by
    apply h3
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq]
    simp only [dist_self, Real.dist_eq, sub_zero]
    rw [abs_of_pos (by linarith)]
    exact max_lt hr (by linarith)
  have h5 : r / 2 = f 0 := h4
  rw [map_zero] at h5
  linarith

end

end OMA.MO498994

open OMA.MO498994 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498994.main) := by
  intro H
  obtain ⟨f, hf⟩ := exists_fun
  have hconn : ConnectedSpace (graph f) :=
    Subtype.connectedSpace ⟨⟨0, (graph f).zero_mem⟩, graph_preconnected f hf⟩
  have : ConnectedSpace (Multiplicative (graph f)) := hconn
  have hnlc := graph_not_lc f hf
  have hemb : ∃ e : Multiplicative (graph f) → ℝ × ℝ, Topology.IsEmbedding e :=
    ⟨fun z => (Multiplicative.toAdd z : graph f).1, Topology.IsEmbedding.subtypeVal⟩
  have hfin : ∀ (Y : Type) [TopologicalSpace Y] [LocallyCompactSpace Y],
      Nonempty (Multiplicative (graph f) ≃ₜ Y) → False := by
    intro Y _ _ ⟨e⟩
    exact hnlc (e.locallyCompactSpace_iff.mpr inferInstance)
  have : LocallyCompactSpace {p : ℝ × ℝ // p ≠ 0} :=
    (isOpen_ne : IsOpen {p : ℝ × ℝ | p ≠ 0}).locallyCompactSpace
  rcases H (Multiplicative (graph f)) hemb with h | h | h | h | h
  · exact hfin _ h
  · exact hfin _ h
  · exact hfin _ h
  · exact hfin _ h
  · exact hfin _ h
