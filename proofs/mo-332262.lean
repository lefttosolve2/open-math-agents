import OMAStatements.S_mo_332262

open scoped Topology
open OMA.S_mo_332262

private lemma compactOpen_exists_finite_subbasis {X : Type} [TopologicalSpace X]
    {U : Set C(X, ℝ)} (hU : IsOpen U) {f : C(X, ℝ)} (hf : f ∈ U) :
    ∃ (S : Finset (Set X × Set ℝ)),
      (∀ p ∈ S, IsCompact p.1 ∧ IsOpen p.2 ∧ Set.MapsTo f p.1 p.2) ∧
      ∀ g : C(X, ℝ), (∀ p ∈ S, Set.MapsTo g p.1 p.2) → g ∈ U := by
  have hbasis := TopologicalSpace.isTopologicalBasis_of_subbasis
    (rfl : (inferInstance : TopologicalSpace C(X, ℝ)) = ContinuousMap.compactOpen)
  rw [hbasis.isOpen_iff] at hU
  rcases hU f hf with ⟨_, ⟨T, ⟨hTfin, hTsub⟩, rfl⟩, hfT, hTU⟩
  have hmem : ∀ t : T, ∃ p : Set X × Set ℝ,
      IsCompact p.1 ∧ IsOpen p.2 ∧ t.1 = {g : C(X, ℝ) | Set.MapsTo g p.1 p.2} := by
    intro ⟨t, ht⟩
    rcases hTsub ht with ⟨K, hK, V, hV, rfl⟩
    exact ⟨(K, V), hK, hV, rfl⟩
  choose p hpK hpV hpeq using hmem
  have : Fintype T := hTfin.fintype
  refine ⟨Finset.univ.image p, ?_, ?_⟩
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨t, _, rfl⟩
    refine ⟨hpK t, hpV t, ?_⟩
    have hft : f ∈ t.1 := hfT t.1 t.2
    rw [hpeq t] at hft
    exact hft
  · intro g hg
    apply hTU
    intro t ht
    have hgt := hg (p ⟨t, ht⟩) (Finset.mem_image_of_mem p (Finset.mem_univ _))
    change g ∈ (⟨t, ht⟩ : T).1
    rw [hpeq ⟨t, ht⟩]
    exact hgt

private lemma hasCCC_of_dense_range {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (Φ : Y → Z) (hΦcont : Continuous Φ) (hΦdense : DenseRange Φ) (hY : HasCCC Y) :
    HasCCC Z := by
  intro 𝒰 h𝒰 hdisj
  let 𝒱 : Set (Set Y) := (fun U => Φ ⁻¹' U) '' 𝒰
  have h𝒱_open : ∀ V ∈ 𝒱, IsOpen V ∧ V.Nonempty := by
    rintro _ ⟨U, hU, rfl⟩
    rcases h𝒰 U hU with ⟨hUopen, hUne⟩
    refine ⟨hUopen.preimage hΦcont, ?_⟩
    rcases hΦdense.exists_mem_open hUopen hUne with ⟨y, hy⟩
    exact ⟨y, hy⟩
  have h𝒱_disj : 𝒱.PairwiseDisjoint id := by
    rintro _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩ hne
    have hUne : U₁ ≠ U₂ := fun h => hne (by rw [h])
    exact (hdisj hU₁ hU₂ hUne).preimage Φ
  have h𝒱_cnt : Countable 𝒱 := hY 𝒱 h𝒱_open h𝒱_disj
  let ψ : 𝒰 → 𝒱 := fun U => ⟨Φ ⁻¹' U.1, ⟨U.1, U.2, rfl⟩⟩
  have hψ_inj : Function.Injective ψ := by
    intro U₁ U₂ heq
    have hpre : Φ ⁻¹' U₁.1 = Φ ⁻¹' U₂.1 := congrArg Subtype.val heq
    by_contra hne
    have hUne : U₁.1 ≠ U₂.1 := fun h => hne (Subtype.ext h)
    rcases (h𝒱_open (Φ ⁻¹' U₁.1) ⟨U₁.1, U₁.2, rfl⟩).2 with ⟨y, hy₁⟩
    have hy₂ : y ∈ Φ ⁻¹' U₂.1 := by rw [← hpre]; exact hy₁
    exact Set.disjoint_left.mp (hdisj U₁.2 U₂.2 hUne) hy₁ hy₂
  exact hψ_inj.countable

private lemma denseRange_precomp_of_injective {X M : Type} [TopologicalSpace X] [MetricSpace M]
    (φ : C(X, M)) (hφ : Function.Injective φ) :
    DenseRange (fun g : C(M, ℝ) => g.comp φ) := by
  rw [DenseRange, dense_iff_inter_open]
  intro U hU ⟨h₀, hh₀⟩
  rcases compactOpen_exists_finite_subbasis hU hh₀ with ⟨S, hS, hSU⟩
  let K : Set X := ⋃ p ∈ S, p.1
  have hK : IsCompact K := S.isCompact_biUnion fun p hp => (hS p hp).1
  let L : Set M := φ '' K
  have hL : IsCompact L := hK.image φ.continuous
  have hLclosed : IsClosed L := hL.isClosed
  let e : K ≃ L := Equiv.Set.image φ K hφ
  have he_cont : Continuous e := by
    refine Continuous.subtype_mk ?_ _
    exact φ.continuous.comp continuous_subtype_val
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let he : K ≃ₜ L := he_cont.homeoOfEquivCompactToT2
  let g₀ : C(L, ℝ) := ⟨fun y => h₀ (he.symm y).1,
    h₀.continuous.comp (continuous_subtype_val.comp he.symm.continuous)⟩
  rcases ContinuousMap.exists_restrict_eq hLclosed g₀ with ⟨g, hg⟩
  refine ⟨g.comp φ, ?_, ⟨g, rfl⟩⟩
  apply hSU
  intro p hp x hx
  have hxK : x ∈ K := Set.mem_biUnion hp hx
  have hgx : g (φ x) = h₀ x := by
    have h1 : g.restrict L (he ⟨x, hxK⟩) = g₀ (he ⟨x, hxK⟩) := by rw [hg]
    have hval : (he ⟨x, hxK⟩ : M) = φ x := rfl
    have hsymm : he.symm (he ⟨x, hxK⟩) = ⟨x, hxK⟩ := he.symm_apply_apply _
    rw [ContinuousMap.restrict_apply, hval] at h1
    rw [h1]
    change h₀ (he.symm (he ⟨x, hxK⟩)).1 = h₀ x
    rw [hsymm]
  simpa [hgx] using (hS p hp).2.2 hx

private lemma compactOpen_exists_ball {M : Type} [MetricSpace M]
    {U : Set C(M, ℝ)} (hU : IsOpen U) {f : C(M, ℝ)} (hf : f ∈ U) :
    ∃ (K : Set M) (n : ℕ), IsCompact K ∧
      ∀ g : C(M, ℝ), (∀ x ∈ K, |g x - f x| < 1 / ((n : ℝ) + 1)) → g ∈ U := by
  rcases compactOpen_exists_finite_subbasis hU hf with ⟨S, hS, hSU⟩
  have hδ : ∀ p : S, ∃ δ : ℝ, 0 < δ ∧ Metric.thickening δ (f '' p.1.1) ⊆ p.1.2 := by
    intro ⟨p, hp⟩
    rcases hS p hp with ⟨hK, hV, hmap⟩
    exact (hK.image f.continuous).exists_thickening_subset_open hV (Set.image_subset_iff.mpr hmap)
  choose δ hδpos hδsub using hδ
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ p : S, ε ≤ δ p := by
    by_cases hne : (Finset.univ : Finset S).Nonempty
    · refine ⟨Finset.univ.inf' hne δ, ?_, fun p => Finset.inf'_le δ (Finset.mem_univ p)⟩
      rw [Finset.lt_inf'_iff]
      exact fun p _ => hδpos p
    · refine ⟨1, zero_lt_one, fun p => (hne ⟨p, Finset.mem_univ p⟩).elim⟩
  rcases hε_ex with ⟨ε₀, hε₀pos, hε₀le⟩
  rcases exists_nat_one_div_lt hε₀pos with ⟨n, hn⟩
  refine ⟨⋃ p ∈ S, p.1, n, S.isCompact_biUnion fun p hp => (hS p hp).1, ?_⟩
  intro g hg
  apply hSU
  intro p hp x hx
  have hxU : x ∈ ⋃ q ∈ S, q.1 := Set.mem_biUnion hp hx
  have hdist : dist (g x) (f x) < δ ⟨p, hp⟩ := by
    rw [Real.dist_eq]
    exact lt_of_lt_of_le (lt_trans (hg x hxU) hn) (hε₀le ⟨p, hp⟩)
  exact hδsub ⟨p, hp⟩ (Metric.mem_thickening_iff.mpr ⟨f x, ⟨x, hx, rfl⟩, hdist⟩)

private lemma exists_common_approx_of_lt {M : Type} [MetricSpace M]
    {K₁ K₂ : Set M} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (f₁ f₂ : C(M, ℝ)) {ε : ℝ} (hε : 0 < ε)
    (hcompat : ∀ x ∈ K₁ ∩ K₂, |f₁ x - f₂ x| < 2 * ε) :
    ∃ g : C(M, ℝ), (∀ x ∈ K₁, |g x - f₁ x| < ε) ∧ (∀ x ∈ K₂, |g x - f₂ x| < ε) := by
  have hM₁ : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ M₁ < ε ∧ ∀ x ∈ K₁ ∩ K₂, |(f₂ x - f₁ x) / 2| ≤ M₁ := by
    by_cases hne : (K₁ ∩ K₂).Nonempty
    · have hK12 : IsCompact (K₁ ∩ K₂) := hK₁.inter_right hK₂.isClosed
      have hcont : ContinuousOn (fun x => |(f₂ x - f₁ x) / 2|) (K₁ ∩ K₂) :=
        (((f₂.continuous.sub f₁.continuous).div_const 2).abs).continuousOn
      rcases hK12.exists_isMaxOn hne hcont with ⟨x₀, hx₀, hmax⟩
      refine ⟨|(f₂ x₀ - f₁ x₀) / 2|, abs_nonneg _, ?_, fun x hx => hmax hx⟩
      have hlt := hcompat x₀ hx₀
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, le_rfl, hε, fun x hx => by rw [hne] at hx; exact hx.elim⟩
  rcases hM₁ with ⟨M₁, hM₁nonneg, hM₁lt, hM₁bound⟩
  let e₁ : M → ℝ := fun x => max (-M₁) (min M₁ ((f₂ x - f₁ x) / 2))
  have he₁_cont : Continuous e₁ :=
    continuous_const.max (continuous_const.min ((f₂.continuous.sub f₁.continuous).div_const 2))
  have he₁_abs : ∀ x : M, |e₁ x| ≤ M₁ := fun x => by
    rw [abs_le]
    constructor
    · exact le_max_left _ _
    · exact max_le (by linarith) (min_le_left _ _)
  have he₁_eq : ∀ x ∈ K₁ ∩ K₂, e₁ x = (f₂ x - f₁ x) / 2 := fun x hx => by
    have hb := abs_le.mp (hM₁bound x hx)
    simp only [e₁, min_eq_right hb.2, max_eq_right hb.1]
  let g₁ : M → ℝ := fun x => f₁ x + e₁ x
  let g₂ : M → ℝ := fun x => f₂ x - e₁ x
  have hg₁_cont : Continuous g₁ := f₁.continuous.add he₁_cont
  have hg₂_cont : Continuous g₂ := f₂.continuous.sub he₁_cont
  have hagree : ∀ x ∈ K₁ ∩ K₂, g₁ x = g₂ x := fun x hx => by
    simp only [g₁, g₂, he₁_eq x hx]
    ring
  classical
  let g_raw : M → ℝ := fun x => if x ∈ K₁ then g₁ x else g₂ x
  have hg_contOn : ContinuousOn g_raw (K₁ ∪ K₂) := by
    refine ContinuousOn.union_of_isClosed ?_ ?_ hK₁.isClosed hK₂.isClosed
    · exact hg₁_cont.continuousOn.congr fun x hx => if_pos hx
    · exact hg₂_cont.continuousOn.congr fun x hx => by
        by_cases hx₁ : x ∈ K₁
        · simp only [g_raw, if_pos hx₁]
          exact hagree x ⟨hx₁, hx⟩
        · simp only [g_raw, if_neg hx₁]
  let g₀ : C(↥(K₁ ∪ K₂), ℝ) := ⟨fun x => g_raw x.1, hg_contOn.domRestrict⟩
  rcases ContinuousMap.exists_restrict_eq (hK₁.isClosed.union hK₂.isClosed) g₀ with ⟨g, hg⟩
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    have hgx : g x = g₁ x := by
      have h1 : g.restrict (K₁ ∪ K₂) ⟨x, Or.inl hx⟩ = g₀ ⟨x, Or.inl hx⟩ := by rw [hg]
      rw [ContinuousMap.restrict_apply] at h1
      change g x = g_raw x at h1
      simpa [g_raw, hx] using h1
    rw [hgx]
    simpa [g₁] using lt_of_le_of_lt (he₁_abs x) hM₁lt
  · intro x hx
    have hgx : g x = g₂ x := by
      have h1 : g.restrict (K₁ ∪ K₂) ⟨x, Or.inr hx⟩ = g₀ ⟨x, Or.inr hx⟩ := by rw [hg]
      rw [ContinuousMap.restrict_apply] at h1
      change g x = g_raw x at h1
      by_cases hx₁ : x ∈ K₁
      · rw [h1]; simp only [g_raw, if_pos hx₁]; exact hagree x ⟨hx₁, hx⟩
      · rw [h1]; simp only [g_raw, if_neg hx₁]
    rw [hgx]
    have hsub : g₂ x - f₂ x = -e₁ x := by simp only [g₂]; ring
    rw [hsub, abs_neg]
    exact lt_of_le_of_lt (he₁_abs x) hM₁lt

private lemma uncountable_finset_coloring_pair {α J Q : Type*} [DecidableEq J] [Countable Q] :
    ∀ (m : ℕ) (I : Set α), ¬ I.Countable →
      ∀ (F : α → Finset J) (_ : ∀ i ∈ I, (F i).card = m) (q : α → J → Q),
      ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧ ∀ x ∈ F i ∩ F j, q i x = q j x
  | 0, I, hI, F, hcard, _ => by
    have hinf : I.Infinite := fun hfin => hI hfin.countable
    rcases hinf.nonempty with ⟨i, hi⟩
    rcases (hinf.sdiff (Set.finite_singleton i)).nonempty with ⟨j, hjI, hji⟩
    refine ⟨i, hi, j, hjI, fun h => hji (by simpa using h.symm), fun x hx => ?_⟩
    have hFi : F i = ∅ := Finset.card_eq_zero.mp (hcard i hi)
    simp [hFi] at hx
  | m + 1, I, hI, F, hcard, q => by
    by_cases hex : ∃ x₀ : J, ¬ ({i ∈ I | x₀ ∈ F i}).Countable
    · rcases hex with ⟨x₀, hx₀⟩
      have hcov : {i ∈ I | x₀ ∈ F i} ⊆ ⋃ c : Q, {i ∈ I | x₀ ∈ F i ∧ q i x₀ = c} := by
        intro i hi
        exact Set.mem_iUnion.mpr ⟨q i x₀, hi.1, hi.2, rfl⟩
      have hex_c : ∃ c₀ : Q, ¬ ({i ∈ I | x₀ ∈ F i ∧ q i x₀ = c₀}).Countable := by
        by_contra hall
        push Not at hall
        exact hx₀ ((Set.countable_iUnion hall).mono hcov)
      rcases hex_c with ⟨c₀, hc₀⟩
      let I' : Set α := {i ∈ I | x₀ ∈ F i ∧ q i x₀ = c₀}
      let F' : α → Finset J := fun i => (F i).erase x₀
      have hcard' : ∀ i ∈ I', (F' i).card = m := fun i hi => by
        have := Finset.card_erase_of_mem hi.2.1
        rw [hcard i hi.1] at this
        simpa [F'] using this
      rcases uncountable_finset_coloring_pair m I' hc₀ F' hcard' q with
        ⟨i, hi, j, hj, hne, hagree⟩
      refine ⟨i, hi.1, j, hj.1, hne, fun x hx => ?_⟩
      rcases Finset.mem_inter.mp hx with ⟨hxi, hxj⟩
      by_cases hxx₀ : x = x₀
      · rw [hxx₀, hi.2.2, hj.2.2]
      · exact hagree x (Finset.mem_inter.mpr
          ⟨Finset.mem_erase.mpr ⟨hxx₀, hxi⟩, Finset.mem_erase.mpr ⟨hxx₀, hxj⟩⟩)
    · push Not at hex
      have hneI : I.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        exact hI (by rw [hempty]; exact Set.countable_empty)
      rcases hneI with ⟨i₀, hi₀⟩
      let S : Set α := {i₀} ∪ ⋃ x ∈ F i₀, {i ∈ I | x ∈ F i}
      have hScnt : S.Countable :=
        (Set.countable_singleton i₀).union
          ((F i₀).countable_toSet.biUnion fun x _ => hex x)
      have hdiff : (I \ S).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hempty
        exact hI (hScnt.mono hempty)
      rcases hdiff with ⟨j₀, hj₀I, hj₀S⟩
      refine ⟨i₀, hi₀, j₀, hj₀I, ?_, ?_⟩
      · intro heq
        exact hj₀S (Or.inl (by simpa using heq.symm))
      · intro x hx
        rcases Finset.mem_inter.mp hx with ⟨hxi₀, hxj₀⟩
        exact (hj₀S (Or.inr (Set.mem_biUnion hxi₀ ⟨hj₀I, hxj₀⟩))).elim

private lemma hasCCC_metric (M : Type) [MetricSpace M] : HasCCC C(M, ℝ) := by
  intro 𝒰 h𝒰 hdisj
  by_contra huncnt
  have hchoice : ∀ U : 𝒰, ∃ (f : C(M, ℝ)) (K : Set M) (n : ℕ),
      f ∈ U.1 ∧ IsCompact K ∧
      ∀ g : C(M, ℝ), (∀ x ∈ K, |g x - f x| < 1 / ((n : ℝ) + 1)) → g ∈ U.1 := by
    intro ⟨U, hU⟩
    rcases h𝒰 U hU with ⟨hUopen, ⟨f, hf⟩⟩
    rcases compactOpen_exists_ball hUopen hf with ⟨K, n, hK, hball⟩
    exact ⟨f, K, n, hf, hK, hball⟩
  choose f K n hf hK hball using hchoice
  have hcov1 : (Set.univ : Set 𝒰) ⊆ ⋃ n₀ : ℕ, {U : 𝒰 | n U = n₀} :=
    fun U _ => Set.mem_iUnion.mpr ⟨n U, rfl⟩
  have huncnt_sub : ¬ (Set.univ : Set 𝒰).Countable := by
    intro h
    have : 𝒰.Countable := by
      have h1 := h.image (Subtype.val : 𝒰 → Set C(M, ℝ))
      simpa using h1
    exact huncnt this
  have hex_n : ∃ n₀ : ℕ, ¬ ({U : 𝒰 | n U = n₀}).Countable := by
    by_contra hall
    push Not at hall
    exact huncnt_sub ((Set.countable_iUnion hall).mono hcov1)
  rcases hex_n with ⟨n₀, hn₀⟩
  let 𝒰₁ : Set 𝒰 := {U : 𝒰 | n U = n₀}
  let ε : ℝ := 1 / ((n₀ : ℝ) + 1)
  have hεpos : 0 < ε := by positivity
  have huc : ∀ U : 𝒰, ∃ m : ℕ, ∀ x ∈ K U, ∀ y ∈ K U,
      dist x y < 2 / ((m : ℝ) + 1) → |(f U) x - (f U) y| < ε / 4 := by
    intro U
    have huc_on := (hK U).uniformContinuousOn_of_continuous (f U).continuous.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc_on
    rcases huc_on (ε / 4) (by positivity) with ⟨δ, hδpos, hδ⟩
    rcases exists_nat_one_div_lt (half_pos hδpos) with ⟨m, hm⟩
    refine ⟨m, fun x hx y hy hxy => ?_⟩
    have hlt : dist x y < δ := by
      have h2 : 2 / ((m : ℝ) + 1) = 2 * (1 / ((m : ℝ) + 1)) := by ring
      linarith
    simpa [Real.dist_eq] using hδ x hx y hy hlt
  choose m hm using huc
  have hex_m : ∃ m₀ : ℕ, ¬ ({U ∈ 𝒰₁ | m U = m₀}).Countable := by
    by_contra hall
    push Not at hall
    have hcov2 : 𝒰₁ ⊆ ⋃ m₀ : ℕ, {U ∈ 𝒰₁ | m U = m₀} :=
      fun U hU => Set.mem_iUnion.mpr ⟨m U, hU, rfl⟩
    exact hn₀ ((Set.countable_iUnion hall).mono hcov2)
  rcases hex_m with ⟨m₀, hm₀⟩
  let 𝒰₂ : Set 𝒰 := {U ∈ 𝒰₁ | m U = m₀}
  let δ : ℝ := 1 / ((m₀ : ℝ) + 1)
  have hδpos : 0 < δ := by positivity
  have hcov_ball : (⋃ x : M, Metric.ball x δ) = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hδpos⟩
  rcases ParacompactSpace.locallyFinite_refinement M (fun x : M => Metric.ball x δ)
      (fun x => Metric.isOpen_ball) hcov_ball with
    ⟨J, W, _, hWcov, hWlf, hWref⟩
  classical
  let F : 𝒰 → Finset J := fun U =>
    (hWlf.finite_nonempty_inter_compact (hK U)).toFinset
  have hF_mem : ∀ (U : 𝒰) (j : J), j ∈ F U ↔ (W j ∩ K U).Nonempty := fun U j => by
    simp [F]
  have hq_ex : ∀ (U : 𝒰) (j : J), ∃ q : ℚ,
      m U = m₀ → ∀ x ∈ W j ∩ K U, |(f U) x - (q : ℝ)| < ε / 2 := by
    intro U j
    by_cases hne : (W j ∩ K U).Nonempty
    · rcases hne with ⟨x₀, hx₀W, hx₀K⟩
      rcases exists_rat_btwn (show (f U) x₀ - ε / 4 < (f U) x₀ + ε / 4 by linarith) with
        ⟨q, hq1, hq2⟩
      refine ⟨q, fun hmU x ⟨hxW, hxK⟩ => ?_⟩
      rcases hWref j with ⟨c, hc⟩
      have hdist : dist x x₀ < 2 / ((m₀ : ℝ) + 1) := by
        have h1 : dist x c < δ := Metric.mem_ball.mp (hc hxW)
        have h2 : dist x₀ c < δ := Metric.mem_ball.mp (hc hx₀W)
        calc dist x x₀ ≤ dist x c + dist c x₀ := dist_triangle x c x₀
          _ = dist x c + dist x₀ c := by rw [dist_comm c x₀]
          _ < δ + δ := add_lt_add h1 h2
          _ = 2 / ((m₀ : ℝ) + 1) := by simp only [δ]; ring
      have hfx : |(f U) x - (f U) x₀| < ε / 4 :=
        hm U x hxK x₀ hx₀K (by rw [hmU]; exact hdist)
      have hqabs : |(f U) x₀ - (q : ℝ)| < ε / 4 := by
        rw [abs_lt]; constructor <;> linarith
      calc |(f U) x - (q : ℝ)| = |((f U) x - (f U) x₀) + ((f U) x₀ - (q : ℝ))| := by ring_nf
        _ ≤ |(f U) x - (f U) x₀| + |(f U) x₀ - (q : ℝ)| := abs_add_le _ _
        _ < ε / 4 + ε / 4 := add_lt_add hfx hqabs
        _ = ε / 2 := by ring
    · exact ⟨0, fun _ x hx => (hne ⟨x, hx⟩).elim⟩
  choose q hq using hq_ex
  have hex_k : ∃ k₀ : ℕ, ¬ ({U ∈ 𝒰₂ | (F U).card = k₀}).Countable := by
    by_contra hall
    push Not at hall
    have hcov3 : 𝒰₂ ⊆ ⋃ k₀ : ℕ, {U ∈ 𝒰₂ | (F U).card = k₀} :=
      fun U hU => Set.mem_iUnion.mpr ⟨(F U).card, hU, rfl⟩
    exact hm₀ ((Set.countable_iUnion hall).mono hcov3)
  rcases hex_k with ⟨k₀, hk₀⟩
  let 𝒰₃ : Set 𝒰 := {U ∈ 𝒰₂ | (F U).card = k₀}
  rcases uncountable_finset_coloring_pair k₀ 𝒰₃ hk₀ F (fun U hU => hU.2) q with
    ⟨U₁, hU₁, U₂, hU₂, hne, hagree⟩
  have hcompat : ∀ x ∈ K U₁ ∩ K U₂, |(f U₁) x - (f U₂) x| < 2 * ε := by
    intro x ⟨hx₁, hx₂⟩
    have hx_univ : x ∈ ⋃ j : J, W j := by rw [hWcov]; trivial
    rcases Set.mem_iUnion.mp hx_univ with ⟨j, hjW⟩
    have hj₁ : j ∈ F U₁ := (hF_mem U₁ j).mpr ⟨x, hjW, hx₁⟩
    have hj₂ : j ∈ F U₂ := (hF_mem U₂ j).mpr ⟨x, hjW, hx₂⟩
    have hq_eq : q U₁ j = q U₂ j := hagree j (Finset.mem_inter.mpr ⟨hj₁, hj₂⟩)
    have h1 : |(f U₁) x - (q U₁ j : ℝ)| < ε / 2 := hq U₁ j hU₁.1.2 x ⟨hjW, hx₁⟩
    have h2 : |(f U₂) x - (q U₂ j : ℝ)| < ε / 2 := hq U₂ j hU₂.1.2 x ⟨hjW, hx₂⟩
    rw [← hq_eq] at h2
    calc |(f U₁) x - (f U₂) x|
        = |((f U₁) x - (q U₁ j : ℝ)) - ((f U₂) x - (q U₁ j : ℝ))| := by ring_nf
      _ ≤ |(f U₁) x - (q U₁ j : ℝ)| + |(f U₂) x - (q U₁ j : ℝ)| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ < 2 * ε := by linarith
  rcases exists_common_approx_of_lt (hK U₁) (hK U₂) (f U₁) (f U₂) hεpos hcompat with
    ⟨g, hg₁, hg₂⟩
  have hgU₁ : g ∈ U₁.1 := hball U₁ g (by rw [hU₁.1.1]; exact hg₁)
  have hgU₂ : g ∈ U₂.1 := hball U₂ g (by rw [hU₂.1.1]; exact hg₂)
  have hUneq : U₁.1 ≠ U₂.1 := fun h => hne (Subtype.ext h)
  exact Set.disjoint_left.mp (hdisj U₁.2 U₂.2 hUneq) hgU₁ hgU₂

theorem OMA.solution : type_of% @OMA.S_mo_332262.main := by
  intro X _ ⟨M, _, φ, hφcont, hφinj⟩
  exact hasCCC_of_dense_range (fun g : C(M, ℝ) => g.comp ⟨φ, hφcont⟩)
    (ContinuousMap.continuous_precomp ⟨φ, hφcont⟩)
    (denseRange_precomp_of_injective ⟨φ, hφcont⟩ hφinj)
    (hasCCC_metric M)
