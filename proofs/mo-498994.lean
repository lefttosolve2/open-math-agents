import OMAStatements.S_mo_498994

open Cardinal Set TopologicalSpace
open scoped Cardinal

namespace OMA.Mo498994Disproof

/-- Closed subsets of `ℝ × ℝ` whose first projection has cardinality `continuum`. -/
private abbrev LargeClosed :=
  {C : Set (ℝ × ℝ) // IsClosed C ∧ #(Prod.fst '' C) = continuum}

private lemma card_largeClosed_le : #LargeClosed ≤ continuum := by
  -- Injection LargeClosed → {U : Set (ℝ × ℝ) // IsOpen U} → Set (countableBasis (ℝ × ℝ))
  let B := TopologicalSpace.countableBasis (ℝ × ℝ)
  have hB_cnt : B.Countable := TopologicalSpace.countable_countableBasis (ℝ × ℝ)
  have hB_card : #B ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr hB_cnt
  let φ : LargeClosed → Set B := fun C => {b : B | (b : Set (ℝ × ℝ)) ⊆ C.1ᶜ}
  have hφ_inj : Function.Injective φ := by
    intro C₁ C₂ heq
    apply Subtype.ext
    rw [← compl_inj_iff]
    have hbasis := TopologicalSpace.isBasis_countableBasis (ℝ × ℝ)
    have hopen1 : IsOpen C₁.1ᶜ := C₁.2.1.isOpen_compl
    have hopen2 : IsOpen C₂.1ᶜ := C₂.2.1.isOpen_compl
    ext p
    constructor
    · intro hp
      obtain ⟨U, hUB, hpU, hUC1⟩ := hbasis.isOpen_iff.mp hopen1 p hp
      have hmem : (⟨U, hUB⟩ : B) ∈ φ C₁ := hUC1
      rw [heq] at hmem
      exact hmem hpU
    · intro hp
      obtain ⟨U, hUB, hpU, hUC2⟩ := hbasis.isOpen_iff.mp hopen2 p hp
      have hmem : (⟨U, hUB⟩ : B) ∈ φ C₂ := hUC2
      rw [← heq] at hmem
      exact hmem hpU
  calc
    #LargeClosed ≤ #(Set B) := Cardinal.mk_le_of_injective hφ_inj
    _ = 2 ^ #B := Cardinal.mk_set
    _ ≤ 2 ^ ℵ₀ := Cardinal.power_le_power_left (by norm_num) hB_card
    _ = continuum := Cardinal.two_power_aleph0

private lemma nonempty_largeClosed : Nonempty LargeClosed := by
  refine ⟨⟨Set.univ, isClosed_univ, ?_⟩⟩
  have hfst : Prod.fst '' (Set.univ : Set (ℝ × ℝ)) = Set.univ := by
    ext x; exact ⟨fun _ => trivial, fun _ => ⟨(x, 0), trivial, rfl⟩⟩
  rw [hfst, Cardinal.mk_univ, Cardinal.mk_real]

private lemma card_span_lt_continuum {S : Set ℝ} (hS : #S < continuum) :
    #(Submodule.span ℚ S : Set ℝ) < continuum := by
  have hsurj : Function.Surjective (fun f : S →₀ ℚ =>
      (⟨Finsupp.linearCombination ℚ (fun s : S => (s : ℝ)) f, by
        rw [Finsupp.linearCombination_apply]
        exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span s.2)⟩ :
        Submodule.span ℚ S)) := by
    rintro ⟨y, hy⟩
    rw [← Subtype.range_coe (s := S), ← Finsupp.range_linearCombination] at hy
    obtain ⟨f, hf⟩ := hy
    exact ⟨f, Subtype.ext hf⟩
  have hle : #(Submodule.span ℚ S : Set ℝ) ≤ #(S →₀ ℚ) :=
    Cardinal.mk_le_of_surjective hsurj
  refine lt_of_le_of_lt hle ?_
  by_cases hne : Nonempty S
  · have hq : #ℚ = ℵ₀ := Cardinal.mk_denumerable ℚ
    rw [Cardinal.mk_finsupp_of_infinite', hq]
    exact max_lt hS Cardinal.aleph0_lt_continuum
  · have : IsEmpty S := not_nonempty_iff.mp hne
    have : Unique (S →₀ ℚ) := inferInstance
    rw [Cardinal.mk_eq_one (S →₀ ℚ)]
    exact lt_trans Cardinal.one_lt_aleph0 Cardinal.aleph0_lt_continuum

/-- F. B. Jones (1942) construction: a `ℚ`-linear map `f : ℝ →ₗ[ℚ] ℝ` whose graph intersects every
closed subset of `ℝ × ℝ` with continuum-sized first projection. -/
private lemma exists_jones_linearMap :
    ∃ f : ℝ →ₗ[ℚ] ℝ, ∀ C : Set (ℝ × ℝ), IsClosed C → #(Prod.fst '' C) = continuum →
      ∃ x : ℝ, (x, f x) ∈ C := by
  classical
  let α := (Cardinal.ord continuum).ToType
  have hα_card : #α = continuum := by
    simp [α]
  have hsurj_enum : ∃ enum : α → LargeClosed, Function.Surjective enum := by
    have hle : #LargeClosed ≤ #α := by rw [hα_card]; exact card_largeClosed_le
    obtain ⟨inj⟩ := (Cardinal.le_def LargeClosed α).mp hle
    haveI : Nonempty LargeClosed := nonempty_largeClosed
    exact ⟨Function.invFun inj, Function.invFun_surjective inj.injective⟩
  obtain ⟨enum, henum_surj⟩ := hsurj_enum
  -- Transfinite recursion on α = (ord continuum).ToType picking (x_i, y_i) ∈ (enum i).1
  -- with x_i ∉ span_ℚ {x_j | j < i}
  have hex_step : ∀ (i : α) (prev : ∀ j : α, j < i → ℝ × ℝ),
      ∃ p ∈ (enum i).1,
        p.1 ∉ (Submodule.span ℚ (Set.range fun j : Set.Iio i => (prev j.1 j.2).1) : Set ℝ) := by
    intro i prev
    let S : Set ℝ := Set.range fun j : Set.Iio i => (prev j.1 j.2).1
    have hS_lt : #S < continuum := by
      have h1 : #S ≤ #(Set.Iio i) := Cardinal.mk_range_le
      have h2 : #(Set.Iio i) < #α := Cardinal.mk_Iio_lt i (by simp [α])
      rw [hα_card] at h2
      exact lt_of_le_of_lt h1 h2
    have hspan_lt : #(Submodule.span ℚ S : Set ℝ) < continuum := card_span_lt_continuum hS_lt
    by_contra hno
    push Not at hno
    have hsub : Prod.fst '' (enum i).1 ⊆ (Submodule.span ℚ S : Set ℝ) := by
      rintro x ⟨p, hp, rfl⟩
      exact hno p hp
    have hle := Cardinal.mk_le_mk_of_subset hsub
    rw [(enum i).2.2] at hle
    exact not_lt_of_ge hle hspan_lt
  let step : ∀ i : α, (∀ j : α, j < i → ℝ × ℝ) → ℝ × ℝ := fun i prev =>
    Classical.choose (hex_step i prev)
  let pts : α → ℝ × ℝ := WellFounded.fix wellFounded_lt step
  have hpts_spec : ∀ i : α,
      pts i ∈ (enum i).1 ∧
      (pts i).1 ∉ (Submodule.span ℚ (Set.range fun j : Set.Iio i => (pts j.1).1) : Set ℝ) := by
    intro i
    have hfix : pts i = step i (fun j _ => pts j) := WellFounded.fix_eq wellFounded_lt step i
    rw [hfix]
    exact Classical.choose_spec (hex_step i (fun j _ => pts j))
  have hpts_mem : ∀ i : α, pts i ∈ (enum i).1 := fun i => (hpts_spec i).1
  have hpts_indep : ∀ i : α,
      (pts i).1 ∉ (Submodule.span ℚ (Set.range fun j : Set.Iio i => (pts j.1).1) : Set ℝ) :=
    fun i => (hpts_spec i).2
  -- Prove LinearIndependent ℚ (fun i => (pts i).1)
  have hli : LinearIndependent ℚ (fun i : α => (pts i).1) := by
    rw [linearIndependent_iff']
    intro s c hsum
    by_contra hnot
    push Not at hnot
    let s' := s.filter (fun i => c i ≠ 0)
    have hs'_ne : s'.Nonempty := by
      obtain ⟨i, hi, hci⟩ := hnot
      exact ⟨i, Finset.mem_filter.mpr ⟨hi, hci⟩⟩
    let m : α := s'.max' hs'_ne
    have hm_mem : m ∈ s' := Finset.max'_mem s' hs'_ne
    have hcm_ne : c m ≠ 0 := (Finset.mem_filter.mp hm_mem).2
    have hsum' : ∑ i ∈ s', c i • (pts i).1 = 0 := by
      rw [← hsum]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hnot' => ?_
      simp only [s', Finset.mem_filter, hi, true_and, not_not] at hnot'
      rw [hnot', zero_smul]
    have hsplit : c m • (pts m).1 + ∑ i ∈ s'.erase m, c i • (pts i).1 = 0 := by
      rwa [Finset.add_sum_erase s' (fun i => c i • (pts i).1) hm_mem]
    have hptm_eq : (pts m).1 = ∑ i ∈ s'.erase m, (-(c m)⁻¹ * c i) • (pts i).1 := by
      have h1 : c m • (pts m).1 = -(∑ i ∈ s'.erase m, c i • (pts i).1) :=
        eq_neg_of_add_eq_zero_left hsplit
      have h2 := congr_arg ((c m)⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hcm_ne, one_smul, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
      rw [h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, neg_mul, neg_smul]
    have hptm_in : (pts m).1 ∈ Submodule.span ℚ (Set.range fun j : Set.Iio m => (pts j.1).1) := by
      rw [hptm_eq]
      refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
      have hi_lt : i < m :=
        lt_of_le_of_ne (Finset.le_max' s' i (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)
      exact Submodule.subset_span ⟨⟨i, hi_lt⟩, rfl⟩
    exact hpts_indep m hptm_in
  -- Extend (pts i).1 ↦ (pts i).2 to a ℚ-linear map f : ℝ →ₗ[ℚ] ℝ
  let g0 : Submodule.span ℚ (Set.range fun i : α => (pts i).1) →ₗ[ℚ] ℝ :=
    (Module.Basis.span hli).constr ℚ (fun i => (pts i).2)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span ℚ (Set.range fun i : α => (pts i).1))
  let f : ℝ →ₗ[ℚ] ℝ := g0.comp (Submodule.projectionOnto _ _ hW)
  refine ⟨f, fun C hC hCcard => ?_⟩
  obtain ⟨i, hi⟩ := henum_surj ⟨C, hC, hCcard⟩
  have hmem : pts i ∈ C := by
    have := hpts_mem i
    rwa [hi] at this
  have hfx : f (pts i).1 = (pts i).2 := by
    have hmem_span : (pts i).1 ∈ Submodule.span ℚ (Set.range fun j : α => (pts j).1) :=
      Submodule.subset_span ⟨i, rfl⟩
    have hproj : Submodule.projectionOnto _ _ hW (pts i).1 = ⟨(pts i).1, hmem_span⟩ :=
      Submodule.projectionOnto_apply_left hW ⟨(pts i).1, hmem_span⟩
    have hbasis_eq : (⟨(pts i).1, hmem_span⟩ : Submodule.span ℚ (Set.range fun j : α => (pts j).1)) =
        Module.Basis.span hli i := by
      apply Subtype.ext
      simp [Module.Basis.span_apply]
    simp only [f, LinearMap.comp_apply, hproj, hbasis_eq, g0, Module.Basis.constr_basis]
  refine ⟨(pts i).1, ?_⟩
  rw [hfx]
  exact hmem

/-- The graph subgroup of a `ℚ`-linear map `f : ℝ →ₗ[ℚ] ℝ`, endowed with multiplicative `Group`
structure from addition in `ℝ × ℝ` and the subspace topology from `ℝ × ℝ`. -/
private abbrev GraphGrp (f : ℝ →ₗ[ℚ] ℝ) : Type :=
  {p : ℝ × ℝ // p.2 = f p.1}

private instance (f : ℝ →ₗ[ℚ] ℝ) : Group (GraphGrp f) where
  mul p q := ⟨p.1 + q.1, by simp [p.2, q.2]⟩
  one := ⟨0, by simp⟩
  inv p := ⟨-p.1, by simp [p.2]⟩
  mul_assoc a b c := Subtype.ext (add_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (zero_add a.1)
  mul_one a := Subtype.ext (add_zero a.1)
  inv_mul_cancel a := Subtype.ext (neg_add_cancel a.1)

private instance (f : ℝ →ₗ[ℚ] ℝ) : IsTopologicalGroup (GraphGrp f) where
  continuous_mul := by
    refine continuous_induced_rng.mpr ?_
    exact (continuous_subtype_val.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)
  continuous_inv := by
    refine continuous_induced_rng.mpr ?_
    exact continuous_subtype_val.neg

private lemma graph_dense {f : ℝ →ₗ[ℚ] ℝ}
    (hmeet : ∀ C : Set (ℝ × ℝ), IsClosed C → #(Prod.fst '' C) = continuum → ∃ x : ℝ, (x, f x) ∈ C) :
    Dense {p : ℝ × ℝ | p.2 = f p.1} := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨p0, hp0⟩ := hUne
  rw [Metric.isOpen_iff] at hU
  obtain ⟨r, hr, hball⟩ := hU p0 hp0
  let C : Set (ℝ × ℝ) := Metric.closedBall p0 (r / 2)
  have hC_closed : IsClosed C := Metric.isClosed_closedBall
  have hC_sub : C ⊆ U := fun p hp => hball (lt_of_le_of_lt hp (half_lt_self hr))
  have hC_card : #(Prod.fst '' C) = continuum := by
    refine le_antisymm ?_ ?_
    · calc
        #(Prod.fst '' C) ≤ #ℝ := Cardinal.mk_set_le _
        _ = continuum := Cardinal.mk_real
    · have hsub : Set.Ioo (p0.1 - r / 2) (p0.1 + r / 2) ⊆ Prod.fst '' C := by
        intro x hx
        refine ⟨(x, p0.2), ?_, rfl⟩
        rw [Metric.mem_closedBall, Prod.dist_eq, dist_self, max_eq_left (dist_nonneg)]
        rw [Real.dist_eq, abs_le]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      rw [← Cardinal.mk_Ioo_real (by linarith : p0.1 - r / 2 < p0.1 + r / 2)]
      exact Cardinal.mk_le_mk_of_subset hsub
  obtain ⟨x, hxC⟩ := hmeet C hC_closed hC_card
  exact ⟨(x, f x), hC_sub hxC, rfl⟩

private lemma graph_connected {f : ℝ →ₗ[ℚ] ℝ}
    (hmeet : ∀ C : Set (ℝ × ℝ), IsClosed C → #(Prod.fst '' C) = continuum → ∃ x : ℝ, (x, f x) ∈ C) :
    ConnectedSpace (GraphGrp f) := by
  have hdense := graph_dense hmeet
  let Γ : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 = f p.1}
  have hpre : IsPreconnected Γ := by
    intro U V hU hV hsub hUΓ hVΓ
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    -- Since Γ is dense and U ∩ V is open with Γ ∩ (U ∩ V) = ∅, U ∩ V = ∅
    have hUV_empty : U ∩ V = ∅ := by
      by_contra hne
      obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr hne
      obtain ⟨q, hqUV, hqΓ⟩ := (dense_iff_inter_open.mp hdense) (U ∩ V) (hU.inter hV) ⟨p, hp⟩
      have hmem : q ∈ Γ ∩ (U ∩ V) := ⟨hqΓ, hqUV⟩
      rw [hdisj] at hmem
      exact hmem
    let C : Set (ℝ × ℝ) := (U ∪ V)ᶜ
    have hC_closed : IsClosed C := (hU.union hV).isClosed_compl
    -- π₁(U) and π₁(V) are nonempty open sets covering ℝ
    have hU1_open : IsOpen (Prod.fst '' U) := isOpenMap_fst U hU
    have hV1_open : IsOpen (Prod.fst '' V) := isOpenMap_fst V hV
    have hU1_ne : (Prod.fst '' U).Nonempty := by
      obtain ⟨p, _, hpU⟩ := hUΓ; exact ⟨p.1, p, hpU, rfl⟩
    have hV1_ne : (Prod.fst '' V).Nonempty := by
      obtain ⟨p, _, hpV⟩ := hVΓ; exact ⟨p.1, p, hpV, rfl⟩
    have hcover : (Set.univ : Set ℝ) ⊆ Prod.fst '' U ∪ Prod.fst '' V := by
      intro x _
      have hxΓ : (x, f x) ∈ Γ := rfl
      rcases hsub hxΓ with h1 | h2
      · exact Or.inl ⟨(x, f x), h1, rfl⟩
      · exact Or.inr ⟨(x, f x), h2, rfl⟩
    have hinter_ne : (Prod.fst '' U ∩ Prod.fst '' V).Nonempty := by
      simpa using isPreconnected_univ (Prod.fst '' U) (Prod.fst '' V) hU1_open hV1_open hcover
        (by simpa using hU1_ne) (by simpa using hV1_ne)
    -- Every x ∈ π₁(U) ∩ π₁(V) belongs to π₁(C) by connectedness of {x} × ℝ
    have hW_sub : Prod.fst '' U ∩ Prod.fst '' V ⊆ Prod.fst '' C := by
      rintro x ⟨⟨⟨x1, y1⟩, hp1, rfl⟩, ⟨⟨x2, y2⟩, hp2, hx2⟩⟩
      dsimp only at hx2
      subst hx2
      by_contra hnotC
      have hline_sub : Set.univ ⊆ (fun y : ℝ => (x2, y)) ⁻¹' U ∪ (fun y : ℝ => (x2, y)) ⁻¹' V := by
        intro y _
        by_contra hnot
        apply hnotC
        refine ⟨(x2, y), ?_, rfl⟩
        intro hmem
        exact hnot hmem
      have hcont : Continuous (fun y : ℝ => (x2, y)) := continuous_const.prodMk continuous_id
      have hmeet_y := isPreconnected_univ
        ((fun y : ℝ => (x2, y)) ⁻¹' U) ((fun y : ℝ => (x2, y)) ⁻¹' V)
        (hU.preimage hcont) (hV.preimage hcont) hline_sub
        ⟨y1, trivial, hp1⟩ ⟨y2, trivial, hp2⟩
      obtain ⟨y, _, hyU, hyV⟩ := hmeet_y
      have hmem : (x2, y) ∈ U ∩ V := ⟨hyU, hyV⟩
      rw [hUV_empty] at hmem
      exact hmem
    -- Since π₁(U) ∩ π₁(V) is nonempty open in ℝ, it contains a nontrivial interval, hence #(π₁(C)) = 𝔠
    have hW_open : IsOpen (Prod.fst '' U ∩ Prod.fst '' V) := hU1_open.inter hV1_open
    obtain ⟨x0, hx0⟩ := hinter_ne
    rw [Metric.isOpen_iff] at hW_open
    obtain ⟨r, hr, hball⟩ := hW_open x0 hx0
    have hIoo_sub : Set.Ioo (x0 - r) (x0 + r) ⊆ Prod.fst '' C := by
      intro x hx
      apply hW_sub
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hC_card : #(Prod.fst '' C) = continuum := by
      refine le_antisymm ?_ ?_
      · calc
          #(Prod.fst '' C) ≤ #ℝ := Cardinal.mk_set_le _
          _ = continuum := Cardinal.mk_real
      · rw [← Cardinal.mk_Ioo_real (by linarith : x0 - r < x0 + r)]
        exact Cardinal.mk_le_mk_of_subset hIoo_sub
    obtain ⟨x, hxC⟩ := hmeet C hC_closed hC_card
    exact hxC (hsub (show (x, f x) ∈ Γ from rfl))
  have hconn : IsConnected Γ := ⟨⟨(0, 0), by simp [Γ]⟩, hpre⟩
  exact Subtype.connectedSpace hconn

private lemma graph_not_locallyCompact {f : ℝ →ₗ[ℚ] ℝ}
    (hmeet : ∀ C : Set (ℝ × ℝ), IsClosed C → #(Prod.fst '' C) = continuum → ∃ x : ℝ, (x, f x) ∈ C) :
    ¬ LocallyCompactSpace (GraphGrp f) := by
  intro hlc
  have hdense := graph_dense hmeet
  let p0 : GraphGrp f := ⟨(0, 0), by simp⟩
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds p0
  rw [nhds_subtype_eq_comap, Filter.mem_comap] at hK_nhds
  obtain ⟨U, hU_nhds, hU_sub⟩ := hK_nhds
  obtain ⟨V, hVU, hV_open, hp0V⟩ := mem_nhds_iff.mp hU_nhds
  have hK_img_comp : IsCompact ((Subtype.val : GraphGrp f → ℝ × ℝ) '' K) :=
    hK_comp.image continuous_subtype_val
  have hK_img_closed : IsClosed ((Subtype.val : GraphGrp f → ℝ × ℝ) '' K) :=
    hK_img_comp.isClosed
  -- Show V ⊆ Subtype.val '' K using density of Γ = range Subtype.val
  have hV_sub : V ⊆ (Subtype.val : GraphGrp f → ℝ × ℝ) '' K := by
    intro q hqV
    have hq_cl : q ∈ closure (V ∩ {p : ℝ × ℝ | p.2 = f p.1}) := by
      rw [mem_closure_iff]
      intro W hW hqW
      exact (dense_iff_inter_open.mp hdense) (W ∩ V) (hW.inter hV_open) ⟨q, hqW, hqV⟩ |>
        fun ⟨r, ⟨hrW, hrV⟩, hrΓ⟩ => ⟨r, hrW, hrV, hrΓ⟩
    have hsub_K : V ∩ {p : ℝ × ℝ | p.2 = f p.1} ⊆ (Subtype.val : GraphGrp f → ℝ × ℝ) '' K := by
      rintro r ⟨hrV, hrΓ⟩
      exact ⟨⟨r, hrΓ⟩, hU_sub (hVU hrV), rfl⟩
    exact hK_img_closed.closure_subset_iff.mpr hsub_K hq_cl
  -- Since (0, 0) ∈ V and V is open, some (0, ε) ∈ V ⊆ Subtype.val '' K ⊆ Γ, contradicting f 0 = 0
  rw [Metric.isOpen_iff] at hV_open
  obtain ⟨ε, hε, hball⟩ := hV_open (0, 0) hp0V
  have hptV : ((0 : ℝ), ε / 2) ∈ V := by
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero,
      abs_of_pos (half_pos hε), max_eq_right (le_of_lt (half_pos hε))]
    exact half_lt_self hε
  obtain ⟨⟨r, hrΓ⟩, _, hr_eq⟩ := hV_sub hptV
  have h1 : r.1 = 0 := congr_arg Prod.fst hr_eq
  have h2 : r.2 = ε / 2 := congr_arg Prod.snd hr_eq
  rw [h1, h2, map_zero] at hrΓ
  linarith

private lemma locallyCompact_of_homeo {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [LocallyCompactSpace Y] (e : X ≃ₜ Y) : LocallyCompactSpace X := by
  refine ⟨fun x s hs => ?_⟩
  have hmem : e.symm ⁻¹' s ∈ nhds (e x) :=
    e.symm.continuous.continuousAt.preimage_mem_nhds (by simpa using hs)
  obtain ⟨K, hK_mem, hK_sub, hK_comp⟩ := local_compact_nhds hmem
  refine ⟨e.symm '' K, ?_, ?_, hK_comp.image e.symm.continuous⟩
  · have hpre : e ⁻¹' K = e.symm '' K := by
      ext a
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro h; exact ⟨e a, h, e.symm_apply_apply a⟩
      · rintro ⟨y, hy, rfl⟩; simpa using hy
    rw [← hpre]
    exact e.continuous.continuousAt.preimage_mem_nhds hK_mem
  · rintro _ ⟨y, hy, rfl⟩
    exact hK_sub hy

end OMA.Mo498994Disproof

open OMA.S_mo_498994 OMA.Mo498994Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_498994.main) := by
  intro hmain
  obtain ⟨f, hmeet⟩ := exists_jones_linearMap
  have : ConnectedSpace (GraphGrp f) := graph_connected hmeet
  have hnotlc : ¬ LocallyCompactSpace (GraphGrp f) := graph_not_locallyCompact hmeet
  have hres := hmain (GraphGrp f) ⟨Subtype.val, Topology.IsEmbedding.subtypeVal⟩
  rcases hres with h | h | h | h | h
  · obtain ⟨e⟩ := h; exact hnotlc (locallyCompact_of_homeo e)
  · obtain ⟨e⟩ := h; exact hnotlc (locallyCompact_of_homeo e)
  · obtain ⟨e⟩ := h; exact hnotlc (locallyCompact_of_homeo e)
  · obtain ⟨e⟩ := h
    have : LocallyCompactSpace {p : ℝ × ℝ // p ≠ 0} :=
      IsOpen.locallyCompactSpace isOpen_ne
    exact hnotlc (locallyCompact_of_homeo e)
  · obtain ⟨e⟩ := h; exact hnotlc (locallyCompact_of_homeo e)

