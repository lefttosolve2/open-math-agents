import OMAStatements.S_arxiv_2012_14380

open OMA.S_arxiv_2012_14380
open scoped BigOperators
noncomputable section
open Classical

namespace OMA

private abbrev Space (n : ℕ) := Fin n → ℝ

private theorem separateVertex {n : ℕ} {s : Finset (Space n)} {x : Space n}
    (hx : x ∉ convexHull ℝ ((s.erase x : Finset (Space n)) : Set (Space n))) :
    ∃ l : Space n →ₗ[ℝ] ℝ, ∀ y ∈ s.erase x, l x < l y := by
  let T : Set (Space n) := (s.erase x : Finset (Space n))
  rcases geometric_hahn_banach_point_closed (convex_convexHull ℝ T)
    ((Finset.finite_toSet (s.erase x)).isCompact_convexHull ℝ).isClosed hx with ⟨l, c, hl, hc⟩
  exact ⟨l.toLinearMap, fun y hy => hl.trans (hc y (subset_convexHull ℝ T hy))⟩

private theorem face_trans {n : ℕ} {s t u : Finset (Space n)}
    (hst : face s t) (htu : face t u) : face s u := by
  obtain ⟨hst, l, c, hl⟩ := hst
  obtain ⟨htu, m, b, hm⟩ := htu
  have hlarge : ∃ N : ℝ, ∀ z ∈ s \ t, (b - m z) / (l z - c) < N := by
    let f : Space n → ℝ := fun z => (b - m z) / (l z - c)
    obtain ⟨B, hB⟩ := ((Finset.finite_toSet (s \ t)).image f).bddAbove
    exact ⟨B + 1, fun z hz => (hB (Set.mem_image_of_mem f hz)).trans_lt (by linarith)⟩
  obtain ⟨N, hN⟩ := hlarge
  refine ⟨htu.trans hst, N • l + m, N * c + b, ?_⟩
  intro z hz
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  by_cases hzt : z ∈ t
  · rw [(hl z hz).1 hzt]
    exact ⟨fun h => by rw [(hm z hzt).1 h], fun h => by linarith [(hm z hzt).2 h]⟩
  · have hpos : 0 < l z - c := sub_pos.mpr ((hl z hz).2 hzt)
    have h := (div_lt_iff₀ hpos).mp (hN z (Finset.mem_sdiff.mpr ⟨hz, hzt⟩))
    exact ⟨fun hz => (hzt (htu hz)).elim, fun _ => by linarith⟩

private theorem dim_eq_span {n : ℕ} {s : Finset (Space n)} {x : Space n} (hx : x ∈ s) :
    vectorSpan ℝ (s : Set (Space n)) =
      Submodule.span ℝ ((fun y => y - x) '' (s.erase x : Set (Space n))) := by
  simpa only [Finset.coe_erase, vsub_eq_sub] using
    (vectorSpan_eq_span_vsub_set_right_ne ℝ (show x ∈ (s : Set (Space n)) from hx))

private theorem coneVertices {n : ℕ} {s : Finset (Space n)} (hs : Vertices s)
    {x : Space n} (hx : x ∈ s) (l : Space n →ₗ[ℝ] ℝ)
    (hl : ∀ y ∈ s.erase x, l x < l y) :
    Set.InjOn (fun y => (l y - l x)⁻¹ • (y - x)) (s.erase x : Set (Space n)) := by
  intro y hy z hz he
  have hy' := Finset.mem_erase.mp hy
  have hz' := Finset.mem_erase.mp hz
  have hpy := sub_pos.mpr (hl y hy)
  have hpz := sub_pos.mpr (hl z hz)
  have aux : ∀ {a b : Space n}, a ∈ s.erase x → b ∈ s.erase x →
      l a ≤ l b → (l a - l x)⁻¹ • (a - x) = (l b - l x)⁻¹ • (b - x) → a = b := by
    intro a b ha hb hab h
    have hpa := sub_pos.mpr (hl a ha)
    have hpb := sub_pos.mpr (hl b hb)
    have hscale := congrArg (fun v : Space n => (l a - l x) • v) h
    rw [smul_smul, smul_smul, mul_inv_cancel₀ hpa.ne', one_smul, ← div_eq_mul_inv] at hscale
    by_contra hne
    apply hs a (Finset.mem_of_mem_erase ha)
    have hxa : x ∈ s.erase a := Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase ha).symm, hx⟩
    have hba : b ∈ s.erase a := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_of_mem_erase hb⟩
    have ht : (l a - l x) / (l b - l x) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(div_pos hpa hpb).le, (div_le_one hpb).mpr (by linarith)⟩
    have hm := (convex_convexHull ℝ (s.erase a : Set (Space n))).segment_subset
      (subset_convexHull ℝ _ hxa) (subset_convexHull ℝ _ hba)
    apply hm
    have hh := lineMap_mem_segment ℝ x b ht
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, ← hscale, sub_add_cancel] at hh
    exact hh
  exact (le_total (l y) (l z)).elim (fun h => aux hy hz h he)
    (fun h => (aux hz hy h he.symm).symm)

private theorem degree_bound {n : ℕ} {s : Finset (Space n)} (hs : Vertices s)
    {x : Space n} (hx : x ∈ s) :
    dimension s ≤ (s.filter (edge s x)).card := by
  obtain ⟨l, hl⟩ := separateVertex (hs x hx)
  let f : Space n → Space n := fun y => (l y - l x)⁻¹ • (y - x)
  let T := (s.erase x).image f
  let H := convexHull ℝ (T : Set (Space n))
  let E := H.extremePoints ℝ
  have hET : E ⊆ (T : Set (Space n)) := extremePoints_convexHull_subset
  have hE : E.Finite := T.finite_toSet.subset hET
  have hhull : convexHull ℝ E = H := by
    have hc := closure_convexHull_extremePoints
      (T.finite_toSet.isCompact_convexHull ℝ) (convex_convexHull ℝ (T : Set (Space n)))
    rwa [(hE.isCompact_convexHull ℝ).isClosed.closure_eq] at hc
  have hspan : vectorSpan ℝ (s : Set (Space n)) ≤ Submodule.span ℝ E := by
    rw [dim_eq_span hx]
    apply Submodule.span_le.mpr
    rintro _ ⟨y, hy, rfl⟩
    have hyH : f y ∈ H := subset_convexHull ℝ _ (Finset.mem_image.mpr ⟨y, hy, rfl⟩)
    have hfy : f y ∈ Submodule.span ℝ E := by
      rw [← hhull] at hyH
      exact convexHull_min Submodule.subset_span (Submodule.convex _) hyH
    have hpos := sub_pos.mpr (hl y hy)
    have h := (Submodule.span ℝ E).smul_mem (l y - l x) hfy
    change y - x ∈ Submodule.span ℝ E
    simpa only [f, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul] using h
  have hEdge : ∀ y ∈ s.erase x, f y ∈ E → edge s x y := by
    intro y hy hfy
    have hfyT : f y ∈ T := hET hfy
    have hfsep : f y ∉ convexHull ℝ (T.erase (f y) : Set (Space n)) := by
      have h := ((convex_convexHull ℝ (T : Set (Space n))).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp hfy).2
      have hsub : (T.erase (f y) : Set (Space n)) ⊆ H \ {f y} := by
        intro z hz
        have hz' := Finset.mem_erase.mp (show z ∈ T.erase (f y) from hz)
        exact ⟨subset_convexHull ℝ _ hz'.2, hz'.1⟩
      exact fun hh => h (convexHull_mono hsub hh)
    obtain ⟨m, hm⟩ := separateVertex hfsep
    let g := m - (m (f y)) • l
    have hg : ∀ z ∈ s.erase x,
        g z - g x = (l z - l x) * (m (f z) - m (f y)) := by
      intro z hz
      have hpos := sub_pos.mpr (hl z hz)
      have he : (l z - l x) * m (f z) = m z - m x := by
        simp only [f, map_smul, map_sub, smul_eq_mul]
        field_simp
      simp only [g, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      linarith
    have hne : x ≠ y := (Finset.ne_of_mem_erase hy).symm
    refine ⟨hne, ?_⟩
    refine ⟨?_, g, g x, ?_⟩
    · exact Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr (Finset.mem_of_mem_erase hy)⟩
    intro z hz
    refine ⟨?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      intro h
      rcases h with h | h
      · rw [h]
      · rw [h]
        simpa [sub_eq_zero] using hg y hy
    · intro hzt
      have hxz : z ≠ x := fun e => hzt (by simp [e])
      have hyz : z ≠ y := fun e => hzt (by simp [e])
      have hza : z ∈ s.erase x := Finset.mem_erase.mpr ⟨hxz, hz⟩
      have hfz : f z ∈ T.erase (f y) := Finset.mem_erase.mpr
        ⟨fun e => hyz (coneVertices hs hx l hl hza hy e), Finset.mem_image.mpr ⟨z, hza, rfl⟩⟩
      exact sub_pos.mp ((hg z hza).symm ▸ mul_pos (sub_pos.mpr (hl z hza)) (sub_pos.mpr (hm _ hfz)))
  have hcount : hE.toFinset.card ≤ (s.filter (edge s x)).card := by
    calc
      hE.toFinset.card ≤ ((s.filter (edge s x)).image f).card := by
        apply Finset.card_le_card
        intro z hz
        have hzE : z ∈ E := hE.mem_toFinset.mp hz
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (hET hzE)
        exact Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr
          ⟨Finset.mem_of_mem_erase hy, hEdge y hy hzE⟩, rfl⟩
      _ ≤ _ := Finset.card_image_le
  calc
    dimension s ≤ Module.finrank ℝ (Submodule.span ℝ E) := Submodule.finrank_mono hspan
    _ ≤ hE.toFinset.card := by
      have hk := finrank_span_finset_le_card (R := ℝ) hE.toFinset
      change Module.finrank ℝ (Submodule.span ℝ (hE.toFinset : Set (Space n))) ≤ _ at hk
      exact (congrArg (fun U : Set (Space n) => Module.finrank ℝ (Submodule.span ℝ U))
        hE.coe_toFinset.symm).le.trans hk
    _ ≤ _ := hcount

private theorem facet_exists {n : ℕ} {s : Finset (Space n)} (hs : Vertices s)
    (hd : 0 < dimension s) :
    ∃ t : Finset (Space n), t.Nonempty ∧ t ⊂ s ∧ face s t ∧
      dimension t + 1 = dimension s := by
  have hsn : s.Nonempty := by
    by_contra h
    have he := Finset.not_nonempty_iff_eq_empty.mp h
    subst s
    have hset : ((∅ : Finset (Space n)) : Set (Space n)) = ∅ := by ext z; simp
    unfold dimension at hd
    rw [hset, vectorSpan_empty, finrank_bot] at hd
    exact (lt_irrefl 0) hd
  obtain ⟨x, hx⟩ := hsn
  have hs₂ : 1 < s.card := by
    by_contra! hh
    have hxs : (s : Set (Space n)) ⊆ {x} := by
      intro z hz
      exact Finset.card_le_one.mp hh z hz x hx
    have hspan := vectorSpan_mono ℝ hxs
    rw [vectorSpan_singleton] at hspan
    have hh' := Submodule.finrank_mono hspan
    simp only [finrank_bot] at hh'
    exact (not_lt_of_ge hh') hd
  obtain ⟨l0, hl0⟩ := separateVertex (hs x hx)
  have hface0 : face s {x} := by
    refine ⟨Finset.singleton_subset_iff.mpr hx, l0, l0 x, ?_⟩
    intro z hz
    simpa using (show (z = x → l0 z = l0 x) ∧ (z ≠ x → l0 x < l0 z) from
      ⟨fun h => congrArg l0 h, fun h => hl0 z (Finset.mem_erase.mpr ⟨h, hz⟩)⟩)
  let faces := s.powerset.filter (fun t => t.Nonempty ∧ t ⊂ s ∧ face s t)
  have h0 : {x} ∈ faces := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hx),
      Finset.singleton_nonempty x,
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hx, fun h => by
        rw [← h, Finset.card_singleton] at hs₂
        exact (lt_irrefl 1) hs₂⟩,
      hface0⟩
  obtain ⟨t, ht, htmax⟩ := Finset.exists_max_image faces Finset.card ⟨{x}, h0⟩
  rcases (Finset.mem_filter.mp ht).2 with ⟨htne, htproper, htface⟩
  obtain ⟨hts, l, c, hl⟩ := htface
  obtain ⟨a, ha⟩ := htne
  obtain ⟨y, hys, hyt⟩ := Finset.exists_of_ssubset htproper
  have hla := (hl a (hts ha)).1 ha
  have hly := (hl y hys).2 hyt
  let T := vectorSpan ℝ (t : Set (Space n))
  let S := vectorSpan ℝ (s : Set (Space n))
  have hT : T ≤ LinearMap.ker l := by
    change vectorSpan ℝ (t : Set (Space n)) ≤ LinearMap.ker l
    rw [dim_eq_span ha]
    apply Submodule.span_le.mpr
    rintro _ ⟨b, hb, rfl⟩
    change b - a ∈ LinearMap.ker l
    rw [LinearMap.mem_ker, map_sub, (hl b (hts (Finset.mem_of_mem_erase hb))).1
      (Finset.mem_of_mem_erase hb), hla, sub_self]
  have hya : y - a ∉ T := by
    intro h
    have he := LinearMap.mem_ker.mp (hT h)
    rw [map_sub, hla] at he
    linarith
  have hTlt : T < S := by
    refine lt_of_le_of_ne (vectorSpan_mono ℝ (by exact hts)) ?_
    intro h
    apply hya
    rw [h]
    exact vsub_mem_vectorSpan ℝ hys (hts ha)
  refine ⟨t, ⟨a, ha⟩, htproper, ⟨hts, l, c, hl⟩, le_antisymm ?_ ?_⟩
  · exact Submodule.finrank_strictMono hTlt
  by_contra! hlt
  let W := T ⊔ ℝ ∙ (y - a)
  have hWd : Module.finrank ℝ W = dimension t + 1 := Submodule.finrank_sup_span_singleton hya
  have hnot : ¬ S ≤ W := fun h =>
    (not_le_of_gt hlt) (hWd ▸ Submodule.finrank_mono h)
  obtain ⟨z, hzs, hzW⟩ : ∃ z ∈ s.erase a, z - a ∉ W := by
    by_contra! hh
    apply hnot
    change vectorSpan ℝ (s : Set (Space n)) ≤ W
    rw [dim_eq_span (hts ha)]
    exact Submodule.span_le.mpr (by rintro _ ⟨b, hb, rfl⟩; exact hh b hb)
  obtain ⟨m, hmW, hmz⟩ := LinearMap.exists_extend_of_notMem (0 : W →ₗ[ℝ] ℝ) hzW 1
  have hm0 : ∀ v ∈ W, m v = 0 := by
    intro v hv
    have h := congrArg (fun f : W →ₗ[ℝ] ℝ => f ⟨v, hv⟩) hmW
    simpa using h
  have hmT : ∀ b ∈ t, m (b - a) = 0 := fun b hb =>
    hm0 _ (show b - a ∈ W from (le_sup_left : T ≤ W) (vsub_mem_vectorSpan ℝ hb ha))
  have hmy : m (y - a) = 0 := hm0 _ ((le_sup_right : ℝ ∙ (y - a) ≤ W)
    (Submodule.mem_span_singleton_self _))
  let A := s.filter (fun b => 0 < m (b - a))
  let ratio := fun b : Space n => (l b - c) / m (b - a)
  have hA : A.Nonempty := ⟨z, Finset.mem_filter.mpr
    ⟨Finset.mem_of_mem_erase hzs, by rw [hmz]; norm_num⟩⟩
  obtain ⟨b, hbA, hbmin⟩ := Finset.exists_min_image A ratio hA
  have hb := (Finset.mem_filter.mp hbA).1
  have hbpos := (Finset.mem_filter.mp hbA).2
  have hbt : b ∉ t := by
    intro h
    rw [hmT b h] at hbpos
    exact (lt_irrefl 0) hbpos
  let k := ratio b
  have hk : 0 < k := div_pos (sub_pos.mpr ((hl b hb).2 hbt)) hbpos
  let g : Space n →ₗ[ℝ] ℝ := l - k • m
  have hdiff : ∀ e, g e - g a = l e - c - k * m (e - a) := by
    intro e
    simp only [g, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, map_sub, hla]
    ring
  have hge : ∀ e ∈ s, g a ≤ g e := by
    intro e he
    apply sub_nonneg.mp
    rw [hdiff]
    by_cases hpos : 0 < m (e - a)
    · exact sub_nonneg.mpr ((le_div_iff₀ hpos).mp (hbmin e (Finset.mem_filter.mpr ⟨he, hpos⟩)))
    · have hn := mul_nonpos_of_nonneg_of_nonpos hk.le (le_of_not_gt hpos)
      have hle : c ≤ l e := by
        by_cases het : e ∈ t
        · rw [(hl e he).1 het]
        · exact ((hl e he).2 het).le
      linarith
  let u := s.filter (fun e => g e = g a)
  have hut : t ⊆ u := by
    intro e he
    apply Finset.mem_filter.mpr
    refine ⟨hts he, sub_eq_zero.mp ?_⟩
    rw [hdiff, (hl e (hts he)).1 he, hmT e he]
    ring
  have hbu : b ∈ u := by
    apply Finset.mem_filter.mpr
    refine ⟨hb, sub_eq_zero.mp ?_⟩
    rw [hdiff, show k = (l b - c) / m (b - a) from rfl]
    field_simp; ring
  have hyu : y ∉ u := by
    intro hy
    have he := sub_eq_zero.mpr (Finset.mem_filter.mp hy).2
    rw [hdiff, hmy] at he
    linarith
  have hus : u ⊆ s := Finset.filter_subset _ _
  have hup : u ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨hus, fun h => hyu (h ▸ hys)⟩
  have huf : face s u := by
    refine ⟨hus, g, g a, fun e he => ⟨fun hh => (Finset.mem_filter.mp hh).2, ?_⟩⟩
    intro hh
    exact lt_of_le_of_ne (hge e he) (fun h => hh (Finset.mem_filter.mpr ⟨he, h.symm⟩))
  exact (not_le_of_gt (Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr ⟨hut, fun h => hbt (h.symm ▸ hbu)⟩)))
    (htmax u (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hus, ⟨a, hut ha⟩, hup, huf⟩))

private theorem vertices_subset {n : ℕ} {s t : Finset (Space n)} (hs : Vertices s)
    (hts : t ⊆ s) : Vertices t := by
  intro x hx h
  exact hs x (hts hx) (convexHull_mono (by
    intro y hy
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, hts (Finset.mem_erase.mp hy).2⟩) h)

private theorem edge_comm {n : ℕ} {s : Finset (Space n)} {x y : Space n} :
    edge s x y ↔ edge s y x := by
  unfold edge
  rw [ne_comm, Finset.pair_comm]

private theorem edge_of_face {n : ℕ} {s t : Finset (Space n)} {x y : Space n}
    (h : face s t) (hxy : edge t x y) : edge s x y :=
  ⟨hxy.1, face_trans h hxy.2⟩

private theorem edge_pyramid {n : ℕ} {s t : Finset (Space n)} {x y : Space n}
    (hs : Vertices s) (ht : face s t) (hx : x ∈ s \ t) (hy : y ∈ t)
    (hcard : (s \ t).card = 1) : edge s x y := by
  obtain ⟨hts, l, c, hl⟩ := ht
  have hx' := Finset.mem_sdiff.mp hx
  have hxy : x ≠ y := fun h => hx'.2 (h.symm ▸ hy)
  obtain ⟨m, hm⟩ := separateVertex (vertices_subset hs hts y hy)
  have hden := sub_pos.mpr ((hl x hx'.1).2 hx'.2)
  let k := (m y - m x) / (l x - c)
  let g : Space n →ₗ[ℝ] ℝ := m + k • l
  have he : g x = g y := by
    have hmul : k * (l x - c) = m y - m x := div_mul_cancel₀ _ hden.ne'
    simp only [g, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      (hl y (hts hy)).1 hy]
    linarith
  refine ⟨hxy, ?_⟩
  refine ⟨Finset.insert_subset_iff.mpr ⟨hx'.1, Finset.singleton_subset_iff.mpr (hts hy)⟩,
    g, g y, ?_⟩
  intro z hz
  refine ⟨?_, ?_⟩
  · simpa [he] using (show (z = x ∨ z = y) → g z = g y by
      rintro (rfl | rfl)
      · exact he
      · rfl)
  · intro hn
    have hzx : z ≠ x := fun h => hn (by simp [h])
    have hzy : z ≠ y := fun h => hn (by simp [h])
    have hzT : z ∈ t := by
      by_contra h
      exact hzx (Finset.card_le_one.mp hcard.le z
        (Finset.mem_sdiff.mpr ⟨hz, h⟩) x hx)
    have hmz := hm z (Finset.mem_erase.mpr ⟨hzy, hzT⟩)
    simpa [g, (hl z hz).1 hzT, (hl y (hts hy)).1 hy] using hmz

private def missed {n : ℕ} (s u v : Finset (Space n)) : ℕ :=
  ∑ x ∈ u, ∑ y ∈ v, if x ≠ y ∧ ¬edge s x y then 1 else 0

private theorem missed_symm {n : ℕ} (s u v : Finset (Space n)) :
    missed s u v = missed s v u := by
  unfold missed
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  apply Finset.sum_congr rfl
  intro x hx
  apply if_congr
  · exact and_congr ne_comm (not_congr edge_comm)
  · rfl
  · rfl

private theorem missed_add_darts {n : ℕ} (s : Finset (Space n)) :
    missed s s s + darts s = s.card * (s.card - 1) := by
  have hD : darts s = ∑ x ∈ s, ∑ y ∈ s, if edge s x y then (1 : ℕ) else 0 := by
    unfold darts
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_product' s s (fun x y => if edge s x y then 1 else 0)
  rw [hD]
  unfold missed
  simp only [← Finset.sum_add_distrib]
  have hcount : ∀ x ∈ s, (∑ y ∈ s,
      ((if x ≠ y ∧ ¬edge s x y then 1 else 0) +
        (if edge s x y then 1 else 0))) = s.card - 1 := by
    intro x hx
    have he (y : Space n) :
        (if x ≠ y ∧ ¬edge s x y then 1 else 0) +
          (if edge s x y then 1 else 0) = (if y ≠ x then (1 : ℕ) else 0) := by
      by_cases h : edge s x y
      · simp [h, h.1.symm]
      · simp [h, ne_comm]
    simp_rw [he, ← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    rw [show s.filter (· ≠ x) = s.erase x by ext y; simp [and_comm],
      Finset.card_erase_of_mem hx]
  rw [Finset.sum_congr rfl hcount]
  simp

private theorem row_bound {n : ℕ} {s : Finset (Space n)} (hs : Vertices s) {x : Space n}
    (hx : x ∈ s) :
    (∑ y ∈ s, if x ≠ y ∧ ¬edge s x y then (1 : ℕ) else 0) ≤
      s.card - 1 - dimension s := by
  have h := Finset.card_filter_add_card_filter_not (s := s.erase x) (edge s x)
  have he : (s.erase x).filter (edge s x) = s.filter (edge s x) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨h.2.1.symm, h.1⟩, h.2⟩⟩
  have hm : (s.erase x).filter (fun y => ¬edge s x y) =
      s.filter (fun y => x ≠ y ∧ ¬edge s x y) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [he, hm, Finset.card_erase_of_mem hx] at h
  have hd := degree_bound hs hx
  rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
  omega

private theorem missed_subset_bound {n : ℕ} {s u : Finset (Space n)} (hs : Vertices s)
    (hus : u ⊆ s) :
    missed s u s ≤ u.card * (s.card - 1 - dimension s) := by
  unfold missed
  calc
    _ ≤ ∑ _ ∈ u, (s.card - 1 - dimension s) :=
      Finset.sum_le_sum (fun x hx => row_bound hs (hus hx))
    _ = _ := by simp

private theorem missed_face_mono {n : ℕ} {s t : Finset (Space n)} (h : face s t) :
    missed s t t ≤ missed t t t := by
  unfold missed
  apply Finset.sum_le_sum
  intro x hx
  apply Finset.sum_le_sum
  intro y hy
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact (h₂ ⟨h₁.1, fun he => h₁.2 (edge_of_face h he)⟩).elim
  · exact Nat.zero_le _
  · rfl

private theorem missed_split {n : ℕ} {s t : Finset (Space n)} (hts : t ⊆ s) :
    missed s s s = missed s t t + missed s (s \ t) s + missed s t (s \ t) := by
  unfold missed
  rw [← Finset.sum_sdiff hts]
  have h : ∀ x ∈ t, (∑ y ∈ s, if x ≠ y ∧ ¬edge s x y then (1 : ℕ) else 0) =
      (∑ y ∈ t, if x ≠ y ∧ ¬edge s x y then (1 : ℕ) else 0) +
        ∑ y ∈ s \ t, if x ≠ y ∧ ¬edge s x y then (1 : ℕ) else 0 := fun x _ =>
    by
      rw [add_comm]
      exact (Finset.sum_sdiff hts).symm
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib]
  ac_rfl

private theorem missed_right_mono {n : ℕ} {s u v w : Finset (Space n)} (h : v ⊆ w) :
    missed s u v ≤ missed s u w := by
  unfold missed
  exact Finset.sum_le_sum (fun x hx => Finset.sum_le_sum_of_subset_of_nonneg h
    (fun y hy hv => Nat.zero_le _))

private theorem missed_pyramid {n : ℕ} {s t : Finset (Space n)} (hs : Vertices s)
    (hf : face s t) (ha : (s \ t).card = 1) :
    missed s (s \ t) s = 0 := by
  unfold missed
  apply Finset.sum_eq_zero
  intro x hx
  apply Finset.sum_eq_zero
  intro y hy
  by_cases hyt : y ∈ t
  · simp [edge_pyramid hs hf hx hyt ha]
  · have hxy := Finset.card_le_one.mp ha.le x hx y (Finset.mem_sdiff.mpr ⟨hy, hyt⟩)
    simp [hxy]

private theorem dim_lt_card {n : ℕ} {s : Finset (Space n)} (hs : s.Nonempty) :
    dimension s < s.card := by
  obtain ⟨x, hx⟩ := hs
  unfold dimension
  rw [dim_eq_span hx, ← Finset.coe_image]
  exact (finrank_span_finset_le_card ((s.erase x).image (fun y => y - x))).trans_lt
    (Finset.card_image_le.trans_lt (Finset.card_erase_lt_of_mem hx))

private theorem missing_bound {n : ℕ} (d : ℕ) (s : Finset (Space n)) (k : ℕ)
    (hs : Vertices s) (hd : dimension s = d) (hv : s.card = d + k)
    (hk : 1 ≤ k) (hkd : k ≤ d) : missed s s s ≤ 2 * k * (k - 1) := by
  induction d using Nat.strong_induction_on generalizing s k with
  | h d ih =>
    have hdiff : s.card - 1 - dimension s = k - 1 := by omega
    have hdeg := missed_subset_bound hs (Finset.Subset.refl s)
    rw [hdiff, hv] at hdeg
    by_cases heq : k = d
    · rw [← heq, ← two_mul] at hdeg
      exact hdeg
    have hpos : 0 < dimension s := by omega
    obtain ⟨t, htn, htp, hf, htD⟩ := facet_exists hs hpos
    let a := (s \ t).card
    let j := t.card - dimension t
    have ha : 0 < a := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr (not_le_of_gt htp))
    have ha' : a = s.card - t.card := Finset.card_sdiff_of_subset hf.1
    have hj := dim_lt_card htn
    have hjp : 1 ≤ j := by dsimp [j]; omega
    have hjcard : t.card = dimension t + j := by dsimp [j]; omega
    have hjk : j + a = k + 1 := by omega
    have hjd : j ≤ dimension t := by omega
    have hsmall := ih (dimension t) (by omega) t j (vertices_subset hs hf.1) rfl hjcard hjp hjd
    have hsplit := missed_split hf.1
    have hmface := missed_face_mono hf
    have hout := missed_subset_bound hs (Finset.sdiff_subset (s := s) (t := t))
    rw [hdiff] at hout
    change missed s (s \ t) s ≤ a * (k - 1) at hout
    have hcross : missed s t (s \ t) ≤ missed s (s \ t) s := by
      rw [missed_symm s t (s \ t)]
      exact missed_right_mono hf.1
    by_cases ha1 : a = 1
    · have hzero := missed_pyramid hs hf ha1
      have hjeq : j = k := by omega
      rw [hjeq] at hsmall
      omega
    have hab : 2 ≤ a := by omega
    have hak : a ≤ k := by omega
    have akhir : 2 * j * (j - 1) + 2 * (a * (k - 1)) ≤ 2 * k * (k - 1) := by
      zify [show 1 ≤ j from hjp, hk] at *
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ (a : ℤ) - 2 by omega)
        (show (0 : ℤ) ≤ (k : ℤ) - (a : ℤ) by omega)]
    omega

end OMA

open OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2012_14380.main) := by
  intro h
  have hcounter := h.1 20 30 336 (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨s, hs, hd, hv, hE⟩ := hcounter
  have hB := missing_bound 20 s 10 hs hd hv (by decide) (by decide)
  have hsum := missed_add_darts s
  rw [hE, hv] at hsum
  norm_num at hB hsum
  omega

end
