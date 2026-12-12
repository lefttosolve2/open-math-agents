import OMAStatements.S_mo_256504
open Filter Topology Set Real OMA.S_mo_256504

private lemma axis {V : Type} (x y : V → ℝ)
    (det : ∀ v w, v ≠ w → 1 ≤ |x v * y w - x w * y v|) :
    Escape x y ↔ ∃ v, x v = 0 := by
  constructor
  · intro esc
    obtain ⟨T, cover⟩ := eventually_atTop.1 (esc (1/2) (by norm_num))
    obtain ⟨v, hv⟩ := cover T le_rfl
    let U := Short x y (1/2)
    have op (w : V) : IsOpen (U w) :=
      (isOpen_lt (by fun_prop : Continuous (fun t => exp t * |x w|)) continuous_const).inter
        (isOpen_lt (by fun_prop : Continuous (fun t => exp (-t) * |y w|)) continuous_const)
    have bound (t : ℝ) (a b : V) (ha : t ∈ U a) (hb : t ∈ U b) :
        |x a * y b| < 1 / 2 * (1/2) := by
      have h := mul_lt_mul_of_nonneg_of_pos ha.1 hb.2.le
        (mul_nonneg (exp_pos _).le (abs_nonneg _)) (by norm_num)
      rw [mul_mul_mul_comm, ← exp_add, add_neg_cancel, exp_zero, one_mul, ← abs_mul] at h
      exact h
    let W := ⋃ w : {u : V // v ≠ u}, U w.val
    have sep : Disjoint (U v) W := by
      rw [Set.disjoint_left]
      intro t ht hw
      obtain ⟨w, hw⟩ := mem_iUnion.mp hw
      have d := det v w.val w.property
      have a := bound t _ _ ht hw
      have b := bound t _ _ hw ht
      linarith [abs_sub (x v * y w.val) (x w.val * y v)]
    have sub : Ici T ⊆ U v ∪ W := by
      intro t ht
      obtain ⟨w,hw⟩ := cover t ht
      by_cases h : v = w
      · subst w
        exact Or.inl hw
      · exact Or.inr (mem_iUnion.mpr ⟨⟨w,h⟩,hw⟩)
    have all := isPreconnected_Ici.subset_left_of_subset_union (op v)
      (isOpen_iUnion fun w : {u : V // v ≠ u} => op w.val) sep sub ⟨T,mem_Ici.mpr le_rfl,hv⟩
    refine ⟨v, ?_⟩
    by_contra ne
    obtain ⟨t, hT, big⟩ := ((eventually_ge_atTop T).and
      (tendsto_exp_atTop.eventually (eventually_ge_atTop (1/2 / |x v|)))).exists
    exact (all (mem_Ici.mpr hT)).1.not_ge ((div_le_iff₀ (abs_pos.mpr ne)).mp big)
  · rintro ⟨v, hv⟩ ε hε
    have h : Tendsto (fun t : ℝ => exp (-t) * |y v|) atTop (𝓝 0) := by
      simpa using tendsto_exp_neg_atTop_nhds_zero.mul_const |y v|
    filter_upwards [h.eventually (gt_mem_nhds hε)] with t ht
    exact ⟨v, by simpa [hv] using hε, ht⟩

theorem OMA.solution : type_of% @OMA.S_mo_256504.main := by
  intro V L _ _ _ x y f det cont emb pos neg
  have swap (v w : V) (ne : v ≠ w) : 1 ≤ |y v * x w - y w * x v| := by
    rw [mul_comm (y v), mul_comm (y w)]
    exact det w v ne.symm
  rw [← axis x y det, ← axis y x swap, ← pos, ← neg, and_comm, ← tendsto_sup,
    ← cocompact_eq_atBot_atTop]
  constructor
  · intro hc
    exact (show IsClosedEmbedding f from ⟨emb hc, hc⟩).tendsto_cocompact
  · intro h
    exact (isProperMap_iff_tendsto_cocompact.mpr ⟨cont,h⟩).isClosed_range
