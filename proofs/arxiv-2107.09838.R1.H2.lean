import OMAReductions.R_arxiv_2107_09838_R1

-- Credit: @manolosake
-- Related grid sampling plan by @BeiningWu, note #1388279.
-- Uses: #1388279

open Set MeasureTheory Filter Topology OMA.S_arxiv_2107_09838

/-- Any linear extension gives a uniformly distributed monotone rank of a bit block. -/
private lemma bitRank (m : ℕ) :
    ∃ e : (Fin m → Bool) ≃ Fin (2^m), Monotone e := by
  classical
  let A := Fin m → Bool
  let E : A ≃ LinearExtension A := Equiv.refl A
  let : Fintype (LinearExtension A) := Fintype.ofEquiv A E
  have hcard : Fintype.card (LinearExtension A) = 2^m := by
    rw [← Fintype.card_congr E]
    simp [A]
  let e := (Fintype.orderIsoFinOfCardEq (LinearExtension A) hcard).symm
  refine ⟨E.trans e.toEquiv, ?_⟩
  intro x y h
  exact e.monotone ((toLinearExtension (α := A)).monotone h)

private lemma reindexBits (k m : ℕ) :
    ∃ e : (Fin (k*m) → Bool) ≃ (Fin k → Fin (2^m)), Monotone e := by
  obtain ⟨r,hr⟩ := bitRank m
  let e : (Fin (k*m) → Bool) ≃ (Fin k → Fin (2^m)) :=
    ((Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.curry (Fin k) (Fin m) Bool)).trans (Equiv.piCongrRight fun _ => r)
  refine ⟨e, ?_⟩
  intro b c h i
  exact hr (fun j => h (finProdFinEquiv (i,j)))

private noncomputable def grid {k N : ℕ} (i : Fin k → Fin N) (j : Fin k) : ℝ :=
  ((i j : ℝ) + 1) / ((N:ℝ)+1)

private lemma gridMem {k N : ℕ} (i : Fin k → Fin N) : grid i ∈ Icc 0 1 := by
  constructor
  · intro j
    change 0 ≤ ((i j : ℝ)+1)/((N:ℝ)+1)
    positivity
  · intro j
    change ((i j : ℝ)+1)/((N:ℝ)+1) ≤ 1
    apply (div_le_one (by positivity : 0 < (N:ℝ)+1)).mpr
    have : (i j : ℝ) < N := by exact_mod_cast (i j).isLt
    linarith

private noncomputable def box {k N : ℕ} (r : ℕ) (i : Fin k → Fin N) : Set (Fin k → ℝ) :=
  Set.univ.pi (fun j => Ioc (((i j : ℝ)+r)/((N:ℝ)+1)) (((i j : ℝ)+r+1)/((N:ℝ)+1)))

private lemma boxesDisjoint {k N : ℕ} (r : ℕ) :
    Pairwise (fun i j : Fin k → Fin N => Disjoint (box r i) (box r j)) := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro x hi hj
  apply hij
  funext a
  have hx := hi a (mem_univ a)
  have hy := hj a (mem_univ a)
  have hpos : 0 < (N : ℝ) + 1 := by positivity
  have ha := (div_lt_div_iff_of_pos_right hpos).mp (hx.1.trans_le hy.2)
  have hb := (div_lt_div_iff_of_pos_right hpos).mp (hy.1.trans_le hx.2)
  have hu : (i a).val < (j a).val + 1 := by
    exact_mod_cast (show (i a : ℝ) < (j a : ℝ) + 1 by linarith)
  have hv : (j a).val < (i a).val + 1 := by
    exact_mod_cast (show (j a : ℝ) < (i a : ℝ) + 1 by linarith)
  exact Fin.ext (by omega)

private lemma boxSub {k N r : ℕ} (hr : r ≤ 1) (i : Fin k → Fin N) :
    box r i ⊆ Icc 0 1 := by
  intro x hx
  constructor
  · intro j
    exact le_trans (by change 0 ≤ ((i j : ℝ) + r) / ((N:ℝ)+1); positivity)
      (hx j (mem_univ j)).1.le
  · intro j
    apply le_trans (hx j (mem_univ j)).2
    change ((i j : ℝ) + r + 1) / ((N:ℝ)+1) ≤ 1
    apply (div_le_one (by positivity : 0 < (N:ℝ)+1)).mpr
    have : (i j).val + r + 1 ≤ N + 1 := by omega
    exact_mod_cast this

private lemma boxVolume {k N : ℕ} (r : ℕ) (i : Fin k → Fin N) :
    volume.real (box r i) = 1 / ((N:ℝ)+1)^k := by
  unfold box
  rw [measureReal_def, Real.volume_pi_Ioc_toReal
    (a := fun j => ((i j : ℝ)+r)/((N:ℝ)+1))
    (b := fun j => ((i j : ℝ)+r+1)/((N:ℝ)+1))]
  · simp_rw [← sub_div, add_sub_cancel_left]
    simp
  · intro j
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

/-- Each corner value contributes at most the integral over its own box.
    The boxes need only be disjoint and contained in the cube. -/
private lemma boxBound {k N r : ℕ} (hr : r ≤ 1)
    (h : (Fin k → ℝ) → ℝ) (v : (Fin k → Fin N) → ℝ)
    (hint : IntegrableOn h (Icc 0 1)) (hn : ∀ x ∈ Icc 0 1, 0 ≤ h x)
    (hv : ∀ i, ∀ x ∈ box r i, v i ≤ h x) :
    (∑ i, v i) / ((N:ℝ)+1)^k ≤ expect h := by
  classical
  have hm (i : Fin k → Fin N) : MeasurableSet (box r i) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ioc
  have hi (i : Fin k → Fin N) : IntegrableOn h (box r i) := hint.mono_set (boxSub hr i)
  have hs : (⋃ i : Fin k → Fin N, box r i) ⊆ Icc 0 1 := iUnion_subset (boxSub hr)
  have hn' : 0 ≤ᵐ[volume.restrict (Icc (0 : Fin k → ℝ) 1)] h :=
    ae_restrict_of_forall_mem measurableSet_Icc hn
  refine le_trans ?_ (setIntegral_mono_set (s := ⋃ i : Fin k → Fin N, box r i) hint hn' (Filter.Eventually.of_forall
    (fun _ hx => hs hx)))
  rw [integral_iUnion_fintype hm (boxesDisjoint r) hi, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have hconst : IntegrableOn (fun _ => v i) (box r i) volume :=
    (integrableOn_const (C := v i) (μ := volume)
      (s := Icc (0 : Fin k → ℝ) 1) isCompact_Icc.measure_lt_top.ne).mono_set (boxSub hr i)
  have he := setIntegral_mono_on hconst (hi i) (hm i) (hv i)
  rw [setIntegral_const, boxVolume, smul_eq_mul, one_div, inv_mul_eq_div] at he
  exact he

private lemma gridBounds {k : ℕ} (N : ℕ) (h : (Fin k → ℝ) → ℝ)
    (hm : Measurable h) (hn : ∀ x ∈ Icc 0 1, 0 ≤ h x) (ha : AntitoneOn h (Icc 0 1)) :
    expect h + (((N:ℝ)/((N:ℝ)+1))^k - 1) * h 0 ≤
        (∑ i : Fin k → Fin N, h (grid i)) / ((N:ℝ)+1)^k ∧
    (∑ i : Fin k → Fin N, h (grid i)) / ((N:ℝ)+1)^k ≤ expect h := by
  have hz : (0 : Fin k → ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hb (x) (hx : x ∈ Icc (0 : Fin k → ℝ) 1) : h x ≤ h 0 := ha hz hx hx.1
  have hc : IntegrableOn (fun _ => h 0) (Icc (0 : Fin k → ℝ) 1) volume :=
    integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hi : IntegrableOn h (Icc 0 1) volume := by
    apply Integrable.mono' hc hm.aestronglyMeasurable
    refine ae_restrict_of_forall_mem measurableSet_Icc ?_
    intro x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hn x hx)]
    exact hb x hx
  constructor
  · have hdiff : IntegrableOn (fun x => h 0 - h x) (Icc (0 : Fin k → ℝ) 1) volume :=
      hc.sub hi
    have l := boxBound (r := 1) le_rfl (fun x => h 0 - h x)
      (fun i : Fin k → Fin N => h 0 - h (grid i)) hdiff
      (fun x hx => sub_nonneg.mpr (hb x hx)) (by
        intro i x hx
        apply sub_le_sub_left
        apply ha (gridMem i) (boxSub le_rfl i hx)
        intro j
        simpa only [grid, Nat.cast_one] using (hx j (mem_univ j)).1.le)
    have hcub : volume.real (Icc (0 : Fin k → ℝ) 1) = 1 := by
      rw [measureReal_def, Real.volume_Icc_pi_toReal (show (0 : Fin k → ℝ) ≤ 1 from zero_le_one)]
      simp
    unfold expect at l ⊢
    rw [integral_sub hc hi, setIntegral_const, hcub, one_smul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at l
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at l
    rw [div_pow]
    rw [sub_div, mul_div_right_comm] at l
    linarith
  · apply boxBound (r := 0) (by decide) h (fun i : Fin k → Fin N => h (grid i)) hi hn
    intro i x hx
    apply ha (boxSub (by decide : 0 ≤ 1) i hx) (gridMem i)
    intro j
    simpa only [grid, Nat.cast_zero, add_zero] using (hx j (mem_univ j)).2

private lemma gridLimit {k : ℕ} (h : (Fin k → ℝ) → ℝ)
    (hm : Measurable h) (hn : ∀ x ∈ Icc 0 1, 0 ≤ h x) (ha : AntitoneOn h (Icc 0 1)) :
    Tendsto (fun N : ℕ => (∑ i : Fin k → Fin N, h (grid i)) / (N:ℝ)^k)
      atTop (𝓝 (expect h)) := by
  have hr : Tendsto (fun N : ℕ => (N:ℝ)/((N:ℝ)+1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hh := h1.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [sub_zero] at hh
    refine hh.congr' (Eventually.of_forall fun n => ?_)
    change 1 - 1 / ((n:ℝ)+1) = (n:ℝ)/((n:ℝ)+1)
    field_simp
    ring
  have hw : Tendsto (fun N : ℕ => ((N:ℝ)/((N:ℝ)+1))^k) atTop (𝓝 1) := by
    simpa only [one_pow] using hr.pow k
  have hl : Tendsto (fun N : ℕ => expect h + (((N:ℝ)/((N:ℝ)+1))^k - 1) * h 0)
      atTop (𝓝 (expect h)) := by
    simpa using (tendsto_const_nhds (x := expect h)).add ((hw.sub_const 1).mul_const (h 0))
  have ht : Tendsto (fun N : ℕ => (∑ i : Fin k → Fin N, h (grid i)) / ((N:ℝ)+1)^k)
      atTop (𝓝 (expect h)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun N => (gridBounds N h hm hn ha).1) (fun N => (gridBounds N h hm hn ha).2)
  have hq := ht.div hw (by norm_num)
  rw [div_one] at hq
  refine hq.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  change (∑ i : Fin k → Fin N, h (grid i)) / ((N:ℝ)+1)^k / ((N:ℝ)/((N:ℝ)+1))^k =
    (∑ i : Fin k → Fin N, h (grid i)) / (N:ℝ)^k
  rw [div_pow]
  field_simp

theorem OMA.solution : OMA.R_arxiv_2107_09838_R1.H2 := by
  intro k
  choose e he using fun m => reindexBits k m
  refine ⟨fun m => k*m, fun m b => grid (e m b), ?_, fun m b => gridMem _, ?_⟩
  · intro m b c h j
    have hj : (e m b j).val ≤ (e m c j).val := he m h j
    unfold grid
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact add_le_add (Nat.cast_le.mpr hj) le_rfl
  · intro h hm hn ha
    have ht := (gridLimit h hm hn ha).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2 : ℕ)))
    refine ht.congr' (Eventually.of_forall fun m => ?_)
    change (∑ i : Fin k → Fin (2^m), h (grid i)) / (↑(2^m : ℕ) : ℝ)^k =
      (∑ b, h (grid (e m b))) / (2 : ℝ)^(k*m)
    rw [Fintype.sum_equiv (e m) (fun b => h (grid (e m b))) (fun i => h (grid i))
      (fun _ => rfl), Nat.cast_pow, Nat.cast_ofNat, ← pow_mul, Nat.mul_comm m k]
