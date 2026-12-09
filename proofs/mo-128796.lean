import OMAStatements.S_mo_128796

open OMA.S_mo_128796 Set Filter Topology

noncomputable def X128796 (t : ℝ) (j : ℤ) : ℝ :=
  if j = 0 then 1 / 4 else if 0 < j then (j : ℝ) * (1 - min 1 (max 0 (t * j - 1))) else (j : ℝ)

lemma X128796_cont (i : ℤ) : Continuous (fun t : ℝ => X128796 t i) := by
  unfold X128796
  split_ifs <;> fun_prop

lemma X128796_zero (i : ℤ) : X128796 0 i = if i = 0 then 1 / 4 else (i : ℝ) := by
  unfold X128796
  split_ifs <;> simp

lemma X128796_small (i : ℤ) : ∀ᶠ s in 𝓝 (0 : ℝ), X128796 s i = X128796 0 i := by
  by_cases h0 : i = 0
  · subst h0
    exact Eventually.of_forall (fun s => by simp [X128796])
  by_cases hp : 0 < i
  · have hi : (0 : ℝ) < i := by exact_mod_cast hp
    have hm : Iio (1 / (i : ℝ)) ∈ 𝓝 (0 : ℝ) := Iio_mem_nhds (by positivity)
    filter_upwards [hm] with s hs
    have hs' : s * i ≤ 1 := by
      have : s < 1 / (i : ℝ) := hs
      rw [lt_div_iff₀ hi] at this
      linarith
    have h1 : max 0 (s * (i : ℝ) - 1) = 0 := max_eq_left (by linarith)
    simp [X128796, h0, hp, h1]
  · exact Eventually.of_forall (fun s => by simp [X128796, h0, hp])

lemma X128796_tail {t : ℝ} (ht : 0 < t) (j : ℤ) (hj : 2 / t ≤ (j : ℝ)) : X128796 t j = 0 := by
  have h2 : 0 < 2 / t := by positivity
  have hjpos : 0 < (j : ℝ) := lt_of_lt_of_le h2 hj
  have hj0 : 0 < j := by exact_mod_cast hjpos
  have hj1 : j ≠ 0 := ne_of_gt hj0
  have h3 : 2 ≤ t * (j : ℝ) := by
    rw [div_le_iff₀ ht] at hj
    linarith
  have h4 : max 0 (t * (j : ℝ) - 1) = t * (j : ℝ) - 1 := max_eq_right (by linarith)
  have h5 : min 1 (t * (j : ℝ) - 1) = 1 := min_eq_left (by linarith)
  simp [X128796, hj1, hj0, h4, h5]

lemma X128796_ceil {t : ℝ} (ht : 0 < t) (j : ℤ) (hj : ⌈2 / t⌉ ≤ j) : X128796 t j = 0 := by
  apply X128796_tail ht
  have h1 : 2 / t ≤ (⌈2 / t⌉ : ℝ) := Int.le_ceil _
  have h2 : ((⌈2 / t⌉ : ℤ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  linarith

lemma not_def128796 {t : ℝ} (ht : 0 < t) (i : ℤ) : ¬ forceDefinedAt (X128796 t) i := by
  rintro ⟨hne, hsum⟩
  by_cases hi : X128796 t i = 0
  · have hj : X128796 t (max ⌈2 / t⌉ (i + 1)) = 0 := X128796_ceil ht _ (le_max_left _ _)
    have hij : max ⌈2 / t⌉ (i + 1) ≠ i := by
      have := le_max_right ⌈2 / t⌉ (i + 1)
      omega
    exact hne _ hij (by rw [hj, hi])
  · have hc : (0 : ℝ) < 1 / |X128796 t i| ^ 2 := by
      have : 0 < |X128796 t i| := abs_pos.mpr hi
      positivity
    have hev := hsum.tendsto_cofinite_zero.eventually (Iio_mem_nhds hc)
    rw [Filter.eventually_cofinite] at hev
    obtain ⟨B, hB⟩ := hev.bddAbove
    set j : ℤ := max (max ⌈2 / t⌉ (i + 1)) (B + 1) with hjdef
    have hj1 : ⌈2 / t⌉ ≤ j := le_trans (le_max_left _ _) (le_max_left _ _)
    have hj2 : i + 1 ≤ j := le_trans (le_max_right _ _) (le_max_left _ _)
    have hj3 : B + 1 ≤ j := le_max_right _ _
    have hji : j ≠ i := by omega
    have hmem : j ∈ {a : ℤ | ¬ (fun j : ℤ => if j = i then (0 : ℝ) else 1 / |X128796 t j - X128796 t i| ^ 2) a
        < 1 / |X128796 t i| ^ 2} := by
      simp only [mem_ofPred_eq, hji, if_false, X128796_ceil ht j hj1, zero_sub, abs_neg, lt_irrefl,
        not_false_eq_true]
    have := hB hmem
    omega

lemma coll128796 {t : ℝ} (ht : 0 < t) : collisionAt X128796 t :=
  ⟨⌈2 / t⌉, ⌈2 / t⌉ + 1, by omega,
    by rw [X128796_ceil ht _ le_rfl, X128796_ceil ht _ (by omega)]⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_128796.main) := by
  intro h
  have key := h (1 / 4) (by norm_num) (by norm_num) X128796
    (fun s i => s * forceAt (X128796 0) i)
    ⟨fun i => (X128796_cont i).continuousOn, ?_⟩ ⟨?_, ?_, ?_⟩
  · obtain ⟨T, hT, -, -, hc⟩ := key
    exact hc (T / 2) (by positivity) (by linarith) (coll128796 (by positivity))
  · intro t ht i hdef
    rcases ht.eq_or_lt with h0 | hpos
    · subst h0
      constructor
      · have hc : HasDerivWithinAt (fun _ : ℝ => X128796 0 i) 0 (Ici 0) 0 := hasDerivWithinAt_const _ _ _
        have := hc.congr_of_eventuallyEq ((X128796_small i).filter_mono nhdsWithin_le_nhds) rfl
        simpa using this
      · have := ((hasDerivAt_id (0 : ℝ)).mul_const (forceAt (X128796 0) i)).hasDerivWithinAt (s := Ici 0)
        simpa using this
    · exact absurd hdef (not_def128796 hpos i)
  · simp [X128796]
  · intro i hi
    rw [X128796_zero]
    simp [hi]
  · intro i
    simp
