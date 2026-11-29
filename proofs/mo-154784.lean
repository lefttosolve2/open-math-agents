import OMAStatements.S_mo_154784

theorem OMA.solution : type_of% @OMA.S_mo_154784.main := by
  intro L ι _ ℏ hℏ Λ hΛopen hΛcover S hS m hBS
  have hc : (0 : ℝ) < Real.pi * ℏ / 2 := by positivity
  -- on an overlap the phase difference lies in the discrete set (π ℏ / 2) ℤ
  have hdisc : ∀ α β t x, x ∈ Λ α → x ∈ Λ β →
      ∃ n : ℤ, S α t x - S β t x = Real.pi * ℏ / 2 * (n : ℝ) := by
    intro α β t x hα hβ
    obtain ⟨k, hk⟩ := hBS α β t x hα hβ
    refine ⟨m α β t x + 4 * k, ?_⟩
    rw [hk]
    push_cast
    ring
  -- hence, being continuous in time, it is locally constant in time
  have hconst : ∀ α β x, x ∈ Λ α → x ∈ Λ β → ∀ t,
      (fun s => S α s x - S β s x) =ᶠ[nhds t] (fun _ => S α t x - S β t x) := by
    intro α β x hα hβ t
    have hcont : ContinuousAt (fun s => S α s x - S β s x) t :=
      ((hS α x hα t).sub (hS β x hβ t)).continuousAt
    filter_upwards [hcont.eventually (Metric.ball_mem_nhds _ hc)] with s hs
    obtain ⟨n, hn⟩ := hdisc α β s x hα hβ
    obtain ⟨n0, hn0⟩ := hdisc α β t x hα hβ
    rw [Real.dist_eq, hn, hn0] at hs
    have hab := abs_lt.mp hs
    have h1 : Real.pi * ℏ / 2 * ((n : ℝ) - n0) < Real.pi * ℏ / 2 * 1 := by
      rw [mul_sub]; linarith [hab.2]
    have h2 : Real.pi * ℏ / 2 * (-1) < Real.pi * ℏ / 2 * ((n : ℝ) - n0) := by
      rw [mul_sub]; linarith [hab.1]
    have h1' : (n : ℝ) - n0 < 1 := lt_of_mul_lt_mul_left h1 hc.le
    have h2' : (-1 : ℝ) < (n : ℝ) - n0 := lt_of_mul_lt_mul_left h2 hc.le
    have h1'' : n - n0 < 1 := by exact_mod_cast h1'
    have h2'' : -1 < n - n0 := by exact_mod_cast h2'
    have hnn : n = n0 := by omega
    show S α s x - S β s x = S α t x - S β t x
    rw [hn, hn0, hnn]
  -- so the time derivatives of the local phases agree on overlaps
  have key : ∀ α β x, x ∈ Λ α → x ∈ Λ β → ∀ t,
      deriv (fun s => S α s x) t = deriv (fun s => S β s x) t := by
    intro α β x hα hβ t
    have h1 : HasDerivAt (fun s => S α s x - S β s x) 0 t :=
      (hasDerivAt_const t (S α t x - S β t x)).congr_of_eventuallyEq
        (hconst α β x hα hβ t)
    have h2 : HasDerivAt (fun s => S α s x - S β s x)
        (deriv (fun s => S α s x) t - deriv (fun s => S β s x) t) t :=
      (hS α x hα t).hasDerivAt.sub (hS β x hβ t).hasDerivAt
    have h3 := h2.unique h1
    linarith
  have hmem : ∀ x : L, ∃ α, x ∈ Λ α := fun x =>
    Set.mem_iUnion.mp (hΛcover ▸ Set.mem_univ x)
  obtain ⟨idx, hidx⟩ : ∃ idx : L → ι, ∀ x, x ∈ Λ (idx x) :=
    ⟨fun x => (hmem x).choose, fun x => (hmem x).choose_spec⟩
  refine ⟨fun t x => deriv (fun s => S (idx x) s x) t, ?_, ?_⟩
  · intro α t x hα
    show HasDerivAt (fun s => S α s x) (deriv (fun s => S (idx x) s x) t) t
    rw [key (idx x) α x (hidx x) hα t]
    exact (hS α x hα t).hasDerivAt
  · intro hcontD
    rw [continuous_iff_continuousAt]
    rintro ⟨t, x⟩
    obtain ⟨α, hα⟩ := hmem x
    have hopen : IsOpen (Set.univ ×ˢ Λ α : Set (ℝ × L)) := isOpen_univ.prod (hΛopen α)
    have hnhds : Set.univ ×ˢ Λ α ∈ nhds ((t, x) : ℝ × L) :=
      hopen.mem_nhds ⟨Set.mem_univ t, hα⟩
    have hca : ContinuousAt (fun p : ℝ × L => deriv (fun s => S α s p.2) p.1) (t, x) :=
      (hcontD α).continuousAt hnhds
    refine hca.congr ?_
    filter_upwards [hnhds] with p hp
    show deriv (fun s => S α s p.2) p.1 = deriv (fun s => S (idx p.2) s p.2) p.1
    exact (key (idx p.2) α p.2 (hidx p.2) hp.2 p.1).symm
