import OMAStatements.S_arxiv_2502_16673

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_16673.main := by
  intro ψ γ hcont hlim hmono ζ
  let a := γ (ζ - 1)
  let b := γ (ζ + 1)
  have hab : a ≤ b := hmono (by linarith : ζ - 1 ≤ ζ + 1)
  let u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hu_ne (n : ℕ) : u n ≠ 0 := by
    dsimp [u]
    positivity
  -- The reciprocal sequence tends to zero within the punctured line,
  -- adapted from `log_integral_tendsto` in oeis-a321859.lean.
  have hu : Tendsto u atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n => by simpa using hu_ne n⟩
  -- The endpoint limits bracket the target on a common tail.
  have hlo : ∀ᶠ n in atTop, ψ a (u n) < ζ :=
    ((hlim (ζ - 1)).comp hu).eventually_lt_const (by linarith)
  have hhi : ∀ᶠ n in atTop, ζ < ψ b (u n) :=
    ((hlim (ζ + 1)).comp hu).eventually_const_lt (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlo.and hhi)
  let ηs : ℕ → ℝ := fun n => u (n + N)
  have hη_ne (n : ℕ) : ηs n ≠ 0 := hu_ne (n + N)
  have hη : Tendsto ηs atTop (𝓝 0) :=
    (hu.mono_right nhdsWithin_le_nhds).comp (tendsto_add_atTop_nat N)
  have hroot (n : ℕ) : ∃ x ∈ Set.Icc a b, ψ x (ηs n) = ζ := by
    have hc : Continuous (fun x : ℝ => ψ x (ηs n)) :=
      hcont.comp_continuous
        (show Continuous (fun x : ℝ => (x, ηs n)) from continuous_id.prodMk continuous_const)
        (fun x => ⟨Set.mem_univ x, hη_ne n⟩)
    have hn := hN (n + N) (Nat.le_add_left N n)
    exact intermediate_value_Icc hab hc.continuousOn ⟨hn.1.le, hn.2.le⟩
  choose γs hγs hψ using hroot
  refine ⟨γs, ηs, ⟨max |a| |b|, ?_⟩, hη_ne, hη, hψ⟩
  intro n
  exact abs_le.mpr
    ⟨((abs_le.mp (le_max_left |a| |b|)).1).trans (hγs n).1,
      (hγs n).2.trans (abs_le.mp (le_max_right |a| |b|)).2⟩
