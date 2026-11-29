import OMAStatements.S_mo_172991

/-!
Disproof of MathOverflow 172991: the continuous function `z ↦ max 0 (1 - ‖z‖)`
takes integer values at every integer (`1` at `0`, `0` on `ℤ \ {0}`), yet does not
lie in the compact-open closure of complex polynomials by the maximum modulus
principle on the unit disk.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_172991.main) := by
  intro hmain
  let f₀ : C(ℂ, ℂ) :=
    ⟨fun z : ℂ => ((max (0 : ℝ) (1 - ‖z‖) : ℝ) : ℂ), by fun_prop⟩
  have hf₀ : f₀ ∈ OMA.S_mo_172991.intOnInts := by
    intro n
    by_cases hn : n = 0
    · subst hn
      refine ⟨1, ?_⟩
      simp [f₀]
    · refine ⟨0, ?_⟩
      have h1 : (1 : ℝ) ≤ ‖(n : ℂ)‖ := by
        rw [Complex.norm_intCast]
        exact_mod_cast Int.one_le_abs hn
      have hmax : max (0 : ℝ) (1 - ‖(n : ℂ)‖) = 0 := max_eq_left (sub_nonpos.mpr h1)
      change ((max (0 : ℝ) (1 - ‖(n : ℂ)‖) : ℝ) : ℂ) = ((0 : ℤ) : ℂ)
      rw [hmax]
      simp
  have hcl : f₀ ∈ closure OMA.S_mo_172991.intValuedPolyFns := by
    rw [hmain]
    exact hf₀
  have h1 : ∀ᶠ g : C(ℂ, ℂ) in nhds f₀,
      Set.MapsTo g {(0 : ℂ)} (Metric.ball (1 : ℂ) (1 / 3)) :=
    ContinuousMap.eventually_mapsTo isCompact_singleton Metric.isOpen_ball (by
      intro z hz
      rw [Set.mem_singleton_iff.mp hz]
      simp [f₀])
  have h2 : ∀ᶠ g : C(ℂ, ℂ) in nhds f₀,
      Set.MapsTo g (Metric.sphere (0 : ℂ) 1) (Metric.ball (0 : ℂ) (1 / 3)) :=
    ContinuousMap.eventually_mapsTo (isCompact_sphere (0 : ℂ) 1) Metric.isOpen_ball (by
      intro z hz
      have hnz : ‖z‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hz
      have hfz : f₀ z = 0 := by simp [f₀, hnz]
      simp [hfz])
  obtain ⟨g, ⟨hg1, hg2⟩, p, _, hp⟩ := (mem_closure_iff_nhds.mp hcl) _ (h1.and h2)
  have hbd : ∀ z ∈ frontier (Metric.ball (0 : ℂ) 1), ‖p.eval z‖ ≤ (1 / 3 : ℝ) := by
    intro z hz
    have hzs : z ∈ Metric.sphere (0 : ℂ) 1 := Metric.frontier_ball_subset_sphere hz
    have hgz : g z ∈ Metric.ball (0 : ℂ) (1 / 3) := hg2 hzs
    rw [hp z, Metric.mem_ball, dist_zero_right] at hgz
    exact hgz.le
  have h0_le : ‖p.eval 0‖ ≤ (1 / 3 : ℝ) :=
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      p.differentiable.diffContOnCl hbd (subset_closure (Metric.mem_ball_self zero_lt_one))
  have hg0 : g 0 ∈ Metric.ball (1 : ℂ) (1 / 3) := hg1 (Set.mem_singleton (0 : ℂ))
  rw [hp 0, Metric.mem_ball, dist_eq_norm] at hg0
  have htri : (1 : ℝ) ≤ ‖p.eval 0 - 1‖ + ‖p.eval 0‖ := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by simp
      _ = ‖(1 - p.eval 0) + p.eval 0‖ := by ring_nf
      _ ≤ ‖1 - p.eval 0‖ + ‖p.eval 0‖ := norm_add_le _ _
      _ = ‖p.eval 0 - 1‖ + ‖p.eval 0‖ := by rw [norm_sub_rev]
  linarith
