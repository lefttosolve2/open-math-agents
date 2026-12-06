import OMAStatements.S_mo_420697

/-!
# Convex body with prescribed normals

Source: https://mathoverflow.net/questions/420697
Credit: @i-kacba

Compare the unit vector u with points approaching the origin along another ray.
The degree-zero extension is constant along that ray. Surjectivity then forces
g u = u, so the closed unit ball has the prescribed normals.
-/

open Metric NormedSpace Set Filter OMA.S_mo_420697
open scoped InnerProductSpace Topology

variable {n : ℕ}

private theorem radialExtension_pos_smul (g : SphereDiffeomorph n) (u : Sphere n)
    {t : ℝ} (ht : 0 < t) : radialExtension g (t • (u : E n)) = g u := by
  have hu : ‖(u : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hne : t • (u : E n) ≠ 0 := smul_ne_zero ht.ne' (ne_zero_of_mem_unit_sphere u)
  have he : (⟨normalize (t • (u : E n)),
      mem_sphere_zero_iff_norm.mpr (norm_normalize hne)⟩ : Sphere n) = u :=
    Subtype.ext ((normalize_smul_of_pos ht _).trans (normalize_eq_self_of_norm_eq_one hu))
  rw [radialExtension, dif_neg hne, he]

private theorem eq_self_of_monotone (g : SphereDiffeomorph n)
    (hg : MonotoneRadialExtension g) (u : Sphere n) : g u = u := by
  have hrad (v : Sphere n) : radialExtension g v = g v := by
    simpa using radialExtension_pos_smul g v zero_lt_one
  obtain ⟨w, hw⟩ := g.toEquiv.surjective u
  change g w = u at hw
  have hineq (s : ℝ) (hs : 0 < s) :
      ⟪(g w : E n) - (g u : E n), (u : E n) - s • (w : E n)⟫_ℝ ≤ 0 := by
    let x : E n := s • (w : E n)
    let d : E n := (u : E n) - x
    have hx : x ≠ 0 := smul_ne_zero hs.ne' (ne_zero_of_mem_unit_sphere w)
    by_cases hd : d = 0
    · change ⟪(g w : E n) - (g u : E n), d⟫_ℝ ≤ 0
      simp [hd]
    · have h₀ : (0 : ℝ) ∈ {t | x + t • d ≠ 0} := by simpa using hx
      have h₁eq : x + (1 : ℝ) • d = (u : E n) := by simp [d, add_sub_cancel]
      have h₁ : (1 : ℝ) ∈ {t | x + t • d ≠ 0} := by
        change x + (1 : ℝ) • d ≠ 0
        rw [h₁eq]
        exact ne_zero_of_mem_unit_sphere u
      have h := hg x hx d hd h₀ h₁ zero_le_one
      dsimp only at h
      rw [zero_smul, add_zero, h₁eq, hrad, radialExtension_pos_smul g w hs] at h
      change ⟪(g w : E n) - (g u : E n), d⟫_ℝ ≤ 0
      rw [inner_sub_left]
      exact sub_nonpos.mpr h
  have hc : Continuous (fun s : ℝ =>
      ⟪(g w : E n) - (g u : E n), (u : E n) - s • (w : E n)⟫_ℝ) := by fun_prop
  have hlim := le_of_tendsto (hc.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0))
    (eventually_mem_nhdsWithin.mono fun s hs => hineq s hs)
  simp only [zero_smul, sub_zero, inner_sub_left, hw] at hlim
  have hu : ‖(u : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hgu : ‖(g u : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp (g u).property
  apply (sphere_ext_iff (g u) u).mpr
  apply le_antisymm
  · simpa [hu, hgu] using (real_inner_le_norm (g u : E n) (u : E n))
  · rw [real_inner_self_eq_norm_sq, hu] at hlim
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_420697.main := by
  intro n g hg
  refine ⟨closedBall 0 1, isCompact_closedBall _ _, convex_closedBall _ _, ?_, ?_⟩
  · rw [interior_closedBall _ one_ne_zero]
    exact mem_ball_self zero_lt_one
  · intro v
    have hv : ‖(v : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
    refine ⟨v, ?_, ?_⟩
    · rw [frontier_closedBall _ one_ne_zero]
      ext q
      constructor
      · rintro ⟨hq, t, ht, rfl⟩
        rw [mem_sphere_zero_iff_norm, norm_smul_of_nonneg ht.le, hv, mul_one] at hq
        simp [hq]
      · intro hq
        rw [mem_singleton_iff] at hq
        subst q
        exact ⟨v.property, 1, zero_lt_one, (one_smul ℝ (v : E n)).symm⟩
    · ext u
      rw [mem_ofPred_eq, mem_singleton_iff, eq_self_of_monotone g hg v]
      constructor
      · intro h
        have hu : ‖(u : E n)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
        have hle := h (u : E n) (mem_closedBall_zero_iff.mpr hu.le)
        rw [inner_sub_right, real_inner_self_eq_norm_sq, hu] at hle
        apply (sphere_ext_iff u v).mpr
        apply le_antisymm
        · simpa [hu, hv] using (real_inner_le_norm (u : E n) (v : E n))
        · linarith
      · rintro rfl z hz
        rw [inner_sub_right, real_inner_self_eq_norm_sq, hv]
        have h := real_inner_le_norm (u : E n) z
        rw [hv, one_mul] at h
        have hz' := mem_closedBall_zero_iff.mp hz
        linarith
