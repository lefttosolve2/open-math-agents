import OMAStatements.S_mo_393569

namespace OMA.Mo393569

open scoped RealInnerProductSpace

abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def pt (x y : ℝ) : E2 := WithLp.toLp 2 ![x, y]

@[simp] lemma pt_zero (x y : ℝ) : pt x y 0 = x := rfl
@[simp] lemma pt_one (x y : ℝ) : pt x y 1 = y := rfl

lemma e2_ext {u v : E2} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma norm_sq_e2 (u : E2) : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma inner_e2 (u v : E2) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

lemma mem_sphere_iff_sq (u : E2) : u ∈ Metric.sphere (0 : E2) 1 ↔ (u 0) ^ 2 + (u 1) ^ 2 = 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  constructor
  · intro h
    have := norm_sq_e2 u
    rw [h] at this
    linarith
  · intro h
    have hsq : ‖u‖ ^ 2 = 1 := by rw [norm_sq_e2, h]
    nlinarith [norm_nonneg u]

lemma mem_ball_iff_sq (u : E2) : u ∈ Metric.ball (0 : E2) 1 ↔ (u 0) ^ 2 + (u 1) ^ 2 < 1 := by
  rw [Metric.mem_ball, dist_zero_right]
  constructor
  · intro h
    have := norm_sq_e2 u
    nlinarith [norm_nonneg u]
  · intro h
    have hsq : ‖u‖ ^ 2 < 1 := by rw [norm_sq_e2]; exact h
    nlinarith [norm_nonneg u]

lemma mem_closedBall_iff_sq (u : E2) :
    u ∈ Metric.closedBall (0 : E2) 1 ↔ (u 0) ^ 2 + (u 1) ^ 2 ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  constructor
  · intro h
    have := norm_sq_e2 u
    nlinarith [norm_nonneg u]
  · intro h
    have hsq : ‖u‖ ^ 2 ≤ 1 := by rw [norm_sq_e2]; exact h
    nlinarith [norm_nonneg u]

lemma mem_line_iff (u v o : E2) : o ∈ line[ℝ, u, v] ↔ ∃ t : ℝ, o = (1 - t) • u + t • v := by
  constructor
  · intro ho
    let S : AffineSubspace ℝ E2 := AffineSubspace.mk' u (Submodule.span ℝ {v - u})
    have hle : line[ℝ, u, v] ≤ S := by
      rw [affineSpan_le]
      rintro x (hx | hx)
      · subst hx
        exact AffineSubspace.self_mem_mk' x _
      · subst hx
        change x ∈ AffineSubspace.mk' u (Submodule.span ℝ {x - u})
        rw [AffineSubspace.mem_mk', vsub_eq_sub]
        exact Submodule.subset_span (Set.mem_singleton (x - u))
    have hoS : o ∈ S := hle ho
    rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton] at hoS
    rcases hoS with ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have : o = u + t • (v - u) := by rw [ht]; abel
    rw [this]; module
  · rintro ⟨t, rfl⟩
    have hlm := AffineMap.lineMap_mem_affineSpan_pair t u v
    simpa [AffineMap.lineMap_apply_module] using hlm

lemma affineEquiv_map_comb (f : E2 ≃ᵃ[ℝ] E2) (u v : E2) (t : ℝ) :
    f ((1 - t) • u + t • v) = (1 - t) • f u + t • f v := by
  have h1 : (1 - t) • u + t • v = (t • (v - u)) +ᵥ u := by rw [vadd_eq_add]; module
  have h2 : f.linear (v - u) = f v - f u := by
    have : v = (v - u) +ᵥ u := by rw [vadd_eq_add]; abel
    conv_rhs => rw [this, AffineEquiv.map_vadd, vadd_eq_add]
    abel
  rw [h1, AffineEquiv.map_vadd, vadd_eq_add, map_smul, h2]
  module

lemma mem_line_map_iff (f : E2 ≃ᵃ[ℝ] E2) (u v o : E2) :
    f o ∈ line[ℝ, f u, f v] ↔ o ∈ line[ℝ, u, v] := by
  rw [mem_line_iff, mem_line_iff]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, f.injective ?_⟩
    rw [ht, affineEquiv_map_comb]
  · rintro ⟨t, rfl⟩
    exact ⟨t, affineEquiv_map_comb f u v t⟩

/-! ### Section 2: Strict containment of the inner ellipse inside the unit ball -/

lemma convexHull_range_subset_closedBall {A : ZMod 8 → E2}
    (hA : ∀ i, A i ∈ Metric.sphere (0 : E2) 1) :
    convexHull ℝ (Set.range A) ⊆ Metric.closedBall (0 : E2) 1 := by
  apply convexHull_min _ (convex_closedBall (0 : E2) 1)
  rintro _ ⟨i, rfl⟩
  exact Metric.sphere_subset_closedBall (hA i)

lemma mem_range_of_mem_convexHull_of_sphere {A : ZMod 8 → E2}
    (hA : ∀ i, A i ∈ Metric.sphere (0 : E2) 1) {q : E2}
    (hq : q ∈ convexHull ℝ (Set.range A)) (hq1 : ‖q‖ = 1) :
    ∃ i, A i = q := by
  rw [convexHull_range_eq_exists_affineCombination] at hq
  rcases hq with ⟨s, w, hw0, hw1, rfl⟩
  set q' := s.affineCombination ℝ A w
  have hsum_eq : ∑ i ∈ s, w i • A i = q' := by
    simp [q', Finset.affineCombination_eq_linear_combination _ _ _ hw1]
  have hzero : ∑ i ∈ s, w i * ‖A i - q'‖ ^ 2 = 0 := by
    have h1 : ∀ i ∈ s, w i * ‖A i - q'‖ ^ 2 =
        w i * (1 - 2 * ⟪A i, q'⟫ + 1) := by
      intro i _
      have hAi : ‖A i‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hA i
      rw [norm_sub_sq_real, hAi, hq1]
      ring
    rw [Finset.sum_congr rfl h1]
    have h2 : ∑ i ∈ s, w i * (1 - 2 * ⟪A i, q'⟫ + 1) =
        2 * (∑ i ∈ s, w i) - 2 * ⟪∑ i ∈ s, w i • A i, q'⟫ := by
      rw [sum_inner]
      simp only [real_inner_smul_left]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [h2, hw1, hsum_eq, real_inner_self_eq_norm_sq, hq1]
    ring
  have hex : ∃ i ∈ s, w i ≠ 0 := by
    by_contra hall
    push Not at hall
    have : ∑ i ∈ s, w i = 0 := Finset.sum_eq_zero hall
    linarith
  rcases hex with ⟨i, his, hwi⟩
  have hterm : w i * ‖A i - q'‖ ^ 2 = 0 := by
    have hnn : ∀ j ∈ s, 0 ≤ w j * ‖A j - q'‖ ^ 2 := fun j hj =>
      mul_nonneg (hw0 j hj) (sq_nonneg _)
    exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hzero i his
  have hnorm0 : ‖A i - q'‖ = 0 := by
    rcases mul_eq_zero.mp hterm with h | h
    · exact absurd h hwi
    · exact sq_eq_zero_iff.mp h
  exact ⟨i, sub_eq_zero.mp (norm_eq_zero.mp hnorm0)⟩

lemma hasDerivAt_trig_sq (q0 e10 e20 : ℝ) :
    HasDerivAt (fun t : ℝ => (q0 + (Real.cos t - 1) * e10 + Real.sin t * e20) ^ 2)
      (2 * q0 * e20) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => Real.cos t - 1) (-Real.sin 0) 0 :=
    (Real.hasDerivAt_cos 0).sub_const 1
  have h2 : HasDerivAt (fun t : ℝ => (Real.cos t - 1) * e10) (-Real.sin 0 * e10) 0 :=
    h1.mul_const e10
  have h3 : HasDerivAt (fun t : ℝ => q0 + (Real.cos t - 1) * e10) (0 + -Real.sin 0 * e10) 0 :=
    (hasDerivAt_const (0 : ℝ) q0).add h2
  have h4 : HasDerivAt (fun t : ℝ => Real.sin t * e20) (Real.cos 0 * e20) 0 :=
    (Real.hasDerivAt_sin 0).mul_const e20
  have h5 : HasDerivAt (fun t : ℝ => q0 + (Real.cos t - 1) * e10 + Real.sin t * e20)
      (0 + -Real.sin 0 * e10 + Real.cos 0 * e20) 0 := h3.add h4
  have h6 : HasDerivAt (fun t : ℝ => (q0 + (Real.cos t - 1) * e10 + Real.sin t * e20) ^ 2)
      (2 * (q0 + (Real.cos 0 - 1) * e10 + Real.sin 0 * e20) ^ (2 - 1) *
        (0 + -Real.sin 0 * e10 + Real.cos 0 * e20)) 0 := h5.pow 2
  have heq : 2 * (q0 + (Real.cos 0 - 1) * e10 + Real.sin 0 * e20) ^ (2 - 1) *
      (0 + -Real.sin 0 * e10 + Real.cos 0 * e20) = 2 * q0 * e20 := by simp
  rwa [heq] at h6

lemma inner_ellipse_subset_ball {g : E2 ≃ᵃ[ℝ] E2} {A : ZMod 8 → E2}
    (hA_inj : A.Injective)
    (hA_sph : ∀ i, A i ∈ Metric.sphere (0 : E2) 1)
    (hg_sub : g '' Metric.sphere (0 : E2) 1 ⊆ convexHull ℝ (Set.range A))
    (htan : ∀ i, ∃! p, p ∈ line[ℝ, A i, A (i + 1)] ∧ p ∈ g '' Metric.sphere (0 : E2) 1) :
    g '' Metric.sphere (0 : E2) 1 ⊆ Metric.ball (0 : E2) 1 := by
  intro q hq
  have hq_cb : q ∈ Metric.closedBall (0 : E2) 1 :=
    convexHull_range_subset_closedBall hA_sph (hg_sub hq)
  rw [Metric.mem_ball, dist_zero_right]
  rw [Metric.mem_closedBall, dist_zero_right] at hq_cb
  rcases lt_or_eq_of_le hq_cb with hlt | heq
  · exact hlt
  · exfalso
    rcases mem_range_of_mem_convexHull_of_sphere hA_sph (hg_sub hq) heq with ⟨i, hAi⟩
    rcases hq with ⟨u, hu_sph, hgu⟩
    have hu_sq : (u 0) ^ 2 + (u 1) ^ 2 = 1 := (mem_sphere_iff_sq u).mp hu_sph
    set v : E2 := pt (-(u 1)) (u 0)
    have hv_sq : (v 0) ^ 2 + (v 1) ^ 2 = 1 := by simp [v]; linarith
    have huv' : u 0 * v 0 + u 1 * v 1 = 0 := by simp [v]; ring
    set e1 := g.linear u
    set e2 := g.linear v
    let γ : ℝ → E2 := fun t => g (Real.cos t • u + Real.sin t • v)
    have hγ_eq : ∀ t, γ t = q + (Real.cos t - 1) • e1 + Real.sin t • e2 := by
      intro t
      have hsub : Real.cos t • u + Real.sin t • v =
          ((Real.cos t - 1) • u + Real.sin t • v) +ᵥ u := by
        rw [vadd_eq_add]; module
      rw [show γ t = g (Real.cos t • u + Real.sin t • v) from rfl, hsub,
        AffineEquiv.map_vadd, vadd_eq_add, hgu, map_add, map_smul, map_smul]
      abel
    have hγ_le : ∀ t, (γ t 0) ^ 2 + (γ t 1) ^ 2 ≤ 1 := by
      intro t
      have hmem : Real.cos t • u + Real.sin t • v ∈ Metric.sphere (0 : E2) 1 := by
        rw [mem_sphere_iff_sq]
        have h0 : (Real.cos t • u + Real.sin t • v) 0 = Real.cos t * u 0 + Real.sin t * v 0 := by simp
        have h1 : (Real.cos t • u + Real.sin t • v) 1 = Real.cos t * u 1 + Real.sin t * v 1 := by simp
        rw [h0, h1]
        have hcs := Real.cos_sq_add_sin_sq t
        linear_combination Real.cos t ^ 2 * hu_sq + Real.sin t ^ 2 * hv_sq +
          2 * Real.cos t * Real.sin t * huv' + hcs
      exact (mem_closedBall_iff_sq _).mp
        (convexHull_range_subset_closedBall hA_sph (hg_sub ⟨_, hmem, rfl⟩))
    let φ : ℝ → ℝ := fun t =>
      (q 0 + (Real.cos t - 1) * e1 0 + Real.sin t * e2 0) ^ 2 +
      (q 1 + (Real.cos t - 1) * e1 1 + Real.sin t * e2 1) ^ 2
    have hφ_eq : ∀ t, φ t = (γ t 0) ^ 2 + (γ t 1) ^ 2 := by
      intro t; simp [φ, hγ_eq]
    have hφ0 : φ 0 = 1 := by
      rw [hφ_eq]
      have : γ 0 = q := by simp [hγ_eq]
      rw [this, ← norm_sq_e2, heq]; ring
    have hmax : IsLocalMax φ 0 := by
      apply Filter.Eventually.of_forall
      intro t
      rw [hφ0, hφ_eq]
      exact hγ_le t
    have hφ_deriv : HasDerivAt φ (2 * q 0 * e2 0 + 2 * q 1 * e2 1) 0 :=
      (hasDerivAt_trig_sq (q 0) (e1 0) (e2 0)).add (hasDerivAt_trig_sq (q 1) (e1 1) (e2 1))
    have hq_e2 : ⟪q, e2⟫ = 0 := by
      have hd0 := hmax.hasDerivAt_eq_zero hφ_deriv
      rw [inner_e2]; linarith
    set d : E2 := A (i + 1) - A i
    have hd_ne : d ≠ 0 := by
      intro hd0
      have heq' : A (i + 1) = A i := sub_eq_zero.mp hd0
      have : i + 1 = i := hA_inj heq'
      have h10 : (1 : ZMod 8) = 0 := by
        have := congr_arg (fun x => x - i) this
        simpa using this
      exact (by decide : (1 : ZMod 8) ≠ 0) h10
    have hqd : 2 * ⟪q, d⟫ = -(‖d‖ ^ 2) := by
      have hAi1 : ‖A (i + 1)‖ = 1 := by
        simpa [Metric.mem_sphere, dist_zero_right] using hA_sph (i + 1)
      have hsum : A (i + 1) = q + d := by rw [← hAi]; dsimp only [d]; abel
      have hns := norm_add_sq_real q d
      rw [← hsum, hAi1, heq] at hns
      linarith
    set w : E2 := g.linear.symm d
    have hw_ne : w ≠ 0 := by
      intro hw0
      apply hd_ne
      have : g.linear w = d := g.linear.apply_symm_apply d
      rw [hw0, map_zero] at this
      exact this.symm
    have huw_ne : ⟪u, w⟫ ≠ 0 := by
      intro huw0
      have huw' : u 0 * w 0 + u 1 * w 1 = 0 := by simpa [inner_e2] using huw0
      set c : ℝ := -(u 1) * w 0 + u 0 * w 1
      have hw_eq : w = c • v := by
        apply e2_ext
        · simp only [PiLp.smul_apply, smul_eq_mul, c, v, pt_zero]
          linear_combination -w 0 * hu_sq + u 0 * huw'
        · simp only [PiLp.smul_apply, smul_eq_mul, c, v, pt_one]
          linear_combination -w 1 * hu_sq + u 1 * huw'
      have hd_eq : d = c • e2 := by
        have : g.linear w = d := g.linear.apply_symm_apply d
        rw [← this, hw_eq, map_smul]
      rw [hd_eq, real_inner_smul_right, hq_e2, mul_zero] at hqd
      rw [← hd_eq] at hqd
      have hdn : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
      linarith
    set t₀ : ℝ := -(2 * ⟪u, w⟫) / ‖w‖ ^ 2
    have ht₀_ne : t₀ ≠ 0 :=
      div_ne_zero (by intro h; exact huw_ne (by linarith))
        (ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hw_ne)))
    set p' : E2 := q + t₀ • d
    have hp'_ne : p' ≠ q := by
      intro h
      have : t₀ • d = 0 := by simpa [p'] using h
      rcases smul_eq_zero.mp this with h1 | h2
      · exact ht₀_ne h1
      · exact hd_ne h2
    have hp'_line : p' ∈ line[ℝ, A i, A (i + 1)] := by
      rw [mem_line_iff]
      refine ⟨t₀, ?_⟩
      simp only [p', d, hAi]
      module
    have hp'_ell : p' ∈ g '' Metric.sphere (0 : E2) 1 := by
      refine ⟨u + t₀ • w, ?_, ?_⟩
      · rw [Metric.mem_sphere, dist_zero_right]
        have hns : ‖u + t₀ • w‖ ^ 2 = 1 := by
          rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
            real_inner_smul_right]
          have hu1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu_sph
          have hw2 : ‖w‖ ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hw_ne))
          rw [hu1]
          dsimp only [t₀]
          field_simp [hw2]
          ring
        nlinarith [norm_nonneg (u + t₀ • w)]
      · have : u + t₀ • w = (t₀ • w) +ᵥ u := by rw [vadd_eq_add, add_comm]
        rw [this, AffineEquiv.map_vadd, vadd_eq_add, map_smul, g.linear.apply_symm_apply, hgu, add_comm]
    have hq_line : q ∈ line[ℝ, A i, A (i + 1)] := by
      rw [← hAi]
      exact left_mem_affineSpan_pair ℝ (A i) (A (i + 1))
    rcases htan i with ⟨p0, _, hp0_uniq⟩
    have h1 := hp0_uniq q ⟨hq_line, ⟨u, hu_sph, hgu⟩⟩
    have h2 := hp0_uniq p' ⟨hp'_line, hp'_ell⟩
    exact hp'_ne (h2.trans h1.symm)

/-! ### Section 3: Simultaneous Lorentz diagonalization of S¹ and the inner ellipse -/

structure V3 where
  x : ℝ
  y : ℝ
  z : ℝ

lemma v3_ext {u v : V3} (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u; cases v; simp_all

def vadd3 (u v : V3) : V3 := ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩
def smul3 (c : ℝ) (u : V3) : V3 := ⟨c * u.x, c * u.y, c * u.z⟩

def J (u v : V3) : ℝ := u.x * v.x + u.y * v.y - u.z * v.z

noncomputable def B (h : E2 ≃ᵃ[ℝ] E2) (u v : V3) : ℝ :=
  ⟪h.linear (pt u.x u.y) + u.z • h 0, h.linear (pt v.x v.y) + v.z • h 0⟫ - u.z * v.z

lemma B_symm (h : E2 ≃ᵃ[ℝ] E2) (u v : V3) : B h u v = B h v u := by
  simp only [B, real_inner_comm, mul_comm]

lemma B_smul_left (h : E2 ≃ᵃ[ℝ] E2) (c : ℝ) (u v : V3) :
    B h (smul3 c u) v = c * B h u v := by
  have hpt : pt (c * u.x) (c * u.y) = c • pt u.x u.y := by
    apply e2_ext <;> simp [pt]
  simp only [B, smul3, hpt, map_smul, mul_smul, ← smul_add, real_inner_smul_left]
  ring

lemma B_smul_right (h : E2 ≃ᵃ[ℝ] E2) (c : ℝ) (u v : V3) :
    B h u (smul3 c v) = c * B h u v := by
  rw [B_symm, B_smul_left, B_symm]

lemma B_add_left (h : E2 ≃ᵃ[ℝ] E2) (u₁ u₂ v : V3) :
    B h (vadd3 u₁ u₂) v = B h u₁ v + B h u₂ v := by
  have hpt : pt (u₁.x + u₂.x) (u₁.y + u₂.y) = pt u₁.x u₁.y + pt u₂.x u₂.y := by
    apply e2_ext <;> simp [pt]
  simp only [B, vadd3, hpt, map_add, add_smul]
  have heq : h.linear (pt u₁.x u₁.y) + h.linear (pt u₂.x u₂.y) + (u₁.z • h 0 + u₂.z • h 0) =
      (h.linear (pt u₁.x u₁.y) + u₁.z • h 0) + (h.linear (pt u₂.x u₂.y) + u₂.z • h 0) := by abel
  rw [heq, inner_add_left]
  ring

lemma B_add_right (h : E2 ≃ᵃ[ℝ] E2) (u v₁ v₂ : V3) :
    B h u (vadd3 v₁ v₂) = B h u v₁ + B h u v₂ := by
  rw [B_symm, B_add_left, B_symm h v₁, B_symm h v₂]

lemma B_affine_eq (h : E2 ≃ᵃ[ℝ] E2) (p : E2) :
    B h ⟨p 0, p 1, 1⟩ ⟨p 0, p 1, 1⟩ = ‖h p‖ ^ 2 - 1 := by
  have hp : pt (p 0) (p 1) = p := by apply e2_ext <;> simp
  have hmap : h.linear p + (1 : ℝ) • h 0 = h p := by
    have : p = p +ᵥ (0 : E2) := by simp
    conv_rhs => rw [this, AffineEquiv.map_vadd, vadd_eq_add]
    simp
  simp only [B, hp, hmap, real_inner_self_eq_norm_sq, mul_one]

lemma norm_h_gt_one_of_sphere {g : E2 ≃ᵃ[ℝ] E2}
    (hg_ball : g '' Metric.sphere (0 : E2) 1 ⊆ Metric.ball (0 : E2) 1)
    {p : E2} (hp : p ∈ Metric.sphere (0 : E2) 1) :
    1 < ‖g.symm p‖ := by
  set h := g.symm
  have hp1 : ‖p‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp
  have hMp_ne : h.linear p ≠ 0 := by
    intro h0
    have : p = 0 := h.linear.injective (by simpa using h0)
    rw [this, norm_zero] at hp1
    norm_num at hp1
  have hMp_pos : 0 < ‖h.linear p‖ := norm_pos_iff.mpr hMp_ne
  by_contra hle
  push Not at hle
  set T : ℝ := max 1 ((2 + ‖h 0‖) / ‖h.linear p‖)
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT2 : (2 + ‖h 0‖) / ‖h.linear p‖ ≤ T := le_max_right _ _
  have h_eval : ∀ t : ℝ, h (t • p) = t • h.linear p + h 0 := by
    intro t
    have : t • p = (t • p) +ᵥ (0 : E2) := by simp
    conv_lhs => rw [this, AffineEquiv.map_vadd, vadd_eq_add, map_smul]
  have hT_gt : 1 < ‖h (T • p)‖ := by
    rw [h_eval]
    have htri := norm_sub_norm_le (T • h.linear p) (-(h 0))
    have hsub : T • h.linear p - -(h 0) = T • h.linear p + h 0 := by abel
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at htri
    have hmul : 2 + ‖h 0‖ ≤ T * ‖h.linear p‖ := (div_le_iff₀ hMp_pos).mp hT2
    linarith
  have hcont : Continuous (fun t : ℝ => ‖h (t • p)‖) := by
    have : (fun t : ℝ => ‖h (t • p)‖) = fun t => ‖t • h.linear p + h 0‖ := by
      ext t; rw [h_eval]
    rw [this]
    fun_prop
  have hmem : (1 : ℝ) ∈ Set.Icc ‖h ((1 : ℝ) • p)‖ ‖h (T • p)‖ := by
    refine ⟨?_, le_of_lt hT_gt⟩
    simpa using hle
  rcases intermediate_value_Icc hT1 hcont.continuousOn hmem with ⟨t, ⟨ht1, _⟩, ht_eq⟩
  have ht_sph : h (t • p) ∈ Metric.sphere (0 : E2) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using ht_eq
  have htp_ell : t • p ∈ g '' Metric.sphere (0 : E2) 1 :=
    ⟨h (t • p), ht_sph, g.apply_symm_apply (t • p)⟩
  have htp_ball := hg_ball htp_ell
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by linarith), hp1, mul_one] at htp_ball
  linarith

lemma norm_g_zero_lt_one {g : E2 ≃ᵃ[ℝ] E2}
    (hg_ball : g '' Metric.sphere (0 : E2) 1 ⊆ Metric.ball (0 : E2) 1) :
    ‖g 0‖ < 1 := by
  set u : E2 := pt 1 0
  have hu : u ∈ Metric.sphere (0 : E2) 1 := by rw [mem_sphere_iff_sq]; simp [u]
  have hnu : -u ∈ Metric.sphere (0 : E2) 1 := by rw [mem_sphere_iff_sq]; simp [u]
  have h1 : ‖g u‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hg_ball ⟨u, hu, rfl⟩
  have h2 : ‖g (-u)‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hg_ball ⟨-u, hnu, rfl⟩
  have hmid : g 0 = (1 / 2 : ℝ) • g u + (1 / 2 : ℝ) • g (-u) := by
    have hgu : g u = g.linear u + g 0 := by
      have : u = u +ᵥ (0 : E2) := by simp
      conv_lhs => rw [this, AffineEquiv.map_vadd, vadd_eq_add]
    have hgnu : g (-u) = -(g.linear u) + g 0 := by
      have : -u = (-u) +ᵥ (0 : E2) := by simp
      conv_lhs => rw [this, AffineEquiv.map_vadd, vadd_eq_add, map_neg]
    rw [hgu, hgnu]
    module
  rw [hmid]
  calc ‖(1 / 2 : ℝ) • g u + (1 / 2 : ℝ) • g (-u)‖
      ≤ ‖(1 / 2 : ℝ) • g u‖ + ‖(1 / 2 : ℝ) • g (-u)‖ := norm_add_le _ _
    _ = (1 / 2 : ℝ) * ‖g u‖ + (1 / 2 : ℝ) * ‖g (-u)‖ := by
        simp [norm_smul]
    _ < 1 := by linarith

noncomputable def hyp (p : E2) : V3 := ⟨p 0, p 1, Real.sqrt (1 + (p 0) ^ 2 + (p 1) ^ 2)⟩

lemma J_hyp (p : E2) : J (hyp p) (hyp p) = -1 := by
  simp only [J, hyp]
  have hnn : 0 ≤ 1 + (p 0) ^ 2 + (p 1) ^ 2 := by positivity
  have hsq : Real.sqrt (1 + (p 0) ^ 2 + (p 1) ^ 2) * Real.sqrt (1 + (p 0) ^ 2 + (p 1) ^ 2) =
      1 + (p 0) ^ 2 + (p 1) ^ 2 := Real.mul_self_sqrt hnn
  linarith

lemma hyp_z_ge_one (p : E2) : 1 ≤ (hyp p).z := by
  simp only [hyp]
  have : (1 : ℝ) ≤ 1 + (p 0) ^ 2 + (p 1) ^ 2 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
  simpa using Real.sqrt_le_sqrt this

lemma B_continuous_comp {α : Type*} [TopologicalSpace α] (h : E2 ≃ᵃ[ℝ] E2)
    {fx fy fz : α → ℝ} (hfx : Continuous fx) (hfy : Continuous fy) (hfz : Continuous fz) :
    Continuous (fun a => B h ⟨fx a, fy a, fz a⟩ ⟨fx a, fy a, fz a⟩) := by
  have hexp : (fun a => B h ⟨fx a, fy a, fz a⟩ ⟨fx a, fy a, fz a⟩) =
      fun a =>
        let e0 := h.linear (pt 1 0)
        let e1 := h.linear (pt 0 1)
        let c := h 0
        (fx a * e0 0 + fy a * e1 0 + fz a * c 0) ^ 2 +
        (fx a * e0 1 + fy a * e1 1 + fz a * c 1) ^ 2 - fz a ^ 2 := by
    ext a
    have hpt : pt (fx a) (fy a) = fx a • pt 1 0 + fy a • pt 0 1 := by apply e2_ext <;> simp [pt]
    simp only [B, hpt, map_add, map_smul, inner_e2]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hexp]
  fun_prop

lemma hasDerivAt_hyp_quad (a b c : ℝ) :
    HasDerivAt
      (fun t : ℝ => Real.cosh t ^ 2 * a + 2 * (Real.cosh t * Real.sinh t) * b + Real.sinh t ^ 2 * c)
      (2 * b) 0 := by
  have hd1 : HasDerivAt (fun t : ℝ => Real.cosh t ^ 2 * a)
      ((2 * Real.cosh 0 ^ (2 - 1) * Real.sinh 0) * a) 0 :=
    ((Real.hasDerivAt_cosh 0).pow 2).mul_const a
  have hd2 : HasDerivAt (fun t : ℝ => 2 * (Real.cosh t * Real.sinh t) * b)
      (2 * (Real.sinh 0 * Real.sinh 0 + Real.cosh 0 * Real.cosh 0) * b) 0 :=
    (((Real.hasDerivAt_cosh 0).mul (Real.hasDerivAt_sinh 0)).const_mul 2).mul_const b
  have hd3 : HasDerivAt (fun t : ℝ => Real.sinh t ^ 2 * c)
      ((2 * Real.sinh 0 ^ (2 - 1) * Real.cosh 0) * c) 0 :=
    ((Real.hasDerivAt_sinh 0).pow 2).mul_const c
  have hall := (hd1.add hd2).add hd3
  have hval : (2 * Real.cosh 0 ^ (2 - 1) * Real.sinh 0) * a +
      2 * (Real.sinh 0 * Real.sinh 0 + Real.cosh 0 * Real.cosh 0) * b +
      (2 * Real.sinh 0 ^ (2 - 1) * Real.cosh 0) * c = 2 * b := by simp
  rwa [hval] at hall

lemma continuous_e2_coord (i : Fin 2) : Continuous (fun u : E2 => u i) :=
  (EuclideanSpace.proj i).continuous

lemma exists_hyp_min {g : E2 ≃ᵃ[ℝ] E2}
    (hg_ball : g '' Metric.sphere (0 : E2) 1 ⊆ Metric.ball (0 : E2) 1) :
    ∃ p0 : E2, (∀ p : E2, B g.symm (hyp p0) (hyp p0) ≤ B g.symm (hyp p) (hyp p)) ∧
      B g.symm (hyp p0) (hyp p0) < 0 := by
  set h := g.symm
  have hc0 : Continuous (fun u : E2 => u 0) := continuous_e2_coord 0
  have hc1 : Continuous (fun u : E2 => u 1) := continuous_e2_coord 1
  let ψ : E2 → ℝ := fun u => B h ⟨u 0, u 1, 1⟩ ⟨u 0, u 1, 1⟩
  have hψ_cont : Continuous ψ := B_continuous_comp h hc0 hc1 continuous_const
  have hψ_pos : ∀ u ∈ Metric.sphere (0 : E2) 1, 0 < ψ u := by
    intro u hu
    change 0 < B h ⟨u 0, u 1, 1⟩ ⟨u 0, u 1, 1⟩
    rw [B_affine_eq]
    have hgt := norm_h_gt_one_of_sphere hg_ball hu
    nlinarith
  have hsph_ne : (Metric.sphere (0 : E2) 1).Nonempty :=
    ⟨pt 1 0, by rw [mem_sphere_iff_sq]; simp⟩
  rcases (isCompact_sphere (0 : E2) 1).exists_isMinOn hsph_ne hψ_cont.continuousOn with
    ⟨u_min, hu_min, hmin_ψ⟩
  set δ : ℝ := ψ u_min
  have hδ : 0 < δ := hψ_pos u_min hu_min
  let φ : E2 → ℝ := fun p => B h (hyp p) (hyp p)
  have hφ_cont : Continuous φ :=
    B_continuous_comp h hc0 hc1 (Real.continuous_sqrt.comp ((continuous_const.add (hc0.pow 2)).add (hc1.pow 2)))
  set w0 : V3 := ⟨0, 0, 1⟩
  have hβ_cont : Continuous (fun u : E2 => |B h ⟨u 0, u 1, 1⟩ w0|) := by
    have hinner_cont : Continuous (fun u : E2 => B h ⟨u 0, u 1, 1⟩ w0) := by
      have hexp : (fun u : E2 => B h ⟨u 0, u 1, 1⟩ w0) =
          fun u =>
            let e0 := h.linear (pt 1 0)
            let e1 := h.linear (pt 0 1)
            let c := h 0
            (u 0 * e0 0 + u 1 * e1 0 + c 0) * c 0 +
            (u 0 * e0 1 + u 1 * e1 1 + c 1) * c 1 - 1 := by
        ext u
        have hpt : pt (u 0) (u 1) = u 0 • pt 1 0 + u 1 • pt 0 1 := by apply e2_ext <;> simp [pt]
        have h00 : pt 0 0 = (0 : E2) := by apply e2_ext <;> simp [pt]
        simp only [B, w0, hpt, h00, map_add, map_smul, map_zero, zero_add, one_smul, inner_e2]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hexp]
      fun_prop
    exact hinner_cont.abs
  rcases (isCompact_sphere (0 : E2) 1).exists_isMaxOn hsph_ne hβ_cont.continuousOn with
    ⟨u_max, _, hmax_β⟩
  set C1 : ℝ := |B h ⟨u_max 0, u_max 1, 1⟩ w0|
  set C2 : ℝ := |B h w0 w0|
  have hC1 : 0 ≤ C1 := abs_nonneg _
  have hC2 : 0 ≤ C2 := abs_nonneg _
  set R : ℝ := max 1 (Real.sqrt ((|φ 0| + 2 * C1 + C2 + 1) / δ))
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hφ_out : ∀ p : E2, R < ‖p‖ → φ 0 < φ p := by
    intro p hpR
    set r : ℝ := ‖p‖
    have hr_pos : 0 < r := lt_trans hR_pos hpR
    have hr1 : 1 < r := lt_of_le_of_lt (le_max_left _ _) hpR
    set u : E2 := r⁻¹ • p
    have hu_sph : u ∈ Metric.sphere (0 : E2) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ (ne_of_gt hr_pos)]
    set d : ℝ := Real.sqrt (1 + (p 0) ^ 2 + (p 1) ^ 2) - r
    have hr_sq : r ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := norm_sq_e2 p
    have hsqrt_gt : r < Real.sqrt (1 + (p 0) ^ 2 + (p 1) ^ 2) := by
      have h1 : r ^ 2 < 1 + (p 0) ^ 2 + (p 1) ^ 2 := by linarith
      have h2 := Real.sqrt_lt_sqrt (sq_nonneg r) h1
      rwa [Real.sqrt_sq (le_of_lt hr_pos)] at h2
    have hd_pos : 0 < d := sub_pos.mpr hsqrt_gt
    have hd_le : d * r ≤ 1 := by
      have hmul : d * (Real.sqrt (1 + (p 0) ^ 2 + (p 1) ^ 2) + r) = 1 := by
        have hsq := Real.mul_self_sqrt (by positivity : 0 ≤ 1 + (p 0) ^ 2 + (p 1) ^ 2)
        dsimp only [d]
        nlinarith
      nlinarith
    have hd_le1 : d ≤ 1 := by nlinarith
    have hhyp_decomp : hyp p = vadd3 (smul3 r ⟨u 0, u 1, 1⟩) (smul3 d w0) := by
      apply v3_ext
      · simp only [hyp, vadd3, smul3, w0, u, PiLp.smul_apply, smul_eq_mul]
        field_simp [ne_of_gt hr_pos]; ring
      · simp only [hyp, vadd3, smul3, w0, u, PiLp.smul_apply, smul_eq_mul]
        field_simp [ne_of_gt hr_pos]; ring
      · simp only [hyp, vadd3, smul3, w0, d]; ring
    have hφp : φ p = r ^ 2 * ψ u + 2 * (d * r) * B h ⟨u 0, u 1, 1⟩ w0 + d ^ 2 * B h w0 w0 := by
      change B h (hyp p) (hyp p) = _
      rw [hhyp_decomp, B_add_left, B_add_right, B_add_right,
        B_smul_left, B_smul_right, B_smul_left, B_smul_right,
        B_smul_left, B_smul_right, B_smul_left, B_smul_right, B_symm h w0]
      change r * (r * ψ u) + r * (d * B h ⟨u 0, u 1, 1⟩ w0) +
        (d * (r * B h ⟨u 0, u 1, 1⟩ w0) + d * (d * B h w0 w0)) = _
      ring
    have h1 : δ ≤ ψ u := hmin_ψ hu_sph
    have h2 : -(C1) ≤ B h ⟨u 0, u 1, 1⟩ w0 := neg_le_of_abs_le (hmax_β hu_sph)
    have h3 : -(C2) ≤ B h w0 w0 := neg_le_of_abs_le (le_refl C2)
    have h4 : (|φ 0| + 2 * C1 + C2 + 1) / δ < r ^ 2 := by
      have hR2 : Real.sqrt ((|φ 0| + 2 * C1 + C2 + 1) / δ) < r :=
        lt_of_le_of_lt (le_max_right _ _) hpR
      have hnn : 0 ≤ (|φ 0| + 2 * C1 + C2 + 1) / δ := by positivity
      have := Real.sq_sqrt hnn
      nlinarith [Real.sqrt_nonneg ((|φ 0| + 2 * C1 + C2 + 1) / δ)]
    have h5 : |φ 0| + 2 * C1 + C2 + 1 < δ * r ^ 2 := by
      have := (div_lt_iff₀ hδ).mp h4
      linarith
    have h6 : -(2 * C1) ≤ 2 * (d * r) * B h ⟨u 0, u 1, 1⟩ w0 := by
      have hdr_nn : 0 ≤ d * r := by positivity
      nlinarith
    have h7 : -(C2) ≤ d ^ 2 * B h w0 w0 := by
      have hd2 : d ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg d]
    have h8 : φ 0 ≤ |φ 0| := le_abs_self _
    nlinarith [sq_nonneg r]
  have hcb_ne : (Metric.closedBall (0 : E2) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self (le_of_lt hR_pos)⟩
  rcases (isCompact_closedBall (0 : E2) R).exists_isMinOn hcb_ne hφ_cont.continuousOn with
    ⟨p0, _, hp0_min⟩
  have hp0_global : ∀ p : E2, φ p0 ≤ φ p := by
    intro p
    by_cases hle : ‖p‖ ≤ R
    · exact hp0_min (by simpa [Metric.mem_closedBall, dist_zero_right] using hle)
    · push Not at hle
      have h0 : φ p0 ≤ φ 0 := hp0_min (Metric.mem_closedBall_self (le_of_lt hR_pos))
      exact le_of_lt (lt_of_le_of_lt h0 (hφ_out p hle))
  refine ⟨p0, hp0_global, ?_⟩
  have hg0_lt : ‖g 0‖ < 1 := norm_g_zero_lt_one hg_ball
  have h1m : 0 < 1 - ((g 0 0) ^ 2 + (g 0 1) ^ 2) := by
    have := (mem_ball_iff_sq (g 0)).mp (by simpa [Metric.mem_ball, dist_zero_right] using hg0_lt)
    linarith
  set s : ℝ := Real.sqrt (1 - ((g 0 0) ^ 2 + (g 0 1) ^ 2))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1m
  set q0 : E2 := s⁻¹ • g 0
  have hhyp_q0 : hyp q0 = smul3 s⁻¹ ⟨g 0 0, g 0 1, 1⟩ := by
    apply v3_ext
    · simp [hyp, smul3, q0]
    · simp [hyp, smul3, q0]
    · simp only [hyp, smul3, q0, PiLp.smul_apply, smul_eq_mul, mul_one]
      have hsq : s ^ 2 = 1 - ((g 0 0) ^ 2 + (g 0 1) ^ 2) := Real.sq_sqrt (le_of_lt h1m)
      have hinside : 1 + (s⁻¹ * g 0 0) ^ 2 + (s⁻¹ * g 0 1) ^ 2 = (s⁻¹) ^ 2 := by
        field_simp [ne_of_gt hs_pos]
        linarith
      rw [hinside, Real.sqrt_sq (le_of_lt (inv_pos.mpr hs_pos))]
  have hφq0 : φ q0 = -(s⁻¹ ^ 2) := by
    change B h (hyp q0) (hyp q0) = _
    rw [hhyp_q0, B_smul_left, B_smul_right, B_affine_eq]
    have : h (g 0) = 0 := g.symm_apply_apply 0
    rw [this, norm_zero]
    ring
  have hle := hp0_global q0
  have : 0 < s⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hs_pos)
  linarith

lemma boost_basis_orth (e3 : V3) (he3_sq : e3.x ^ 2 + e3.y ^ 2 = e3.z ^ 2 - 1) (he3_z : 1 ≤ e3.z) :
    let u1 : V3 := ⟨1 + e3.x ^ 2 / (e3.z + 1), e3.x * e3.y / (e3.z + 1), e3.x⟩
    let u2 : V3 := ⟨e3.x * e3.y / (e3.z + 1), 1 + e3.y ^ 2 / (e3.z + 1), e3.y⟩
    J u1 e3 = 0 ∧ J u2 e3 = 0 ∧ J u1 u1 = 1 ∧ J u2 u2 = 1 ∧ J u1 u2 = 0 ∧
      ∀ v : V3, vadd3 (vadd3 (smul3 (J v u1) u1) (smul3 (J v u2) u2)) (smul3 (-(J v e3)) e3) = v := by
  intro u1 u2
  have hz1 : e3.z + 1 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [J, u1]; field_simp [hz1]; linear_combination e3.x * he3_sq
  · simp only [J, u2]; field_simp [hz1]; linear_combination e3.y * he3_sq
  · simp only [J, u1]; field_simp [hz1]; linear_combination e3.x ^ 2 * he3_sq
  · simp only [J, u2]; field_simp [hz1]; linear_combination e3.y ^ 2 * he3_sq
  · simp only [J, u1, u2]; field_simp [hz1]; linear_combination e3.x * e3.y * he3_sq
  · intro v
    apply v3_ext
    · simp only [vadd3, smul3, J, u1, u2]
      field_simp [hz1]
      linear_combination (v.x * e3.x ^ 2 + v.y * e3.x * e3.y - v.z * e3.x * (e3.z + 1)) * he3_sq
    · simp only [vadd3, smul3, J, u1, u2]
      field_simp [hz1]
      linear_combination (v.x * e3.x * e3.y + v.y * e3.y ^ 2 - v.z * e3.y * (e3.z + 1)) * he3_sq
    · simp only [vadd3, smul3, J, u1, u2]
      field_simp [hz1]
      linear_combination (v.x * e3.x + v.y * e3.y - v.z * (e3.z + 1)) * he3_sq

lemma rotate_2d_kill_cross (h : E2 ≃ᵃ[ℝ] E2) (u1 u2 : V3) :
    ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧
      B h (vadd3 (smul3 c u1) (smul3 s u2)) (vadd3 (smul3 (-s) u1) (smul3 c u2)) = 0 := by
  set α : ℝ := B h u1 u1 - B h u2 u2
  set β : ℝ := 2 * B h u1 u2
  set ρ : ℝ := Real.sqrt (α ^ 2 + β ^ 2)
  by_cases hρ : ρ = 0
  · refine ⟨1, 0, by ring, ?_⟩
    have hsq0 : α ^ 2 + β ^ 2 = 0 := by
      have := Real.sq_sqrt (by positivity : 0 ≤ α ^ 2 + β ^ 2)
      dsimp only [ρ] at hρ
      rw [hρ] at this; linarith
    have hβ0 : β = 0 := by nlinarith
    simp only [B_add_left, B_add_right, B_smul_left, B_smul_right, B_symm h u2 u1]
    dsimp only [β] at hβ0
    linarith
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hρ)
    have hρ_sq : ρ ^ 2 = α ^ 2 + β ^ 2 := Real.sq_sqrt (by positivity)
    set c2 : ℝ := α / ρ
    set s2 : ℝ := β / ρ
    have hcs2 : c2 ^ 2 + s2 ^ 2 = 1 := by
      dsimp only [c2, s2]
      field_simp [ne_of_gt hρ_pos]
      linarith
    have hc2_le : -1 ≤ c2 ∧ c2 ≤ 1 := by
      constructor <;> nlinarith [sq_nonneg s2]
    set c : ℝ := Real.sqrt ((1 + c2) / 2)
    set sgn : ℝ := if 0 ≤ s2 then 1 else -1
    set s : ℝ := sgn * Real.sqrt ((1 - c2) / 2)
    have hsgn_sq : sgn ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    have hc_sq : c ^ 2 = (1 + c2) / 2 := Real.sq_sqrt (by linarith)
    have hs_sq : s ^ 2 = (1 - c2) / 2 := by
      dsimp only [s]
      rw [mul_pow, hsgn_sq, one_mul, Real.sq_sqrt (by linarith)]
    have h2cs : 2 * c * s = s2 := by
      have hprod : Real.sqrt ((1 + c2) / 2) * Real.sqrt ((1 - c2) / 2) = |s2| / 2 := by
        rw [← Real.sqrt_mul (by linarith)]
        have h1 : (1 + c2) / 2 * ((1 - c2) / 2) = (s2 / 2) ^ 2 := by nlinarith
        rw [h1, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hsgn_abs : sgn * |s2| = s2 := by
        dsimp only [sgn]
        split_ifs with h0
        · rw [one_mul, abs_of_nonneg h0]
        · push Not at h0; rw [abs_of_neg h0]; ring
      calc 2 * c * s = 2 * sgn * (Real.sqrt ((1 + c2) / 2) * Real.sqrt ((1 - c2) / 2)) := by
            dsimp only [c, s]; ring
        _ = 2 * sgn * (|s2| / 2) := by rw [hprod]
        _ = sgn * |s2| := by ring
        _ = s2 := hsgn_abs
    refine ⟨c, s, by linarith, ?_⟩
    simp only [B_add_left, B_add_right, B_smul_left, B_smul_right, B_symm h u2 u1]
    have hgoal : -(c * s) * α + (c ^ 2 - s ^ 2) * (β / 2) = 0 := by
      have hcs_sub : c ^ 2 - s ^ 2 = c2 := by linarith
      have hcs_mul : c * s = s2 / 2 := by linarith
      rw [hcs_sub, hcs_mul]
      dsimp only [c2, s2]
      field_simp [ne_of_gt hρ_pos]
      ring
    dsimp only [α, β] at hgoal
    linarith

lemma orth_of_hyp_min {h : E2 ≃ᵃ[ℝ] E2} {p0 : E2}
    (hp0_global : ∀ p : E2, B h (hyp p0) (hyp p0) ≤ B h (hyp p) (hyp p))
    {w : V3} (hwe3 : J w (hyp p0) = 0) (hww : J w w = 1) :
    B h (hyp p0) w = 0 := by
  set e3 : V3 := hyp p0
  have he3_J : J e3 e3 = -1 := J_hyp p0
  have he3_z : 1 ≤ e3.z := hyp_z_ge_one p0
  have he3_sq : e3.x ^ 2 + e3.y ^ 2 = e3.z ^ 2 - 1 := by
    have : e3.x * e3.x + e3.y * e3.y - e3.z * e3.z = -1 := he3_J; linarith
  let f : ℝ → ℝ := fun t =>
    Real.cosh t ^ 2 * B h e3 e3 + 2 * (Real.cosh t * Real.sinh t) * B h e3 w +
      Real.sinh t ^ 2 * B h w w
  have hf_ge : ∀ t : ℝ, f 0 ≤ f t := by
    intro t
    set v : V3 := vadd3 (smul3 (Real.cosh t) e3) (smul3 (Real.sinh t) w)
    have hv_J : J v v = -1 := by
      simp only [J, v, vadd3, smul3]
      have hch := Real.cosh_sq_sub_sinh_sq t
      have h1 : e3.x * e3.x + e3.y * e3.y - e3.z * e3.z = -1 := he3_J
      have h2 : w.x * w.x + w.y * w.y - w.z * w.z = 1 := hww
      have h3 : w.x * e3.x + w.y * e3.y - w.z * e3.z = 0 := hwe3
      linear_combination Real.cosh t ^ 2 * h1 + Real.sinh t ^ 2 * h2 +
        2 * Real.cosh t * Real.sinh t * h3 - hch
    have hv_e3 : J v e3 = -Real.cosh t := by
      simp only [J, v, vadd3, smul3]
      have h1 : e3.x * e3.x + e3.y * e3.y - e3.z * e3.z = -1 := he3_J
      have h3 : w.x * e3.x + w.y * e3.y - w.z * e3.z = 0 := hwe3
      linear_combination Real.cosh t * h1 + Real.sinh t * h3
    have hv_zpos : 0 < v.z := by
      have hch_pos : 0 < Real.cosh t := Real.cosh_pos t
      have hv_sq : v.x ^ 2 + v.y ^ 2 + 1 = v.z ^ 2 := by
        have : v.x * v.x + v.y * v.y - v.z * v.z = -1 := hv_J; linarith
      have hcs : (e3.x * v.x + e3.y * v.y) ^ 2 ≤ (e3.x ^ 2 + e3.y ^ 2) * (v.x ^ 2 + v.y ^ 2) := by
        nlinarith [sq_nonneg (e3.x * v.y - e3.y * v.x)]
      have hlin : e3.z * v.z = Real.cosh t + (e3.x * v.x + e3.y * v.y) := by
        have : v.x * e3.x + v.y * e3.y - v.z * e3.z = -Real.cosh t := hv_e3; linarith
      by_contra hle
      push Not at hle
      have hle' : e3.z * v.z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
      have hneg : e3.x * v.x + e3.y * v.y < e3.z * v.z := by linarith
      have hsq_lt : (e3.z * v.z) ^ 2 < (e3.x * v.x + e3.y * v.y) ^ 2 := by nlinarith
      have hbound : (e3.x ^ 2 + e3.y ^ 2) * (v.x ^ 2 + v.y ^ 2) < (e3.z * v.z) ^ 2 := by
        rw [he3_sq]
        have : v.x ^ 2 + v.y ^ 2 = v.z ^ 2 - 1 := by linarith
        rw [this]
        nlinarith [sq_nonneg e3.z, sq_nonneg v.z]
      linarith
    have hv_hyp : v = hyp (pt v.x v.y) := by
      apply v3_ext
      · rfl
      · rfl
      · simp only [hyp, pt_zero, pt_one]
        have hv_sq : 1 + v.x ^ 2 + v.y ^ 2 = v.z ^ 2 := by
          have : v.x * v.x + v.y * v.y - v.z * v.z = -1 := hv_J; linarith
        rw [hv_sq, Real.sqrt_sq (le_of_lt hv_zpos)]
    have hBv : B h v v = f t := by
      simp only [v, B_add_left, B_add_right, B_smul_left, B_smul_right, B_symm h w e3, f]
      ring
    have hf0 : f 0 = B h (hyp p0) (hyp p0) := by
      simp only [f, Real.cosh_zero, Real.sinh_zero, e3]; ring
    rw [hf0, ← hBv, hv_hyp]
    exact hp0_global (pt v.x v.y)
  have hmin : IsLocalMin f 0 := Filter.Eventually.of_forall hf_ge
  have := hmin.hasDerivAt_eq_zero (hasDerivAt_hyp_quad (B h e3 e3) (B h e3 w) (B h w w))
  linarith

lemma exists_lorentz_diag {g : E2 ≃ᵃ[ℝ] E2}
    (hg_ball : g '' Metric.sphere (0 : E2) 1 ⊆ Metric.ball (0 : E2) 1) :
    ∃ (e1 e2 e3 : V3) (a b : ℝ),
      0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧
      1 ≤ e3.z ∧
      J e1 e1 = 1 ∧ J e2 e2 = 1 ∧ J e3 e3 = -1 ∧
      J e1 e2 = 0 ∧ J e1 e3 = 0 ∧ J e2 e3 = 0 ∧
      e1.z ^ 2 + e2.z ^ 2 = e3.z ^ 2 - 1 ∧
      (∀ v : V3, vadd3 (vadd3 (smul3 (J v e1) e1) (smul3 (J v e2) e2)) (smul3 (-(J v e3)) e3) = v) ∧
      (∀ (X Y Z : ℝ),
        B g.symm (vadd3 (vadd3 (smul3 X e1) (smul3 Y e2)) (smul3 Z e3))
                 (vadd3 (vadd3 (smul3 X e1) (smul3 Y e2)) (smul3 Z e3)) =
        (-(B g.symm e3 e3)) * (X ^ 2 / a ^ 2 + Y ^ 2 / b ^ 2 - Z ^ 2)) ∧
      0 < -(B g.symm e3 e3) := by
  set h := g.symm
  rcases exists_hyp_min hg_ball with ⟨p0, hp0_global, hμ_neg⟩
  set e3 : V3 := hyp p0
  have he3_J : J e3 e3 = -1 := J_hyp p0
  have he3_z : 1 ≤ e3.z := hyp_z_ge_one p0
  have he3_sq : e3.x ^ 2 + e3.y ^ 2 = e3.z ^ 2 - 1 := by
    have : e3.x * e3.x + e3.y * e3.y - e3.z * e3.z = -1 := he3_J; linarith
  set u1 : V3 := ⟨1 + e3.x ^ 2 / (e3.z + 1), e3.x * e3.y / (e3.z + 1), e3.x⟩
  set u2 : V3 := ⟨e3.x * e3.y / (e3.z + 1), 1 + e3.y ^ 2 / (e3.z + 1), e3.y⟩
  rcases boost_basis_orth e3 he3_sq he3_z with ⟨hu1_e3, hu2_e3, hu1_J, hu2_J, hu1_u2, hu_inv⟩
  have hBe3_u1 : B h e3 u1 = 0 := orth_of_hyp_min hp0_global hu1_e3 hu1_J
  have hBe3_u2 : B h e3 u2 = 0 := orth_of_hyp_min hp0_global hu2_e3 hu2_J
  rcases rotate_2d_kill_cross h u1 u2 with ⟨c, s, hcs, hBe1_e2⟩
  set e1 : V3 := vadd3 (smul3 c u1) (smul3 s u2)
  set e2 : V3 := vadd3 (smul3 (-s) u1) (smul3 c u2)
  have he1_J : J e1 e1 = 1 := by
    simp only [J, e1, vadd3, smul3]
    have h1 : u1.x * u1.x + u1.y * u1.y - u1.z * u1.z = 1 := hu1_J
    have h2 : u2.x * u2.x + u2.y * u2.y - u2.z * u2.z = 1 := hu2_J
    have h12 : u1.x * u2.x + u1.y * u2.y - u1.z * u2.z = 0 := hu1_u2
    linear_combination c ^ 2 * h1 + s ^ 2 * h2 + 2 * c * s * h12 + hcs
  have he2_J : J e2 e2 = 1 := by
    simp only [J, e2, vadd3, smul3]
    have h1 : u1.x * u1.x + u1.y * u1.y - u1.z * u1.z = 1 := hu1_J
    have h2 : u2.x * u2.x + u2.y * u2.y - u2.z * u2.z = 1 := hu2_J
    have h12 : u1.x * u2.x + u1.y * u2.y - u1.z * u2.z = 0 := hu1_u2
    linear_combination s ^ 2 * h1 + c ^ 2 * h2 - 2 * c * s * h12 + hcs
  have he1_e2 : J e1 e2 = 0 := by
    simp only [J, e1, e2, vadd3, smul3]
    have h1 : u1.x * u1.x + u1.y * u1.y - u1.z * u1.z = 1 := hu1_J
    have h2 : u2.x * u2.x + u2.y * u2.y - u2.z * u2.z = 1 := hu2_J
    have h12 : u1.x * u2.x + u1.y * u2.y - u1.z * u2.z = 0 := hu1_u2
    linear_combination -(c * s) * h1 + c * s * h2 + (c ^ 2 - s ^ 2) * h12
  have he1_e3 : J e1 e3 = 0 := by
    simp only [J, e1, vadd3, smul3]
    have h1 : u1.x * e3.x + u1.y * e3.y - u1.z * e3.z = 0 := hu1_e3
    have h2 : u2.x * e3.x + u2.y * e3.y - u2.z * e3.z = 0 := hu2_e3
    linear_combination c * h1 + s * h2
  have he2_e3 : J e2 e3 = 0 := by
    simp only [J, e2, vadd3, smul3]
    have h1 : u1.x * e3.x + u1.y * e3.y - u1.z * e3.z = 0 := hu1_e3
    have h2 : u2.x * e3.x + u2.y * e3.y - u2.z * e3.z = 0 := hu2_e3
    linear_combination (-s) * h1 + c * h2
  have hz_sum : e1.z ^ 2 + e2.z ^ 2 = e3.z ^ 2 - 1 := by
    simp only [e1, e2, vadd3, smul3, u1, u2]
    linear_combination (e3.x ^ 2 + e3.y ^ 2) * hcs + he3_sq
  have he_inv : ∀ v : V3,
      vadd3 (vadd3 (smul3 (J v e1) e1) (smul3 (J v e2) e2)) (smul3 (-(J v e3)) e3) = v := by
    intro v
    have heq : vadd3 (smul3 (J v e1) e1) (smul3 (J v e2) e2) =
        vadd3 (smul3 (J v u1) u1) (smul3 (J v u2) u2) := by
      apply v3_ext
      · simp only [vadd3, smul3, J, e1, e2]
        linear_combination (u1.x * (v.x * u1.x + v.y * u1.y - v.z * u1.z) +
          u2.x * (v.x * u2.x + v.y * u2.y - v.z * u2.z)) * hcs
      · simp only [vadd3, smul3, J, e1, e2]
        linear_combination (u1.y * (v.x * u1.x + v.y * u1.y - v.z * u1.z) +
          u2.y * (v.x * u2.x + v.y * u2.y - v.z * u2.z)) * hcs
      · simp only [vadd3, smul3, J, e1, e2]
        linear_combination (u1.z * (v.x * u1.x + v.y * u1.y - v.z * u1.z) +
          u2.z * (v.x * u2.x + v.y * u2.y - v.z * u2.z)) * hcs
    rw [heq]
    exact hu_inv v
  have hBe1_e3 : B h e1 e3 = 0 := by
    rw [B_symm]; simp only [e1, B_add_right, B_smul_right, hBe3_u1, hBe3_u2]; ring
  have hBe2_e3 : B h e2 e3 = 0 := by
    rw [B_symm]; simp only [e2, B_add_right, B_smul_right, hBe3_u1, hBe3_u2]; ring
  set μ : ℝ := -(B h e3 e3)
  have hμ_pos : 0 < μ := by dsimp [μ]; exact neg_pos.mpr hμ_neg
  have hnull_pos : ∀ w : V3, J w w = 1 → J w e3 = 0 → B h w e3 = 0 → μ < B h w w := by
    intro w hww hwe3 hBwe3
    set v : V3 := vadd3 w e3
    have hv_J : J v v = 0 := by
      simp only [J, v, vadd3]
      have h1 : w.x * w.x + w.y * w.y - w.z * w.z = 1 := hww
      have h2 : e3.x * e3.x + e3.y * e3.y - e3.z * e3.z = -1 := he3_J
      have h3 : w.x * e3.x + w.y * e3.y - w.z * e3.z = 0 := hwe3
      linarith
    have hv_z : v.z ≠ 0 := by
      intro hz0
      have hv_e3 : J v e3 = -1 := by
        simp only [J, v, vadd3]
        have h2 : e3.x * e3.x + e3.y * e3.y - e3.z * e3.z = -1 := he3_J
        have h3 : w.x * e3.x + w.y * e3.y - w.z * e3.z = 0 := hwe3
        linarith
      have hxy : v.x ^ 2 + v.y ^ 2 = 0 := by
        have : v.x * v.x + v.y * v.y - v.z * v.z = 0 := hv_J
        rw [hz0] at this; linarith
      have hx0 : v.x = 0 := by nlinarith only [hxy, sq_nonneg v.x, sq_nonneg v.y]
      have hy0 : v.y = 0 := by nlinarith only [hxy, sq_nonneg v.x, sq_nonneg v.y]
      simp only [J, hx0, hy0, hz0] at hv_e3
      norm_num at hv_e3
    set q : E2 := pt (v.x / v.z) (v.y / v.z)
    have hq_sph : q ∈ Metric.sphere (0 : E2) 1 := by
      rw [mem_sphere_iff_sq]
      simp only [q, pt_zero, pt_one]
      have h1 : v.x * v.x + v.y * v.y - v.z * v.z = 0 := hv_J
      field_simp [hv_z]
      linarith
    have hBv_pos : 0 < B h v v := by
      have hv_eq : v = smul3 v.z ⟨q 0, q 1, 1⟩ := by
        apply v3_ext
        · simp only [smul3, q, pt_zero]; field_simp [hv_z]
        · simp only [smul3, q, pt_one]; field_simp [hv_z]
        · simp only [smul3]; ring
      rw [hv_eq, B_smul_left, B_smul_right, B_affine_eq]
      have hgt := norm_h_gt_one_of_sphere hg_ball hq_sph
      have h1 : 0 < ‖h q‖ ^ 2 - 1 := by nlinarith
      have h2 : 0 < v.z ^ 2 := sq_pos_of_ne_zero hv_z
      nlinarith
    have hBv_exp : B h v v = B h w w - μ := by
      simp only [v, B_add_left, B_add_right, B_symm h e3 w, hBwe3, μ]
      ring
    linarith
  have hlam1 : μ < B h e1 e1 := hnull_pos e1 he1_J he1_e3 hBe1_e3
  have hlam2 : μ < B h e2 e2 := hnull_pos e2 he2_J he2_e3 hBe2_e3
  set a : ℝ := Real.sqrt (μ / B h e1 e1)
  set b : ℝ := Real.sqrt (μ / B h e2 e2)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (div_pos hμ_pos (lt_trans hμ_pos hlam1))
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (div_pos hμ_pos (lt_trans hμ_pos hlam2))
  have ha_lt : a < 1 := by
    have h1 : μ / B h e1 e1 < 1 := (div_lt_one (lt_trans hμ_pos hlam1)).mpr hlam1
    have h2 := Real.sqrt_lt_sqrt (le_of_lt (div_pos hμ_pos (lt_trans hμ_pos hlam1))) h1
    simpa using h2
  have hb_lt : b < 1 := by
    have h1 : μ / B h e2 e2 < 1 := (div_lt_one (lt_trans hμ_pos hlam2)).mpr hlam2
    have h2 := Real.sqrt_lt_sqrt (le_of_lt (div_pos hμ_pos (lt_trans hμ_pos hlam2))) h1
    simpa using h2
  refine ⟨e1, e2, e3, a, b, ha_pos, ha_lt, hb_pos, hb_lt, he3_z,
    he1_J, he2_J, he3_J, he1_e2, he1_e3, he2_e3, hz_sum, he_inv, ?_, hμ_pos⟩
  intro X Y Z
  have ha2 : a ^ 2 = μ / B h e1 e1 := Real.sq_sqrt (le_of_lt (div_pos hμ_pos (lt_trans hμ_pos hlam1)))
  have hb2 : b ^ 2 = μ / B h e2 e2 := Real.sq_sqrt (le_of_lt (div_pos hμ_pos (lt_trans hμ_pos hlam2)))
  have hB1_ne : B h e1 e1 ≠ 0 := ne_of_gt (lt_trans hμ_pos hlam1)
  have hB2_ne : B h e2 e2 ≠ 0 := ne_of_gt (lt_trans hμ_pos hlam2)
  have hB3_ne : B h e3 e3 ≠ 0 := ne_of_lt hμ_neg
  have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
  simp only [B_add_left, B_add_right, B_smul_left, B_smul_right,
    B_symm h e2 e1, B_symm h e3 e1, B_symm h e3 e2,
    hBe1_e2, hBe1_e3, hBe2_e3]
  rw [ha2, hb2]
  dsimp only [μ] at hμ_ne ⊢
  field_simp [hB1_ne, hB2_ne, hB3_ne, hμ_ne]
  ring

/-! ### Section 4: Canonical concentric ellipses and strict monotonicity of Poncelet map -/

def ECanon (a b : ℝ) : Set E2 := {q | (q 0) ^ 2 / a ^ 2 + (q 1) ^ 2 / b ^ 2 = 1}

noncomputable def circPt (θ : ℝ) : E2 := pt (Real.cos θ) (Real.sin θ)

lemma exists_angle_of_sphere {p : E2} (hp : p ∈ Metric.sphere (0 : E2) 1) :
    ∃ θ : ℝ, circPt θ = p := by
  have hsq : (p 0) ^ 2 + (p 1) ^ 2 = 1 := (mem_sphere_iff_sq p).mp hp
  set z : ℂ := ⟨p 0, p 1⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have : z.re * z.re + z.im * z.im = 1 := by simp [z]; linarith
    rw [this, Real.sqrt_one]
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; norm_num at hz
  refine ⟨z.arg, ?_⟩
  apply e2_ext
  · simp only [circPt, pt_zero]
    rw [Complex.cos_arg hz_ne, hz, div_one]
  · simp only [circPt, pt_one]
    rw [Complex.sin_arg, hz, div_one]

lemma circPt_eq_iff (θ φ : ℝ) : circPt θ = circPt φ ↔ ∃ k : ℤ, φ = θ + k * (2 * Real.pi) := by
  constructor
  · intro h
    have hc : Real.cos θ = Real.cos φ := by simpa [circPt] using congr_arg (fun p : E2 => p 0) h
    have hs : Real.sin θ = Real.sin φ := by simpa [circPt] using congr_arg (fun p : E2 => p 1) h
    have hexp : Complex.exp (θ * Complex.I) = Complex.exp (φ * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I]
      apply Complex.ext
      · simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im, hc]
      · simp [Complex.cos_ofReal_im, Complex.sin_ofReal_re, hs]
    rw [Complex.exp_eq_exp_iff_exists_int] at hexp
    rcases hexp with ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have him := congr_arg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im,
      Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, add_zero, zero_add] at him
    push_cast
    linarith
  · rintro ⟨k, rfl⟩
    apply e2_ext
    · simp only [circPt, pt_zero, Real.cos_add_int_mul_two_pi]
    · simp only [circPt, pt_one, Real.sin_add_int_mul_two_pi]

lemma exists_angle_in_Ioo {θ φ : ℝ} (hne : circPt θ ≠ circPt φ) :
    ∃ φ' : ℝ, θ < φ' ∧ φ' < θ + 2 * Real.pi ∧ circPt φ' = circPt φ := by
  set t : ℝ := (φ - θ) / (2 * Real.pi)
  set k : ℤ := ⌊t⌋
  set φ' : ℝ := φ - k * (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hle : (k : ℝ) ≤ t := Int.floor_le t
  have hlt : t < (k : ℝ) + 1 := Int.lt_floor_add_one t
  have h1 : θ ≤ φ' := by
    have : (k : ℝ) * (2 * Real.pi) ≤ φ - θ := by
      have := mul_le_mul_of_nonneg_right hle (le_of_lt h2pi)
      rwa [div_mul_cancel₀ _ (ne_of_gt h2pi)] at this
    dsimp only [φ']; linarith
  have h2 : φ' < θ + 2 * Real.pi := by
    have : φ - θ < ((k : ℝ) + 1) * (2 * Real.pi) := by
      have := mul_lt_mul_of_pos_right hlt h2pi
      rwa [div_mul_cancel₀ _ (ne_of_gt h2pi)] at this
    dsimp only [φ']; linarith
  have heq : circPt φ' = circPt φ := by
    rw [circPt_eq_iff]
    exact ⟨k, by dsimp [φ']; ring⟩
  have h1' : θ < φ' := by
    rcases lt_or_eq_of_le h1 with h | h
    · exact h
    · exfalso; apply hne; rw [h, heq]
  exact ⟨φ', h1', h2, heq⟩

lemma line_circPt_eq (θ φ : ℝ) (hθφ : θ < φ) (hφ2 : φ < θ + 2 * Real.pi) (q : E2) :
    q ∈ line[ℝ, circPt θ, circPt φ] ↔
      q 0 * Real.cos ((θ + φ) / 2) + q 1 * Real.sin ((θ + φ) / 2) =
        Real.cos ((φ - θ) / 2) := by
  set α : ℝ := (θ + φ) / 2
  set β : ℝ := (φ - θ) / 2
  have hβ_pos : 0 < β := by dsimp [β]; linarith
  have hβ_lt : β < Real.pi := by dsimp [β]; linarith
  have hsin_pos : 0 < Real.sin β := Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt
  have hθ_eq : θ = α - β := by dsimp [α, β]; ring
  have hφ_eq : φ = α + β := by dsimp [α, β]; ring
  have hcs := Real.cos_sq_add_sin_sq α
  have hPθ : circPt θ 0 * Real.cos α + circPt θ 1 * Real.sin α = Real.cos β := by
    simp only [circPt, pt_zero, pt_one, hθ_eq, Real.cos_sub, Real.sin_sub]
    linear_combination Real.cos β * hcs
  have hPφ : circPt φ 0 * Real.cos α + circPt φ 1 * Real.sin α = Real.cos β := by
    simp only [circPt, pt_zero, pt_one, hφ_eq, Real.cos_add, Real.sin_add]
    linear_combination Real.cos β * hcs
  rw [mem_line_iff]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (1 - t) * hPθ + t * hPφ
  · intro hq
    set s : ℝ := -(q 0) * Real.sin α + q 1 * Real.cos α
    set t : ℝ := (s / Real.sin β + 1) / 2
    refine ⟨t, ?_⟩
    have h2t : (2 * t - 1) * Real.sin β = s := by
      dsimp only [t]
      field_simp [ne_of_gt hsin_pos]
      ring
    apply e2_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, circPt, pt_zero,
        hθ_eq, hφ_eq, Real.cos_sub, Real.cos_add]
      linear_combination -q 0 * hcs + Real.cos α * hq + Real.sin α * h2t
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, circPt, pt_one,
        hθ_eq, hφ_eq, Real.sin_sub, Real.sin_add]
      linear_combination -q 1 * hcs + Real.sin α * hq - Real.cos α * h2t

lemma unique_line_ECanon_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (α c : ℝ) :
    (∃! q : E2, q 0 * Real.cos α + q 1 * Real.sin α = c ∧ q ∈ ECanon a b) ↔
      c ^ 2 = a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2 := by
  set R2 : ℝ := a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2
  have hR2_pos : 0 < R2 := by
    have hcs := Real.cos_sq_add_sin_sq α
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    have hb2 : 0 < b ^ 2 := sq_pos_of_pos hb
    have hmin : 0 < min (a ^ 2) (b ^ 2) := lt_min ha2 hb2
    have hle1 : min (a ^ 2) (b ^ 2) * Real.cos α ^ 2 ≤ a ^ 2 * Real.cos α ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have hle2 : min (a ^ 2) (b ^ 2) * Real.sin α ^ 2 ≤ b ^ 2 * Real.sin α ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    dsimp only [R2]
    nlinarith
  set R : ℝ := Real.sqrt R2
  have hR_pos : 0 < R := Real.sqrt_pos.mpr hR2_pos
  have hR_sq : R ^ 2 = R2 := Real.sq_sqrt (le_of_lt hR2_pos)
  set ux : ℝ := a * Real.cos α / R
  set uy : ℝ := b * Real.sin α / R
  have hu_sq : ux ^ 2 + uy ^ 2 = 1 := by
    dsimp only [ux, uy]
    field_simp [ne_of_gt hR_pos]
    dsimp only [R2] at hR_sq
    linarith
  constructor
  · rintro ⟨q, ⟨hq_line, hq_ell⟩, hq_uniq⟩
    have hx_eq : (q 0 / a) * ux + (q 1 / b) * uy = c / R := by
      dsimp only [ux, uy]
      field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hR_pos]
      linarith
    have hq_sq : (q 0 / a) ^ 2 + (q 1 / b) ^ 2 = 1 := by
      have : (q 0) ^ 2 / a ^ 2 + (q 1) ^ 2 / b ^ 2 = 1 := hq_ell
      rw [div_pow, div_pow]; exact this
    have hc_le : c ^ 2 ≤ R2 := by
      have hcs : ((q 0 / a) * ux + (q 1 / b) * uy) ^ 2 ≤
          ((q 0 / a) ^ 2 + (q 1 / b) ^ 2) * (ux ^ 2 + uy ^ 2) := by
        nlinarith [sq_nonneg ((q 0 / a) * uy - (q 1 / b) * ux)]
      rw [hx_eq, hq_sq, hu_sq, mul_one, div_pow, hR_sq] at hcs
      exact (div_le_one hR2_pos).mp hcs
    rcases eq_or_lt_of_le hc_le with heq | hlt
    · exact heq
    · exfalso
      set s : ℝ := Real.sqrt (1 - (c / R) ^ 2)
      have hs_pos : 0 < s := by
        apply Real.sqrt_pos.mpr
        rw [div_pow, hR_sq]
        linarith [(div_lt_one hR2_pos).mpr hlt]
      have hs_sq : s ^ 2 = 1 - (c / R) ^ 2 := by
        apply Real.sq_sqrt
        rw [div_pow, hR_sq]
        linarith [(div_lt_one hR2_pos).mpr hlt]
      set q1 : E2 := pt (a * ((c / R) * ux + s * (-uy))) (b * ((c / R) * uy + s * ux))
      set q2 : E2 := pt (a * ((c / R) * ux - s * (-uy))) (b * ((c / R) * uy - s * ux))
      have hq1_line : q1 0 * Real.cos α + q1 1 * Real.sin α = c := by
        simp only [q1, pt_zero, pt_one, ux, uy]
        field_simp [ne_of_gt hR_pos]
        dsimp only [R2] at hR_sq
        linear_combination -c * hR_sq
      have hq2_line : q2 0 * Real.cos α + q2 1 * Real.sin α = c := by
        simp only [q2, pt_zero, pt_one, ux, uy]
        field_simp [ne_of_gt hR_pos]
        dsimp only [R2] at hR_sq
        linear_combination -c * hR_sq
      have hq1_ell : q1 ∈ ECanon a b := by
        show (q1 0) ^ 2 / a ^ 2 + (q1 1) ^ 2 / b ^ 2 = 1
        have hstep : (q1 0) ^ 2 / a ^ 2 + (q1 1) ^ 2 / b ^ 2 =
            ((c / R) * ux + s * (-uy)) ^ 2 + ((c / R) * uy + s * ux) ^ 2 := by
          simp only [q1, pt_zero, pt_one]; field_simp [ne_of_gt ha, ne_of_gt hb]
        rw [hstep]
        linear_combination ((c / R) ^ 2 + s ^ 2) * hu_sq + hs_sq
      have hq2_ell : q2 ∈ ECanon a b := by
        show (q2 0) ^ 2 / a ^ 2 + (q2 1) ^ 2 / b ^ 2 = 1
        have hstep : (q2 0) ^ 2 / a ^ 2 + (q2 1) ^ 2 / b ^ 2 =
            ((c / R) * ux - s * (-uy)) ^ 2 + ((c / R) * uy - s * ux) ^ 2 := by
          simp only [q2, pt_zero, pt_one]; field_simp [ne_of_gt ha, ne_of_gt hb]
        rw [hstep]
        linear_combination ((c / R) ^ 2 + s ^ 2) * hu_sq + hs_sq
      have h12 : q1 = q2 :=
        (hq_uniq q1 ⟨hq1_line, hq1_ell⟩).trans (hq_uniq q2 ⟨hq2_line, hq2_ell⟩).symm
      have h0 : q1 0 = q2 0 := congr_arg (fun p : E2 => p 0) h12
      have h1 : q1 1 = q2 1 := congr_arg (fun p : E2 => p 1) h12
      simp only [q1, q2, pt_zero, pt_one] at h0 h1
      have huy0 : uy = 0 := by
        have : 2 * a * s * uy = 0 := by linarith
        have h2as : 2 * a * s ≠ 0 := by positivity
        exact (mul_eq_zero.mp this).resolve_left h2as
      have hux0 : ux = 0 := by
        have : 2 * b * s * ux = 0 := by linarith
        have h2bs : 2 * b * s ≠ 0 := by positivity
        exact (mul_eq_zero.mp this).resolve_left h2bs
      rw [hux0, huy0] at hu_sq
      norm_num at hu_sq
  · intro hc2
    set q0 : E2 := pt (c * a ^ 2 * Real.cos α / R2) (c * b ^ 2 * Real.sin α / R2)
    refine ⟨q0, ⟨?_, ?_⟩, ?_⟩
    · simp only [q0, pt_zero, pt_one]
      field_simp [ne_of_gt hR2_pos]
      rfl
    · show (q0 0) ^ 2 / a ^ 2 + (q0 1) ^ 2 / b ^ 2 = 1
      have hstep : (q0 0) ^ 2 / a ^ 2 + (q0 1) ^ 2 / b ^ 2 =
          c ^ 2 * (a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2) / R2 ^ 2 := by
        simp only [q0, pt_zero, pt_one]
        field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hR2_pos]
      rw [hstep, show a ^ 2 * Real.cos α ^ 2 + b ^ 2 * Real.sin α ^ 2 = R2 from rfl,
        show c ^ 2 = R2 from hc2]
      field_simp [ne_of_gt hR2_pos]
    · intro q ⟨hq_line, hq_ell⟩
      have hq_sq : (q 0 / a) ^ 2 + (q 1 / b) ^ 2 = 1 := by
        have : (q 0) ^ 2 / a ^ 2 + (q 1) ^ 2 / b ^ 2 = 1 := hq_ell
        rw [div_pow, div_pow]; exact this
      have hdot : (q 0 / a) * ux + (q 1 / b) * uy = c / R := by
        dsimp only [ux, uy]
        field_simp [ne_of_gt ha, ne_of_gt hb, ne_of_gt hR_pos]
        linarith
      have hdiff : ((q 0 / a) - (c / R) * ux) ^ 2 + ((q 1 / b) - (c / R) * uy) ^ 2 = 0 := by
        have hcR : (c / R) ^ 2 = 1 := by rw [div_pow, hR_sq, hc2, div_self (ne_of_gt hR2_pos)]
        linear_combination hq_sq - 2 * (c / R) * hdot + (c / R) ^ 2 * hu_sq - hcR
      have hdx : q 0 / a = (c / R) * ux := by nlinarith
      have hdy : q 1 / b = (c / R) * uy := by nlinarith
      apply e2_ext
      · simp only [q0, pt_zero]
        have hq0 : q 0 = a * ((c / R) * ux) := by
          have := congr_arg (fun z => a * z) hdx
          simpa [mul_div_cancel₀ _ (ne_of_gt ha)] using this
        rw [hq0]; dsimp only [ux]
        have h1 : a * (c / R * (a * Real.cos α / R)) = c * a ^ 2 * Real.cos α / R ^ 2 := by
          field_simp [ne_of_gt hR_pos]
        rw [h1, hR_sq]
      · simp only [q0, pt_one]
        have hq1 : q 1 = b * ((c / R) * uy) := by
          have := congr_arg (fun z => b * z) hdy
          simpa [mul_div_cancel₀ _ (ne_of_gt hb)] using this
        rw [hq1]; dsimp only [uy]
        have h1 : b * (c / R * (b * Real.sin α / R)) = c * b ^ 2 * Real.sin α / R ^ 2 := by
          field_simp [ne_of_gt hR_pos]
        rw [h1, hR_sq]

noncomputable def pA (a b θ : ℝ) : ℝ := 1 - a ^ 2 * Real.cos θ ^ 2 - b ^ 2 * Real.sin θ ^ 2
noncomputable def pB (a b θ : ℝ) : ℝ := 2 * (a ^ 2 - b ^ 2) * Real.sin θ * Real.cos θ
noncomputable def pC (a b θ : ℝ) : ℝ := -(a ^ 2 * Real.sin θ ^ 2 + b ^ 2 * Real.cos θ ^ 2)

lemma pA_pos {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (θ : ℝ) :
    0 < pA a b θ := by
  dsimp only [pA]
  have hcs := Real.cos_sq_add_sin_sq θ
  have ha2 : a ^ 2 < 1 := by nlinarith
  have hb2 : b ^ 2 < 1 := by nlinarith
  have hmax : max (a ^ 2) (b ^ 2) < 1 := max_lt ha2 hb2
  have h1 : a ^ 2 * Real.cos θ ^ 2 ≤ max (a ^ 2) (b ^ 2) * Real.cos θ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  have h2 : b ^ 2 * Real.sin θ ^ 2 ≤ max (a ^ 2) (b ^ 2) * Real.sin θ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
  nlinarith

lemma pC_neg {a b : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (θ : ℝ) : pC a b θ < 0 := by
  dsimp only [pC]
  have hcs := Real.cos_sq_add_sin_sq θ
  have hmin : 0 < min (a ^ 2) (b ^ 2) := lt_min (sq_pos_of_pos ha0) (sq_pos_of_pos hb0)
  have h1 : min (a ^ 2) (b ^ 2) * Real.sin θ ^ 2 ≤ a ^ 2 * Real.sin θ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
  have h2 : min (a ^ 2) (b ^ 2) * Real.cos θ ^ 2 ≤ b ^ 2 * Real.cos θ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
  nlinarith

noncomputable def tPlus (a b θ : ℝ) : ℝ :=
  (-pB a b θ + Real.sqrt (pB a b θ ^ 2 - 4 * pA a b θ * pC a b θ)) / (2 * pA a b θ)

noncomputable def tMinus (a b θ : ℝ) : ℝ :=
  (-pB a b θ - Real.sqrt (pB a b θ ^ 2 - 4 * pA a b θ * pC a b θ)) / (2 * pA a b θ)

noncomputable def arccot (t : ℝ) : ℝ := Real.pi / 2 - Real.arctan t

lemma cot_arccot (t : ℝ) : Real.cos (arccot t) / Real.sin (arccot t) = t := by
  dsimp only [arccot]
  rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, ← Real.tan_eq_sin_div_cos, Real.tan_arctan]

lemma arccot_cot {u : ℝ} (hu0 : 0 < u) (hu1 : u < Real.pi) :
    arccot (Real.cos u / Real.sin u) = u := by
  dsimp only [arccot]
  have h1 : Real.cos u / Real.sin u = Real.tan (Real.pi / 2 - u) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
  rw [h1, Real.arctan_tan (by linarith) (by linarith)]
  ring

noncomputable def phiPlus (a b θ : ℝ) : ℝ := θ + 2 * arccot (tPlus a b θ)
noncomputable def phiMinus (a b θ : ℝ) : ℝ := θ + 2 * arccot (tMinus a b θ)

lemma tPlus_pos {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (θ : ℝ) :
    0 < tPlus a b θ := by
  have hA := pA_pos ha0 ha1 hb0 hb1 θ
  have hC := pC_neg ha0 hb0 θ
  have hΔ : pB a b θ ^ 2 < pB a b θ ^ 2 - 4 * pA a b θ * pC a b θ := by nlinarith
  have hrt : |pB a b θ| < Real.sqrt (pB a b θ ^ 2 - 4 * pA a b θ * pC a b θ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hΔ
  have : 0 < -pB a b θ + Real.sqrt (pB a b θ ^ 2 - 4 * pA a b θ * pC a b θ) := by
    linarith [neg_le_abs (pB a b θ), le_abs_self (pB a b θ)]
  exact div_pos this (by linarith)

lemma tMinus_neg {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (θ : ℝ) :
    tMinus a b θ < 0 := by
  have hA := pA_pos ha0 ha1 hb0 hb1 θ
  have hC := pC_neg ha0 hb0 θ
  have hΔ : pB a b θ ^ 2 < pB a b θ ^ 2 - 4 * pA a b θ * pC a b θ := by nlinarith
  have hrt : |pB a b θ| < Real.sqrt (pB a b θ ^ 2 - 4 * pA a b θ * pC a b θ) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hΔ
  have : -pB a b θ - Real.sqrt (pB a b θ ^ 2 - 4 * pA a b θ * pC a b θ) < 0 := by
    linarith [le_abs_self (pB a b θ), neg_le_abs (pB a b θ)]
  exact div_neg_of_neg_of_pos this (by linarith)

lemma phiPlus_mem_Ioo {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (θ : ℝ) :
    θ < phiPlus a b θ ∧ phiPlus a b θ < θ + Real.pi := by
  have ht := tPlus_pos ha0 ha1 hb0 hb1 θ
  have h1 : 0 < Real.arctan (tPlus a b θ) := by
    simpa [Real.arctan_zero] using Real.arctan_strictMono ht
  have h2 := Real.arctan_lt_pi_div_two (tPlus a b θ)
  dsimp only [phiPlus, arccot]
  constructor <;> linarith

lemma phiPlus_add_pi (a b θ : ℝ) : phiPlus a b (θ + Real.pi) = phiPlus a b θ + Real.pi := by
  have hpA : pA a b (θ + Real.pi) = pA a b θ := by simp [pA, Real.cos_add_pi, Real.sin_add_pi]
  have hpB : pB a b (θ + Real.pi) = pB a b θ := by simp [pB, Real.cos_add_pi, Real.sin_add_pi]
  have hpC : pC a b (θ + Real.pi) = pC a b θ := by simp [pC, Real.cos_add_pi, Real.sin_add_pi]
  simp only [phiPlus, tPlus, hpA, hpB, hpC]
  ring

lemma phiPlus_continuous {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    Continuous (phiPlus a b) := by
  have hpA : Continuous (pA a b) := by unfold pA; fun_prop
  have hpB : Continuous (pB a b) := by unfold pB; fun_prop
  have hpC : Continuous (pC a b) := by unfold pC; fun_prop
  have ht : Continuous (tPlus a b) := by
    unfold tPlus
    apply Continuous.div
    · exact hpB.neg.add (Real.continuous_sqrt.comp ((hpB.pow 2).sub ((continuous_const.mul hpA).mul hpC)))
    · exact continuous_const.mul hpA
    · intro θ; exact ne_of_gt (by linarith [pA_pos ha0 ha1 hb0 hb1 θ])
  have harc : Continuous arccot := continuous_const.sub Real.continuous_arctan
  exact continuous_id.add (continuous_const.mul (harc.comp ht))

lemma tangent_iff_phi {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    {θ φ : ℝ} (h1 : θ < φ) (h2 : φ < θ + 2 * Real.pi) :
    (∃! q : E2, q ∈ line[ℝ, circPt θ, circPt φ] ∧ q ∈ ECanon a b) ↔
      φ = phiPlus a b θ ∨ φ = phiMinus a b θ := by
  have heq1 : (∃! q : E2, q ∈ line[ℝ, circPt θ, circPt φ] ∧ q ∈ ECanon a b) ↔
      Real.cos ((φ - θ) / 2) ^ 2 =
        a ^ 2 * Real.cos ((θ + φ) / 2) ^ 2 + b ^ 2 * Real.sin ((θ + φ) / 2) ^ 2 := by
    have hiff : ∀ q : E2, (q ∈ line[ℝ, circPt θ, circPt φ] ∧ q ∈ ECanon a b) ↔
        (q 0 * Real.cos ((θ + φ) / 2) + q 1 * Real.sin ((θ + φ) / 2) = Real.cos ((φ - θ) / 2) ∧
          q ∈ ECanon a b) := fun q => and_congr_left (fun _ => line_circPt_eq θ φ h1 h2 q)
    simp_rw [hiff]
    exact unique_line_ECanon_iff ha0 hb0 ((θ + φ) / 2) (Real.cos ((φ - θ) / 2))
  rw [heq1]
  set u : ℝ := (φ - θ) / 2
  have hu0 : 0 < u := by dsimp [u]; linarith
  have hu1 : u < Real.pi := by dsimp [u]; linarith
  have hsu : 0 < Real.sin u := Real.sin_pos_of_pos_of_lt_pi hu0 hu1
  have hsu_ne : Real.sin u ≠ 0 := ne_of_gt hsu
  set t : ℝ := Real.cos u / Real.sin u
  have hquad_iff : Real.cos u ^ 2 = a ^ 2 * Real.cos (θ + u) ^ 2 + b ^ 2 * Real.sin (θ + u) ^ 2 ↔
      pA a b θ * t ^ 2 + pB a b θ * t + pC a b θ = 0 := by
    rw [Real.cos_add θ u, Real.sin_add θ u]
    have hmul : (pA a b θ * t ^ 2 + pB a b θ * t + pC a b θ) * Real.sin u ^ 2 =
        Real.cos u ^ 2 - (a ^ 2 * (Real.cos θ * Real.cos u - Real.sin θ * Real.sin u) ^ 2 +
          b ^ 2 * (Real.sin θ * Real.cos u + Real.cos θ * Real.sin u) ^ 2) := by
      dsimp only [pA, pB, pC, t]
      field_simp [hsu_ne]
      ring
    constructor
    · intro h
      have : (pA a b θ * t ^ 2 + pB a b θ * t + pC a b θ) * Real.sin u ^ 2 = 0 := by
        rw [hmul, h, sub_self]
      exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero 2 hsu_ne)
    · intro h
      rw [h, zero_mul] at hmul
      linarith
  have hsum : (θ + φ) / 2 = θ + u := by dsimp [u]; ring
  rw [hsum, hquad_iff]
  have hA := pA_pos ha0 ha1 hb0 hb1 θ
  have hC := pC_neg ha0 hb0 θ
  have hΔ_nn : 0 ≤ pB a b θ ^ 2 - 4 * pA a b θ * pC a b θ := by nlinarith
  have hroots : pA a b θ * t ^ 2 + pB a b θ * t + pC a b θ = 0 ↔
      t = tPlus a b θ ∨ t = tMinus a b θ := by
    have hfac : pA a b θ * (t - tPlus a b θ) * (t - tMinus a b θ) =
        pA a b θ * t ^ 2 + pB a b θ * t + pC a b θ := by
      have hsq := Real.sq_sqrt hΔ_nn
      calc pA a b θ * (t - tPlus a b θ) * (t - tMinus a b θ)
          = ((2 * pA a b θ * t + pB a b θ) ^ 2 -
              Real.sqrt (pB a b θ ^ 2 - 4 * pA a b θ * pC a b θ) ^ 2) / (4 * pA a b θ) := by
            dsimp only [tPlus, tMinus]; field_simp [ne_of_gt hA]; ring
        _ = ((2 * pA a b θ * t + pB a b θ) ^ 2 -
              (pB a b θ ^ 2 - 4 * pA a b θ * pC a b θ)) / (4 * pA a b θ) := by rw [hsq]
        _ = pA a b θ * t ^ 2 + pB a b θ * t + pC a b θ := by field_simp [ne_of_gt hA]; ring
    rw [← hfac]
    constructor
    · intro h
      rcases mul_eq_zero.mp h with h1' | h2'
      · rcases mul_eq_zero.mp h1' with hA0 | ht1
        · exact absurd hA0 (ne_of_gt hA)
        · exact Or.inl (sub_eq_zero.mp ht1)
      · exact Or.inr (sub_eq_zero.mp h2')
    · rintro (ht | ht) <;> rw [ht] <;> ring
  rw [hroots]
  have hφ_eq : φ = θ + 2 * u := by dsimp [u]; ring
  constructor
  · rintro (ht | ht)
    · left
      rw [hφ_eq, phiPlus, ← ht, arccot_cot hu0 hu1]
    · right
      rw [hφ_eq, phiMinus, ← ht, arccot_cot hu0 hu1]
  · rintro (rfl | rfl)
    · left
      have hu' : u = arccot (tPlus a b θ) := by dsimp [u, phiPlus]; ring
      rw [show t = Real.cos u / Real.sin u from rfl, hu', cot_arccot]
    · right
      have hu' : u = arccot (tMinus a b θ) := by dsimp [u, phiMinus]; ring
      rw [show t = Real.cos u / Real.sin u from rfl, hu', cot_arccot]

lemma phiMinus_phiPlus {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) (θ : ℝ) :
    phiMinus a b (phiPlus a b θ) = θ + 2 * Real.pi := by
  set φ := phiPlus a b θ
  have hφ := phiPlus_mem_Ioo ha0 ha1 hb0 hb1 θ
  have htan : ∃! q : E2, q ∈ line[ℝ, circPt θ, circPt φ] ∧ q ∈ ECanon a b :=
    (tangent_iff_phi ha0 ha1 hb0 hb1 hφ.1 (by linarith)).mpr (Or.inl rfl)
  have hline_swap : line[ℝ, circPt φ, circPt (θ + 2 * Real.pi)] = line[ℝ, circPt θ, circPt φ] := by
    have h2pi : circPt (θ + 2 * Real.pi) = circPt θ := by
      rw [circPt_eq_iff]; exact ⟨-1, by ring⟩
    rw [h2pi, Set.pair_comm]
  have htan2 : ∃! q : E2, q ∈ line[ℝ, circPt φ, circPt (θ + 2 * Real.pi)] ∧ q ∈ ECanon a b := by
    rw [hline_swap]; exact htan
  have hcases := (tangent_iff_phi ha0 ha1 hb0 hb1 (by linarith : φ < θ + 2 * Real.pi)
    (by linarith : θ + 2 * Real.pi < φ + 2 * Real.pi)).mp htan2
  rcases hcases with h | h
  · exfalso
    have hpp := phiPlus_mem_Ioo ha0 ha1 hb0 hb1 φ
    linarith
  · exact h.symm

lemma phiPlus_strictMono {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    StrictMono (phiPlus a b) := by
  have hinj : Function.Injective (phiPlus a b) := by
    intro θ₁ θ₂ h
    have := congr_arg (phiMinus a b) h
    rw [phiMinus_phiPlus ha0 ha1 hb0 hb1, phiMinus_phiPlus ha0 ha1 hb0 hb1] at this
    linarith
  have hcont := phiPlus_continuous ha0 ha1 hb0 hb1
  intro x y hxy
  by_contra hle
  push Not at hle
  have hlt : phiPlus a b y < phiPlus a b x :=
    lt_of_le_of_ne hle (fun heq => ne_of_lt hxy (hinj heq.symm))
  -- Continuous g(t) = phiPlus((1-t)*0 + t*x) - phiPlus((1-t)*π + t*y) has g(0) = -π < 0, g(1) > 0
  let g : ℝ → ℝ := fun t => phiPlus a b (t * x) - phiPlus a b ((1 - t) * Real.pi + t * y)
  have hg_cont : Continuous g := by
    dsimp only [g]
    exact (hcont.comp (by fun_prop)).sub (hcont.comp (by fun_prop))
  have hg0 : g 0 < 0 := by
    dsimp only [g]
    have hpi := phiPlus_add_pi a b 0
    simp only [zero_mul, sub_zero, one_mul, add_zero, zero_add] at hpi ⊢
    rw [hpi]
    linarith [Real.pi_pos]
  have hg1 : 0 < g 1 := by
    dsimp only [g]
    simp only [one_mul, sub_self, zero_mul, zero_add]
    linarith
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g 0) (g 1) := ⟨le_of_lt hg0, le_of_lt hg1⟩
  rcases intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hg_cont.continuousOn h0_mem with
    ⟨t, ⟨ht0, ht1⟩, hgt⟩
  have heq_in : t * x = (1 - t) * Real.pi + t * y := hinj (sub_eq_zero.mp hgt)
  have hlt_in : t * x < (1 - t) * Real.pi + t * y := by
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · simp [Real.pi_pos]
    · have h1 : 0 ≤ (1 - t) * Real.pi := mul_nonneg (by linarith) (le_of_lt Real.pi_pos)
      have h2 : t * x < t * y := mul_lt_mul_of_pos_left hxy ht_pos
      linarith
  linarith

lemma phiPlus_iterate_add_pi (a b : ℝ) (n : ℕ) (θ : ℝ) :
    (phiPlus a b)^[n] (θ + Real.pi) = (phiPlus a b)^[n] θ + Real.pi := by
  induction n generalizing θ with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply, phiPlus_add_pi, ih]

lemma phiPlus_iterate_add_zmul_pi (a b : ℝ) (n : ℕ) (k : ℤ) (θ : ℝ) :
    (phiPlus a b)^[n] (θ + k * Real.pi) = (phiPlus a b)^[n] θ + k * Real.pi := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    push_cast
    have h1 : θ + ((m : ℝ) + 1) * Real.pi = (θ + (m : ℝ) * Real.pi) + Real.pi := by ring
    rw [h1, phiPlus_iterate_add_pi]
    push_cast at ih
    rw [ih]; ring
  | pred m ih =>
    push_cast at ih ⊢
    have h1 := phiPlus_iterate_add_pi a b n (θ + (-(m : ℝ) - 1) * Real.pi)
    have h2 : θ + (-(m : ℝ) - 1) * Real.pi + Real.pi = θ + (-(m : ℝ)) * Real.pi := by ring
    rw [h2, ih] at h1
    linarith

lemma canonical_octagon_antipodal {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    {C : ZMod 8 → E2} (hC_inj : C.Injective)
    (hC_sph : ∀ i, C i ∈ Metric.sphere (0 : E2) 1)
    (hC_tan : ∀ i, ∃! q, q ∈ line[ℝ, C i, C (i + 1)] ∧ q ∈ ECanon a b) :
    ∀ i : ZMod 8, C (i + 4) = -(C i) := by
  have hforward : ∀ (D : ZMod 8 → E2), D.Injective →
      (∀ i, D i ∈ Metric.sphere (0 : E2) 1) →
      (∀ i, ∃! q, q ∈ line[ℝ, D i, D (i + 1)] ∧ q ∈ ECanon a b) →
      ∀ (θ0 : ℝ), circPt θ0 = D 0 → circPt (phiPlus a b θ0) = D 1 →
      ∀ i : ZMod 8, D (i + 4) = -(D i) := by
    intro D hD_inj hD_sph hD_tan θ0 hθ0 hθ1
    have hiter : ∀ n : ℕ, circPt ((phiPlus a b)^[n] θ0) = D (n : ZMod 8) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        match n with
        | 0 => simpa using hθ0
        | 1 => simpa using hθ1
        | m + 2 =>
          have hm0 := ih m (by omega)
          have hm1 := ih (m + 1) (by omega)
          set θm := (phiPlus a b)^[m] θ0
          set θm1 := (phiPlus a b)^[m + 1] θ0
          have hθm1_eq : θm1 = phiPlus a b θm := by
            simp [θm1, θm, Function.iterate_succ_apply']
          have hne : D ((m + 1 : ℕ) : ZMod 8) ≠ D ((m + 2 : ℕ) : ZMod 8) := by
            intro heq
            have hmod := hD_inj heq
            have h10 : (0 : ZMod 8) = 2 - 1 := by
              have hsub := congr_arg (fun x => x - ((m + 1 : ℕ) : ZMod 8)) hmod
              push_cast at hsub
              simpa [add_assoc] using hsub
            exact (by decide : (0 : ZMod 8) ≠ 2 - 1) h10
          rcases exists_angle_of_sphere (hD_sph ((m + 2 : ℕ) : ZMod 8)) with ⟨ψ0, hψ0⟩
          have hne' : circPt θm1 ≠ circPt ψ0 := by rw [hm1, hψ0]; exact hne
          rcases exists_angle_in_Ioo hne' with ⟨ψ, hψ1, hψ2, hψeq⟩
          have htan_step : ∃! q, q ∈ line[ℝ, circPt θm1, circPt ψ] ∧ q ∈ ECanon a b := by
            rw [hm1, hψeq, hψ0]
            have hcast : (((m + 1 : ℕ) : ZMod 8) + 1) = ((m + 2 : ℕ) : ZMod 8) := by push_cast; ring
            rw [← hcast]
            exact hD_tan ((m + 1 : ℕ) : ZMod 8)
          rcases (tangent_iff_phi ha0 ha1 hb0 hb1 hψ1 hψ2).mp htan_step with hpos | hneg
          · have : (phiPlus a b)^[m + 2] θ0 = phiPlus a b θm1 := by
              simp [θm1, Function.iterate_succ_apply']
            rw [this, ← hpos, hψeq, hψ0]
          · exfalso
            have hback : ψ = θm + 2 * Real.pi := by
              rw [hneg, hθm1_eq, phiMinus_phiPlus ha0 ha1 hb0 hb1]
            have hDm2 : D ((m + 2 : ℕ) : ZMod 8) = D (m : ZMod 8) := by
              rw [← hψ0, ← hψeq, hback, ← hm0]
              rw [circPt_eq_iff]; exact ⟨-1, by ring⟩
            have hmod := hD_inj hDm2
            have h20 : (2 : ZMod 8) = 0 := by
              have hsub := congr_arg (fun x => x - (m : ZMod 8)) hmod
              push_cast at hsub
              simpa using hsub
            exact (by decide : (2 : ZMod 8) ≠ 0) h20
    have h8 : circPt ((phiPlus a b)^[8] θ0) = circPt θ0 := by
      rw [hiter 8, hθ0]
      have : ((8 : ℕ) : ZMod 8) = 0 := by decide
      rw [this]
    rcases (circPt_eq_iff _ _).mp h8.symm with ⟨k, hk⟩
    let G : ℝ → ℝ := fun θ => (phiPlus a b)^[4] θ - k * Real.pi
    have hG_mono : StrictMono G := by
      have h4 : StrictMono ((phiPlus a b)^[4]) :=
        (phiPlus_strictMono ha0 ha1 hb0 hb1).iterate 4
      intro x y hxy
      dsimp only [G]
      linarith [h4 hxy]
    have hGG : G (G θ0) = θ0 := by
      dsimp only [G]
      have hshift : (phiPlus a b)^[4] ((phiPlus a b)^[4] θ0 - k * Real.pi) =
          (phiPlus a b)^[4] ((phiPlus a b)^[4] θ0) + (-k : ℤ) * Real.pi := by
        have := phiPlus_iterate_add_zmul_pi a b 4 (-k) ((phiPlus a b)^[4] θ0)
        simpa [sub_eq_add_neg] using this
      rw [hshift]
      have hcomp : (phiPlus a b)^[4] ((phiPlus a b)^[4] θ0) = (phiPlus a b)^[8] θ0 := by
        rw [← Function.iterate_add_apply]
      rw [hcomp, hk]
      push_cast; ring
    have hG_fix : G θ0 = θ0 := by
      rcases lt_trichotomy (G θ0) θ0 with hlt | heq | hgt
      · exfalso; have := hG_mono hlt; linarith
      · exact heq
      · exfalso; have := hG_mono hgt; linarith
    have h4_eq : (phiPlus a b)^[4] θ0 = θ0 + k * Real.pi := by
      dsimp only [G] at hG_fix; linarith
    have hk_odd : Odd k := by
      by_contra heven
      rw [Int.not_odd_iff_even] at heven
      rcases heven with ⟨m, rfl⟩
      have hD4 : D (4 : ZMod 8) = D 0 := by
        have := hiter 4
        have hcast : ((4 : ℕ) : ZMod 8) = 4 := rfl
        rw [hcast] at this
        rw [← this, h4_eq, ← hθ0, circPt_eq_iff]
        exact ⟨-m, by push_cast; ring⟩
      have : (4 : ZMod 8) = 0 := hD_inj hD4
      exact (by decide : (4 : ZMod 8) ≠ 0) this
    rcases hk_odd with ⟨m, rfl⟩
    intro i
    set n : ℕ := i.val
    have hn : (n : ZMod 8) = i := ZMod.natCast_zmod_val i
    have hn4 : ((n + 4 : ℕ) : ZMod 8) = i + 4 := by push_cast; rw [hn]
    rw [← hn4, ← hn, ← hiter (n + 4), ← hiter n]
    have hiter_add : (phiPlus a b)^[n + 4] θ0 = (phiPlus a b)^[n] θ0 + (2 * m + 1 : ℤ) * Real.pi := by
      rw [Function.iterate_add_apply, h4_eq, phiPlus_iterate_add_zmul_pi]
    rw [hiter_add]
    have hshift2 : (phiPlus a b)^[n] θ0 + ((2 * m + 1 : ℤ) : ℝ) * Real.pi =
        ((phiPlus a b)^[n] θ0 + Real.pi) + m * (2 * Real.pi) := by push_cast; ring
    rw [hshift2]
    apply e2_ext
    · simp only [circPt, pt_zero, PiLp.neg_apply, Real.cos_add_int_mul_two_pi, Real.cos_add_pi]
    · simp only [circPt, pt_one, PiLp.neg_apply, Real.sin_add_int_mul_two_pi, Real.sin_add_pi]
  rcases exists_angle_of_sphere (hC_sph 0) with ⟨θ0, hθ0⟩
  rcases exists_angle_of_sphere (hC_sph 1) with ⟨ψ0, hψ0⟩
  have hne01 : circPt θ0 ≠ circPt ψ0 := by
    rw [hθ0, hψ0]
    intro heq
    exact (by decide : (0 : ZMod 8) ≠ 1) (hC_inj heq)
  rcases exists_angle_in_Ioo hne01 with ⟨ψ, hψ1, hψ2, hψeq⟩
  have htan0 : ∃! q, q ∈ line[ℝ, circPt θ0, circPt ψ] ∧ q ∈ ECanon a b := by
    rw [hθ0, hψeq, hψ0]
    simpa using hC_tan 0
  rcases (tangent_iff_phi ha0 ha1 hb0 hb1 hψ1 hψ2).mp htan0 with hpos | hneg
  · exact hforward C hC_inj hC_sph hC_tan θ0 hθ0 (by rw [← hpos, hψeq, hψ0])
  · let D : ZMod 8 → E2 := fun i => C (-i)
    have hD_inj : D.Injective := fun i j h => neg_injective (hC_inj h)
    have hD_sph : ∀ i, D i ∈ Metric.sphere (0 : E2) 1 := fun i => hC_sph (-i)
    have hD_tan : ∀ i, ∃! q, q ∈ line[ℝ, D i, D (i + 1)] ∧ q ∈ ECanon a b := by
      intro i
      have hpair : line[ℝ, C (-i), C (-(i + 1))] = line[ℝ, C (-(i + 1)), C (-(i + 1) + 1)] := by
        have h1 : -(i + 1) + 1 = -i := by ring
        rw [h1, Set.pair_comm]
      dsimp only [D]
      rw [hpair]
      exact hC_tan (-(i + 1))
    rcases exists_angle_of_sphere (hD_sph 1) with ⟨η0, hη0⟩
    have hne_d : circPt θ0 ≠ circPt η0 := by
      rw [hθ0, hη0]
      intro heq
      exact (by decide : (0 : ZMod 8) ≠ -1) (hC_inj heq)
    rcases exists_angle_in_Ioo hne_d with ⟨η, hη1, hη2, hηeq⟩
    have htan_d : ∃! q, q ∈ line[ℝ, circPt θ0, circPt η] ∧ q ∈ ECanon a b := by
      rw [hθ0, hηeq, hη0]
      simpa [D] using hD_tan 0
    rcases (tangent_iff_phi ha0 ha1 hb0 hb1 hη1 hη2).mp htan_d with hpos' | hneg'
    · have hD_anti := hforward D hD_inj hD_sph hD_tan θ0 (by simpa [D] using hθ0)
        (by rw [← hpos', hηeq, hη0])
      intro i
      have := hD_anti (-i)
      have h4 : -i + 4 = -(i + 4) := by
        have h8 : (4 : ZMod 8) = -4 := by decide
        calc -i + 4 = -i + (-4) := by rw [← h8]
          _ = -(i + 4) := by ring
      dsimp only [D] at this
      rw [h4, neg_neg, neg_neg] at this
      exact this
    · exfalso
      have hC1_eq : C (-1) = C 1 := by
        have hD1 : D 1 = C (-1) := rfl
        rw [← hD1, ← hη0, ← hηeq, hneg', ← hneg, hψeq, hψ0]
      exact (by decide : (-1 : ZMod 8) ≠ 1) (hC_inj hC1_eq)

/-! ### Section 5: Projective transport and main theorem -/

lemma proj_map_line (L : V3 → V3)
    (hL_add : ∀ u v : V3, L (vadd3 u v) = vadd3 (L u) (L v))
    (hL_smul : ∀ (c : ℝ) (u : V3), L (smul3 c u) = smul3 c (L u))
    (hL_z : ∀ p : E2, p ∈ Metric.closedBall (0 : E2) 1 → 0 < (L ⟨p 0, p 1, 1⟩).z)
    {u v p : E2}
    (hu : u ∈ Metric.closedBall (0 : E2) 1) (hv : v ∈ Metric.closedBall (0 : E2) 1)
    (hp : p ∈ Metric.closedBall (0 : E2) 1) (hp_line : p ∈ line[ℝ, u, v]) :
    (let w := L ⟨p 0, p 1, 1⟩; pt (w.x / w.z) (w.y / w.z)) ∈
      line[ℝ, (let w := L ⟨u 0, u 1, 1⟩; pt (w.x / w.z) (w.y / w.z)),
              (let w := L ⟨v 0, v 1, 1⟩; pt (w.x / w.z) (w.y / w.z))] := by
  rcases (mem_line_iff u v p).mp hp_line with ⟨t, rfl⟩
  set wu := L ⟨u 0, u 1, 1⟩
  set wv := L ⟨v 0, v 1, 1⟩
  set wp := L ⟨((1 - t) • u + t • v) 0, ((1 - t) • u + t • v) 1, 1⟩
  have hzu : wu.z ≠ 0 := ne_of_gt (hL_z u hu)
  have hzv : wv.z ≠ 0 := ne_of_gt (hL_z v hv)
  have hzp : wp.z ≠ 0 := ne_of_gt (hL_z _ hp)
  have hwp_eq : wp = vadd3 (smul3 (1 - t) wu) (smul3 t wv) := by
    dsimp only [wp, wu, wv]
    rw [← hL_smul, ← hL_smul, ← hL_add]
    congr 1
    apply v3_ext
    · simp [vadd3, smul3]
    · simp [vadd3, smul3]
    · simp [vadd3, smul3]
  rw [mem_line_iff]
  refine ⟨t * wv.z / wp.z, ?_⟩
  have hsum : (1 - t) * wu.z + t * wv.z = wp.z := by
    have := congr_arg V3.z hwp_eq
    simpa [vadd3, smul3] using this.symm
  have h1mt : 1 - t * wv.z / wp.z = (1 - t) * wu.z / wp.z := by
    field_simp [hzp]; linarith [hsum]
  rw [h1mt]
  apply e2_ext
  · have hx := congr_arg V3.x hwp_eq
    simp only [vadd3, smul3] at hx
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_zero]
    change wp.x / wp.z = (1 - t) * wu.z / wp.z * (wu.x / wu.z) + t * wv.z / wp.z * (wv.x / wv.z)
    rw [hx]; field_simp [hzu, hzv, hzp]
  · have hy := congr_arg V3.y hwp_eq
    simp only [vadd3, smul3] at hy
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt_one]
    change wp.y / wp.z = (1 - t) * wu.z / wp.z * (wu.y / wu.z) + t * wv.z / wp.z * (wv.y / wv.z)
    rw [hy]; field_simp [hzu, hzv, hzp]

lemma main_unit_circle {g : E2 ≃ᵃ[ℝ] E2} {A : ZMod 8 → E2}
    (hA_inj : A.Injective)
    (hA_sph : ∀ i, A i ∈ Metric.sphere (0 : E2) 1)
    (hg_sub : g '' Metric.sphere (0 : E2) 1 ⊆ convexHull ℝ (Set.range A))
    (htan : ∀ i, ∃! p, p ∈ line[ℝ, A i, A (i + 1)] ∧ p ∈ g '' Metric.sphere (0 : E2) 1) :
    ∃ O : E2, ∀ i : ZMod 8, O ∈ line[ℝ, A i, A (i + 4)] := by
  have hg_ball := inner_ellipse_subset_ball hA_inj hA_sph hg_sub htan
  rcases exists_lorentz_diag hg_ball with
    ⟨e1, e2, e3, a, b, ha0, ha1, hb0, hb1, he3_z,
      he1_J, he2_J, he3_J, he1_e2, he1_e3, he2_e3, hz_sum, hP_Pinv, hB_diag, hμ_pos⟩
  set h := g.symm
  let P : V3 → V3 := fun u => vadd3 (vadd3 (smul3 u.x e1) (smul3 u.y e2)) (smul3 u.z e3)
  let Pinv : V3 → V3 := fun v => ⟨J v e1, J v e2, -(J v e3)⟩
  have hJP : ∀ u v : V3, J (P u) (P v) = J u v := by
    intro u v
    simp only [J, P, vadd3, smul3]
    have h11 : e1.x * e1.x + e1.y * e1.y - e1.z * e1.z = 1 := he1_J
    have h22 : e2.x * e2.x + e2.y * e2.y - e2.z * e2.z = 1 := he2_J
    have h33 : e3.x * e3.x + e3.y * e3.y - e3.z * e3.z = -1 := he3_J
    have h12 : e1.x * e2.x + e1.y * e2.y - e1.z * e2.z = 0 := he1_e2
    have h13 : e1.x * e3.x + e1.y * e3.y - e1.z * e3.z = 0 := he1_e3
    have h23 : e2.x * e3.x + e2.y * e3.y - e2.z * e3.z = 0 := he2_e3
    linear_combination (u.x * v.x) * h11 + (u.y * v.y) * h22 + (u.z * v.z) * h33 +
      (u.x * v.y + u.y * v.x) * h12 + (u.x * v.z + u.z * v.x) * h13 + (u.y * v.z + u.z * v.y) * h23
  have hPinv_P : ∀ u : V3, Pinv (P u) = u := by
    intro u
    have h1 : J (P u) e1 = u.x := by
      have := hJP u ⟨1, 0, 0⟩
      have hPe1 : P ⟨1, 0, 0⟩ = e1 := by apply v3_ext <;> simp [P, vadd3, smul3]
      rw [hPe1] at this; simpa [J] using this
    have h2 : J (P u) e2 = u.y := by
      have := hJP u ⟨0, 1, 0⟩
      have hPe2 : P ⟨0, 1, 0⟩ = e2 := by apply v3_ext <;> simp [P, vadd3, smul3]
      rw [hPe2] at this; simpa [J] using this
    have h3 : -(J (P u) e3) = u.z := by
      have := hJP u ⟨0, 0, 1⟩
      have hPe3 : P ⟨0, 0, 1⟩ = e3 := by apply v3_ext <;> simp [P, vadd3, smul3]
      rw [hPe3] at this
      have hJu : J u ⟨0, 0, 1⟩ = -u.z := by simp [J]
      linarith
    exact v3_ext h1 h2 h3
  have hP_Pinv' : ∀ v : V3, P (Pinv v) = v := hP_Pinv
  have hJPinv : ∀ u v : V3, J (Pinv u) (Pinv v) = J u v := by
    intro u v
    rw [← hJP (Pinv u) (Pinv v), hP_Pinv', hP_Pinv']
  have hPinv_z_pos : ∀ p : E2, p ∈ Metric.closedBall (0 : E2) 1 → 0 < (Pinv ⟨p 0, p 1, 1⟩).z := by
    intro p hp
    have hp2 : (p 0) ^ 2 + (p 1) ^ 2 ≤ 1 := (mem_closedBall_iff_sq p).mp hp
    have he3_sq : e3.x ^ 2 + e3.y ^ 2 = e3.z ^ 2 - 1 := by
      have : e3.x * e3.x + e3.y * e3.y - e3.z * e3.z = -1 := he3_J; linarith
    have hcs : (p 0 * e3.x + p 1 * e3.y) ^ 2 ≤ ((p 0) ^ 2 + (p 1) ^ 2) * (e3.x ^ 2 + e3.y ^ 2) := by
      nlinarith [sq_nonneg (p 0 * e3.y - p 1 * e3.x)]
    have hlt : (p 0 * e3.x + p 1 * e3.y) ^ 2 < e3.z ^ 2 := by
      have hnn : 0 ≤ e3.x ^ 2 + e3.y ^ 2 := by positivity
      nlinarith
    have hval : (Pinv ⟨p 0, p 1, 1⟩).z = e3.z - (p 0 * e3.x + p 1 * e3.y) := by
      simp [Pinv, J]
    rw [hval]
    nlinarith
  have hP_z_pos : ∀ q : E2, q ∈ Metric.closedBall (0 : E2) 1 → 0 < (P ⟨q 0, q 1, 1⟩).z := by
    intro q hq
    have hq2 : (q 0) ^ 2 + (q 1) ^ 2 ≤ 1 := (mem_closedBall_iff_sq q).mp hq
    have hcs : (q 0 * e1.z + q 1 * e2.z) ^ 2 ≤ ((q 0) ^ 2 + (q 1) ^ 2) * (e1.z ^ 2 + e2.z ^ 2) := by
      nlinarith [sq_nonneg (q 0 * e2.z - q 1 * e1.z)]
    have hlt : (q 0 * e1.z + q 1 * e2.z) ^ 2 < e3.z ^ 2 := by
      have hnn : 0 ≤ e1.z ^ 2 + e2.z ^ 2 := by positivity
      nlinarith [hz_sum]
    have hval : (P ⟨q 0, q 1, 1⟩).z = q 0 * e1.z + q 1 * e2.z + e3.z := by
      simp [P, vadd3, smul3]
    rw [hval]
    nlinarith
  let Φ : E2 → E2 := fun p => let w := Pinv ⟨p 0, p 1, 1⟩; pt (w.x / w.z) (w.y / w.z)
  let Ψ : E2 → E2 := fun q => let v := P ⟨q 0, q 1, 1⟩; pt (v.x / v.z) (v.y / v.z)
  have hP_smul : ∀ (c : ℝ) (u : V3), P (smul3 c u) = smul3 c (P u) := fun c u =>
    v3_ext (by simp [P, vadd3, smul3]; ring) (by simp [P, vadd3, smul3]; ring) (by simp [P, vadd3, smul3]; ring)
  have hPinv_smul : ∀ (c : ℝ) (v : V3), Pinv (smul3 c v) = smul3 c (Pinv v) := fun c v =>
    v3_ext (by simp [Pinv, J, smul3]; ring) (by simp [Pinv, J, smul3]; ring) (by simp [Pinv, J, smul3]; ring)
  have hP_add : ∀ u v : V3, P (vadd3 u v) = vadd3 (P u) (P v) := fun u v =>
    v3_ext (by simp [P, vadd3, smul3]; ring) (by simp [P, vadd3, smul3]; ring) (by simp [P, vadd3, smul3]; ring)
  have hPinv_add : ∀ u v : V3, Pinv (vadd3 u v) = vadd3 (Pinv u) (Pinv v) := fun u v =>
    v3_ext (by simp [Pinv, J, vadd3]; ring) (by simp [Pinv, J, vadd3]; ring) (by simp [Pinv, J, vadd3]; ring)
  have hΨΦ : ∀ p, p ∈ Metric.closedBall (0 : E2) 1 → Ψ (Φ p) = p := by
    intro p hp
    have hz := ne_of_gt (hPinv_z_pos p hp)
    set w := Pinv ⟨p 0, p 1, 1⟩
    have hlift : (⟨Φ p 0, Φ p 1, 1⟩ : V3) = smul3 w.z⁻¹ w :=
      v3_ext (by simp [Φ, smul3, div_eq_inv_mul]; rfl) (by simp [Φ, smul3, div_eq_inv_mul]; rfl)
        (by simp [smul3, inv_mul_cancel₀ hz])
    have hPeq : P ⟨Φ p 0, Φ p 1, 1⟩ = smul3 w.z⁻¹ ⟨p 0, p 1, 1⟩ := by
      rw [hlift, hP_smul, hP_Pinv']
    apply e2_ext <;> simp only [Ψ, hPeq, smul3, pt_zero, pt_one]
    · field_simp [hz]
    · field_simp [hz]
  have hΦΨ : ∀ q, q ∈ Metric.closedBall (0 : E2) 1 → Φ (Ψ q) = q := by
    intro q hq
    have hz := ne_of_gt (hP_z_pos q hq)
    set v := P ⟨q 0, q 1, 1⟩
    have hlift : (⟨Ψ q 0, Ψ q 1, 1⟩ : V3) = smul3 v.z⁻¹ v :=
      v3_ext (by simp [Ψ, smul3, div_eq_inv_mul]; rfl) (by simp [Ψ, smul3, div_eq_inv_mul]; rfl)
        (by simp [smul3, inv_mul_cancel₀ hz])
    have hPeq : Pinv ⟨Ψ q 0, Ψ q 1, 1⟩ = smul3 v.z⁻¹ ⟨q 0, q 1, 1⟩ := by
      rw [hlift, hPinv_smul, hPinv_P]
    apply e2_ext <;> simp only [Φ, hPeq, smul3, pt_zero, pt_one]
    · field_simp [hz]
    · field_simp [hz]
  have hΦ_sph : ∀ p, p ∈ Metric.sphere (0 : E2) 1 → Φ p ∈ Metric.sphere (0 : E2) 1 := by
    intro p hp
    have hz : (Pinv ⟨p 0, p 1, 1⟩).z ≠ 0 := ne_of_gt (hPinv_z_pos p (Metric.sphere_subset_closedBall hp))
    rw [mem_sphere_iff_sq] at hp ⊢
    set w := Pinv ⟨p 0, p 1, 1⟩
    have hJw : J w w = 0 := by
      rw [show w = Pinv ⟨p 0, p 1, 1⟩ from rfl, hJPinv]; simp [J]; linarith
    have hJw' : w.x * w.x + w.y * w.y = w.z ^ 2 := by
      have : w.x * w.x + w.y * w.y - w.z * w.z = 0 := hJw
      nlinarith
    change (w.x / w.z) ^ 2 + (w.y / w.z) ^ 2 = 1
    have h1 : (w.x / w.z) ^ 2 + (w.y / w.z) ^ 2 = (w.x * w.x + w.y * w.y) / w.z ^ 2 := by ring
    rw [h1, hJw', div_self (pow_ne_zero 2 hz)]
  have hECanon_cb : ∀ q, q ∈ ECanon a b → q ∈ Metric.closedBall (0 : E2) 1 := by
    intro q hq
    rw [mem_closedBall_iff_sq]
    have h1 : (q 0) ^ 2 / a ^ 2 + (q 1) ^ 2 / b ^ 2 = 1 := hq
    have ha2 : a ^ 2 < 1 := by nlinarith
    have hb2 : b ^ 2 < 1 := by nlinarith
    have hqa : (q 0) ^ 2 ≤ (q 0) ^ 2 / a ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos ha0)]; nlinarith [sq_nonneg (q 0)]
    have hqb : (q 1) ^ 2 ≤ (q 1) ^ 2 / b ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hb0)]; nlinarith [sq_nonneg (q 1)]
    linarith
  have hΦ_ell : ∀ p, p ∈ g '' Metric.sphere (0 : E2) 1 → Φ p ∈ ECanon a b := by
    intro p hp
    have hcb : p ∈ Metric.closedBall (0 : E2) 1 := Metric.ball_subset_closedBall (hg_ball hp)
    have hz := ne_of_gt (hPinv_z_pos p hcb)
    set w := Pinv ⟨p 0, p 1, 1⟩
    have hBp : B h ⟨p 0, p 1, 1⟩ ⟨p 0, p 1, 1⟩ = 0 := by
      rw [B_affine_eq]
      rcases hp with ⟨u, hu, rfl⟩
      rw [g.symm_apply_apply]
      have : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
      rw [this]; ring
    have hBw := hB_diag w.x w.y w.z
    have hPw : vadd3 (vadd3 (smul3 w.x e1) (smul3 w.y e2)) (smul3 w.z e3) = ⟨p 0, p 1, 1⟩ :=
      hP_Pinv ⟨p 0, p 1, 1⟩
    rw [hPw, hBp] at hBw
    have hzero : w.x ^ 2 / a ^ 2 + w.y ^ 2 / b ^ 2 - w.z ^ 2 = 0 :=
      (mul_eq_zero.mp hBw.symm).resolve_left (ne_of_gt hμ_pos)
    show (Φ p 0) ^ 2 / a ^ 2 + (Φ p 1) ^ 2 / b ^ 2 = 1
    simp only [Φ, pt_zero, pt_one]
    have h1 : (w.x / w.z) ^ 2 / a ^ 2 + (w.y / w.z) ^ 2 / b ^ 2 =
        (w.x ^ 2 / a ^ 2 + w.y ^ 2 / b ^ 2) / w.z ^ 2 := by
      field_simp [hz, ne_of_gt ha0, ne_of_gt hb0]
    rw [h1, show w.x ^ 2 / a ^ 2 + w.y ^ 2 / b ^ 2 = w.z ^ 2 by linarith, div_self (pow_ne_zero 2 hz)]
  have hΨ_ell : ∀ q, q ∈ ECanon a b → Ψ q ∈ g '' Metric.sphere (0 : E2) 1 := by
    intro q hq
    have hz := ne_of_gt (hP_z_pos q (hECanon_cb q hq))
    set v := P ⟨q 0, q 1, 1⟩
    have hBv : B h v v = 0 := by
      change B h (vadd3 (vadd3 (smul3 (q 0) e1) (smul3 (q 1) e2)) (smul3 1 e3)) _ = 0
      rw [hB_diag]
      have : (q 0) ^ 2 / a ^ 2 + (q 1) ^ 2 / b ^ 2 = 1 := hq
      rw [this]; ring
    have hlift : (⟨Ψ q 0, Ψ q 1, 1⟩ : V3) = smul3 v.z⁻¹ v :=
      v3_ext (by simp [Ψ, smul3, div_eq_inv_mul]; rfl) (by simp [Ψ, smul3, div_eq_inv_mul]; rfl)
        (by simp [smul3, inv_mul_cancel₀ hz])
    have hBψ : B h ⟨Ψ q 0, Ψ q 1, 1⟩ ⟨Ψ q 0, Ψ q 1, 1⟩ = 0 := by
      rw [hlift, B_smul_left, B_smul_right, hBv]; ring
    rw [B_affine_eq] at hBψ
    have hnorm : ‖h (Ψ q)‖ = 1 := by nlinarith [norm_nonneg (h (Ψ q))]
    exact ⟨h (Ψ q), by simpa [Metric.mem_sphere, dist_zero_right] using hnorm, g.apply_symm_apply _⟩
  have hΦ_line : ∀ {u v p : E2},
      u ∈ Metric.closedBall (0 : E2) 1 → v ∈ Metric.closedBall (0 : E2) 1 →
      p ∈ Metric.closedBall (0 : E2) 1 → p ∈ line[ℝ, u, v] →
      Φ p ∈ line[ℝ, Φ u, Φ v] :=
    fun hu hv hp hline => proj_map_line Pinv hPinv_add hPinv_smul hPinv_z_pos hu hv hp hline
  have hΨ_line : ∀ {u v q : E2},
      u ∈ Metric.closedBall (0 : E2) 1 → v ∈ Metric.closedBall (0 : E2) 1 →
      q ∈ Metric.closedBall (0 : E2) 1 → q ∈ line[ℝ, u, v] →
      Ψ q ∈ line[ℝ, Ψ u, Ψ v] :=
    fun hu hv hq hline => proj_map_line P hP_add hP_smul hP_z_pos hu hv hq hline
  let C : ZMod 8 → E2 := fun i => Φ (A i)
  have hC_inj : C.Injective := by
    intro i j hij
    have h1 := hΨΦ (A i) (Metric.sphere_subset_closedBall (hA_sph i))
    have h2 := hΨΦ (A j) (Metric.sphere_subset_closedBall (hA_sph j))
    apply hA_inj
    rw [← h1, ← h2, show Φ (A i) = Φ (A j) from hij]
  have hC_sph : ∀ i, C i ∈ Metric.sphere (0 : E2) 1 := fun i => hΦ_sph (A i) (hA_sph i)
  have hC_tan : ∀ i, ∃! q, q ∈ line[ℝ, C i, C (i + 1)] ∧ q ∈ ECanon a b := by
    intro i
    rcases htan i with ⟨p, ⟨hp_line, hp_ell⟩, hp_uniq⟩
    have hp_cb : p ∈ Metric.closedBall (0 : E2) 1 := Metric.ball_subset_closedBall (hg_ball hp_ell)
    refine ⟨Φ p, ⟨hΦ_line (Metric.sphere_subset_closedBall (hA_sph i))
      (Metric.sphere_subset_closedBall (hA_sph (i + 1))) hp_cb hp_line, hΦ_ell p hp_ell⟩, ?_⟩
    intro q ⟨hq_line, hq_ell⟩
    have hq_cb := hECanon_cb q hq_ell
    have hψq_line : Ψ q ∈ line[ℝ, A i, A (i + 1)] := by
      have h1 := hΨ_line (Metric.sphere_subset_closedBall (hC_sph i))
        (Metric.sphere_subset_closedBall (hC_sph (i + 1))) hq_cb hq_line
      rwa [hΨΦ (A i) (Metric.sphere_subset_closedBall (hA_sph i)),
        hΨΦ (A (i + 1)) (Metric.sphere_subset_closedBall (hA_sph (i + 1)))] at h1
    have hψq_eq : Ψ q = p := hp_uniq (Ψ q) ⟨hψq_line, hΨ_ell q hq_ell⟩
    rw [← hΦΨ q hq_cb, hψq_eq]
  have hanti := canonical_octagon_antipodal ha0 ha1 hb0 hb1 hC_inj hC_sph hC_tan
  refine ⟨Ψ 0, ?_⟩
  intro i
  have h0_line : (0 : E2) ∈ line[ℝ, C i, C (i + 4)] := by
    rw [mem_line_iff]
    refine ⟨(1 / 2 : ℝ), ?_⟩
    rw [hanti i]
    module
  have hres := hΨ_line (Metric.sphere_subset_closedBall (hC_sph i))
    (Metric.sphere_subset_closedBall (hC_sph (i + 4)))
    (Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1)) h0_line
  rwa [hΨΦ (A i) (Metric.sphere_subset_closedBall (hA_sph i)),
    hΨΦ (A (i + 4)) (Metric.sphere_subset_closedBall (hA_sph (i + 4)))] at hres

end OMA.Mo393569

theorem OMA.solution : type_of% @OMA.S_mo_393569.main := by
  intro f g A hA_inj hA_sph hg_sub htan
  let B : ZMod 8 → OMA.Mo393569.E2 := fun i => f.symm (A i)
  let h : OMA.Mo393569.E2 ≃ᵃ[ℝ] OMA.Mo393569.E2 := g.trans f.symm
  have hB_inj : B.Injective := fun i j hij => hA_inj (f.symm.injective hij)
  have hB_sph : ∀ i, B i ∈ Metric.sphere (0 : OMA.Mo393569.E2) 1 := by
    intro i
    rcases hA_sph i with ⟨u, hu, hfu⟩
    dsimp only [B]
    rw [← hfu, f.symm_apply_apply]
    exact hu
  have hh_img : h '' Metric.sphere (0 : OMA.Mo393569.E2) 1 =
      f.symm '' (g '' Metric.sphere (0 : OMA.Mo393569.E2) 1) := by
    ext x
    simp only [Set.mem_image, h, AffineEquiv.trans_apply]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨g u, ⟨u, hu, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩
  have hh_sub : h '' Metric.sphere (0 : OMA.Mo393569.E2) 1 ⊆ convexHull ℝ (Set.range B) := by
    rw [hh_img]
    have hrange : Set.range B = (f.symm.toAffineMap) '' Set.range A := by
      ext x
      simp only [Set.mem_range, Set.mem_image, B, AffineEquiv.coe_toAffineMap]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨A i, ⟨i, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    rw [hrange, ← AffineMap.image_convexHull]
    exact Set.image_mono hg_sub
  have hh_tan : ∀ i, ∃! p, p ∈ line[ℝ, B i, B (i + 1)] ∧
      p ∈ h '' Metric.sphere (0 : OMA.Mo393569.E2) 1 := by
    intro i
    rcases htan i with ⟨p, ⟨hp_line, hp_ell⟩, hp_uniq⟩
    refine ⟨f.symm p, ⟨?_, ?_⟩, ?_⟩
    · exact (OMA.Mo393569.mem_line_map_iff f.symm (A i) (A (i + 1)) p).mpr hp_line
    · rw [hh_img]; exact ⟨p, hp_ell, rfl⟩
    · intro q ⟨hq_line, hq_ell⟩
      have hfq_line : f q ∈ line[ℝ, A i, A (i + 1)] := by
        have := (OMA.Mo393569.mem_line_map_iff f (B i) (B (i + 1)) q).mpr hq_line
        simpa [B] using this
      rw [hh_img] at hq_ell
      rcases hq_ell with ⟨p2, hp2_ell, hp2_eq⟩
      have hfq_eq : f q = p2 := by rw [← hp2_eq, f.apply_symm_apply]
      rw [← hfq_eq] at hp2_ell
      have := hp_uniq (f q) ⟨hfq_line, hp2_ell⟩
      rw [← this, f.symm_apply_apply]
  rcases OMA.Mo393569.main_unit_circle hB_inj hB_sph hh_sub hh_tan with ⟨O', hO'⟩
  refine ⟨f O', ?_⟩
  intro i
  have := (OMA.Mo393569.mem_line_map_iff f (B i) (B (i + 4)) O').mpr (hO' i)
  simpa [B] using this
