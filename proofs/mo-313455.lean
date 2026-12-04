import OMAStatements.S_mo_313455

namespace OMA.X_mo_313455
open Filter Set
open scoped Topology

theorem key_ineq {m : ℕ} (g : EuclideanSpace ℝ (Fin m) → ℝ) (hd : Differentiable ℝ g)
    (hc : ConcaveOn ℝ univ g) (x z : EuclideanSpace ℝ (Fin m)) :
    g z - g x ≤ ‖gradient g x‖ * ‖z - x‖ := by
  have hφc : ConcaveOn ℝ univ (g ∘ (AffineMap.lineMap (k := ℝ) x z : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin m))) := by
    have := hc.comp_affineMap (AffineMap.lineMap (k := ℝ) x z : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin m))
    rwa [preimage_univ] at this
  have h1 : HasDerivAt (fun t : ℝ => AffineMap.lineMap x z t) (z - x) 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const (z - x)).add_const x
    simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using this
  have h2 : HasFDerivAt g (fderiv ℝ g x) (AffineMap.lineMap x z (0 : ℝ)) := by
    simpa using (hd x).hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  have h4 := hφc.slope_le_of_hasDerivAt (mem_univ 0) (mem_univ 1) zero_lt_one h3
  rw [slope_def_field] at h4
  simp only [Function.comp, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
    sub_zero, div_one] at h4
  have h5 : fderiv ℝ g x (z - x) = inner ℝ (gradient g x) (z - x) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [h5] at h4
  exact h4.trans (real_inner_le_norm _ _)

theorem seq_lemma (u e : ℕ → ℝ) (c : ℝ) (hc : 0 < c) (hu : ∀ k, 0 ≤ u k)
    (he : Tendsto e atTop (𝓝 0)) (hrec : ∀ k, u (k+1) ≤ u k - c * u k ^ 2 - e k) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := ε / 2 with hδ
  have hδp : 0 < δ := by positivity
  set η := min (c * δ ^ 2 / 2) δ with hη
  have hηp : 0 < η := lt_min (by positivity) hδp
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 he η hηp
  have hK' : ∀ k ≥ K, -e k < η := fun k hk => by
    have := hK k hk; rw [Real.dist_eq, sub_zero] at this
    exact lt_of_le_of_lt (neg_le_abs _) this
  have hA : ∀ k ≥ K, δ ≤ u k → u (k+1) ≤ u k - c * δ ^ 2 / 2 := by
    intro k hk hd
    have h1 := hrec k
    have h2 := hK' k hk
    have h3 : c * δ ^ 2 ≤ c * u k ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hc.le
      exact pow_le_pow_left₀ hδp.le hd 2
    have h4 : η ≤ c * δ ^ 2 / 2 := min_le_left _ _
    linarith
  have hB : ∀ k ≥ K, u k < 2 * δ → u (k+1) < 2 * δ := by
    intro k hk hd
    have h1 := hrec k
    have h2 := hK' k hk
    have h5 : 0 ≤ c * u k ^ 2 := by positivity
    by_cases hdk : δ ≤ u k
    · have := hA k hk hdk
      have : 0 < c * δ ^ 2 / 2 := by positivity
      linarith
    · push Not at hdk
      have h4 : η ≤ δ := min_le_right _ _
      linarith
  have hC : ∃ k ≥ K, u k < δ := by
    by_contra hne
    push Not at hne
    have hdec : ∀ j, u (K + j) ≤ u K - j * (c * δ ^ 2 / 2) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have := hA (K + j) (by omega) (hne _ (by omega))
        rw [show K + (j + 1) = K + j + 1 by omega]
        push_cast
        linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (u K / (c * δ ^ 2 / 2))
    have h1 := hdec n
    have h2 := hu (K + n)
    have hpos : 0 < c * δ ^ 2 / 2 := by positivity
    rw [div_lt_iff₀ hpos] at hn
    linarith
  obtain ⟨k0, hk0, hk0'⟩ := hC
  refine ⟨k0, fun n hn => ?_⟩
  have : ∀ j, u (k0 + j) < 2 * δ := by
    intro j
    induction j with
    | zero => simp only [add_zero]; linarith
    | succ j ih => rw [← add_assoc]; exact hB _ (by omega) ih
  have h := this (n - k0)
  rw [show k0 + (n - k0) = n by omega] at h
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu n)]
  linarith

theorem X_main :
    ∀ (m : ℕ) (r : ℝ) (g : EuclideanSpace ℝ (Fin m) → ℝ)
      (y : ℕ → EuclideanSpace ℝ (Fin m)),
      0 < r →
      ContDiff ℝ 1 g →
      ConcaveOn ℝ Set.univ g →
      (∃ z, ∀ x, g x ≤ g z) →
      Bornology.IsBounded (Set.range y) →
      (∀ k, g (y k) + r * ‖gradient g (y k)‖ ^ 2 < g (OMA.S_mo_313455.step r g (y k))) →
      Tendsto (fun k => g (y (k + 1)) - g (OMA.S_mo_313455.step r g (y k))) atTop (𝓝 0) →
      Tendsto (fun k => ‖gradient g (y k)‖) atTop (𝓝 0) := by
  intro m r g y hr hg hc ⟨z, hz⟩ hb hstep he
  have hd : Differentiable ℝ g := hg.differentiable one_ne_zero
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le).1 hb
  set D := ‖z‖ + |C| + 1 with hD
  have hDp : 0 < D := by positivity
  have hdist : ∀ k, ‖z - y k‖ ≤ D := fun k => by
    have := hC (y k) ⟨k, rfl⟩
    have := norm_sub_le z (y k)
    have := le_abs_self C
    linarith
  set u : ℕ → ℝ := fun k => g z - g (y k) with hu
  have hu0 : ∀ k, 0 ≤ u k := fun k => by simp only [hu]; linarith [hz (y k)]
  have hG : ∀ k, r * ‖gradient g (y k)‖ ^ 2 < u k := fun k => by
    have := hstep k
    have := hz (OMA.S_mo_313455.step r g (y k))
    simp only [hu]; linarith
  have hlow : ∀ k, u k / D ≤ ‖gradient g (y k)‖ := fun k => by
    rw [div_le_iff₀ hDp]
    have h1 := key_ineq g hd hc (y k) z
    have h2 := mul_le_mul_of_nonneg_left (hdist k) (norm_nonneg (gradient g (y k)))
    simp only [hu]; linarith
  have hrec : ∀ k, u (k+1) ≤ u k - (r / D ^ 2) * u k ^ 2 -
      (g (y (k + 1)) - g (OMA.S_mo_313455.step r g (y k))) := by
    intro k
    have h1 := hstep k
    have h2 : (u k / D) ^ 2 ≤ ‖gradient g (y k)‖ ^ 2 :=
      pow_le_pow_left₀ (div_nonneg (hu0 k) hDp.le) (hlow k) 2
    have h3 : (r / D ^ 2) * u k ^ 2 = r * (u k / D) ^ 2 := by field_simp
    have h4 := mul_le_mul_of_nonneg_left h2 hr.le
    simp only [hu] at h3 ⊢
    linarith
  have hut := seq_lemma u _ (r / D ^ 2) (by positivity) hu0 he hrec
  have hsq : Tendsto (fun k => Real.sqrt (u k / r)) atTop (𝓝 0) := by
    have := (hut.div_const r).sqrt
    simpa using this
  refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hsq
  rw [← Real.sqrt_sq (norm_nonneg (gradient g (y k)))]
  apply Real.sqrt_le_sqrt
  rw [le_div_iff₀ hr]
  linarith [hG k]

end OMA.X_mo_313455

theorem OMA.solution : type_of% @OMA.S_mo_313455.main := OMA.X_mo_313455.X_main
