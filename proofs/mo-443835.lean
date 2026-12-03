import OMAStatements.S_mo_443835
import Mathlib

namespace OMA.X_mo_443835

open OMA.S_mo_443835 Filter Topology Set

lemma w_update {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    weight (Function.update x i t) = weight x - x i ^ 2 + t ^ 2 := by
  unfold weight
  have h : ∀ j, (Function.update x i t j) ^ 2 = x j ^ 2 + (if j = i then t ^ 2 - x i ^ 2 else 0) := by
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj, hj]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

lemma cl_update {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    coordLine f (Function.update x i t) i = coordLine f x i := by
  funext s
  simp [coordLine]

lemma weight_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ weight x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma weight_pos {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) : 0 < weight x := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun k _ => sq_nonneg (x k))
    (Finset.mem_univ j))

lemma cont_weight {n : ℕ} : Continuous (weight (n := n)) := by
  unfold weight
  fun_prop

/-- One-dimensional step at an interior maximum. -/
lemma slice (g W F : ℝ → ℝ) (t0 D : ℝ) (hmax : IsLocalMax g t0)
    (hg : ∀ᶠ t in 𝓝 t0, DifferentiableAt ℝ g t)
    (hF : ∀ t, F t = W t * deriv g t)
    (hW : ContinuousAt W t0) (hW0 : 0 < W t0)
    (hD : HasDerivAt F D t0) : D ≤ 0 := by
  by_contra hDpos
  push Not at hDpos
  have hg0 : deriv g t0 = 0 := hmax.deriv_eq_zero
  have hF0 : F t0 = 0 := by rw [hF, hg0, mul_zero]
  have hslope := hasDerivAt_iff_tendsto_slope.1 hD
  have h1 : ∀ᶠ t in 𝓝[≠] t0, 0 < slope F t0 t := hslope.eventually (lt_mem_nhds hDpos)
  have h2 : ∀ᶠ t in 𝓝[>] t0, 0 < F t := by
    have h1' : ∀ᶠ t in 𝓝[>] t0, 0 < slope F t0 t :=
      nhdsWithin_mono _ (fun t (ht : t0 < t) => ne_of_gt ht) h1
    filter_upwards [h1', self_mem_nhdsWithin] with t ht htt
    rw [slope_def_field, hF0, sub_zero] at ht
    have : 0 < t - t0 := sub_pos.2 htt
    exact (div_pos_iff_of_pos_right this).1 ht
  have h3 : ∀ᶠ t in 𝓝 t0, 0 < W t := hW.eventually (lt_mem_nhds hW0)
  have h4 : ∀ᶠ t in 𝓝[>] t0, 0 < deriv g t := by
    filter_upwards [h2, nhdsWithin_le_nhds h3] with t ht hWt
    rw [hF] at ht
    exact pos_of_mul_pos_right ht hWt.le
  have hall : ∀ᶠ t in 𝓝[>] t0, (∀ s ∈ Set.Icc t0 t, DifferentiableAt ℝ g s) ∧
      (∀ s ∈ Set.Ioo t0 t, 0 < deriv g s) ∧ g t ≤ g t0 := by
    obtain ⟨e1, he1, hb1⟩ := Metric.eventually_nhds_iff.1 hg
    obtain ⟨e2, he2, hb2⟩ := Metric.eventually_nhds_iff.1 hmax
    obtain ⟨e3, he3, hb3⟩ := (Metric.nhdsWithin_basis_ball.eventually_iff).1 h4
    have hmin : 0 < min e1 (min e2 e3) := lt_min he1 (lt_min he2 he3)
    filter_upwards [Ioo_mem_nhdsGT (show t0 < t0 + min e1 (min e2 e3) by linarith)] with t ht
    have hd : ∀ s, t0 ≤ s → s ≤ t → dist s t0 < min e1 (min e2 e3) := by
      intro s hs1 hs2
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith [ht.2]
    refine ⟨fun s hs => hb1 (lt_of_lt_of_le (hd s hs.1 hs.2) (min_le_left _ _)), ?_, ?_⟩
    · intro s hs
      exact hb3 ⟨lt_of_lt_of_le (hd s hs.1.le hs.2.le) ((min_le_right _ _).trans (min_le_right _ _)),
        hs.1⟩
    · exact hb2 (lt_of_lt_of_le (hd t ht.1.le le_rfl) ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨t, ⟨hd, hpos, hle⟩, htt⟩ := (hall.and self_mem_nhdsWithin).exists
  obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope g htt
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (Set.Ioo_subset_Icc_self hs)).differentiableWithinAt)
  have := hpos c hc
  rw [hcd] at this
  have : 0 < g t - g t0 := (div_pos_iff_of_pos_right (sub_pos.2 htt)).1 this
  linarith


lemma line_deriv {n : ℕ} (Ω : Set (Fin n → ℝ)) (u : (Fin n → ℝ) → ℝ) (hΩ : IsOpen Ω)
    (hdiff : ∀ x ∈ Ω, x ≠ 0 → ∀ i, DifferentiableAt ℝ (coordLine u x i) (x i) ∧
      DifferentiableAt ℝ (coordLine (flux u i) x i) (x i))
    (x0 : Fin n → ℝ) (hx0 : x0 ∈ Ω) (hw0 : 0 < weight x0) (ε δ : ℝ) (i : Fin n) :
    HasDerivAt (coordLine (flux (fun y => u y + ε * weight y - δ * weight y ^ (-(n:ℝ)/2)) i) x0 i)
      (deriv (coordLine (flux u i) x0 i) (x0 i) + 2 * ε * (weight x0 + 2 * x0 i ^ 2) +
        δ * n * (weight x0 ^ (-(n:ℝ)/2) - n * x0 i ^ 2 * weight x0 ^ (-(n:ℝ)/2 - 1))) (x0 i) ∧
    (∀ᶠ t in 𝓝 (x0 i), DifferentiableAt ℝ
      (coordLine (fun y => u y + ε * weight y - δ * weight y ^ (-(n:ℝ)/2)) x0 i) t) := by
  set p : ℝ := -(n:ℝ)/2 with hp
  set v : (Fin n → ℝ) → ℝ := fun y => u y + ε * weight y - δ * weight y ^ p with hv
  set S := weight x0 - x0 i ^ 2 with hS
  let W : ℝ → ℝ := fun t => S + t ^ 2
  have hWu : ∀ t, weight (Function.update x0 i t) = W t := fun t => w_update x0 i t
  have hWd : ∀ t, HasDerivAt W (2 * t) t := by
    intro t
    have h2 := (hasDerivAt_pow 2 t).const_add S
    have e : ((2 : ℕ) : ℝ) * t ^ (2 - 1) = 2 * t := by norm_num
    rw [e] at h2
    exact h2
  have hW0 : W (x0 i) = weight x0 := by simp [W, hS]
  have hcu : Continuous (fun t : ℝ => Function.update x0 i t) :=
    continuous_const.update i continuous_id
  have hev : ∀ᶠ t in 𝓝 (x0 i), Function.update x0 i t ∈ Ω ∧ 0 < W t := by
    have h1 : ∀ᶠ t in 𝓝 (x0 i), Function.update x0 i t ∈ Ω := by
      have := hcu.continuousAt (x := x0 i)
      rw [ContinuousAt, Function.update_eq_self] at this
      exact this (hΩ.mem_nhds hx0)
    have h2 : ∀ᶠ t in 𝓝 (x0 i), 0 < W t := by
      have hc : ContinuousAt W (x0 i) := (hWd (x0 i)).continuousAt
      exact hc.eventually (lt_mem_nhds (by rw [hW0]; exact hw0))
    exact h1.and h2
  have hdu : ∀ t, Function.update x0 i t ∈ Ω → 0 < W t →
      DifferentiableAt ℝ (coordLine u x0 i) t := by
    intro t ht hWt
    have hz0 : Function.update x0 i t ≠ 0 := by
      intro h
      have := hWu t
      rw [h] at this
      simp [weight] at this
      linarith
    have := (hdiff _ ht hz0 i).1
    rwa [cl_update, Function.update_self] at this
  have hvline : coordLine v x0 i = fun s => coordLine u x0 i s + ε * W s - δ * W s ^ p := by
    funext s
    simp only [coordLine, hv, hWu]
  have hgd : ∀ t, Function.update x0 i t ∈ Ω → 0 < W t →
      HasDerivAt (coordLine v x0 i)
        (deriv (coordLine u x0 i) t + ε * (2 * t) - δ * (2 * t * p * W t ^ (p - 1))) t := by
    intro t ht hWt
    rw [hvline]
    exact ((hdu t ht hWt).hasDerivAt.add ((hWd t).const_mul ε)).sub
      (((hWd t).rpow_const (Or.inl hWt.ne')).const_mul δ)
  have hFeq : ∀ t, coordLine (flux v i) x0 i t = W t * deriv (coordLine v x0 i) t := by
    intro t
    show weight (Function.update x0 i t) *
      deriv (coordLine v (Function.update x0 i t) i) ((Function.update x0 i t) i) = _
    rw [hWu, cl_update, Function.update_self]
  have hFu : ∀ t, coordLine (flux u i) x0 i t = W t * deriv (coordLine u x0 i) t := by
    intro t
    show weight (Function.update x0 i t) *
      deriv (coordLine u (Function.update x0 i t) i) ((Function.update x0 i t) i) = _
    rw [hWu, cl_update, Function.update_self]
  let G : ℝ → ℝ := fun t => coordLine (flux u i) x0 i t + 2 * ε * (t * W t) + δ * n * (t * W t ^ p)
  have hFG : coordLine (flux v i) x0 i =ᶠ[𝓝 (x0 i)] G := by
    filter_upwards [hev] with t ⟨ht, hWt⟩
    rw [hFeq, (hgd t ht hWt).deriv]
    simp only [G]
    rw [hFu]
    have hr : W t ^ (p - 1) = W t ^ p / W t := Real.rpow_sub_one hWt.ne' p
    rw [hr, hp]
    field_simp
    ring
  have hfu := (hdiff x0 hx0 (by intro h; rw [h] at hw0; simp [weight] at hw0) i).2.hasDerivAt
  have hGd : HasDerivAt G
      (deriv (coordLine (flux u i) x0 i) (x0 i) + 2 * ε * (1 * W (x0 i) + x0 i * (2 * x0 i)) +
        δ * n * (1 * W (x0 i) ^ p + x0 i * (2 * x0 i * p * W (x0 i) ^ (p - 1)))) (x0 i) := by
    have a1 := ((hasDerivAt_id (x0 i)).mul (hWd (x0 i))).const_mul (2 * ε)
    have a2 := ((hasDerivAt_id (x0 i)).mul
      ((hWd (x0 i)).rpow_const (p := p) (Or.inl (by rw [hW0]; exact hw0.ne')))).const_mul (δ * n)
    exact (hfu.add a1).add a2
  refine ⟨?_, ?_⟩
  · have := hGd.congr_of_eventuallyEq hFG
    have hval : deriv (coordLine (flux u i) x0 i) (x0 i) + 2 * ε * (weight x0 + 2 * x0 i ^ 2) +
        δ * n * (weight x0 ^ p - n * x0 i ^ 2 * weight x0 ^ (p - 1)) =
        deriv (coordLine (flux u i) x0 i) (x0 i) + 2 * ε * (1 * W (x0 i) + x0 i * (2 * x0 i)) +
        δ * n * (1 * W (x0 i) ^ p + x0 i * (2 * x0 i * p * W (x0 i) ^ (p - 1))) := by
      rw [hW0, hp]
      ring
    rw [hval]
    exact this
  · filter_upwards [hev] with t ⟨ht, hWt⟩
    exact (hgd t ht hWt).differentiableAt


lemma sum_quad {n : ℕ} (x0 : Fin n → ℝ) (c1 c2 : ℝ) :
    ∑ i, (c1 + c2 * x0 i ^ 2) = n * c1 + c2 * weight x0 := by
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  rfl

end OMA.X_mo_443835

open OMA.S_mo_443835 OMA.X_mo_443835 Filter Topology Set in
theorem OMA.solution : type_of% @OMA.S_mo_443835.main := by
  intro n hn Ω u hΩ hb hu hdiff hop hfr x hx
  by_contra hpos
  push Not at hpos
  have hcontΩ : ∀ y ∈ Ω, ContinuousAt u y := fun y hy =>
    hu.continuousAt (mem_of_superset (hΩ.mem_nhds hy) subset_closure)
  obtain ⟨xs, hxsΩ, hxs0, hxspos⟩ : ∃ xs ∈ Ω, xs ≠ 0 ∧ 0 < u xs := by
    by_cases hx0 : x = 0
    · have h1 : ∀ᶠ y in 𝓝 x, y ∈ Ω := hΩ.mem_nhds hx
      have hU : ∀ᶠ y in 𝓝 x, y ∈ Ω ∧ 0 < u y :=
        h1.and ((hcontΩ x hx).eventually (lt_mem_nhds hpos))
      have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩
      obtain ⟨y, ⟨hyΩ, hyu⟩, hyx⟩ :=
        ((eventually_nhdsWithin_of_eventually_nhds (s := ({x}ᶜ : Set (Fin n → ℝ))) hU).and
          (self_mem_nhdsWithin (s := ({x}ᶜ : Set (Fin n → ℝ))))).exists
      exact ⟨y, hyΩ, hx0 ▸ hyx, hyu⟩
    · exact ⟨x, hx, hx0, hpos⟩
  have hc : IsCompact (closure Ω) := hb.isCompact_closure
  obtain ⟨M, hM⟩ := hc.bddAbove_image hu
  obtain ⟨R, hR⟩ := hc.bddAbove_image cont_weight.continuousOn
  have hMu : ∀ y ∈ closure Ω, u y ≤ M := fun y hy => hM ⟨y, hy, rfl⟩
  have hRw : ∀ y ∈ closure Ω, weight y ≤ R := fun y hy => hR ⟨y, hy, rfl⟩
  have hR0 : 0 ≤ R := (weight_nonneg xs).trans (hRw xs (subset_closure hxsΩ))
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hp0 : -(n:ℝ)/2 ≤ 0 := by linarith
  have hq0 : ∀ y : Fin n → ℝ, 0 ≤ weight y ^ (-(n:ℝ)/2) := fun y =>
    Real.rpow_nonneg (weight_nonneg y) _
  set a := u xs with ha
  set qs := weight xs ^ (-(n:ℝ)/2) with hqs
  set δ := a / (4 * (qs + 1)) with hδdef
  set ε := a / (4 * (R + 1)) with hεdef
  have hqs0 : 0 ≤ qs := hq0 xs
  have hδ : 0 < δ := div_pos hxspos (by positivity)
  have hε : 0 < ε := div_pos hxspos (by positivity)
  have hδq : δ * qs < a / 4 := by
    rw [hδdef, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hεR : ε * R < a / 4 := by
    rw [hεdef, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  set B := (|M| + 1) / δ with hBdef
  have hB : 0 < B := div_pos (by positivity) hδ
  have hδB : δ * B = |M| + 1 := by rw [hBdef]; field_simp
  set ρ := min (weight xs) (B ^ (-(2:ℝ)/n)) with hρdef
  have hρ0 : 0 < ρ := lt_min (weight_pos hxs0) (Real.rpow_pos_of_pos hB _)
  have hρq : B ≤ ρ ^ (-(n:ℝ)/2) := by
    calc B = (B ^ (-(2:ℝ)/n)) ^ (-(n:ℝ)/2) := by
          rw [← Real.rpow_mul hB.le]
          have : -(2:ℝ)/n * (-(n:ℝ)/2) = 1 := by field_simp
          rw [this, Real.rpow_one]
      _ ≤ ρ ^ (-(n:ℝ)/2) := Real.rpow_le_rpow_of_nonpos hρ0 (min_le_right _ _) hp0
  let v : (Fin n → ℝ) → ℝ := fun y => u y + ε * weight y - δ * weight y ^ (-(n:ℝ)/2)
  let K := closure Ω ∩ {y | ρ ≤ weight y}
  have hK : IsCompact K := hc.inter_right (isClosed_le continuous_const cont_weight)
  have hxsK : xs ∈ K := ⟨subset_closure hxsΩ, (min_le_left _ _ : ρ ≤ weight xs)⟩
  have hvc : ContinuousOn v K := by
    refine ((hu.mono inter_subset_left).add (continuous_const.mul cont_weight).continuousOn).sub
      (continuousOn_const.mul (ContinuousOn.rpow_const cont_weight.continuousOn
        (fun y hy => Or.inl (ne_of_gt (lt_of_lt_of_le hρ0 hy.2)))))
  obtain ⟨x0, hx0K, hmax⟩ := hK.exists_isMaxOn ⟨xs, hxsK⟩ hvc
  have hvxs : 3 * a / 4 < v xs := by
    have := mul_nonneg hε.le (weight_nonneg xs)
    show 3 * a / 4 < a + ε * weight xs - δ * qs
    linarith
  have hvx0 : 3 * a / 4 < v x0 := lt_of_lt_of_le hvxs (hmax hxsK)
  have hεw : ε * weight x0 ≤ ε * R := mul_le_mul_of_nonneg_left (hRw x0 hx0K.1) hε.le
  have hx0Ω : x0 ∈ Ω := by
    by_contra hn0
    have hfr0 : x0 ∈ frontier Ω := by
      rw [frontier, hΩ.interior_eq]
      exact ⟨hx0K.1, hn0⟩
    have h0 := hfr x0 hfr0
    have := mul_nonneg hδ.le (hq0 x0)
    have : v x0 = u x0 + ε * weight x0 - δ * weight x0 ^ (-(n:ℝ)/2) := rfl
    linarith
  have hx0ρ : ρ < weight x0 := by
    have hK2 : ρ ≤ weight x0 := hx0K.2
    rcases lt_or_eq_of_le hK2 with h | h
    · exact h
    · exfalso
      have hv : v x0 = u x0 + ε * weight x0 - δ * weight x0 ^ (-(n:ℝ)/2) := rfl
      have hq : weight x0 ^ (-(n:ℝ)/2) = ρ ^ (-(n:ℝ)/2) := by rw [h]
      rw [hq] at hv
      have h1 := mul_le_mul_of_nonneg_left hρq hδ.le
      have h2 := hMu x0 hx0K.1
      have h3 := le_abs_self M
      linarith
  have hw0 : 0 < weight x0 := hρ0.trans hx0ρ
  have hx0ne : x0 ≠ 0 := by
    intro h
    rw [h] at hw0
    simp [weight] at hw0
  have hloc : IsLocalMax v x0 := by
    refine hmax.isLocalMax (mem_of_superset (inter_mem (hΩ.mem_nhds hx0Ω)
      ((isOpen_lt continuous_const cont_weight).mem_nhds hx0ρ)) ?_)
    intro y hy
    exact ⟨subset_closure hy.1, (le_of_lt hy.2 : ρ ≤ weight y)⟩
  have hDi : ∀ i, deriv (coordLine (flux u i) x0 i) (x0 i) + 2 * ε * (weight x0 + 2 * x0 i ^ 2) +
      δ * n * (weight x0 ^ (-(n:ℝ)/2) - n * x0 i ^ 2 * weight x0 ^ (-(n:ℝ)/2 - 1)) ≤ 0 := by
    intro i
    obtain ⟨hF, hg⟩ := line_deriv Ω u hΩ hdiff x0 hx0Ω hw0 ε δ i
    have hcu : Continuous (fun t : ℝ => Function.update x0 i t) :=
      continuous_const.update i continuous_id
    refine slice (coordLine v x0 i) (fun t => weight (Function.update x0 i t))
      (coordLine (flux v i) x0 i) (x0 i) _ ?_ hg ?_ ?_ ?_ hF
    · have e : Function.update x0 i (x0 i) = x0 := Function.update_eq_self i x0
      have h' : IsLocalMax v (Function.update x0 i (x0 i)) := by rw [e]; exact hloc
      exact h'.comp_continuous hcu.continuousAt
    · intro t
      show weight (Function.update x0 i t) *
        deriv (coordLine v (Function.update x0 i t) i) ((Function.update x0 i t) i) = _
      rw [cl_update, Function.update_self]
    · exact (cont_weight.comp hcu).continuousAt
    · show 0 < weight (Function.update x0 i (x0 i))
      rw [Function.update_eq_self]
      exact hw0
  have hsumle := Finset.sum_nonpos (s := Finset.univ) (fun i _ => hDi i)
  have hDu : 0 ≤ ∑ i, deriv (coordLine (flux u i) x0 i) (x0 i) := by
    have h := hop x0 hx0Ω hx0ne
    rw [neg_div, neg_nonpos] at h
    have := mul_nonneg h hw0.le
    rwa [div_mul_cancel₀ _ hw0.ne'] at this
  have hBA : weight x0 ^ (-(n:ℝ)/2 - 1) * weight x0 = weight x0 ^ (-(n:ℝ)/2) := by
    rw [Real.rpow_sub_one hw0.ne']
    field_simp
  have hexp : ∀ i, deriv (coordLine (flux u i) x0 i) (x0 i) + 2 * ε * (weight x0 + 2 * x0 i ^ 2) +
      δ * n * (weight x0 ^ (-(n:ℝ)/2) - n * x0 i ^ 2 * weight x0 ^ (-(n:ℝ)/2 - 1)) =
      deriv (coordLine (flux u i) x0 i) (x0 i) +
        ((2 * ε * weight x0 + δ * n * weight x0 ^ (-(n:ℝ)/2)) +
        (4 * ε - δ * n * n * weight x0 ^ (-(n:ℝ)/2 - 1)) * x0 i ^ 2) := by
    intro i
    ring
  rw [Finset.sum_congr rfl (fun i _ => hexp i), Finset.sum_add_distrib, sum_quad] at hsumle
  have hfinal : (n:ℝ) * (2 * ε * weight x0 + δ * n * weight x0 ^ (-(n:ℝ)/2)) +
      (4 * ε - δ * n * n * weight x0 ^ (-(n:ℝ)/2 - 1)) * weight x0 =
      (2 * n + 4) * ε * weight x0 := by
    linear_combination (-(δ * n * n)) * hBA
  rw [hfinal] at hsumle
  have : 0 < (2 * n + 4) * ε * weight x0 := by positivity
  linarith
