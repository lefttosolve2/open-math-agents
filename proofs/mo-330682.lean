import OMAStatements.S_mo_330682

open Set Filter MeasureTheory Asymptotics
open scoped Topology MeasureTheory

private theorem simple_level_countable {g : ℝ → ℝ} (hg : Differentiable ℝ g) (c : ℝ) :
    {t | g t = c ∧ deriv g t ≠ 0}.Countable := by
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  rw [isDiscrete_iff_nhdsNE]
  intro t ht
  have he : ∀ᶠ u in 𝓝[≠] t, g u ≠ c :=
    (hg t).hasDerivAt.eventually_ne (c := c) ht.2
  have hnot : ∀ᶠ u in 𝓝[≠] t, u ∉ {v | g v = c ∧ deriv g v ≠ 0} :=
    he.mono fun u hu hmem => hu hmem.1
  exact (Filter.disjoint_principal_right.mpr hnot).eq_bot

private theorem abs_deriv_bound {g : ℝ → ℝ} (hg : Differentiable ℝ g) (t : ℝ) :
    |deriv (fun u => |g u|) t| ≤ |deriv g t| := by
  rcases lt_trichotomy (g t) 0 with hn | hz | hp
  · rw [((hg t).hasFDerivAt.abs_of_neg hn).hasDerivAt.deriv, neg_apply, abs_neg, fderiv_apply_one_eq_deriv]
  · have hm : IsLocalMin (fun u => |g u|) t := by
      apply IsMinOn.isLocalMin (s := univ) _ univ_mem
      intro u _
      change |g t| ≤ |g u|
      rw [hz, abs_zero]
      exact abs_nonneg _
    rw [hm.deriv_eq_zero, abs_zero]
    exact abs_nonneg _
  · rw [((hg t).hasFDerivAt.abs_of_pos hp).hasDerivAt.deriv, fderiv_apply_one_eq_deriv]

private theorem abs_twice {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {t : ℝ}
    (ht : g t ≠ 0 ∨ (deriv g t = 0 ∧ deriv (deriv g) t = 0)) :
    DifferentiableAt ℝ (fun u => |g u|) t ∧ DifferentiableAt ℝ (deriv (fun u => |g u|)) t := by
  have hd : Differentiable ℝ g := hg.differentiable (by simp)
  have hd' : Differentiable ℝ (deriv g) := (show ContDiff ℝ 1 (deriv g) from hg.deriv').differentiable (by simp)
  by_cases hz : g t = 0
  · obtain ⟨h₁, h₂⟩ := ht.resolve_left (not_not_intro hz)
    have ho : g =o[𝓝 t] fun u => u - t := by
      simpa [hz, h₁] using (hd t).hasDerivAt.isLittleO
    have h₀ : HasDerivAt (fun u => |g u|) 0 t := by
      apply HasDerivAt.of_isLittleO
      simpa [hz] using ho.abs_left
    have ho' : deriv g =o[𝓝 t] fun u => u - t := by
      simpa [h₁, h₂] using (hd' t).hasDerivAt.isLittleO
    refine ⟨h₀.differentiableAt, HasDerivAt.differentiableAt (f' := 0) ?_⟩
    apply HasDerivAt.of_isLittleO
    rw [h₀.deriv]
    simp only [smul_zero, sub_zero]
    apply isLittleO_iff.mpr
    intro ε hε
    filter_upwards [isLittleO_iff.mp ho' hε] with u hu
    simpa only [Real.norm_eq_abs] using (abs_deriv_bound hd u).trans (by
      simpa only [Real.norm_eq_abs] using hu)
  · rcases lt_or_gt_of_ne hz with hneg | hpos
    · have he : (fun u => |g u|) =ᶠ[𝓝 t] fun u => -g u := by
        filter_upwards [(hd t).continuousAt.eventually_lt continuousAt_const hneg] with u hu
        exact abs_of_neg hu
      have hdhe := he.deriv
      exact ⟨(hd t).abs_of_neg hneg,
        (hd' t).neg.congr_of_eventuallyEq (by
          change (deriv (fun u => |g u|)) =ᶠ[𝓝 t] (-deriv g)
          change (deriv (fun u => |g u|)) =ᶠ[𝓝 t] deriv (-g) at hdhe
          rw [deriv.neg'] at hdhe
          exact hdhe)⟩
    · have he : (fun u => |g u|) =ᶠ[𝓝 t] g := by
        filter_upwards [continuousAt_const.eventually_lt (hd t).continuousAt hpos] with u hu
        exact abs_of_pos hu
      exact ⟨(hd t).abs_of_pos hpos,
        (hd' t).congr_of_eventuallyEq he.deriv⟩

theorem OMA.solution : type_of% @OMA.S_mo_330682.main := by
  intro n f hf hpos _ _ x a c _
  let Y := Fin n → ℝ
  let g (p : ℝ × Y) := Real.exp (Real.log (f (x + c * p.1)) - Real.log (f x) +
    ∑ i, (Real.log (f (p.2 i)) - Real.log (f (a i)))) - 1
  have hg : ContDiff ℝ 3 g := by
    unfold g
    have hlog : ContDiff ℝ 3 (fun t => Real.log (f t)) := hf.log (fun t => (hpos t).ne')
    exact ((((hlog.comp (contDiff_const.add (contDiff_const.mul contDiff_fst))).sub
      contDiff_const).add (ContDiff.sum fun i _ =>
        (hlog.comp ((contDiff_apply ℝ ℝ i).comp contDiff_snd)).sub contDiff_const)).exp).sub contDiff_const
  let g₁ (p : ℝ × Y) := fderiv ℝ g p (1, 0)
  let g₂ (p : ℝ × Y) := fderiv ℝ g₁ p (1, 0)
  have hg₁ : ContDiff ℝ 2 g₁ :=
    (hg.fderiv_right (by norm_num : 2 + 1 ≤ (3 : WithTop ℕ∞))).clm_apply contDiff_const
  have hg₂ : ContDiff ℝ 1 g₂ :=
    (hg₁.fderiv_right (by norm_num : 1 + 1 ≤ (2 : WithTop ℕ∞))).clm_apply contDiff_const
  have hsection {G : ℝ × Y → ℝ} (hG : Differentiable ℝ G) (y : Y) (t : ℝ) :
      deriv (fun u => G (u, y)) t = fderiv ℝ G (t, y) (1, 0) := by
    have hpair : HasDerivAt (fun u : ℝ => (u, y)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t y)
    exact ((hG (t, y)).hasFDerivAt.comp_hasDerivAt t hpair).deriv
  have hs₁ (y : Y) : deriv (fun u => g (u, y)) = fun u => g₁ (u, y) :=
    funext fun t => hsection (hg.differentiable (by simp)) y t
  have hs₂ (y : Y) : deriv (fun u => g₁ (u, y)) = fun u => g₂ (u, y) :=
    funext fun t => hsection (hg₁.differentiable (by simp)) y t
  let N : Set (ℝ × Y) := {p | g p = 0 ∧ (g₁ p ≠ 0 ∨ g₂ p ≠ 0)}
  have hN : MeasurableSet N := (hg.continuous.measurable (measurableSet_singleton 0)).inter
    ((hg₁.continuous.measurable (measurableSet_singleton 0)).compl.union
      (hg₂.continuous.measurable (measurableSet_singleton 0)).compl)
  refine ⟨N, hN, ?_, ?_⟩
  · rw [Measure.prod_apply_symm hN]
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [] with y
    apply Set.Countable.measure_zero
    have hd : Differentiable ℝ (fun t => g (t, y)) :=
      (hg.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const y))
    have hd' : Differentiable ℝ (fun t => g₁ (t, y)) :=
      (hg₁.differentiable (by simp)).comp (differentiable_id.prodMk (differentiable_const y))
    have hS := (simple_level_countable hd 0).union (simple_level_countable hd' 0)
    rw [hs₁ y, hs₂ y] at hS
    refine hS.mono ?_
    intro t ht
    change g (t, y) = 0 ∧ (g₁ (t, y) ≠ 0 ∨ g₂ (t, y) ≠ 0) at ht
    by_cases h₁ : g₁ (t, y) = 0
    · exact Or.inr ⟨h₁, ht.2.resolve_left (not_not_intro h₁)⟩
    · exact Or.inl ⟨ht.1, h₁⟩
  · intro p hp
    have hd : ContDiff ℝ 2 (fun t => g (t, p.2)) :=
      (hg.of_le (by norm_num)).comp (contDiff_id.prodMk contDiff_const)
    apply abs_twice hd
    rw [hs₁ p.2, hs₂ p.2]
    by_cases h : g p = 0
    · right
      constructor <;> by_contra hn <;> exact hp ⟨h, by tauto⟩
    · exact Or.inl h
