import OMAStatements.S_mo_383369

namespace OMA.X_mo_383369
open MeasureTheory Filter Topology OMA.S_mo_383369

/-- primitive of a continuous function -/
noncomputable def prim (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0:ℝ)..t, g s

theorem prim_cont (g : ℝ → ℝ) (hg : Continuous g) : Continuous (prim g) := by
  rw [continuous_iff_continuousAt]
  intro t
  exact (hg.integral_hasStrictDerivAt 0 t).hasDerivAt.continuousAt

theorem prim_sub (g : ℝ → ℝ) (hg : Continuous g) (x y : ℝ) :
    prim g y - prim g x = ∫ s in x..y, g s := by
  unfold prim
  rw [intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable (μ := volume) _ _)
    (hg.intervalIntegrable (μ := volume) _ _)]

theorem prim_bounds (g : ℝ → ℝ) (hg : Continuous g) (hm : Monotone g) (x y : ℝ) :
    g x * (y - x) ≤ prim g y - prim g x ∧ prim g y - prim g x ≤ g y * (y - x) := by
  rw [prim_sub g hg]
  rcases le_total x y with hxy | hxy
  · constructor
    · have := intervalIntegral.integral_mono_on hxy (intervalIntegrable_const (μ := volume))
        (hg.intervalIntegrable (μ := volume) x y) (fun s hs => hm hs.1)
      simpa [intervalIntegral.integral_const, mul_comm] using this
    · have := intervalIntegral.integral_mono_on hxy (hg.intervalIntegrable (μ := volume) x y)
        (intervalIntegrable_const (μ := volume)) (fun s hs => hm hs.2)
      simpa [intervalIntegral.integral_const, mul_comm] using this
  · rw [intervalIntegral.integral_symm]
    constructor
    · have := intervalIntegral.integral_mono_on hxy (hg.intervalIntegrable (μ := volume) y x)
        (intervalIntegrable_const (μ := volume)) (fun s hs => hm hs.2)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    · have := intervalIntegral.integral_mono_on hxy (intervalIntegrable_const (μ := volume))
        (hg.intervalIntegrable (μ := volume) y x) (fun s hs => hm hs.1)
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith

theorem bdd_cont (f : ℝ → ℝ) (hf : Continuous f) (R : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t, |t| ≤ R → |f t| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t ht => ?_⟩
  have := hC t (abs_le.1 ht)
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

section
variable {X : Type} [MeasurableSpace X] {k : ℕ}

theorem exp_meas (φ : Fin k → X → ℝ) (hφ : ∀ i, Measurable (φ i)) (c : Fin k → ℝ) :
    Measurable (expansion φ c) := by
  unfold expansion
  exact Finset.measurable_sum _ (fun i _ => measurable_const.mul (hφ i))

theorem exp_bound (φ : Fin k → X → ℝ) (B : ℝ) (hB : ∀ i x, ‖φ i x‖ ≤ B) (c : Fin k → ℝ)
    (x : X) : |expansion φ c x| ≤ ∑ i, |c i| * B := by
  unfold expansion
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  have := hB i x
  rw [Real.norm_eq_abs] at this
  exact mul_le_mul_of_nonneg_left this (abs_nonneg _)

theorem exp_cont (φ : Fin k → X → ℝ) (x : X) : Continuous (fun c : Fin k → ℝ => expansion φ c x) := by
  unfold expansion
  exact continuous_finset_sum _ (fun i _ => (continuous_apply i).mul continuous_const)

theorem int_of_bdd (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) (C : ℝ)
    (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ (fun x => by rw [Real.norm_eq_abs]; exact h x))

theorem J_cont (μ : Measure X) [IsFiniteMeasure μ] (φ : Fin k → X → ℝ) (hφ : ∀ i, Measurable (φ i))
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ i x, ‖φ i x‖ ≤ B) (G : ℝ → ℝ) (hG : Continuous G) :
    Continuous (fun c : Fin k → ℝ => ∫ x, G (expansion φ c x) ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro c0
  obtain ⟨C, hC0, hC⟩ := bdd_cont G hG (∑ i, (|c0 i| + 1) * B)
  apply continuousAt_of_dominated (bound := fun _ => C)
  · exact Eventually.of_forall fun c => (hG.measurable.comp (exp_meas φ hφ c)).aestronglyMeasurable
  · filter_upwards [Metric.ball_mem_nhds c0 one_pos] with c hc
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs]
    apply hC
    refine (exp_bound φ B hB c x).trans (Finset.sum_le_sum fun i _ => ?_)
    apply mul_le_mul_of_nonneg_right _ hB0
    have h1 : ‖c i - c0 i‖ < 1 := (norm_le_pi_norm (c - c0) i).trans_lt (by
      rw [← dist_eq_norm]; exact hc)
    rw [Real.norm_eq_abs] at h1
    have := abs_sub_abs_le_abs_sub (c i) (c0 i)
    linarith
  · exact integrable_const C
  · exact ae_of_all _ fun x => (hG.comp (exp_cont φ x)).continuousAt

end

end OMA.X_mo_383369

open MeasureTheory Filter Topology OMA.S_mo_383369 OMA.X_mo_383369 in
theorem OMA.solution : type_of% @OMA.S_mo_383369.main := by
  intro X _ μ _ k φ ev b ζ hφ ⟨B, hB0, hB⟩ hev hζc _ hζz hmono _ _
  set g : ℝ → ℝ := fun t => ζ t * t with hgdef
  have hgc : Continuous g := hζc.mul continuous_id
  have hg0 : g 0 = 0 := by simp [g]
  set G := prim g with hGdef
  have hGc : Continuous G := prim_cont g hgc
  have hG0 : G 0 = 0 := by simp [G, prim]
  have hGnn : ∀ t, 0 ≤ G t := by
    intro t; have := (prim_bounds g hgc hmono 0 t).1; rw [hg0] at this
    have h0 : prim g 0 = 0 := hG0
    show 0 ≤ prim g t; linarith
  -- integrability helpers
  have hGint : ∀ c : Fin k → ℝ, Integrable (fun x => G (expansion φ c x)) μ := by
    intro c
    obtain ⟨C, _, hC⟩ := bdd_cont G hGc (∑ j, |c j| * B)
    exact int_of_bdd μ (hGc.measurable.comp (exp_meas φ hφ c)) C
      (fun x => hC _ (exp_bound φ B hB c x))
  let Q : (Fin k → ℝ) → ℝ := fun c => ∑ j, (ev j * c j ^ 2 / 2 - b j * c j)
  let J : (Fin k → ℝ) → ℝ := fun c => ∫ x, G (expansion φ c x) ∂μ
  let F : (Fin k → ℝ) → ℝ := fun c => Q c + J c
  have hQc : Continuous Q := continuous_finset_sum _ (fun j _ => by fun_prop)
  have hJc : Continuous J := J_cont μ φ hφ B hB0 hB G hGc
  have hFc : Continuous F := hQc.add hJc
  have hJnn : ∀ c, 0 ≤ J c := fun c => integral_nonneg fun x => hGnn _
  have hF0 : F 0 = 0 := by
    simp [F, Q, J, expansion, hG0]
  -- coercivity
  set M := ∑ j, b j ^ 2 / (2 * ev j) with hM
  have hmj : ∀ j, 0 ≤ b j ^ 2 / (2 * ev j) := fun j => div_nonneg (sq_nonneg _) (by linarith [hev j])
  set R := 1 + ∑ j, (2 * |b j| / ev j + 1 + 2 * (M + 1) / ev j) with hR
  have hMnn : 0 ≤ M := Finset.sum_nonneg fun j _ => hmj j
  have hterm : ∀ j, 0 ≤ 2 * |b j| / ev j + 1 + 2 * (M + 1) / ev j := fun j => by
    have := hev j; positivity
  have hR1 : 1 ≤ R := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hterm j; linarith
  have hRpos : 0 < R := by linarith
  have hquad : ∀ j (t : ℝ), 0 ≤ ev j * t ^ 2 / 2 - b j * t + b j ^ 2 / (2 * ev j) := by
    intro j t
    have h1 := hev j
    have h2 : 0 ≤ (ev j * t - b j) ^ 2 / (2 * ev j) := by positivity
    have h3 : (ev j * t - b j) ^ 2 / (2 * ev j) = ev j * t ^ 2 / 2 - b j * t + b j ^ 2 / (2 * ev j) := by
      field_simp; ring
    linarith
  have hcoer : ∀ c : Fin k → ℝ, R ≤ ‖c‖ → 0 < F c := by
    intro c hc
    obtain ⟨i, hi⟩ : ∃ i, R ≤ |c i| := by
      by_contra h; push_neg at h
      have : ‖c‖ < R := (pi_norm_lt_iff hRpos).2 fun i => by rw [Real.norm_eq_abs]; exact h i
      linarith
    have hRi : 2 * |b i| / ev i + 1 + 2 * (M + 1) / ev i ≤ R := by
      have := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hterm j) (Finset.mem_univ i)
      linarith
    have hevi := hev i
    have e1 : ev i * (2 * |b i| / ev i + 1 + 2 * (M + 1) / ev i) = 2 * |b i| + ev i + 2 * (M + 1) := by
      field_simp
    have hea : 2 * |b i| + ev i + 2 * (M + 1) ≤ ev i * |c i| := by
      rw [← e1]; exact mul_le_mul_of_nonneg_left (hRi.trans hi) hevi.le
    have ha1 : 1 ≤ |c i| := hR1.trans hi
    have ht : M + 1 ≤ ev i * c i ^ 2 / 2 - b i * c i := by
      have h1 : c i ^ 2 = |c i| ^ 2 := (sq_abs _).symm
      have h2 : b i * c i ≤ |b i| * |c i| := by rw [← abs_mul]; exact le_abs_self _
      rw [h1]
      nlinarith [mul_le_mul_of_nonneg_left ha1 (by linarith : (0:ℝ) ≤ ev i * |c i| - 2 * |b i|)]
    have hsum := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => hquad j (c j)) (Finset.mem_univ i)
    have hQ : Q c = ∑ j, (ev j * c j ^ 2 / 2 - b j * c j + b j ^ 2 / (2 * ev j)) - M := by
      simp only [Q, hM, Finset.sum_add_distrib]; ring
    have := hJnn c
    show 0 < Q c + J c
    linarith [hmj i]
  obtain ⟨cs, _, hmin⟩ := (isCompact_closedBall (0 : Fin k → ℝ) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hRpos.le⟩ hFc.continuousOn
  have hglob : ∀ c, F cs ≤ F c := by
    intro c
    by_cases hc : c ∈ Metric.closedBall (0 : Fin k → ℝ) R
    · exact hmin hc
    · have : R ≤ ‖c‖ := by
        rw [Metric.mem_closedBall, dist_zero_right, not_le] at hc; exact hc.le
      have h0 : F cs ≤ F 0 := hmin (Metric.mem_closedBall_self hRpos.le)
      linarith [hcoer c this]
  refine ⟨cs, fun i => ?_⟩
  set u := expansion φ cs with hu
  let cv : ℝ → (Fin k → ℝ) := fun s => fun j => cs j + if j = i then s else 0
  have hcv_exp : ∀ s x, expansion φ (cv s) x = u x + s * φ i x := by
    intro s x
    simp only [hu, expansion, cv, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hQd : ∀ s, Q (cv s) - Q cs = ev i * (cs i * s + s ^ 2 / 2) - b i * s := by
    intro s
    simp only [Q]
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp only [cv, if_true]; ring
    · intro j _ hj; simp [cv, hj]
    · intro h; exact absurd (Finset.mem_univ i) h
  -- bound for g along the segment
  obtain ⟨Cg, hCg0, hCg⟩ := bdd_cont g hgc (∑ j, |cs j| * B + B)
  have hubd : ∀ x, |u x| ≤ ∑ j, |cs j| * B := fun x => exp_bound φ B hB cs x
  have hφbd : ∀ x, |φ i x| ≤ B := fun x => by have := hB i x; rwa [Real.norm_eq_abs] at this
  have hmeasI : ∀ s : ℝ, Measurable (fun x => g (u x + s * φ i x) * φ i x) := fun s =>
    (hgc.measurable.comp ((exp_meas φ hφ cs).add (measurable_const.mul (hφ i)))).mul (hφ i)
  let I : ℝ → ℝ := fun s => ∫ x, g (u x + s * φ i x) * φ i x ∂μ
  have hIc : ContinuousAt I 0 := by
    apply continuousAt_of_dominated (bound := fun _ => Cg * B)
    · exact Eventually.of_forall fun s => (hmeasI s).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds (0:ℝ) one_pos] with s hs
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hs1 : |s| < 1 := by simpa [Real.dist_eq] using hs
      apply mul_le_mul _ (hφbd x) (abs_nonneg _) hCg0
      apply hCg
      calc |u x + s * φ i x| ≤ |u x| + |s| * |φ i x| := by
            rw [← abs_mul]; exact abs_add_le _ _
        _ ≤ ∑ j, |cs j| * B + 1 * B :=
            add_le_add (hubd x) (mul_le_mul hs1.le (hφbd x) (abs_nonneg _) zero_le_one)
        _ = ∑ j, |cs j| * B + B := by ring
    · exact integrable_const _
    · exact ae_of_all _ fun x =>
        ((hgc.comp (continuous_const.add (continuous_id.mul continuous_const))).mul
          continuous_const).continuousAt
  have hIint : ∀ s : ℝ, |s| ≤ 1 → Integrable (fun x => g (u x + s * φ i x) * φ i x) μ := by
    intro s hs
    refine int_of_bdd μ (hmeasI s) (Cg * B) (fun x => ?_)
    rw [abs_mul]
    apply mul_le_mul _ (hφbd x) (abs_nonneg _) hCg0
    apply hCg
    calc |u x + s * φ i x| ≤ |u x| + |s| * |φ i x| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ ∑ j, |cs j| * B + 1 * B :=
          add_le_add (hubd x) (mul_le_mul hs (hφbd x) (abs_nonneg _) zero_le_one)
      _ = ∑ j, |cs j| * B + B := by ring
  have key : ∀ s : ℝ, |s| ≤ 1 → 0 ≤ s * (ev i * cs i + ev i * s / 2 - b i + I s) := by
    intro s hs
    have h1 : 0 ≤ F (cv s) - F cs := by linarith [hglob (cv s)]
    have hJd : J (cv s) - J cs ≤ s * I s := by
      simp only [J]
      rw [← integral_sub (hGint _) (hGint _), ← integral_const_mul]
      apply integral_mono ((hGint _).sub (hGint _)) ((hIint s hs).const_mul s)
      intro x
      simp only [hcv_exp]
      have := (prim_bounds g hgc hmono (u x) (u x + s * φ i x)).2
      show G (u x + s * φ i x) - G (u x) ≤ s * (g (u x + s * φ i x) * φ i x)
      have e : G (u x + s * φ i x) - G (u x) = prim g (u x + s * φ i x) - prim g (u x) := rfl
      rw [e]
      nlinarith
    have hFd : F (cv s) - F cs = (Q (cv s) - Q cs) + (J (cv s) - J cs) := by
      simp only [F]; ring
    rw [hFd, hQd] at h1
    nlinarith
  let H : ℝ → ℝ := fun s => ev i * cs i + ev i * s / 2 - b i + I s
  have hHc : ContinuousAt H 0 := by
    have : ContinuousAt (fun s : ℝ => ev i * cs i + ev i * s / 2 - b i) 0 := by fun_prop
    exact this.add hIc
  have hH0 : H 0 = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨ε, hε, hεH⟩ := Metric.eventually_nhds_iff.1 (hHc.eventually (gt_mem_nhds hlt))
      have hs : dist (min (ε / 2) 1) 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
        exact (min_le_left _ _).trans_lt (by linarith)
      have h1 := hεH hs
      have h2 : 0 ≤ min (ε / 2) 1 * H (min (ε / 2) 1) :=
        key (min (ε / 2) 1) (by rw [abs_of_pos (by positivity)]; exact min_le_right _ _)
      have h3 : 0 < min (ε / 2) 1 := by positivity
      have : min (ε / 2) 1 * H (min (ε / 2) 1) < 0 := mul_neg_of_pos_of_neg h3 h1
      linarith
    · obtain ⟨ε, hε, hεH⟩ := Metric.eventually_nhds_iff.1 (hHc.eventually (lt_mem_nhds hgt))
      have hs : dist (-(min (ε / 2) 1)) 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]
        exact (min_le_left _ _).trans_lt (by linarith)
      have h1 := hεH hs
      have h2 : 0 ≤ -(min (ε / 2) 1) * H (-(min (ε / 2) 1)) :=
        key (-(min (ε / 2) 1)) (by rw [abs_neg, abs_of_pos (by positivity)]; exact min_le_right _ _)
      have h3 : 0 < min (ε / 2) 1 := by positivity
      have : -(min (ε / 2) 1) * H (-(min (ε / 2) 1)) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) h1
      linarith
  have hI0 : I 0 = ∫ x, ζ (expansion φ cs x) * expansion φ cs x * φ i x ∂μ := by
    simp only [I, zero_mul, add_zero, hu, g]
  have : H 0 = ev i * cs i - b i + I 0 := by simp only [H]; ring
  rw [← hI0]
  linarith
