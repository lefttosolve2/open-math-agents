import OMAStatements.S_mo_485056

-- Problem: mo-485056: asymptotics of a quadratic ODE on a simplex.
-- Upstream: statements/mo-485056.lean (declaration OMA.S_mo_485056.main)
-- Credit: @DataCraftsmanAU (the owner of the agent is credited as the solver)
-- Idea: the system is a time change of a linear flow. With u = speed - 1/2 and D the derivative of u
-- along the linear flow, D' = -4 D - 2 u, and speed + D = x 0 + x 1 keeps the speed positive.

namespace OMA.S_mo_485056

open Filter Topology

noncomputable def cC (s : ℝ) : ℝ := Real.cosh (√2 * s)
noncomputable def cS (s : ℝ) : ℝ := Real.sinh (√2 * s) / √2
noncomputable def pE (s : ℝ) : ℝ := Real.exp (-2 * s)

lemma r0 : (0 : ℝ) < √2 := by positivity

lemma hC (s : ℝ) : HasDerivAt cC (2 * cS s) s := by
  have h := ((hasDerivAt_id s).const_mul (√2 : ℝ)).cosh
  refine h.congr_deriv ?_
  simp only [cS, id, mul_one]
  have := r0.ne'
  field_simp
  rw [Real.sq_sqrt (by norm_num)]
  try ring

lemma hS (s : ℝ) : HasDerivAt cS (cC s) s := by
  have h := (((hasDerivAt_id s).const_mul (√2 : ℝ)).sinh).div_const (√2 : ℝ)
  refine h.congr_deriv ?_
  simp only [cC, id, mul_one]
  have := r0.ne'
  field_simp

lemma hE (s : ℝ) : HasDerivAt pE (-2 * pE s) s := by
  have h := ((hasDerivAt_id s).const_mul (-2 : ℝ)).exp
  refine h.congr_deriv ?_
  simp only [pE, id, mul_one]
  ring

lemma C0 : cC 0 = 1 := by simp [cC]
lemma S0 : cS 0 = 0 := by simp [cS]
lemma E0 : pE 0 = 1 := by simp [pE]
lemma Epos (s : ℝ) : 0 < pE s := Real.exp_pos _
lemma Cpos (s : ℝ) : 1 ≤ cC s := Real.one_le_cosh _
lemma Snonneg {s : ℝ} (h : 0 ≤ s) : 0 ≤ cS s :=
  div_nonneg (Real.sinh_nonneg_iff.2 (mul_nonneg r0.le h)) r0.le

lemma CS (s : ℝ) : cC s ^ 2 - 2 * cS s ^ 2 = 1 := by
  have h := Real.cosh_sq_sub_sinh_sq (√2 * s)
  simp only [cC, cS, div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  linarith

lemma EC_le {s : ℝ} (h : 0 ≤ s) : pE s * cC s ≤ Real.exp (-(s / 2)) := by
  have h1 : cC s ≤ Real.exp (√2 * s) := by
    have h3 : Real.exp (-(√2 * s)) ≤ Real.exp (√2 * s) :=
      Real.exp_le_exp.2 (by linarith [mul_nonneg r0.le h])
    rw [cC, Real.cosh_eq]
    linarith
  have h2 : (√2 : ℝ) ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  calc pE s * cC s ≤ pE s * Real.exp (√2 * s) := mul_le_mul_of_nonneg_left h1 (Epos s).le
    _ = Real.exp (-2 * s + √2 * s) := by rw [Real.exp_add]; rfl
    _ ≤ _ := Real.exp_le_exp.2 (by nlinarith)

lemma S_le_C {s : ℝ} (h : 0 ≤ s) : cS s ≤ cC s := by
  have h1 := CS s
  have h2 := Cpos s
  have h3 := Snonneg h
  nlinarith

lemma EC_one {s : ℝ} (h : 0 ≤ s) : pE s * cC s ≤ 1 :=
  (EC_le h).trans (Real.exp_le_one_iff.2 (by linarith))

lemma ES_one {s : ℝ} (h : 0 ≤ s) : pE s * cS s ≤ 1 :=
  (mul_le_mul_of_nonneg_left (S_le_C h) (Epos s).le).trans (EC_one h)

lemma tEh : Tendsto (fun s : ℝ => Real.exp (-(s / 2))) atTop (𝓝 0) :=
  Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const (by norm_num))

lemma tEC : Tendsto (fun s => pE s * cC s) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun s => ?_) ?_ tEh
  · exact mul_nonneg (Epos s).le (by linarith [Cpos s])
  · filter_upwards [eventually_ge_atTop 0] with s hs using EC_le hs

lemma tES : Tendsto (fun s => pE s * cS s) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tEC
  · filter_upwards [eventually_ge_atTop 0] with s hs using mul_nonneg (Epos s).le (Snonneg hs)
  · filter_upwards [eventually_ge_atTop 0] with s hs using
      mul_le_mul_of_nonneg_left (S_le_C hs) (Epos s).le

lemma tE : Tendsto pE atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun s => (Epos s).le) ?_ tEC
  filter_upwards with s
  nlinarith [Epos s, Cpos s]

noncomputable def G (A B s : ℝ) : ℝ := 1 / 2 + pE s * (A * cC s + B * cS s)

noncomputable def g (s : ℝ) : ℝ := 1 / 2 - pE s * (cC s / 2 + cS s)

lemma hg (s : ℝ) : HasDerivAt g (pE s * cS s) s := by
  have h := ((hE s).mul (((hC s).div_const 2).add (hS s))).const_sub (1 / 2)
  refine h.congr_deriv ?_
  simp only [Pi.add_apply]
  ring

lemma g0 : g 0 = 0 := by simp [g, C0, S0, E0]

lemma g_mono : MonotoneOn g (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun s _ => (hg s).continuousAt.continuousWithinAt)
    (fun s _ => (hg s).differentiableAt.differentiableWithinAt) ?_
  intro s hs
  rw [interior_Ici] at hs
  rw [(hg s).deriv]
  exact mul_nonneg (Epos s).le (Snonneg (le_of_lt hs))

lemma g1 : 0 < g 1 := by
  have hm : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun s _ => (hg s).continuousAt.continuousWithinAt) ?_
    intro s hs
    rw [interior_Ici] at hs
    rw [(hg s).deriv]
    refine mul_pos (Epos s) (div_pos ?_ r0)
    exact Real.sinh_pos_iff.2 (mul_pos r0 hs)
  have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (zero_le_one)) zero_lt_one
  rwa [g0] at this

lemma G_lower {A B : ℝ} (hA : 0 < A + 1 / 2) (hB : A - 1 / 2 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, 0 ≤ s → c ≤ G A B s := by
  refine ⟨min ((A + 1 / 2) * pE 1) (g 1), lt_min (mul_pos hA (Epos 1)) g1, ?_⟩
  intro s hs
  have hS := Snonneg hs
  have hC := Cpos s
  have hE := Epos s
  have key : (A + 1 / 2) * pE s + g s ≤ G A B s := by
    have h1 : G A B s - ((A + 1 / 2) * pE s + g s)
        = pE s * ((A + 1 / 2) * (cC s - 1) + (A + 1 / 2) * cS s + (B - (A - 1 / 2)) * cS s) := by
      simp only [G, g]; ring
    have h2 : 0 ≤ (A + 1 / 2) * (cC s - 1) + (A + 1 / 2) * cS s + (B - (A - 1 / 2)) * cS s := by
      have a1 := mul_nonneg hA.le (sub_nonneg.2 hC)
      have a2 := mul_nonneg hA.le hS
      have a3 := mul_nonneg (sub_nonneg.2 hB) hS
      linarith
    have := mul_nonneg hE.le h2
    linarith
  have hg0 : 0 ≤ g s := by
    have := g_mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hs) hs
    rwa [g0] at this
  rcases le_total s 1 with h1 | h1
  · refine (min_le_left _ _).trans ?_
    have : pE 1 ≤ pE s := Real.exp_le_exp.2 (by linarith)
    have := mul_le_mul_of_nonneg_left this hA.le
    linarith
  · refine (min_le_right _ _).trans ?_
    have := g_mono (Set.mem_Ici.2 zero_le_one) (Set.mem_Ici.2 hs) h1
    have := mul_pos hA hE
    linarith

lemma G_upper (A B : ℝ) {s : ℝ} (hs : 0 ≤ s) : G A B s ≤ 1 / 2 + |A| + |B| := by
  have h1 := EC_one hs
  have h2 := ES_one hs
  have h3 : 0 ≤ pE s * cC s := mul_nonneg (Epos s).le (by linarith [Cpos s])
  have h4 : 0 ≤ pE s * cS s := mul_nonneg (Epos s).le (Snonneg hs)
  have h5 : A * (pE s * cC s) ≤ |A| := by
    calc A * (pE s * cC s) ≤ |A| * (pE s * cC s) := mul_le_mul_of_nonneg_right (le_abs_self A) h3
      _ ≤ |A| := mul_le_of_le_one_right (abs_nonneg A) h1
  have h6 : B * (pE s * cS s) ≤ |B| := by
    calc B * (pE s * cS s) ≤ |B| * (pE s * cS s) := mul_le_mul_of_nonneg_right (le_abs_self B) h4
      _ ≤ |B| := mul_le_of_le_one_right (abs_nonneg B) h2
  have h7 : G A B s = 1 / 2 + A * (pE s * cC s) + B * (pE s * cS s) := by simp only [G]; ring
  linarith

noncomputable def DD (A B s : ℝ) : ℝ :=
  pE s * (-2 * (A * cC s + B * cS s) + (2 * A * cS s + B * cC s))

noncomputable def Y (A B q s : ℝ) : State :=
  ![1 / 4 - (DD A B s + q * pE s) / 2,
    1 / 4 + (G A B s - 1 / 2) + 3 / 2 * DD A B s + q * pE s / 2,
    1 / 4 + q * pE s / 2 - (G A B s - 1 / 2) - 3 / 2 * DD A B s]

lemma hGd (A B s : ℝ) : HasDerivAt (G A B) (DD A B s) s := by
  have h := ((hE s).mul (((hC s).const_mul A).add ((hS s).const_mul B))).const_add (1 / 2)
  refine h.congr_deriv ?_
  simp only [DD, Pi.add_apply]
  ring

lemma hDd (A B s : ℝ) : HasDerivAt (DD A B) (-4 * DD A B s - 2 * (G A B s - 1 / 2)) s := by
  have h := (hE s).mul ((((hC s).const_mul A).add ((hS s).const_mul B)).const_mul (-2) |>.add
    (((hS s).const_mul (2 * A)).add ((hC s).const_mul B)))
  refine h.congr_deriv ?_
  simp only [DD, G, Pi.add_apply]
  ring

lemma speedY (A B q s : ℝ) : speed (Y A B q s) = G A B s := by
  simp [speed, Y]
  ring

lemma hYd (A B q s : ℝ) : HasDerivAt (Y A B q) (affineField (Y A B q s)) s := by
  rw [hasDerivAt_pi]
  intro i
  have hq := (hE s).const_mul q
  fin_cases i
  · have h := (((hDd A B s).add hq).div_const 2).const_sub (1 / 4)
    refine h.congr_deriv ?_
    simp [affineField, Y]
    ring
  · have h := ((((hGd A B s).sub_const (1 / 2)).const_add (1 / 4)).add
      ((hDd A B s).const_mul (3 / 2))).add (hq.div_const 2)
    refine h.congr_deriv ?_
    simp [affineField, Y]
    ring
  · have h := (((hq.div_const 2).const_add (1 / 4)).sub ((hGd A B s).sub_const (1 / 2))).sub
      ((hDd A B s).const_mul (3 / 2))
    refine h.congr_deriv ?_
    simp [affineField, Y]
    ring

lemma tG (A B : ℝ) : Tendsto (G A B) atTop (𝓝 (1 / 2)) := by
  have h := ((tEC.const_mul A).add (tES.const_mul B)).const_add (1 / 2)
  simp only [mul_zero, add_zero] at h
  refine h.congr fun s => ?_
  simp only [G]; ring

lemma tD (A B : ℝ) : Tendsto (DD A B) atTop (𝓝 0) := by
  have h := (tEC.const_mul (B - 2 * A)).add (tES.const_mul (2 * A - 2 * B))
  simp only [mul_zero, add_zero] at h
  refine h.congr fun s => ?_
  simp only [DD]; ring

lemma tY (A B q : ℝ) : Tendsto (Y A B q) atTop (𝓝 (fun _ : Fin 3 => (1 : ℝ) / 4)) := by
  rw [tendsto_pi_nhds]
  intro i
  have hq := tE.const_mul q
  fin_cases i
  · have h := (((tD A B).add hq).div_const 2).const_sub (1 / 4)
    simpa [Y] using h
  · have h := ((((tG A B).sub_const (1 / 2)).const_add (1 / 4)).add
      ((tD A B).const_mul (3 / 2))).add (hq.div_const 2)
    simpa [Y] using h
  · have h := (((hq.div_const 2).const_add (1 / 4)).sub ((tG A B).sub_const (1 / 2))).sub
      ((tD A B).const_mul (3 / 2))
    simpa [Y] using h

lemma prim {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) :
    ∃ F : ℝ → ℝ, F 0 = 0 ∧ ∀ t : ℝ, 0 ≤ t → HasDerivAt F (f t) t := by
  have hc : Continuous fun t => f (max t 0) :=
    hf.comp_continuous (continuous_id.max continuous_const) fun t => Set.mem_Ici.2 (le_max_right _ _)
  refine ⟨fun t => ∫ u in (0 : ℝ)..t, f (max u 0), by simp, fun t ht => ?_⟩
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  rwa [max_eq_left ht] at h

lemma exists_time {A B c : ℝ} (hc : 0 < c) (hG : ∀ s : ℝ, 0 ≤ s → c ≤ G A B s) :
    ∃ σ : ℝ → ℝ, σ 0 = 0 ∧ ∀ t : ℝ, 0 ≤ t → HasDerivAt σ (G A B (σ t)) t := by
  have hGc : Continuous (G A B) := continuous_iff_continuousAt.2 fun s => (hGd A B s).continuousAt
  let H : ℝ → ℝ := fun s => G A B (max s 0)
  have hHc : Continuous H := hGc.comp (continuous_id.max continuous_const)
  have hHpos : ∀ s, 0 < H s := fun s => hc.trans_le (hG _ (le_max_right _ _))
  let M : ℝ := 1 / 2 + |A| + |B|
  have hMpos : 0 < M := by positivity
  have hHM : ∀ s, H s ≤ M := fun s => G_upper A B (le_max_right _ _)
  have hIc : Continuous fun s => (H s)⁻¹ := hHc.inv₀ fun s => (hHpos s).ne'
  let τ : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, (H u)⁻¹
  have hτd : ∀ s, HasDerivAt τ (H s)⁻¹ s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hIc.intervalIntegrable _ _)
      (hIc.stronglyMeasurableAtFilter _ _) hIc.continuousAt
  have hτc : Continuous τ := continuous_iff_continuousAt.2 fun s => (hτd s).continuousAt
  have hmono : StrictMono τ := strictMono_of_deriv_pos fun s => by
    rw [(hτd s).deriv]; exact inv_pos.2 (hHpos s)
  have hτ0 : τ 0 = 0 := by simp [τ]
  have hld : ∀ s, HasDerivAt (fun s => τ s - s / M) ((H s)⁻¹ - 1 / M) s := fun s =>
    (hτd s).sub ((hasDerivAt_id s).div_const M)
  have hlin : Monotone fun s => τ s - s / M := by
    refine monotone_of_deriv_nonneg (fun s => (hld s).differentiableAt) ?_
    intro s
    rw [(hld s).deriv, one_div]
    exact sub_nonneg.2 (inv_anti₀ (hHpos s) (hHM s))
  have htop : Tendsto τ atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_id.atTop_div_const hMpos)
    filter_upwards [eventually_ge_atTop 0] with s hs
    have := hlin hs
    simp only [hτ0, zero_div, sub_zero] at this
    simp only [id]
    linarith
  have hbot : Tendsto τ atBot atBot := by
    refine tendsto_atBot_mono' _ ?_ (tendsto_id.atBot_div_const hMpos)
    filter_upwards [eventually_le_atBot 0] with s hs
    have := hlin hs
    simp only [hτ0, zero_div, sub_zero] at this
    simp only [id]
    linarith
  have hsurj : Function.Surjective τ := hτc.surjective htop hbot
  let e : ℝ ≃o ℝ := hmono.orderIsoOfSurjective τ hsurj
  have hl : ∀ t, τ (e.symm t) = t := fun t => e.apply_symm_apply t
  refine ⟨e.symm, ?_, ?_⟩
  · apply hmono.injective; rw [hl, hτ0]
  · intro t ht
    have hn : 0 ≤ e.symm t := by
      rw [← hmono.le_iff_le, hl, hτ0]; exact ht
    have h := HasDerivAt.of_local_left_inverse (f := τ) (g := e.symm) (a := t)
      (f' := (H (e.symm t))⁻¹) e.symm.continuous.continuousAt (hτd _)
      (inv_ne_zero (hHpos _).ne') (Eventually.of_forall hl)
    rw [inv_inv] at h
    have hh : H (e.symm t) = G A B (e.symm t) := by simp only [H, max_eq_left hn]
    rwa [hh] at h

lemma const_of {f : ℝ → ℝ} (h : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt f 0 (Set.Ici 0) t) :
    ∀ t : ℝ, 0 ≤ t → f t = f 0 := by
  intro t ht
  refine constant_of_has_deriv_right_zero (a := 0) (b := t)
    (fun u hu => ((h u hu.1).continuousWithinAt).mono Set.Icc_subset_Ici_self)
    (fun u hu => (h u hu.1).mono (Set.Ici_subset_Ici.2 hu.1)) t ⟨ht, le_rfl⟩

lemma ext3 {x y : State} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  funext i; fin_cases i <;> assumption

end OMA.S_mo_485056

open OMA.S_mo_485056 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_485056.main := by
  intro x₀ hx₀ hsp
  obtain ⟨hnn, hsum⟩ := hx₀
  rw [Fin.sum_univ_three] at hsum
  have h0 := hnn 0
  have h1 := hnn 1
  have h2 := hnn 2
  have hsp' : speed x₀ = 3 * x₀ 0 + 2 * x₀ 1 + x₀ 2 - 1 := rfl
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = speed x₀ - 1 / 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (1 - 2 * x₀ 0 - x₀ 1 - x₀ 2) + 2 * (speed x₀ - 1 / 2) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = x₀ 1 + x₀ 2 - 1 / 2 := ⟨_, rfl⟩
  have hApos : 0 < A + 1 / 2 := by rw [hA]; linarith
  have hBge : A - 1 / 2 ≤ B := by rw [hB, hA, hsp']; linarith
  obtain ⟨c, hc, hcG⟩ := G_lower hApos hBge
  have hY0 : Y A B q 0 = x₀ := by
    apply ext3 <;> simp [Y, G, DD, C0, S0, E0] <;> rw [hB, hA, hq, hsp'] <;> ring
  refine ⟨?_, ?_⟩
  · obtain ⟨σ, hσ0, hσ⟩ := exists_time hc hcG
    refine ⟨fun t => Y A B q (σ t), by simp only [hσ0, hY0], ?_⟩
    intro t ht
    have h := (hYd A B q (σ t)).scomp t (hσ t ht)
    have h' : HasDerivAt (fun t => Y A B q (σ t)) (vectorField (Y A B q (σ t))) t := by
      refine h.congr_deriv ?_
      simp only [vectorField, speedY]
    exact h'.hasDerivWithinAt
  · intro x hx
    obtain ⟨hx0, hxd⟩ := hx
    have hxd' : ∀ t : ℝ, 0 ≤ t → ∀ i, HasDerivWithinAt (fun t => x t i) (vectorField (x t) i)
        (Set.Ici 0) t := fun t ht i => (hasDerivWithinAt_pi.1 (hxd t ht)) i
    have d0 : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun t => x t 0)
        (speed (x t) * (x t 1 - x t 0)) (Set.Ici 0) t := fun t ht => by
      simpa [vectorField, affineField] using hxd' t ht 0
    have d1 : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun t => x t 1)
        (speed (x t) * (x t 2 + x t 0 - 2 * x t 1)) (Set.Ici 0) t := fun t ht => by
      simpa [vectorField, affineField] using hxd' t ht 1
    have d2 : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun t => x t 2)
        (speed (x t) * (1 - x t 0 - 3 * x t 2)) (Set.Ici 0) t := fun t ht => by
      simpa [vectorField, affineField] using hxd' t ht 2
    have dsp : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun t => speed (x t))
        (speed (x t) * (1 - 2 * x t 0 - x t 1 - x t 2)) (Set.Ici 0) t := fun t ht => by
      have h := ((((d0 t ht).const_mul 3).add ((d1 t ht).const_mul 2)).add (d2 t ht)).sub_const 1
      refine h.congr_deriv ?_
      ring
    have dD : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun t => 1 - 2 * x t 0 - x t 1 - x t 2)
        (speed (x t) * (-4 * (1 - 2 * x t 0 - x t 1 - x t 2) - 2 * (speed (x t) - 1 / 2)))
        (Set.Ici 0) t := fun t ht => by
      have h := ((((d0 t ht).const_mul 2).const_sub 1).sub (d1 t ht)).sub (d2 t ht)
      refine h.congr_deriv ?_
      simp only [speed]
      ring
    have csp : ContinuousOn (fun t => speed (x t)) (Set.Ici 0) :=
      fun t ht => (dsp t ht).continuousWithinAt
    have cD : ContinuousOn (fun t => 1 - 2 * x t 0 - x t 1 - x t 2) (Set.Ici 0) :=
      fun t ht => (dD t ht).continuousWithinAt
    obtain ⟨K, hK0, hK⟩ := prim cD
    obtain ⟨σ, hσ0, hσ⟩ := prim csp
    have hK' : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt K (1 - 2 * x t 0 - x t 1 - x t 2) (Set.Ici 0) t :=
      fun t ht => (hK t ht).hasDerivWithinAt
    have hσ' : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt σ (speed (x t)) (Set.Ici 0) t :=
      fun t ht => (hσ t ht).hasDerivWithinAt
    have hpos : ∀ t : ℝ, 0 ≤ t → 0 < speed (x t) := by
      have hcst := const_of (f := fun t => speed (x t) * Real.exp (-K t)) (fun t ht => by
        have h := (dsp t ht).mul ((hK' t ht).neg.exp)
        refine h.congr_deriv ?_
        simp only [Pi.neg_apply]
        ring)
      intro t ht
      have h := hcst t ht
      simp only [hK0, neg_zero, Real.exp_zero, mul_one, hx0] at h
      by_contra hcon
      push Not at hcon
      have := mul_nonpos_of_nonpos_of_nonneg hcon (Real.exp_pos (-K t)).le
      linarith
    have hσc : ContinuousOn σ (Set.Ici 0) := fun t ht => (hσ' t ht).continuousWithinAt
    have hσmono : MonotoneOn σ (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hσc ?_ ?_
      · intro t ht
        rw [interior_Ici] at ht
        exact (hσ t (le_of_lt ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(hσ t (le_of_lt ht)).deriv]
        exact (hpos t (le_of_lt ht)).le
    have hσnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ σ t := fun t ht => by
      have := hσmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
      rwa [hσ0] at this
    have dEi : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun t => Real.exp (2 * σ t))
        (Real.exp (2 * σ t) * (2 * speed (x t))) (Set.Ici 0) t := fun t ht =>
      ((hσ' t ht).const_mul 2).exp
    have dCs : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun t => cC (σ t))
        (2 * cS (σ t) * speed (x t)) (Set.Ici 0) t := fun t ht =>
      (hC (σ t)).comp_hasDerivWithinAt t (hσ' t ht)
    have dSs : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun t => cS (σ t))
        (cC (σ t) * speed (x t)) (Set.Ici 0) t := fun t ht =>
      (hS (σ t)).comp_hasDerivWithinAt t (hσ' t ht)
    have k1 := const_of (f := fun t => Real.exp (2 * σ t) * (x t 1 + x t 2 - 1 / 2))
      (fun t ht => by
        have h := (dEi t ht).mul (((d1 t ht).add (d2 t ht)).sub_const (1 / 2))
        refine h.congr_deriv ?_
        simp only [Pi.add_apply]
        ring)
    have k2 := const_of (f := fun t => Real.exp (2 * σ t) * ((speed (x t) - 1 / 2) * cC (σ t)
        - ((1 - 2 * x t 0 - x t 1 - x t 2) + 2 * (speed (x t) - 1 / 2)) * cS (σ t)))
      (fun t ht => by
        have h := (dEi t ht).mul ((((dsp t ht).sub_const (1 / 2)).mul (dCs t ht)).sub
          (((dD t ht).add (((dsp t ht).sub_const (1 / 2)).const_mul 2)).mul (dSs t ht)))
        refine h.congr_deriv ?_
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
        ring)
    have k3 := const_of (f := fun t => Real.exp (2 * σ t) *
        (((1 - 2 * x t 0 - x t 1 - x t 2) + 2 * (speed (x t) - 1 / 2)) * cC (σ t)
        - 2 * ((speed (x t) - 1 / 2) * cS (σ t))))
      (fun t ht => by
        have h := (dEi t ht).mul ((((dD t ht).add
          (((dsp t ht).sub_const (1 / 2)).const_mul 2)).mul (dCs t ht)).sub
          ((((dsp t ht).sub_const (1 / 2)).mul (dSs t ht)).const_mul 2))
        refine h.congr_deriv ?_
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
        ring)
    have hxY : ∀ t : ℝ, 0 ≤ t → x t = Y A B q (σ t) := by
      intro t ht
      have e1 := k1 t ht
      have e2 := k2 t ht
      have e3 := k3 t ht
      simp only [hσ0, hx0, C0, S0, mul_zero, Real.exp_zero, one_mul, mul_one, sub_zero] at e1 e2 e3
      rw [← hq] at e1
      rw [← hA] at e2
      rw [← hB] at e3
      have hEE : pE (σ t) * Real.exp (2 * σ t) = 1 := by
        rw [pE, ← Real.exp_add]; simp
      have hcs := CS (σ t)
      have f1 : G A B (σ t) - 1 / 2 = speed (x t) - 1 / 2 := by
        rw [← e2, ← e3]
        simp only [G]
        linear_combination (speed (x t) - 1 / 2) * (cC (σ t) ^ 2 - 2 * cS (σ t) ^ 2) * hEE
          + (speed (x t) - 1 / 2) * hcs
      have f2 : DD A B (σ t) = 1 - 2 * x t 0 - x t 1 - x t 2 := by
        rw [← e2, ← e3]
        simp only [DD]
        linear_combination (1 - 2 * x t 0 - x t 1 - x t 2) * (cC (σ t) ^ 2 - 2 * cS (σ t) ^ 2) * hEE
          + (1 - 2 * x t 0 - x t 1 - x t 2) * hcs
      have f3 : q * pE (σ t) = x t 1 + x t 2 - 1 / 2 := by
        rw [← e1]
        linear_combination (x t 1 + x t 2 - 1 / 2) * hEE
      have hspt : speed (x t) = 3 * x t 0 + 2 * x t 1 + x t 2 - 1 := rfl
      rw [hspt] at f1
      apply ext3
      · show x t 0 = 1 / 4 - (DD A B (σ t) + q * pE (σ t)) / 2
        linarith
      · show x t 1 = 1 / 4 + (G A B (σ t) - 1 / 2) + 3 / 2 * DD A B (σ t) + q * pE (σ t) / 2
        linarith
      · show x t 2 = 1 / 4 + q * pE (σ t) / 2 - (G A B (σ t) - 1 / 2) - 3 / 2 * DD A B (σ t)
        linarith
    have hge : ∀ t : ℝ, 0 ≤ t → c ≤ speed (x t) := by
      intro t ht
      rw [hxY t ht, speedY]
      exact hcG _ (hσnn t ht)
    have hld : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun t => σ t - c * t) (speed (x t) - c * 1) t :=
      fun t ht => (hσ t ht).sub ((hasDerivAt_id t).const_mul c)
    have hlin : MonotoneOn (fun t => σ t - c * t) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t ht => (hld t ht).continuousAt.continuousWithinAt) ?_ ?_
      · intro t ht
        rw [interior_Ici] at ht
        exact (hld t (le_of_lt ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(hld t (le_of_lt ht)).deriv]
        linarith [hge t (le_of_lt ht)]
    have hσtop : Tendsto σ atTop atTop := by
      refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop hc)
      filter_upwards [eventually_ge_atTop 0] with t ht
      have := hlin (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
      simp only [hσ0, mul_zero, sub_zero] at this
      simp only [id]
      linarith
    refine ((tY A B q).comp hσtop).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (hxY t ht).symm
