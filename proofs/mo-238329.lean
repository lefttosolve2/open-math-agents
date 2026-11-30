import OMAStatements.S_mo_238329

namespace OMA.Mo238329

open Filter Topology

lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun t : ℝ => (f t : ℂ)) ((deriv f x : ℝ) : ℂ) x := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf.hasDerivAt
  simpa [Function.comp_def, Complex.ofRealCLM_apply] using h

lemma deriv_ofReal_id (t : ℝ) : deriv (fun s : ℝ => (s : ℂ)) t = 1 := by
  have h := hasDerivAt_ofReal_comp (f := id) (differentiableAt_id (x := t))
  simpa using h.deriv

lemma arcDeriv_ofReal_eq (g : ℝ → ℝ) (hg : ∀ n : ℕ, ContDiff ℝ n g) :
    ∀ n : ℕ, ∀ t : ℝ,
      OMA.S_mo_238329.arcDeriv (fun s : ℝ => (s : ℂ)) (fun s : ℝ => (g s : ℂ)) n t =
        ((iteratedDeriv n g t : ℝ) : ℂ)
  | 0, t => by
    simp [OMA.S_mo_238329.arcDeriv]
  | n + 1, t => by
    have ih : OMA.S_mo_238329.arcDeriv (fun s : ℝ => (s : ℂ)) (fun s : ℝ => (g s : ℂ)) n =
        fun s => ((iteratedDeriv n g s : ℝ) : ℂ) :=
      funext (arcDeriv_ofReal_eq g hg n)
    have hdiff : DifferentiableAt ℝ (iteratedDeriv n g) t :=
      ((hg (n + 1)).differentiable_iteratedDeriv n (by norm_cast; omega)).differentiableAt
    have hderiv : deriv (fun s : ℝ => ((iteratedDeriv n g s : ℝ) : ℂ)) t =
        ((deriv (iteratedDeriv n g) t : ℝ) : ℂ) :=
      (hasDerivAt_ofReal_comp hdiff).deriv
    simp only [OMA.S_mo_238329.arcDeriv, ih, hderiv, deriv_ofReal_id, div_one, iteratedDeriv_succ]

lemma iteratedDeriv_eq_zero_of_eq_zero_le {g : ℝ → ℝ}
    (hg : ∀ n : ℕ, ContDiff ℝ n g) {a : ℝ} (h0 : ∀ t ≤ a, g t = 0) :
    ∀ n : ℕ, ∀ t ≤ a, iteratedDeriv n g t = 0
  | 0, t, ht => by
    simpa using h0 t ht
  | n + 1, t, ht => by
    have ih := iteratedDeriv_eq_zero_of_eq_zero_le hg h0 n
    have hlt : ∀ s < a, iteratedDeriv (n + 1) g s = 0 := by
      intro s hs
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv n g =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds hs) fun u hu => ih u (le_of_lt hu)
      rw [hev.deriv_eq, deriv_const]
    rcases lt_or_eq_of_le ht with hlt_t | rfl
    · exact hlt t hlt_t
    · have hcont : Continuous (iteratedDeriv (n + 1) g) :=
        (hg (n + 1)).continuous_iteratedDeriv (n + 1) le_rfl
      have h1 : Tendsto (iteratedDeriv (n + 1) g) (𝓝[<] t) (𝓝 (iteratedDeriv (n + 1) g t)) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (iteratedDeriv (n + 1) g) (𝓝[<] t) (𝓝 0) :=
        tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun s hs => (hlt s hs).symm)
      exact tendsto_nhds_unique h1 h2

lemma smoothTransition_zero_step {C r : ℝ} (hC : 0 < C) (hr : 0 < r)
    (hbound : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv n Real.smoothTransition t| ≤ C * (n.factorial : ℝ) * r ^ n)
    {a : ℝ} (ha0 : 0 ≤ a) (hzero : ∀ t ≤ a, Real.smoothTransition t = 0)
    {x : ℝ} (hax : a < x) (hx1 : x ≤ 1) (hxa : x - a ≤ 1 / (2 * r)) :
    Real.smoothTransition x = 0 := by
  have hg : ∀ n : ℕ, ContDiff ℝ n Real.smoothTransition := fun n =>
    Real.smoothTransition.contDiff (n := (n : ℕ∞))
  have hderiv0 : ∀ k : ℕ, iteratedDeriv k Real.smoothTransition a = 0 := fun k =>
    iteratedDeriv_eq_zero_of_eq_zero_le hg hzero k a le_rfl
  have h_le : ∀ n : ℕ, |Real.smoothTransition x| ≤ C * (1 / 2 : ℝ) ^ (n + 1) := by
    intro n
    have hcd : ContDiffOn ℝ n Real.smoothTransition (Set.uIcc a x) :=
      (hg n).contDiffOn
    have hu : UniqueDiffOn ℝ (Set.uIcc a x) := by
      rw [Set.uIcc_of_le (le_of_lt hax)]
      exact uniqueDiffOn_Icc hax
    have hdiff_on : DifferentiableOn ℝ
        (iteratedDerivWithin n Real.smoothTransition (Set.uIcc a x)) (Set.uIoo a x) := by
      have heq : Set.EqOn (iteratedDerivWithin n Real.smoothTransition (Set.uIcc a x))
          (iteratedDeriv n Real.smoothTransition) (Set.uIcc a x) := fun y hy =>
        iteratedDerivWithin_eq_iteratedDeriv hu ((hg n).contDiffAt) hy
      have hdiff_iter : Differentiable ℝ (iteratedDeriv n Real.smoothTransition) :=
        (hg (n + 1)).differentiable_iteratedDeriv n (by norm_cast; omega)
      refine hdiff_iter.differentiableOn.congr (fun y hy => heq ?_)
      rw [Set.uIcc_of_le (le_of_lt hax)]
      rw [Set.uIoo_of_le (le_of_lt hax)] at hy
      exact Set.Ioo_subset_Icc_self hy
    obtain ⟨ξ, hξ_mem, hrem⟩ := taylor_mean_remainder_lagrange (ne_of_lt hax) hcd hdiff_on
    have hcoeff0 : ∀ k : ℕ, taylorCoeffWithin Real.smoothTransition k (Set.uIcc a x) a = 0 := by
      intro k
      simp only [taylorCoeffWithin]
      rw [iteratedDerivWithin_eq_iteratedDeriv hu ((hg k).contDiffAt) Set.left_mem_uIcc,
        hderiv0 k, smul_zero]
    have htay : taylorWithinEval Real.smoothTransition n (Set.uIcc a x) a x = 0 := by
      simp [taylorWithinEval, taylorWithin, hcoeff0]
    rw [htay, sub_zero] at hrem
    have hξ_Ioo : ξ ∈ Set.Ioo a x := by
      rwa [Set.uIoo_of_le (le_of_lt hax)] at hξ_mem
    have hξ_uIcc : ξ ∈ Set.uIcc a x := by
      rw [Set.uIcc_of_le (le_of_lt hax)]
      exact Set.Ioo_subset_Icc_self hξ_Ioo
    have hξ_Icc : ξ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans ha0 (le_of_lt hξ_Ioo.1), le_trans (le_of_lt hξ_Ioo.2) hx1⟩
    rw [iteratedDerivWithin_eq_iteratedDeriv hu ((hg (n + 1)).contDiffAt) hξ_uIcc] at hrem
    have hfact_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := by positivity
    have hxa_nonneg : 0 ≤ x - a := sub_nonneg.mpr (le_of_lt hax)
    calc
      |Real.smoothTransition x|
          = |iteratedDeriv (n + 1) Real.smoothTransition ξ * (x - a) ^ (n + 1) /
              ((n + 1).factorial : ℝ)| := by rw [hrem]
      _ = |iteratedDeriv (n + 1) Real.smoothTransition ξ| * (x - a) ^ (n + 1) /
            ((n + 1).factorial : ℝ) := by
          rw [abs_div, abs_mul, abs_of_nonneg (pow_nonneg hxa_nonneg _), abs_of_pos hfact_pos]
      _ ≤ (C * ((n + 1).factorial : ℝ) * r ^ (n + 1)) * (x - a) ^ (n + 1) /
            ((n + 1).factorial : ℝ) := by
          gcongr
          exact hbound (n + 1) ξ hξ_Icc
      _ = C * (r * (x - a)) ^ (n + 1) := by
          rw [mul_pow]
          field_simp
      _ ≤ C * (1 / 2 : ℝ) ^ (n + 1) := by
          have hrxa : r * (x - a) ≤ 1 / 2 := by
            calc
              r * (x - a) ≤ r * (1 / (2 * r)) := by gcongr
              _ = 1 / 2 := by field_simp
          gcongr
  have htend : Tendsto (fun n : ℕ => C * (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    simpa using h1.const_mul C
  have habs_le : |Real.smoothTransition x| ≤ 0 :=
    ge_of_tendsto htend (Eventually.of_forall h_le)
  exact abs_nonpos_iff.mp habs_le

end OMA.Mo238329

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238329.main) := by
  intro hmain
  let z : ℝ → ℂ := fun t => (t : ℂ)
  let g : ℝ → ℂ := fun t => (Real.smoothTransition t : ℂ)
  have hz_smooth : ∀ n : ℕ, ContDiff ℝ n z := fun n =>
    Complex.ofRealCLM.contDiff.of_le le_top
  have hg_real_smooth : ∀ n : ℕ, ContDiff ℝ n Real.smoothTransition := fun n =>
    Real.smoothTransition.contDiff (n := (n : ℕ∞))
  have hg_smooth : ∀ n : ℕ, ContDiff ℝ n g := fun n =>
    (Complex.ofRealCLM.contDiff.of_le le_top).comp (hg_real_smooth n)
  have hz_inj : Set.InjOn z (Set.Icc 0 1) := fun x _ y _ hxy =>
    Complex.ofReal_injective hxy
  have hz_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv z t ≠ 0 := fun t _ => by
    rw [OMA.Mo238329.deriv_ofReal_id t]
    exact one_ne_zero
  obtain ⟨C, r, hC, hr, hbound⟩ := hmain z g hz_smooth hg_smooth hz_inj hz_deriv
  have hbound_real : ∀ n : ℕ, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv n Real.smoothTransition t| ≤ C * (n.factorial : ℝ) * r ^ n := by
    intro n t ht
    have h1 := hbound n t ht
    rw [OMA.Mo238329.arcDeriv_ofReal_eq Real.smoothTransition hg_real_smooth n t,
      Complex.norm_real, Real.norm_eq_abs] at h1
    exact h1
  set δ : ℝ := 1 / (2 * r)
  have hδ : 0 < δ := by positivity
  have hstep : ∀ k : ℕ, ∀ t ≤ min (1 : ℝ) ((k : ℝ) * δ), Real.smoothTransition t = 0 := by
    intro k
    induction k with
    | zero =>
      intro t ht
      have ht0 : t ≤ 0 := le_trans ht (by simp)
      exact Real.smoothTransition.zero_of_nonpos ht0
    | succ k ih =>
      intro t ht
      set a : ℝ := min (1 : ℝ) ((k : ℝ) * δ)
      by_cases hta : t ≤ a
      · exact ih t hta
      · have hta' : a < t := lt_of_not_ge hta
        have ha0 : 0 ≤ a := le_min zero_le_one (by positivity)
        have ht1 : t ≤ 1 := le_trans ht (min_le_left _ _)
        have ha_lt_one : a < 1 := lt_of_lt_of_le hta' ht1
        have ha_eq : a = (k : ℝ) * δ := by
          unfold a at ha_lt_one ⊢
          rcases min_cases (1 : ℝ) ((k : ℝ) * δ) with ⟨h, _⟩ | ⟨h, _⟩
          · linarith
          · exact h
        have hta_le : t - a ≤ δ := by
          have ht_le : t ≤ ((k + 1 : ℕ) : ℝ) * δ := le_trans ht (min_le_right _ _)
          push_cast at ht_le
          linarith
        exact OMA.Mo238329.smoothTransition_zero_step hC hr hbound_real ha0 ih hta' ht1 hta_le
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hkδ : 1 ≤ (k : ℝ) * δ := by
    have := (div_lt_iff₀ hδ).mp hk
    linarith
  have h1_zero : Real.smoothTransition 1 = 0 :=
    hstep k 1 (by simp [min_eq_left hkδ])
  have h1_one : Real.smoothTransition 1 = 1 :=
    Real.smoothTransition.one_of_one_le le_rfl
  linarith
