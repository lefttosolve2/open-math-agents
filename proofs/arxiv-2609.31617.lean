import OMAStatements.S_arxiv_2609_31617

open Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_31617.main := by
  intro I lam σ τ H φ hI hIc hH hH' hlam hσ hτ hστ hφ hode h0 h1 hτ0 hpos
  have hsub : Icc σ τ ⊆ I := hIc.out hσ hτ
  have hHc : ContinuousOn H I := hH.continuousOn
  have hφd : ∀ s ∈ I, HasDerivAt φ (deriv φ s) s := fun s hs =>
    ((hφ.differentiableOn (by norm_num)).differentiableAt (hI.mem_nhds hs)).hasDerivAt
  have hd2 : ∀ s ∈ I, HasDerivAt (deriv φ) (H s * deriv φ s - lam * φ s) s := by
    intro s hs
    have k1 : ContDiffOn ℝ 1 (deriv φ) I := hφ.deriv_of_isOpen hI (by norm_num)
    have h := ((k1.differentiableOn one_ne_zero).differentiableAt (hI.mem_nhds hs)).hasDerivAt
    have e : deriv (deriv φ) s = H s * deriv φ s - lam * φ s := by linarith [hode s hs]
    rwa [e] at h
  have hHd : ∀ s ∈ I, HasDerivAt H (deriv H s) s := fun s hs =>
    ((hH.differentiableOn one_ne_zero).differentiableAt (hI.mem_nhds hs)).hasDerivAt
  have hP : ∀ s ∈ I, HasDerivAt (fun u => ∫ t in σ..u, H t) (H s) s := by
    intro s hs
    apply intervalIntegral.integral_hasDerivAt_right
    · exact (hHc.mono (hIc.uIcc_subset hσ hs)).intervalIntegrable
    · exact hHc.stronglyMeasurableAtFilter hI s hs
    · exact hHc.continuousAt (hI.mem_nhds hs)
  generalize (fun u => ∫ t in σ..u, H t) = P at hP
  have hq : ∀ s ∈ I, HasDerivAt (fun u => Real.exp (-P u)) (-(Real.exp (-P s) * H s)) s := by
    intro s hs
    exact (hP s hs).neg.exp.congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hF : ∀ s ∈ I, HasDerivAt (fun u => Real.exp (-P u) * deriv φ u)
      (-(Real.exp (-P s) * (lam * φ s))) s := by
    intro s hs
    exact ((hq s hs).mul (hd2 s hs)).congr_deriv (by ring)
  have hG : ∀ s ∈ I, HasDerivAt
      (fun u => Real.exp (-P u) * (deriv φ u ^ 2 - H u * φ u * deriv φ u + lam * φ u ^ 2))
      (-(Real.exp (-P s) * deriv H s * φ s * deriv φ s)) s := by
    intro s hs
    exact ((hq s hs).mul ((((hd2 s hs).pow 2).sub (((hHd s hs).mul (hφd s hs)).mul (hd2 s hs))).add
      (((hφd s hs).pow 2).const_mul lam))).congr_deriv
      (by simp only [Pi.mul_apply, Pi.pow_apply, Pi.add_apply, Pi.sub_apply]; push_cast; ring)
  generalize hFdef : (fun u => Real.exp (-P u) * deriv φ u) = F at hF
  generalize hGdef :
    (fun u => Real.exp (-P u) * (deriv φ u ^ 2 - H u * φ u * deriv φ u + lam * φ u ^ 2)) = G at hG
  -- Rolle: a critical point `c` of `φ` in `(σ, τ)`
  obtain ⟨c, hc, hc0⟩ := exists_deriv_eq_zero hστ
    (fun x hx => (hφd x (hsub hx)).continuousAt.continuousWithinAt) (h0.trans hτ0.symm)
  have hcI : c ∈ I := hsub (Ioo_subset_Icc_self hc)
  have hFanti : StrictAntiOn F (Icc σ τ) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc σ τ)
      (fun x hx => (hF x (hsub hx)).continuousAt.continuousWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    rw [(hF x (hsub (Ioo_subset_Icc_self hx))).deriv]
    have k1 := Real.exp_pos (-P x)
    have k2 := mul_pos k1 (mul_pos hlam (hpos x hx))
    linarith
  have hFc : F c = 0 := by simp [← hFdef, hc0]
  have hdpos : ∀ x ∈ Ioo σ c, 0 < deriv φ x := by
    intro x hx
    have h := hFanti ⟨hx.1.le, (hx.2.trans hc.2).le⟩ (Ioo_subset_Icc_self hc) hx.2
    rw [hFc, ← hFdef] at h
    exact (pos_iff_pos_of_mul_pos h).mp (Real.exp_pos (-P x))
  have hdneg : ∀ x ∈ Ioo c τ, deriv φ x < 0 := by
    intro x hx
    have h := hFanti (Ioo_subset_Icc_self hc) ⟨(hc.1.trans hx.1).le, hx.2.le⟩ hx.1
    rw [hFc, ← hFdef] at h
    have k1 := Real.exp_pos (-P x)
    by_contra hcon
    rw [not_lt] at hcon
    have k2 := mul_nonneg k1.le hcon
    exact absurd h (not_lt.mpr k2)
  have hGc : 0 < G c := by
    have k1 := Real.exp_pos (-P c)
    have k2 := hpos c hc
    simp only [← hGdef, hc0]
    have e : (0 : ℝ) ^ 2 - H c * φ c * 0 + lam * φ c ^ 2 = lam * φ c ^ 2 := by ring
    rw [e]
    positivity
  intro s hs
  have hsI : s ∈ I := hsub (Ioo_subset_Icc_self hs)
  have hGs : 0 < G s := by
    rcases le_total s c with hsc | hcs
    · have hsub2 : Icc σ c ⊆ I := hIc.out hσ hcI
      have hanti : AntitoneOn G (Icc σ c) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc σ c)
          (fun x hx => (hG x (hsub2 hx)).continuousAt.continuousWithinAt)
          (fun x hx => (hG x (hsub2 (interior_subset hx))).differentiableAt.differentiableWithinAt)
        intro x hx
        rw [(hG x (hsub2 (interior_subset hx))).deriv]
        rw [interior_Icc] at hx
        have k1 := Real.exp_pos (-P x)
        have k2 := hH' x (hsub2 (Ioo_subset_Icc_self hx))
        have k3 := hpos x ⟨hx.1, hx.2.trans hc.2⟩
        have k4 := hdpos x hx
        have : 0 < Real.exp (-P x) * deriv H x * φ x * deriv φ x := by positivity
        linarith
      exact hGc.trans_le (hanti ⟨hs.1.le, hsc⟩ ⟨hc.1.le, le_rfl⟩ hsc)
    · have hsub2 : Icc c s ⊆ I := hIc.out hcI hsI
      have hmono : MonotoneOn G (Icc c s) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc c s)
          (fun x hx => (hG x (hsub2 hx)).continuousAt.continuousWithinAt)
          (fun x hx => (hG x (hsub2 (interior_subset hx))).differentiableAt.differentiableWithinAt)
        intro x hx
        rw [(hG x (hsub2 (interior_subset hx))).deriv]
        rw [interior_Icc] at hx
        have k1 := Real.exp_pos (-P x)
        have k2 := hH' x (hsub2 (Ioo_subset_Icc_self hx))
        have k3 := hpos x ⟨hc.1.trans hx.1, hx.2.trans hs.2⟩
        have k4 : 0 < -deriv φ x := by linarith [hdneg x ⟨hx.1, hx.2.trans hs.2⟩]
        have : 0 < Real.exp (-P x) * deriv H x * φ x * (-deriv φ x) := by positivity
        linarith
      exact hGc.trans_le (hmono ⟨le_rfl, hcs⟩ ⟨hcs, le_rfl⟩ hcs)
  rw [← hGdef] at hGs
  have hψ : 0 < deriv φ s ^ 2 - H s * φ s * deriv φ s + lam * φ s ^ 2 :=
    (pos_iff_pos_of_mul_pos hGs).mp (Real.exp_pos _)
  have e : deriv (deriv φ) s = H s * deriv φ s - lam * φ s := by linarith [hode s hsI]
  rw [e]
  linarith [hψ]
