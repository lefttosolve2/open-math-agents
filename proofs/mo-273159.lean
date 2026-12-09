import OMAStatements.S_mo_273159

open OMA.S_mo_273159

namespace OMA.P273159

lemma line_second {n : ℕ} (H : ℂ → EuclideanSpace ℂ (Fin n)) (W : Set ℂ) (hW : IsOpen W) (h0 : (0 : ℂ) ∈ W)
    (hH : DifferentiableOn ℂ H W) (c : ℂ) :
    deriv (fun s : ℝ => deriv (fun t : ℝ => ‖H (c * (t : ℂ))‖ ^ 2) s) 0 =
      2 * (‖c‖ ^ 2 * ‖deriv H 0‖ ^ 2 +
        inner ℝ (H 0) ((c * c) • deriv (deriv H) 0)) := by
  have hA : AnalyticOnNhd ℂ H W := hH.analyticOnNhd hW
  have hdA : AnalyticOnNhd ℂ (deriv H) W := hA.deriv
  have hD : ∀ w ∈ W, HasDerivAt H (deriv H w) w := fun w hw =>
    ((hA w hw).differentiableAt).hasDerivAt
  have hD2 : ∀ w ∈ W, HasDerivAt (deriv H) (deriv (deriv H) w) w := fun w hw =>
    ((hdA w hw).differentiableAt).hasDerivAt
  have hk : ∀ t : ℝ, HasDerivAt (fun t : ℝ => c * (t : ℂ)) c t := fun t => by
    have := (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    simpa using this
  have hcont : Continuous (fun t : ℝ => c * (t : ℂ)) := by fun_prop
  have hev : ∀ᶠ t : ℝ in nhds 0, c * (t : ℂ) ∈ W := by
    have : (fun t : ℝ => c * (t : ℂ)) ⁻¹' W ∈ nhds (0 : ℝ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hW.mem_nhds h0)
    exact this
  have hpsi : ∀ t : ℝ, c * (t : ℂ) ∈ W →
      HasDerivAt (fun t : ℝ => H (c * (t : ℂ))) (c • deriv H (c * (t : ℂ))) t := by
    intro t ht
    exact HasDerivAt.scomp (𝕜 := ℝ) (𝕜' := ℂ) t (hD _ ht) (hk t)
  have hpsi' : ∀ t : ℝ, c * (t : ℂ) ∈ W →
      HasDerivAt (fun t : ℝ => ‖H (c * (t : ℂ))‖ ^ 2)
        (2 * inner ℝ (H (c * (t : ℂ))) (c • deriv H (c * (t : ℂ)))) t := by
    intro t ht
    exact (hpsi t ht).norm_sq
  have hfun : (fun s : ℝ => deriv (fun t : ℝ => ‖H (c * (t : ℂ))‖ ^ 2) s) =ᶠ[nhds 0]
      (fun s : ℝ => 2 * inner ℝ (H (c * (s : ℂ))) (c • deriv H (c * (s : ℂ)))) := by
    filter_upwards [hev] with s hs
    exact (hpsi' s hs).deriv
  rw [hfun.deriv_eq]
  have h0' : c * ((0 : ℝ) : ℂ) ∈ W := by simpa using h0
  have h1 := hpsi 0 h0'
  have h2 : HasDerivAt (fun t : ℝ => c • deriv H (c * (t : ℂ)))
      (c • (c • deriv (deriv H) (c * ((0 : ℝ) : ℂ)))) 0 := by
    have h3 := HasDerivAt.scomp (𝕜 := ℝ) (𝕜' := ℂ) (g₁ := deriv H) (0 : ℝ)
      (hD2 _ h0') (hk 0)
    exact h3.const_smul c
  have h5 := (h1.inner ℝ h2).const_mul 2
  rw [h5.deriv]
  simp only [Complex.ofReal_zero, mul_zero, smul_smul]
  rw [real_inner_self_eq_norm_sq, norm_smul, mul_pow, real_inner_comm]
  ring

/-- the holomorphic function of one variable obtained by restricting to a complex line -/
noncomputable def Hv {m n : ℕ} (g : EuclideanSpace ℂ (Fin m) → EuclideanSpace ℂ (Fin n))
    (p : EuclideanSpace ℂ (Fin n)) (z₀ v : EuclideanSpace ℂ (Fin m)) : ℂ → EuclideanSpace ℂ (Fin n) :=
  fun w => g (z₀ + w • v) - p

lemma S_eq {m n : ℕ} (U : Set (EuclideanSpace ℂ (Fin m))) (hU : IsOpen U)
    (g : EuclideanSpace ℂ (Fin m) → EuclideanSpace ℂ (Fin n))
    (hg : DifferentiableOn ℂ g U) (p : EuclideanSpace ℂ (Fin n))
    (z₀ : EuclideanSpace ℂ (Fin m)) (hz₀ : z₀ ∈ U) (v : EuclideanSpace ℂ (Fin m)) (c : ℂ) :
    deriv (fun s : ℝ => deriv (fun t : ℝ => ‖g (z₀ + t • (c • v)) - p‖ ^ 2) s) 0 =
      2 * (‖c‖ ^ 2 * ‖deriv (Hv g p z₀ v) 0‖ ^ 2 +
        inner ℝ (Hv g p z₀ v 0) ((c * c) • deriv (deriv (Hv g p z₀ v)) 0)) := by
  have hcont : Continuous (fun w : ℂ => z₀ + w • v) := by fun_prop
  have hW : IsOpen ((fun w : ℂ => z₀ + w • v) ⁻¹' U) := hU.preimage hcont
  have h0 : (0 : ℂ) ∈ ((fun w : ℂ => z₀ + w • v) ⁻¹' U) := by simpa using hz₀
  have hH : DifferentiableOn ℂ (Hv g p z₀ v) ((fun w : ℂ => z₀ + w • v) ⁻¹' U) := by
    have h1 : DifferentiableOn ℂ (fun w : ℂ => z₀ + w • v) Set.univ := by
      apply Differentiable.differentiableOn
      fun_prop
    have h2 := hg.comp (h1.mono (Set.subset_univ _)) (fun w hw => hw)
    exact h2.sub_const p
  have key := line_second (Hv g p z₀ v) _ hW h0 hH c
  rw [← key]
  congr 1
  funext s
  congr 1
  funext t
  have e : ((t : ℝ) • (c • v)) = (c * (t : ℂ)) • v := by
    rw [← Complex.coe_smul, smul_smul, mul_comm]
  simp only [Hv]
  rw [e]

lemma sum_nonneg {m n : ℕ} (U : Set (EuclideanSpace ℂ (Fin m))) (hU : IsOpen U)
    (g : EuclideanSpace ℂ (Fin m) → EuclideanSpace ℂ (Fin n))
    (hg : DifferentiableOn ℂ g U) (p : EuclideanSpace ℂ (Fin n))
    (z₀ : EuclideanSpace ℂ (Fin m)) (hz₀ : z₀ ∈ U) (v : EuclideanSpace ℂ (Fin m)) :
    0 ≤ deriv (fun s : ℝ => deriv (fun t : ℝ => ‖g (z₀ + t • v) - p‖ ^ 2) s) 0 +
      deriv (fun s : ℝ => deriv (fun t : ℝ => ‖g (z₀ + t • (Complex.I • v)) - p‖ ^ 2) s) 0 := by
  have h1 := S_eq U hU g hg p z₀ hz₀ v 1
  have h2 := S_eq U hU g hg p z₀ hz₀ v Complex.I
  simp only [one_smul, norm_one, one_pow, one_mul, Complex.norm_I, Complex.I_mul_I,
    neg_smul, inner_neg_right] at h1 h2
  rw [h1, h2]
  nlinarith [sq_nonneg ‖deriv (Hv g p z₀ v) 0‖]

end OMA.P273159

open OMA.P273159 in
theorem OMA.solution : type_of% @OMA.S_mo_273159.main := by
  intro m n U hU g hg p z₀ hz₀ hcrit N hN
  clear hcrit
  let Jℝ : EuclideanSpace ℂ (Fin m) ≃ₗ[ℝ] EuclideanSpace ℂ (Fin m) :=
    (LinearEquiv.smulOfNeZero ℂ (EuclideanSpace ℂ (Fin m)) Complex.I Complex.I_ne_zero).restrictScalars ℝ
  have hJ : ∀ v, Jℝ v = Complex.I • v := fun v => rfl
  let N' : Submodule ℝ (EuclideanSpace ℂ (Fin m)) := N.map (Jℝ : _ →ₗ[ℝ] _)
  have hdisj : N ⊓ N' = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro v hv
    by_contra hv0
    obtain ⟨hvN, w, hwN, hwv⟩ := hv
    have hwv' : Complex.I • w = v := by rw [← hJ]; exact hwv
    have hw0 : w ≠ 0 := by
      rintro rfl
      apply hv0
      rw [← hwv']
      simp
    have hIv : Complex.I • v = -w := by
      rw [← hwv', smul_smul, Complex.I_mul_I, neg_smul, one_smul]
    have hIvN : Complex.I • v ∈ N := by rw [hIv]; exact N.neg_mem hwN
    have hIv0 : Complex.I • v ≠ 0 := by rw [hIv]; exact neg_ne_zero.mpr hw0
    have a1 := hN v hvN hv0
    have a2 := hN _ hIvN hIv0
    have a3 := sum_nonneg U hU g hg p z₀ hz₀ v
    linarith
  have hfin := Submodule.finrank_sup_add_finrank_inf_eq N N'
  rw [hdisj, finrank_bot] at hfin
  have hN' : Module.finrank ℝ N' = Module.finrank ℝ N := LinearEquiv.finrank_map_eq Jℝ N
  have hle : Module.finrank ℝ ↥(N ⊔ N') ≤ Module.finrank ℝ (EuclideanSpace ℂ (Fin m)) :=
    Submodule.finrank_le _
  rw [finrank_real_of_complex, finrank_euclideanSpace_fin] at hle
  omega

