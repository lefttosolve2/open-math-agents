import OMAStatements.S_mo_408559
import Mathlib

open OMA.S_mo_408559

open scoped ContDiff Manifold
open Real Set

namespace OMA.Pf408559

noncomputable def f (p : ℝ × ℝ) : ℝ := Real.exp p.1 * Real.sin p.2

lemma f_contDiff : ContDiff ℝ ∞ f :=
  (Real.contDiff_exp.comp contDiff_fst).mul (Real.contDiff_sin.comp contDiff_snd)

lemma f_hasFDerivAt (p : ℝ × ℝ) : HasFDerivAt f (Real.exp p.1 • (Real.cos p.2 •
    ContinuousLinearMap.snd ℝ ℝ ℝ) + Real.sin p.2 • (Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => Real.exp q.1) (Real.exp p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_exp p.1).comp_hasFDerivAt p (hasFDerivAt_fst)
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => Real.sin q.2) (Real.cos p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
    (Real.hasDerivAt_sin p.2).comp_hasFDerivAt p (hasFDerivAt_snd)
  exact h1.mul h2

lemma f_surj (p : ℝ × ℝ) : Function.Surjective (fderiv ℝ f p) := by
  intro r
  refine ⟨(r * Real.sin p.2 / Real.exp p.1, r * Real.cos p.2 / Real.exp p.1), ?_⟩
  rw [(f_hasFDerivAt p).fderiv]
  have he : Real.exp p.1 ≠ 0 := (Real.exp_pos _).ne'
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', smul_eq_mul]
  field_simp
  rw [Real.cos_sq_add_sin_sq, mul_one]

def Dif (A B : Set (ℝ × ℝ)) : Prop :=
  ∃ φ ψ : ℝ × ℝ → ℝ × ℝ, MapsTo φ A B ∧ MapsTo ψ B A ∧ LeftInvOn ψ φ A ∧ LeftInvOn φ ψ B ∧
    ContDiffOn ℝ ∞ φ A ∧ ContDiffOn ℝ ∞ ψ B

lemma Dif.rfl' (A : Set (ℝ × ℝ)) : Dif A A :=
  ⟨id, id, mapsTo_id _, mapsTo_id _, fun _ _ => rfl, fun _ _ => rfl, contDiffOn_id, contDiffOn_id⟩

lemma Dif.symm' {A B : Set (ℝ × ℝ)} (h : Dif A B) : Dif B A := by
  obtain ⟨φ, ψ, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨ψ, φ, h2, h1, h4, h3, h6, h5⟩

lemma Dif.trans' {A B C : Set (ℝ × ℝ)} (h : Dif A B) (h' : Dif B C) : Dif A C := by
  obtain ⟨φ, ψ, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨φ', ψ', h1', h2', h3', h4', h5', h6'⟩ := h'
  exact ⟨φ' ∘ φ, ψ ∘ ψ', h1'.comp h1, h2.comp h2', h3.comp h3' h1, h4'.comp h4 h2',
    h5'.comp h5 h1, h6.comp h6' h2'⟩

lemma dif_neg (a : ℝ) : Dif (f ⁻¹' {a}) (f ⁻¹' {-a}) := by
  refine ⟨fun p => (p.1, p.2 + π), fun p => (p.1, p.2 - π), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [mem_preimage, mem_singleton_iff, f] at hp ⊢
    rw [Real.sin_add_pi, ← hp]; ring
  · intro p hp
    simp only [mem_preimage, mem_singleton_iff, f] at hp ⊢
    rw [Real.sin_sub_pi]; linarith
  · intro p _; simp
  · intro p _; simp
  · exact (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contDiffOn
  · exact (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn

lemma arctan_cot {y : ℝ} (hy : 0 < Real.sin y) :
    Real.cos (Real.arctan (Real.cos y / Real.sin y)) = Real.sin y ∧
    Real.sin (Real.arctan (Real.cos y / Real.sin y)) = Real.cos y := by
  have hs : √(1 + (Real.cos y / Real.sin y) ^ 2) = 1 / Real.sin y := by
    have h1 : 1 + (Real.cos y / Real.sin y) ^ 2 = (1 / Real.sin y) ^ 2 := by
      field_simp
      nlinarith [Real.sin_sq_add_cos_sq y]
    rw [h1, Real.sqrt_sq (by positivity)]
  rw [Real.cos_arctan, Real.sin_arctan, hs]
  constructor
  · field_simp
  · field_simp

lemma sin_two_cos_two {y : ℝ} (hy : Real.sin y = 0) : Real.sin (2 * y) = 0 ∧ Real.cos (2 * y) = 1 := by
  constructor
  · rw [Real.sin_two_mul, hy]; ring
  · rw [Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq y]

lemma dif_pos {c : ℝ} (hc : 0 < c) : Dif (f ⁻¹' {c}) (f ⁻¹' {0}) := by
  refine ⟨fun p => (Real.cos p.2 / Real.sin p.2,
      (p.2 - π / 2 + Real.arctan (Real.cos p.2 / Real.sin p.2)) / 2),
    fun p => (Real.log c - Real.log (Real.cos (Real.arctan p.1)), 2 * p.2 + π / 2 - Real.arctan p.1),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    simp only [mem_preimage, mem_singleton_iff, f] at hq ⊢
    have hsin : 0 < Real.sin q.2 := by
      have := hq ▸ hc
      exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 this
    obtain ⟨h1, h2⟩ := arctan_cot hsin
    set θ := Real.arctan (Real.cos q.2 / Real.sin q.2)
    set v := (q.2 - π / 2 + θ) / 2
    have hcos : Real.cos (2 * v) = 1 := by
      have : 2 * v = (q.2 + θ) - π / 2 := by simp only [v]; ring
      rw [this, Real.cos_sub_pi_div_two, Real.sin_add, h1, h2]
      nlinarith [Real.sin_sq_add_cos_sq q.2]
    have hsv : Real.sin v = 0 := by
      rw [Real.cos_two_mul] at hcos
      have : Real.sin v ^ 2 = 0 := by nlinarith [Real.sin_sq_add_cos_sq v]
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    rw [hsv, mul_zero]
  · intro p hp
    simp only [mem_preimage, mem_singleton_iff, f] at hp ⊢
    have hsin : Real.sin p.2 = 0 := by
      rcases mul_eq_zero.1 hp with h | h
      · exact absurd h (Real.exp_pos _).ne'
      · exact h
    obtain ⟨hs2, hc2⟩ := sin_two_cos_two hsin
    have hca := Real.cos_arctan_pos p.1
    rw [Real.exp_sub, Real.exp_log hc, Real.exp_log hca,
      show 2 * p.2 + π / 2 - Real.arctan p.1 = 2 * p.2 + (π / 2 - Real.arctan p.1) by ring,
      Real.sin_add, hs2, hc2, Real.sin_pi_div_two_sub]
    field_simp
    ring
  · intro q hq
    simp only [mem_preimage, mem_singleton_iff, f] at hq
    have hsin : 0 < Real.sin q.2 := by
      have := hq ▸ hc
      exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 this
    obtain ⟨h1, -⟩ := arctan_cot hsin
    simp only
    rw [h1]
    ext
    · simp only
      rw [← hq, Real.log_mul (Real.exp_pos _).ne' hsin.ne', Real.log_exp]; ring
    · simp only; ring
  · intro p hp
    simp only [mem_preimage, mem_singleton_iff, f] at hp
    have hsin : Real.sin p.2 = 0 := by
      rcases mul_eq_zero.1 hp with h | h
      · exact absurd h (Real.exp_pos _).ne'
      · exact h
    obtain ⟨hs2, hc2⟩ := sin_two_cos_two hsin
    have hY : 2 * p.2 + π / 2 - Real.arctan p.1 = 2 * p.2 + (π / 2 - Real.arctan p.1) := by ring
    have hsY : Real.sin (2 * p.2 + π / 2 - Real.arctan p.1) = Real.cos (Real.arctan p.1) := by
      rw [hY, Real.sin_add, hs2, hc2, Real.sin_pi_div_two_sub]; ring
    have hcY : Real.cos (2 * p.2 + π / 2 - Real.arctan p.1) = Real.sin (Real.arctan p.1) := by
      rw [hY, Real.cos_add, hs2, hc2, Real.cos_pi_div_two_sub]; ring
    have hx : Real.cos (2 * p.2 + π / 2 - Real.arctan p.1) / Real.sin (2 * p.2 + π / 2 - Real.arctan p.1)
        = p.1 := by
      rw [hsY, hcY, ← Real.tan_eq_sin_div_cos, Real.tan_arctan]
    simp only
    rw [hx]
    ext
    · rfl
    · simp only; ring
  · have hU : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Real.cos p.2 / Real.sin p.2) {p | Real.sin p.2 ≠ 0} :=
      (Real.contDiff_cos.comp contDiff_snd).contDiffOn.div
        (Real.contDiff_sin.comp contDiff_snd).contDiffOn (fun p hp => hp)
    have hsub : f ⁻¹' {c} ⊆ {p | Real.sin p.2 ≠ 0} := by
      intro q hq
      simp only [mem_preimage, mem_singleton_iff, f] at hq
      simp only [mem_setOf_eq]
      intro h; rw [h, mul_zero] at hq; exact hc.ne' hq.symm
    refine (hU.prodMk ?_).mono hsub
    exact ((contDiffOn_id.comp contDiff_snd.contDiffOn (mapsTo_univ _ _)).sub contDiffOn_const |>.add
      (Real.contDiff_arctan.comp_contDiffOn hU) |>.div_const _ )
  · refine ContDiff.contDiffOn ?_
    refine ContDiff.prodMk ?_ ?_
    · exact contDiff_const.sub ((Real.contDiff_cos.comp (Real.contDiff_arctan.comp contDiff_fst)).log
        (fun p => (Real.cos_arctan_pos _).ne'))
    · exact ((contDiff_const.mul contDiff_snd).add contDiff_const).sub (Real.contDiff_arctan.comp contDiff_fst)

lemma dif_zero (a : ℝ) : Dif (f ⁻¹' {a}) (f ⁻¹' {0}) := by
  rcases lt_trichotomy a 0 with h | h | h
  · exact (dif_neg a).trans' (dif_pos (by linarith))
  · subst h; exact Dif.rfl' _
  · exact dif_pos h

lemma dif_all (a b : ℝ) : Dif (f ⁻¹' {a}) (f ⁻¹' {b}) := (dif_zero a).trans' (dif_zero b).symm'

lemma preconn (δ : ℝ) (hδ : 0 < δ) : IsPreconnected (f ⁻¹' Ioo (-δ) δ) := by
  have hmem : ∀ p : ℝ × ℝ, p ∈ f ⁻¹' Ioo (-δ) δ ↔ |Real.exp p.1 * Real.sin p.2| < δ := by
    intro p; simp only [mem_preimage, mem_Ioo, f, abs_lt]
  refine isPreconnected_of_forall ((0 : ℝ), (0 : ℝ)) ?_
  rintro ⟨a, b⟩ hab
  set m := min a (Real.log δ - 1)
  have hm : Real.exp m < δ := by
    calc Real.exp m ≤ Real.exp (Real.log δ - 1) := Real.exp_le_exp.2 (min_le_right _ _)
      _ < Real.exp (Real.log δ) := Real.exp_lt_exp.2 (by linarith)
      _ = δ := Real.exp_log hδ
  set H1 := (fun s : ℝ => (s, b)) '' Icc m a
  set V := range (fun r : ℝ => (m, r))
  set H0 := range (fun s : ℝ => (s, (0:ℝ)))
  refine ⟨(H1 ∪ V) ∪ H0, ?_, ?_, ?_, ?_⟩
  · rintro p ((hp | hp) | hp)
    · obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := hp
      rw [hmem] at hab ⊢
      simp only at hab ⊢
      rw [abs_mul, Real.abs_exp] at hab ⊢
      calc Real.exp s * |Real.sin b| ≤ Real.exp a * |Real.sin b| := by
            gcongr
        _ < δ := hab
    · obtain ⟨r, rfl⟩ := hp
      rw [hmem]
      simp only
      rw [abs_mul, Real.abs_exp]
      calc Real.exp m * |Real.sin r| ≤ Real.exp m * 1 := by
            gcongr; exact Real.abs_sin_le_one r
        _ < δ := by linarith
    · obtain ⟨s, rfl⟩ := hp
      rw [hmem]; simpa using hδ
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inl (Or.inl ⟨a, ⟨min_le_left _ _, le_refl a⟩, rfl⟩)
  · have h1 : IsPreconnected H1 := isPreconnected_Icc.image _ (by fun_prop)
    have h2 : IsPreconnected V := isPreconnected_range (by fun_prop)
    have h3 : IsPreconnected H0 := isPreconnected_range (by fun_prop)
    have h12 : IsPreconnected (H1 ∪ V) :=
      h1.union (m, b) ⟨m, ⟨le_refl m, min_le_left _ _⟩, rfl⟩ ⟨b, rfl⟩ h2
    exact h12.union (m, 0) (Or.inr ⟨0, rfl⟩) ⟨m, rfl⟩ h3

lemma not_bundle {F : Type} [TopologicalSpace F] (e : Bundle.Trivialization F f)
    (hb : (0:ℝ) ∈ e.baseSet) : False := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 e.open_baseSet 0 hb
  set S := f ⁻¹' Ioo (-δ) δ
  have hS : IsPreconnected S := preconn δ hδ
  have hSsrc : S ⊆ e.source := by
    rw [e.source_eq]
    intro p hp
    apply hball
    simp only [S, mem_preimage, mem_Ioo] at hp
    simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact hp
  have hcont : ContinuousOn e S := e.toOpenPartialHomeomorph.continuousOn.mono hSsrc
  have himg : IsPreconnected (Prod.snd '' (e '' S)) :=
    (hS.image _ hcont).image _ continuous_snd.continuousOn
  have htgt : ∀ ξ : F, ((0:ℝ), ξ) ∈ e.target := by
    intro ξ; rw [e.target_eq]; exact ⟨hb, mem_univ _⟩
  have huniv : Prod.snd '' (e '' S) = univ := by
    ext ξ
    simp only [mem_univ, iff_true]
    refine ⟨e (e.toOpenPartialHomeomorph.symm (0, ξ)), ⟨e.toOpenPartialHomeomorph.symm (0, ξ), ?_, rfl⟩, ?_⟩
    · have := e.proj_symm_apply (htgt ξ)
      simp only [S, mem_preimage]
      rw [this]
      simp [hδ]
    · rw [e.apply_symm_apply (htgt ξ)]
  rw [huniv] at himg
  set g : F → ℝ := fun ξ => (e.toOpenPartialHomeomorph.symm (0, ξ)).2
  have hg : ContinuousOn g univ := by
    have : ContinuousOn (fun ξ : F => e.toOpenPartialHomeomorph.symm (0, ξ)) univ :=
      e.toOpenPartialHomeomorph.continuousOn_symm.comp (by fun_prop) (fun ξ _ => htgt ξ)
    exact continuous_snd.comp_continuousOn this
  have hval : ∀ p : ℝ × ℝ, f p = 0 → g (e p).2 = p.2 := by
    intro p hp
    have hps : p ∈ e.source := by rw [e.mem_source, hp]; exact hb
    have h1 : e p = (0, (e p).2) := by
      rw [← e.mk_proj_snd hps, hp]
    simp only [g]
    rw [← h1]
    have := e.toOpenPartialHomeomorph.left_inv hps
    rw [e.coe_coe] at this
    rw [this]
  have hp0 : f ((0:ℝ), (0:ℝ)) = 0 := by simp [f]
  have hp1 : f ((0:ℝ), π) = 0 := by simp [f]
  have hivt := himg.intermediate_value (mem_univ (e ((0:ℝ), (0:ℝ))).2) (mem_univ (e ((0:ℝ), π)).2) hg
  rw [hval _ hp0, hval _ hp1] at hivt
  have hmid : π / 2 ∈ Icc ((0:ℝ), (0:ℝ)).2 ((0:ℝ), π).2 :=
    ⟨by simp only; linarith [Real.pi_pos], by simp only; linarith [Real.pi_pos]⟩
  obtain ⟨ξ, -, hξ⟩ := hivt hmid
  have hq := e.proj_symm_apply (htgt ξ)
  simp only [g] at hξ
  simp only [f, hξ, Real.sin_pi_div_two, mul_one] at hq
  exact (Real.exp_pos _).ne' hq

theorem existence : ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E)
    (_ : FiniteDimensional ℝ E) (M : Type) (_ : TopologicalSpace M) (_ : ChartedSpace E M)
    (_ : IsManifold 𝓘(ℝ, E) ∞ M) (_ : T2Space M) (_ : SecondCountableTopology M)
    (E' : Type) (_ : NormedAddCommGroup E') (_ : NormedSpace ℝ E')
    (_ : FiniteDimensional ℝ E') (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace E' N)
    (_ : IsManifold 𝓘(ℝ, E') ∞ N) (_ : T2Space N) (_ : SecondCountableTopology N)
    (f : M → N),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E') ∞ f ∧
    (∀ x : M, Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E') f x)) ∧
    (∀ a b : N, AreDiffeomorphic (E := E) (f ⁻¹' {a}) (f ⁻¹' {b})) ∧
    ¬ IsSmoothFiberBundle (E := E) (E' := E') f := by
  refine ⟨ℝ × ℝ, inferInstance, inferInstance, inferInstance, ℝ × ℝ, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ℝ, inferInstance, inferInstance, inferInstance, ℝ,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, f, ?_, ?_, ?_, ?_⟩
  · exact contMDiff_iff_contDiff.2 f_contDiff
  · intro x
    rw [mfderiv_eq_fderiv]
    exact f_surj x
  · intro a b
    obtain ⟨φ, ψ, h1, h2, h3, h4, h5, h6⟩ := dif_all a b
    exact ⟨φ, ψ, h1, h2, h3, h4, contMDiffOn_iff_contDiffOn.2 h5, contMDiffOn_iff_contDiffOn.2 h6⟩
  · intro h
    obtain ⟨EF, _, _, _, F, _, _, _, e, hb, -, -⟩ := h 0
    exact not_bundle e hb

end OMA.Pf408559

theorem OMA.solution : type_of% @OMA.S_mo_408559.main := OMA.Pf408559.existence
