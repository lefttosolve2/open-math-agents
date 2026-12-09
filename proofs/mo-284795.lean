import OMAStatements.S_mo_284795
import Mathlib

open OMA.S_mo_284795

open Filter Topology

namespace OMA.Pf284795

def X0 : Set (Fin 2 → ℂ) := {z | z 1 ^ 2 = z 0 ^ 3}
noncomputable def f0 (z : Fin 2 → ℂ) : ℂ := z 1 / z 0
def γ (t : ℂ) : Fin 2 → ℂ := ![t ^ 2, t ^ 3]

lemma γ_mem (t : ℂ) : γ t ∈ X0 := by
  simp only [X0, γ, Set.mem_setOf_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

lemma γ_zero : γ 0 = 0 := by
  funext i; fin_cases i <;> simp [γ]

lemma continuous_γ : Continuous γ := by
  unfold γ; fun_prop

lemma f0_γ (t : ℂ) : f0 (γ t) = t := by
  by_cases ht : t = 0
  · subst ht; simp [f0, γ]
  · simp only [f0, γ, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp

lemma eq_zero_of_mem {z : Fin 2 → ℂ} (hz : z ∈ X0) (h0 : z 0 = 0) : z = 0 := by
  simp only [X0, Set.mem_setOf_eq, h0] at hz
  have h1 : z 1 = 0 := by
    have : z 1 ^ 2 = 0 := by rw [hz]; ring
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  funext i; fin_cases i <;> simp [h0, h1]

lemma analytic_proj (i : Fin 2) (z : Fin 2 → ℂ) : AnalyticAt ℂ (fun w : Fin 2 → ℂ => w i) z :=
  (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) i).analyticAt z

lemma isAnalytic : IsAnalyticSubset X0 := by
  intro p
  refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, 1, fun _ z => z 1 ^ 2 - z 0 ^ 3, ?_, ?_⟩
  · intro i z _
    exact ((analytic_proj 1 z).pow 2).sub ((analytic_proj 0 z).pow 3)
  · ext z
    simp [X0, sub_eq_zero]

lemma norm_f0_le {z : Fin 2 → ℂ} (hz : z ∈ X0) : ‖f0 z‖ ≤ Real.sqrt ‖z 0‖ := by
  apply Real.le_sqrt_of_sq_le
  by_cases h0 : z 0 = 0
  · simp [f0, h0]
  · have hz' : z 1 ^ 2 = z 0 ^ 3 := hz
    have hn : ‖z 1‖ ^ 2 = ‖z 0‖ ^ 3 := by
      rw [← norm_pow, ← norm_pow, hz']
    have hpos : 0 < ‖z 0‖ := norm_pos_iff.2 h0
    simp only [f0, norm_div, div_pow, hn]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hpos]

lemma continuousOn_f0 : ContinuousOn f0 X0 := by
  intro p hp
  by_cases h0 : p 0 = 0
  · have hp0 : p = 0 := eq_zero_of_mem hp h0
    subst hp0
    have hf00 : f0 0 = 0 := by simp [f0]
    rw [ContinuousWithinAt, hf00]
    apply squeeze_zero_norm' (a := fun z => Real.sqrt ‖z 0‖)
    · filter_upwards [self_mem_nhdsWithin] with z hz using norm_f0_le hz
    · have : Tendsto (fun z : Fin 2 → ℂ => Real.sqrt ‖z 0‖) (𝓝 0) (𝓝 (Real.sqrt ‖(0 : Fin 2 → ℂ) 0‖)) :=
        ((continuous_apply 0).norm.sqrt).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
  · apply ContinuousAt.continuousWithinAt
    exact (continuous_apply 1).continuousAt.div (continuous_apply 0).continuousAt h0

lemma not_regular_zero : ¬ IsRegularPoint X0 0 := by
  rintro ⟨-, V, hV, h0V, k, g, hg, hXV, hsurj⟩
  set L := fderiv ℂ g 0 with hL
  have hs : HasStrictFDerivAt g L 0 := (hg 0 h0V).hasStrictFDerivAt
  have hzero : ∀ z, z ∈ X0 → z ∈ V → g z = 0 := by
    intro z hz hzV
    have : z ∈ X0 ∩ V := ⟨hz, hzV⟩
    rw [hXV] at this
    exact this.2
  have hγV : ∀ᶠ t in 𝓝 (0:ℂ), γ t ∈ V :=
    continuous_γ.continuousAt.preimage_mem_nhds (by rw [γ_zero]; exact hV.mem_nhds h0V)
  have hγV' : ∀ᶠ t in 𝓝 (0:ℂ), γ (-t) ∈ V :=
    (continuous_γ.comp continuous_neg).continuousAt.preimage_mem_nhds
      (by simp only [Function.comp, neg_zero]; rw [γ_zero]; exact hV.mem_nhds h0V)
  have ho := hs.isLittleO
  set e0 : Fin 2 → ℂ := ![1, 0]
  set e1 : Fin 2 → ℂ := ![0, 1]
  have he0 : ‖e0‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (by intro i; fin_cases i <;> simp [e0])
  have he1 : ‖e1‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 (by intro i; fin_cases i <;> simp [e1])
  have hγsplit : ∀ t, γ t = (t ^ 2) • e0 + (t ^ 3) • e1 := by
    intro t; funext i; fin_cases i <;> simp [γ, e0, e1]
  have hγdiff : ∀ t, γ t - γ (-t) = (2 * t ^ 3) • e1 := by
    intro t; funext i; fin_cases i <;> simp [γ, e1] <;> ring
  -- L e1 = 0
  have hL1 : L e1 = 0 := by
    have key : ∀ c : ℝ, 0 < c → ‖L e1‖ ≤ c := by
      intro c hc
      have h1 := ho.def hc
      have htend : Tendsto (fun t : ℂ => (γ t, γ (-t))) (𝓝 0) (𝓝 ((0 : Fin 2 → ℂ), (0 : Fin 2 → ℂ))) := by
        have : Continuous (fun t : ℂ => (γ t, γ (-t))) :=
          continuous_γ.prodMk (continuous_γ.comp continuous_neg)
        simpa [γ_zero] using this.tendsto 0
      have h2 := htend.eventually h1
      obtain ⟨t, ⟨⟨hb, hv1⟩, hv2⟩, ht0⟩ :=
        (((h2.and hγV).and hγV').filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin : {(0:ℂ)}ᶜ ∈ 𝓝[≠] (0:ℂ)) |>.exists
      simp only at hb
      rw [hzero _ (γ_mem t) hv1, hzero _ (γ_mem (-t)) hv2, hγdiff, map_smul, sub_self, zero_sub,
        norm_neg, norm_smul, norm_smul] at hb
      have hpos : 0 < ‖(2 : ℂ) * t ^ 3‖ := by
        have : t ≠ 0 := ht0
        exact norm_pos_iff.2 (mul_ne_zero two_ne_zero (pow_ne_zero 3 this))
      have : ‖L e1‖ ≤ c * ‖e1‖ := by
        have := hb
        nlinarith
      calc ‖L e1‖ ≤ c * ‖e1‖ := this
        _ ≤ c * 1 := by gcongr
        _ = c := mul_one c
    exact norm_le_zero_iff.1 (le_of_forall_pos_le_add fun c hc => by simpa using key c hc)

  have hg0 : g 0 = 0 := hzero 0 (by rw [← γ_zero]; exact γ_mem 0) h0V
  have hL0 : L e0 = 0 := by
    have key : ∀ c : ℝ, 0 < c → ‖L e0‖ ≤ 2 * c := by
      intro c hc
      have h1 := ho.def hc
      have htend : Tendsto (fun t : ℂ => (γ t, (0 : Fin 2 → ℂ))) (𝓝 0) (𝓝 ((0 : Fin 2 → ℂ), (0 : Fin 2 → ℂ))) := by
        have : Continuous (fun t : ℂ => (γ t, (0 : Fin 2 → ℂ))) :=
          continuous_γ.prodMk continuous_const
        simpa [γ_zero] using this.tendsto 0
      have h2 := htend.eventually h1
      have hsmall : ∀ᶠ t in 𝓝 (0:ℂ), ‖t‖ ≤ 1 := by
        have : Metric.closedBall (0:ℂ) 1 ∈ 𝓝 (0:ℂ) := Metric.closedBall_mem_nhds 0 one_pos
        filter_upwards [this] with t ht
        simpa using ht
      obtain ⟨t, ⟨⟨hb, hv1⟩, hsm⟩, ht0⟩ :=
        (((h2.and hγV).and hsmall).filter_mono nhdsWithin_le_nhds).and
          (self_mem_nhdsWithin : {(0:ℂ)}ᶜ ∈ 𝓝[≠] (0:ℂ)) |>.exists
      simp only at hb
      have hLγ : L (γ t) = (t ^ 2) • L e0 := by
        rw [hγsplit, map_add, map_smul, map_smul, hL1, smul_zero, add_zero]
      rw [hzero _ (γ_mem t) hv1, hg0, sub_zero, sub_zero, hLγ, zero_sub, norm_neg, norm_smul] at hb
      have hnγ : ‖γ t‖ ≤ ‖t‖ ^ 2 + ‖t‖ ^ 3 := by
        rw [hγsplit]
        calc ‖t ^ 2 • e0 + t ^ 3 • e1‖ ≤ ‖t ^ 2 • e0‖ + ‖t ^ 3 • e1‖ := norm_add_le _ _
          _ = ‖t‖ ^ 2 * ‖e0‖ + ‖t‖ ^ 3 * ‖e1‖ := by rw [norm_smul, norm_smul, norm_pow, norm_pow]
          _ ≤ ‖t‖ ^ 2 * 1 + ‖t‖ ^ 3 * 1 := by gcongr
          _ = _ := by ring
      have htpos : 0 < ‖t‖ := norm_pos_iff.2 ht0
      have hcube : ‖t‖ ^ 3 ≤ ‖t‖ ^ 2 := by
        have : ‖t‖ ^ 3 = ‖t‖ ^ 2 * ‖t‖ := by ring
        rw [this]; nlinarith [sq_nonneg ‖t‖]
      rw [norm_pow] at hb
      have hsq : 0 < ‖t‖ ^ 2 := by positivity
      have : ‖t‖ ^ 2 * ‖L e0‖ ≤ ‖t‖ ^ 2 * (2 * c) := by
        calc ‖t‖ ^ 2 * ‖L e0‖ ≤ c * ‖γ t‖ := hb
          _ ≤ c * (‖t‖ ^ 2 + ‖t‖ ^ 3) := by gcongr
          _ ≤ c * (‖t‖ ^ 2 + ‖t‖ ^ 2) := by gcongr
          _ = ‖t‖ ^ 2 * (2 * c) := by ring
      exact le_of_mul_le_mul_left this hsq
    exact norm_le_zero_iff.1 (le_of_forall_pos_le_add fun c hc => by
      have := key (c / 2) (by positivity); simp only [zero_add]; linarith)
  have hLv : ∀ v, L v = 0 := by
    intro v
    have : v = (v 0) • e0 + (v 1) • e1 := by
      funext i; fin_cases i <;> simp [e0, e1]
    rw [this, map_add, map_smul, map_smul, hL0, hL1, smul_zero, smul_zero, add_zero]
  have hall : ∀ w : Fin k → ℂ, w = 0 := by
    intro w
    obtain ⟨v, hv⟩ := hsurj w
    rw [← hv, hLv]
  have hδ : ∀ᶠ ε in 𝓝 (0:ℂ), (![ε, 0] : Fin 2 → ℂ) ∈ V := by
    have hc : Continuous (fun ε : ℂ => (![ε, 0] : Fin 2 → ℂ)) := by fun_prop
    have h00 : (![(0:ℂ), 0] : Fin 2 → ℂ) = 0 := by funext i; fin_cases i <;> simp
    exact hc.continuousAt.preimage_mem_nhds (by rw [h00]; exact hV.mem_nhds h0V)
  obtain ⟨ε, hεV, hε0⟩ := ((hδ.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : {(0:ℂ)}ᶜ ∈ 𝓝[≠] (0:ℂ))).exists
  have hmem : (![ε, 0] : Fin 2 → ℂ) ∈ X0 ∩ V := by
    rw [hXV]; exact ⟨hεV, hall _⟩
  have h3 : (0:ℂ) ^ 2 = ε ^ 3 := by simpa [X0] using hmem.1
  have : ε = 0 := by
    have : ε ^ 3 = 0 := by rw [← h3]; ring
    exact pow_eq_zero_iff (by norm_num) |>.1 this
  exact hε0 this

lemma not_extendable : ¬ ∃ U : Set (Fin 2 → ℂ), IsOpen U ∧ (0 : Fin 2 → ℂ) ∈ U ∧
      ∃ F : (Fin 2 → ℂ) → ℂ, AnalyticOnNhd ℂ F U ∧ ∀ z ∈ U ∩ X0, f0 z = F z := by
  rintro ⟨U, hU, h0U, F, hF, hFf⟩
  have hd : HasFDerivAt F (fderiv ℂ F (γ 0)) (γ 0) := by
    rw [γ_zero]; exact (hF 0 h0U).differentiableAt.hasFDerivAt
  have hγd : HasDerivAt γ 0 0 := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [γ] using (hasDerivAt_pow 2 (0:ℂ))
    · simpa [γ] using (hasDerivAt_pow 3 (0:ℂ))
  have h1 : HasDerivAt (F ∘ γ) (fderiv ℂ F (γ 0) 0) 0 := hd.comp_hasDerivAt (0:ℂ) hγd
  have hγU : ∀ᶠ t in 𝓝 (0:ℂ), γ t ∈ U :=
    continuous_γ.continuousAt.preimage_mem_nhds (by rw [γ_zero]; exact hU.mem_nhds h0U)
  have heq : (F ∘ γ) =ᶠ[𝓝 (0:ℂ)] id := by
    filter_upwards [hγU] with t ht
    simp only [Function.comp, id]
    rw [← hFf _ ⟨ht, γ_mem t⟩, f0_γ]
  have h2 : HasDerivAt (F ∘ γ) 1 0 := (hasDerivAt_id (0:ℂ)).congr_of_eventuallyEq heq
  have := h1.unique h2
  simp at this

theorem cusp_disproof : ¬ (∀ (n : ℕ) (X : Set (Fin n → ℂ)) (f : (Fin n → ℂ) → ℂ),
    IsAnalyticSubset X → ContinuousOn f X → HolomorphicOnRegularPart X f →
    ∀ x ∈ X, ∃ U : Set (Fin n → ℂ), IsOpen U ∧ x ∈ U ∧
      ∃ F : (Fin n → ℂ) → ℂ, AnalyticOnNhd ℂ F U ∧ ∀ z ∈ U ∩ X, f z = F z) := by
  intro h
  apply not_extendable
  refine h 2 X0 f0 isAnalytic continuousOn_f0 ?_ 0 (by rw [← γ_zero]; exact γ_mem 0)
  intro p hp
  have hp0 : p ≠ 0 := by
    rintro rfl; exact not_regular_zero hp
  have hpx : p 0 ≠ 0 := fun h0 => hp0 (eq_zero_of_mem hp.1 h0)
  refine ⟨{z | z 0 ≠ 0}, isOpen_ne_fun (continuous_apply 0) continuous_const, hpx, f0, ?_, ?_⟩
  · intro z hz
    exact (analytic_proj 1 z).div (analytic_proj 0 z) hz
  · intro z _; rfl

end OMA.Pf284795

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_284795.main) := OMA.Pf284795.cusp_disproof
