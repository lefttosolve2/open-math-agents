import OMAStatements.S_mo_459135
import Mathlib

-- Problem: mo-459135
-- Upstream: https://mathoverflow.net/questions/459135
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_459135

open MeasureTheory Set

variable {E : Type*}

section Transport

variable [MeasurableSpace E]

def IsCoupling (α β : Measure E) (γ : Measure (E × E)) : Prop :=
  γ.map Prod.fst = α ∧ γ.map Prod.snd = β

def costs (α β : Measure E) (f : E × E → ℝ) : Set ℝ :=
  {c | ∃ γ, IsCoupling α β γ ∧ c = ∫ p, f p ∂γ}

theorem costs_nonempty (α β : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    (f : E × E → ℝ) : (costs α β f).Nonempty :=
  ⟨_, α.prod β, ⟨by simp, by simp⟩, rfl⟩

theorem costs_nonnegative {α β : Measure E} {f : E × E → ℝ} (hf : ∀ p, 0 ≤ f p) :
    ∀ c ∈ costs α β f, 0 ≤ c := by
  rintro c ⟨γ, _, rfl⟩
  exact integral_nonneg hf

theorem costs_bdd {α β : Measure E} {f : E × E → ℝ} (hf : ∀ p, 0 ≤ f p) :
    BddBelow (costs α β f) :=
  ⟨0, costs_nonnegative hf⟩

theorem IsCoupling.map_left {α β : Measure E} {γ : Measure (E × E)}
    (h : IsCoupling α β γ) {T : E → E} (hT : Measurable T) :
    IsCoupling (α.map T) β (γ.map (fun p => (T p.1, p.2))) := by
  have hP : Measurable (fun p : E × E => (T p.1, p.2)) :=
    (hT.comp measurable_fst).prodMk measurable_snd
  constructor
  · rw [Measure.map_map measurable_fst hP]
    change γ.map (T ∘ Prod.fst) = α.map T
    rw [← Measure.map_map hT measurable_fst, h.1]
  · rw [Measure.map_map measurable_snd hP]
    exact h.2

theorem IsCoupling.integrable {α β : Measure E} {γ : Measure (E × E)}
    [IsFiniteMeasure α] (h : IsCoupling α β γ)
    [TopologicalSpace E] [T2Space E] [SecondCountableTopology E] [BorelSpace E]
    {K S : Set E} (hK : IsCompact K) (hS : IsCompact S)
    (hα : α Kᶜ = 0) (hβ : β Sᶜ = 0) {f : E × E → ℝ} (hf : Continuous f) :
    Integrable f γ := by
  have hfinite : IsFiniteMeasure (γ.map Prod.fst) := h.1.symm ▸ (inferInstance : IsFiniteMeasure α)
  have : IsFiniteMeasure γ := Measure.isFiniteMeasure_of_map measurable_fst.aemeasurable
  have hfirst : ∀ᵐ p ∂γ, p.1 ∈ K := by
    refine (ae_map_iff measurable_fst.aemeasurable hK.measurableSet).1 ?_
    rw [h.1]
    exact mem_ae_iff.mpr hα
  have hsecond : ∀ᵐ p ∂γ, p.2 ∈ S := by
    refine (ae_map_iff measurable_snd.aemeasurable hS.measurableSet).1 ?_
    rw [h.2]
    exact mem_ae_iff.mpr hβ
  have hprod : ∀ᵐ p ∂γ, p ∈ K ×ˢ S := hfirst.and hsecond
  have hi : IntegrableOn f (K ×ˢ S) γ :=
    hf.continuousOn.integrableOn_compact (hK.prod hS)
  unfold IntegrableOn at hi
  rwa [Measure.restrict_eq_self_of_ae_mem hprod] at hi

theorem affine_inf {A : Set ℝ} (hne : A.Nonempty) (hb : BddBelow A)
    {k : ℝ} (hk : 0 ≤ k) (b : ℝ) :
    k * sInf A + b = sInf ((fun c => k * c + b) '' A) := by
  refine Monotone.map_csInf_of_continuousAt (f := fun c => k * c + b) (by fun_prop) ?_ hne hb
  intro x y hxy
  exact add_le_add_left (mul_le_mul_of_nonneg_left hxy hk) b

theorem costs_map_left (α β : Measure E) (e : E ≃ᵐ E)
    {f : E × E → ℝ} (hf : Measurable f) :
    costs (α.map e) β f = costs α β (fun p => f (e p.1, p.2)) := by
  ext c
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    have hP : Measurable (fun p : E × E => (e.symm p.1, p.2)) :=
      (e.symm.measurable.comp measurable_fst).prodMk measurable_snd
    refine ⟨γ.map (fun p => (e.symm p.1, p.2)), ?_, ?_⟩
    · simpa only [MeasurableEquiv.map_symm_map] using hγ.map_left e.symm.measurable
    · have hcomp : Measurable (fun p : E × E => f (e p.1, p.2)) :=
        hf.comp ((e.measurable.comp measurable_fst).prodMk measurable_snd)
      rw [integral_map hP.aemeasurable hcomp.aestronglyMeasurable]
      simp only [MeasurableEquiv.apply_symm_apply]
  · rintro ⟨γ, hγ, rfl⟩
    have hP : Measurable (fun p : E × E => (e p.1, p.2)) :=
      (e.measurable.comp measurable_fst).prodMk measurable_snd
    exact ⟨_, hγ.map_left e.measurable, (integral_map hP.aemeasurable
      hf.aestronglyMeasurable).symm⟩

theorem costs_inf_mono {α β : Measure E} [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    {f g : E × E → ℝ} (hf : ∀ p, 0 ≤ f p) (hfg : ∀ p, f p ≤ g p)
    (hfi : ∀ γ, IsCoupling α β γ → Integrable f γ)
    (hgi : ∀ γ, IsCoupling α β γ → Integrable g γ) :
    sInf (costs α β f) ≤ sInf (costs α β g) := by
  apply le_csInf (costs_nonempty α β g)
  rintro c ⟨γ, hγ, rfl⟩
  exact (csInf_le (costs_bdd hf) ⟨γ, hγ, rfl⟩).trans
    (integral_mono (hfi γ hγ) (hgi γ hγ) hfg)

theorem costs_inf_scale {α β : Measure E} [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    {f : E × E → ℝ} (hf : ∀ p, 0 ≤ f p) {k : ℝ} (hk : 0 ≤ k) :
    k * sInf (costs α β f) = sInf (costs α β (fun p => k * f p)) := by
  have heq : (fun c => k * c + 0) '' costs α β f = costs α β (fun p => k * f p) := by
    ext c
    constructor
    · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
      exact ⟨γ, hγ, by simp only [integral_const_mul, add_zero]⟩
    · rintro ⟨γ, hγ, rfl⟩
      exact ⟨_, ⟨γ, hγ, rfl⟩, by simp only [integral_const_mul, add_zero]⟩
  have h := affine_inf (costs_nonempty α β f) (costs_bdd hf) hk 0
  rw [heq, add_zero] at h
  exact h

theorem costs_sub_potentials {α β : Measure E} {f : E × E → ℝ} {φ ψ : E → ℝ}
    (hφ : StronglyMeasurable φ) (hψ : StronglyMeasurable ψ)
    (hfi : ∀ γ, IsCoupling α β γ → Integrable f γ)
    (hφi : ∀ γ, IsCoupling α β γ → Integrable (fun p => φ p.1) γ)
    (hψi : ∀ γ, IsCoupling α β γ → Integrable (fun p => ψ p.2) γ) :
    costs α β (fun p => f p - φ p.1 - ψ p.2) =
      (fun c => 1 * c + (-(∫ x, φ x ∂α) - ∫ y, ψ y ∂β)) '' costs α β f := by
  have hint (γ : Measure (E × E)) (hγ : IsCoupling α β γ) :
      ∫ p, (f p - φ p.1 - ψ p.2) ∂γ =
        1 * (∫ p, f p ∂γ) + (-(∫ x, φ x ∂α) - ∫ y, ψ y ∂β) := by
    have hleft := integral_map measurable_fst.aemeasurable hφ.aestronglyMeasurable (μ := γ)
    have hright := integral_map measurable_snd.aemeasurable hψ.aestronglyMeasurable (μ := γ)
    rw [hγ.1] at hleft
    rw [hγ.2] at hright
    have hsub :
        (∫ p, (f p - φ p.1) ∂γ) = (∫ p, f p ∂γ) - (∫ p, φ p.1 ∂γ) :=
      integral_sub (hfi γ hγ) (hφi γ hγ)
    calc
      (∫ p, (f p - φ p.1 - ψ p.2) ∂γ) =
          (∫ p, (f p - φ p.1) ∂γ) - (∫ p, ψ p.2 ∂γ) :=
        integral_sub ((hfi γ hγ).sub (hφi γ hγ)) (hψi γ hγ)
      _ = _ := by rw [hsub, ← hleft, ← hright]; ring
  ext c
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨_, ⟨γ, hγ, rfl⟩, (hint γ hγ).symm⟩
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩
    exact ⟨γ, hγ, (hint γ hγ).symm⟩

end Transport

section Quadratic

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem quadratic_gap {u v : E → ℝ} {T : E → E} {m L : ℝ}
    (hm : 0 < m) (hL : 0 < L) (hs : Function.Surjective T)
    (hdual : ∀ x y, inner ℝ x y ≤ u x + v y)
    (heq : ∀ x, u x + v (T x) = inner ℝ x (T x))
    (hstrong : ∀ x z, u x + inner ℝ (T x) (z - x) + (m / 2) * ‖z - x‖ ^ 2 ≤ u z)
    (hsmooth : ∀ x z, u z ≤ u x + inner ℝ (T x) (z - x) + (L / 2) * ‖z - x‖ ^ 2)
    (x y : E) :
    (1 / L) * ‖T x - y‖ ^ 2 ≤ 2 * (u x + v y - inner ℝ x y) ∧
    2 * (u x + v y - inner ℝ x y) ≤ (1 / m) * ‖T x - y‖ ^ 2 := by
  constructor
  · let w := y - T x
    let a : E := L⁻¹ • w
    have hd := hdual (x + a) y
    have hu := hsmooth x (x + a)
    rw [inner_add_left] at hd
    rw [add_sub_cancel_left] at hu
    have hinner : inner ℝ a y - inner ℝ (T x) a = L⁻¹ * ‖w‖ ^ 2 := by
      rw [real_inner_comm a (T x), ← inner_sub_right]
      change inner ℝ (L⁻¹ • w) w = _
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hnorm : (L / 2) * ‖a‖ ^ 2 = (L⁻¹ / 2) * ‖w‖ ^ 2 := by
      dsimp [a]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hL.le)]
      field_simp
    rw [hnorm] at hu
    have hw : ‖w‖ = ‖T x - y‖ := norm_sub_rev _ _
    rw [one_div, ← hw]
    linarith only [hd, hu, hinner]
  · obtain ⟨z, rfl⟩ := hs y
    have he := heq z
    have hu := hstrong x z
    have hinner :
        inner ℝ z (T z) - inner ℝ x (T z) - inner ℝ (T x) (z - x) =
          inner ℝ (T z - T x) (z - x) := by
      rw [← inner_sub_left, real_inner_comm (T z) (z - x), ← inner_sub_left]
    have hbound := real_inner_le_norm (T z - T x) (z - x)
    rw [norm_sub_rev (T z) (T x)] at hbound
    rw [one_div, ← div_eq_inv_mul]
    apply (le_div_iff₀ hm).2
    have hlin : 2 * (u x + v (T z) - inner ℝ x (T z)) ≤
        2 * (‖T x - T z‖ * ‖z - x‖) - m * ‖z - x‖ ^ 2 := by
      linarith only [he, hu, hinner, hbound]
    calc
      2 * (u x + v (T z) - inner ℝ x (T z)) * m ≤
          (2 * (‖T x - T z‖ * ‖z - x‖) - m * ‖z - x‖ ^ 2) * m :=
        mul_le_mul_of_nonneg_right hlin hm.le
      _ ≤ ‖T x - T z‖ ^ 2 := by
        nlinarith only [sq_nonneg (‖T x - T z‖ - m * ‖z - x‖)]

theorem gap_at_graph {u v : E → ℝ} {T : E → E}
    (heq : ∀ x, u x + v (T x) = inner ℝ x (T x)) (x z : E) :
    u x + v (T z) - inner ℝ x (T z) = u x - u z - inner ℝ (T z) (x - z) := by
  rw [real_inner_comm (x - z) (T z), inner_sub_left]
  linarith only [heq z]

theorem continuous_of_gap {u v : E → ℝ} {T : E → E} {L : ℝ}
    (hL : 0 < L)
    (heq : ∀ x, u x + v (T x) = inner ℝ x (T x))
    (hsmooth : ∀ x z, u z ≤ u x + inner ℝ (T x) (z - x) + (L / 2) * ‖z - x‖ ^ 2)
    (hlow : ∀ x y, (1 / L) * ‖T x - y‖ ^ 2 ≤ 2 * (u x + v y - inner ℝ x y)) :
    Continuous T := by
  apply (LipschitzWith.of_dist_le' (K := L) fun x z => ?_).continuous
  simp only [dist_eq_norm]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL.le (norm_nonneg _))).1
  have h := hlow x (T z)
  rw [gap_at_graph heq] at h
  have h' : (1 / L) * ‖T x - T z‖ ^ 2 ≤ L * ‖x - z‖ ^ 2 := by
    linarith only [h, hsmooth z x]
  rw [one_div, ← div_eq_inv_mul] at h'
  convert (div_le_iff₀ hL).1 h' using 1
  ring

theorem injective_of_strong {u : E → ℝ} {T : E → E} {m : ℝ} (hm : 0 < m)
    (hstrong : ∀ x z, u x + inner ℝ (T x) (z - x) + (m / 2) * ‖z - x‖ ^ 2 ≤ u z) :
    Function.Injective T := by
  intro x z h
  have hx := hstrong x z
  have hz := hstrong z x
  rw [h, inner_sub_right] at hx
  rw [inner_sub_right, norm_sub_rev x z] at hz
  have hn : m * ‖z - x‖ ^ 2 ≤ 0 := by linarith only [hx, hz]
  by_contra hne
  have hpos : 0 < m * ‖z - x‖ ^ 2 :=
    mul_pos hm (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))) _)
  exact (not_lt_of_ge hn) hpos

end Quadratic

end OMA.Aux_mo_459135

open OMA.Aux_mo_459135 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_459135.main := by
  intro d ms bs Ω hΩ μ μ' ν pμ pμ' pν hμ hμ' hν φ ψ hφ hψ hdual hopt W D
  let E := EuclideanSpace ℝ (Fin d)
  let c : E × E → ℝ := fun p => ‖p.1 - p.2‖ ^ 2
  let g : E × E → ℝ := fun p => c p - φ p.1 - ψ p.2
  have hc : Continuous c := by dsimp [c]; fun_prop
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hc₀ (p : E × E) : 0 ≤ c p := sq_nonneg _
  have hg₀ (p : E × E) : 0 ≤ g p := by
    exact sub_nonneg.mpr (le_sub_iff_add_le.mpr (by simpa [add_comm] using hdual p.1 p.2))
  have hInt (γ : Measure (E × E)) (hγ : IsCoupling μ' ν γ)
      {f : E × E → ℝ} (hf : Continuous f) : Integrable f γ :=
    hγ.integrable hΩ hΩ hμ' hν hf
  have hW (α β : Measure E) : W α β = sInf (costs α β c) := by
    simp only [W, costs, IsCoupling, and_assoc, c]
    rfl
  change W μ ν = _ at hopt
  have hshift := costs_sub_potentials (α := μ') (β := ν)
    hφ.stronglyMeasurable hψ.stronglyMeasurable
    (fun γ hγ => hInt γ hγ hc)
    (fun γ hγ => hInt γ hγ (hφ.comp continuous_fst))
    (fun γ hγ => hInt γ hγ (hψ.comp continuous_snd))
  change costs μ' ν g = _ at hshift
  have hs := affine_inf (costs_nonempty μ' ν c) (costs_bdd hc₀) (k := 1) zero_le_one
    (-(∫ x, φ x ∂μ') - ∫ y, ψ y ∂ν)
  rw [← hshift, ← hW, one_mul] at hs
  have hD : D = sInf (costs μ' ν g) := by
    dsimp only [D]
    rw [hopt, ← hs]
    ring
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa only [costs, IsCoupling, and_assoc, g, c] using hD
  · rw [hD]
    exact le_csInf (costs_nonempty μ' ν g) (costs_nonnegative hg₀)
  intro T m L hm hL hsurj heq hstrong hsmooth
  let u : E → ℝ := fun x => (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * φ x
  let v : E → ℝ := fun y => (1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ψ y
  have hgap (x y : E) : g (x, y) = 2 * (u x + v y - inner ℝ x y) := by
    dsimp only [g, c, u, v]
    rw [norm_sub_sq_real]
    ring
  have hdual' (x y : E) : inner ℝ x y ≤ u x + v y := by
    linarith only [hg₀ (x, y), hgap x y]
  have hpoint (x y : E) :=
    quadratic_gap (u := u) (v := v) (T := T) hm hL hsurj hdual' heq hstrong hsmooth x y
  have hTc : Continuous T :=
    continuous_of_gap (u := u) (v := v) hL heq hsmooth (fun x y => (hpoint x y).1)
  have hTinj : Function.Injective T := injective_of_strong (u := u) hm hstrong
  let e₀ : E ≃ E := Equiv.ofBijective T ⟨hTinj, hsurj⟩
  have heinv : Measurable e₀.symm := by
    apply (hTc.measurableEmbedding hTinj).measurable_comp_iff.mp
    change Measurable (fun x => e₀ (e₀.symm x))
    have hid : Measurable (fun x : E => x) := measurable_id
    simpa only [Equiv.apply_symm_apply] using hid
  let e : E ≃ᵐ E := ⟨e₀, hTc.measurable, heinv⟩
  let f : E × E → ℝ := fun p => ‖T p.1 - p.2‖ ^ 2
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hf₀ (p : E × E) : 0 ≤ f p := sq_nonneg _
  have hmap : W (μ'.map T) ν = sInf (costs μ' ν f) := by
    rw [hW]
    exact congrArg sInf (costs_map_left μ' ν e hc.measurable)
  have hinvL : 0 ≤ 1 / L := by positivity
  have hinvm : 0 ≤ 1 / m := by positivity
  rw [hD, hmap, costs_inf_scale hf₀ hinvL, costs_inf_scale hf₀ hinvm]
  constructor
  · apply costs_inf_mono (fun p => mul_nonneg hinvL (hf₀ p))
    · intro p
      rw [hgap p.1 p.2]
      exact (hpoint p.1 p.2).1
    · exact fun γ hγ => (hInt γ hγ hf).const_mul _
    · exact fun γ hγ => hInt γ hγ hg
  · apply costs_inf_mono hg₀
    · intro p
      rw [hgap p.1 p.2]
      exact (hpoint p.1 p.2).2
    · exact fun γ hγ => hInt γ hγ hg
    · exact fun γ hγ => (hInt γ hγ hf).const_mul _
