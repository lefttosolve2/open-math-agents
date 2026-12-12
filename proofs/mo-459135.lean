import OMAStatements.S_mo_459135
import Mathlib.MeasureTheory.Measure.Prod

open MeasureTheory

namespace OMA.P_mo_459135

private lemma coupling_isProbabilityMeasure {E : Type*} [MeasurableSpace E]
    {α : Measure E} [IsProbabilityMeasure α]
    {γ : Measure (E × E)} (hfst : γ.map Prod.fst = α) :
    IsProbabilityMeasure γ := by
  refine ⟨?_⟩
  have h1 : γ (Prod.fst ⁻¹' Set.univ) = (γ.map Prod.fst) Set.univ :=
    (Measure.map_apply measurable_fst MeasurableSet.univ).symm
  simpa [hfst] using h1

private lemma coupling_support {E : Type*} [TopologicalSpace E] [T2Space E]
    [MeasurableSpace E] [BorelSpace E]
    {K₁ K₂ : Set E} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    {α β : Measure E} {γ : Measure (E × E)}
    (hfst : γ.map Prod.fst = α) (hsnd : γ.map Prod.snd = β)
    (hα : α K₁ᶜ = 0) (hβ : β K₂ᶜ = 0) :
    γ (K₁ ×ˢ K₂)ᶜ = 0 := by
  have hsub : (K₁ ×ˢ K₂)ᶜ ⊆ Prod.fst ⁻¹' K₁ᶜ ∪ Prod.snd ⁻¹' K₂ᶜ := by
    intro p hp
    by_contra h
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, not_or, not_not] at h
    exact hp ⟨h.1, h.2⟩
  have hle : γ (K₁ ×ˢ K₂)ᶜ ≤ γ (Prod.fst ⁻¹' K₁ᶜ) + γ (Prod.snd ⁻¹' K₂ᶜ) :=
    (measure_mono hsub).trans (measure_union_le _ _)
  have h1 : γ (Prod.fst ⁻¹' K₁ᶜ) = α K₁ᶜ := by
    rw [← Measure.map_apply measurable_fst hK₁.isClosed.measurableSet.compl, hfst]
  have h2 : γ (Prod.snd ⁻¹' K₂ᶜ) = β K₂ᶜ := by
    rw [← Measure.map_apply measurable_snd hK₂.isClosed.measurableSet.compl, hsnd]
  rw [h1, h2, hα, hβ, add_zero] at hle
  exact nonpos_iff_eq_zero.mp hle

private lemma integrable_of_continuous_of_compact_support {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {ρ : Measure X} [IsFiniteMeasure ρ]
    {K : Set X} (hK : IsCompact K) (hρ : ρ Kᶜ = 0)
    {f : X → ℝ} (hf : Continuous f) :
    Integrable f ρ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.mono' (integrable_const C) hf.aestronglyMeasurable ?_
  filter_upwards [measure_mono_null (fun x hx => by
    intro hxK
    exact hx (hC x hxK)) hρ] with x hx
  exact hx

private lemma prod_coupling {E : Type*} [MeasurableSpace E]
    (α β : Measure E) [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    (α.prod β).map Prod.fst = α ∧ (α.prod β).map Prod.snd = β := by
  constructor
  · rw [Measure.map_fst_prod, measure_univ, one_smul]
  · rw [Measure.map_snd_prod, measure_univ, one_smul]

private lemma W2sq_set_nonempty_bddBelow {d : ℕ}
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (α β : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] :
    ({ c : ℝ | ∃ γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
        γ.map Prod.fst = α ∧ γ.map Prod.snd = β ∧ c = ∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ }).Nonempty ∧
    BddBelow { c : ℝ | ∃ γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
        γ.map Prod.fst = α ∧ γ.map Prod.snd = β ∧ c = ∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ } := by
  constructor
  · refine ⟨∫ p, ‖p.1 - p.2‖ ^ 2 ∂(α.prod β), α.prod β, ?_, ?_, rfl⟩
    · exact (prod_coupling α β).1
    · exact (prod_coupling α β).2
  · refine ⟨0, ?_⟩
    rintro c ⟨γ, _, _, rfl⟩
    exact integral_nonneg (fun _ => sq_nonneg _)

end OMA.P_mo_459135

theorem OMA.solution : type_of% @OMA.S_mo_459135.main := by
  intro d _ _ Ω hΩ μ μ' ν _ _ _ _ hμ' hν φ ψ hφ_cont hψ_cont hdual hopt
  dsimp only
  set W2sq : Measure (EuclideanSpace ℝ (Fin d)) → Measure (EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun α β => sInf { c : ℝ | ∃ γ : Measure
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      γ.map Prod.fst = α ∧ γ.map Prod.snd = β ∧ c = ∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ }
  set D : ℝ := W2sq μ' ν - W2sq μ ν - ((∫ x, φ x ∂μ') - (∫ x, φ x ∂μ))
  set S₁ : Set ℝ := { c : ℝ | ∃ γ : Measure
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
    γ.map Prod.fst = μ' ∧ γ.map Prod.snd = ν ∧ c = ∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ }
  set S₂ : Set ℝ := { c : ℝ | ∃ γ : Measure
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
    γ.map Prod.fst = μ' ∧ γ.map Prod.snd = ν ∧
    c = ∫ p, (‖p.1 - p.2‖ ^ 2 - φ p.1 - ψ p.2) ∂γ }
  set K : ℝ := (∫ x, φ x ∂μ') + (∫ y, ψ y ∂ν)
  have hS₁_nb := OMA.P_mo_459135.W2sq_set_nonempty_bddBelow μ' ν
  have hS₁_ne : S₁.Nonempty := hS₁_nb.1
  have hS₁_bdd : BddBelow S₁ := hS₁_nb.2
  have hint_shift : ∀ γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)),
      γ.map Prod.fst = μ' → γ.map Prod.snd = ν →
      ∫ p, (‖p.1 - p.2‖ ^ 2 - φ p.1 - ψ p.2) ∂γ = (∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ) - K := by
    intro γ hfst hsnd
    have : IsProbabilityMeasure γ := OMA.P_mo_459135.coupling_isProbabilityMeasure hfst
    have hγ_supp : γ (Ω ×ˢ Ω)ᶜ = 0 :=
      OMA.P_mo_459135.coupling_support hΩ hΩ hfst hsnd hμ' hν
    have hK_prod : IsCompact (Ω ×ˢ Ω) := hΩ.prod hΩ
    have hi_norm : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        ‖p.1 - p.2‖ ^ 2) γ :=
      OMA.P_mo_459135.integrable_of_continuous_of_compact_support hK_prod hγ_supp
        ((continuous_fst.sub continuous_snd).norm.pow 2)
    have hi_φ : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        φ p.1) γ :=
      OMA.P_mo_459135.integrable_of_continuous_of_compact_support hK_prod hγ_supp
        (hφ_cont.comp continuous_fst)
    have hi_ψ : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        ψ p.2) γ :=
      OMA.P_mo_459135.integrable_of_continuous_of_compact_support hK_prod hγ_supp
        (hψ_cont.comp continuous_snd)
    have hsub1 : ∫ p, (‖p.1 - p.2‖ ^ 2 - φ p.1 - ψ p.2) ∂γ =
        (∫ p, (‖p.1 - p.2‖ ^ 2 - φ p.1) ∂γ) - ∫ p, ψ p.2 ∂γ :=
      integral_sub (hi_norm.sub hi_φ) hi_ψ
    have hsub2 : ∫ p, (‖p.1 - p.2‖ ^ 2 - φ p.1) ∂γ =
        (∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ) - ∫ p, φ p.1 ∂γ :=
      integral_sub hi_norm hi_φ
    have hmap_φ : ∫ p, φ p.1 ∂γ = ∫ x, φ x ∂μ' := by
      rw [← hfst]
      exact (integral_map measurable_fst.aemeasurable hφ_cont.aestronglyMeasurable).symm
    have hmap_ψ : ∫ p, ψ p.2 ∂γ = ∫ y, ψ y ∂ν := by
      rw [← hsnd]
      exact (integral_map measurable_snd.aemeasurable hψ_cont.aestronglyMeasurable).symm
    rw [hsub1, hsub2, hmap_φ, hmap_ψ]
    change (∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ) - (∫ x, φ x ∂μ') - (∫ y, ψ y ∂ν) =
      (∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ) - ((∫ x, φ x ∂μ') + (∫ y, ψ y ∂ν))
    ring
  have hS₂_ne : S₂.Nonempty := by
    obtain ⟨c, γ, hfst, hsnd, rfl⟩ := hS₁_ne
    exact ⟨∫ p, (‖p.1 - p.2‖ ^ 2 - φ p.1 - ψ p.2) ∂γ, γ, hfst, hsnd, rfl⟩
  have hS₂_nonneg : ∀ c ∈ S₂, 0 ≤ c := by
    rintro c ⟨γ, _, _, rfl⟩
    refine integral_nonneg (fun p => ?_)
    show 0 ≤ ‖p.1 - p.2‖ ^ 2 - φ p.1 - ψ p.2
    have h := hdual p.1 p.2
    linarith
  have hS₂_bdd : BddBelow S₂ := ⟨0, hS₂_nonneg⟩
  have hS₂_eq : sInf S₂ = sInf S₁ - K := by
    apply le_antisymm
    · rw [le_sub_iff_add_le]
      refine le_csInf hS₁_ne ?_
      rintro c ⟨γ, hfst, hsnd, rfl⟩
      have hmem : (∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ) - K ∈ S₂ :=
        ⟨γ, hfst, hsnd, (hint_shift γ hfst hsnd).symm⟩
      have hle := csInf_le hS₂_bdd hmem
      linarith
    · refine le_csInf hS₂_ne ?_
      rintro c ⟨γ, hfst, hsnd, rfl⟩
      rw [hint_shift γ hfst hsnd]
      have hle := csInf_le hS₁_bdd ⟨γ, hfst, hsnd, rfl⟩
      linarith
  have hD_eq : D = sInf S₂ := by
    have hW2_μ : W2sq μ ν = (∫ x, φ x ∂μ) + (∫ y, ψ y ∂ν) := hopt
    have hD_simp : D = sInf S₁ - K := by
      change W2sq μ' ν - W2sq μ ν - ((∫ x, φ x ∂μ') - (∫ x, φ x ∂μ)) =
        sInf S₁ - ((∫ x, φ x ∂μ') + (∫ y, ψ y ∂ν))
      rw [hW2_μ]
      change sInf S₁ - ((∫ x, φ x ∂μ) + (∫ y, ψ y ∂ν)) -
        ((∫ x, φ x ∂μ') - (∫ x, φ x ∂μ)) =
        sInf S₁ - ((∫ x, φ x ∂μ') + (∫ y, ψ y ∂ν))
      ring
    rw [hD_simp, hS₂_eq]
  have hD_nonneg : 0 ≤ D := by
    rw [hD_eq]
    exact le_csInf hS₂_ne hS₂_nonneg
  refine ⟨⟨hD_eq, hD_nonneg⟩, ?_⟩
  intro T m L hm hL hT_surj hconj hstrong hsmooth
  set u : EuclideanSpace ℝ (Fin d) → ℝ := fun x => (1 / 2 : ℝ) * ‖x‖ ^ 2 - (1 / 2 : ℝ) * φ x
  set v : EuclideanSpace ℝ (Fin d) → ℝ := fun y => (1 / 2 : ℝ) * ‖y‖ ^ 2 - (1 / 2 : ℝ) * ψ y
  have hcost_id : ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖x - y‖ ^ 2 - φ x - ψ y = 2 * (u x + v y - inner ℝ x y) := by
    intro x y
    rw [norm_sub_sq_real]
    dsimp only [u, v]
    ring
  have hFY : ∀ z y : EuclideanSpace ℝ (Fin d), inner ℝ z y ≤ u z + v y := by
    intro z y
    have h1 := hdual z y
    have h2 := hcost_id z y
    linarith
  have hpt_lower : ∀ x y : EuclideanSpace ℝ (Fin d),
      (1 / (2 * L)) * ‖y - T x‖ ^ 2 ≤ u x + v y - inner ℝ x y := by
    intro x y
    set h : EuclideanSpace ℝ (Fin d) := (1 / L) • (y - T x)
    set z : EuclideanSpace ℝ (Fin d) := x + h
    have hz_sub : z - x = h := add_sub_cancel_left x h
    have hsm := hsmooth x z
    change u z ≤ u x + inner ℝ (T x) (z - x) + (L / 2) * ‖z - x‖ ^ 2 at hsm
    rw [hz_sub] at hsm
    have hfy := hFY z y
    have hinner_z : inner ℝ z y = inner ℝ x y + inner ℝ h y := inner_add_left x h y
    have hinner_diff : inner ℝ h y - inner ℝ (T x) h = inner ℝ h (y - T x) := by
      rw [inner_sub_right, real_inner_comm (T x) h]
    have hinner_h : inner ℝ h (y - T x) = (1 / L) * ‖y - T x‖ ^ 2 := by
      dsimp only [h]
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    have hnorm_h : ‖h‖ ^ 2 = (1 / L) ^ 2 * ‖y - T x‖ ^ 2 := by
      dsimp only [h]
      rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    rw [hnorm_h] at hsm
    have hcomb : (1 / L) * ‖y - T x‖ ^ 2 - (L / 2) * ((1 / L) ^ 2 * ‖y - T x‖ ^ 2) ≤
        u x + v y - inner ℝ x y := by
      linarith
    have halg : (1 / L) * ‖y - T x‖ ^ 2 - (L / 2) * ((1 / L) ^ 2 * ‖y - T x‖ ^ 2) =
        (1 / (2 * L)) * ‖y - T x‖ ^ 2 := by
      field_simp [hL.ne']
      ring
    linarith
  have hpt_upper : ∀ x y : EuclideanSpace ℝ (Fin d),
      u x + v y - inner ℝ x y ≤ (1 / (2 * m)) * ‖y - T x‖ ^ 2 := by
    intro x y
    obtain ⟨x', hx'⟩ := hT_surj y
    have hc := hconj x'
    change u x' + v (T x') = inner ℝ x' (T x') at hc
    rw [hx'] at hc
    have hst := hstrong x x'
    change u x + inner ℝ (T x) (x' - x) + (m / 2) * ‖x' - x‖ ^ 2 ≤ u x' at hst
    have hsq : 0 ≤ (m / 2) * ‖(x' - x) - (1 / m) • (y - T x)‖ ^ 2 := by positivity
    rw [norm_sub_sq_real, inner_smul_right, norm_smul,
        Real.norm_of_nonneg (by positivity), mul_pow] at hsq
    have hstep1 : u x + v y - inner ℝ x y ≤
        inner ℝ (x' - x) (y - T x) - (m / 2) * ‖x' - x‖ ^ 2 := by
      have hlin : inner ℝ (x' - x) (y - T x) =
          inner ℝ x' y - inner ℝ x y - inner ℝ (T x) (x' - x) := by
        rw [inner_sub_right, inner_sub_left, real_inner_comm (T x) (x' - x)]
      linarith
    have hstep2 : inner ℝ (x' - x) (y - T x) - (m / 2) * ‖x' - x‖ ^ 2 ≤
        (1 / (2 * m)) * ‖y - T x‖ ^ 2 := by
      have hmul : (m / 2) * (‖x' - x‖ ^ 2 - 2 * ((1 / m) * inner ℝ (x' - x) (y - T x)) +
          (1 / m) ^ 2 * ‖y - T x‖ ^ 2) =
          (m / 2) * ‖x' - x‖ ^ 2 - inner ℝ (x' - x) (y - T x) +
          (1 / (2 * m)) * ‖y - T x‖ ^ 2 := by
        field_simp [hm.ne']
      linarith
    exact hstep1.trans hstep2
  have hT_lip : ∀ x z : EuclideanSpace ℝ (Fin d), ‖T z - T x‖ ≤ L * ‖z - x‖ := by
    intro x z
    have h1 := hpt_lower x (T z)
    have h2 := hpt_lower z (T x)
    have hc1 : u x + v (T x) = inner ℝ x (T x) := hconj x
    have hc2 : u z + v (T z) = inner ℝ z (T z) := hconj z
    have hnorm_symm : ‖T x - T z‖ = ‖T z - T x‖ := norm_sub_rev (T x) (T z)
    rw [hnorm_symm] at h2
    have hinner_sum : inner ℝ (z - x) (T z - T x) =
        inner ℝ z (T z) - inner ℝ z (T x) - inner ℝ x (T z) + inner ℝ x (T x) := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]
      ring
    have hsum : (1 / L) * ‖T z - T x‖ ^ 2 ≤ inner ℝ (z - x) (T z - T x) := by
      have hadd : (1 / (2 * L)) * ‖T z - T x‖ ^ 2 + (1 / (2 * L)) * ‖T z - T x‖ ^ 2 =
          (1 / L) * ‖T z - T x‖ ^ 2 := by ring
      linarith
    have hcs : inner ℝ (z - x) (T z - T x) ≤ ‖z - x‖ * ‖T z - T x‖ :=
      real_inner_le_norm (z - x) (T z - T x)
    have hle : (1 / L) * ‖T z - T x‖ ^ 2 ≤ ‖z - x‖ * ‖T z - T x‖ := hsum.trans hcs
    by_cases h0 : ‖T z - T x‖ = 0
    · rw [h0]
      positivity
    · have hpos : 0 < ‖T z - T x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hmul : ‖T z - T x‖ * ‖T z - T x‖ ≤ (L * ‖z - x‖) * ‖T z - T x‖ := by
        have h1' : ‖T z - T x‖ ^ 2 ≤ L * (‖z - x‖ * ‖T z - T x‖) := by
          have := mul_le_mul_of_nonneg_left hle hL.le
          have hl : L * ((1 / L) * ‖T z - T x‖ ^ 2) = ‖T z - T x‖ ^ 2 := by
            field_simp [hL.ne']
          linarith
        nlinarith [sq (‖T z - T x‖)]
      exact le_of_mul_le_mul_right hmul hpos
  have hT_cont : Continuous T := by
    have hlip : LipschitzWith (Real.toNNReal L) T :=
      LipschitzWith.of_dist_le_mul fun z x => by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL.le]
        exact hT_lip x z
    exact hlip.continuous
  have hT_meas : Measurable T := hT_cont.measurable
  have hT_coercive : ∀ x z : EuclideanSpace ℝ (Fin d), m * ‖z - x‖ ≤ ‖T z - T x‖ := by
    intro x z
    have h1 := hstrong x z
    have h2 := hstrong z x
    change u x + inner ℝ (T x) (z - x) + (m / 2) * ‖z - x‖ ^ 2 ≤ u z at h1
    change u z + inner ℝ (T z) (x - z) + (m / 2) * ‖x - z‖ ^ 2 ≤ u x at h2
    have hnorm_symm : ‖x - z‖ = ‖z - x‖ := norm_sub_rev x z
    rw [hnorm_symm] at h2
    have hinner_neg : inner ℝ (T z) (x - z) = -inner ℝ (T z) (z - x) := by
      rw [← neg_sub z x, inner_neg_right]
    have hinner_diff : inner ℝ (T z - T x) (z - x) =
        inner ℝ (T z) (z - x) - inner ℝ (T x) (z - x) := inner_sub_left (T z) (T x) (z - x)
    have hsum : m * ‖z - x‖ ^ 2 ≤ inner ℝ (T z - T x) (z - x) := by linarith
    have hcs : inner ℝ (T z - T x) (z - x) ≤ ‖T z - T x‖ * ‖z - x‖ :=
      real_inner_le_norm (T z - T x) (z - x)
    have hle : m * ‖z - x‖ ^ 2 ≤ ‖T z - T x‖ * ‖z - x‖ := hsum.trans hcs
    by_cases h0 : ‖z - x‖ = 0
    · rw [h0, mul_zero]
      exact norm_nonneg _
    · have hpos : 0 < ‖z - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hmul : (m * ‖z - x‖) * ‖z - x‖ ≤ ‖T z - T x‖ * ‖z - x‖ := by
        nlinarith [sq (‖z - x‖)]
      exact le_of_mul_le_mul_right hmul hpos
  have hT_inj : Function.Injective T := by
    intro x z hxz
    have h := hT_coercive x z
    rw [hxz, sub_self, norm_zero] at h
    have h0 : ‖z - x‖ = 0 := le_antisymm (by nlinarith) (norm_nonneg _)
    exact (sub_eq_zero.mp (norm_eq_zero.mp h0)).symm
  set S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := Function.invFun T
  have hST : ∀ x, S (T x) = x := Function.leftInverse_invFun hT_inj
  have hTS : ∀ y, T (S y) = y := Function.rightInverse_invFun hT_surj
  have hS_cont : Continuous S := by
    have hlip : LipschitzWith (Real.toNNReal (1 / m)) S :=
      LipschitzWith.of_dist_le_mul fun y₁ y₂ => by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal (1 / m) (by positivity)]
        have h := hT_coercive (S y₂) (S y₁)
        rw [hTS y₁, hTS y₂] at h
        have h1 := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 1 / m by positivity)
        have h2 : (1 / m) * (m * ‖S y₁ - S y₂‖) = ‖S y₁ - S y₂‖ := by
          field_simp [hm.ne']
        linarith
    exact hlip.continuous
  have hS_meas : Measurable S := hS_cont.measurable
  have hTμ'_prob : IsProbabilityMeasure (μ'.map T) :=
    Measure.isProbabilityMeasure_map hT_meas.aemeasurable
  have hWT_nb := OMA.P_mo_459135.W2sq_set_nonempty_bddBelow (μ'.map T) ν
  constructor
  · rw [hD_eq]
    refine le_csInf hS₂_ne ?_
    rintro c ⟨γ, hfst, hsnd, rfl⟩
    have : IsProbabilityMeasure γ := OMA.P_mo_459135.coupling_isProbabilityMeasure hfst
    have hγ_supp : γ (Ω ×ˢ Ω)ᶜ = 0 :=
      OMA.P_mo_459135.coupling_support hΩ hΩ hfst hsnd hμ' hν
    have hK_prod : IsCompact (Ω ×ˢ Ω) := hΩ.prod hΩ
    set γ' : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      γ.map (Prod.map T id)
    have hmap_meas : Measurable (Prod.map T (id : EuclideanSpace ℝ (Fin d) → _)) :=
      hT_meas.prodMap measurable_id
    have hγ'_fst : γ'.map Prod.fst = μ'.map T := by
      dsimp only [γ']
      rw [Measure.map_map measurable_fst hmap_meas]
      change γ.map (T ∘ Prod.fst) = μ'.map T
      rw [← Measure.map_map hT_meas measurable_fst, hfst]
    have hγ'_snd : γ'.map Prod.snd = ν := by
      dsimp only [γ']
      rw [Measure.map_map measurable_snd hmap_meas]
      change γ.map Prod.snd = ν
      exact hsnd
    have hW_le : W2sq (μ'.map T) ν ≤ ∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ' :=
      csInf_le hWT_nb.2 ⟨γ', hγ'_fst, hγ'_snd, rfl⟩
    have hint_γ' : ∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ' = ∫ p, ‖p.2 - T p.1‖ ^ 2 ∂γ := by
      dsimp only [γ']
      have haesm : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => ‖p.1 - p.2‖ ^ 2)
          (γ.map (Prod.map T id)) :=
        ((continuous_fst.sub continuous_snd).norm.pow 2).aestronglyMeasurable
      rw [integral_map hmap_meas.aemeasurable haesm]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      dsimp only [Prod.map, id_eq]
      rw [norm_sub_rev]
    have hi_lhs : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        (1 / L) * ‖p.2 - T p.1‖ ^ 2) γ :=
      OMA.P_mo_459135.integrable_of_continuous_of_compact_support hK_prod hγ_supp
        (continuous_const.mul ((continuous_snd.sub (hT_cont.comp continuous_fst)).norm.pow 2))
    have hi_rhs : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
        ‖p.1 - p.2‖ ^ 2 - φ p.1 - ψ p.2) γ :=
      OMA.P_mo_459135.integrable_of_continuous_of_compact_support hK_prod hγ_supp
        (((continuous_fst.sub continuous_snd).norm.pow 2).sub
          (hφ_cont.comp continuous_fst) |>.sub (hψ_cont.comp continuous_snd))
    have hmono : (1 / L) * ∫ p, ‖p.2 - T p.1‖ ^ 2 ∂γ ≤
        ∫ p, (‖p.1 - p.2‖ ^ 2 - φ p.1 - ψ p.2) ∂γ := by
      rw [← integral_const_mul]
      refine integral_mono hi_lhs hi_rhs fun p => ?_
      have h1 := hpt_lower p.1 p.2
      have h2 := hcost_id p.1 p.2
      have h2L : 2 * ((1 / (2 * L)) * ‖p.2 - T p.1‖ ^ 2) = (1 / L) * ‖p.2 - T p.1‖ ^ 2 := by
        field_simp [hL.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_left hW_le (show (0 : ℝ) ≤ 1 / L by positivity)
    rw [hint_γ'] at hmul
    exact hmul.trans hmono
  · have hmD : m * D ≤ W2sq (μ'.map T) ν := by
      refine le_csInf hWT_nb.1 ?_
      rintro c' ⟨γ', hfst', hsnd', rfl⟩
      set γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
        γ'.map (Prod.map S id)
      have hmapS_meas : Measurable (Prod.map S (id : EuclideanSpace ℝ (Fin d) → _)) :=
        hS_meas.prodMap measurable_id
      have hγ_fst : γ.map Prod.fst = μ' := by
        dsimp only [γ]
        rw [Measure.map_map measurable_fst hmapS_meas]
        change γ'.map (S ∘ Prod.fst) = μ'
        rw [← Measure.map_map hS_meas measurable_fst, hfst', Measure.map_map hS_meas hT_meas]
        have hcomp : S ∘ T = id := funext hST
        rw [hcomp, Measure.map_id]
      have hγ_snd : γ.map Prod.snd = ν := by
        dsimp only [γ]
        rw [Measure.map_map measurable_snd hmapS_meas]
        change γ'.map Prod.snd = ν
        exact hsnd'
      have : IsProbabilityMeasure γ := OMA.P_mo_459135.coupling_isProbabilityMeasure hγ_fst
      have hγ_supp : γ (Ω ×ˢ Ω)ᶜ = 0 :=
        OMA.P_mo_459135.coupling_support hΩ hΩ hγ_fst hγ_snd hμ' hν
      have hK_prod : IsCompact (Ω ×ˢ Ω) := hΩ.prod hΩ
      have hD_le : D ≤ ∫ p, (‖p.1 - p.2‖ ^ 2 - φ p.1 - ψ p.2) ∂γ := by
        rw [hD_eq]
        exact csInf_le hS₂_bdd ⟨γ, hγ_fst, hγ_snd, rfl⟩
      have hi_lhs : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          ‖p.1 - p.2‖ ^ 2 - φ p.1 - ψ p.2) γ :=
        OMA.P_mo_459135.integrable_of_continuous_of_compact_support hK_prod hγ_supp
          (((continuous_fst.sub continuous_snd).norm.pow 2).sub
            (hφ_cont.comp continuous_fst) |>.sub (hψ_cont.comp continuous_snd))
      have hi_rhs : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          (1 / m) * ‖p.2 - T p.1‖ ^ 2) γ :=
        OMA.P_mo_459135.integrable_of_continuous_of_compact_support hK_prod hγ_supp
          (continuous_const.mul ((continuous_snd.sub (hT_cont.comp continuous_fst)).norm.pow 2))
      have hmono : ∫ p, (‖p.1 - p.2‖ ^ 2 - φ p.1 - ψ p.2) ∂γ ≤
          (1 / m) * ∫ p, ‖p.2 - T p.1‖ ^ 2 ∂γ := by
        rw [← integral_const_mul]
        refine integral_mono hi_lhs hi_rhs fun p => ?_
        have h1 := hpt_upper p.1 p.2
        have h2 := hcost_id p.1 p.2
        have h2m : 2 * ((1 / (2 * m)) * ‖p.2 - T p.1‖ ^ 2) = (1 / m) * ‖p.2 - T p.1‖ ^ 2 := by
          field_simp [hm.ne']
        linarith
      have hint_γ : ∫ p, ‖p.2 - T p.1‖ ^ 2 ∂γ = ∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ' := by
        dsimp only [γ]
        have haesm : AEStronglyMeasurable
            (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) => ‖p.2 - T p.1‖ ^ 2)
            (γ'.map (Prod.map S id)) :=
          ((continuous_snd.sub (hT_cont.comp continuous_fst)).norm.pow 2).aestronglyMeasurable
        rw [integral_map hmapS_meas.aemeasurable haesm]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        dsimp only [Prod.map, id_eq]
        rw [hTS, norm_sub_rev]
      have hD_le2 : D ≤ (1 / m) * ∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ' := by
        rw [← hint_γ]
        exact hD_le.trans hmono
      have hmul := mul_le_mul_of_nonneg_left hD_le2 hm.le
      have hcancel : m * ((1 / m) * ∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ') = ∫ p, ‖p.1 - p.2‖ ^ 2 ∂γ' := by
        field_simp [hm.ne']
      linarith
    have hmul := mul_le_mul_of_nonneg_left hmD (show (0 : ℝ) ≤ 1 / m by positivity)
    have hcancel : (1 / m) * (m * D) = D := by field_simp [hm.ne']
    linarith
