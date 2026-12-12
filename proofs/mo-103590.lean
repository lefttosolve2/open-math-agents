-- Streamlined proof building on the construction by @connoranderson and @xor2k
import OMAStatements.S_mo_103590

open scoped InnerProductSpace

namespace OMA.S_mo_103590

private lemma necessity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (C : ℝ) (hb : ∀ x : H, ‖x‖ = 1 → liftBound T C (ℂ ∙ x)) :
    T = 0 ∨ ∀ x : H, ‖x‖ ^ 2 ≤ C * ‖⟪x, T x⟫_ℂ‖ := by
  by_cases hT : T = 0; · exact Or.inl hT
  right
  have lb (z : H) (hz : ‖z‖ = 1) (hn : ⟪z, T z⟫_ℂ ≠ 0) : 1 ≤ C * ‖⟪z, T z⟫_ℂ‖ := by
    obtain ⟨y, hy, he, hb⟩ := hb z hz z (Submodule.mem_span_singleton_self z)
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
    simp only [map_smul, Submodule.starProjection_unit_singleton ℂ hz, inner_smul_right] at he
    have ha : a = 1 := mul_right_cancel₀ hn <|
      ((smul_left_injective ℂ (by rintro rfl; simp at hz)) he).trans (one_mul _).symm
    simpa [ha, Submodule.starProjection_unit_singleton ℂ hz, norm_smul, hz] using hb
  have hz_all : ∀ x : H, ‖x‖ = 1 → 1 ≤ C * ‖⟪x, T x⟫_ℂ‖ := by
    intro x hx
    by_cases hq : ⟪x, T x⟫_ℂ = 0
    · exfalso
      have hs : ¬ ∀ v : H, ⟪T v, v⟫_ℂ = 0 := fun hh =>
        hT (ContinuousLinearMap.coe_injective ((inner_map_self_eq_zero T.toLinearMap).mp hh))
      push Not at hs
      obtain ⟨v, hv⟩ := hs
      have h0 : v ≠ 0 := by rintro rfl; simp at hv
      let y : H := (‖v‖⁻¹ : ℂ) • v
      have hy : ‖y‖ = 1 := norm_smul_inv_norm (𝕜 := ℂ) h0
      have hy0 : ⟪y, T y⟫_ℂ ≠ 0 := by
        have hvv : ⟪v, T v⟫_ℂ ≠ 0 := (inner_eq_zero_symm (𝕜 := ℂ)).not.mp hv
        simp [y, h0, hvv]
      let γ : ℝ → H := fun t => ((1 - t : ℝ) : ℂ) • x + (t : ℂ) • y
      have hγc : Continuous γ :=
        ((Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)).smul continuous_const).add
          ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const)
      have hγ : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ 0 := by
        intro t ht hzero
        have hn := congrArg norm ((eq_neg_iff_add_eq_zero.mpr hzero).symm)
        simp only [norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, hx, hy, mul_one,
          abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)] at hn
        have ht2 : t = 1 / 2 := by linarith
        rw [ht2] at hzero
        have hyx : y = -x := by
          apply smul_right_injective H (show (2⁻¹ : ℂ) ≠ 0 by norm_num)
          simp only [γ] at hzero
          norm_num at hzero
          simpa [eq_neg_iff_add_eq_zero, add_comm] using hzero
        exact hy0 (by simp [hyx, hq])
      let g : ℝ → H := fun t => ((‖γ t‖⁻¹ : ℝ) : ℂ) • γ t
      let f : H → ℝ := fun z => C * ‖⟪z, T z⟫_ℂ‖
      have hgcont : ContinuousOn g (Set.Icc 0 1) :=
        (Complex.continuous_ofReal.comp_continuousOn
          ((continuous_norm.comp hγc).continuousOn.inv₀ fun t ht => norm_ne_zero_iff.mpr (hγ t ht))).smul
          hγc.continuousOn
      have hfcont : ContinuousOn (f ∘ g) (Set.Icc 0 1) :=
        (continuous_const.mul (continuous_id.inner T.continuous).norm).comp_continuousOn hgcont
      have hf0 : f (g 0) = 0 := by simp [f, g, γ, hx, hq]
      have hf1 : 1 ≤ f (g 1) := by
        have hg1 : g 1 = y := by simp [g, γ, hy]
        rw [hg1]; exact lb y hy hy0
      obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hfcont
        (show (1 / 2 : ℝ) ∈ Set.Icc (f (g 0)) (f (g 1)) from ⟨by linarith, by linarith⟩)
      have hgt : ‖g t‖ = 1 := by simpa [g, Complex.ofReal_inv] using norm_smul_inv_norm (𝕜 := ℂ) (hγ t ht)
      have hgt0 : ⟪g t, T (g t)⟫_ℂ ≠ 0 := fun h => by simp [f, h] at hft
      dsimp at hft
      linarith [lb (g t) hgt hgt0]
    · exact lb x hx hq
  intro x
  by_cases hx : x = 0; · simp [hx]
  have hh := hz_all ((‖x‖⁻¹ : ℂ) • x) (norm_smul_inv_norm (𝕜 := ℂ) hx)
  simp only [map_smul, inner_smul_left, inner_smul_right, norm_mul, Complex.norm_conj, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, abs_norm] at hh
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  field_simp [hn.ne'] at hh
  nlinarith [sq ‖x‖]

end OMA.S_mo_103590

open OMA.S_mo_103590 in
theorem OMA.solution : type_of% @OMA.S_mo_103590.main := by
  refine ⟨fun _ _ _ T C hC => ⟨fun h => necessity T C fun x _ => h (ℂ ∙ x), ?_⟩, ?_⟩
  · rintro (rfl | h) G _ x hx
    · exact ⟨0, G.zero_mem, by simp, by simp⟩
    · refine ⟨x, hx, rfl, ?_⟩
      by_cases hz : x = 0; · simp [hz]
      have he := G.starProjection_inner_eq_zero (T x) x hx
      rw [inner_sub_left, sub_eq_zero] at he
      have hi : ‖⟪x, T x⟫_ℂ‖ ≤ ‖x‖ * ‖G.starProjection (T x)‖ := by
        rw [← norm_inner_symm, he, norm_inner_symm]; exact norm_inner_le_norm _ _
      nlinarith only [(h x).trans (mul_le_mul_of_nonneg_left hi hC.le), norm_pos_iff.mpr hz]
  · let T := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.swap (0 : Fin 2) 1)
    refine ⟨T, fun x => by ext i; simp [T], fun C _ => ?_⟩
    by_contra! hn
    let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
    have he : ‖e₀‖ = 1 := by simp [e₀]
    have ht : T e₀ = EuclideanSpace.single (1 : Fin 2) 1 := by simp [T, e₀]
    have hT : T.toLinearIsometry.toContinuousLinearMap ≠ 0 := by
      intro h
      have hh := congrArg (fun L : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) => ‖L e₀‖) h
      change ‖T e₀‖ = ‖(0 : EuclideanSpace ℂ (Fin 2))‖ at hh
      simp [he] at hh
    have hv := (necessity _ C hn).resolve_left hT e₀
    change ‖e₀‖ ^ 2 ≤ C * ‖⟪e₀, T e₀⟫_ℂ‖ at hv
    norm_num [he, ht, e₀, EuclideanSpace.inner_single_left] at hv
