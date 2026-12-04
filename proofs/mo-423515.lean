import OMAStatements.S_mo_423515
import Mathlib

/-!
If `f * g = c • g` with `g ≠ 0`, then `f = c` on the nonempty open set `{x | g x ≠ 0}`.
Conversely, if `f` is constant on a nonempty open set `U`, complete regularity gives a bounded
bump function `h` supported in `U` with `h x₀ = 1`, and `f * h = c • h`.
Composition with `Real.arctan` (bounded, injective) passes from `C(X, ℝ)` to bounded functions.
-/

theorem OMA.solution : type_of% @OMA.S_mo_423515.main := by
  intro X _ _
  have hE : ∀ (𝕜 : Type) [Field 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜] (F g : X → 𝕜) (c : 𝕜),
      Continuous g → (∀ x, F x * g x = c * g x) → (∃ x, g x ≠ 0) →
      ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ ∀ x ∈ U, F x = c := by
    rintro 𝕜 _ _ _ F g c hg hFg ⟨x₀, hx₀⟩
    exact ⟨{x | g x ≠ 0}, isOpen_ne_fun hg continuous_const, ⟨x₀, hx₀⟩,
      fun x hx => mul_right_cancel₀ hx (hFg x)⟩
  have hB : ∀ U : Set X, IsOpen U → ∀ x₀ ∈ U, ∃ h : X → ℝ, Continuous h ∧
      (∀ x, ‖h x‖ ≤ 1) ∧ h x₀ = 1 ∧ ∀ x ∉ U, h x = 0 := by
    intro U hU x₀ hx₀
    obtain ⟨φ, hφ, h0, h1⟩ := CompletelyRegularSpace.completely_regular_isOpen x₀ U hU hx₀
    refine ⟨fun x => 1 - (φ x : ℝ), continuous_const.sub (continuous_subtype_val.comp hφ),
      fun x => ?_, ?_, fun x hx => ?_⟩
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(φ x).2.1, (φ x).2.2]
    · simp [h0]
    · simp [h1 hx]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨f, hf⟩
    refine ⟨f, fun g c hfg => ?_⟩
    by_contra hg0
    have hex : ∃ x, g x ≠ 0 := by
      by_contra h
      apply hg0
      ext x
      by_contra hx
      exact h ⟨x, hx⟩
    obtain ⟨U, hU, hne, hUc⟩ := hE ℝ f g c g.continuous (fun x => DFunLike.congr_fun hfg x) hex
    apply hf U hU hne
    rintro a ⟨x, hx, rfl⟩ b ⟨y, hy, rfl⟩
    exact (hUc x hx).trans (hUc y hy).symm
  · rintro ⟨f, hf⟩
    refine ⟨f, fun U hU hne hs => ?_⟩
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨h, hc, -, h1, h0⟩ := hB U hU x₀ hx₀
    have hg := hf ⟨h, hc⟩ (f x₀) (by
      ext x
      show f x * h x = f x₀ * h x
      by_cases hx : x ∈ U
      · have e : f x = f x₀ := hs (Set.mem_image_of_mem f hx) (Set.mem_image_of_mem f hx₀)
        rw [e]
      · rw [h0 x hx, mul_zero, mul_zero])
    have h2 : h x₀ = 0 := congrArg (fun g : C(X, ℝ) => g x₀) hg
    rw [h1] at h2
    exact one_ne_zero h2
  · rintro ⟨f, hf⟩
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup (fun x => Real.arctan (f x))
      (Real.continuous_arctan.comp f.continuous) (Real.pi / 2) (fun x => by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩),
      fun g c hfg => ?_⟩
    by_contra hg0
    have hex : ∃ x, g x ≠ 0 := by
      by_contra h
      apply hg0
      ext x
      by_contra hx
      exact h ⟨x, hx⟩
    obtain ⟨U, hU, hne, hUc⟩ := hE ℝ (fun x => Real.arctan (f x)) g c g.continuous
      (fun x => DFunLike.congr_fun hfg x) hex
    apply hf U hU hne
    rintro a ⟨x, hx, rfl⟩ b ⟨y, hy, rfl⟩
    exact Real.arctan_injective ((hUc x hx).trans (hUc y hy).symm)
  · rintro ⟨F, hF⟩
    refine ⟨F.toContinuousMap, fun U hU hne hs => ?_⟩
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨h, hc, hb, h1, h0⟩ := hB U hU x₀ hx₀
    have hg := hF (BoundedContinuousFunction.ofNormedAddCommGroup h hc 1 hb) (F x₀) (by
      ext x
      show F x * h x = F x₀ * h x
      by_cases hx : x ∈ U
      · have e : F x = F x₀ :=
          hs (Set.mem_image_of_mem F.toContinuousMap hx)
            (Set.mem_image_of_mem F.toContinuousMap hx₀)
        rw [e]
      · rw [h0 x hx, mul_zero, mul_zero])
    have h2 : h x₀ = 0 :=
      congrArg (fun g : BoundedContinuousFunction X ℝ => g x₀) hg
    rw [h1] at h2
    exact one_ne_zero h2
  · rintro ⟨f, hf⟩
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup
      (fun x => ((Real.arctan (f x) : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp (Real.continuous_arctan.comp f.continuous))
      (Real.pi / 2) (fun x => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
        exact ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩),
      fun x => Complex.conj_ofReal _, fun g c hfg => ?_⟩
    by_contra hg0
    have hex : ∃ x, g x ≠ 0 := by
      by_contra h
      apply hg0
      ext x
      by_contra hx
      exact h ⟨x, hx⟩
    obtain ⟨U, hU, hne, hUc⟩ := hE ℂ (fun x => ((Real.arctan (f x) : ℝ) : ℂ)) g c
      g.continuous (fun x => DFunLike.congr_fun hfg x) hex
    apply hf U hU hne
    rintro a ⟨x, hx, rfl⟩ b ⟨y, hy, rfl⟩
    exact Real.arctan_injective (Complex.ofReal_injective ((hUc x hx).trans (hUc y hy).symm))
  · rintro ⟨F, hstar, hF⟩
    have hr : ∀ y, (((F y).re : ℝ) : ℂ) = F y := fun y => Complex.conj_eq_iff_re.mp (hstar y)
    refine ⟨⟨fun x => (F x).re, Complex.continuous_re.comp F.continuous⟩,
      fun U hU hne hs => ?_⟩
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨h, hc, hb, h1, h0⟩ := hB U hU x₀ hx₀
    have hg := hF (BoundedContinuousFunction.ofNormedAddCommGroup (fun x => ((h x : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp hc) 1 (fun x => by rw [Complex.norm_real]; exact hb x))
      (F x₀) (by
      ext x
      show F x * (h x : ℂ) = F x₀ * (h x : ℂ)
      by_cases hx : x ∈ U
      · have e : (F x).re = (F x₀).re :=
          hs (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hx₀)
        rw [← hr x, ← hr x₀, e]
      · rw [h0 x hx, Complex.ofReal_zero, mul_zero, mul_zero])
    have h2 : ((h x₀ : ℝ) : ℂ) = 0 :=
      congrArg (fun g : BoundedContinuousFunction X ℂ => g x₀) hg
    rw [h1, Complex.ofReal_one] at h2
    exact one_ne_zero h2
