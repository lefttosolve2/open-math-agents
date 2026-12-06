import OMAStatements.S_mo_423515
import Mathlib

namespace OMA.W253

lemma L1 {X 𝕜 : Type} [TopologicalSpace X] [RCLike 𝕜] (f g : X → 𝕜) (hg : Continuous g) (c : 𝕜)
    (h : ∀ x, f x * g x = c * g x) (x0 : X) (hx0 : g x0 ≠ 0) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ (f '' U).Subsingleton := by
  refine ⟨{x | g x ≠ 0}, isOpen_ne_fun hg continuous_const, ⟨x0, hx0⟩, ?_⟩
  have : ∀ x, g x ≠ 0 → f x = c := fun x hx => mul_right_cancel₀ hx (h x)
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  rw [this a ha, this b hb]

lemma L2 {X 𝕜 : Type} [TopologicalSpace X] [CompletelyRegularSpace X] [RCLike 𝕜] (U : Set X)
    (hU : IsOpen U) (x0 : X) (hx0 : x0 ∈ U) :
    ∃ b : BoundedContinuousFunction X 𝕜, b x0 = 1 ∧ ∀ x, x ∉ U → b x = 0 := by
  obtain ⟨f, hf, hfx, hfK⟩ := CompletelyRegularSpace.completely_regular x0 Uᶜ hU.isClosed_compl
    (by simpa using hx0)
  have hc : Continuous fun x => (((1 : ℝ) - (f x : ℝ) : ℝ) : 𝕜) :=
    RCLike.continuous_ofReal.comp (continuous_const.sub (continuous_subtype_val.comp hf))
  refine ⟨BoundedContinuousFunction.mkOfBound ⟨_, hc⟩ 1 ?_, ?_, ?_⟩
  · intro x y
    simp only [ContinuousMap.coe_mk]
    rw [dist_eq_norm, ← RCLike.ofReal_sub, RCLike.norm_ofReal]
    have h1 := (f x).2.1
    have h2 := (f x).2.2
    have h3 := (f y).2.1
    have h4 := (f y).2.2
    rw [abs_le]
    constructor <;> linarith
  · simp [hfx]
  · intro x hx
    have := hfK (show x ∈ Uᶜ from hx)
    simp [this]

lemma L3 {X 𝕜 : Type} [TopologicalSpace X] [CompletelyRegularSpace X] [RCLike 𝕜] (φ : X → 𝕜)
    (U : Set X) (hU : IsOpen U) (hne : U.Nonempty) (hs : (φ '' U).Subsingleton) :
    ∃ (b : BoundedContinuousFunction X 𝕜) (x0 : X), b x0 = 1 ∧ ∀ x, φ x * b x = φ x0 * b x := by
  obtain ⟨x0, hx0⟩ := hne
  obtain ⟨b, hb1, hb0⟩ := L2 (𝕜 := 𝕜) U hU x0 hx0
  refine ⟨b, x0, hb1, fun x => ?_⟩
  by_cases hx : x ∈ U
  · rw [hs ⟨x, hx, rfl⟩ ⟨x0, hx0, rfl⟩]
  · rw [hb0 x hx]; simp

noncomputable def atR {X : Type} [TopologicalSpace X] (f : C(X, ℝ)) : BoundedContinuousFunction X ℝ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => Real.arctan (f x),
    Real.continuous_arctan.comp f.continuous⟩ Real.pi (by
    intro x y
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    have := Real.arctan_lt_pi_div_two (f x)
    have := Real.neg_pi_div_two_lt_arctan (f x)
    have := Real.arctan_lt_pi_div_two (f y)
    have := Real.neg_pi_div_two_lt_arctan (f y)
    rw [abs_le]; constructor <;> linarith)

noncomputable def atC {X : Type} [TopologicalSpace X] (f : C(X, ℝ)) : BoundedContinuousFunction X ℂ :=
  BoundedContinuousFunction.mkOfBound ⟨fun x => (Real.arctan (f x) : ℂ),
    Complex.continuous_ofReal.comp (Real.continuous_arctan.comp f.continuous)⟩ Real.pi (by
    intro x y
    simp only [ContinuousMap.coe_mk]
    rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have := Real.arctan_lt_pi_div_two (f x)
    have := Real.neg_pi_div_two_lt_arctan (f x)
    have := Real.arctan_lt_pi_div_two (f y)
    have := Real.neg_pi_div_two_lt_arctan (f y)
    rw [abs_le]; constructor <;> linarith)

lemma arctan_sub {X : Type} (f : X → ℝ) (U : Set X)
    (h : ((fun x => Real.arctan (f x)) '' U).Subsingleton) : (f '' U).Subsingleton := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact Real.arctan_injective (h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)

lemma arctanC_sub {X : Type} (f : X → ℝ) (U : Set X)
    (h : ((fun x => (Real.arctan (f x) : ℂ)) '' U).Subsingleton) : (f '' U).Subsingleton := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  exact Real.arctan_injective (Complex.ofReal_injective (h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩))

end OMA.W253

open OMA.W253 in
theorem OMA.solution : type_of% @OMA.S_mo_423515.main := by
  intro X _ _
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨f, hf⟩
    refine ⟨f, fun g c hgc => ?_⟩
    by_contra hg
    obtain ⟨x0, hx0⟩ : ∃ x, g x ≠ 0 := by
      by_contra hh; exact hg (ContinuousMap.ext fun x => not_not.mp fun h => hh ⟨x, h⟩)
    obtain ⟨U, hU, hne, hs⟩ := L1 (𝕜 := ℝ) f g g.continuous c
      (fun x => by simpa using congrArg (fun k : C(X, ℝ) => k x) hgc) x0 hx0
    exact hf U hU hne hs
  · rintro ⟨f, hf⟩
    refine ⟨f, fun U hU hne hs => ?_⟩
    obtain ⟨b, x0, hb1, hb⟩ := L3 (𝕜 := ℝ) f U hU hne hs
    have := hf b.toContinuousMap (f x0) (by ext x; simpa using hb x)
    have h2 := congrArg (fun k : C(X, ℝ) => k x0) this
    simp [hb1] at h2
  · rintro ⟨f, hf⟩
    refine ⟨atR f, fun g c hgc => ?_⟩
    by_contra hg
    obtain ⟨x0, hx0⟩ : ∃ x, g x ≠ 0 := by
      by_contra hh; exact hg (BoundedContinuousFunction.ext fun x => not_not.mp fun h => hh ⟨x, h⟩)
    obtain ⟨U, hU, hne, hs⟩ := L1 (𝕜 := ℝ) (fun x => Real.arctan (f x)) g g.continuous c
      (fun x => by simpa [atR] using congrArg (fun k : BoundedContinuousFunction X ℝ => k x) hgc)
      x0 hx0
    exact hf U hU hne (arctan_sub f U hs)
  · rintro ⟨f, hf⟩
    refine ⟨f.toContinuousMap, fun U hU hne hs => ?_⟩
    obtain ⟨b, x0, hb1, hb⟩ := L3 (𝕜 := ℝ) f U hU hne hs
    have := hf b (f x0) (by ext x; simpa using hb x)
    have h2 := congrArg (fun k : BoundedContinuousFunction X ℝ => k x0) this
    simp [hb1] at h2
  · rintro ⟨f, hf⟩
    refine ⟨atC f, fun x => Complex.conj_ofReal _, fun g c hgc => ?_⟩
    by_contra hg
    obtain ⟨x0, hx0⟩ : ∃ x, g x ≠ 0 := by
      by_contra hh; exact hg (BoundedContinuousFunction.ext fun x => not_not.mp fun h => hh ⟨x, h⟩)
    obtain ⟨U, hU, hne, hs⟩ := L1 (𝕜 := ℂ) (fun x => (Real.arctan (f x) : ℂ)) g g.continuous c
      (fun x => by simpa [atC] using congrArg (fun k : BoundedContinuousFunction X ℂ => k x) hgc)
      x0 hx0
    exact hf U hU hne (arctanC_sub f U hs)
  · rintro ⟨f, hherm, hf⟩
    refine ⟨⟨fun x => (f x).re, Complex.continuous_re.comp f.continuous⟩, fun U hU hne hs => ?_⟩
    have hre : ∀ x, ((f x).re : ℂ) = f x := fun x => Complex.conj_eq_iff_re.mp (hherm x)
    have hs' : (f '' U).Subsingleton := by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [← hre a, ← hre b]
      exact congrArg _ (hs ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
    obtain ⟨b, x0, hb1, hb⟩ := L3 (𝕜 := ℂ) f U hU hne hs'
    have := hf b (f x0) (by ext x; simpa using hb x)
    have h2 := congrArg (fun k : BoundedContinuousFunction X ℂ => k x0) this
    simp [hb1] at h2
