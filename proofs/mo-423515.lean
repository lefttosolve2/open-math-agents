import OMAStatements.S_mo_423515
import Mathlib

namespace OMA.P_mo_423515

private lemma bump_of_open_nonempty {X : Type} [TopologicalSpace X] [CompletelyRegularSpace X]
    {U : Set X} (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ g : BoundedContinuousFunction X ℝ, g ≠ 0 ∧ ∀ x, x ∉ U → g x = 0 := by
  obtain ⟨x₀, hx₀⟩ := hUne
  obtain ⟨φ, hφ_cont, hφ0, hφ1⟩ := CompletelyRegularSpace.completely_regular_isOpen x₀ U hU hx₀
  let f : C(X, ℝ) := ⟨fun x => 1 - (φ x : ℝ), continuous_const.sub (continuous_subtype_val.comp hφ_cont)⟩
  let g : BoundedContinuousFunction X ℝ :=
    BoundedContinuousFunction.mkOfBound f 1 (fun x y => by
      rw [Real.dist_eq]
      have hx0 : (0 : ℝ) ≤ φ x := (φ x).2.1
      have hx1 : (φ x : ℝ) ≤ 1 := (φ x).2.2
      have hy0 : (0 : ℝ) ≤ φ y := (φ y).2.1
      have hy1 : (φ y : ℝ) ≤ 1 := (φ y).2.2
      change |(1 - (φ x : ℝ)) - (1 - (φ y : ℝ))| ≤ 1
      rw [abs_le]
      constructor <;> linarith)
  refine ⟨g, ?_, ?_⟩
  · intro hg
    have hval := congr_arg (fun h : BoundedContinuousFunction X ℝ => h x₀) hg
    have hgx₀ : g x₀ = 1 := by
      change 1 - (φ x₀ : ℝ) = 1
      simp [hφ0]
    rw [hgx₀] at hval
    norm_num at hval
  · intro x hx
    change 1 - (φ x : ℝ) = 0
    have h1 : φ x = 1 := hφ1 hx
    simp [h1]

private noncomputable def arctanBCF {X : Type} [TopologicalSpace X] (f : C(X, ℝ)) :
    BoundedContinuousFunction X ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => Real.arctan (f x), Real.continuous_arctan.comp f.continuous⟩
    Real.pi
    (fun x y => by
      rw [Real.dist_eq]
      have hx1 := Real.neg_pi_div_two_lt_arctan (f x)
      have hx2 := Real.arctan_lt_pi_div_two (f x)
      have hy1 := Real.neg_pi_div_two_lt_arctan (f y)
      have hy2 := Real.arctan_lt_pi_div_two (f y)
      change |Real.arctan (f x) - Real.arctan (f y)| ≤ Real.pi
      rw [abs_le]
      constructor <;> linarith)

private noncomputable def ofRealBCF {X : Type} [TopologicalSpace X]
    (f : BoundedContinuousFunction X ℝ) : BoundedContinuousFunction X ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
    (Classical.choose f.map_bounded')
    (fun x y => by
      change dist (f x : ℂ) (f y : ℂ) ≤ _
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]
      exact Classical.choose_spec f.map_bounded' x y)

private noncomputable def reBCF {X : Type} [TopologicalSpace X]
    (f : BoundedContinuousFunction X ℂ) : BoundedContinuousFunction X ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => (f x).re, Complex.continuous_re.comp f.continuous⟩
    (Classical.choose f.map_bounded')
    (fun x y => by
      change dist (f x).re (f y).re ≤ _
      rw [Real.dist_eq, ← Complex.sub_re]
      exact (Complex.abs_re_le_norm (f x - f y)).trans
        (by simpa [Complex.dist_eq] using Classical.choose_spec f.map_bounded' x y))

private lemma c_iff {X : Type} [TopologicalSpace X] [CompletelyRegularSpace X] :
    (∃ f : C(X, ℝ), ∀ U : Set X, IsOpen U → U.Nonempty → ¬ Set.Subsingleton (f '' U)) ↔
    (∃ f : C(X, ℝ), ∀ (g : C(X, ℝ)) (c : ℝ), f * g = c • g → g = 0) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, fun g c hfg => ?_⟩
    by_contra hg
    have hex : ∃ x₀ : X, g x₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hg (by ext x; exact hall x)
    obtain ⟨x₀, hx₀⟩ := hex
    let U : Set X := {x | g x ≠ 0}
    have hUopen : IsOpen U := isOpen_ne.preimage g.continuous
    have hUne : U.Nonempty := ⟨x₀, hx₀⟩
    refine hf U hUopen hUne ?_
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    have h1 := congr_arg (fun h : C(X, ℝ) => h x₁) hfg
    have h2 := congr_arg (fun h : C(X, ℝ) => h x₂) hfg
    simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul] at h1 h2
    have e1 : f x₁ = c := mul_right_cancel₀ hx₁ h1
    have e2 : f x₂ = c := mul_right_cancel₀ hx₂ h2
    exact e1.trans e2.symm
  · rintro ⟨f, hf⟩
    refine ⟨f, fun U hU hUne hsub => ?_⟩
    obtain ⟨x₀, hx₀⟩ := hUne
    obtain ⟨g, hgne, hgzero⟩ := bump_of_open_nonempty hU ⟨x₀, hx₀⟩
    have hfg : f * g.toContinuousMap = (f x₀) • g.toContinuousMap := by
      ext x
      simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
      by_cases hx : x ∈ U
      · have hfx : f x = f x₀ := hsub ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩
        rw [hfx]
      · have hgx : g x = 0 := hgzero x hx
        change f x * g x = f x₀ * g x
        rw [hgx, mul_zero, mul_zero]
    have hgz : g.toContinuousMap = 0 := hf g.toContinuousMap (f x₀) hfg
    exact hgne (by ext x; exact congr_arg (fun h : C(X, ℝ) => h x) hgz)

private lemma bcf_real_iff {X : Type} [TopologicalSpace X] [CompletelyRegularSpace X] :
    (∃ f : C(X, ℝ), ∀ U : Set X, IsOpen U → U.Nonempty → ¬ Set.Subsingleton (f '' U)) ↔
    (∃ f : BoundedContinuousFunction X ℝ,
      ∀ (g : BoundedContinuousFunction X ℝ) (c : ℝ), f * g = c • g → g = 0) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨arctanBCF f, fun g c hfg => ?_⟩
    by_contra hg
    have hex : ∃ x₀ : X, g x₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hg (by ext x; exact hall x)
    obtain ⟨x₀, hx₀⟩ := hex
    let U : Set X := {x | g x ≠ 0}
    have hUopen : IsOpen U := isOpen_ne.preimage g.continuous
    have hUne : U.Nonempty := ⟨x₀, hx₀⟩
    refine hf U hUopen hUne ?_
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
    have h1 := congr_arg (fun h : BoundedContinuousFunction X ℝ => h x₁) hfg
    have h2 := congr_arg (fun h : BoundedContinuousFunction X ℝ => h x₂) hfg
    simp only [BoundedContinuousFunction.coe_mul, BoundedContinuousFunction.coe_smul,
      Pi.mul_apply, smul_eq_mul] at h1 h2
    have e1 : Real.arctan (f x₁) = c := mul_right_cancel₀ hx₁ h1
    have e2 : Real.arctan (f x₂) = c := mul_right_cancel₀ hx₂ h2
    have htan := congr_arg Real.tan (e1.trans e2.symm)
    simpa [Real.tan_arctan] using htan
  · rintro ⟨F, hF⟩
    refine ⟨F.toContinuousMap, fun U hU hUne hsub => ?_⟩
    obtain ⟨x₀, hx₀⟩ := hUne
    obtain ⟨g, hgne, hgzero⟩ := bump_of_open_nonempty hU ⟨x₀, hx₀⟩
    have hFg : F * g = (F x₀) • g := by
      ext x
      simp only [BoundedContinuousFunction.coe_mul, BoundedContinuousFunction.coe_smul,
        Pi.mul_apply, smul_eq_mul]
      by_cases hx : x ∈ U
      · have hfx : F x = F x₀ := hsub ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩
        rw [hfx]
      · rw [hgzero x hx, mul_zero, mul_zero]
    exact hgne (hF g (F x₀) hFg)

private lemma bcf_complex_iff {X : Type} [TopologicalSpace X] [CompletelyRegularSpace X] :
    (∃ f : BoundedContinuousFunction X ℝ,
      ∀ (g : BoundedContinuousFunction X ℝ) (c : ℝ), f * g = c • g → g = 0) ↔
    (∃ f : BoundedContinuousFunction X ℂ,
      (∀ x, star (f x) = f x) ∧
      ∀ (g : BoundedContinuousFunction X ℂ) (c : ℂ), f * g = c • g → g = 0) := by
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨ofRealBCF F, fun x => by simp [ofRealBCF], fun g c hfg => ?_⟩
    by_contra hg
    have hex : ∃ x₀ : X, g x₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hg (by ext x; exact hall x)
    obtain ⟨x₀, hx₀⟩ := hex
    let U : Set X := {x | g x ≠ 0}
    have hUopen : IsOpen U := isOpen_ne.preimage g.continuous
    obtain ⟨h, hhne, hhzero⟩ := bump_of_open_nonempty hUopen ⟨x₀, hx₀⟩
    have h0 := congr_arg (fun k : BoundedContinuousFunction X ℂ => k x₀) hfg
    simp only [BoundedContinuousFunction.coe_mul, BoundedContinuousFunction.coe_smul,
      Pi.mul_apply, smul_eq_mul] at h0
    have hc : (F x₀ : ℂ) = c := mul_right_cancel₀ hx₀ h0
    have hFh : F * h = (F x₀) • h := by
      ext x
      simp only [BoundedContinuousFunction.coe_mul, BoundedContinuousFunction.coe_smul,
        Pi.mul_apply, smul_eq_mul]
      by_cases hx : x ∈ U
      · have hx' := congr_arg (fun k : BoundedContinuousFunction X ℂ => k x) hfg
        simp only [BoundedContinuousFunction.coe_mul, BoundedContinuousFunction.coe_smul,
          Pi.mul_apply, smul_eq_mul] at hx'
        have hfx : (F x : ℂ) = c := mul_right_cancel₀ hx hx'
        have hfx' : F x = F x₀ := Complex.ofReal_injective (hfx.trans hc.symm)
        rw [hfx']
      · rw [hhzero x hx, mul_zero, mul_zero]
    exact hhne (hF h (F x₀) hFh)
  · rintro ⟨F, hstar, hF⟩
    refine ⟨reBCF F, fun g c hfg => ?_⟩
    have hreal : ∀ x, ((reBCF F x : ℝ) : ℂ) = F x := by
      intro x
      change ((F x).re : ℂ) = F x
      have hconj := hstar x
      have him : (F x).im = 0 := by
        have := congr_arg Complex.im hconj
        simp at this
        linarith
      exact Complex.ext rfl (by simp [him])
    have hFc : F * ofRealBCF g = (c : ℂ) • ofRealBCF g := by
      ext x
      simp only [BoundedContinuousFunction.coe_mul, BoundedContinuousFunction.coe_smul,
        Pi.mul_apply, smul_eq_mul]
      change F x * (g x : ℂ) = (c : ℂ) * (g x : ℂ)
      rw [← hreal x, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      have hx := congr_arg (fun k : BoundedContinuousFunction X ℝ => k x) hfg
      simpa using hx
    have hgc : ofRealBCF g = 0 := hF (ofRealBCF g) (c : ℂ) hFc
    ext x
    have hx := congr_arg (fun k : BoundedContinuousFunction X ℂ => k x) hgc
    exact Complex.ofReal_injective (by simpa [ofRealBCF] using hx)

end OMA.P_mo_423515

theorem OMA.solution : type_of% @OMA.S_mo_423515.main := by
  intro X _ _
  refine ⟨OMA.P_mo_423515.c_iff, OMA.P_mo_423515.bcf_real_iff,
    OMA.P_mo_423515.bcf_real_iff.trans OMA.P_mo_423515.bcf_complex_iff⟩
