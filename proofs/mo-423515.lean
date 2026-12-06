import OMAStatements.S_mo_423515

private lemma exists_bump {X : Type} [TopologicalSpace X] [CompletelyRegularSpace X]
    {U : Set X} (hU : IsOpen U) {x₀ : X} (hx₀ : x₀ ∈ U) :
    ∃ g : BoundedContinuousFunction X ℝ, g x₀ = 1 ∧ ∀ x, x ∉ U → g x = 0 := by
  obtain ⟨h, hcont, h0, h1⟩ :=
    CompletelyRegularSpace.completely_regular x₀ Uᶜ hU.isClosed_compl (by simpa using hx₀)
  refine ⟨BoundedContinuousFunction.mkOfBound
    ⟨fun x => 1 - (h x : ℝ), continuous_const.sub (continuous_subtype_val.comp hcont)⟩ 1 ?_, ?_, ?_⟩
  · intro x y
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    have hx0 : (0 : ℝ) ≤ (h x : ℝ) := (h x).2.1
    have hx1 : (h x : ℝ) ≤ 1 := (h x).2.2
    have hy0 : (0 : ℝ) ≤ (h y : ℝ) := (h y).2.1
    have hy1 : (h y : ℝ) ≤ 1 := (h y).2.2
    rw [abs_le]
    constructor <;> linarith
  · simp [BoundedContinuousFunction.mkOfBound, h0]
  · intro x hx
    have : h x = 1 := h1 hx
    simp [BoundedContinuousFunction.mkOfBound, this]

private lemma nlc_of_no_eigen_C {X : Type} [TopologicalSpace X] [CompletelyRegularSpace X]
    (f : C(X, ℝ)) (hf : ∀ (g : C(X, ℝ)) (c : ℝ), f * g = c • g → g = 0) :
    ∀ U : Set X, IsOpen U → U.Nonempty → ¬ Set.Subsingleton (f '' U) := by
  intro U hU ⟨x₀, hx₀⟩ hsub
  obtain ⟨g, hg1, hg0⟩ := exists_bump hU hx₀
  have heig : f * g.toContinuousMap = (f x₀) • g.toContinuousMap := by
    ext x
    simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ U
    · have hfx : f x = f x₀ := hsub ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩
      rw [hfx]
    · have hgx : g.toContinuousMap x = 0 := hg0 x hx
      rw [hgx, mul_zero, mul_zero]
  have hzero := hf g.toContinuousMap (f x₀) heig
  have h1 : g x₀ = 0 := congrArg (fun k : C(X, ℝ) => k x₀) hzero
  linarith

private lemma no_eigen_C_of_nlc {X : Type} [TopologicalSpace X]
    (f : C(X, ℝ)) (hf : ∀ U : Set X, IsOpen U → U.Nonempty → ¬ Set.Subsingleton (f '' U)) :
    ∀ (g : C(X, ℝ)) (c : ℝ), f * g = c • g → g = 0 := by
  intro g c heig
  by_contra hne
  have hne' : ∃ x, g x ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (ContinuousMap.ext hall)
  let U : Set X := {x | g x ≠ 0}
  have hUopen : IsOpen U := isOpen_ne_fun g.continuous continuous_const
  have hUsub : Set.Subsingleton (f '' U) := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hfx : f x * g x = c * g x := congrArg (fun k : C(X, ℝ) => k x) heig
    have hfy : f y * g y = c * g y := congrArg (fun k : C(X, ℝ) => k y) heig
    have hx' : f x = c := mul_right_cancel₀ hx hfx
    have hy' : f y = c := mul_right_cancel₀ hy hfy
    rw [hx', hy']
  exact hf U hUopen hne' hUsub

private noncomputable def arctanComp {X : Type} [TopologicalSpace X] (f : C(X, ℝ)) :
    BoundedContinuousFunction X ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => Real.arctan (f x), Real.continuous_arctan.comp f.continuous⟩ Real.pi (by
      intro x y
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      have hx1 : -(Real.pi / 2) < Real.arctan (f x) := Real.neg_pi_div_two_lt_arctan _
      have hx2 : Real.arctan (f x) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
      have hy1 : -(Real.pi / 2) < Real.arctan (f y) := Real.neg_pi_div_two_lt_arctan _
      have hy2 : Real.arctan (f y) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
      rw [abs_le]
      constructor <;> linarith)

private noncomputable def ofRealBCF {X : Type} [TopologicalSpace X]
    (f : BoundedContinuousFunction X ℝ) : BoundedContinuousFunction X ℂ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
    (2 * ‖f‖) (by
      intro x y
      simp only [ContinuousMap.coe_mk, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]
      have hx : ‖f x‖ ≤ ‖f‖ := f.norm_coe_le_norm x
      have hy : ‖f y‖ ≤ ‖f‖ := f.norm_coe_le_norm y
      rw [Real.norm_eq_abs] at hx hy ⊢
      have := abs_sub (f x) (f y)
      linarith)

theorem OMA.solution : type_of% @OMA.S_mo_423515.main := by
  intro X _ _
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨f, hf⟩
      exact ⟨f, no_eigen_C_of_nlc f hf⟩
    · rintro ⟨f, hf⟩
      exact ⟨f, nlc_of_no_eigen_C f hf⟩
  · constructor
    · rintro ⟨f, hf⟩
      refine ⟨arctanComp f, fun g c heig => ?_⟩
      have hnlc : ∀ U : Set X, IsOpen U → U.Nonempty → ¬ Set.Subsingleton ((arctanComp f).toContinuousMap '' U) := by
        intro U hU hne hsub
        refine hf U hU hne ?_
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        exact Real.arctan_injective (hsub ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)
      have hzero := no_eigen_C_of_nlc (arctanComp f).toContinuousMap hnlc g.toContinuousMap c (by
        ext x; exact congrArg (fun k : BoundedContinuousFunction X ℝ => k x) heig)
      exact BoundedContinuousFunction.ext fun x => congrArg (fun k : C(X, ℝ) => k x) hzero
    · rintro ⟨f, hf⟩
      refine ⟨f.toContinuousMap, fun U hU ⟨x₀, hx₀⟩ hsub => ?_⟩
      obtain ⟨g, hg1, hg0⟩ := exists_bump hU hx₀
      have heig : f * g = (f x₀) • g := by
        ext x
        simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply, BoundedContinuousFunction.coe_smul,
          smul_eq_mul]
        by_cases hx : x ∈ U
        · have hfx : f x = f x₀ := hsub ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩
          rw [hfx]
        · rw [hg0 x hx, mul_zero, mul_zero]
      have hzero := hf g (f x₀) heig
      have h1 : g x₀ = 0 := congrArg (fun k : BoundedContinuousFunction X ℝ => k x₀) hzero
      linarith
  · constructor
    · rintro ⟨f, hf⟩
      let fb : BoundedContinuousFunction X ℝ := arctanComp f
      refine ⟨ofRealBCF fb, ?_, ?_⟩
      · intro x
        simp [ofRealBCF, BoundedContinuousFunction.mkOfBound]
      · intro g c heig
        by_contra hne
        have hne' : ∃ x, g x ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hne (BoundedContinuousFunction.ext hall)
        let U : Set X := {x | g x ≠ 0}
        have hUopen : IsOpen U := isOpen_ne_fun g.continuous continuous_const
        refine hf U hUopen hne' ?_
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        have hfx : (fb x : ℂ) * g x = c * g x := by
          simpa [ofRealBCF, BoundedContinuousFunction.mkOfBound] using
            congrArg (fun k : BoundedContinuousFunction X ℂ => k x) heig
        have hfy : (fb y : ℂ) * g y = c * g y := by
          simpa [ofRealBCF, BoundedContinuousFunction.mkOfBound] using
            congrArg (fun k : BoundedContinuousFunction X ℂ => k y) heig
        have hfb_eq : (fb x : ℂ) = (fb y : ℂ) := by
          rw [mul_right_cancel₀ hx hfx, mul_right_cancel₀ hy hfy]
        exact Real.arctan_injective (Complex.ofReal_injective hfb_eq)
    · rintro ⟨f, hherm, hf⟩
      let fr : C(X, ℝ) := ⟨fun x => (f x).re, Complex.continuous_re.comp f.continuous⟩
      refine ⟨fr, fun U hU ⟨x₀, hx₀⟩ hsub => ?_⟩
      obtain ⟨g, hg1, hg0⟩ := exists_bump hU hx₀
      let gc : BoundedContinuousFunction X ℂ := ofRealBCF g
      have hreal : ∀ x, f x = ((f x).re : ℂ) := by
        intro x
        have hs : star (f x) = f x := hherm x
        rw [Complex.star_def] at hs
        have him : (f x).im = 0 := by
          have := congrArg Complex.im hs
          simp at this
          linarith
        exact Complex.ext rfl (by simp [him])
      have heig : f * gc = (f x₀) • gc := by
        ext x
        simp only [BoundedContinuousFunction.coe_mul, Pi.mul_apply, BoundedContinuousFunction.coe_smul,
          smul_eq_mul, gc, ofRealBCF, BoundedContinuousFunction.mkOfBound, BoundedContinuousFunction.coe_mk]
        by_cases hx : x ∈ U
        · have hfr : (f x).re = (f x₀).re := hsub ⟨x, hx, rfl⟩ ⟨x₀, hx₀, rfl⟩
          have hfx : f x = f x₀ := by rw [hreal x, hreal x₀, hfr]
          rw [hfx]
        · rw [hg0 x hx, Complex.ofReal_zero, mul_zero, mul_zero]
      have hzero := hf gc (f x₀) heig
      have h1 : (g x₀ : ℂ) = 0 := by
        simpa [gc, ofRealBCF, BoundedContinuousFunction.mkOfBound] using
          congrArg (fun k : BoundedContinuousFunction X ℂ => k x₀) hzero
      have h1' : g x₀ = 0 := Complex.ofReal_injective (by simpa using h1)
      linarith
