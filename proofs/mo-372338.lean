import OMAStatements.S_mo_372338

-- Problem: Can we recover $\pi_2(S^2)$ from this simplicial set?
-- Upstream: formal-conjectures statements/mo-372338.lean:0 (declaration OMA.S_mo_372338.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_372338

lemma normSq_one_sub (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1) : ‖a‖ ≤ 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg a, sq_nonneg ‖b‖]

lemma hopf_fiber (z w : S3) (h : hopf w = hopf z) :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧ w.val.1 = μ * z.val.1 ∧ w.val.2 = μ * z.val.2 := by
  obtain ⟨⟨a, b⟩, hz⟩ := z
  obtain ⟨⟨c, d⟩, hw⟩ := w
  simp only [hopf, Prod.mk.injEq] at h hz hw ⊢
  obtain ⟨h1, h2⟩ := h
  have hc : Complex.normSq c = Complex.normSq a := by linarith
  have hd : Complex.normSq d = Complex.normSq b := by linarith
  have h2' : c * star d = a * star b := by
    have := h2; linear_combination (1/2 : ℂ) * this
  by_cases ha : a = 0
  · subst ha
    have hc0 : c = 0 := by rw [← Complex.normSq_eq_zero, hc]; simp
    subst hc0
    have hb : Complex.normSq b = 1 := by simpa using hz
    have hb0 : b ≠ 0 := by intro hb0; rw [hb0] at hb; simp at hb
    refine ⟨d / b, ?_, by simp, by field_simp⟩
    rw [norm_div]
    have : ‖d‖ = ‖b‖ := by
      have := hd; rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at this
      nlinarith [norm_nonneg d, norm_nonneg b, sq_nonneg (‖d‖ - ‖b‖), sq_nonneg (‖d‖ + ‖b‖)]
    rw [this, div_self (norm_ne_zero_iff.mpr hb0)]
  · have hnc : ‖c‖ = ‖a‖ := by
      have := hc; rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at this
      nlinarith [norm_nonneg c, norm_nonneg a, sq_nonneg (‖c‖ - ‖a‖), sq_nonneg (‖c‖ + ‖a‖)]
    set μ := c / a with hμ
    have hμn : ‖μ‖ = 1 := by
      rw [hμ, norm_div, hnc, div_self (norm_ne_zero_iff.mpr ha)]
    have hca : c = μ * a := by rw [hμ]; field_simp
    refine ⟨μ, hμn, hca, ?_⟩
    have hμμ : star μ * μ = 1 := by
      show (starRingEnd ℂ) μ * μ = 1
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hμn]; simp
    have e1 : μ * star d = star b := by
      apply mul_left_cancel₀ ha
      rw [← h2', hca]; ring
    have e2 : star d = star μ * star b := by
      calc star d = (star μ * μ) * star d := by rw [hμμ, one_mul]
        _ = star μ * (μ * star d) := by ring
        _ = star μ * star b := by rw [e1]
    have : d = star (star μ * star b) := by rw [← e2, star_star]
    rw [this, star_mul, star_star, star_star, mul_comm]

noncomputable def ptS (θ φ ψ t : ℝ) : S3 :=
  ⟨(Complex.exp (t * Complex.I) * ((Real.cos θ : ℂ) * Complex.exp (φ * Complex.I)),
    Complex.exp (t * Complex.I) * ((Real.sin θ : ℂ) * Complex.exp (ψ * Complex.I))), by
    simp only [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq θ⟩

lemma star_exp (t : ℝ) : star (Complex.exp (t * Complex.I)) = Complex.exp (-(t * Complex.I)) := by
  have : star (Complex.exp (t * Complex.I)) = (starRingEnd ℂ) (Complex.exp (t * Complex.I)) := rfl
  rw [this, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal]

lemma hopf_ptS (θ φ ψ t : ℝ) : hopf (ptS θ φ ψ t) = hopf (ptS θ φ ψ 0) := by
  simp only [hopf, ptS, Prod.mk.injEq]
  constructor
  · simp only [Complex.normSq_eq_norm_sq, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · have : Complex.exp (t * Complex.I) * Complex.exp (-(t * Complex.I)) = 1 := by
      rw [← Complex.exp_add]; simp
    have h0 : Complex.exp (((0:ℝ):ℂ) * Complex.I) = 1 := by simp
    rw [h0, star_mul' (Complex.exp _), star_exp, one_mul, one_mul]
    linear_combination (2 * (Real.cos θ : ℂ) * Complex.exp (φ * Complex.I) *
      star ((Real.sin θ : ℂ) * Complex.exp (ψ * Complex.I))) * this

noncomputable def F (n : ℕ) (p : ℝ × ℝ × ℝ × (Fin (n + 1) → ℝ)) : Cech n :=
  ⟨fun i => ptS p.1 p.2.1 p.2.2.1 (p.2.2.2 i - p.2.2.2 0), by
    intro i
    dsimp only
    rw [hopf_ptS p.1 p.2.1 p.2.2.1 (p.2.2.2 i - p.2.2.2 0), hopf_ptS p.1 p.2.1 p.2.2.1 (p.2.2.2 0 - p.2.2.2 0)]⟩

lemma F_cont (n : ℕ) : Continuous (F n) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  apply Continuous.subtype_mk
  fun_prop

lemma F_surj (n : ℕ) : Function.Surjective (F n) := by
  intro w
  obtain ⟨z, hz⟩ := w
  have hfib : ∀ i, ∃ μ : ℂ, ‖μ‖ = 1 ∧ (z i).val.1 = μ * (z 0).val.1 ∧ (z i).val.2 = μ * (z 0).val.2 :=
    fun i => hopf_fiber (z 0) (z i) (hz i)
  choose μ hμ1 hμa hμb using hfib
  set a := (z 0).val.1
  set b := (z 0).val.2
  have hab : Complex.normSq a + Complex.normSq b = 1 := (z 0).property
  have hna : ‖a‖ ≤ 1 := normSq_one_sub a b hab
  have hcos : Real.cos (Real.arccos ‖a‖) = ‖a‖ :=
    Real.cos_arccos (by linarith [norm_nonneg a]) hna
  have hsin : Real.sin (Real.arccos ‖a‖) = ‖b‖ := by
    rw [Real.sin_arccos]
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hab
    rw [show 1 - ‖a‖ ^ 2 = ‖b‖ ^ 2 by linarith]
    exact Real.sqrt_sq (norm_nonneg b)
  refine ⟨(Real.arccos ‖a‖, a.arg, b.arg, fun i => (μ i).arg), ?_⟩
  apply Subtype.ext
  funext i
  apply Subtype.ext
  have hμ0 : μ 0 = 1 := by
    have h1 := hμa 0; have h2 := hμb 0
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by
        intro hb; rw [ha, hb] at hab; simp at hab
      have : (1 - μ 0) * b = 0 := by linear_combination h2
      rcases mul_eq_zero.mp this with h | h
      · linear_combination -h
      · exact absurd h hb
    · have : (1 - μ 0) * a = 0 := by linear_combination h1
      rcases mul_eq_zero.mp this with h | h
      · linear_combination -h
      · exact absurd h ha
  have harg0 : (μ 0).arg = 0 := by rw [hμ0]; simp
  have hexp : ∀ j, Complex.exp (((μ j).arg : ℂ) * Complex.I) = μ j := by
    intro j
    have := Complex.norm_mul_exp_arg_mul_I (μ j)
    rw [hμ1 j] at this; simpa using this
  simp only [F, ptS, harg0, sub_zero, hcos, hsin, Complex.norm_mul_exp_arg_mul_I]
  rw [hexp i]
  ext <;> simp [← hμa i, ← hμb i]

theorem solution_aux : ∀ n : ℕ, Nonempty (ZerothHomotopy (Cech n)) ∧ Subsingleton (ZerothHomotopy (Cech n)) := by
  intro n
  have : PathConnectedSpace (Cech n) := (F_surj n).pathConnectedSpace (F_cont n)
  refine ⟨⟨Quotient.mk _ (F n 0)⟩, ⟨fun x y => ?_⟩⟩
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact Quotient.sound (PathConnectedSpace.joined _ _)

end OMA.S_mo_372338

theorem OMA.solution : type_of% @OMA.S_mo_372338.main := OMA.S_mo_372338.solution_aux
