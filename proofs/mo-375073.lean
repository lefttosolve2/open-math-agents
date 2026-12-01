import OMAStatements.S_mo_375073

/-!
Proof. Write `T = α'`, `u = T 0`, `κ` for the signed curvature and `I = (-a, a)`. From
`|T| = 1`, `conj T · T' ` is purely imaginary, so `T' = i κ T`. Let `β(s) = α₀ - u² conj(α(-s) - α₀)`
(the reflected curve run backwards) and `R = β' = u² conj(T(-s))`. Since `κ` is even,
`R' = i κ R`, so `(T · conj R)' = 0` and `T · conj R ≡ T(0) conj R(0) = 1`; as `|R| = 1` this gives
`T = R`. Hence `α - β` has derivative `0` on `I` and vanishes at `0`, so `α = β` on `I`, i.e. the
reflection maps `α(t)` to `α(-t)`, and the trace is mapped onto itself.
-/

open OMA.S_mo_375073

lemma pf5_const (a : ℝ) (ha : 0 < a) (f : ℝ → ℂ)
    (h : ∀ s ∈ Set.Ioo (-a) a, HasDerivAt f 0 s) : ∀ s ∈ Set.Ioo (-a) a, f s = f 0 := by
  intro s hs
  have h0 : (0 : ℝ) ∈ Set.Ioo (-a) a := ⟨by linarith, ha⟩
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun x hx => (h x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (h x hx).deriv) hs h0

theorem OMA.solution : type_of% @OMA.S_mo_375073.main := by
  intro a ha α hdiff hunit hκ
  set I := Set.Ioo (-a) a with hI
  have hneg : ∀ s ∈ I, -s ∈ I := fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h0 : (0 : ℝ) ∈ I := ⟨by linarith, ha⟩
  set T := deriv α with hT
  set T' := deriv (deriv α) with hT'
  have hαd : ∀ s ∈ I, HasDerivAt α (T s) s := fun s hs => (hdiff s hs).1.hasDerivAt
  have hTd : ∀ s ∈ I, HasDerivAt T (T' s) s := fun s hs => (hdiff s hs).2.hasDerivAt
  set κ := signedCurvature α with hκdef
  -- |T| = 1
  have hN : ∀ s ∈ I, star (T s) * T s = 1 := by
    intro s hs
    have h1 := hunit s hs
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
    simp
  -- T' = T * (i κ)
  have hT'eq : ∀ s ∈ I, T' s = T s * (Complex.I * (κ s : ℂ)) := by
    intro s hs
    have hd : HasDerivAt (fun t => star (T t) * T t) (star (T' s) * T s + star (T s) * T' s) s :=
      ((hTd s hs).star).mul (hTd s hs)
    have hd0 : HasDerivAt (fun t => star (T t) * T t) 0 s := by
      apply (hasDerivAt_const s (1 : ℂ)).congr_of_eventuallyEq
      filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
      exact hN t ht
    have hsum := hd.unique hd0
    set w := star (T s) * T' s with hw
    have hsw : star w = star (T' s) * T s := by
      rw [hw, star_mul, star_star]
    have hre : w.re = 0 := by
      have : w + star w = 0 := by rw [hsw, ← hsum]; ring
      have := congrArg Complex.re this
      rw [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at this
      linarith
    have hwI : w = Complex.I * (κ s : ℂ) := by
      have hk : κ s = w.im := rfl
      apply Complex.ext
      · simp [hre]
      · simp [hk]
    calc T' s = (T s * star (T s)) * T' s := by
          rw [mul_comm (T s), hN s hs, one_mul]
      _ = T s * w := by rw [hw]; ring
      _ = _ := by rw [hwI]
  set u := T 0 with hu
  have huu : star u * u = 1 := hN 0 h0
  let R : ℝ → ℂ := fun s => u ^ 2 * star (T (-s))
  let β : ℝ → ℂ := fun s => α 0 - u ^ 2 * star (α (-s) - α 0)
  have hβd : ∀ s ∈ I, HasDerivAt β (R s) s := by
    intro s hs
    have h1 : HasDerivAt (fun t => α (-t)) ((-1 : ℝ) • T (-s)) s :=
      (hαd (-s) (hneg s hs)).scomp s (hasDerivAt_neg s)
    have h2 := ((h1.sub_const (α 0)).star.const_mul (u ^ 2)).const_sub (α 0)
    refine h2.congr_deriv ?_
    simp only [R, star_sub, star_smul, star_trivial, neg_smul, one_smul, star_neg]
    ring
  have hRd : ∀ s ∈ I, HasDerivAt R (Complex.I * (κ s : ℂ) * R s) s := by
    intro s hs
    have h1 : HasDerivAt (fun t => T (-t)) ((-1 : ℝ) • T' (-s)) s :=
      (hTd (-s) (hneg s hs)).scomp s (hasDerivAt_neg s)
    have h2 := h1.star.const_mul (u ^ 2)
    refine h2.congr_deriv ?_
    rw [hT'eq (-s) (hneg s hs), hκ s hs]
    simp only [R, star_smul, star_trivial, neg_smul, one_smul, star_neg, star_mul,
      Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  -- T * conj R is constant
  have hH : ∀ s ∈ I, T s * star (R s) = 1 := by
    have hc := pf5_const a ha (fun s => T s * star (R s)) (by
      intro s hs
      have := (hTd s hs).mul (hRd s hs).star
      refine this.congr_deriv ?_
      rw [hT'eq s hs]
      simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      ring)
    intro s hs
    rw [hc s hs]
    simp only [R, neg_zero, ← hu]
    rw [star_mul, star_star, star_pow]
    linear_combination (star u * u + 1) * huu
  have hRR : ∀ s ∈ I, star (R s) * R s = 1 := by
    intro s hs
    have h1 := hN (-s) (hneg s hs)
    simp only [R, star_mul, star_star, star_pow]
    linear_combination (star u ^ 2 * u ^ 2) * (by rw [mul_comm]; exact h1 :
      T (-s) * star (T (-s)) = 1) + (star u * u + 1) * huu
  have hTR : ∀ s ∈ I, T s = R s := by
    intro s hs
    calc T s = T s * (star (R s) * R s) := by rw [hRR s hs, mul_one]
      _ = (T s * star (R s)) * R s := by ring
      _ = R s := by rw [hH s hs, one_mul]
  have hαβ : ∀ s ∈ I, α s = β s := by
    have hc := pf5_const a ha (fun s => α s - β s) (by
      intro s hs
      have := (hαd s hs).sub (hβd s hs)
      rwa [hTR s hs, sub_self] at this)
    intro s hs
    have := hc s hs
    simp only [β, neg_zero, sub_self, star_zero, mul_zero, sub_zero] at this
    exact sub_eq_zero.1 this
  have href : ∀ t ∈ I, normalReflection α (α t) = α (-t) := by
    intro t ht
    rw [hαβ (-t) (hneg t ht)]
    simp only [β, neg_neg, normalReflection]
    rfl
  ext z
  simp only [Set.mem_image]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨-t, hneg t ht, (href t ht).symm⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨α (-t), ⟨-t, hneg t ht, rfl⟩, ?_⟩
    rw [href (-t) (hneg t ht), neg_neg]
