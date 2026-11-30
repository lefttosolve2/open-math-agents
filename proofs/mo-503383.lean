import OMAStatements.S_mo_503383

open NormedSpace

theorem OMA.solution : type_of% @OMA.S_mo_503383.main := by
  intro A _ _ _ X Y
  let e (P : A) (t : ℝ) := exp (t • P)
  let F₁ (t : ℝ) := e X t
  let F₂ (t : ℝ) := e Y t
  let F₃ (t : ℝ) := e (-X) t
  let F₄ (t : ℝ) := e (-Y) t
  let g (t : ℝ) :=
    ((F₁ t * X * F₂ t + F₁ t * (F₂ t * Y)) * F₃ t +
      F₁ t * F₂ t * (F₃ t * -X)) * F₄ t +
      F₁ t * F₂ t * F₃ t * (F₄ t * -Y)
  have hd (P : A) (t : ℝ) : HasDerivAt (e P) (e P t * P) t :=
    hasDerivAt_exp_smul_const P t
  have he : deriv (fun t => F₁ t * F₂ t * F₃ t * F₄ t) = g := by
    funext t
    exact ((((hd X t).mul (hd Y t)).mul (hd (-X) t)).mul (hd (-Y) t)).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  simp only [neg_smul, ← smul_neg]
  change deriv (deriv (fun t => F₁ t * F₂ t * F₃ t * F₄ t)) 0 = _
  rw [he]
  have h (P : A) : HasDerivAt (e P) P 0 := by simpa [e] using hd P 0
  have h1 : HasDerivAt F₁ X 0 := h X
  have h2 : HasDerivAt F₂ Y 0 := h Y
  have h3 : HasDerivAt F₃ (-X) 0 := h (-X)
  have h4 : HasDerivAt F₄ (-Y) 0 := h (-Y)
  have hg := ((((h1.mul_const X).mul h2 |>.add (h1.mul (h2.mul_const Y))).mul h3).add
    ((h1.mul h2).mul (h3.mul_const (-X))) |>.mul h4).add
    (((h1.mul h2).mul h3).mul (h4.mul_const (-Y)))
  change deriv g 0 = _
  refine hg.deriv.trans ?_
  simp only [Pi.mul_apply, Pi.add_apply, F₁, F₂, F₃, F₄, e, zero_smul, exp_zero, one_mul, mul_one, two_smul]
  noncomm_ring
