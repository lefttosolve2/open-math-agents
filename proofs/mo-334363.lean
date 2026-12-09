import OMAStatements.S_mo_334363

open OMA.S_mo_334363

lemma l_hq (x : ℝ) : HasDerivAt (fun η : ℝ => 1 + η ^ 2) (2 * x) x := by
  have h := (hasDerivAt_pow 2 x).const_add 1
  simpa using h

lemma l_hp (x : ℝ) : HasDerivAt (fun η : ℝ => (1 + η ^ 2) ^ 2) (4 * x * (1 + x ^ 2)) x := by
  have h := (l_hq x).pow 2
  refine h.congr_deriv ?_
  norm_num
  ring

lemma l_hd1 (x : ℝ) :
    HasDerivAt (fun η : ℝ => 2 / Real.pi * (Real.arctan η + η / (1 + η ^ 2)))
      (4 / Real.pi * ((1 + x ^ 2) ^ 2)⁻¹) x := by
  have hne : (1 + x ^ 2) ≠ 0 := by positivity
  have h1 := Real.hasDerivAt_arctan x
  have h2 : HasDerivAt (fun η : ℝ => η / (1 + η ^ 2))
      ((1 * (1 + x ^ 2) - x * (2 * x)) / (1 + x ^ 2) ^ 2) x :=
    (hasDerivAt_id x).div (l_hq x) hne
  have h3 := (h1.add h2).const_mul (2 / Real.pi)
  refine h3.congr_deriv ?_
  field_simp
  ring

lemma l_hd2 (x : ℝ) :
    HasDerivAt (fun η : ℝ => 4 / Real.pi * ((1 + η ^ 2) ^ 2)⁻¹)
      (-(16 * x) / (Real.pi * (1 + x ^ 2) ^ 3)) x := by
  have hne : (1 + x ^ 2) ≠ 0 := by positivity
  have h4 := ((l_hp x).inv (pow_ne_zero 2 hne)).const_mul (4 / Real.pi)
  refine h4.congr_deriv ?_
  field_simp
  ring

lemma l_g1 (η : ℝ) :
    iteratedDeriv 2 (fun η : ℝ => 2 / Real.pi * (Real.arctan η + η / (1 + η ^ 2))) η
      = -(16 * η) / (Real.pi * (1 + η ^ 2) ^ 3) := by
  have e1 : deriv (fun η : ℝ => 2 / Real.pi * (Real.arctan η + η / (1 + η ^ 2)))
      = fun η => 4 / Real.pi * ((1 + η ^ 2) ^ 2)⁻¹ := by
    funext x; exact (l_hd1 x).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, e1]
  exact (l_hd2 η).deriv

lemma l_cd : ContDiff ℝ 4 (fun η : ℝ => 2 / Real.pi * (Real.arctan η + η / (1 + η ^ 2))) := by
  apply contDiff_const.mul
  apply Real.contDiff_arctan.add
  apply contDiff_id.div (by fun_prop)
  intro x; positivity

lemma l_dw (f : ℝ → ℝ) (hg : Differentiable ℝ (iteratedDeriv 2 f)) (x : ℝ) :
    HasDerivAt (fun η : ℝ => (1 + η ^ 2) ^ 2 * iteratedDeriv 2 f η)
      (4 * x * (1 + x ^ 2) * iteratedDeriv 2 f x
        + (1 + x ^ 2) ^ 2 * iteratedDeriv 3 f x) x := by
  have e3 : iteratedDeriv 3 f = deriv (iteratedDeriv 2 f) := iteratedDeriv_succ
  rw [e3]
  exact (l_hp x).mul (hg x).hasDerivAt

lemma l_hq4 (x : ℝ) : HasDerivAt (fun η : ℝ => 4 * η * (1 + η ^ 2)) (4 * (1 + 3 * x ^ 2)) x := by
  have h := ((hasDerivAt_id x).const_mul 4).mul (l_hq x)
  refine h.congr_deriv ?_
  simp
  ring

lemma l_w (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f) (η : ℝ) :
    L f η = deriv (deriv (fun η => (1 + η ^ 2) ^ 2 * iteratedDeriv 2 f η)) η := by
  have hg : Differentiable ℝ (iteratedDeriv 2 f) :=
    hf.differentiable_iteratedDeriv 2 (by norm_num)
  have hg3 : Differentiable ℝ (iteratedDeriv 3 f) :=
    hf.differentiable_iteratedDeriv 3 (by norm_num)
  have e4 : iteratedDeriv 4 f = deriv (iteratedDeriv 3 f) := iteratedDeriv_succ
  have hw1 : deriv (fun η => (1 + η ^ 2) ^ 2 * iteratedDeriv 2 f η)
      = fun x => 4 * x * (1 + x ^ 2) * iteratedDeriv 2 f x
          + (1 + x ^ 2) ^ 2 * iteratedDeriv 3 f x := by
    funext x
    exact (l_dw f hg x).deriv
  rw [hw1]
  have e3 : iteratedDeriv 3 f = deriv (iteratedDeriv 2 f) := iteratedDeriv_succ
  have hA : HasDerivAt (fun x : ℝ => 4 * x * (1 + x ^ 2) * iteratedDeriv 2 f x
          + (1 + x ^ 2) ^ 2 * iteratedDeriv 3 f x)
      (4 * (1 + 3 * η ^ 2) * iteratedDeriv 2 f η
        + 4 * η * (1 + η ^ 2) * deriv (iteratedDeriv 2 f) η
        + (4 * η * (1 + η ^ 2) * iteratedDeriv 3 f η
          + (1 + η ^ 2) ^ 2 * deriv (iteratedDeriv 3 f) η)) η :=
    ((l_hq4 η).mul (hg η).hasDerivAt).add ((l_hp η).mul (hg3 η).hasDerivAt)
  rw [hA.deriv]
  unfold L
  rw [← e3, ← e4]
  ring

lemma l_key (f : ℝ → ℝ) (hf : ContDiff ℝ 4 f) :
    (∀ η, L f η = 0) ↔
      ∃ A B : ℝ, ∀ η, iteratedDeriv 2 f η = (A * η + B) / (1 + η ^ 2) ^ 2 := by
  have hg : Differentiable ℝ (iteratedDeriv 2 f) :=
    hf.differentiable_iteratedDeriv 2 (by norm_num)
  have hg3 : Differentiable ℝ (iteratedDeriv 3 f) :=
    hf.differentiable_iteratedDeriv 3 (by norm_num)
  set w : ℝ → ℝ := fun η => (1 + η ^ 2) ^ 2 * iteratedDeriv 2 f η with hw
  have hwd : Differentiable ℝ w := fun x => (l_dw f hg x).differentiableAt
  have hw1 : deriv w = fun x => 4 * x * (1 + x ^ 2) * iteratedDeriv 2 f x
          + (1 + x ^ 2) ^ 2 * iteratedDeriv 3 f x := by
    funext x
    exact (l_dw f hg x).deriv
  have hw1d : Differentiable ℝ (deriv w) := by
    rw [hw1]
    apply Differentiable.add
    · exact Differentiable.mul (by fun_prop) hg
    · exact Differentiable.mul (by fun_prop) hg3
  have hL : ∀ η, L f η = deriv (deriv w) η := fun η => l_w f hf η
  constructor
  · intro h
    have h0 : ∀ x, deriv (deriv w) x = 0 := fun x => by rw [← hL]; exact h x
    set A := deriv w 0 with hA
    have hc : ∀ x, deriv w x = A := fun x => is_const_of_deriv_eq_zero hw1d h0 x 0
    set B := w 0 with hB
    have hlin : ∀ x, w x = A * x + B := by
      have hdiff : Differentiable ℝ (fun x => w x - A * x) := by
        exact hwd.sub (by fun_prop)
      have hd0 : ∀ x, deriv (fun x => w x - A * x) x = 0 := by
        intro x
        have : HasDerivAt (fun x => w x - A * x) (deriv w x - A) x :=
          ((hwd x).hasDerivAt.sub ((hasDerivAt_id x).const_mul A)).congr_deriv (by simp)
        rw [this.deriv, hc x]
        simp
      intro x
      have := is_const_of_deriv_eq_zero hdiff hd0 x 0
      simp [hB] at this ⊢
      linarith
    refine ⟨A, B, fun η => ?_⟩
    have hne : (1 + η ^ 2) ^ 2 ≠ 0 := by positivity
    rw [eq_div_iff hne]
    have := hlin η
    simp only [hw] at this
    linarith
  · rintro ⟨A, B, h⟩
    have hlin : w = fun x => A * x + B := by
      funext x
      simp only [hw]
      rw [h x]
      have hne : (1 + x ^ 2) ^ 2 ≠ 0 := by positivity
      field_simp
    intro η
    rw [hL, hlin]
    have : deriv (fun x : ℝ => A * x + B) = fun _ => A := by
      funext x
      simp
    rw [this]
    simp

theorem OMA.solution : type_of% @OMA.S_mo_334363.main := by
  refine ⟨fun f hf => l_key f hf, ?_⟩
  intro hall
  obtain ⟨A, B, h⟩ := (l_key _ l_cd).1 hall
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  rw [l_g1] at h0 h1 h2
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  norm_num at h0 h1 h2
  field_simp at h1 h2
  nlinarith [Real.pi_pos]
