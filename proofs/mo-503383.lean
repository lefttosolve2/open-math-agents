import OMAStatements.S_mo_503383
import Mathlib

/-!
Write `E Z t = exp (t • Z)`, so that the function is `E X t * E Y t * E (-X) t * E (-Y) t` and
each factor has derivative `Z * E Z t`. The product rule gives the first derivative at every
point as an explicit expression in the four factors; differentiating that expression once more
at `0`, where every factor equals `1`, leaves a noncommutative polynomial in `X` and `Y` which
simplifies to `2 (X Y - Y X)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_503383.main := by
  intro A _ _ _ X Y
  obtain ⟨E, hEdef⟩ : ∃ E : A → ℝ → A, ∀ Z u, E Z u = NormedSpace.exp (u • Z) :=
    ⟨fun Z u => NormedSpace.exp (u • Z), fun _ _ => rfl⟩
  have hE : ∀ (Z : A) (t : ℝ), HasDerivAt (E Z) (Z * E Z t) t := by
    intro Z t
    have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) Z t
    have e : E Z = fun u : ℝ => NormedSpace.exp (u • Z) := funext fun u => hEdef Z u
    rw [e]
    exact h
  have hE0 : ∀ Z : A, E Z 0 = 1 := by
    intro Z
    rw [hEdef, zero_smul, NormedSpace.exp_zero]
  have hg : (fun t : ℝ => NormedSpace.exp (t • X) * NormedSpace.exp (t • Y)
        * NormedSpace.exp ((-t) • X) * NormedSpace.exp ((-t) • Y))
      = fun t : ℝ => E X t * E Y t * E (-X) t * E (-Y) t := by
    funext t
    rw [hEdef, hEdef, hEdef, hEdef, smul_neg, smul_neg, neg_smul, neg_smul]
  have h1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => E X t * E Y t * E (-X) t * E (-Y) t)
      (((X * E X t * E Y t + E X t * (Y * E Y t)) * E (-X) t
          + E X t * E Y t * (-X * E (-X) t)) * E (-Y) t
        + E X t * E Y t * E (-X) t * (-Y * E (-Y) t)) t :=
    fun t => (((hE X t).mul (hE Y t)).mul (hE (-X) t)).mul (hE (-Y) t)
  have hd1 : deriv (fun t : ℝ => E X t * E Y t * E (-X) t * E (-Y) t)
      = fun t : ℝ => ((X * E X t * E Y t + E X t * (Y * E Y t)) * E (-X) t
          + E X t * E Y t * (-X * E (-X) t)) * E (-Y) t
        + E X t * E Y t * E (-X) t * (-Y * E (-Y) t) :=
    funext fun t => (h1 t).deriv
  have h2 := ((((((hE X 0).const_mul X).mul (hE Y 0)).add
      ((hE X 0).mul ((hE Y 0).const_mul Y))).mul (hE (-X) 0)).add
      (((hE X 0).mul (hE Y 0)).mul ((hE (-X) 0).const_mul (-X)))).mul (hE (-Y) 0)
  have h3 := (((hE X 0).mul (hE Y 0)).mul (hE (-X) 0)).mul ((hE (-Y) 0).const_mul (-Y))
  have h4 := h2.add h3
  have h5 : HasDerivAt (fun t : ℝ => ((X * E X t * E Y t + E X t * (Y * E Y t)) * E (-X) t
          + E X t * E Y t * (-X * E (-X) t)) * E (-Y) t
        + E X t * E Y t * E (-X) t * (-Y * E (-Y) t)) _ 0 := h4
  rw [hg, show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1, h5.deriv]
  simp only [Pi.add_apply, Pi.mul_apply, hE0, mul_one, one_mul]
  rw [two_smul]
  noncomm_ring
