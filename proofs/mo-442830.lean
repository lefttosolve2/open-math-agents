import OMAStatements.S_mo_442830

/-!
Proof for mo-442830. One level (`d = 1`), `J = ℝ`, `H r = r` and
`U s = exp (-i s² / 2)`, which solves `U' = -i H U` with `U 0 = 1` and is unitary. The
composition law fails at `t₁ = t₂ = 1`: it would give `exp (-2i) = exp (-i)`, i.e. `exp (-i) = 1`.
-/

open Complex

namespace OMA.P_mo_442830

noncomputable def u (s : ℝ) : ℂ := Complex.exp (-(I * ((s : ℂ) ^ 2 / 2)))

noncomputable def U (s : ℝ) : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => u s

noncomputable def H (r : ℝ) : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ => (r : ℂ)

theorem u_star (s : ℝ) : star (u s) * u s = 1 := by
  unfold u
  rw [Complex.star_def, ← Complex.exp_conj]
  rw [← Complex.exp_add]
  have : (starRingEnd ℂ) (-(I * ((s : ℂ) ^ 2 / 2))) + -(I * ((s : ℂ) ^ 2 / 2)) = 0 := by
    simp only [map_neg, map_mul, Complex.conj_I, map_div₀, map_pow, Complex.conj_ofReal]
    rw [show (starRingEnd ℂ) 2 = 2 from map_ofNat _ 2]
    ring
  rw [this, Complex.exp_zero]

theorem u_star' (s : ℝ) : u s * star (u s) = 1 := by
  rw [mul_comm]; exact u_star s

theorem u_deriv (r : ℝ) : HasDerivAt u (-I * ((r : ℂ) * u r)) r := by
  have h : HasDerivAt (fun z : ℂ => Complex.exp (-(I * (z ^ 2 / 2))))
      (Complex.exp (-(I * ((r : ℂ) ^ 2 / 2))) * (-(I * (((2 : ℕ) : ℂ) * (r : ℂ) ^ (2 - 1) / 2))))
      (r : ℂ) :=
    (((hasDerivAt_pow 2 (r : ℂ)).div_const 2).const_mul I).neg.cexp
  have h2 := h.comp_ofReal
  refine h2.congr_deriv ?_
  unfold u
  push_cast
  ring

end OMA.P_mo_442830

open OMA.P_mo_442830 in
theorem OMA.solution : type_of% @OMA.S_mo_442830.main := by
  intro hall
  have hH : ∀ r : ℝ, (H r).IsHermitian := by
    intro r
    ext i j
    fin_cases i; fin_cases j
    simp [H, Matrix.conjTranspose_apply]
  have hU : ∀ t ∈ (Set.univ : Set ℝ), (U t).conjTranspose * U t = 1 ∧
      U t * (U t).conjTranspose = 1 := by
    intro t _
    constructor
    · ext i j
      fin_cases i; fin_cases j
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply]
      simpa [U] using u_star t
    · ext i j
      fin_cases i; fin_cases j
      simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply]
      simpa [U] using u_star' t
  have hU0 : U 0 = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [U, u]
  have hD : ∀ t ∈ (Set.univ : Set ℝ), ∀ r ∈ Set.uIcc (0 : ℝ) t, ∀ i j : Fin 1,
      HasDerivWithinAt (fun s : ℝ => U s i j) (-I * (H r * U r) i j) (Set.uIcc (0 : ℝ) t) r := by
    intro t _ r _ i j
    have : (-I * (H r * U r) i j) = -I * ((r : ℂ) * u r) := by
      simp [Matrix.mul_apply, H, U]
    rw [this]
    exact (u_deriv r).hasDerivWithinAt
  obtain ⟨-, hcomp⟩ := hall 1 Set.univ H U (Set.mem_univ 0) hH hU hU0 hD
  have h := hcomp 1 (Set.mem_univ _) 1 (Set.mem_univ _) (Set.mem_univ _)
  have e := congrFun (congrFun h 0) 0
  simp only [U, Matrix.mul_apply, Fin.sum_univ_one] at e
  unfold u at e
  rw [← Complex.exp_add] at e
  have e2 : Complex.exp (-I) = 1 := by
    have : -I = -(I * (((1 + 1 : ℝ) : ℂ) ^ 2 / 2)) -
        (-(I * (((1 : ℝ) : ℂ) ^ 2 / 2)) + -(I * (((1 : ℝ) : ℂ) ^ 2 / 2))) := by
      push_cast; ring
    rw [this, Complex.exp_sub, e, div_self (Complex.exp_ne_zero _)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 e2
  have him := congrArg Complex.im hn
  simp at him
  have hpi := Real.pi_gt_three
  rcases lt_trichotomy n 0 with h0 | h0 | h0
  · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
    nlinarith
  · subst h0; simp at him
  · have : (1 : ℝ) ≤ n := by exact_mod_cast h0
    nlinarith
