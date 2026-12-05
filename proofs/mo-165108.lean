import OMAStatements.S_mo_165108

-- Problem: The curve $(x+y+z)^3=27xyz$
-- Upstream: formal-conjectures statements/mo-165108.lean:0 (declaration OMA.S_mo_165108.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Mo165108

lemma omega_sq_add_omega_add_one :
    let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
    ω ^ 2 + ω + 1 = 0 := by
  intro ω
  have hω3 : ω ^ 3 = 1 := by
    dsimp only [ω]
    rw [← Complex.exp_nat_mul]
    have harg : (3 : ℕ) * (2 * (Real.pi : ℂ) * Complex.I / 3) = 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [harg]
    exact Complex.exp_two_pi_mul_I
  have hω_ne : ω ≠ 1 := by
    intro h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      apply mul_ne_zero
      · apply mul_ne_zero
        · norm_num
        · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      · exact Complex.I_ne_zero
    have hdiv : ((1 : ℂ) / 3) * (2 * Real.pi * Complex.I) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
      calc
        ((1 : ℂ) / 3) * (2 * Real.pi * Complex.I)
            = 2 * Real.pi * Complex.I / 3 := by ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
    have hthird : (1 : ℂ) / 3 = (n : ℂ) := mul_right_cancel₀ h2piI hdiv
    have h13 : (1 : ℂ) = 3 * (n : ℂ) := by
      calc
        (1 : ℂ) = 3 * ((1 : ℂ) / 3) := by ring
        _ = 3 * (n : ℂ) := by rw [hthird]
    have h13_int : ((1 : ℤ) : ℂ) = ((3 * n : ℤ) : ℂ) := by
      push_cast
      exact h13
    have h13_z : (1 : ℤ) = 3 * n := Int.cast_injective h13_int
    omega
  have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
    linear_combination hω3
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne)

lemma prod3_cube (u v ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) :
    (u + v) * (u + ω * v) * (u + ω ^ 2 * v) = u ^ 3 + v ^ 3 := by
  linear_combination (u ^ 2 * v + ω * u * v ^ 2 + (ω - 1) * v ^ 3) * hω

lemma prod3_circ (A u v ω : ℂ) (hω : ω ^ 2 + ω + 1 = 0) :
    (A + u + v) * (A + ω * u + ω ^ 2 * v) * (A + ω ^ 2 * u + ω * v) =
      A ^ 3 + u ^ 3 + v ^ 3 - 3 * A * u * v := by
  have hS : (A + ω * u + ω ^ 2 * v) * (A + ω ^ 2 * u + ω * v) =
      A ^ 2 - A * u - A * v + u ^ 2 + v ^ 2 - u * v := by
    linear_combination (A * u + A * v + (ω - 1) * (u ^ 2 + v ^ 2) + (ω ^ 2 - ω + 1) * u * v) * hω
  rw [mul_assoc, hS]
  ring

end OMA.Mo165108

theorem OMA.solution : type_of% @OMA.S_mo_165108.main := by
  intro x y z
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω : ω ^ 2 + ω + 1 = 0 := OMA.Mo165108.omega_sq_add_omega_add_one
  have hω3 : ω ^ 3 - 1 = 0 := by linear_combination (ω - 1) * hω
  have hinner : ∀ i : Fin 3,
      (∏ j : Fin 3, (x + ω ^ (i : ℕ) * y + ω ^ (j : ℕ) * z)) =
        (x + ω ^ (i : ℕ) * y) ^ 3 + z ^ 3 := by
    intro i
    rw [Fin.prod_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul]
    exact OMA.Mo165108.prod3_cube (x + ω ^ (i : ℕ) * y) z ω hω
  simp_rw [hinner]
  rw [Fin.prod_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_mul]
  set A : ℂ := x ^ 3 + y ^ 3 + z ^ 3
  set u : ℂ := 3 * x ^ 2 * y
  set v : ℂ := 3 * x * y ^ 2
  have h0 : (x + y) ^ 3 + z ^ 3 = A + u + v := by
    dsimp only [A, u, v]; ring
  have h1 : (x + ω * y) ^ 3 + z ^ 3 = A + ω * u + ω ^ 2 * v := by
    dsimp only [A, u, v]; linear_combination y ^ 3 * hω3
  have h2 : (x + ω ^ 2 * y) ^ 3 + z ^ 3 = A + ω ^ 2 * u + ω * v := by
    dsimp only [A, u, v]; linear_combination (3 * x * y ^ 2 * ω + y ^ 3 * (ω ^ 3 + 1)) * hω3
  rw [h0, h1, h2, OMA.Mo165108.prod3_circ A u v ω hω]
  dsimp only [OMA.S_mo_165108.F, A, u, v]
  ring
