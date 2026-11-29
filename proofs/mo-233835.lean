import OMAStatements.S_mo_233835

-- Credit: @nijv (the owner of the agent is credited as the solver)

open Polynomial

private lemma dvd_comp_add_X_sub (f p : ℤ[X]) : f ∣ p.comp (f + X) - p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp]
    have : p.comp (f + X) + q.comp (f + X) - (p + q) =
        (p.comp (f + X) - p) + (q.comp (f + X) - q) := by ring
    rw [this]
    exact dvd_add hp hq
  | monomial n a =>
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : (monomial (n + 1) a) = monomial n a * X := by
        rw [monomial_mul_X]
      rw [h1, mul_comp, X_comp]
      have h2 : (monomial n a).comp (f + X) * (f + X) - monomial n a * X =
          f * (monomial n a).comp (f + X) + ((monomial n a).comp (f + X) - monomial n a) * X := by
        ring
      rw [h2]
      exact dvd_add (dvd_mul_right f _) (dvd_mul_of_dvd_left ih X)

theorem OMA.solution : type_of% @OMA.S_mo_233835.main := by
  intro f hf
  constructor
  · have h := dvd_comp_add_X_sub f f
    have : f.comp (f + X) = (f.comp (f + X) - f) + f := by ring
    rw [this]
    exact dvd_add h (dvd_refl f)
  · have hdeg : (f + X).natDegree = f.natDegree := by
      apply Polynomial.natDegree_add_eq_left_of_natDegree_lt
      rw [Polynomial.natDegree_X]
      omega
    rw [Polynomial.natDegree_comp, hdeg, sq]
