import OMAStatements.S_mo_459632
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp

-- Problem: x₁³ + x₂³ + x₃³ = s_3 - s_21 + s_111 is not a product of symmetric polynomials
-- (MathOverflow 459632)
-- Proof: degrees add, so one factor f has degree 1; by symmetry f = a + b (x₁ + x₂ + x₃) with
-- b ≠ 0. f vanishes at (-a/b, 0, 0), forcing a = 0, and then at (1, 1, -2), where the
-- product is -6.

namespace OMA.P459632

open MvPolynomial OMA.S_mo_459632

noncomputable def p3 : MvPolynomial (Fin 3) ℚ := X 0 ^ 3 + X 1 ^ 3 + X 2 ^ 3

theorem hA : s3 - s21 + s111 = p3 := by
  unfold s3 s21 s111 p3
  ring

theorem eval_p3 (v : Fin 3 → ℚ) : eval v p3 = v 0 ^ 3 + v 1 ^ 3 + v 2 ^ 3 := by
  simp [p3]

theorem p3_ne : p3 ≠ 0 := by
  intro h
  have := congrArg (eval ![1, 0, 0]) h
  rw [eval_p3] at this
  simp at this

theorem deg_p3 : p3.totalDegree = 3 := by
  have h : p3.IsHomogeneous 3 :=
    ((isHomogeneous_X_pow 0 3).add (isHomogeneous_X_pow 1 3)).add (isHomogeneous_X_pow 2 3)
  exact h.totalDegree p3_ne

theorem sum_support (d : Fin 3 →₀ ℕ) : ∑ i ∈ d.support, d i = d 0 + d 1 + d 2 := by
  rw [Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simpa using hi),
    Fin.sum_univ_three]

theorem single_eq (d : Fin 3 →₀ ℕ) (i : Fin 3) :
    d = Finsupp.single i 1 ↔ ∀ j, d j = if j = i then 1 else 0 := by
  constructor
  · rintro rfl j
    simp [Finsupp.single_apply, eq_comm]
  · intro h
    ext j
    rw [h j]
    simp [Finsupp.single_apply, eq_comm]

theorem coeff_swap (f : MvPolynomial (Fin 3) ℚ) (hf : f.IsSymmetric) (i : Fin 3) :
    coeff (Finsupp.single i 1) f = coeff (Finsupp.single 0 1) f := by
  have h := coeff_rename_mapDomain (Equiv.swap 0 i) (Equiv.swap 0 i).injective f
    (Finsupp.single 0 1)
  rw [Finsupp.mapDomain_single, Equiv.swap_apply_left, hf (Equiv.swap 0 i)] at h
  exact h

theorem lin (f : MvPolynomial (Fin 3) ℚ) (hf : f.IsSymmetric) (hd : f.totalDegree = 1) :
    f = C (coeff 0 f) + C (coeff (Finsupp.single 0 1) f) * (X 0 + X 1 + X 2) := by
  ext m
  simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X]
  by_cases h0 : m = 0
  · subst h0
    simp
  rw [if_neg (Ne.symm h0), zero_add]
  have e1 := coeff_swap f hf 1
  have e2 := coeff_swap f hf 2
  by_cases hm0 : Finsupp.single 0 1 = m
  · subst hm0
    simp [Finsupp.single_eq_single_iff]
  by_cases hm1 : Finsupp.single 1 1 = m
  · subst hm1
    simp [Finsupp.single_eq_single_iff, e1]
  by_cases hm2 : Finsupp.single 2 1 = m
  · subst hm2
    simp [Finsupp.single_eq_single_iff, e2]
  rw [if_neg hm0, if_neg hm1, if_neg hm2]
  simp only [add_zero, mul_zero]
  apply coeff_eq_zero_of_totalDegree_lt
  rw [hd, sum_support]
  have n0 : ¬ ∀ j, m j = if j = 0 then 1 else 0 := fun h => hm0 ((single_eq m 0).2 h).symm
  have n1 : ¬ ∀ j, m j = if j = 1 then 1 else 0 := fun h => hm1 ((single_eq m 1).2 h).symm
  have n2 : ¬ ∀ j, m j = if j = 2 then 1 else 0 := fun h => hm2 ((single_eq m 2).2 h).symm
  have nz : ¬ ∀ j, m j = 0 := fun h => h0 (Finsupp.ext h)
  simp only [Fin.forall_fin_succ, IsEmpty.forall_iff] at n0 n1 n2 nz
  simp at n0 n1 n2 nz
  omega

theorem no_lin (f g : MvPolynomial (Fin 3) ℚ) (hf : f.IsSymmetric) (hd : f.totalDegree = 1) :
    f * g ≠ p3 := by
  intro h
  have hfe := lin f hf hd
  set a := coeff 0 f
  set b := coeff (Finsupp.single 0 1) f
  have hb : b ≠ 0 := by
    intro hb0
    rw [hb0, map_zero, zero_mul, add_zero] at hfe
    rw [hfe, totalDegree_C] at hd
    exact zero_ne_one hd
  have ev : ∀ v : Fin 3 → ℚ, eval v f = a + b * (v 0 + v 1 + v 2) := by
    intro v
    conv_lhs => rw [hfe]
    simp
  have h1 := congrArg (eval ![-a / b, 0, 0]) h
  rw [eval_mul, ev, eval_p3] at h1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, add_zero] at h1
  have hz : a + b * (-a / b) = 0 := by field_simp; ring
  rw [hz, zero_mul] at h1
  have ha : a = 0 := by
    have : (-a / b) ^ 3 = 0 := by linarith [h1]
    have := pow_eq_zero_iff (n := 3) (by norm_num) |>.1 this
    field_simp at this
    linarith
  have h2 := congrArg (eval ![1, 1, -2]) h
  rw [eval_mul, ev, eval_p3, ha] at h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at h2
  norm_num at h2

end OMA.P459632

open MvPolynomial OMA.S_mo_459632 OMA.P459632 in
theorem OMA.solution : type_of% @OMA.S_mo_459632.main := by
  intro f g hf hg h
  rw [hA] at h
  have hf0 : f ≠ 0 := by rintro rfl; rw [zero_mul] at h; exact p3_ne h.symm
  have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at h; exact p3_ne h.symm
  have hdeg := totalDegree_mul_of_isDomain hf0 hg0
  rw [h, deg_p3] at hdeg
  by_contra hne
  push Not at hne
  rcases (show f.totalDegree = 1 ∨ g.totalDegree = 1 by omega) with h1 | h1
  · exact no_lin f g hf h1 h
  · exact no_lin g f hg h1 (by rw [mul_comm]; exact h)
