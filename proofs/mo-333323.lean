import OMAStatements.S_mo_333323
import Mathlib

open MvPolynomial
open OMA.S_mo_333323 hiding R

namespace OMA.X_mo_333323

abbrev Exp := Fin 2 →₀ ℕ

noncomputable def exps (a b : ℕ) : Exp := Finsupp.single 0 a + Finsupp.single 1 b

def deg (u : Exp) : ℕ := u 0 + u 1

def Bad (u : Exp) : Prop := (0 < deg u ∧ deg u < 4) ∨ u = exps 2 2

lemma exps_apply (a b : ℕ) : exps a b 0 = a ∧ exps a b 1 = b := by
  simp [exps, Finsupp.single_apply]

lemma deg_add (a b : Exp) : deg (a+b) = deg a + deg b := by simp [deg]; omega

lemma bad_pos {u : Exp} (h : Bad u) : 0 < deg u := by
  rcases h with h|rfl
  · exact h.1
  · simp [deg, (exps_apply 2 2).1, (exps_apply 2 2).2]

lemma bad_le {u : Exp} (h : Bad u) : deg u ≤ 4 := by
  rcases h with h|rfl
  · exact h.2.le
  · simp [deg, (exps_apply 2 2).1, (exps_apply 2 2).2]

theorem coeff_bad (f : MvPolynomial (Fin 2) ℂ) (hf : f ∈ OMA.S_mo_333323.R) (u : Exp) (hu : Bad u) :
    coeff u f = 0 := by
  classical
  unfold OMA.S_mo_333323.R at hf
  revert u
  refine Algebra.adjoin_induction (p := fun f _ => ∀ u, Bad u → coeff u f = 0) ?_ ?_ ?_ ?_ hf
  · have hgen (a b : ℕ) (h : a+b = 4) (ha : a ≠ 2) (u : Exp) (hu : Bad u) :
        coeff u (X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) ℂ) = 0 := by
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, coeff_monomial]
      have he : exps a b ≠ u := by
        intro e
        rw [← e] at hu
        have hd : deg (exps a b) = 4 := by simp [deg, (exps_apply a b).1, (exps_apply a b).2, h]
        rcases hu with h₁ | h₂
        · omega
        · apply ha
          simpa [(exps_apply a b).1, (exps_apply 2 2).1] using congrArg (fun d : Exp => d 0) h₂
      exact if_neg he
    intro x hx u hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · simpa using hgen 4 0 (by decide) (by decide) u hu
    · simpa using hgen 3 1 (by decide) (by decide) u hu
    · simpa using hgen 1 3 (by decide) (by decide) u hu
    · simpa using hgen 0 4 (by decide) (by decide) u hu
  · intro a u hu
    apply coeff_C_of_ne_zero _ a
    rintro rfl
    simpa [deg] using bad_pos hu
  · intro a b _ _ ha hb u hu
    simp [ha u hu, hb u hu]
  · intro a b _ _ ha hb u hu
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases hz : p.1 = 0
    · have h2 : p.2 = u := by simpa [hz] using he
      simp [h2, hb u hu]
    by_cases hz' : p.2 = 0
    · have h1 : p.1 = u := by simpa [hz'] using he
      simp [h1, ha u hu]
    have pos (x : Exp) (hx : x ≠ 0) : 0 < deg x := by
      by_contra hn
      push Not at hn
      apply hx
      have e : x 0 = 0 ∧ x 1 = 0 := by unfold deg at hn; omega
      ext i
      fin_cases i <;> simpa using (by first | exact e.1 | exact e.2)
    have hdeg := congrArg deg he
    rw [deg_add] at hdeg
    have hab : Bad p.1 := Or.inl ⟨pos _ hz, by
      have := pos _ hz'
      have := bad_le hu
      omega⟩
    simp [ha _ hab]

end OMA.X_mo_333323

open OMA.X_mo_333323

theorem OMA.solution : type_of% @OMA.S_mo_333323.main := by
  let x : MvPolynomial (Fin 2) ℂ := X 0
  let y : MvPolynomial (Fin 2) ℂ := X 1
  have hx : x ^ 3 * y ∈ OMA.S_mo_333323.R := Algebra.subset_adjoin (by simp [x,y])
  have hy : x * y ^ 3 ∈ OMA.S_mo_333323.R := Algebra.subset_adjoin (by simp [x,y])
  refine ⟨(x^3*y)^2, OMA.S_mo_333323.R.pow_mem hx 2, ?_, (x*y^3)^2, OMA.S_mo_333323.R.pow_mem hy 2, by change y^4*(x^3*y)^2 = x^4*(x*y^3)^2; ring⟩
  rintro ⟨f,hf,he⟩
  have hx0 : x^4 ≠ 0 := pow_ne_zero _ (X_ne_zero 0)
  have he' : x^4*(x^2*y^2) = x^4*f := by
    calc
      _ = (x^3*y)^2 := by ring
      _ = _ := he
  have e := mul_left_cancel₀ hx0 he'
  have h := coeff_bad _ hf (exps 2 2) (Or.inr rfl)
  rw [← e] at h
  simp [x, y, X_pow_eq_monomial, monomial_mul, exps] at h
