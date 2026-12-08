import OMAStatements.S_mo_57697
import Mathlib

open PowerSeries OMA.S_mo_57697

variable {R : Type} [Semiring R]

def E (n : ℕ) (A B : PowerSeries R) : Prop := ∀ i < n, coeff i A = coeff i B

theorem E_mul {n : ℕ} {A B C D : PowerSeries R} (h1 : E n A B) (h2 : E n C D) :
    E n (A * C) (B * D) := by
  intro i hi
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun ⟨p, q⟩ hpq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
  dsimp only
  rw [h1 p (by omega), h2 q (by omega)]

theorem E_eval {n : ℕ} {A B : PowerSeries R} (h : E n A B) (Q : Polynomial (PowerSeries R)) :
    E n (Q.eval A) (Q.eval B) := by
  have hp : ∀ e : ℕ, E n (A ^ e) (B ^ e) := fun e => by
    induction e with
    | zero => exact fun i _ => by simp
    | succ e ih => rw [pow_succ, pow_succ]; exact E_mul ih h
  intro i hi
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum, Polynomial.sum_def, Polynomial.sum_def,
    map_sum, map_sum]
  exact Finset.sum_congr rfl fun e _ => E_mul (fun _ _ => rfl) (hp e) i hi

theorem E_gen {n : ℕ} {A B C D : PowerSeries R} (hA : constantCoeff A = 0)
    (hB : constantCoeff B = 0) (hC : constantCoeff C = 0) (hD : constantCoeff D = 0)
    (h1 : E n A B) (h2 : E n C D) : E (n + 1) (A * C) (B * D) := by
  intro i hi
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun ⟨p, q⟩ hpq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hpq
  dsimp only
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [coeff_zero_eq_constantCoeff_apply, hA, hB]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp [coeff_zero_eq_constantCoeff_apply, hC, hD]
  · rw [h1 p (by omega), h2 q (by omega)]

theorem E_rhs (P : PowerSeries R) (Q S : Polynomial (PowerSeries R)) {n : ℕ} {A B : PowerSeries R}
    (hA : constantCoeff A = 0) (hB : constantCoeff B = 0) (h : E n A B) :
    E (n + 1) (rhs P Q S A) (rhs P Q S B) := by
  have e1 : E (n + 1) (X * Q.eval A) (X * Q.eval B) := fun i hi => by
    cases i with
    | zero => simp
    | succ i => rw [coeff_succ_X_mul, coeff_succ_X_mul]; exact E_eval h Q i (by omega)
  have e2 : E (n + 1) (A ^ 2 * S.eval A) (B ^ 2 * S.eval B) := by
    rw [pow_two, pow_two, mul_assoc, mul_assoc]
    exact E_gen hA hB (by simp [hA]) (by simp [hB]) h (E_mul h (E_eval h S))
  intro i hi
  simp only [rhs, map_add, e1 i hi, e2 i hi]

theorem OMA.solution : type_of% @OMA.S_mo_57697.main := by
  intro R _ P Q S hP
  let Ys : ℕ → PowerSeries R := fun j => Nat.rec 0 (fun _ Y => rhs P Q S Y) j
  have hYsS : ∀ j, Ys (j + 1) = rhs P Q S (Ys j) := fun j => rfl
  have hc : ∀ j, constantCoeff (Ys j) = 0 := fun j => by
    induction j with
    | zero => exact map_zero _
    | succ j ih => rw [hYsS]; simp [rhs, hP, ih]
  have hstep : ∀ j, E j (Ys j) (Ys (j + 1)) := fun j => by
    induction j with
    | zero => intro i hi; omega
    | succ j ih => rw [hYsS j, hYsS (j + 1)]; exact E_rhs P Q S (hc j) (hc (j + 1)) ih
  let Y : PowerSeries R := mk fun i => coeff i (Ys (i + 1))
  have hYE : ∀ j, E j Y (Ys j) := fun j i hi => by
    replace hi : i + 1 ≤ j := hi
    induction j, hi using Nat.le_induction with
    | base => simp [Y]
    | succ j hj ih => rw [ih, hstep j i hj]
  have hYc : constantCoeff Y = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, hYE 1 0 one_pos]
    exact (coeff_zero_eq_constantCoeff_apply _).trans (hc 1)
  have hfix : Y = rhs P Q S Y := by
    ext i
    exact (hYE (i + 2) i (by omega)).trans (E_rhs P Q S hYc (hc (i + 1)) (hYE (i + 1)) i (by omega)).symm
  refine ⟨Y, ⟨hYc, hfix⟩, fun Z ⟨hZc, hZ⟩ => ?_⟩
  have key : ∀ n, E n Z Y := fun n => by
    induction n with
    | zero => intro i hi; omega
    | succ n ih => rw [hZ, hfix]; exact E_rhs P Q S hZc hYc ih
  ext i
  exact key (i + 1) i (by omega)
