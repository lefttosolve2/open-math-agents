import OMAStatements.S_mo_272570
import Mathlib

namespace OMA.Aux_mo_272570
open OMA.S_mo_272570

lemma twisted_of_eq {R : Type*} [CommRing R] (f g : BinaryQuadraticForm)
    (T : Matrix.GeneralLinearGroup (Fin 2) R)
    (h : ∀ x y : R, f.eval (T.val 0 0 * x + T.val 0 1 * y) (T.val 1 0 * x + T.val 1 1 * y)
          = ((T.det : Rˣ) : R) * g.eval x y) :
    f.TwistedEquiv R g :=
  ⟨T, fun x y => by
    simp only [BinaryQuadraticForm.twistedEval]
    rw [h x y, Units.inv_mul_cancel_left]⟩

lemma equiv_of_two {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) :
    (BinaryQuadraticForm.mk 1 0 5).TwistedEquiv R (BinaryQuadraticForm.mk 2 2 3) := by
  have hd : IsUnit (!![(2:R), 1; 0, 1]).det := by
    rw [Matrix.det_fin_two_of]; simpa using h2
  apply twisted_of_eq _ _ (Matrix.GeneralLinearGroup.mk'' _ hd)
  intro x y
  have hv : ((Matrix.GeneralLinearGroup.mk'' _ hd : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![(2:R), 1; 0, 1] := rfl
  have hdet : (((Matrix.GeneralLinearGroup.mk'' _ hd : Matrix.GeneralLinearGroup (Fin 2) R).det : Rˣ) : R) = 2 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hv]; simp [Matrix.det_fin_two_of]
  rw [hdet]
  simp only [hv, BinaryQuadraticForm.eval]
  simp
  ring

lemma equiv_of_three {R : Type*} [CommRing R] (h3 : IsUnit (3 : R)) :
    (BinaryQuadraticForm.mk 1 0 5).TwistedEquiv R (BinaryQuadraticForm.mk 2 2 3) := by
  have hd : IsUnit (!![(1:R), -2; 1, 1]).det := by
    rw [Matrix.det_fin_two_of]
    have : (1:R) * 1 - -2 * 1 = 3 := by ring
    rw [this]; exact h3
  apply twisted_of_eq _ _ (Matrix.GeneralLinearGroup.mk'' _ hd)
  intro x y
  have hv : ((Matrix.GeneralLinearGroup.mk'' _ hd : Matrix.GeneralLinearGroup (Fin 2) R) : Matrix (Fin 2) (Fin 2) R) = !![(1:R), -2; 1, 1] := rfl
  have hdet : (((Matrix.GeneralLinearGroup.mk'' _ hd : Matrix.GeneralLinearGroup (Fin 2) R).det : Rˣ) : R) = 3 := by
    rw [Matrix.GeneralLinearGroup.val_det_apply, hv]; simp [Matrix.det_fin_two_of]; ring
  rw [hdet]
  simp only [hv, BinaryQuadraticForm.eval]
  simp
  ring

lemma unit_cast (p : ℕ) [hp : Fact p.Prime] (k : ℤ) (hk : ¬ (p : ℤ) ∣ k) :
    IsUnit ((k : ℤ) : ℤ_[p]) := by
  by_contra h
  rw [PadicInt.not_isUnit_iff, PadicInt.norm_int_lt_one_iff_dvd] at h
  exact hk h

end OMA.Aux_mo_272570

open OMA.S_mo_272570 OMA.Aux_mo_272570 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_272570.main) := by
  intro h
  have key := h ⟨1, 0, 5⟩ ⟨2, 2, 3⟩ (by simp [BinaryQuadraticForm.disc])
    (by
      rintro ⟨r, hr⟩
      simp [BinaryQuadraticForm.disc] at hr
      nlinarith [mul_self_nonneg r])
    (by
      intro p hp
      by_cases h2 : p = 2
      · subst h2
        apply equiv_of_three
        have := unit_cast 2 3 (by decide)
        simpa using this
      · apply equiv_of_two
        have := unit_cast p 2 (by
          intro hd
          have : p ∣ 2 := by exact_mod_cast hd
          exact h2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp this))
        simpa using this)
  obtain ⟨T, hT⟩ := key
  have h10 := hT 1 0
  simp only [BinaryQuadraticForm.twistedEval, BinaryQuadraticForm.eval] at h10
  generalize T.val 0 0 = a at h10
  generalize T.val 1 0 = c at h10
  rcases Int.units_eq_one_or (T.det⁻¹) with hu | hu <;> rw [hu] at h10 <;> simp at h10
  · have h1 : 0 ≤ a ^ 2 := sq_nonneg a
    have h2 : 0 ≤ c ^ 2 := sq_nonneg c
    have hc : c ^ 2 = 0 := by nlinarith
    have hc0 : c = 0 := by simpa using hc
    subst hc0
    have : a ^ 2 = 2 := by nlinarith
    have : -2 ≤ a ∧ a ≤ 2 := by constructor <;> nlinarith
    obtain ⟨h3, h4⟩ := this
    interval_cases a <;> omega
  · nlinarith [sq_nonneg a, sq_nonneg c]

