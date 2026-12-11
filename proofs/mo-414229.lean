import OMAStatements.S_mo_414229
import Mathlib

-- Problem: mo-414229
-- Upstream: https://mathoverflow.net/questions/414229
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_414229

open OMA.S_mo_414229 Polynomial

private theorem eval_sub_factor {R : Type*} [CommRing R] (P : Polynomial R) (x y : R) :
    P.eval x - P.eval y = (x - y) * diffQuot P x y := by
  rw [P.eval_eq_sum, P.eval_eq_sum, diffQuot]
  unfold Polynomial.sum
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  have h := (Commute.all x y).mul_geom_sum₂ n
  linear_combination -P.coeff n * h

private theorem diffQuot_diag {R : Type*} [CommRing R] (P : Polynomial R) (y : R) :
    diffQuot P y y = P.derivative.eval y := by
  unfold diffQuot
  rw [P.derivative_eval]
  simp only [geom_sum₂_self, mul_assoc]

private theorem taylor_remainder {R : Type*} [CommRing R] (P : Polynomial R) (a h : R) :
    ∃ r : R, P.eval (a + h) = P.eval a + P.derivative.eval a * h + h ^ 2 * r := by
  obtain ⟨r, hr⟩ := P.exists_mul_sq_add_linear_part_eq_eval_add a h
  exact ⟨r, by rw [← hr]; ring⟩

private theorem newton_divisibility {R : Type*} [CommRing R] (P : Polynomial R)
    (a u m : R) (hp : m ∣ P.eval a) (hu : m ∣ 1 - P.derivative.eval a * u) :
    let a1 := newtonStep P a u
    let u1 := newtonInvStep P a1 u
    m ∣ (a1 - a) ∧ m ^ 2 ∣ P.eval a1 ∧ m ^ 2 ∣ (1 - P.derivative.eval a1 * u1) := by
  let a1 := newtonStep P a u
  change m ∣ a1 - a ∧ m ^ 2 ∣ P.eval a1 ∧
    m ^ 2 ∣ 1 - P.derivative.eval a1 * newtonInvStep P a1 u
  have hstep : a1 - a = -u * P.eval a := by
    dsimp [a1, newtonStep]
    ring
  have hd : m ∣ a1 - a := hstep ▸ dvd_mul_of_dvd_right hp (-u)
  have hsq : ∀ {b : R}, m ∣ b → m ^ 2 ∣ b ^ 2 := by
    intro b hb
    simpa only [pow_two] using mul_dvd_mul hb hb
  refine ⟨hd, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := taylor_remainder P a (a1 - a)
    rw [add_sub_cancel, hstep] at hr
    have he : P.eval a1 =
        P.eval a * (1 - P.derivative.eval a * u) + (a1 - a) ^ 2 * r := by
      rw [hr, hstep]
      ring
    rw [he]
    apply dvd_add
    · simpa only [pow_two] using mul_dvd_mul hp hu
    · exact dvd_mul_of_dvd_left (hsq hd) r
  · have hder : m ∣ P.derivative.eval a1 - P.derivative.eval a := by
      rw [eval_sub_factor]
      exact dvd_mul_of_dvd_left hd _
    have herr : m ∣ 1 - P.derivative.eval a1 * u := by
      have he : 1 - P.derivative.eval a1 * u =
          (1 - P.derivative.eval a * u) - (P.derivative.eval a1 - P.derivative.eval a) * u := by
        ring
      rw [he]
      exact dvd_sub hu (dvd_mul_of_dvd_left hder u)
    convert hsq herr using 1
    unfold newtonInvStep
    ring

end OMA.Aux_mo_414229

open OMA.S_mo_414229 OMA.Aux_mo_414229 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_414229.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro K _ htwo V φ v y hy hφ
    refine ⟨⟨(y, v), hφ.symm⟩, ⟨(-y, v), ?_⟩, rfl, rfl, ?_⟩
    · simpa only [neg_sq] using hφ.symm
    · intro he
      have h : y = -y := congrArg (fun p => (Subtype.val p).1) he
      have h' : (2 : K) * y = 0 := calc
        (2 : K) * y = -y + y := by rw [two_mul, ← h]
        _ = 0 := neg_add_cancel y
      exact (mul_ne_zero htwo hy) h'
  · intro K _ P Q hQ he
    have h := congrArg Polynomial.natDegree he
    rw [natDegree_X_mul (pow_ne_zero _ hQ), natDegree_pow, natDegree_pow] at h
    omega
  · intro R _ P x y
    exact ⟨eval_sub_factor P x y, diffQuot_diag P y⟩
  · intro R _ _ P x y h
    refine ⟨?_, ?_⟩
    · rw [← sub_eq_zero (a := P.eval x), eval_sub_factor, mul_eq_zero, sub_eq_zero]
    · rintro ⟨hxy, hz⟩
      rw [hxy, diffQuot_diag] at hz
      exact h hz
  · intro R _ P Q a b
    constructor
    · simp [evalDual, dualAdd, add_mul]
    · simp only [evalDual, dualMul, derivative_mul, eval_add, eval_mul, Prod.mk.injEq, true_and]
      ring
  · intro K _ P a w h
    refine ⟨w / P.derivative.eval a, ?_, ?_⟩
    · simp [evalDual, div_eq_mul_inv, mul_left_comm, h]
    · intro b hb
      apply mul_left_cancel₀ h
      rw [show P.derivative.eval a * b = w from congrArg Prod.snd hb]
      simp [div_eq_mul_inv, mul_left_comm, h]
  · intro R _ P a h
    exact taylor_remainder P a h
  · intro R _ P a u m hp hu
    exact newton_divisibility P a u m hp hu
