import OMAStatements.S_mo_486195
import Mathlib.Tactic.NoncommRing

theorem OMA.solution : type_of% @OMA.S_mo_486195.main := by
  intro R _ cube x y
  have cube_mul (a : R) : a * a * a = a := by
    simpa [pow_succ] using cube a
  have zero_of_square (a : R) (ha : a * a = 0) : a = 0 := by
    simpa [ha] using (cube_mul a).symm
  have sandwich_zero (a b c : R) (h : b * a = 0) : a * c * b = 0 := by
    apply zero_of_square
    calc
      (a * c * b) * (a * c * b) = (a * c) * (b * a) * c * b := by
        simp only [mul_assoc]
      _ = 0 := by simp [h]
  have square_central (a b : R) : (a * a) * b = b * (a * a) := by
    let e := a * a
    change e * b = b * e
    have he : e * e = e := by
      change (a * a) * (a * a) = a * a
      rw [← mul_assoc, cube_mul]
    have h₁ : e * b * (1 - e) = 0 :=
      sandwich_zero e (1 - e) b (by simp [sub_mul, he])
    have h₂ : (1 - e) * b * e = 0 :=
      sandwich_zero (1 - e) e b (by simp [mul_sub, he])
    have left : e * b = e * b * e :=
      sub_eq_zero.mp (by simpa [mul_sub] using h₁)
    have right : b * e = e * b * e :=
      sub_eq_zero.mp (by simpa [sub_mul] using h₂)
    exact left.trans right.symm
  have commute_of_involutions (a b : R) (ha : a * a = 1) (hb : b * b = 1) :
      a * b = b * a := by
    have inverse : (a * b) * (b * a) = 1 := by
      calc
        (a * b) * (b * a) = a * ((b * b) * a) := by simp only [mul_assoc]
        _ = 1 := by simp [ha, hb]
    have square : (a * b) * (a * b) = 1 := by
      calc
        (a * b) * (a * b) = ((a * b) * (a * b)) * ((a * b) * (b * a)) := by
          rw [inverse, mul_one]
        _ = (a * b * (a * b) * (a * b)) * (b * a) := by simp only [mul_assoc]
        _ = 1 := by rw [cube_mul, inverse]
    calc
      a * b = (a * b) * ((a * b) * (b * a)) := by rw [inverse, mul_one]
      _ = b * a := by rw [← mul_assoc, square, one_mul]
  let u (a : R) := a + (1 - a * a)
  have u_sq (a : R) : u a * u a = 1 := by
    have h₃ := cube_mul a
    change (a + (1 - a * a)) * (a + (1 - a * a)) = 1
    calc
      _ = 1 + (a * a * a * a - a * a) + (a - a * a * a) + (a - a * a * a) := by
        noncomm_ring
      _ = 1 := by simp [h₃]
  have hu := commute_of_involutions (u x) (u y) (u_sq x) (u_sq y)
  change (x + (1 - x * x)) * (y + (1 - y * y)) =
    (y + (1 - y * y)) * (x + (1 - x * x)) at hu
  have complement_central (a b : R) : (1 - a * a) * b = b * (1 - a * a) := by
    simp [sub_mul, mul_sub, square_central a b]
  have hxy := complement_central x y
  have hyx := complement_central y x
  have hcc := complement_central x (1 - y * y)
  simp only [mul_add, add_mul, hxy, ← hyx, hcc] at hu
  exact add_right_cancel (add_right_cancel (add_right_cancel (by
    simpa only [add_assoc, add_left_comm, add_comm] using hu :
      x * y + ((1 - y * y) * x) + (y * (1 - x * x)) + ((1 - y * y) * (1 - x * x)) =
        y * x + ((1 - y * y) * x) + (y * (1 - x * x)) + ((1 - y * y) * (1 - x * x)))))
