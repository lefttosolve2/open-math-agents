import OMAStatements.S_mo_486195
import Mathlib

private lemma sqzero {R : Type} [Ring R] (h : ∀ x : R, x^3=x) (z : R) (hz : z*z=0) : z=0 := by
  simpa [pow_succ, hz] using (h z).symm

private lemma central {R : Type} [Ring R] (h : ∀ x : R, x^3=x) (x y : R) : x^2*y=y*x^2 := by
  let e := x^2
  have he : e*e=e := by dsimp [e]; calc
    x^2*x^2 = x^3*x := by noncomm_ring
    _ = x^2 := by rw [h]; noncomm_ring
  have a : (1-e)*e=0 := by rw [sub_mul, one_mul, he, sub_self]
  have b : e*(1-e)=0 := by rw [mul_sub, mul_one, he, sub_self]
  have p := sqzero h (e*y*(1-e)) (by calc
    _ = e*y*((1-e)*e)*y*(1-e) := by noncomm_ring
    _ = 0 := by simp [a])
  have q := sqzero h ((1-e)*y*e) (by calc
    _ = (1-e)*y*(e*(1-e))*y*e := by noncomm_ring
    _ = 0 := by simp [b])
  change e*y=y*e
  linear_combination (norm := noncomm_ring) p-q

theorem OMA.solution : type_of% @OMA.S_mo_486195.main := by
  intro R _ h x y
  have hx : x*x^2=x := by simpa [← pow_succ'] using h x
  have hy : y^2*y=y := by simpa [← pow_succ] using h y
  let s := x^2*y^2
  have a : y*x*(x*y)=s := by calc
    _ = y*x^2*y := by noncomm_ring
    _ = s := by rw [← central h x y]; dsimp [s]; noncomm_ring
  have b : x*y*(y*x)=s := by calc
    _ = x*y^2*x := by noncomm_ring
    _ = s := by rw [mul_assoc, central h y x]; dsimp [s]; noncomm_ring
  have c (u v : R) : s*(x*y)=x*y := by
    dsimp [s]; calc
      _ = y^2*(x^2*x)*y := by rw [central h x (y^2)]; noncomm_ring
      _ = x*y := by rw [← pow_succ, h, central h y x, mul_assoc, hy]
  have d : s*(y*x)=y*x := by
    dsimp [s]; rw [mul_assoc, ← mul_assoc (y^2), hy, ← mul_assoc, central h x y, mul_assoc, ← pow_succ, h]
  calc
    x*y = s*(x*y)*s := by rw [c x y]; calc
      x*y = s*(x*y) := (c x y).symm
      _ = x*y*s := by nth_rw 1 [← b]; rw [← a]; noncomm_ring
    _ = (y*x)*(x*y)^3*(y*x) := by nth_rw 1 [← a]; rw [← b]; noncomm_ring
    _ = y*x := by rw [h, a, d]
