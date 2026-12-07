import OMAReductions.R_oeis_a087676_R1_H1_R2

/-!
For a perturbation divisible by `3^(i+j+1)`, the change to the multiplier
itself drops out of every multiplication after the first division. The
perturbation of the state then passes through `i` more multiplications and
divisions. The following congruence keeps exactly the first affected digit.
-/

namespace A087676Lift

private def orbit (n k : ℕ) : ℕ := (fun x : ℕ => n*x/3)^[k] 1

private theorem orbit_succ (n k : ℕ) : orbit n (k+1) = n*orbit n k/3 :=
  Function.iterate_succ_apply' (fun x : ℕ => n*x/3) k 1

private theorem div_modEq {x y d : ℕ} (h : x ≡ y [MOD 3*d]) :
    x/3 ≡ y/3 [MOD d] := by
  change x % (3*d) = y % (3*d) at h
  change x/3 % d = y/3 % d
  rw [← Nat.mod_mul_right_div_self x 3 d, ← Nat.mod_mul_right_div_self y 3 d, h]

theorem linear_response (n i j t : ℕ) :
    orbit (n+3^(i+1+j)*t) (i+1) ≡ orbit n (i+1) + 3^j*n^i*t [MOD 3^(j+1)] := by
  induction i generalizing j with
  | zero =>
    simp only [Nat.zero_add, orbit, Function.iterate_one, mul_one, pow_zero]
    rw [show 3^(1+j)*t = 3*(3^j*t) by ring, Nat.add_mul_div_left _ _ (by decide : 0 < 3)]
  | succ i ih =>
    let m := n+3^(i+1+1+j)*t
    have lift : m = n+3^(i+1+(j+1))*t := by
      dsimp [m]
      rw [show i+1+1+j = i+1+(j+1) by omega]
    have front : m ≡ n [MOD 3^(j+2)] := by
      apply Nat.add_modEq_left_iff.mpr
      exact dvd_mul_of_dvd_left (pow_dvd_pow 3 (by omega)) _
    have prev : orbit m (i+1) ≡ orbit n (i+1) + 3^(j+1)*n^i*t [MOD 3^(j+2)] := by
      rw [lift]
      exact ih (j+1)
    have product := front.mul prev
    rw [show 3^(j+2) = 3*3^(j+1) by ring] at product
    have divided := div_modEq product
    rw [show n*(orbit n (i+1)+3^(j+1)*n^i*t) =
      n*orbit n (i+1)+3*(3^j*n^(i+1)*t) by ring,
      Nat.add_mul_div_left _ _ (by decide : 0 < 3)] at divided
    simpa only [m, Nat.succ_eq_add_one, orbit_succ] using divided

end A087676Lift

/-- Perturbing the multiplier gives a linear change in the first affected ternary digit. -/
theorem OMA.solution : OMA.R_oeis_a087676_R1_H1_R2.H1 :=
  A087676Lift.linear_response
