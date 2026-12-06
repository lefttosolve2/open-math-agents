import OMAStatements.S_mo_486195
import Mathlib

/-!
# Jacobson's Commutativity Theorem for `x^3 = x`

For any associative unital ring `R` satisfying `x^3 = x` for all `x : R`, we have `6 = 0` in
`R`, decomposing every element `x = 4 * x - 3 * x` into a characteristic-2 Boolean part
`3 * x` (`(3 * x)^2 = 3 * x`) and a characteristic-3 part `4 * x`, each of which is
commutative and orthogonal to the other.
-/

/-- Every associative ring satisfying `∀ x : R, x^3 = x` is commutative. -/
theorem OMA.solution : type_of% @OMA.S_mo_486195.main := by
  intro R _ hc x y
  have h2cube : (2 : R) ^ 3 = 2 := hc 2
  have h6 : (6 : R) = 0 := by
    have h8 : (2 : R) ^ 3 = 2 + 6 := by norm_num
    rw [h8] at h2cube
    have h2' : (2 : R) + 6 = 2 + 0 := by simpa [add_zero] using h2cube
    exact add_left_cancel h2'
  have h6mul : ∀ z : R, 6 * z = 0 := fun z => by rw [h6, zero_mul]
  have h12mul : ∀ z : R, 12 * z = 0 := fun z => by
    calc
      (12 : R) * z = 2 * (6 * z) := by noncomm_ring
      _ = 0 := by rw [h6mul, mul_zero]
  have h3_sq : ∀ z : R, (3 * z) ^ 2 = 3 * z := by
    intro z
    have h27 : ∀ w : R, (27 : R) * w = 3 * w := fun w => by
      calc
        (27 : R) * w = 3 * w + 4 * (6 * w) := by noncomm_ring
        _ = 3 * w := by rw [h6mul, mul_zero, add_zero]
    have h81 : ∀ w : R, (81 : R) * w = 3 * w := fun w => by
      calc
        (81 : R) * w = 3 * w + 13 * (6 * w) := by noncomm_ring
        _ = 3 * w := by rw [h6mul, mul_zero, add_zero]
    have h27_1 : (27 : R) = 3 := by simpa using h27 1
    have hexp1 : (3 * (z + 1)) ^ 3 = 27 * z ^ 3 + 81 * z ^ 2 + 81 * z + 27 * 1 := by
      simp only [pow_succ, pow_zero, one_mul]
      noncomm_ring
    have hexp : (3 * (z + 1)) ^ 3 = 27 * z ^ 3 + 81 * z ^ 2 + 81 * z + 27 := by
      simpa only [mul_one] using hexp1
    have hcube : 27 * z ^ 3 + 81 * z ^ 2 + 81 * z + 27 = 3 * (z + 1) :=
      hexp.symm.trans (hc (3 * (z + 1)))
    rw [hc z, h27, h81, h81, h27_1] at hcube
    have hsum : 3 * z ^ 2 + 3 * z = 0 := by
      have hsub : 3 * z ^ 2 + 3 * z = (3 * z + 3 * z ^ 2 + 3 * z + 3 * 1) - (3 * (z + 1)) := by
        noncomm_ring
      rw [mul_one] at hsub
      exact hsub.trans (sub_eq_zero.mpr hcube)
    have h3z_sq : (3 * z) ^ 2 = 9 * z ^ 2 := by
      simp only [pow_succ, pow_zero, one_mul]
      noncomm_ring
    have h9 : ∀ w : R, (9 : R) * w = 3 * w := fun w => by
      calc
        (9 : R) * w = 3 * w + 6 * w := by noncomm_ring
        _ = 3 * w := by rw [h6mul, add_zero]
    rw [h3z_sq, h9]
    have h6z : 3 * z + 3 * z = 0 := by
      calc
        3 * z + 3 * z = 6 * z := by noncomm_ring
        _ = 0 := h6mul z
    calc
      3 * z ^ 2 = (3 * z ^ 2 + 3 * z) + 3 * z - (3 * z + 3 * z) := by noncomm_ring
      _ = 0 + 3 * z - 0 := by rw [hsum, h6z]
      _ = 3 * z := by noncomm_ring
  have hcomm3 : (3 * x) * (3 * y) = (3 * y) * (3 * x) := by
    let a := 3 * x
    let b := 3 * y
    have ha : a ^ 2 = a := h3_sq x
    have hb : b ^ 2 = b := h3_sq y
    have hab : (a + b) ^ 2 = a + b := by
      simpa [a, b, mul_add] using h3_sq (x + y)
    have hanti : a * b + b * a = 0 := by
      calc
        a * b + b * a = (a + b) ^ 2 - a ^ 2 - b ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]
          noncomm_ring
        _ = (a + b) - a - b := by rw [hab, ha, hb]
        _ = 0 := by noncomm_ring
    have h2ba : 2 * (b * a) = 0 := by
      calc
        2 * (b * a) = 3 * (y * (6 * x)) := by
          dsimp [a, b]
          noncomm_ring
        _ = 0 := by rw [h6mul, mul_zero, mul_zero]
    calc
      a * b = (a * b + b * a) + b * a - 2 * (b * a) := by noncomm_ring
      _ = b * a := by rw [hanti, h2ba]; noncomm_ring
  have hcomm4 : (4 * x) * (4 * y) = (4 * y) * (4 * x) := by
    let u := 4 * x
    let v := 4 * y
    have h3u : 3 * u = 0 := by
      dsimp [u]
      calc
        3 * (4 * x) = 12 * x := by noncomm_ring
        _ = 0 := h12mul x
    have h4cube : ∀ z : R, (4 * z) ^ 3 = 4 * z := by
      intro z
      have h64 : (64 : R) * z = 4 * z := by
        calc
          (64 : R) * z = 4 * z + 10 * (6 * z) := by noncomm_ring
          _ = 4 * z := by rw [h6mul, mul_zero, add_zero]
      calc
        (4 * z) ^ 3 = 64 * z ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul]
          noncomm_ring
        _ = 4 * z := by rw [hc z, h64]
    have hu3 : u ^ 3 = u := h4cube x
    have hv3 : v ^ 3 = v := h4cube y
    have huv3 : (u + v) ^ 3 = u + v := by
      simpa [u, v, mul_add] using h4cube (x + y)
    have humv3 : (u - v) ^ 3 = u - v := by
      simpa [u, v, mul_sub] using h4cube (x - y)
    let w := u ^ 2 * v + u * v * u + v * u ^ 2
    have hw2 : 2 * w = 0 := by
      have hid : 2 * w = ((u + v) ^ 3 - (u - v) ^ 3) - 2 * v ^ 3 := by
        dsimp [w]
        simp only [pow_succ, pow_zero, one_mul]
        noncomm_ring
      rw [huv3, humv3, hv3] at hid
      calc
        2 * w = (u + v - (u - v)) - 2 * v := hid
        _ = 0 := by noncomm_ring
    have hw3 : 3 * w = 0 := by
      dsimp [w]
      calc
        3 * (u ^ 2 * v + u * v * u + v * u ^ 2) =
            (3 * u) * (u * v) + (3 * u) * (v * u) + v * ((3 * u) * u) := by
          simp only [pow_succ, pow_zero, one_mul]
          noncomm_ring
        _ = 0 := by rw [h3u]; noncomm_ring
    have hw0 : w = 0 := by
      calc
        w = 2 * (2 * w) - 3 * w := by noncomm_ring
        _ = 0 := by rw [hw2, hw3]; noncomm_ring
    have hleft : u * w = 0 := by rw [hw0, mul_zero]
    have hright : w * u = 0 := by rw [hw0, zero_mul]
    have hl_eq : u * w = u * v + u ^ 2 * v * u + u * v * u ^ 2 := by
      dsimp [w]
      calc
        u * (u ^ 2 * v + u * v * u + v * u ^ 2) =
            u ^ 3 * v + u ^ 2 * v * u + u * v * u ^ 2 := by
          simp only [pow_succ, pow_zero, one_mul]
          noncomm_ring
        _ = u * v + u ^ 2 * v * u + u * v * u ^ 2 := by rw [hu3]
    have hr_eq : w * u = u ^ 2 * v * u + u * v * u ^ 2 + v * u := by
      dsimp [w]
      calc
        (u ^ 2 * v + u * v * u + v * u ^ 2) * u =
            u ^ 2 * v * u + u * v * u ^ 2 + v * u ^ 3 := by
          simp only [pow_succ, pow_zero, one_mul]
          noncomm_ring
        _ = u ^ 2 * v * u + u * v * u ^ 2 + v * u := by rw [hu3]
    calc
      u * v = u * w - w * u + v * u := by rw [hl_eq, hr_eq]; noncomm_ring
      _ = v * u := by rw [hleft, hright]; noncomm_ring
  have hcross1 : (4 * x) * (3 * y) = 0 := by
    calc
      (4 * x) * (3 * y) = 12 * (x * y) := by noncomm_ring
      _ = 0 := h12mul (x * y)
  have hcross2 : (3 * x) * (4 * y) = 0 := by
    calc
      (3 * x) * (4 * y) = 12 * (x * y) := by noncomm_ring
      _ = 0 := h12mul (x * y)
  have hcross3 : (4 * y) * (3 * x) = 0 := by
    calc
      (4 * y) * (3 * x) = 12 * (y * x) := by noncomm_ring
      _ = 0 := h12mul (y * x)
  have hcross4 : (3 * y) * (4 * x) = 0 := by
    calc
      (3 * y) * (4 * x) = 12 * (y * x) := by noncomm_ring
      _ = 0 := h12mul (y * x)
  calc
    x * y = (4 * x - 3 * x) * (4 * y - 3 * y) := by noncomm_ring
    _ = (4 * x) * (4 * y) - (4 * x) * (3 * y) - (3 * x) * (4 * y) + (3 * x) * (3 * y) := by
          noncomm_ring
    _ = (4 * x) * (4 * y) + (3 * x) * (3 * y) := by rw [hcross1, hcross2]; noncomm_ring
    _ = (4 * y) * (4 * x) + (3 * y) * (3 * x) := by rw [hcomm4, hcomm3]
    _ = (4 * y) * (4 * x) - (4 * y) * (3 * x) - (3 * y) * (4 * x) + (3 * y) * (3 * x) := by
          rw [hcross3, hcross4]; noncomm_ring
    _ = (4 * y - 3 * y) * (4 * x - 3 * x) := by noncomm_ring
    _ = y * x := by noncomm_ring
