import OMAStatements.S_mo_279043

namespace OMA.S_mo_279043
lemma unit_one_add_pow_four {R : Type} [CommRing R] (x : R) (hx : x ^ 4 = 0) : IsUnit (x + 1) := by
  let y : R := 1 - x + x ^ 2 - x ^ 3
  have hxy : (x + 1) * y = 1 := by
    calc
      (x + 1) * y = 1 - x ^ 4 := by
        dsimp [y]
        ring
      _ = 1 := by rw [hx]; ring
  have hyx : y * (x + 1) = 1 := by
    calc
      y * (x + 1) = 1 - x ^ 4 := by
        dsimp [y]
        ring
      _ = 1 := by rw [hx]; ring
  exact ⟨⟨x + 1, y, hxy, hyx⟩, rfl⟩
end OMA.S_mo_279043

lemma unit_one_add_pow_four {R : Type} [CommRing R] (x : R) (hx : x ^ 4 = 0) :
    IsUnit (x + 1) := by
  rw [isUnit_iff_exists_inv]
  refine ⟨1 - x + x ^ 2 - x ^ 3, ?_⟩
  calc
    (x + 1) * (1 - x + x ^ 2 - x ^ 3) = 1 - x ^ 4 := by ring
    _ = 1 := by rw [hx]; ring

lemma scaled_increment_unit {R : Type} [CommRing R] (u t : R) (ht : t ^ 4 = 0) :
    IsUnit (u*t+1) :=
  unit_one_add_pow_four _ (by rw [mul_pow, ht, mul_zero])

namespace OMA.S_mo_279043
lemma coeff_second (p q : ℂ) (hp : p ≠ 0) :
    q / 2 + (-q / (2 * p)) * p = 0 := by
  field_simp [hp]
  ring
end OMA.S_mo_279043

namespace OMA.S_mo_279043
lemma coeff_third (p q r : ℂ) (hp : p ≠ 0) :
    r / 6 - p * (r / p - (3 / 2 : ℂ) * (q / p) ^ 2) / 6 +
      (-q / (2 * p)) * (q / 2) = 0 := by
  field_simp [hp]
  ring
end OMA.S_mo_279043

namespace OMA.S_mo_279043
lemma cubic_ring_bridge {R : Type} [CommRing R] [Algebra ℂ R]
    (a b c p Q U V : ℂ) (ha : a = p + b*c) (h2 : Q + c*p = 0)
    (h3 : U - V + c*Q = 0) (t : R) (ht : t^4 = 0) :
    let m := algebraMap ℂ R
    (m c*t + 1)*(m b + m p*t + m Q*t^2 + m U*t^3 - m V*t^3) = m a*t + m b := by
  dsimp only
  let m := algebraMap ℂ R
  have h2' : m Q + m c * m p = 0 := by simpa only [map_add, map_mul, map_zero] using congrArg m h2
  have h3' : m U - m V + m c * m Q = 0 := by simpa only [map_sub, map_add, map_mul, map_zero] using congrArg m h3
  change (m c*t + 1)*(m b + m p*t + m Q*t^2 + m U*t^3 - m V*t^3) = m a*t + m b
  rw [ha, map_add, map_mul]
  linear_combination (t^2)*h2' + (t^3)*h3' + (m c*(m U-m V))*ht
end OMA.S_mo_279043

open OMA.S_mo_279043 in
theorem OMA.solution : type_of% @OMA.S_mo_279043.main := by
  intro f z _ hp
  let p := deriv f z
  let q := deriv (deriv f) z
  let r := deriv (deriv (deriv f)) z
  let b := f z
  let c := -q / (2*p)
  refine ⟨p+b*c, b, c, ?_, ?_⟩
  · simpa only [add_sub_cancel_right] using hp
  · intro R _ _ t ht
    exact ⟨scaled_increment_unit _ _ ht,
      cubic_ring_bridge (p+b*c) b c p (q/2) (r/6) (p * schwarzian f z / 6) rfl
        (coeff_second _ _ hp) (coeff_third _ _ _ hp) t ht⟩
