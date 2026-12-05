import OMAStatements.S_mo_103413
import Mathlib

/-!
Part 1: normalise x = a y, z = w y, t = x y z u; the equation becomes
(w - 1)(w - a)(a - 1) + u^2 a w = 0, i.e. w is a root of w^2 - B w + a.
Parts 2 and 5 are polynomial identities after clearing denominators.
Part 3 uses the point (2, 1 - u^2, 1 + u^2, 2 u (1 - u^2)(1 + u^2)).
Part 4: Point injects into Q^4, and u is an invariant of the lattices taking
infinitely many values.
-/

open OMA.S_mo_103413 in
theorem OMA.solution : type_of% @OMA.S_mo_103413.main := by
  have hB : ∀ a u : ℚ, a ≠ 1 → B a u * (a - 1) = (1 + a) * (a - 1) - u ^ 2 * a := by
    intro a u ha
    have h1 : (a - 1) * (a - 1)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr ha)
    unfold B
    linear_combination (-u ^ 2 * a) * h1
  have hnz : ∀ x y z t : ℚ, Solutions x y z t → t ≠ 0 →
      x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ y - z ≠ 0 ∧ z - x ≠ 0 ∧ x - y ≠ 0 := by
    intro x y z t h ht
    unfold Solutions at h
    have hp : x * (y - z) * y * (z - x) * z * (x - y) ≠ 0 := by
      rw [h]
      exact pow_ne_zero 2 ht
    obtain ⟨h5, hxy⟩ := mul_ne_zero_iff.mp hp
    obtain ⟨h4, hz⟩ := mul_ne_zero_iff.mp h5
    obtain ⟨h3, hzx⟩ := mul_ne_zero_iff.mp h4
    obtain ⟨h2, hy⟩ := mul_ne_zero_iff.mp h3
    obtain ⟨hx, hyz⟩ := mul_ne_zero_iff.mp h2
    exact ⟨hx, hy, hz, hyz, hzx, hxy⟩
  have P3 : ∀ u : ℚ, u ≠ 0 → u ≠ 1 → u ≠ -1 → ∃ p : Point, p.u = u := by
    intro u hu0 hu1 hum1
    have h1 : 1 - u ^ 2 ≠ 0 := by
      intro h
      have h' : (1 - u) * (1 + u) = 0 := by linear_combination h
      rcases mul_eq_zero.mp h' with h'' | h''
      · exact hu1 (by linear_combination -h'')
      · exact hum1 (by linear_combination h'')
    have h2 : 1 + u ^ 2 ≠ 0 := by positivity
    refine ⟨⟨2, 1 - u ^ 2, 1 + u ^ 2, 2 * u * (1 - u ^ 2) * (1 + u ^ 2), ?_, ?_⟩, ?_⟩
    · unfold Solutions
      ring
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h1) h2)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hu0) h1) h2)
    · show 2 * u * (1 - u ^ 2) * (1 + u ^ 2) / (2 * (1 - u ^ 2) * (1 + u ^ 2)) = u
      rw [div_eq_iff (mul_ne_zero (mul_ne_zero two_ne_zero h1) h2)]
      ring
  refine ⟨?_, ?_, P3, ?_, ?_⟩
  · intro x y z t
    constructor
    · intro h
      by_cases ht : t = 0
      · left
        refine ⟨?_, ht⟩
        unfold Solutions at h
        rw [ht] at h
        linear_combination h
      · right
        obtain ⟨hx, hy, hz, -, -, hxy⟩ := hnz x y z t h ht
        unfold Solutions at h
        obtain ⟨a, rfl⟩ : ∃ a, x = a * y := ⟨x / y, (div_mul_cancel₀ x hy).symm⟩
        obtain ⟨w, rfl⟩ : ∃ w, z = w * y := ⟨z / y, (div_mul_cancel₀ z hy).symm⟩
        obtain ⟨u, rfl⟩ : ∃ u, t = a * y * y * (w * y) * u :=
          ⟨t / (a * y * y * (w * y)), (mul_div_cancel₀ t (mul_ne_zero (mul_ne_zero hx hy) hz)).symm⟩
        have ha0 : a ≠ 0 := left_ne_zero_of_mul hx
        have hw0 : w ≠ 0 := left_ne_zero_of_mul hz
        have hu0 : u ≠ 0 := right_ne_zero_of_mul ht
        have ha1 : a ≠ 1 := by
          rintro rfl
          exact hxy (by ring)
        have hq : (w - 1) * (w - a) * (a - 1) + u ^ 2 * a * w = 0 := by
          apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hy) ha0) hw0)
          linear_combination -h
        have hw : w ^ 2 - B a u * w + a = 0 := by
          apply mul_left_cancel₀ (sub_ne_zero.mpr ha1)
          linear_combination hq - w * hB a u ha1
        refine ⟨y, a, u, 2 * w - B a u, hy, ha0, ha1, hu0, ?_, ?_, rfl, ?_, rfl⟩
        · linear_combination 4 * hw
        · ring
        · ring
    · rintro (⟨hp, ht⟩ | ⟨s, a, u, d, _, _, ha1, _, hd, hx, hy, hz, ht⟩)
      · unfold Solutions
        rw [ht]
        linear_combination hp
      · have hw : ((B a u + d) / 2) ^ 2 - B a u * ((B a u + d) / 2) + a = 0 := by
          linear_combination (1 / 4) * hd
        unfold Solutions
        rw [ht, hx, hy, hz]
        linear_combination (-s ^ 6 * a * ((B a u + d) / 2) * (a - 1)) * hw
          + (-s ^ 6 * a * ((B a u + d) / 2) ^ 2) * hB a u ha1
  · intro u x y z h hxyz
    obtain ⟨hxy', hz⟩ := mul_ne_zero_iff.mp hxyz
    obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hxy'
    unfold Level at h ⊢
    refine ⟨?_, ?_, ?_⟩
    · apply mul_left_cancel₀ (pow_ne_zero 2 hx)
      linear_combination (y * z) * h
        + ((y - z) * (z * x + y * x - y * z / x * x - y * z) - u ^ 2 * x * y * z)
          * div_mul_cancel₀ (y * z) hx
    · apply mul_left_cancel₀ (pow_ne_zero 2 hy)
      linear_combination (x * z) * h
        + ((z - x) * (x * y + z * y - z * x / y * y - z * x) - u ^ 2 * x * y * z)
          * div_mul_cancel₀ (z * x) hy
    · apply mul_left_cancel₀ (pow_ne_zero 2 hz)
      linear_combination (x * y) * h
        + ((x - y) * (y * z + x * z - x * y / z * z - x * y) - u ^ 2 * x * y * z)
          * div_mul_cancel₀ (x * y) hz
  · constructor
    · have hinj : Function.Injective (fun p : Point => (p.x, p.y, p.z, p.t)) := by
        rintro ⟨x, y, z, t, _, _⟩ ⟨x', y', z', t', _, _⟩ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        rfl
      have : Countable Point := hinj.countable
      exact Function.Surjective.countable (f := Quot.mk (Relation.EqvGen Step)) Quot.mk_surjective
    · have hU : ∀ p q : Point, Relation.EqvGen Step p q → p.u = q.u := by
        intro p q hpq
        induction hpq with
        | rel _ _ h => exact h.1
        | refl => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
      have hex : ∀ k : ℕ, ∃ p : Point, p.u = (k : ℚ) + 2 := by
        intro k
        have hk : (0 : ℚ) ≤ k := Nat.cast_nonneg k
        exact P3 _ (by positivity) (by intro h; linarith) (by intro h; linarith)
      choose pt hpt using hex
      refine Infinite.of_injective
        (fun k : ℕ => (Quot.mk (Relation.EqvGen Step) (pt k) : Lattices)) ?_
      intro k l hkl
      have h2 : (pt k).u = (pt l).u := congrArg (Quot.lift Point.u hU) hkl
      rw [hpt, hpt] at h2
      exact Nat.cast_injective (add_right_cancel h2)
  · intro x y z t h ht
    obtain ⟨hx, hy, hz, hyz, hzx, hxy⟩ := hnz x y z t h ht
    unfold Solutions at h
    dsimp only
    have e1 : -y * (z - x) / (y - z) * (y - z) = -y * (z - x) := div_mul_cancel₀ _ hyz
    have e2 : t / (x * (y - z)) * (x * (y - z)) = t := div_mul_cancel₀ _ (mul_ne_zero hx hyz)
    generalize -y * (z - x) / (y - z) = zp at e1 ⊢
    generalize t / (x * (y - z)) = v at e2 ⊢
    have hyx : y - x ≠ 0 := fun h0 => hxy (by linear_combination -h0)
    have hzp : zp ≠ 0 := by
      rintro rfl
      exact mul_ne_zero (neg_ne_zero.mpr hy) hzx (by linear_combination -e1)
    have f1 : (y - zp) * (y - z) = y * (y - x) := by linear_combination -e1
    have f2 : (zp - x) * (y - z) = z * (x - y) := by linear_combination e1
    have hyzp : y - zp ≠ 0 := by
      intro h0
      exact mul_ne_zero hy hyx (by linear_combination -f1 + (y - z) * h0)
    have hv : v ≠ 0 := by
      rintro rfl
      exact ht (by linear_combination -e2)
    refine ⟨?_, ?_, ?_⟩
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hzp) (mul_ne_zero (mul_ne_zero hx hyzp) hv)
    · unfold Solutions
      apply mul_left_cancel₀ (pow_ne_zero 4 hyz)
      calc (y - z) ^ 4 * (x * (y - zp) * y * (zp - x) * zp * (x - y))
          = x * y * (x - y) * ((y - zp) * (y - z)) * ((zp - x) * (y - z)) * (zp * (y - z))
            * (y - z) := by ring
        _ = x * y * (x - y) * (y * (y - x)) * (z * (x - y)) * (-y * (z - x)) * (y - z) := by
            rw [f1, f2, e1]
        _ = (y * (y - x)) ^ 2 * t ^ 2 := by linear_combination (y ^ 2 * (y - x) ^ 2) * h
        _ = ((y - zp) * (y - z)) ^ 2 * (v * (x * (y - z))) ^ 2 := by rw [f1, e2]
        _ = (y - z) ^ 4 * (x * (y - zp) * v) ^ 2 := by ring
    · rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero (mul_ne_zero hx hy) hzp)
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hx hy) hz) (mul_ne_zero hyz hzx))]
      apply mul_left_cancel₀ hyz
      linear_combination (x * y * z * (z - x) * (v * (x * (y - z)))) * f1
        + (x * y * z * (z - x) * y * (y - x)) * e2 - (t * (x - y) * z * x * y) * e1
