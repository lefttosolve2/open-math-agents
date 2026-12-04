import OMAStatements.S_mo_468423
import Mathlib

private lemma sub_aux {F G : Type} [DivisionRing F] [DivisionRing G] (e : F ≃ G)
    (hm : ∀ x y, e (x * y) = e x * e y) (hi : ∀ x, e (1 - x) = 1 - e x)
    {x : F} (hx : x ≠ 0) (y : F) : e (x - y) = e x - e y := by
  let t := x⁻¹ * y
  have ht : x * t = y := by simp [t, ← mul_assoc, hx]
  calc
    e (x - y) = e (x * (1 - t)) := by rw [mul_sub, mul_one, ht]
    _ = e x - e y := by rw [hm, hi, mul_sub, mul_one, ← hm, ht]

theorem OMA.solution : type_of% @OMA.S_mo_468423.main := by
  intro F G _ _ e hm hi
  obtain ⟨a, ha⟩ := e.surjective 1
  have h1 := hm 1 a
  simp [ha] at h1
  have h0 := hi 1
  simp [h1] at h0
  have hn (y : F) : e (-y) = -e y := by
    obtain ⟨b, hb⟩ := e.surjective (e (-y) + e y)
    by_cases h : b = 0
    · rw [h, h0] at hb
      exact eq_neg_of_add_eq_zero_left hb.symm
    · have hs := sub_aux e hm hi h y
      rw [hb, add_sub_cancel_right] at hs
      have he := e.injective hs
      exfalso
      apply h
      calc
        b = (b - y) + y := (sub_add_cancel _ _).symm
        _ = 0 := by rw [he, neg_add_cancel]
  intro x y
  by_cases hx : x = 0
  · simp [hx, h0]
  · simpa [hn] using sub_aux e hm hi hx (-y)
