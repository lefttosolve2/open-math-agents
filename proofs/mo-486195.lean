import OMAStatements.S_mo_486195
import Mathlib

-- Problem: Is it ever decidable if a finite set of identities implies a non-reflexive identity?
-- Upstream: formal-conjectures statements/mo-486195.lean:0 (declaration OMA.S_mo_486195.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_486195.main := by
  intro R _ h x y
  have cube : ∀ a : R, a * a * a = a := fun a => by rw [← pow_three']; exact h a
  have nil : ∀ n : R, n * n = 0 → n = 0 := by
    intro n hn
    rw [← cube n, hn, zero_mul]
  have idem : ∀ e : R, e * e = e → ∀ z : R, e * z = z * e := by
    intro e he z
    have h1 : e * z - e * z * e = 0 := nil _ (by
      calc (e * z - e * z * e) * (e * z - e * z * e)
          = e * z * (e * z) - e * z * (e * z) * e - e * z * (e * e) * z
              + e * z * (e * e) * z * e := by noncomm_ring
        _ = 0 := by rw [he]; noncomm_ring)
    have h2 : z * e - e * z * e = 0 := nil _ (by
      calc (z * e - e * z * e) * (z * e - e * z * e)
          = z * e * (z * e) - z * (e * e) * z * e - e * z * e * (z * e)
              + e * z * (e * e) * z * e := by noncomm_ring
        _ = 0 := by rw [he]; noncomm_ring)
    rw [sub_eq_zero] at h1 h2
    rw [h1, h2]
  have sq_central : ∀ a z : R, a * a * z = z * (a * a) := fun a z =>
    idem (a * a) (by rw [show a * a * (a * a) = a * a * a * a by noncomm_ring, cube]) z
  have two : ∀ a z : R, (a + a) * z = z * (a + a) := by
    intro a z
    have e : (a + a) * z = (a + 1) * (a + 1) * z - a * a * z - z := by noncomm_ring
    rw [e, sq_central (a + 1) z, sq_central a z]
    noncomm_ring
  have three : ∀ a z : R, (a + a + a) * z = z * (a + a + a) := by
    intro a z
    have yy : (a * a + a) * (a * a + a) = (a * a + a) + (a * a + a) := by
      calc (a * a + a) * (a * a + a) = a * a * a * a + a * a * a + a * a * a + a * a := by
            noncomm_ring
        _ = (a * a + a) + (a * a + a) := by rw [cube]; abel
    have h4 : ((a * a + a) + (a * a + a)) + ((a * a + a) + (a * a + a)) = a * a + a := by
      have hc := h (a * a + a)
      rw [pow_three', yy, add_mul, yy] at hc
      exact hc
    have t3 : (a * a + a) + (a * a + a) + (a * a + a) = 0 := by
      have h5 : (a * a + a) + (a * a + a) + (a * a + a)
          = ((a * a + a) + (a * a + a)) + ((a * a + a) + (a * a + a)) - (a * a + a) := by abel
      rw [h5, h4, sub_self]
    have e : a + a + a = -(a * a + a * a + a * a) := by
      rw [eq_neg_iff_add_eq_zero, ← t3]
      abel
    have e2 : (a + a + a) * z = -(a * a * z + a * a * z + a * a * z) := by
      rw [e]; noncomm_ring
    rw [e2, sq_central a z, e]
    noncomm_ring
  calc x * y = (x + x + x) * y - (x + x) * y := by noncomm_ring
    _ = y * (x + x + x) - y * (x + x) := by rw [three x y, two x y]
    _ = y * x := by noncomm_ring

