import OMAStatements.S_mo_143083
import Mathlib

/-!
Splitting a symmetric matrix P into its strict upper part U, its transpose and its diagonal,
period A P = sum of (A i j + A j i) * U i j plus sum of A i i * P i i, which is even under the
hypothesis. Conversely, testing on elementary symmetric matrices recovers A i j + A j i.
-/

theorem OMA.solution : type_of% @OMA.S_mo_143083.main := by
  intro n A
  have K : ∀ i j : Fin n, OMA.S_mo_143083.period A (fun a b => (Pi.single i (1 : ℤ) : Fin n → ℤ) a * (Pi.single j (1 : ℤ) : Fin n → ℤ) b
      + (Pi.single j (1 : ℤ) : Fin n → ℤ) a * (Pi.single i (1 : ℤ) : Fin n → ℤ) b) = A i j + A j i := by
    intro i j
    simp [OMA.S_mo_143083.period, Pi.single_apply, mul_add, Finset.sum_add_distrib]
  have E : ∀ P : Fin n → Fin n → ℤ, (∀ i j, P i j = P j i) → (∀ i, 2 ∣ P i i) →
      (∀ i j, i ≠ j → 2 ∣ A i j + A j i) → 2 ∣ OMA.S_mo_143083.period A P := by
    intro P hs hd hQ
    have hP : ∀ i j, A i j * P i j = (A i j * (if i < j then P i j else 0)
        + A i j * (if j < i then P j i else 0)) + A i j * (if i = j then P i j else 0) := by
      intro i j
      rcases lt_trichotomy i j with h | h | h
      · rw [if_pos h, if_neg (not_lt.mpr h.le), if_neg h.ne]
        ring
      · subst h
        rw [if_neg (lt_irrefl _), if_pos rfl]
        ring
      · rw [if_neg (not_lt.mpr h.le), if_pos h, if_neg h.ne', hs i j]
        ring
    have h2 : ∑ i, ∑ j, A i j * (if j < i then P j i else 0)
        = ∑ i, ∑ j, A j i * (if i < j then P i j else 0) := Finset.sum_comm
    have h3 : OMA.S_mo_143083.period A P = ∑ i, ∑ j, ((A i j * (if i < j then P i j else 0)
        + A i j * (if j < i then P j i else 0)) + A i j * (if i = j then P i j else 0)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hP i j
    have h4 : OMA.S_mo_143083.period A P = ∑ i, ∑ j, (A i j + A j i) * (if i < j then P i j else 0)
        + ∑ i, ∑ j, A i j * (if i = j then P i j else 0) := by
      rw [h3]
      simp only [Finset.sum_add_distrib, h2, add_mul]
    rw [h4]
    refine dvd_add (Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ => ?_)
      (Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ => ?_)
    · split_ifs with h
      · exact dvd_mul_of_dvd_left (hQ i j h.ne) _
      · rw [mul_zero]
        exact dvd_zero 2
    · split_ifs with h
      · subst h
        exact dvd_mul_of_dvd_right (hd i) _
      · rw [mul_zero]
        exact dvd_zero 2
  refine ⟨⟨fun h i j _ => ?_, fun hQ P hs hd => E P hs hd hQ⟩,
    ⟨fun h i j _ => ?_, fun hQ u v => E _ (fun a b => by ring)
      (fun a => Dvd.intro (u a * v a) (by ring)) hQ⟩⟩
  · have := h (fun a b => (Pi.single i (1 : ℤ) : Fin n → ℤ) a * (Pi.single j (1 : ℤ) : Fin n → ℤ) b + (Pi.single j (1 : ℤ) : Fin n → ℤ) a * (Pi.single i (1 : ℤ) : Fin n → ℤ) b)
      (fun a b => by ring) (fun a => Dvd.intro ((Pi.single i (1 : ℤ) : Fin n → ℤ) a * (Pi.single j (1 : ℤ) : Fin n → ℤ) a) (by ring))
    rwa [K i j] at this
  · have := h (Pi.single i 1) (Pi.single j 1)
    rwa [K i j] at this
