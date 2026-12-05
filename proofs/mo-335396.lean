import OMAStatements.S_mo_335396
import Mathlib

/-!
The symbol identity D = q * h is a termwise ring identity. Hence the quadratic form
sum h * D equals q(xi) times the sum of squares of h, which is positive for all nonzero xi, h
exactly when q is positive definite, i.e. all signs are 1. With signs of both kinds,
e_i + e_j is a nonzero null vector.
-/

theorem OMA.solution : type_of% @OMA.S_mo_335396.main := by
  intro n ε hε q R W D
  have hD : ∀ ξ h i j, D ξ h i j = q ξ * h i j := by
    intro ξ h i j
    show (∑ k, ε k * (ξ k ^ 2 * h i j + ξ i * ξ j * h k k - ξ i * ξ k * h k j -
        ξ j * ξ k * h k i)) + ξ i * (∑ k, ε k * (ξ k * h k j - (1/2 : ℝ) * ξ j * h k k)) +
        ξ j * (∑ k, ε k * (ξ k * h k i - (1/2 : ℝ) * ξ i * h k k)) =
        (∑ k, ε k * ξ k ^ 2) * h i j
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hS : ∀ ξ h, ∑ i, ∑ j, h i j * D ξ h i j = q ξ * ∑ i, ∑ j, h i j ^ 2 := by
    intro ξ h
    simp only [hD, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  refine ⟨hD, ⟨fun H i => ?_, fun hall ξ hξ h _ hh => ?_⟩, ?_⟩
  · by_contra hne
    have hi : ε i = -1 := (hε i).resolve_left hne
    have hξ0 : (Pi.single i 1 : Fin n → ℝ) ≠ 0 := fun h => by
      have := congrFun h i
      simp at this
    have hsym : ∀ a b, (fun a b => if a = i ∧ b = i then (1 : ℝ) else 0) a b =
        (fun a b => if a = i ∧ b = i then (1 : ℝ) else 0) b a := fun a b => by
      simp only [and_comm]
    have hne : (fun a b => if a = i ∧ b = i then (1 : ℝ) else 0) ≠ 0 := fun h => by
      have := congrFun (congrFun h i) i
      simp at this
    have hq : q (Pi.single i 1) = -1 := by
      show ∑ k, ε k * (Pi.single i 1 : Fin n → ℝ) k ^ 2 = -1
      rw [Fintype.sum_eq_single i (fun k hk => by rw [Pi.single_eq_of_ne hk]; ring),
        Pi.single_eq_same, hi]
      ring
    have hsum : ∑ a : Fin n, ∑ b : Fin n, (if a = i ∧ b = i then (1 : ℝ) else 0) ^ 2 = 1 := by
      rw [Fintype.sum_eq_single i (fun b hb => Finset.sum_eq_zero fun c _ => by simp [hb]),
        Fintype.sum_eq_single i (fun c hc => by simp [hc])]
      simp
    have key := H (Pi.single i 1) hξ0 (fun a b => if a = i ∧ b = i then (1 : ℝ) else 0) hsym hne
    rw [hS, hq, hsum] at key
    linarith
  · rw [hS]
    apply mul_pos
    · obtain ⟨k, hk⟩ := Function.ne_iff.mp hξ
      have hk' : ξ k ≠ 0 := hk
      show 0 < ∑ k, ε k * ξ k ^ 2
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun k => ε k * ξ k ^ 2)
        (fun i _ => by rw [hall i, one_mul]; exact sq_nonneg _) (Finset.mem_univ k))
      show 0 < ε k * ξ k ^ 2
      rw [hall k, one_mul]
      exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hk'))
    · obtain ⟨a, ha⟩ := Function.ne_iff.mp hh
      obtain ⟨b, hb⟩ := Function.ne_iff.mp ha
      have hb' : h a b ≠ 0 := hb
      exact lt_of_lt_of_le (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hb')))
        ((Finset.single_le_sum (f := fun j => h a j ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ b)).trans
        (Finset.single_le_sum (f := fun i => ∑ j, h i j ^ 2)
          (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ a)))
  · rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hij : i ≠ j := fun h => by
      rw [h, hj] at hi
      norm_num at hi
    refine ⟨Pi.single i 1 + Pi.single j 1, fun h => ?_, ?_⟩
    · have := congrFun h i
      rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij] at this
      norm_num at this
    · show ∑ k, ε k * ((Pi.single i 1 + Pi.single j 1 : Fin n → ℝ)) k ^ 2 = 0
      rw [Fintype.sum_eq_add i j hij (fun k hk => by
          rw [Pi.add_apply, Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2]; ring),
        Pi.add_apply, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_same,
        Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hij.symm, hi, hj]
      ring
