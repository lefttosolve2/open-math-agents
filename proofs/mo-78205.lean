import OMAStatements.S_mo_78205
import Mathlib

open OMA.S_mo_78205 in
-- Expanding the weighted square sum at an axis point.
theorem OMA.key_sum {n : ℕ} (x a c : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    ∑ j, a j * (axis x i j - c j) ^ 2
      = a i * x i ^ 2 - 2 * a i * c i * x i + ∑ j, a j * c j ^ 2 := by
  have h : ∀ j, a j * (axis x i j - c j) ^ 2
      = a j * c j ^ 2 + (if j = i then a i * x i ^ 2 - 2 * a i * c i * x i else 0) := by
    intro j
    unfold axis
    by_cases hj : j = i
    · subst hj; simp; ring
    · simp [hj]
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp
  ring

open OMA.S_mo_78205 in
-- Substitution b = -a c, s = r - sum a c^2 in one direction, c = -b / a in the other.
theorem OMA.solution : type_of% @OMA.S_mo_78205.main := by
  intro n x u hx hu
  constructor
  · rintro ⟨a, c, t, r, hr, ha, h⟩
    refine ⟨a, fun j => -(a j * c j), t, r - ∑ j, a j * c j ^ 2, ha, fun i => ?_⟩
    obtain ⟨ht, hsum, hui⟩ := h i
    rw [OMA.key_sum] at hsum
    refine ⟨ht, by linarith, fun j => ?_⟩
    have := hui j
    linarith
  · rintro ⟨a, b, t, s, ha, h⟩
    have hc : ∀ j, a j * (-b j / a j) = -b j := fun j => by
      have := (ha j).ne'
      field_simp
    have hui : ∀ i j, a j * (axis x i j - (-b j / a j)) = t i * u i j := by
      intro i j
      have := (h i).2.2 j
      rw [mul_sub, hc]; linarith
    have hsum : ∀ i, ∑ j, a j * (axis x i j - (-b j / a j)) ^ 2
        = s + ∑ j, a j * (-b j / a j) ^ 2 := by
      intro i
      rw [OMA.key_sum]
      have h1 := (h i).2.1
      have h2 : 2 * a i * (-b i / a i) * x i = -2 * b i * x i := by
        rw [show 2 * a i * (-b i / a i) * x i = 2 * (a i * (-b i / a i)) * x i by ring, hc i]
        ring
      linarith
    refine ⟨a, fun j => -b j / a j, t, s + ∑ j, a j * (-b j / a j) ^ 2, ?_, ha, fun i => ?_⟩
    · rw [← hsum 0]
      have hterm : ∀ j, a j * (axis x 0 j - (-b j / a j)) ^ 2 = (t 0 * u 0 j) ^ 2 / a j := by
        intro j
        rw [← hui 0 j]
        have := (ha j).ne'
        field_simp
      rw [Finset.sum_congr rfl (fun j _ => hterm j)]
      have hex : ∃ j, u 0 j ≠ 0 := by
        by_contra hall
        push_neg at hall
        have := hu 0
        simp [hall] at this
      obtain ⟨j0, hj0⟩ := hex
      apply Finset.sum_pos'
      · intro j _
        have := ha j
        positivity
      · refine ⟨j0, Finset.mem_univ _, ?_⟩
        have := ha j0
        have ht0 := (h 0).1
        have : 0 < (t 0 * u 0 j0) ^ 2 := by positivity
        positivity
    · exact ⟨(h i).1, hsum i, fun j => hui i j⟩
