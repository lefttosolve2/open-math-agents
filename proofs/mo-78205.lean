import OMAStatements.S_mo_78205
import Mathlib

/-!
Expanding the squares gives `∑ a j (axis i j - c j) ^ 2 = a i x i ^ 2 - 2 a i c i x i + ∑ a j c j ^ 2`.
So the two systems correspond under `b j = -a j c j` and `s = r - ∑ a j c j ^ 2`. In the converse
direction `r` is the common value of the sums, which is positive because the normals are unit
vectors and so some `t i u i j` is nonzero.
-/

private lemma sum_axis {n : ℕ} (x a c : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    ∑ j, a j * (OMA.S_mo_78205.axis x i j - c j) ^ 2 =
      a i * x i ^ 2 - 2 * (a i * c i) * x i + ∑ j, a j * c j ^ 2 := by
  have hterm : ∀ j, a j * (OMA.S_mo_78205.axis x i j - c j) ^ 2 =
      (if j = i then a j * x i ^ 2 - 2 * (a j * c j) * x i else 0) + a j * c j ^ 2 := by
    intro j
    unfold OMA.S_mo_78205.axis
    split_ifs <;> ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ i)]

theorem OMA.solution : type_of% @OMA.S_mo_78205.main := by
  intro n x u _ hu
  constructor
  · rintro ⟨a, c, t, r, _, ha, h⟩
    refine ⟨a, fun j => -(a j * c j), t, r - ∑ j, a j * c j ^ 2, ha,
      fun i => ⟨(h i).1, ?_, fun j => ?_⟩⟩
    · change a i * x i ^ 2 + 2 * (-(a i * c i)) * x i = r - ∑ j, a j * c j ^ 2
      have h1 := sum_axis x a c i
      have h2 := (h i).2.1
      linarith
    · change a j * OMA.S_mo_78205.axis x i j + -(a j * c j) = t i * u i j
      have h3 := (h i).2.2 j
      linarith
  · rintro ⟨a, b, t, s, ha, h⟩
    have hc : ∀ j, a j * (-b j / a j) = -b j := fun j => by
      rw [mul_comm]
      exact (eq_div_iff (ha j).ne').mp rfl
    have hrel : ∀ i j, a j * (OMA.S_mo_78205.axis x i j - -b j / a j) = t i * u i j := by
      intro i j
      have h3 := (h i).2.2 j
      have h4 := hc j
      linarith
    have hsum : ∀ i, ∑ j, a j * (OMA.S_mo_78205.axis x i j - -b j / a j) ^ 2 =
        s + ∑ j, a j * (-b j / a j) ^ 2 := by
      intro i
      have h1 := sum_axis x a (fun j => -b j / a j) i
      have h2 := (h i).2.1
      have h4 := hc i
      rw [h1, h4]
      linarith
    refine ⟨a, fun j => -b j / a j, t, s + ∑ j, a j * (-b j / a j) ^ 2, ?_, ha,
      fun i => ⟨(h i).1, hsum i, hrel i⟩⟩
    rw [← hsum 0]
    obtain ⟨j0, hj0⟩ : ∃ j, u 0 j ≠ 0 := by
      by_contra hcon
      have hall : ∀ j, u 0 j = 0 := fun j => by_contra fun hne => hcon ⟨j, hne⟩
      have h0 : ∑ j, u 0 j ^ 2 = 0 := Finset.sum_eq_zero fun j _ => by
        rw [hall j]
        ring
      rw [hu 0] at h0
      exact one_ne_zero h0
    refine Finset.sum_pos' (fun j _ => mul_nonneg (ha j).le (sq_nonneg _))
      ⟨j0, Finset.mem_univ j0, ?_⟩
    have h5 : a j0 * (OMA.S_mo_78205.axis x 0 j0 - -b j0 / a j0) ≠ 0 := by
      rw [hrel 0 j0]
      exact mul_ne_zero (h 0).1.ne' hj0
    have h6 : OMA.S_mo_78205.axis x 0 j0 - -b j0 / a j0 ≠ 0 := right_ne_zero_of_mul h5
    exact mul_pos (ha j0) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h6)))
