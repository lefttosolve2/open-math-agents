import OMAStatements.S_mo_423623
import Mathlib

open OMA.S_mo_423623

private theorem in_axis_simplex {n : ℕ} (b s : ℝ) (y : Fin n → ℝ)
    (hy : ∀ i, 0 ≤ y i) (hys : ∑ i, y i ≤ 1) :
    (fun j => b + y j * s) ∈ convexHull ℝ (Set.range (vertices n b s)) := by
  classical
  let w : Option (Fin n) → ℝ := Option.elim' (1 - ∑ i, y i) y
  have h₀ : ∀ i ∈ (Finset.univ : Finset (Option (Fin n))), 0 ≤ w i := by
    intro i _
    cases i with
    | none => exact sub_nonneg.mpr hys
    | some i => exact hy i
  have h₁ : ∑ i, w i = 1 := by
    rw [Fintype.sum_option]; change (1 - ∑ i, y i) + ∑ i, y i = 1; ring
  have hm := (convex_convexHull ℝ (Set.range (vertices n b s))).sum_mem h₀ h₁
    (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i) :
      ∀ i ∈ (Finset.univ : Finset (Option (Fin n))), vertices n b s i ∈ convexHull ℝ (Set.range (vertices n b s)))
  convert hm using 1
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_option]
  change b + y j * s = (1 - ∑ i, y i) * b + ∑ i, y i * (b + if i = j then s else 0)
  simp [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, mul_ite]
  <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_423623.main := by
  intro n hn
  let r := (n : ℝ) / 2
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 < r := by dsimp [r]; linarith
  have hr1 : 1 ≤ r := by dsimp [r]; linarith
  change (∀ v j, |vertices n 0 r v j| ≤ r ∧ |vertices n 1 (-r) v j| ≤ r) ∧ _
  constructor
  · intro v j
    cases v with
    | none => simp [vertices, hr.le, hr1]
    | some i => by_cases h : i=j <;> simp [vertices,h,hr.le,hr1,abs_le] <;> linarith
  · intro x hx
    change x ∈ convexHull ℝ (Set.range (vertices n 0 r)) ∨ x ∈ convexHull ℝ (Set.range (vertices n 1 (-r)))
    by_cases h : ∑ i, x i ≤ r
    · left
      have hy : ∑ i, x i / r ≤ 1 := by rw [← Finset.sum_div]; exact (div_le_one hr).mpr h
      convert in_axis_simplex 0 r (fun i => x i / r) (fun i => div_nonneg (hx i).1 hr.le) hy using 1
      ext j; simp [ne_of_gt hr]
    · right
      have hh : ∑ i, (1 - x i) ≤ r := by
        rw [Finset.sum_sub_distrib]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; dsimp [r] at *; linarith
      have hy : ∑ i, (1 - x i) / r ≤ 1 := by rw [← Finset.sum_div]; exact (div_le_one hr).mpr hh
      convert in_axis_simplex 1 (-r) (fun i => (1 - x i) / r) (fun i => div_nonneg (sub_nonneg.mpr (hx i).2) hr.le) hy using 1
      ext j; field_simp [ne_of_gt hr] <;> ring
