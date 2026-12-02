import OMAStatements.S_mo_378880
import Mathlib

open OMA.S_mo_378880 in
theorem OMA.solution : type_of% @OMA.S_mo_378880.main := by
  set W : Set (Fin 3 → ℝ) := {![-1, 0, 1], ![-1, 1 / 2, 1 / 2], ![-1 / 2, -1 / 2, 1], ![0, 0, 0]} with hW
  set Q : Set (Fin 3 → ℝ) := {x | -1 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ 1} with hQ
  have hQconv : Convex ℝ Q := by
    intro x hx y hy a b ha hb hab
    simp only [hQ, Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    obtain ⟨x1, x2, x3, x4⟩ := hx
    obtain ⟨y1, y2, y3, y4⟩ := hy
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  have hvQ : Set.range vert ⊆ Q := by
    rintro _ ⟨i, rfl⟩
    simp only [hQ, Set.mem_setOf_eq, vert]
    fin_cases i <;> simp <;> norm_num
  have hplane : Convex ℝ {x : Fin 3 → ℝ | x 0 + x 1 + x 2 = 0} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
    linear_combination a * hx + b * hy
  have hWsub : ∀ w ∈ W, w ∈ convexHull ℝ W := fun w hw => subset_convexHull ℝ W hw
  apply Set.Subset.antisymm
  · rintro x ⟨hx, hx0⟩
    have hxQ := convexHull_min hvQ hQconv hx
    simp only [hQ, Set.mem_setOf_eq] at hxQ
    simp only [Set.mem_setOf_eq] at hx0
    obtain ⟨q1, q2, q3, q4⟩ := hxQ
    set l0 := (x 0 + 1) / 2
    set l1 := (x 1 - x 0) / 2
    set l2 := (x 2 - x 1) / 2
    set l3 := (1 - x 2) / 2
    have e0 : l0 = (x 0 + 1) / 2 := rfl
    have e1 : l1 = (x 1 - x 0) / 2 := rfl
    have e2 : l2 = (x 2 - x 1) / 2 := rfl
    have e3 : l3 = (1 - x 2) / 2 := rfl
    let p : Fin 4 → (Fin 3 → ℝ) := ![![-1, 0, 1], ![-1, 1 / 2, 1 / 2], ![-1 / 2, -1 / 2, 1], ![0, 0, 0]]
    have hp : ∀ i, p i ∈ convexHull ℝ W := by
      intro i
      apply hWsub
      fin_cases i <;> simp [p, hW]
    have key : ∀ μ : Fin 4 → ℝ, (∀ i, 0 ≤ μ i) → ∑ i, μ i = 1 →
        (∀ k : Fin 3, ∑ i, μ i * p i k = x k) → x ∈ convexHull ℝ W := by
      intro μ hμ hsum hcoord
      have hmem := (convex_convexHull ℝ W).sum_mem (t := Finset.univ) (fun i _ => hμ i) hsum
        (fun i _ => hp i)
      convert hmem using 1
      funext k
      rw [← hcoord k, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
    rcases le_or_gt (3 * l0) l2 with h | h
    · refine key ![2 * (l2 - 3 * l0), 4 * l3, 4 * l0, 0] ?_ ?_ ?_
      · intro i
        fin_cases i <;> simp <;> linarith [e0, e1, e2, e3]
      · simp [Fin.sum_univ_four]
        linarith [e0, e1, e2, e3]
      · intro k
        fin_cases k <;> simp [Fin.sum_univ_four, p] <;> linarith [e0, e1, e2, e3]
    · refine key ![0, 4 * l1 / 3, 4 * l2 / 3, 2 * (3 * l0 - l2) / 3] ?_ ?_ ?_
      · intro i
        fin_cases i <;> simp <;> linarith [e0, e1, e2, e3]
      · simp [Fin.sum_univ_four]
        linarith [e0, e1, e2, e3]
      · intro k
        fin_cases k <;> simp [Fin.sum_univ_four, p] <;> linarith [e0, e1, e2, e3]
  · apply convexHull_min _ ((convex_convexHull ℝ _).inter hplane)
    have hv : ∀ i, vert i ∈ convexHull ℝ (Set.range vert) := fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
    have comb : ∀ (i j : Fin 4) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
        a • vert i + b • vert j ∈ convexHull ℝ (Set.range vert) :=
      fun i j a b ha hb hab => convex_convexHull ℝ _ (hv i) (hv j) ha hb hab
    intro w hw
    simp only [hW, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
    refine ⟨?_, ?_⟩
    · rcases hw with rfl | rfl | rfl | rfl
      · convert comb 1 2 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) using 1
        funext k
        fin_cases k <;> simp [vert] <;> norm_num
      · convert comb 1 3 (3 / 4) (1 / 4) (by norm_num) (by norm_num) (by norm_num) using 1
        funext k
        fin_cases k <;> simp [vert] <;> norm_num
      · convert comb 0 2 (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num) using 1
        funext k
        fin_cases k <;> simp [vert] <;> norm_num
      · convert comb 0 3 (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) using 1
        funext k
        fin_cases k <;> simp [vert] <;> norm_num
    · rcases hw with rfl | rfl | rfl | rfl <;> simp <;> norm_num
