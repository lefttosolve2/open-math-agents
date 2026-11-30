import OMAStatements.S_mo_378880
import Mathlib

/-- The order simplex -1 <= x0 <= x1 <= x2 <= 1. -/
def OMA.mo378880_O : Set (Fin 3 → ℝ) := {x | -1 ≤ x 0 ∧ x 0 ≤ x 1 ∧ x 1 ≤ x 2 ∧ x 2 ≤ 1}

theorem OMA.mo378880_convO : Convex ℝ OMA.mo378880_O := by
  intro x hx y hy a b ha hb hab
  simp only [OMA.mo378880_O, Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  obtain ⟨x1, x2, x3, x4⟩ := hx
  obtain ⟨y1, y2, y3, y4⟩ := hy
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left x1 ha, mul_le_mul_of_nonneg_left y1 hb]
  · nlinarith [mul_le_mul_of_nonneg_left x2 ha, mul_le_mul_of_nonneg_left y2 hb]
  · nlinarith [mul_le_mul_of_nonneg_left x3 ha, mul_le_mul_of_nonneg_left y3 hb]
  · nlinarith [mul_le_mul_of_nonneg_left x4 ha, mul_le_mul_of_nonneg_left y4 hb]

theorem OMA.mo378880_convH : Convex ℝ {x : Fin 3 → ℝ | x 0 + x 1 + x 2 = 0} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_setOf_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  linear_combination a * hx + b * hy

theorem OMA.mo378880_hull :
    convexHull ℝ (Set.range OMA.S_mo_378880.vert) = OMA.mo378880_O := by
  apply Set.Subset.antisymm
  · apply convexHull_min _ OMA.mo378880_convO
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [OMA.S_mo_378880.vert, OMA.mo378880_O] <;> norm_num
  · intro x hx
    obtain ⟨h1, h2, h3, h4⟩ := hx
    let w : Fin 4 → ℝ := ![(1 + x 0) / 2, (x 1 - x 0) / 2, (x 2 - x 1) / 2, (1 - x 2) / 2]
    have hx : x = ∑ i, w i • OMA.S_mo_378880.vert i := by
      funext k
      fin_cases k <;> simp [w, Fin.sum_univ_four, OMA.S_mo_378880.vert] <;> ring
    rw [hx]
    apply (convex_convexHull ℝ _).sum_mem
    · intro i _
      fin_cases i <;> simp [w] <;> linarith
    · simp [w, Fin.sum_univ_four]
      ring
    · intro i _
      exact subset_convexHull ℝ _ (Set.mem_range_self i)

theorem OMA.solution : type_of% @OMA.S_mo_378880.main := by
  unfold OMA.S_mo_378880.P2
  rw [OMA.mo378880_hull]
  let q : Fin 4 → Fin 3 → ℝ :=
    ![![-1, 0, 1], ![-1, 1 / 2, 1 / 2], ![-1 / 2, -1 / 2, 1], ![0, 0, 0]]
  have hQ : ({![-1, 0, 1], ![-1, 1 / 2, 1 / 2], ![-1 / 2, -1 / 2, 1], ![0, 0, 0]} :
      Set (Fin 3 → ℝ)) = Set.range q := by
    ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  rw [hQ]
  apply Set.Subset.antisymm
  · rintro x ⟨⟨h1, h2, h3, h4⟩, hH⟩
    have hH' : x 0 + x 1 + x 2 = 0 := hH
    have mem : ∀ w : Fin 4 → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
        ∑ i, w i • q i ∈ convexHull ℝ (Set.range q) := by
      intro w hw hs
      exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw i) hs
        (fun i _ => subset_convexHull ℝ _ (Set.mem_range_self i))
    rcases le_total 0 (x 1) with hx1 | hx1
    · let w : Fin 4 → ℝ := ![x 0 + 2 * x 2, 2 * x 1, 0, 1 + x 0]
      have hx : x = ∑ i, w i • q i := by
        funext k
        fin_cases k <;> simp [w, Fin.sum_univ_four, q] <;> linarith
      rw [hx]
      apply mem
      · intro i
        fin_cases i <;> simp [w] <;> linarith
      · simp [w, Fin.sum_univ_four]
        linarith
    · let w : Fin 4 → ℝ := ![-2 * x 0 - x 2, 0, -2 * x 1, 1 - x 2]
      have hx : x = ∑ i, w i • q i := by
        funext k
        fin_cases k <;> simp [w, Fin.sum_univ_four, q] <;> linarith
      rw [hx]
      apply mem
      · intro i
        fin_cases i <;> simp [w] <;> linarith
      · simp [w, Fin.sum_univ_four]
        linarith
  · apply convexHull_min _ (OMA.mo378880_convO.inter OMA.mo378880_convH)
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [q, OMA.mo378880_O] <;> norm_num
