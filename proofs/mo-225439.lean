import OMAStatements.S_mo_225439

open Set Matrix OMA.S_mo_225439
open scoped BigOperators

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_225439.main) := by
  classical
  intro claim
  let p : Fin 3 → ℝ := ![2 / 3, 1 / 3, 0]
  let S : Finset (Fin 3 → ℝ) := {p, Pi.single 0 1, Pi.single 2 1}
  let H := convexHull ℝ (S : Set (Fin 3 → ℝ))
  have hsim : H ⊆ stdSimplex ℝ (Fin 3) := convexHull_min (by
    rintro z hz; rcases (by simpa [S] using hz : z = p ∨ z = Pi.single 0 1 ∨ z = Pi.single 2 1) with rfl | rfl | rfl
    · exact ⟨fun i => by fin_cases i <;> norm_num [p], by norm_num [p, Fin.sum_univ_three]⟩
    · exact single_mem_stdSimplex ℝ 0
    · exact single_mem_stdSimplex ℝ 2) (convex_stdSimplex ℝ (Fin 3))
  have hK : H ⊆ {z | z 1 ≤ 1 / 3 ∧ 2 * z 1 ≤ z 0} := convexHull_min
    (by rintro z hz; rcases (by simpa [S] using hz : z = p ∨ z = Pi.single 0 1 ∨ z = Pi.single 2 1) with rfl | rfl | rfl <;>
          norm_num [p, Pi.single_apply])
    fun x hx y hy a b ha hb hab => by
      change x 1 ≤ 1 / 3 ∧ 2 * x 1 ≤ x 0 at hx
      change y 1 ≤ 1 / 3 ∧ 2 * y 1 ≤ y 0 at hy
      change a * x 1 + b * y 1 ≤ 1 / 3 ∧ 2 * (a * x 1 + b * y 1) ≤ a * x 0 + b * y 0
      exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
  have uniq (x) (hx : x ∈ H) (h1 : x 1 = 1 / 3) : x = p := by
    obtain ⟨hn, hs⟩ := hsim hx; rw [Fin.sum_univ_three] at hs
    have h2 := (hK hx).2
    ext i; fin_cases i <;> dsimp [p] <;> linarith [hn 0, hn 1, hn 2]
  have hex : p ∈ H.extremePoints ℝ := mem_extremePoints.2 ⟨subset_convexHull ℝ _ (by simp [S]),
    fun x hx y hy ⟨a, b, ha, hb, hab, heq⟩ => by
      have hz : a * x 1 + b * y 1 = 1 / 3 := by simpa [p] using congrFun heq 1
      exact ⟨uniq x hx (by nlinarith [(hK hx).1, (hK hy).1]), uniq y hy (by nlinarith [(hK hx).1, (hK hy).1])⟩⟩
  rcases claim 3 S hsim p hex with h | h <;>
    [have h := h (Pi.single 0 1) (subset_convexHull ℝ _ (by simp [S]));
     have h := h (Pi.single 2 1) (subset_convexHull ℝ _ (by simp [S]))] <;>
    norm_num [dotProduct, p, Pi.single_apply, Fin.sum_univ_three] at h
