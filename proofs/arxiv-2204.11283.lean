import OMAStatements.S_arxiv_2204_11283
import Mathlib

/-!
# arXiv 2204.11283: closeness centrality times mean distance is at least `1`

Write `n` for the number of vertices and `D v = ∑_w d(v, w)` for the total distance of `v`. Then
`closeness G = (n - 1)/n · ∑_v 1/D v` and `meanDistance G = ∑_v D v / (n (n - 1))`, so their
product is `(∑_v D v)(∑_v 1/D v)/n²`. In a connected graph with at least two vertices every
`D v` is positive, and Cauchy–Schwarz with `√(D v)` and `1/√(D v)` gives
`n² ≤ (∑_v D v)(∑_v 1/D v)`.
-/

namespace OMA.P2204_11283

open OMA.S_arxiv_2204_11283 Finset

theorem main' : ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.Connected → 2 ≤ Fintype.card V → 1 ≤ closeness G * meanDistance G := by
  intro V _ G hG hcard
  classical
  have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hD : ∀ v : V, 0 < totalDistance G v := by
    intro v
    obtain ⟨w, hw⟩ : ∃ w : V, w ≠ v := by
      by_contra h
      push Not at h
      have : Fintype.card V ≤ 1 :=
        Fintype.card_le_one_iff.2 (fun a b => (h a).trans (h b).symm)
      omega
    unfold totalDistance
    have hpos : (0 : ℝ) < (G.dist v w : ℝ) := by exact_mod_cast hG.pos_dist_of_ne hw.symm
    calc (0 : ℝ) < G.dist v w := hpos
      _ ≤ ∑ u : V, (G.dist v u : ℝ) :=
        Finset.single_le_sum (f := fun u => (G.dist v u : ℝ)) (fun _ _ => by positivity)
          (Finset.mem_univ w)
  have hCS : (Fintype.card V : ℝ) ^ 2 ≤
      (∑ v : V, totalDistance G v) * ∑ v : V, 1 / totalDistance G v := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset V)
      (fun v => Real.sqrt (totalDistance G v)) (fun v => 1 / Real.sqrt (totalDistance G v))
    have h1 : ∀ v : V, Real.sqrt (totalDistance G v) * (1 / Real.sqrt (totalDistance G v)) = 1 :=
      fun v => by
        have := Real.sqrt_pos.2 (hD v)
        field_simp
    have h2 : ∀ v : V, Real.sqrt (totalDistance G v) ^ 2 = totalDistance G v :=
      fun v => Real.sq_sqrt (hD v).le
    have h3 : ∀ v : V, (1 / Real.sqrt (totalDistance G v)) ^ 2 = 1 / totalDistance G v :=
      fun v => by rw [div_pow, one_pow, h2]
    simp only [h1, h2, h3, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
    exact h
  have hn1 : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := by linarith
  have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
  unfold closeness meanDistance vertexCloseness
  have e2 : ∑ u : V, ∑ v : V, (G.dist u v : ℝ) = ∑ u : V, totalDistance G u := rfl
  have e1 : ∑ v : V, ((Fintype.card V : ℝ) - 1) / totalDistance G v =
      ((Fintype.card V : ℝ) - 1) * ∑ v : V, 1 / totalDistance G v := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [mul_one_div]
  rw [e1, e2]
  have e3 : 1 / (Fintype.card V : ℝ) * (((Fintype.card V : ℝ) - 1) *
      ∑ v : V, 1 / totalDistance G v) *
      (1 / ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) *
        ∑ u : V, totalDistance G u) =
      ((∑ v : V, totalDistance G v) * ∑ v : V, 1 / totalDistance G v) /
        (Fintype.card V : ℝ) ^ 2 := by
    field_simp
  rw [e3, le_div_iff₀ (by positivity), one_mul]
  exact hCS

end OMA.P2204_11283

theorem OMA.solution : type_of% @OMA.S_arxiv_2204_11283.main := OMA.P2204_11283.main'
