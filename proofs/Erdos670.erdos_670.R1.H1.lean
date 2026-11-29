import OMAReductions.R_Erdos670_erdos_670_R1

-- Credit: @Oceanswave
/-! Origin-anchored enumeration, `Sym2` elimination, and `Metric.diam` lower-bound bridge
(`Erdos670.erdos_670.R1.H1`). -/

open Filter
open scoped Classical

theorem OMA.solution : OMA.R_Erdos670_erdos_670_R1.H1 := by
  intro h2 d hd ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h2 d hd (k + 1) (by omega)
  rw [eventually_atTop]
  refine ⟨max N 1, fun n hn A hAcard hAsep => ?_⟩
  have hnN : N ≤ n := (le_max_left N 1).trans hn
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  let e : Fin n ≃ A := (Fintype.equivFinOfCardEq (by simpa using hAcard)).symm
  let p₀ : EuclideanSpace ℝ (Fin d) := (e ⟨0, by omega⟩).1
  let f : Fin n → EuclideanSpace ℝ (Fin d) := fun i => (e i).1 - p₀
  have hf0 : f ⟨0, by omega⟩ = 0 := sub_self p₀
  have hf_dist : ∀ i j : Fin n, dist (f i) (f j) = dist (e i).1 (e j).1 := fun i j =>
    dist_sub_right (e i).1 (e j).1 p₀
  have hf_sep : ∀ i j u v : Fin n, i < j → u < v → (i, j) ≠ (u, v) →
      1 ≤ |dist (f i) (f j) - dist (f u) (f v)| := by
    intro i j u v hij huv hne
    rw [hf_dist, hf_dist]
    have hij_ne : (e i).1 ≠ (e j).1 := fun h => hij.ne (e.injective (Subtype.ext h))
    have huv_ne : (e u).1 ≠ (e v).1 := fun h => huv.ne (e.injective (Subtype.ext h))
    have hsym_ne : s((e i).1, (e j).1) ≠ s((e u).1, (e v).1) := by
      intro hsym
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨h1, h2'⟩ | ⟨h1, h2'⟩
      · exact hne (Prod.ext (e.injective (Subtype.ext h1)) (e.injective (Subtype.ext h2')))
      · have hi_eq : i = v := e.injective (Subtype.ext h1)
        have hj_eq : j = u := e.injective (Subtype.ext h2')
        subst hi_eq; subst hj_eq
        exact lt_asymm hij huv
    exact hAsep (e i).1 (e i).2 (e j).1 (e j).2 (e u).1 (e u).2 (e v).1 (e v).2
      hij_ne huv_ne hsym_ne
  obtain ⟨i, j, hij_bound⟩ := hN n hnN hn1 f hf0 hf_sep
  rw [hf_dist] at hij_bound
  have hdiam : dist (e i).1 (e j).1 ≤ Metric.diam (A : Set (EuclideanSpace ℝ (Fin d))) :=
    Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
      (Finset.mem_coe.mpr (e i).2) (Finset.mem_coe.mpr (e j).2)
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hinv : 1 / ((k + 1 : ℕ) : ℝ) ≤ ε := by
    simpa [Nat.cast_add, Nat.cast_one] using hk.le
  have hsub_cast : (((k + 1 - 1 : ℕ) : ℝ)) / ((k + 1 : ℕ) : ℝ) = 1 - 1 / ((k + 1 : ℕ) : ℝ) := by
    have : k + 1 - 1 = k := by omega
    rw [this]
    push_cast
    field_simp
    ring
  have hbound1 : (1 - 1 / ((k + 1 : ℕ) : ℝ)) * (n : ℝ) ^ 2 ≤ dist (e i).1 (e j).1 := by
    rw [← hsub_cast, div_mul_eq_mul_div, div_le_iff₀ hk_pos]
    linarith
  have hn2_nn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
  have hbound2 : (1 - ε) * (n : ℝ) ^ 2 ≤ (1 - 1 / ((k + 1 : ℕ) : ℝ)) * (n : ℝ) ^ 2 := by
    nlinarith
  exact (hbound2.trans hbound1).trans hdiam
