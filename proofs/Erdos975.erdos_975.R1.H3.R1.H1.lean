import OMAReductions.R_Erdos975_erdos_975_R1_H3_R1

-- Step Erdos975.erdos_975.R1.H3.R1.H1: hypothesis H1 of reduction Erdos975.erdos_975.R1.H3.R1
-- Credit: @eraZnus
-- H1 := (∀ f : ℤ[X], 2 < f.natDegree → Irreducible f → (∃ M : ℤ, ∀ n : ℤ, M ≤ n → 1 ≤ f.eval n) →     ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, 2 ≤ K ∧ ∀ j k : ℕ, K ≤ j → j ≤ k →       (m : ℝ) *         |(∑ n ∈ range (j + 1), (((⌊f.eval (n : ℤ)⌋₊).divisorsAntidiagonal.filter             (fun p ↦ j < p.1 ∧ j < p.2)).card : ℝ)) * ((k : ℝ) * log k) -          (∑ n ∈ range (k + 1), (((⌊f.eval (n : ℤ)⌋₊).divisorsAntidiagonal.filter             (fun p ↦ k < p.1 ∧ k < p.2)).card : ℝ)) * ((j : ℝ) * log j)| ≤         ((j : ℝ) * log j) * ((k : ℝ) * log k)) →   (∀ f : ℤ[X], 2 < f.natDegree → Irreducible f → (∀ᶠ n : ℤ in atTop, 1 ≤ f.eval n) →     ∃ b : ℝ, Tendsto (fun N : ℕ ↦       (∑ n ∈ range (N+1), (((⌊f.eval (n : ℤ)⌋₊).divisorsAntidiagonal.filter         (fun p ↦ N < p.1 ∧ N < p.2)).card : ℝ)) / ((N : ℝ)*log N)) atTop (𝓝 b))

/-! The hypothesis is a Cauchy criterion: dividing `m |a_j D_k - a_k D_j| ≤ D_j D_k` by the
positive `D_j D_k` (with `D_N = N log N`, `N ≥ 2`) gives `|a_j / D_j - a_k / D_k| ≤ 1 / m`.
So `a_N / D_N` is Cauchy in `ℝ`, hence convergent. -/

open Filter Topology Finset Real

namespace OMA.E975H1

/-- A sequence `a N / D N` satisfying the cross-multiplied Cauchy bound converges. -/
lemma converges_of_cross (a D : ℕ → ℝ) (hD : ∀ j, 2 ≤ j → 0 < D j)
    (h : ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, 2 ≤ K ∧ ∀ j k : ℕ, K ≤ j → j ≤ k →
      (m : ℝ) * |a j * D k - a k * D j| ≤ D j * D k) :
    ∃ b : ℝ, Tendsto (fun N : ℕ ↦ a N / D N) atTop (𝓝 b) := by
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨n0, hn0⟩ := exists_nat_one_div_lt hε
  obtain ⟨K, hK2, hK⟩ := h (n0 + 1) (by omega)
  refine ⟨K, fun n hn => ?_⟩
  have hDn := hD n (le_trans hK2 hn)
  have hDK := hD K hK2
  have hm : (0 : ℝ) < (n0 : ℝ) + 1 := by positivity
  have hb := hK K n le_rfl hn
  push_cast at hb
  have hP : 0 < D n * D K := mul_pos hDn hDK
  rw [Real.dist_eq, div_sub_div _ _ hDn.ne' hDK.ne', abs_div, abs_of_pos hP, div_lt_iff₀ hP]
  have e : a n * D K - D n * a K = -(a K * D n - a n * D K) := by ring
  rw [e, abs_neg]
  have hε' : 1 < ε * ((n0 : ℝ) + 1) := (div_lt_iff₀ hm).1 hn0
  have h2 : ε * (((n0 : ℝ) + 1) * |a K * D n - a n * D K|) ≤ ε * (D K * D n) :=
    mul_le_mul_of_nonneg_left hb hε.le
  by_contra hcon
  push_neg at hcon
  have hXpos : 0 < |a K * D n - a n * D K| := lt_of_lt_of_le (mul_pos hε hP) hcon
  nlinarith [mul_pos (sub_pos.2 hε') hXpos]

end OMA.E975H1

open OMA.E975H1 in
theorem OMA.solution : OMA.R_Erdos975_erdos_975_R1_H3_R1.H1 := by
  intro h f hdeg hirr hev
  obtain ⟨M, hM⟩ := eventually_atTop.1 hev
  exact converges_of_cross
    (fun N ↦ ∑ n ∈ range (N + 1), (((⌊f.eval (n : ℤ)⌋₊).divisorsAntidiagonal.filter
      (fun p ↦ N < p.1 ∧ N < p.2)).card : ℝ))
    (fun N ↦ (N : ℝ) * log N)
    (fun j hj => mul_pos (by exact_mod_cast (show 0 < j by omega))
      (Real.log_pos (by exact_mod_cast (show 1 < j by omega))))
    (h f hdeg hirr ⟨M, hM⟩)
