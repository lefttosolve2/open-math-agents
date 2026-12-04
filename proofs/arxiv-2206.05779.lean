import OMAStatements.S_arxiv_2206_05779
import Mathlib

namespace OMA.X_arxiv_2206_05779

open OMA.S_arxiv_2206_05779 Set Filter Topology

lemma error_pos (n : ℕ) : 0 < error n := by unfold error; positivity

noncomputable def rounding {k : ℕ} (x : Fin k → ℝ) (n : ℕ) (i : Fin k) : Dyad :=
  (⌊x i * (2 : ℝ) ^ n⌋, n)

lemma rounding_oracle {k : ℕ} (x : Fin k → ℝ) : IsOracle x (rounding x) := by
  intro n
  apply (dist_pi_lt_iff (error_pos n)).mpr
  intro i
  let d := (2 : ℝ) ^ n
  have hd : 0 < d := by unfold d; positivity
  have h₁ : ((⌊x i * d⌋ : ℤ) : ℝ) / d ≤ x i :=
    (div_le_iff₀ hd).mpr (Int.floor_le _)
  have h₂ : x i - ((⌊x i * d⌋ : ℤ) : ℝ) / d < 1 / d := by
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hd]
    simpa only [add_comm] using Int.lt_floor_add_one (x i * d)
  have herr : error n = 1 / d := by simp [error, d]
  change dist (((⌊x i * d⌋ : ℤ) : ℝ) / d) (x i) < error n
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h₁), neg_sub, herr]
  exact h₂

end OMA.X_arxiv_2206_05779

open OMA.S_arxiv_2206_05779 OMA.X_arxiv_2206_05779 Set Filter Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_05779.main := by
  intro k S f run hfinite hcorrect
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 by positivity) (by norm_num : (1 : ℝ) / 2 < 1)
  have hn' : error n < ε / 2 := hn
  let input := rounding x.val
  have hinput : IsOracle x.val input := rounding_oracle x.val
  obtain ⟨q, hq, hqx⟩ := hcorrect x input hinput n
  obtain ⟨N, hN⟩ := hfinite n input q hq
  have hClose : ∀ᶠ y : S in 𝓝 x, ∀ j ∈ Finset.range N, dist (value (input j)) y.val < error j := by
    apply (eventually_all_finset (Finset.range N)).mpr
    intro j _
    have hOpen : IsOpen {y : S | dist (value (input j)) y.val < error j} :=
      isOpen_lt (continuous_const.dist continuous_subtype_val) continuous_const
    exact hOpen.mem_nhds (hinput j)
  filter_upwards [hClose] with y hy
  let other j := if j < N then input j else rounding y.val j
  have ho : IsOracle y.val other := by
    intro j
    by_cases hj : j < N
    · simpa only [other, if_pos hj] using hy j (Finset.mem_range.mpr hj)
    · simpa only [other, if_neg hj] using rounding_oracle y.val j
  obtain ⟨q', hq', hqy⟩ := hcorrect y other ho n
  have hsame : run n other = some q := hN _ (fun j hj => if_pos hj)
  have he : q' = q := Option.some.inj (hq'.symm.trans hsame)
  rw [he] at hqy
  have hlt := (dist_triangle (f y) (value q) (f x)).trans_lt
    (add_lt_add (by simpa only [dist_comm] using hqy) hqx)
  linarith
