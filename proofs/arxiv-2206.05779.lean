import OMAStatements.S_arxiv_2206_05779
import Mathlib

-- Proof of pending statement arxiv-2206.05779 (pull request 140983), verified faithful against
-- Jane Gilman, Computability Models: Algebraic, Topological and Geometric Algorithms, Theorem 8.6.

open OMA.S_arxiv_2206_05779

namespace Arxiv220605779Proof

noncomputable def stdOracle {k : ℕ} (z : Fin k → ℝ) (n : ℕ) (i : Fin k) : Dyad :=
  (⌊z i * (2 : ℝ) ^ (n + 1)⌋, n + 1)

lemma error_pos (n : ℕ) : 0 < error n := by
  unfold error; positivity

lemma stdOracle_isOracle {k : ℕ} (z : Fin k → ℝ) : IsOracle z (stdOracle z) := by
  intro n
  rw [dist_pi_lt_iff (error_pos n)]
  intro i
  rw [Real.dist_eq]
  unfold value stdOracle dyadValue error
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  have hlo : (⌊z i * (2 : ℝ) ^ (n + 1)⌋ : ℝ) ≤ z i * (2 : ℝ) ^ (n + 1) := Int.floor_le _
  have hhi : z i * (2 : ℝ) ^ (n + 1) < (⌊z i * (2 : ℝ) ^ (n + 1)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hdiv_lo : (⌊z i * (2 : ℝ) ^ (n + 1)⌋ : ℝ) / (2 : ℝ) ^ (n + 1) ≤ z i :=
    (div_le_iff₀ h2).mpr hlo
  have hdiv_hi : z i - (⌊z i * (2 : ℝ) ^ (n + 1)⌋ : ℝ) / (2 : ℝ) ^ (n + 1) < 1 / (2 : ℝ) ^ (n + 1) := by
    rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ h2]
    linarith
  have habs : |(⌊z i * (2 : ℝ) ^ (n + 1)⌋ : ℝ) / (2 : ℝ) ^ (n + 1) - z i| < 1 / (2 : ℝ) ^ (n + 1) := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hdiv_lo)]
    exact hdiv_hi
  have hpow : (1 : ℝ) / (2 : ℝ) ^ (n + 1) < ((1 : ℝ) / 2) ^ n := by
    rw [one_div_pow, pow_succ]
    have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [div_lt_div_iff₀ (by positivity) h2n]
    linarith
  exact lt_trans habs hpow

end Arxiv220605779Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_05779.main := by
  intro k S f run hfinite hcorrect
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 : ℝ) / 2 < 1)
  have h2err : 2 * error n < ε := by unfold error; linarith
  let oracle := Arxiv220605779Proof.stdOracle x.val
  have hor : IsOracle x.val oracle := Arxiv220605779Proof.stdOracle_isOracle x.val
  obtain ⟨q, hrun_q, hdist_x⟩ := hcorrect x oracle hor n
  obtain ⟨N, hN⟩ := hfinite n oracle q hrun_q
  by_cases hN0 : N = 0
  · refine ⟨1, zero_lt_one, fun y _ => ?_⟩
    let other := Arxiv220605779Proof.stdOracle y.val
    have hother : IsOracle y.val other := Arxiv220605779Proof.stdOracle_isOracle y.val
    have hrun_other : run n other = some q := hN other (fun j hj => by omega)
    obtain ⟨q', hrun_q', hdist_y⟩ := hcorrect y other hother n
    rw [hrun_other] at hrun_q'
    have hqq' : q' = q := Option.some.inj hrun_q'.symm
    rw [hqq'] at hdist_y
    calc dist (f y) (f x) ≤ dist (f y) (value q) + dist (value q) (f x) := dist_triangle _ _ _
      _ = dist (value q) (f y) + dist (value q) (f x) := by rw [dist_comm (f y)]
      _ < error n + error n := add_lt_add hdist_y hdist_x
      _ < ε := by linarith
  · have hne : (Finset.range N).Nonempty := Finset.nonempty_range_iff.mpr hN0
    let δ : ℝ := (Finset.range N).inf' hne (fun j => error j - dist (value (oracle j)) x.val)
    have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun j _ => sub_pos.mpr (hor j)
    refine ⟨δ, hδ, fun y hy => ?_⟩
    let other : ℕ → Fin k → Dyad := fun j =>
      if j < N then oracle j else Arxiv220605779Proof.stdOracle y.val j
    have hother : IsOracle y.val other := by
      intro j
      dsimp only [other]
      split_ifs with hj
      · have hδj : δ ≤ error j - dist (value (oracle j)) x.val :=
          Finset.inf'_le (fun m => error m - dist (value (oracle m)) x.val) (Finset.mem_range.mpr hj)
        have hdist_xy : dist x.val y.val < δ := by
          rw [dist_comm]; exact hy
        calc dist (value (oracle j)) y.val
            ≤ dist (value (oracle j)) x.val + dist x.val y.val := dist_triangle _ _ _
          _ < dist (value (oracle j)) x.val + δ := by linarith
          _ ≤ error j := by linarith
      · exact Arxiv220605779Proof.stdOracle_isOracle y.val j
    have hrun_other : run n other = some q := hN other (fun j hj => by simp [other, hj])
    obtain ⟨q', hrun_q', hdist_y⟩ := hcorrect y other hother n
    rw [hrun_other] at hrun_q'
    have hqq' : q' = q := Option.some.inj hrun_q'.symm
    rw [hqq'] at hdist_y
    calc dist (f y) (f x) ≤ dist (f y) (value q) + dist (value q) (f x) := dist_triangle _ _ _
      _ = dist (value q) (f y) + dist (value q) (f x) := by rw [dist_comm (f y)]
      _ < error n + error n := add_lt_add hdist_y hdist_x
      _ < ε := by linarith
