import OMAStatements.S_arxiv_2206_05779
import Mathlib

namespace OMA.P_arxiv_2206_05779

open OMA.S_arxiv_2206_05779

lemma error_pos (n : ℕ) : 0 < OMA.S_arxiv_2206_05779.error n := by
  unfold OMA.S_arxiv_2206_05779.error
  positivity

lemma error_anti {j N : ℕ} (h : j ≤ N) :
    OMA.S_arxiv_2206_05779.error N ≤ OMA.S_arxiv_2206_05779.error j := by
  unfold OMA.S_arxiv_2206_05779.error
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma error_quarter (n : ℕ) :
    OMA.S_arxiv_2206_05779.error n / 4 = 1 / (2 : ℝ) ^ (n + 2) := by
  unfold OMA.S_arxiv_2206_05779.error
  rw [one_div_pow, pow_add]
  field_simp
  norm_num

lemma dyad_coord (t : ℝ) (m : ℕ) :
    |dyadValue ((⌊t * (2 : ℝ) ^ m⌋, m) : Dyad) - t| ≤ 1 / (2 : ℝ) ^ m := by
  unfold dyadValue
  have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h1 := Int.floor_le (t * (2 : ℝ) ^ m)
  have h3 := Int.lt_floor_add_one (t * (2 : ℝ) ^ m)
  have ht : t = (t * (2 : ℝ) ^ m) / (2 : ℝ) ^ m := by
    field_simp
  have hrew : ((⌊t * (2 : ℝ) ^ m⌋ : ℤ) : ℝ) / (2 : ℝ) ^ m - t
      = (((⌊t * (2 : ℝ) ^ m⌋ : ℤ) : ℝ) - t * (2 : ℝ) ^ m) / (2 : ℝ) ^ m := by
    field_simp
  show |((⌊t * (2 : ℝ) ^ m⌋ : ℤ) : ℝ) / (2 : ℝ) ^ m - t| ≤ 1 / (2 : ℝ) ^ m
  rw [hrew, abs_div, abs_of_pos h2]
  have habs : |((⌊t * (2 : ℝ) ^ m⌋ : ℤ) : ℝ) - t * (2 : ℝ) ^ m| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  gcongr

lemma dyad_approx {k : ℕ} (z : Fin k → ℝ) (n : ℕ) :
    ∃ q : Fin k → Dyad, dist (value q) z < OMA.S_arxiv_2206_05779.error n / 2 := by
  refine ⟨fun i => ((⌊z i * (2 : ℝ) ^ (n + 2)⌋, n + 2) : Dyad), ?_⟩
  have hpos := error_pos n
  have hle : dist (value (fun i => ((⌊z i * (2 : ℝ) ^ (n + 2)⌋, n + 2) : Dyad))) z
      ≤ OMA.S_arxiv_2206_05779.error n / 4 := by
    rw [dist_pi_le_iff (by positivity)]
    intro i
    rw [Real.dist_eq, error_quarter]
    exact dyad_coord (z i) (n + 2)
  linarith

end OMA.P_arxiv_2206_05779

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_05779.main := by
  intro k S f run hfinite hcorrect
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hn' : 2 * OMA.S_arxiv_2206_05779.error n < ε := by
    unfold OMA.S_arxiv_2206_05779.error
    linarith
  choose o ho using fun j => OMA.P_arxiv_2206_05779.dyad_approx x.val j
  have hox : OMA.S_arxiv_2206_05779.IsOracle x.val o := by
    intro j
    have hp := OMA.P_arxiv_2206_05779.error_pos j
    linarith [ho j]
  obtain ⟨q, hq, hqd⟩ := hcorrect x o hox n
  obtain ⟨N, hN⟩ := hfinite n o q hq
  have hNpos := OMA.P_arxiv_2206_05779.error_pos N
  refine ⟨OMA.S_arxiv_2206_05779.error N / 2, by linarith, ?_⟩
  intro y hy
  rw [Subtype.dist_eq] at hy
  choose o' ho' using fun j => OMA.P_arxiv_2206_05779.dyad_approx y.val j
  have hoy : OMA.S_arxiv_2206_05779.IsOracle y.val
      (fun j => if j < N then o j else o' j) := by
    intro j
    by_cases hj : j < N
    · simp only [if_pos hj]
      have h1 := dist_triangle (OMA.S_arxiv_2206_05779.value (o j)) x.val y.val
      have h2 := OMA.P_arxiv_2206_05779.error_anti hj.le
      have h3 : dist x.val y.val = dist y.val x.val := dist_comm _ _
      linarith [ho j]
    · simp only [if_neg hj]
      have hp := OMA.P_arxiv_2206_05779.error_pos j
      linarith [ho' j]
  have hrun := hN (fun j => if j < N then o j else o' j) (fun j hj => if_pos hj)
  obtain ⟨q', hq', hqd'⟩ := hcorrect y _ hoy n
  rw [hrun] at hq'
  have hqq : q = q' := Option.some.inj hq'
  subst hqq
  have h1 := dist_triangle (f y) (OMA.S_arxiv_2206_05779.value q) (f x)
  have h2 : dist (f y) (OMA.S_arxiv_2206_05779.value q)
      = dist (OMA.S_arxiv_2206_05779.value q) (f y) := dist_comm _ _
  linarith
