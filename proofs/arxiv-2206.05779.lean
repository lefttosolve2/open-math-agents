import OMAStatements.S_arxiv_2206_05779
import Mathlib



theorem OMA.solution : type_of% @OMA.S_arxiv_2206_05779.main := by
  intro k S f run hfinite hcorrect
  have herrpos : ∀ n, 0 < OMA.S_arxiv_2206_05779.error n := fun n => by
    unfold OMA.S_arxiv_2206_05779.error
    positivity
  have happ : ∀ (x : Fin k → ℝ) (n : ℕ), ∃ q : Fin k → ℤ × ℕ,
      dist (OMA.S_arxiv_2206_05779.value q) x < OMA.S_arxiv_2206_05779.error n / 2 := by
    intro x n
    refine ⟨fun i => (⌊x i * 2^(n+2)⌋, n+2), ?_⟩
    have hpos : 0 < OMA.S_arxiv_2206_05779.error n / 2 := half_pos (herrpos n)
    rw [dist_pi_lt_iff hpos]
    intro i
    show dist ((⌊x i * 2^(n+2)⌋ : ℝ) / (2:ℝ)^(n+2)) (x i) < ((1:ℝ)/2)^n / 2
    rw [Real.dist_eq]
    have h2 : (0:ℝ) < 2^(n+2) := by positivity
    have hfl1 := Int.floor_le (x i * 2^(n+2))
    have hfl2 := Int.lt_floor_add_one (x i * 2^(n+2))
    have e : (⌊x i * 2^(n+2)⌋ : ℝ) / (2:ℝ)^(n+2) - x i
        = ((⌊x i * 2^(n+2)⌋ : ℝ) - x i * 2^(n+2)) / (2:ℝ)^(n+2) := by
      rw [sub_div, mul_div_cancel_right₀ _ h2.ne']
    have h2n : ((1:ℝ)/2)^n * (2:ℝ)^n = 1 := by
      rw [← mul_pow]
      norm_num
    have herr : ((1:ℝ)/2)^n / 2 * (2:ℝ)^(n+2) = 2 := by
      have e4 : (2:ℝ)^(n+2) = 4 * 2^n := by ring
      rw [e4]
      linear_combination 2 * h2n
    rw [e, abs_div, abs_of_pos h2, div_lt_iff₀ h2, herr, abs_lt]
    constructor <;> linarith
  rw [Metric.continuous_iff]
  intro x ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1/2:ℝ) < 1)
  have hn' : OMA.S_arxiv_2206_05779.error n < ε / 2 := hn
  choose ox hox using fun j => happ x.val j
  have hOx : OMA.S_arxiv_2206_05779.IsOracle x.val ox :=
    fun j => lt_trans (hox j) (half_lt_self (herrpos j))
  obtain ⟨q, hq, hqd⟩ := hcorrect x ox hOx n
  obtain ⟨N, hN⟩ := hfinite n ox q hq
  refine ⟨OMA.S_arxiv_2206_05779.error N / 2, half_pos (herrpos N), ?_⟩
  intro y hy
  choose oy hoy using fun j => happ y.val j
  have hOy : OMA.S_arxiv_2206_05779.IsOracle y.val (fun j => if j < N then ox j else oy j) := by
    intro j
    show dist (OMA.S_arxiv_2206_05779.value (if j < N then ox j else oy j)) y.val
      < OMA.S_arxiv_2206_05779.error j
    split_ifs with hj
    · have h1 : OMA.S_arxiv_2206_05779.error N ≤ OMA.S_arxiv_2206_05779.error j := by
        unfold OMA.S_arxiv_2206_05779.error
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hj.le
      have h2 : dist x.val y.val < OMA.S_arxiv_2206_05779.error N / 2 := by
        rw [dist_comm]
        exact hy
      calc dist (OMA.S_arxiv_2206_05779.value (ox j)) y.val
          ≤ dist (OMA.S_arxiv_2206_05779.value (ox j)) x.val + dist x.val y.val :=
            dist_triangle _ _ _
        _ < OMA.S_arxiv_2206_05779.error j := by linarith [hox j]
    · exact lt_trans (hoy j) (half_lt_self (herrpos j))
  obtain ⟨q', hq', hq'd⟩ := hcorrect y _ hOy n
  have hrun := hN (fun j => if j < N then ox j else oy j) (fun j hj => if_pos hj)
  have hqq : q' = q := Option.some.inj (hq'.symm.trans hrun)
  rw [hqq] at hq'd
  calc dist (f y) (f x)
      ≤ dist (f y) (OMA.S_arxiv_2206_05779.value q)
        + dist (OMA.S_arxiv_2206_05779.value q) (f x) := dist_triangle _ _ _
    _ < ε := by
        rw [dist_comm (f y)]
        linarith
