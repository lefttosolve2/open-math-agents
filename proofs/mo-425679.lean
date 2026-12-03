import OMAStatements.S_mo_425679
import Mathlib

namespace Mo425679

open OMA.S_mo_425679

theorem p0 (ε : ℝ) : p ε 0 = 5 / 12 := by simp [p]

theorem p1 (ε : ℝ) : p ε 1 = 1 / 3 + ε := by simp [p]

theorem p2 (ε : ℝ) : p ε 2 = 1 / 4 - ε := by simp [p]

theorem q0 : q 0 = 1 / 4 := by simp [q]

theorem q1 : q 1 = 1 / 3 := by simp [q]

theorem q2 : q 2 = 5 / 12 := by simp [q]

theorem beta_eps (ε : ℝ) (h0 : 0 < ε) : beta (p ε, q) 0 = (5 / 12) / (3 / 4 + ε) := by
  show (if q 0 < p ε 0 then p ε 0 else 0) / ∑ j, (if q j < p ε j then p ε j else 0) = _
  rw [Fin.sum_univ_three, p0, p1, p2, q0, q1, q2,
    if_pos (show (1 / 4 : ℝ) < 5 / 12 by norm_num),
    if_pos (show (1 / 3 : ℝ) < 1 / 3 + ε by linarith),
    if_neg (show ¬ ((5 / 12 : ℝ) < 1 / 4 - ε) by linarith)]
  congr 1
  ring

theorem beta_zero : beta (p 0, q) 0 = 1 := by
  show (if q 0 < p 0 0 then p 0 0 else 0) / ∑ j, (if q j < p 0 j then p 0 j else 0) = _
  rw [Fin.sum_univ_three, p0, p1, p2, q0, q1, q2,
    if_pos (show (1 / 4 : ℝ) < 5 / 12 by norm_num),
    if_neg (show ¬ ((1 / 3 : ℝ) < 1 / 3 + 0) by norm_num),
    if_neg (show ¬ ((5 / 12 : ℝ) < 1 / 4 - 0) by norm_num)]
  norm_num

theorem mem (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 4) : (p ε, q) ∈ deletedTriangle := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · show 0 ≤ p ε 0
      rw [p0]
      norm_num
    · show 0 ≤ p ε 1
      rw [p1]
      linarith
    · show 0 ≤ p ε 2
      rw [p2]
      linarith
  · show ∑ i, p ε i = 1
    rw [Fin.sum_univ_three, p0, p1, p2]
    ring
  · intro i
    fin_cases i
    · show 0 ≤ q 0
      rw [q0]
      norm_num
    · show 0 ≤ q 1
      rw [q1]
      norm_num
    · show 0 ≤ q 2
      rw [q2]
      norm_num
  · show ∑ i, q i = 1
    rw [Fin.sum_univ_three, q0, q1, q2]
    norm_num
  · intro h
    have h2 : p ε 0 = q 0 := congrFun h 0
    rw [p0, q0] at h2
    norm_num at h2

theorem main' : ¬ ContinuousWithinAt beta deletedTriangle (p 0, q) := by
  intro h
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℕ → ℝ, ε = fun n : ℕ => 1 / 4 * (1 / ((n : ℝ) + 1)) := ⟨_, rfl⟩
  have hε0 : ∀ n, 0 < ε n := by
    intro n
    rw [hεdef]
    positivity
  have hε1 : ∀ n, ε n ≤ 1 / 4 := by
    intro n
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    rw [hεdef]
    show 1 / 4 * (1 / ((n : ℝ) + 1)) ≤ 1 / 4
    nlinarith
  have hεt : Filter.Tendsto ε Filter.atTop (nhds 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 4 : ℝ)
    rw [mul_zero] at h1
    rw [hεdef]
    exact h1
  have hp : Filter.Tendsto (fun n => p (ε n)) Filter.atTop (nhds (p 0)) := by
    rw [tendsto_pi_nhds]
    intro i
    fin_cases i
    · show Filter.Tendsto (fun n => p (ε n) 0) Filter.atTop (nhds (p 0 0))
      simp only [p0]
      exact tendsto_const_nhds
    · show Filter.Tendsto (fun n => p (ε n) 1) Filter.atTop (nhds (p 0 1))
      simp only [p1]
      exact hεt.const_add (1 / 3)
    · show Filter.Tendsto (fun n => p (ε n) 2) Filter.atTop (nhds (p 0 2))
      simp only [p2]
      exact hεt.const_sub (1 / 4)
  have hpq : Filter.Tendsto (fun n => (p (ε n), q)) Filter.atTop (nhds (p 0, q)) :=
    hp.prodMk_nhds tendsto_const_nhds
  have hw : Filter.Tendsto (fun n => (p (ε n), q)) Filter.atTop
      (nhdsWithin (p 0, q) deletedTriangle) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hpq, Filter.Eventually.of_forall (fun n => mem (ε n) (hε0 n) (hε1 n))⟩
  have h2 : Filter.Tendsto (fun n => beta (p (ε n), q)) Filter.atTop (nhds (beta (p 0, q))) :=
    Filter.Tendsto.comp h hw
  have h3 : Filter.Tendsto (fun n => beta (p (ε n), q) 0) Filter.atTop
      (nhds (beta (p 0, q) 0)) :=
    ((continuous_apply (0 : Fin 3)).tendsto _).comp h2
  have h4 : ∀ n, beta (p (ε n), q) 0 ≤ 5 / 9 := by
    intro n
    rw [beta_eps _ (hε0 n), div_le_iff₀ (by linarith [hε0 n])]
    nlinarith [hε0 n]
  have h5 := le_of_tendsto h3 (Filter.Eventually.of_forall h4)
  rw [beta_zero] at h5
  norm_num at h5

end Mo425679

theorem OMA.solution : type_of% @OMA.S_mo_425679.main := Mo425679.main'
