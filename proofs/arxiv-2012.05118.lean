import OMAStatements.S_arxiv_2012_05118

open OMA.S_arxiv_2012_05118

namespace OMA.P_arxiv_2012_05118

lemma logle (t : ℝ) (ht : 1 ≤ t) : Real.log t ≤ (t - t⁻¹) / 2 := by
  rw [← Real.sinh_log (by linarith)]
  exact Real.self_le_sinh_iff.mpr (Real.log_nonneg ht)

/-- log((j+1)/j) ≤ (1/j + 1/(j+1))/2 -/
lemma step (j : ℝ) (hj : 1 ≤ j) :
    Real.log (j + 1) - Real.log j ≤ (1 / j + 1 / (j + 1)) / 2 := by
  have hj0 : 0 < j := by linarith
  rw [← Real.log_div (by linarith) hj0.ne']
  refine (logle _ ?_).trans (le_of_eq ?_)
  · rw [le_div_iff₀ hj0]; linarith
  · field_simp
    ring

noncomputable def f (j : ℕ) : ℝ := (harmonic j : ℝ) - Real.log j - 1 / (2 * j)

lemma f_step (j : ℕ) (hj : 1 ≤ j) : f j ≤ f (j + 1) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h := step (j : ℝ) hj'
  simp only [f, harmonic_succ]
  push_cast
  have : (0:ℝ) < j := by linarith
  have e : 1 / (2 * ((j:ℝ) + 1)) = (1 / ((j:ℝ) + 1)) / 2 := by field_simp
  have e2 : 1 / (2 * (j:ℝ)) = (1 / (j:ℝ)) / 2 := by field_simp
  rw [e, e2]
  have e3 : ((j:ℝ) + 1)⁻¹ = 1 / ((j:ℝ) + 1) := by rw [one_div]
  rw [e3]
  linarith

lemma f_mono (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) : f a ≤ f b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_refl _
  | succ b hab ih => exact ih.trans (f_step b (ha.trans hab))

end OMA.P_arxiv_2012_05118

open OMA.P_arxiv_2012_05118 in
/-- f(j) = H_j − log j − 1/(2j) is nondecreasing for j ≥ 1 (trapezoid bound
log((j+1)/j) ≤ (1/j + 1/(j+1))/2, from log t ≤ sinh(log t)), so
H_{2n} − H_{n+1} ≥ log(2n/(n+1)) + 1/(4n) − 1/(2(n+1)); this gives
(n+1)(H_{2n} − H_{n+1}) ≥ (n+1) log 2 − (5n+1)/(4n), and (5n+1)/(4n) ≤ 11/8 < 2 log 2 for n ≥ 2.
At n = 1 both sides vanish. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2012_05118.main := by
  intro n hn
  constructor
  · intro h
    by_contra hlt
    have : n = 1 := by omega
    subst this
    norm_num at h
  · intro h2
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast h2
    have hn0 : (0 : ℝ) < n := by linarith
    have hm := f_mono (n + 1) (2 * n) (by omega) (by omega)
    simp only [f] at hm
    push_cast at hm
    -- log(2n) = log 2 + log n
    have hl2 : Real.log (2 * (n:ℝ)) = Real.log 2 + Real.log n :=
      Real.log_mul (by norm_num) hn0.ne'
    have hs := step (n : ℝ) (by linarith)
    have hlog2 := Real.log_two_gt_d9
    rw [hl2] at hm
    -- S ≥ log 2 - (log(n+1) - log n) + 1/(4n) - 1/(2(n+1))
    have key : ((harmonic (2 * n) : ℝ) - (harmonic (n + 1) : ℝ)) ≥
        Real.log 2 - (1 / n + 1 / (n + 1)) / 2 + 1 / (2 * (2 * n)) - 1 / (2 * (n + 1)) := by
      linarith
    have hpos : (0:ℝ) < n + 1 := by linarith
    calc ((n : ℝ) + 1) * ((harmonic (2 * n) : ℝ) - (harmonic (n + 1) : ℝ))
        ≥ ((n:ℝ) + 1) * (Real.log 2 - (1 / n + 1 / (n + 1)) / 2 + 1 / (2 * (2 * n))
            - 1 / (2 * (n + 1))) := mul_le_mul_of_nonneg_left key hpos.le
      _ = ((n:ℝ) + 1) * Real.log 2 - (5 * n + 1) / (4 * n) := by
          field_simp
          ring
      _ > ((n : ℝ) - 1) * Real.log 2 := by
          have : (5 * (n:ℝ) + 1) / (4 * n) ≤ 11 / 8 := by
            rw [div_le_iff₀ (by positivity)]; nlinarith
          nlinarith
