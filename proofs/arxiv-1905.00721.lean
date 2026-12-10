import OMAStatements.S_arxiv_1905_00721
import Mathlib

open OMA.S_arxiv_1905_00721
open Filter Topology

theorem conv (d : ℕ) (hd : 1 ≤ d) (v : ℕ → ℝ) (h0 : (d : ℝ) + 1 ≤ v 0)
    (hr : ∀ k, v (k + 1) = ((d : ℝ) + 1) ^ 2 * v k / ((d : ℝ) + 1 + v k)) :
    Tendsto v atTop (𝓝 ((d : ℝ) * ((d : ℝ) + 1))) := by
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hpos : ∀ k, 0 < v k := by
    intro k
    induction k with
    | zero => linarith
    | succ k ih => rw [hr]; positivity
  set c : ℝ := 1 / ((d : ℝ) * ((d : ℝ) + 1)) with hc
  have hu : ∀ k, 1 / v k - c = (1 / v 0 - c) * (1 / ((d : ℝ) + 1)) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ← ih, hr]
      have := hpos k
      rw [hc]
      field_simp
      ring
  have hlim : Tendsto (fun k => 1 / v k) atTop (𝓝 c) := by
    have h1 : Tendsto (fun k : ℕ => (1 / v 0 - c) * (1 / ((d : ℝ) + 1)) ^ k) atTop (𝓝 0) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 / ((d : ℝ) + 1)) (by positivity)
        (by rw [div_lt_one (by positivity)]; linarith)
      simpa using this.const_mul (1 / v 0 - c)
    have h2 := h1.add_const c
    simp only [zero_add] at h2
    refine h2.congr fun k => ?_
    rw [← hu k]; ring
  have hcne : c ≠ 0 := by rw [hc]; positivity
  have := hlim.inv₀ hcne
  simp only [one_div, inv_inv] at this
  rw [hc, one_div, inv_inv] at this
  exact this

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_00721.main := by
  intro d hd
  have hD : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hf : (d : ℝ) ≤ (d.factorial : ℝ) := by exact_mod_cast Nat.self_le_factorial d
  have hfs : (((d + 1).factorial : ℕ) : ℝ) = ((d : ℝ) + 1) * (d.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hfp : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  refine ⟨fun v h0 hr => ?_, ⟨?_, ?_, ?_⟩, fun n v hn hv => ?_⟩
  · have h := conv d hd v h0 hr
    refine ⟨h, ?_⟩
    have hcont : ContinuousAt (fun x : ℝ => harmonicDegree ((d : ℝ) + 1) x)
        ((d : ℝ) * ((d : ℝ) + 1)) := by
      unfold harmonicDegree
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      positivity
    have := hcont.tendsto.comp h
    have e : harmonicDegree ((d : ℝ) + 1) ((d : ℝ) * ((d : ℝ) + 1)) = d := by
      unfold harmonicDegree
      rw [div_eq_iff (by positivity)]
      ring
    rw [e] at this
    exact this
  · unfold harmonicDegree
    rw [hfs]
    field_simp
    ring
  · rw [hfs, le_div_iff₀ (by positivity)]
    nlinarith
  · rw [hfs, div_lt_iff₀ (by positivity)]
    nlinarith
  · unfold harmonicDegree
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
