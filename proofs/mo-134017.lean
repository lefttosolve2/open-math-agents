import OMAStatements.S_mo_134017
import Mathlib

/-!
Write `v_k = u_k - 1`. For `1 ≤ x ≤ N` the step is `g(x) - 1 = (x - 1) F(x)` with
`F(x) = 1 - ε²/(2N) x + ε³/(6N²) x (x - 2)`, and `0 ≤ F(x) ≤ 1 - (ε²/3) x / N`. Hence the
sequence stays in `[1, N]` and `v_k - v_{k+1} ≥ (ε²/3) v_k u_k / N`. Since
`log x - log x' ≥ (x - x') / x`, this gives `v_k ≤ (3N/ε²)(log u_k - log u_{k+1})`, and the
partial sums telescope to at most `(3/ε²) N log N`.
-/

namespace OMA.P134017

/-- The step bounds for one iteration. -/
lemma step (ε N x : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hN : 1 ≤ N) (hx1 : 1 ≤ x) (hxN : x ≤ N) :
    let y := x - ε ^ 2 / (2 * N) * x * (x - 1) + ε ^ 3 / (6 * N ^ 2) * x * (x - 1) * (x - 2)
    1 ≤ y ∧ y ≤ x ∧ (ε ^ 2 / 3) * (x - 1) * x / N ≤ x - y := by
  intro y
  have hN0 : 0 < N := by linarith
  set a := ε ^ 2 / (2 * N) with ha
  set b := ε ^ 3 / (6 * N ^ 2) with hb
  have hy : y - 1 = (x - 1) * (1 - a * x + b * x * (x - 2)) := by
    simp only [y]; ring
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have hε2 : ε ^ 2 < 1 := by nlinarith
  have hε3 : ε ^ 3 ≤ ε ^ 2 := by nlinarith
  -- a * x ≤ ε²/2
  have hax : a * x ≤ ε ^ 2 / 2 := by
    rw [ha, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- b ≤ ε³/6
  have hb6 : b ≤ ε ^ 3 / 6 := by
    rw [hb, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 1 ≤ N ^ 2 := by nlinarith
    nlinarith [pow_pos hε0 3]
  have hxx : -1 ≤ x * (x - 2) := by nlinarith
  have hF0 : 0 ≤ 1 - a * x + b * x * (x - 2) := by
    have : -b ≤ b * (x * (x - 2)) := by nlinarith
    have h3 : ε ^ 3 / 6 < 1 / 6 := by nlinarith
    nlinarith
  -- b (x - 2) ≤ a / 3
  have hbx : b * (x - 2) ≤ a / 3 := by
    have h1 : b * (x - 2) ≤ b * N := by nlinarith
    have h2 : b * N ≤ a / 3 := by
      rw [hb, ha, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      field_simp
      nlinarith [pow_pos hε0 2]
    linarith
  have hF1 : 1 - a * x + b * x * (x - 2) ≤ 1 - (ε ^ 2 / 3) * x / N := by
    have : b * x * (x - 2) ≤ (a / 3) * x := by
      have := mul_le_mul_of_nonneg_left hbx (by linarith : (0 : ℝ) ≤ x)
      linarith
    have h3 : (ε ^ 2 / 3) * x / N = (2 / 3) * (a * x) := by
      rw [ha]; field_simp
    rw [h3]; nlinarith
  have hv : 0 ≤ x - 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have := mul_nonneg hv hF0; linarith
  · have hF1' : 1 - a * x + b * x * (x - 2) ≤ 1 := by
      have : 0 ≤ (ε ^ 2 / 3) * x / N := by positivity
      linarith
    have := mul_le_mul_of_nonneg_left hF1' hv; linarith
  · have := mul_le_mul_of_nonneg_left hF1 hv
    have e : (ε ^ 2 / 3) * (x - 1) * x / N = (x - 1) - (x - 1) * (1 - (ε ^ 2 / 3) * x / N) := by
      field_simp; ring
    linarith

end OMA.P134017

open OMA.P134017 in
theorem OMA.solution : type_of% @OMA.S_mo_134017.main := by
  intro ε hε0 hε1
  refine ⟨3 / ε ^ 2, by positivity, ?_⟩
  intro N hN u hu0 hrec
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hc : 0 < ε ^ 2 / 3 := by positivity
  -- invariant: 1 ≤ u k ≤ N
  have inv : ∀ k, 1 ≤ u k ∧ u k ≤ N := by
    intro k
    induction k with
    | zero => rw [hu0]; exact ⟨hNr, le_rfl⟩
    | succ k ih =>
      obtain ⟨h1, h2, -⟩ := step ε N (u k) hε0 hε1 hNr ih.1 ih.2
      rw [hrec k]
      exact ⟨h1, le_trans h2 ih.2⟩
  -- per-term bound
  have term : ∀ k, u k - 1 ≤ 3 / ε ^ 2 * N * (Real.log (u k) - Real.log (u (k + 1))) := by
    intro k
    obtain ⟨h1, h2⟩ := inv k
    obtain ⟨g1, -, g3⟩ := step ε N (u k) hε0 hε1 hNr h1 h2
    rw [← hrec k] at g1 g3
    have hpos : 0 < u k := by linarith
    have hpos' : 0 < u (k + 1) := by linarith
    have hlog : (u k - u (k + 1)) / u k ≤ Real.log (u k) - Real.log (u (k + 1)) := by
      have := Real.log_le_sub_one_of_pos (div_pos hpos' hpos)
      rw [Real.log_div hpos'.ne' hpos.ne'] at this
      have e : u (k + 1) / u k - 1 = -((u k - u (k + 1)) / u k) := by field_simp; ring
      linarith
    have h4 : (ε ^ 2 / 3) * (u k - 1) / N ≤ (u k - u (k + 1)) / u k := by
      rw [div_le_div_iff₀ hN0 hpos]
      have := g3
      rw [div_le_iff₀ hN0] at this
      nlinarith
    have h5 : (ε ^ 2 / 3) * (u k - 1) / N ≤ Real.log (u k) - Real.log (u (k + 1)) :=
      le_trans h4 hlog
    have e : u k - 1 = 3 / ε ^ 2 * N * ((ε ^ 2 / 3) * (u k - 1) / N) := by
      field_simp
    rw [e]
    have : 0 ≤ 3 / ε ^ 2 * (N : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left h5 this
  have partial_le : ∀ K, ∑ k ∈ Finset.range K, (u k - 1) ≤ 3 / ε ^ 2 * N * Real.log N := by
    intro K
    have tele : ∑ k ∈ Finset.range K, (Real.log (u k) - Real.log (u (k + 1)))
        = Real.log (u 0) - Real.log (u K) := by
      rw [Finset.sum_range_sub' (fun k => Real.log (u k))]
    calc ∑ k ∈ Finset.range K, (u k - 1)
        ≤ ∑ k ∈ Finset.range K, 3 / ε ^ 2 * N * (Real.log (u k) - Real.log (u (k + 1))) :=
          Finset.sum_le_sum fun k _ => term k
      _ = 3 / ε ^ 2 * N * (Real.log (u 0) - Real.log (u K)) := by
          rw [← Finset.mul_sum, tele]
      _ ≤ 3 / ε ^ 2 * N * Real.log N := by
          have hl : 0 ≤ Real.log (u K) := Real.log_nonneg (inv K).1
          rw [hu0]
          have : 0 ≤ 3 / ε ^ 2 * (N : ℝ) := by positivity
          nlinarith
  have hnn : ∀ k, 0 ≤ u k - 1 := fun k => by linarith [(inv k).1]
  have hs : Summable (fun k => u k - 1) := summable_of_sum_range_le hnn partial_le
  exact ⟨hs, Real.tsum_le_of_sum_range_le hnn partial_le⟩
