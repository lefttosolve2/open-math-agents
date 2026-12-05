import OMAStatements.S_mo_100254
import Mathlib

open OMA.S_mo_100254

private theorem likelihood_nonneg (p : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n) (w : List ℕ) :
    0 ≤ likelihood p w := by
  induction w with
  | nil => simp [likelihood]
  | cons n w ih => exact mul_nonneg (hp n) ih

private theorem scaled_likelihood_le (p q : ℕ → ℝ) (hp : ∀ n, 0 ≤ p n)
    (hq : ∀ n, p n / 2 ≤ q n) (w : List ℕ) :
    likelihood (fun n => p n / 2) w ≤ likelihood q w := by
  induction w with
  | nil => simp [likelihood]
  | cons n w ih =>
    exact mul_le_mul (hq n) ih
      (likelihood_nonneg _ (fun i => by have := hp i; positivity) _)
      ((by have := hp n; positivity : 0 ≤ p n / 2).trans (hq n))

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_100254.main := by
  rintro ⟨c, hc, h⟩
  let p (n : ℕ) : ℝ := (1 / 2)^n / 2
  have hp (n : ℕ) : 0 < p n := by dsimp [p]; positivity
  have hpSum : HasSum p 1 := by
    simpa [p] using hasSum_geometric_two.div_const (2 : ℝ)
  have hm : Summable (fun n : ℕ => -(n : ℝ) * p n) := by
    have hg := summable_pow_mul_geometric_of_norm_lt_one 1
      (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)
    simpa [p, pow_one, neg_mul, mul_div_assoc] using (hg.div_const (2 : ℝ)).neg
  let μ := ∑' n : ℕ, -(n : ℝ) * p n
  have hpLaw : UnboundedLaw p μ :=
    ⟨fun n => (hp n).le, hpSum, hm.hasSum, fun N => ⟨N, le_rfl, hp N⟩⟩
  obtain ⟨w, hw⟩ : ∃ w, 0 < c w := by
    by_contra! hn
    have hz : c = 0 := funext fun w => le_antisymm (hn w) (hc w)
    have he := (h p μ hpLaw).tsum_eq
    simp [hz] at he
    exact (Real.exp_pos μ).ne he
  have hwprod (v : List ℕ) : 0 < likelihood (fun n => p n / 2) v := by
    induction v with
    | nil => simp [likelihood]
    | cons n v ih =>
      exact mul_pos (by have := hp n; positivity) ih
  let L := c w * likelihood (fun n => p n / 2) w
  have hL : 0 < L := mul_pos hw (hwprod w)
  obtain ⟨M, hM⟩ := exists_nat_gt (μ - 2 * Real.log L)
  let q (n : ℕ) : ℝ := p n / 2 + if n = M then 1 / 2 else 0
  have hq (n : ℕ) : p n / 2 ≤ q n := by unfold q; split <;> linarith
  have hqpos (n : ℕ) : 0 < q n := lt_of_lt_of_le (by have := hp n; positivity) (hq n)
  have hδ : HasSum (fun n : ℕ => if n = M then (1 / 2 : ℝ) else 0) (1 / 2) :=
    hasSum_ite_eq M (1 / 2)
  have hδm : HasSum (fun n : ℕ => if n = M then -(M : ℝ) / 2 else 0) (-(M : ℝ) / 2) :=
    hasSum_ite_eq M (-(M : ℝ) / 2)
  have hqSum : HasSum q 1 := by
    have hsum : HasSum q ((1 : ℝ) / 2 + 1 / 2) := (hpSum.div_const (2 : ℝ)).add hδ
    rwa [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num] at hsum
  have hqm : HasSum (fun n : ℕ => -(n : ℝ) * q n) (μ / 2 - (M : ℝ) / 2) := by
    have hsum : HasSum (fun n : ℕ => (-(n : ℝ) * p n) / 2 +
        if n = M then -(M : ℝ) / 2 else 0) (μ / 2 + -(M : ℝ) / 2) :=
      (hm.hasSum.div_const (2 : ℝ)).add hδm
    have he (n : ℕ) : (-(n : ℝ) * p n) / 2 +
        (if n = M then -(M : ℝ) / 2 else 0) = -(n : ℝ) * q n := by
      by_cases hn : n = M <;> simp [q, hn] <;> ring
    rw [show μ / 2 - (M : ℝ) / 2 = μ / 2 + -(M : ℝ) / 2 by ring]
    exact (congrArg (fun f : ℕ → ℝ => HasSum f _) (funext he)) ▸ hsum
  have hf := h q _ ⟨fun n => (hqpos n).le, hqSum, hqm,
    fun N => ⟨N, le_rfl, hqpos N⟩⟩
  have hlower := le_hasSum hf w (fun v _ => mul_nonneg (hc v)
    (likelihood_nonneg _ (fun n => (hqpos n).le) v))
  have hupper : Real.exp (μ / 2 - (M : ℝ) / 2) < L := by
    rw [← Real.exp_log hL]
    exact Real.exp_lt_exp.mpr (by linarith)
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left
    (scaled_likelihood_le p q (fun n => (hp n).le) hq w) (hc w)).trans hlower)) hupper
