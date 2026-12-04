import OMAStatements.S_arxiv_2602_18215
import Mathlib

-- Proof against a statement another account has sent (pull request 140967); not merged yet.

open Filter Topology

lemma OMA.arx260218215_lh (F F' G G' : ℝ → ℝ) (l : ℝ) (hF : ∀ x, HasDerivAt F (F' x) x)
    (hG : ∀ x, HasDerivAt G (G' x) x) (hG' : ∀ x, x ≠ 0 → G' x ≠ 0) (hF0 : F 0 = 0) (hG0 : G 0 = 0)
    (hlim : Tendsto (fun x => F' x / G' x) (𝓝[≠] 0) (𝓝 l)) :
    Tendsto (fun x => F x / G x) (𝓝[≠] 0) (𝓝 l) := by
  have tF : Tendsto F (𝓝 0) (𝓝 0) := by
    have := (hF 0).continuousAt.tendsto; rwa [hF0] at this
  have tG : Tendsto G (𝓝 0) (𝓝 0) := by
    have := (hG 0).continuousAt.tendsto; rwa [hG0] at this
  rw [← nhdsLT_sup_nhdsGT]
  apply Tendsto.sup
  · exact HasDerivAt.lhopital_zero_nhdsLT (Eventually.of_forall fun x => hF x)
      (Eventually.of_forall fun x => hG x)
      (eventually_nhdsWithin_of_forall fun x hx => hG' x (ne_of_lt hx))
      (tF.mono_left nhdsWithin_le_nhds) (tG.mono_left nhdsWithin_le_nhds)
      (hlim.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_lt hx)))
  · exact HasDerivAt.lhopital_zero_nhdsGT (Eventually.of_forall fun x => hF x)
      (Eventually.of_forall fun x => hG x)
      (eventually_nhdsWithin_of_forall fun x hx => hG' x (ne_of_gt hx))
      (tF.mono_left nhdsWithin_le_nhds) (tG.mono_left nhdsWithin_le_nhds)
      (hlim.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_gt hx)))

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_18215.main := by
  intro f hf hf1 hf2
  set D1 := deriv f with hD1def
  set D2 := deriv D1 with hD2def
  set D3 := deriv D2 with hD3def
  have hd0 : ∀ x, HasDerivAt f (D1 x) x := fun x => (hf x).hasDerivAt
  have hd1 : ∀ x, HasDerivAt D1 (D2 x) x := fun x => (hf1 x).hasDerivAt
  have hd2 : ∀ x, HasDerivAt D2 (D3 x) x := fun x => (hf2 x).hasDerivAt
  -- a(δ) = (D2 δ - D2 0)/δ → D3 0
  have ha : Tendsto (fun δ => (D2 δ - D2 0) / δ) (𝓝[≠] 0) (𝓝 (D3 0)) := by
    have := (hd2 0).tendsto_slope_zero
    refine this.congr (fun t => ?_)
    simp only [zero_add, smul_eq_mul]
    rw [inv_mul_eq_div]
  -- b(δ) = (D1 δ - D1 0 - D2 0 δ)/δ^2 → D3 0 / 2
  have hb : Tendsto (fun δ => (D1 δ - D1 0 - D2 0 * δ) / δ ^ 2) (𝓝[≠] 0) (𝓝 (D3 0 / 2)) := by
    refine OMA.arx260218215_lh (fun δ => D1 δ - D1 0 - D2 0 * δ) (fun δ => D2 δ - D2 0)
      (fun δ => δ ^ 2) (fun δ => 2 * δ) _ ?_ ?_ ?_ (by simp) (by simp) ?_
    · intro x
      exact (((hd1 x).sub_const (D1 0)).sub ((hasDerivAt_id x).const_mul (D2 0))).congr_deriv (by simp)
    · intro x
      exact (hasDerivAt_pow 2 x).congr_deriv (by push_cast; ring)
    · intro x hx; exact mul_ne_zero two_ne_zero hx
    · have := ha.div_const 2
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      field_simp
  -- c(δ) = (f δ - f 0 - D1 0 δ - D2 0 δ^2/2)/δ^3 → D3 0 / 6
  have hc : Tendsto (fun δ => (f δ - f 0 - D1 0 * δ - D2 0 * δ ^ 2 / 2) / δ ^ 3) (𝓝[≠] 0)
      (𝓝 (D3 0 / 6)) := by
    refine OMA.arx260218215_lh (fun δ => f δ - f 0 - D1 0 * δ - D2 0 * δ ^ 2 / 2)
      (fun δ => D1 δ - D1 0 - D2 0 * δ) (fun δ => δ ^ 3) (fun δ => 3 * δ ^ 2) _ ?_ ?_ ?_
      (by simp) (by simp) ?_
    · intro x
      have h1 := (((hd0 x).sub_const (f 0)).sub ((hasDerivAt_id x).const_mul (D1 0))).sub
        (((hasDerivAt_pow 2 x).const_mul (D2 0)).div_const 2)
      refine h1.congr_deriv ?_
      push_cast; ring
    · intro x
      exact (hasDerivAt_pow 3 x).congr_deriv (by push_cast; ring)
    · intro x hx; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hx)
    · have := hb.div_const 3
      rw [show D3 0 / 2 / 3 = D3 0 / 6 by ring] at this
      refine this.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      field_simp
  have hsum := (ha.sub (hb.const_mul 2)).add (hc.const_mul 2)
  have hval : D3 0 - 2 * (D3 0 / 2) + 2 * (D3 0 / 6) = D3 0 / 3 := by ring
  rw [hval] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : δ ≠ 0 := hδ
  field_simp
  ring
