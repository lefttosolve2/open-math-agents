import OMAStatements.S_arxiv_2603_26921
import Mathlib

namespace A260326921

open OMA.S_arxiv_2603_26921

lemma cont_tanh : Continuous Real.tanh := by
  have : Real.tanh = fun x => Real.sinh x / Real.cosh x := by
    funext x; exact Real.tanh_eq_sinh_div_cosh x
  rw [this]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'

lemma gate_mem (a b x : ℝ) : 0 ≤ gate a b x ∧ gate a b x ≤ 1 := by
  unfold gate
  have h1 := Real.tanh_lt_one ((x - a) / b)
  have h2 := Real.neg_one_lt_tanh ((x - a) / b)
  constructor <;> linarith

lemma gate_cont (a b : ℝ) : Continuous (gate a b) := by
  unfold gate
  exact (continuous_const.add (cont_tanh.comp ((continuous_id.sub continuous_const).div_const b))).div_const 2

theorem final : ∀ C φ gCa gK gL VCa VK VL V₁ V₂ V₃ V₄ I : ℝ,
    C ≠ 0 → 0 < gCa → 0 < gK → 0 < gL → V₂ ≠ 0 → V₄ ≠ 0 →
    ∃ V N : ℝ, dV C gCa gK gL VCa VK VL V₁ V₂ I V N = 0 ∧ dN φ V₃ V₄ V N = 0 := by
  intro C φ gCa gK gL VCa VK VL V₁ V₂ V₃ V₄ I hC hCa hK hL _ _
  let F : ℝ → ℝ := fun V => -gCa * gate V₁ V₂ V * (V - VCa) - gK * gate V₃ V₄ V * (V - VK)
    - gL * (V - VL) + I
  have hF : Continuous F := by
    have h1 := gate_cont V₁ V₂
    have h2 := gate_cont V₃ V₄
    fun_prop
  set hi := max (max VCa VK) (VL + (|I| + 1) / gL) with hhi
  set lo := min (min VCa VK) (VL - (|I| + 1) / gL) with hlo
  have hdiv : gL * ((|I| + 1) / gL) = |I| + 1 := by field_simp
  have hFhi : F hi ≤ 0 := by
    have a1 : VCa ≤ hi := le_trans (le_max_left _ _) (le_max_left _ _)
    have a2 : VK ≤ hi := le_trans (le_max_right _ _) (le_max_left _ _)
    have a3 : VL + (|I| + 1) / gL ≤ hi := le_max_right _ _
    obtain ⟨g1, _⟩ := gate_mem V₁ V₂ hi
    obtain ⟨g2, _⟩ := gate_mem V₃ V₄ hi
    have t1 : 0 ≤ gCa * gate V₁ V₂ hi * (hi - VCa) := by
      apply mul_nonneg (mul_nonneg hCa.le g1); linarith
    have t2 : 0 ≤ gK * gate V₃ V₄ hi * (hi - VK) := by
      apply mul_nonneg (mul_nonneg hK.le g2); linarith
    have t3 : |I| + 1 ≤ gL * (hi - VL) := by
      rw [← hdiv]; exact mul_le_mul_of_nonneg_left (by linarith) hL.le
    have := le_abs_self I
    show -gCa * gate V₁ V₂ hi * (hi - VCa) - gK * gate V₃ V₄ hi * (hi - VK)
      - gL * (hi - VL) + I ≤ 0
    nlinarith
  have hFlo : 0 ≤ F lo := by
    have a1 : lo ≤ VCa := le_trans (min_le_left _ _) (min_le_left _ _)
    have a2 : lo ≤ VK := le_trans (min_le_left _ _) (min_le_right _ _)
    have a3 : lo ≤ VL - (|I| + 1) / gL := min_le_right _ _
    obtain ⟨g1, _⟩ := gate_mem V₁ V₂ lo
    obtain ⟨g2, _⟩ := gate_mem V₃ V₄ lo
    have t1 : gCa * gate V₁ V₂ lo * (lo - VCa) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hCa.le g1); linarith
    have t2 : gK * gate V₃ V₄ lo * (lo - VK) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hK.le g2); linarith
    have t3 : |I| + 1 ≤ gL * (VL - lo) := by
      rw [← hdiv]; exact mul_le_mul_of_nonneg_left (by linarith) hL.le
    have := neg_abs_le I
    show 0 ≤ -gCa * gate V₁ V₂ lo * (lo - VCa) - gK * gate V₃ V₄ lo * (lo - VK)
      - gL * (lo - VL) + I
    nlinarith
  have hle : lo ≤ hi := by
    have : lo ≤ VCa := le_trans (min_le_left _ _) (min_le_left _ _)
    have : VCa ≤ hi := le_trans (le_max_left _ _) (le_max_left _ _)
    linarith
  obtain ⟨V, _, hV⟩ := intermediate_value_Icc' hle hF.continuousOn ⟨hFhi, hFlo⟩
  refine ⟨V, gate V₃ V₄ V, ?_, ?_⟩
  · unfold dV
    have : -gCa * gate V₁ V₂ V * (V - VCa) - gK * gate V₃ V₄ V * (V - VK) - gL * (V - VL) + I
      = 0 := hV
    rw [this, zero_div]
  · unfold dN
    simp

end A260326921

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_26921.main := A260326921.final
