import OMAStatements.S_arxiv_2603_26921
import Mathlib

open OMA.S_arxiv_2603_26921

lemma tanh_cont_aux : Continuous Real.tanh := by
  have : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [this]
  exact Real.continuous_sinh.div Real.continuous_cosh (fun x => (Real.cosh_pos x).ne')

lemma gate_cont_aux (a b : ℝ) : Continuous (gate a b) := by
  unfold gate
  exact (continuous_const.add (tanh_cont_aux.comp
    ((continuous_id.sub continuous_const).div_const b))).div_const 2

lemma gate_bounds_aux (a b x : ℝ) : 0 ≤ gate a b x ∧ gate a b x ≤ 1 := by
  unfold gate
  have h1 := Real.tanh_lt_one ((x - a) / b)
  have h2 := Real.neg_one_lt_tanh ((x - a) / b)
  constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_26921.main := by
  intro C φ gCa gK gL VCa VK VL V₁ V₂ V₃ V₄ I hC hCa hK hL _ _
  let f : ℝ → ℝ := fun V => -gCa * gate V₁ V₂ V * (V - VCa) - gK * gate V₃ V₄ V * (V - VK) -
    gL * (V - VL) + I
  have hf : Continuous f := by
    have h1 := gate_cont_aux V₁ V₂
    have h2 := gate_cont_aux V₃ V₄
    simp only [f]
    fun_prop
  set M := |VCa| + |VK| + |VL| + |I| / gL + 1 with hM
  have hIM : gL * (|I| / gL) = |I| := by field_simp
  have hM0 : 0 ≤ |I| / gL := div_nonneg (abs_nonneg _) hL.le
  have hfa : 0 < f (-M) := by
    obtain ⟨g1, -⟩ := gate_bounds_aux V₁ V₂ (-M)
    obtain ⟨g2, -⟩ := gate_bounds_aux V₃ V₄ (-M)
    have a1 : -M - VCa ≤ 0 := by
      have := le_abs_self (-VCa); have := abs_nonneg VK; have := abs_nonneg VL
      rw [abs_neg] at *; linarith
    have a2 : -M - VK ≤ 0 := by
      have := neg_abs_le VK; have := abs_nonneg VCa; have := abs_nonneg VL; linarith
    have a3 : -M - VL ≤ -(|I| / gL) - 1 := by
      have := neg_abs_le VL; have := abs_nonneg VCa; have := abs_nonneg VK; linarith
    have t1 : 0 ≤ -gCa * gate V₁ V₂ (-M) * (-M - VCa) := by
      have := mul_nonneg hCa.le g1; nlinarith
    have t2 : 0 ≤ -gK * gate V₃ V₄ (-M) * (-M - VK) := by
      have := mul_nonneg hK.le g2; nlinarith
    have t3 : 0 < -gL * (-M - VL) + I := by
      have := neg_abs_le I
      nlinarith
    simp only [f]; linarith
  have hfb : f M < 0 := by
    obtain ⟨g1, -⟩ := gate_bounds_aux V₁ V₂ M
    obtain ⟨g2, -⟩ := gate_bounds_aux V₃ V₄ M
    have a1 : 0 ≤ M - VCa := by
      have := le_abs_self VCa; have := abs_nonneg VK; have := abs_nonneg VL; linarith
    have a2 : 0 ≤ M - VK := by
      have := le_abs_self VK; have := abs_nonneg VCa; have := abs_nonneg VL; linarith
    have a3 : |I| / gL + 1 ≤ M - VL := by
      have := le_abs_self VL; have := abs_nonneg VCa; have := abs_nonneg VK; linarith
    have t1 : -gCa * gate V₁ V₂ M * (M - VCa) ≤ 0 := by
      have := mul_nonneg (mul_nonneg hCa.le g1) a1; nlinarith
    have t2 : -gK * gate V₃ V₄ M * (M - VK) ≤ 0 := by
      have := mul_nonneg (mul_nonneg hK.le g2) a2; nlinarith
    have t3 : -gL * (M - VL) + I < 0 := by
      have := le_abs_self I
      nlinarith
    simp only [f]; linarith
  have hMpos : -M ≤ M := by
    have := abs_nonneg VCa; have := abs_nonneg VK; have := abs_nonneg VL; linarith
  obtain ⟨V, -, hfV⟩ := intermediate_value_Icc' hMpos hf.continuousOn ⟨hfb.le, hfa.le⟩
  refine ⟨V, gate V₃ V₄ V, ?_, ?_⟩
  · simp only [dV]
    have : f V = 0 := hfV
    simp only [f] at this
    rw [this, zero_div]
  · simp [dN]
