import OMAStatements.S_arxiv_1912_06771

namespace OMA.R_arxiv_1912_06771_R1

open Filter Topology

def H1 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ h in atTop,
      (OMA.S_arxiv_1912_06771.mixingTime d h ε : ℝ) ≤
        (1 + δ) * ((OMA.S_arxiv_1912_06771.nodeCount d h : ℝ) ^ 2 *
          Real.log (OMA.S_arxiv_1912_06771.nodeCount d h : ℝ) / ((d : ℝ) - 1))

def H2 : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ h in atTop,
      (1 - δ) * ((OMA.S_arxiv_1912_06771.nodeCount d h : ℝ) ^ 2 *
          Real.log (OMA.S_arxiv_1912_06771.nodeCount d h : ℝ) / ((d : ℝ) - 1)) ≤
        (OMA.S_arxiv_1912_06771.mixingTime d h ε : ℝ)

lemma two_le_nodeCount {d h : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h) :
    2 ≤ OMA.S_arxiv_1912_06771.nodeCount d h := by
  have h1 : 1 ∈ Finset.range (h + 1) := Finset.mem_range.mpr (by omega)
  have hle : d ^ 1 ≤ ∑ i ∈ Finset.range (h + 1), d ^ i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) h1
  simpa [OMA.S_arxiv_1912_06771.nodeCount] using hd.trans (by simpa using hle)

lemma denom_pos {d h : ℕ} (hd : 2 ≤ d) (hh : 1 ≤ h) :
    0 < (OMA.S_arxiv_1912_06771.nodeCount d h : ℝ) ^ 2 *
      Real.log (OMA.S_arxiv_1912_06771.nodeCount d h : ℝ) / ((d : ℝ) - 1) := by
  have hn : (2 : ℝ) ≤ (OMA.S_arxiv_1912_06771.nodeCount d h : ℝ) := by
    exact_mod_cast two_le_nodeCount hd hh
  have hlog : 0 < Real.log (OMA.S_arxiv_1912_06771.nodeCount d h : ℝ) :=
    Real.log_pos (by linarith)
  have hd_pos : 0 < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  positivity

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_1912_06771.main := by
  intro h1 h2 d hd ε hε0 hε1
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun b hb => ?_⟩
  · have hδ : 0 < (1 - a) / 2 := by linarith
    have h_low := h2 d hd ε hε0 hε1 ((1 - a) / 2) hδ
    filter_upwards [h_low, eventually_ge_atTop 1] with h hh_low hh1
    have hden := denom_pos hd hh1
    exact (lt_div_iff₀ hden).mpr (by nlinarith)
  · have hδ : 0 < (b - 1) / 2 := by linarith
    have h_upp := h1 d hd ε hε0 hε1 ((b - 1) / 2) hδ
    filter_upwards [h_upp, eventually_ge_atTop 1] with h hh_upp hh1
    have hden := denom_pos hd hh1
    exact (div_lt_iff₀ hden).mpr (by nlinarith)

end OMA.R_arxiv_1912_06771_R1
