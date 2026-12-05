import OMAReductions.R_Erdos357_erdos_357_parts_i_R1_H2_R1

/-!
Bridge from the cleared-denominator form to the `ε` form: if for every `m ≥ 1` the count
times `m` is at most `c` for large `c`, then given `ε > 0` take `m = ⌈1/ε⌉₊ + 1`, so
`card ≤ c / m ≤ ε * c` since `1 ≤ ε * m`.
-/

namespace OMABridge357

theorem eps_bound (ε : ℝ) (hε : 0 < ε) (n c : ℕ) (h : (⌈1 / ε⌉₊ + 1) * n ≤ c) :
    (n : ℝ) ≤ ε * c := by
  have hR : ((⌈1 / ε⌉₊ : ℝ) + 1) * (n : ℝ) ≤ (c : ℝ) := by exact_mod_cast h
  have hceil : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
  have h1 : 1 ≤ ε * ((⌈1 / ε⌉₊ : ℝ) + 1) := by
    rw [div_le_iff₀ hε] at hceil
    nlinarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end OMABridge357

theorem OMA.solution : OMA.R_Erdos357_erdos_357_parts_i_R1_H2_R1.H1 := by
  intro h j hj ε hε
  obtain ⟨C, hC⟩ := h j hj (⌈1 / ε⌉₊ + 1) (by omega)
  exact ⟨C, fun c hc k a hm hd => OMABridge357.eps_bound ε hε _ c (hC c hc k a hm hd)⟩
