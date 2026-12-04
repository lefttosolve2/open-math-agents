import OMAStatements.S_arxiv_2105_06985

namespace OMA.X_arxiv_2105_06985
open Set

lemma gb_le (K ε x T : ℝ) (hK : 0 ≤ K) (hε : 0 ≤ ε) (hx : 0 ≤ x) (hxT : x ≤ T) :
    gronwallBound 0 K ε x ≤ ε * (T + 1) * Real.exp (K * T) := by
  have hexp : Real.exp (K * x) ≤ Real.exp (K * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxT hK)
  have h1 : 1 ≤ Real.exp (K * T) := Real.one_le_exp (mul_nonneg hK (hx.trans hxT))
  rcases hK.eq_or_lt with h | h
  · subst h
    rw [gronwallBound_K0]; simp only [zero_add, zero_mul, Real.exp_zero, mul_one]
    nlinarith
  · rw [gronwallBound_of_K_ne_0 h.ne']
    simp only [zero_mul, zero_add]
    -- exp(Kx) - 1 ≤ K x exp(K x)
    have h2 : Real.exp (K * x) - 1 ≤ K * x * Real.exp (K * x) := by
      have := Real.add_one_le_exp (-(K * x))
      have e : Real.exp (-(K * x)) * Real.exp (K * x) = 1 := by
        rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (K * x)]
    have h3 : ε / K * (Real.exp (K * x) - 1) ≤ ε * x * Real.exp (K * x) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ h]
      nlinarith [mul_le_mul_of_nonneg_left h2 hε]
    have h4 : ε * x * Real.exp (K * x) ≤ ε * (T + 1) * Real.exp (K * T) := by
      apply mul_le_mul _ hexp (Real.exp_pos _).le (by nlinarith)
      nlinarith
    linarith

end OMA.X_arxiv_2105_06985

open Set OMA.X_arxiv_2105_06985 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2105_06985.main := by
  intro r L δ T x y _ hL hδ hT hx0 hy0 hx hy
  have pt : ∀ t ∈ Icc (0 : ℝ) T, |x t - y t| ≤ δ * (T + 1) * Real.exp (L * T) := by
    have hcont : ContinuousOn (fun t => x t - y t) (Icc 0 T) := by
      intro t ht
      exact (((hx t ht.1).continuousWithinAt.sub (hy t ht.1).continuousWithinAt).mono
        Icc_subset_Ici_self)
    have hder : ∀ t ∈ Ico (0 : ℝ) T, HasDerivWithinAt (fun t => x t - y t)
        (Real.sqrt (2 * r t (x t)) - (Real.sqrt (2 * r t (y t)) + δ)) (Ici t) t := by
      intro t ht
      exact ((hx t ht.1).sub (hy t ht.1)).mono (Ici_subset_Ici.mpr ht.1)
    have hb : ∀ t ∈ Ico (0 : ℝ) T,
        ‖Real.sqrt (2 * r t (x t)) - (Real.sqrt (2 * r t (y t)) + δ)‖ ≤
          (L : ℝ) * ‖x t - y t‖ + δ := by
      intro t ht
      have := hL t ht.1 t ht.1 (x t) (y t)
      rw [sub_self, abs_zero, zero_add] at this
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      calc |Real.sqrt (2 * r t (x t)) - (Real.sqrt (2 * r t (y t)) + δ)|
          = |(Real.sqrt (2 * r t (x t)) - Real.sqrt (2 * r t (y t))) + (-δ)| := by ring_nf
        _ ≤ |Real.sqrt (2 * r t (x t)) - Real.sqrt (2 * r t (y t))| + |-δ| := abs_add_le _ _
        _ ≤ (L : ℝ) * |x t - y t| + δ := by rw [abs_neg, abs_of_pos hδ]; linarith
    have G := norm_le_gronwallBound_of_norm_deriv_right_le hcont hder
      (by simp [hx0, hy0] : ‖x 0 - y 0‖ ≤ 0) hb
    intro t ht
    have := G t ht
    rw [Real.norm_eq_abs, sub_zero] at this
    exact this.trans (gb_le _ _ _ _ L.2 hδ.le ht.1 ht.2)
  apply csSup_le
  · exact ⟨_, ⟨0, ⟨le_refl _, hT.le⟩, rfl⟩⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact pt t ht
