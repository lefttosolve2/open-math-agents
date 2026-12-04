import OMAStatements.S_arxiv_2105_06985
import Mathlib.Analysis.ODE.Gronwall

open Set

private lemma trajectoryBound {K δ T : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) :
    gronwallBound 0 K δ T ≤ δ * (T + 1) * Real.exp (K * T) := by
  by_cases hz : K = 0
  · subst K
    simp [gronwallBound]
    linarith
  have hpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hz)
  have h := Real.add_one_le_exp (-(K * T))
  rw [Real.exp_neg, ← one_div] at h
  have he := (le_div_iff₀ (Real.exp_pos _)).mp h
  have hlin : Real.exp (K * T) - 1 ≤ K * T * Real.exp (K * T) := by
    linarith
  simp only [gronwallBound, if_neg hz, zero_mul, zero_add]
  calc
    δ / K * (Real.exp (K * T) - 1) ≤ δ / K * (K * T * Real.exp (K * T)) :=
      mul_le_mul_of_nonneg_left hlin (div_nonneg hδ hK)
    _ = δ * T * Real.exp (K * T) := by field_simp
    _ ≤ δ * (T + 1) * Real.exp (K * T) := by
      gcongr
      linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2105_06985.main := by
  intro r L δ T x y _ hLip hδ hT hx0 hy0 hx hy
  let v := fun t z => Real.sqrt (2 * r t z)
  let d := fun t => v t (x t) - (v t (y t) + δ)
  have hd (t : ℝ) (ht : 0 ≤ t) :
      HasDerivWithinAt (fun s => x s - y s) (d t) (Ici 0) t :=
    (hx t ht).sub (hy t ht)
  have hder (t : ℝ) (ht : t ∈ Ico 0 T) :
      HasDerivWithinAt (fun s => x s - y s) (d t) (Ici t) t :=
    (hd t ht.1).mono (fun _ hs => ht.1.trans hs)
  have hbound (t : ℝ) (ht : t ∈ Ico 0 T) :
      ‖d t‖ ≤ (L : ℝ) * ‖x t - y t‖ + δ := by
    have hl : |v t (x t) - v t (y t)| ≤ (L : ℝ) * |x t - y t| := by
      simpa [v] using hLip t ht.1 t ht.1 (x t) (y t)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp only [d]
    rw [← sub_sub]
    calc
      _ ≤ |v t (x t) - v t (y t)| + |δ| := abs_sub _ _
      _ ≤ _ := by simpa [abs_of_pos hδ] using add_le_add_right hl δ
  have hc : ContinuousOn (fun s => x s - y s) (Icc 0 T) :=
    fun t ht => (hd t ht.1).continuousWithinAt.mono (fun _ hs => hs.1)
  have hinit : ‖x 0 - y 0‖ ≤ (0 : ℝ) := by simp [hx0, hy0]
  apply csSup_le ((nonempty_Icc.mpr hT.le).image _)
  rintro _ ⟨t, ht, rfl⟩
  have h := norm_le_gronwallBound_of_norm_deriv_right_le hc hder hinit hbound t ht
  simp only [Real.norm_eq_abs, sub_zero] at h
  exact h.trans (((gronwallBound_mono (le_refl 0) hδ.le L.coe_nonneg) ht.2).trans
    (trajectoryBound L.coe_nonneg hδ.le))
