import OMAStatements.S_mo_269576
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269576.main) := by
  rintro ⟨X, _, _, _, hinf, h⟩
  obtain ⟨R, f, -, hR, hsep⟩ := exists_seq_norm_le_one_le_norm_sub (𝕜 := ℝ) hinf
  have hno : ¬ ∃ y : X, MapClusterPt y Filter.atTop f := by
    rintro ⟨y, hy⟩
    have hfr : ∃ᶠ n in Filter.atTop, f n ∈ Metric.ball y (1 / 2) :=
      hy.frequently (Metric.ball_mem_nhds y (by norm_num))
    rw [Filter.frequently_atTop] at hfr
    obtain ⟨n, -, hn⟩ := hfr 0
    obtain ⟨m, hm, hm'⟩ := hfr (n + 1)
    have hne : m ≠ n := by omega
    have h1 := hsep hne
    have h2 : dist (f m) (f n) < 1 := by
      calc dist (f m) (f n) ≤ dist (f m) y + dist (f n) y := dist_triangle_right _ _ _
        _ < 1 / 2 + 1 / 2 := add_lt_add (Metric.mem_ball.1 hm') (Metric.mem_ball.1 hn)
        _ = 1 := by norm_num
    rw [dist_eq_norm] at h2
    linarith
  have htop := (h ℕ f).1 hno
  have hle : Filter.liminf (fun i => (‖f i‖₊ : ENNReal)) Filter.atTop ≤ ENNReal.ofReal R := by
    apply Filter.liminf_le_of_frequently_le'
    apply Filter.Frequently.of_forall
    intro n
    have : (‖f n‖₊ : ENNReal) = ENNReal.ofReal ‖f n‖ := by
      rw [ENNReal.ofReal, Real.toNNReal_of_nonneg (norm_nonneg _)]; rfl
    rw [this]
    exact ENNReal.ofReal_le_ofReal (hR n)
  rw [htop] at hle
  exact ENNReal.ofReal_ne_top (top_le_iff.1 hle)
