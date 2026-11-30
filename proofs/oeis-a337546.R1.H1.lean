import OMAReductions.R_oeis_a337546_R1

open Filter Topology

namespace A9Bridge

theorem pt {X Y : ℕ} {A B : ℤ} (hA : 0 < A) (k : ℕ)
    (h : ((k : ℤ) + 1) * |A * (X : ℤ) - B * (Y : ℤ)| < A * (Y : ℤ)) :
    (0 : ℝ) < Y ∧ |(X : ℝ) / Y - B / A| < 1 / ((k : ℝ) + 1) := by
  have hAr : (0:ℝ) < A := by exact_mod_cast hA
  have hy : (0:ℤ) < A * (Y : ℤ) := lt_of_le_of_lt (by positivity) h
  have hyz : (0:ℤ) < (Y : ℤ) := pos_of_mul_pos_right hy hA.le
  have hyr : (0:ℝ) < (Y : ℝ) := by exact_mod_cast hyz
  refine ⟨hyr, ?_⟩
  have h2 : ((k:ℝ) + 1) * |(A:ℝ) * (X : ℝ) - (B:ℝ) * (Y : ℝ)| < (A:ℝ) * (Y : ℝ) := by
    exact_mod_cast h
  have e : (X : ℝ) / Y - B / A = ((A:ℝ) * X - B * Y) / (A * Y) := by
    field_simp
  have hk1 : (0:ℝ) < (k:ℝ) + 1 := by positivity
  rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < A * Y), div_lt_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, one_mul, lt_div_iff₀ hk1]
  linarith

theorem ratioS {x y : ℕ → ℕ} {A B : ℤ} {c : ℝ} (hA : 0 < A) (hc : (B : ℝ) / A = c) (S : Set ℕ)
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, n ∈ S →
      ((k : ℤ) + 1) * |A * (x n : ℤ) - B * (y n : ℤ)| < A * (y n : ℤ)) :
    Tendsto (fun n => (x n : ℝ) / (y n : ℝ)) (atTop ⊓ 𝓟 S) (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  rw [Filter.eventually_inf_principal, Filter.eventually_atTop]
  refine ⟨N, fun n hn hS => ?_⟩
  rw [Real.dist_eq, ← hc]
  exact (pt hA k (hN n hn hS)).2.trans hk

theorem ratio {x y : ℕ → ℕ} {A B : ℤ} {c : ℝ} (hA : 0 < A) (hc : (B : ℝ) / A = c)
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      ((k : ℤ) + 1) * |A * (x n : ℤ) - B * (y n : ℤ)| < A * (y n : ℤ)) :
    Tendsto (fun n => (x n : ℝ) / (y n : ℝ)) atTop (𝓝 c) := by
  have := ratioS (x := x) (y := y) hA hc Set.univ (fun k => by
    obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun n hn _ => hN n hn⟩)
  simpa using this

end A9Bridge

theorem OMA.solution : OMA.R_oeis_a337546_R1.H1 := by
  rintro ⟨h1, h2, h3, h4⟩
  exact ⟨h1, A9Bridge.ratio (x := fun n => ((Finset.Icc 1 n).filter fun i => OMA.S_oeis_a337546.a i = 0).card)
    (y := fun n => n) (A := 2) (B := 1) (by norm_num) (by norm_num) h2, h3, h4⟩
