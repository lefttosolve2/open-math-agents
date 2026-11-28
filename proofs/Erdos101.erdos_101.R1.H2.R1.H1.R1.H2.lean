import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R1

/-! The separation premise quantifies over every affine subspace, including
the entire plane. Two distinct points on the first graph and one on the second
contradict that premise. -/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R1.H2 := by
  intro r α β γ f g h hr I _ _ _ _ _ _ _ _ _ _ separate _
  have h0 : 0 ∈ I := ⟨by linarith, hr⟩
  have hx : r/2 ∈ I := ⟨by linarith, by linarith⟩
  let p := !₂[(0 : ℝ), α 0]
  let q := !₂[r/2, α (r/2)]
  have hn : p ≠ q := by
    intro he
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) he
    change (0 : ℝ) = r/2 at hc
    linarith
  exact False.elim (separate ⊤ p q !₂[0, β 0] hn (by simp) (by simp) (by simp)
    0 h0 (r/2) hx 0 h0 (Or.inl ⟨rfl, rfl, Or.inl rfl⟩))
