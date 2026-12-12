import OMAReductions.R_mo_250128_R1_H2_R1

private def shortGaussProduct (n : ℕ) : GaussianInt :=
  ∏ k ∈ Finset.range n, (⟨1, (k : ℤ) + 1⟩ : GaussianInt)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked : ∀ i : Fin 129, 5 ≤ i.val →
    ¬ (shortGaussProduct i.val).re ∣ (shortGaussProduct i.val).im := by decide

theorem OMA.solution : OMA.R_mo_250128_R1_H2_R1.H2 := by
  intro n hn hupper
  dsimp only
  intro h
  exact checked ⟨n, Nat.lt_succ_of_le hupper⟩ hn h
