import OMAReductions.R_oeis_a077402_R1

namespace OMA.A077402H1

def checkLoop : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, x =>
    let d := Nat.digits 3 x
    (d.reverse != d) && checkLoop k (OMA.S_oeis_a077402.revAdd3 x)

theorem checkLoop_ok : checkLoop 51 103 = true := by
  decide +kernel

theorem checkLoop_sound : ∀ m x, checkLoop m x = true →
    ∀ k < m, ¬ OMA.S_oeis_a077402.isPalBase3 (Nat.iterate OMA.S_oeis_a077402.revAdd3 k x) := by
  intro m
  induction m with
  | zero => intro x _ k hk; omega
  | succ m ih =>
    intro x hc k hk
    simp only [checkLoop, Bool.and_eq_true, bne_iff_ne] at hc
    cases k with
    | zero =>
      simp only [Nat.iterate]
      exact hc.1
    | succ j =>
      rw [Function.iterate_succ_apply]
      exact ih (OMA.S_oeis_a077402.revAdd3 x) hc.2 j (by omega)

end OMA.A077402H1

theorem OMA.solution : OMA.R_oeis_a077402_R1.H1 := by
  intro k hk
  exact OMA.A077402H1.checkLoop_sound 51 103 OMA.A077402H1.checkLoop_ok k (by omega)
