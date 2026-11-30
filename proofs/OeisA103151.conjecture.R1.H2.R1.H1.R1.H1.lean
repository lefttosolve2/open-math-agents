import OMAReductions.R_OeisA103151_conjecture_R1_H2_R1_H1_R1
import Mathlib

/-! A finite check over n ≤ 120, carried out by kernel evaluation. -/

theorem A103151Small : ∀ n : ℕ, n ≤ 120 → 4 ≤ n → n % 3 = 2 → ¬ (n - 1).Prime → n % 2 = 0 →
    OeisA103151.a n ≥ 1 := by
  unfold OeisA103151.a
  decide +kernel

theorem OMA.solution : OMA.R_OeisA103151_conjecture_R1_H2_R1_H1_R1.H1 :=
  fun n h4 h120 h3 hp h2 => A103151Small n h120 h4 h3 hp h2
