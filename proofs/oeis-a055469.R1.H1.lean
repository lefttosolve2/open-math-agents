import OMAReductions.R_oeis_a055469_R1
import Mathlib

private lemma two_dvd_mul_succ (n : ℕ) : 2 ∣ n * (n + 1) := by
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (2 * m + 1), by ring⟩
  · exact ⟨(2 * m + 1) * (m + 1), by ring⟩

theorem OMA.solution : OMA.R_oeis_a055469_R1.H1 := by
  intro a ha b hb hab
  dsimp only at hab
  have hdiv : a * (a + 1) / 2 = b * (b + 1) / 2 := by omega
  have ha2 : a * (a + 1) / 2 * 2 = a * (a + 1) := Nat.div_mul_cancel (two_dvd_mul_succ a)
  have hb2 : b * (b + 1) / 2 * 2 = b * (b + 1) := Nat.div_mul_cancel (two_dvd_mul_succ b)
  have hmul : a * (a + 1) = b * (b + 1) := by omega
  nlinarith
