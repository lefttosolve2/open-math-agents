import OMAReductions.R_oeis_a236508_R1
import Mathlib

namespace A236508Vac

theorem vac (n : ℕ) (h1 : n ≤ 100) (h2 : 146 < n) : False := by omega

end A236508Vac

open A236508Vac in
theorem OMA.solution : OMA.R_oeis_a236508_R1.H1 := by
  exact fun n h1 h2 => (vac n h1 h2).elim
