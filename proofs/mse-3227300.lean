import OMAStatements.S_mse_3227300
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3227300.main := by
  intro n
  constructor
  · rintro ⟨h0, h2, h6, h8, h12, h14⟩
    have key : ∀ m, Nat.Prime m → 5 ∣ m → m = 5 := fun m hm hd =>
      ((Nat.prime_dvd_prime_iff_eq (by norm_num) hm).mp hd).symm
    have hr : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
    rcases hr with hr | hr | hr | hr | hr
    · have := key n h0 (by omega)
      omega
    · have := key (n + 14) h14 (by omega)
      omega
    · have := key (n + 8) h8 (by omega)
      omega
    · have := key (n + 2) h2 (by omega)
      have hn : n = 3 := by omega
      subst hn
      norm_num at h6
    · have := key (n + 6) h6 (by omega)
      omega
  · rintro rfl
    norm_num
