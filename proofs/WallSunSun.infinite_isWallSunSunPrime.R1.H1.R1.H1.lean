import OMAReductions.R_WallSunSun_infinite_isWallSunSunPrime_R1_H1_R1
import Mathlib

/-!
For `n ≥ 2` write `n ! = 2 * (k + 1)`. The doubling identity
`fib (2 * (k + 1)) = fib (k + 1) * (fib k + fib (k + 2))` shows that a divisor of either factor
at the halved index divides `fib (n !)`.
-/

namespace WallSunSunBridge

theorem fib_double (k : ℕ) :
    Nat.fib (2 * (k + 1)) = Nat.fib (k + 1) * (Nat.fib k + Nat.fib (k + 2)) := by
  have h3 : Nat.fib (k + 1 + 1) = Nat.fib k + Nat.fib (k + 1) := Nat.fib_add_two
  rw [Nat.fib_two_mul, h3]
  congr 1
  omega

end WallSunSunBridge

theorem OMA.solution : OMA.R_WallSunSun_infinite_isWallSunSunPrime_R1_H1_R1.H1 := by
  intro h B
  obtain ⟨n, hB, h2, p, hnp, hp, hdiv⟩ := h B
  refine ⟨n, hB, p, hnp, hp, ?_⟩
  obtain ⟨m, hm⟩ : 2 ∣ n.factorial := Nat.dvd_factorial (by norm_num) h2
  have hpos := Nat.factorial_pos n
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = k + 1 := ⟨m - 1, by omega⟩
  have hhalf : n.factorial / 2 = k + 1 := by omega
  rw [hhalf] at hdiv
  rw [hm, WallSunSunBridge.fib_double]
  rcases hdiv with h1 | h1
  · exact Dvd.dvd.mul_right h1 _
  · have e : k + 1 - 1 = k := by omega
    rw [e] at h1
    exact Dvd.dvd.mul_left h1 _
