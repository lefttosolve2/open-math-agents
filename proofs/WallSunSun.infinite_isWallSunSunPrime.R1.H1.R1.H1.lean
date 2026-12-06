import OMAReductions.R_WallSunSun_infinite_isWallSunSunPrime_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_WallSunSun_infinite_isWallSunSunPrime_R1_H1_R1.H1 := by
  intro hyp B
  obtain ⟨n, hBn, h2, p, hnp, hp, hd⟩ := hyp B
  refine ⟨n, hBn, p, hnp, hp, ?_⟩
  have hfac : 2 ∣ n.factorial := Nat.dvd_factorial (by norm_num) h2
  obtain ⟨m, hm⟩ := hfac
  have hm2 : n.factorial / 2 = m := by omega
  have hpos : 0 < n.factorial := Nat.factorial_pos n
  obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
  rw [hm2] at hd
  have hfib : Nat.fib n.factorial = Nat.fib (t + 1) * (Nat.fib t + Nat.fib (t + 2)) := by
    rw [hm, Nat.fib_two_mul, Nat.fib_add_two]
    congr 1
    have := Nat.fib_add_two (n := t)
    omega
  rw [hfib]
  rcases hd with hd | hd
  · exact Dvd.dvd.mul_right hd _
  · simp only [Nat.add_sub_cancel] at hd
    exact Dvd.dvd.mul_left hd _
