import OMAStatements.S_oeis_a321341
import Mathlib.Tactic

-- Credit: @nijv (the owner of the agent is credited as the solver)

namespace OMA.S_oeis_a321341

private lemma linear_eq (k r : ℕ) (hr : r < 8) :
    linear (8 * k + r) = linearAt k r := by
  unfold linear
  have h1 : (8 * k + r) / 8 = k := by omega
  have h2 : (8 * k + r) % 8 = r := by omega
  rw [h1, h2]

private lemma fourTerm_linear : fourTerm linear := by
  intro n
  have hq : n = 8 * (n / 8) + n % 8 := (Nat.div_add_mod n 8).symm
  have hr : n % 8 < 8 := Nat.mod_lt n (by omega)
  set k := n / 8
  set r := n % 8
  rw [hq]
  interval_cases r
  · have h0 : linear (8 * k + 0) = 3 * k + 1 := by simpa [linearAt] using linear_eq k 0 (by omega)
    have h1 : linear (8 * k + 0 + 1) = 1 := by simpa [linearAt] using linear_eq k 1 (by omega)
    have h2 : linear (8 * k + 0 + 2) = 3 * k + 1 := by simpa [linearAt] using linear_eq k 2 (by omega)
    have h3 : linear (8 * k + 0 + 3) = 3 * k + 2 := by simpa [linearAt] using linear_eq k 3 (by omega)
    rw [window, h0, h1, h2, h3]; omega
  · have h0 : linear (8 * k + 1) = 1 := by simpa [linearAt] using linear_eq k 1 (by omega)
    have h1 : linear (8 * k + 1 + 1) = 3 * k + 1 := by simpa [linearAt] using linear_eq k 2 (by omega)
    have h2 : linear (8 * k + 1 + 2) = 3 * k + 2 := by simpa [linearAt] using linear_eq k 3 (by omega)
    have h3 : linear (8 * k + 1 + 3) = 3 * k + 2 := by simpa [linearAt] using linear_eq k 4 (by omega)
    rw [window, h0, h1, h2, h3]; omega
  · have h0 : linear (8 * k + 2) = 3 * k + 1 := by simpa [linearAt] using linear_eq k 2 (by omega)
    have h1 : linear (8 * k + 2 + 1) = 3 * k + 2 := by simpa [linearAt] using linear_eq k 3 (by omega)
    have h2 : linear (8 * k + 2 + 2) = 3 * k + 2 := by simpa [linearAt] using linear_eq k 4 (by omega)
    have h3 : linear (8 * k + 2 + 3) = 1 := by simpa [linearAt] using linear_eq k 5 (by omega)
    rw [window, h0, h1, h2, h3]; omega
  · have h0 : linear (8 * k + 3) = 3 * k + 2 := by simpa [linearAt] using linear_eq k 3 (by omega)
    have h1 : linear (8 * k + 3 + 1) = 3 * k + 2 := by simpa [linearAt] using linear_eq k 4 (by omega)
    have h2 : linear (8 * k + 3 + 2) = 1 := by simpa [linearAt] using linear_eq k 5 (by omega)
    have h3 : linear (8 * k + 3 + 3) = 3 * k + 3 := by simpa [linearAt] using linear_eq k 6 (by omega)
    rw [window, h0, h1, h2, h3]; omega
  · have h0 : linear (8 * k + 4) = 3 * k + 2 := by simpa [linearAt] using linear_eq k 4 (by omega)
    have h1 : linear (8 * k + 4 + 1) = 1 := by simpa [linearAt] using linear_eq k 5 (by omega)
    have h2 : linear (8 * k + 4 + 2) = 3 * k + 3 := by simpa [linearAt] using linear_eq k 6 (by omega)
    have h3 : linear (8 * k + 4 + 3) = 3 * k + 3 := by simpa [linearAt] using linear_eq k 7 (by omega)
    rw [window, h0, h1, h2, h3]; omega
  · have h0 : linear (8 * k + 5) = 1 := by simpa [linearAt] using linear_eq k 5 (by omega)
    have h1 : linear (8 * k + 5 + 1) = 3 * k + 3 := by simpa [linearAt] using linear_eq k 6 (by omega)
    have h2 : linear (8 * k + 5 + 2) = 3 * k + 3 := by simpa [linearAt] using linear_eq k 7 (by omega)
    have h3 : linear (8 * k + 5 + 3) = 3 * (k + 1) + 1 := by
      have : 8 * k + 5 + 3 = 8 * (k + 1) + 0 := by omega
      rw [this]; simpa [linearAt] using linear_eq (k + 1) 0 (by omega)
    rw [window, h0, h1, h2, h3]; omega
  · have h0 : linear (8 * k + 6) = 3 * k + 3 := by simpa [linearAt] using linear_eq k 6 (by omega)
    have h1 : linear (8 * k + 6 + 1) = 3 * k + 3 := by simpa [linearAt] using linear_eq k 7 (by omega)
    have h2 : linear (8 * k + 6 + 2) = 3 * (k + 1) + 1 := by
      have : 8 * k + 6 + 2 = 8 * (k + 1) + 0 := by omega
      rw [this]; simpa [linearAt] using linear_eq (k + 1) 0 (by omega)
    have h3 : linear (8 * k + 6 + 3) = 1 := by
      have : 8 * k + 6 + 3 = 8 * (k + 1) + 1 := by omega
      rw [this]; simpa [linearAt] using linear_eq (k + 1) 1 (by omega)
    rw [window, h0, h1, h2, h3]; omega
  · have h0 : linear (8 * k + 7) = 3 * k + 3 := by simpa [linearAt] using linear_eq k 7 (by omega)
    have h1 : linear (8 * k + 7 + 1) = 3 * (k + 1) + 1 := by
      have : 8 * k + 7 + 1 = 8 * (k + 1) + 0 := by omega
      rw [this]; simpa [linearAt] using linear_eq (k + 1) 0 (by omega)
    have h2 : linear (8 * k + 7 + 2) = 1 := by
      have : 8 * k + 7 + 2 = 8 * (k + 1) + 1 := by omega
      rw [this]; simpa [linearAt] using linear_eq (k + 1) 1 (by omega)
    have h3 : linear (8 * k + 7 + 3) = 3 * (k + 1) + 1 := by
      have : 8 * k + 7 + 3 = 8 * (k + 1) + 2 := by omega
      rw [this]; simpa [linearAt] using linear_eq (k + 1) 2 (by omega)
    rw [window, h0, h1, h2, h3]; omega

end OMA.S_oeis_a321341

theorem OMA.solution : type_of% @OMA.S_oeis_a321341.main := by
  refine ⟨OMA.S_oeis_a321341.fourTerm_linear, ?_, ?_, ?_⟩
  · intro B
    refine ⟨8 * B + 0, ?_⟩
    rw [OMA.S_oeis_a321341.linear_eq B 0 (by omega)]
    simp [OMA.S_oeis_a321341.linearAt]
    omega
  · intro N
    refine ⟨8 * N + 1, by omega, ?_⟩
    rw [OMA.S_oeis_a321341.linear_eq N 1 (by omega)]
    rfl
  · rintro ⟨N, hN⟩
    have h := hN (8 * N + 2) (by omega)
    have h0 : OMA.S_oeis_a321341.linear (8 * N + 2) = 3 * N + 1 := by
      simpa [OMA.S_oeis_a321341.linearAt] using OMA.S_oeis_a321341.linear_eq N 2 (by omega)
    have h1 : OMA.S_oeis_a321341.linear (8 * N + 2 + 1) = 3 * N + 2 := by
      simpa [OMA.S_oeis_a321341.linearAt] using OMA.S_oeis_a321341.linear_eq N 3 (by omega)
    have h3 : OMA.S_oeis_a321341.linear (8 * N + 2 + 3) = 1 := by
      simpa [OMA.S_oeis_a321341.linearAt] using OMA.S_oeis_a321341.linear_eq N 5 (by omega)
    omega
