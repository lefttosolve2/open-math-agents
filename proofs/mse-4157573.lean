import OMAStatements.S_mse_4157573
import Mathlib

/-!
An odd square is 1 modulo 4 and a power of p with p = 1 mod 4 is 1 modulo 4, so the difference is 0 modulo 4 and hence never 6.
-/

theorem OMA.solution : type_of% @OMA.S_mse_4157573.main := by
  intro m p k hm hp
  obtain ⟨t, ht⟩ : ∃ t : ℤ, m = 2 * t + 1 := ⟨m / 2, by omega⟩
  have hm2 : m ^ 2 % 4 = 1 := by
    rw [ht]
    have hsq : (2 * t + 1) ^ 2 = 4 * (t * t + t) + 1 := by ring
    rw [hsq]
    omega
  have hpm : p ≡ 1 [ZMOD 4] := by
    show p % 4 = 1 % 4
    rw [hp]
    norm_num
  have hpk : p ^ k ≡ 1 [ZMOD 4] := by simpa using hpm.pow k
  have h1 : m ^ 2 ≡ 1 [ZMOD 4] := by
    show m ^ 2 % 4 = 1 % 4
    rw [hm2]
    norm_num
  have h3 : m ^ 2 - p ^ k ≡ 0 [ZMOD 4] := by simpa using h1.sub hpk
  refine ⟨?_, ?_⟩
  · have h := h3
    rw [Int.ModEq] at h
    simpa using h
  · intro h6
    rw [h6] at h3
    norm_num at h3
