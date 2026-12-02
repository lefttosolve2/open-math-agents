import OMAStatements.S_oeis_a064496
import Mathlib
theorem OMA.solution : type_of% @OMA.S_oeis_a064496.main := by
  refine ⟨⟨by norm_num [OMA.S_oeis_a064496.indexSet], ?_⟩, by norm_num, ?_⟩
  · rintro k ⟨hk, h⟩
    omega
  · intro p hp h8 hl
    have h7 := hl.1
    simp only [OMA.S_oeis_a064496.indexSet, Set.mem_setOf_eq] at h7
    obtain ⟨m, hm⟩ : ∃ m, p + 1 = 3 * m := ⟨(p+1)/3, by omega⟩
    have hp0 : 0 < p := hp.pos
    have hm0 : 0 < m := by omega
    refine ⟨m, p, p * m, hm0, hp0, by positivity, ?_⟩
    have hq : (p:ℚ) + 1 = 3 * m := by exact_mod_cast hm
    have : (p:ℚ) ≠ 0 := by positivity
    have : (m:ℚ) ≠ 0 := by positivity
    push_cast
    have hp' : (p:ℚ) = 3 * m - 1 := by linarith
    field_simp
    rw [hp']
    ring
