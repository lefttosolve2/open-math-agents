import OMAStatements.S_mo_259335
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_259335.main := by
  intro K _ _
  have h2 : (2:K) = 0 := CharTwo.two_eq_zero
  refine ⟨?_, ?_, ?_⟩
  · intro v hv h hz
    apply hv
    have h1 : v 1 = 0 := by have := congrFun hz 0; simpa using this
    have h0 : v 0 = 0 := by have := congrFun hz 1; simpa using this
    have h2' : v 2 = 0 := by rw [h0, h1] at h; simpa using h
    ext i; fin_cases i <;> simp [h0, h1, h2']
  · intro v _; simp [h2]
  · intro hK α β hne
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (-(α*β)) (by norm_num : 0 < 2)
    refine ⟨![β, α, c], ?_, ?_, ?_⟩
    · intro h
      apply hne
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp at h0 h1
      simp [h0, h1]
    · simp
      linear_combination hc
    · simp [h2]
