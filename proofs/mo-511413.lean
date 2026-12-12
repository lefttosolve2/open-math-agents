import OMAStatements.S_mo_511413
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_511413.main := by
  refine ⟨fun {R} _ _ I => ?_, ?_⟩
  · have := Ideal.FG.isNilpotent_iff_le_nilradical (IsNoetherian.noetherian I)
    simp only [IsNilpotent, Ideal.zero_eq_bot] at this
    rw [this]
    exact ⟨fun h x hx => h hx, fun h x hx => h x hx⟩
  refine ⟨(n : ℕ) → ZMod (2 ^ (n+1)), inferInstance, nilradical _, fun x hx => hx, ?_⟩
  intro N h
  have hmem : (Pi.single N (2 : ZMod (2^(N+1))) : (n : ℕ) → ZMod (2 ^ (n+1))) ∈ nilradical _ := by
    refine ⟨N+1, ?_⟩
    ext n
    by_cases hn : n = N
    · subst hn; simp
      exact_mod_cast ZMod.natCast_self (2^(n+1))
    · simp [hn]
  have := Ideal.pow_mem_pow hmem N
  rw [h, Ideal.mem_bot] at this
  have h2 := congrFun this N
  simp at h2
  have : ((2^N : ℕ) : ZMod (2^(N+1))) = 0 := by exact_mod_cast h2
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by positivity) this
  have : 2^N < 2^(N+1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega
