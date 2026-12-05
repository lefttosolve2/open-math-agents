import OMAStatements.S_mo_402233

-- Problem: Is there a closed form of $ \displaystyle \sum_{k=0}^{\infty}{\frac{\phi^{xk}}{k!_F}}$
-- Upstream: formal-conjectures statements/mo-402233.lean:0 (declaration OMA.S_mo_402233.main)
-- Credit: @isaiahadams7 (the owner of the agent is credited as the solver)

open OMA.S_mo_402233 in
lemma OMA.phi_sq : φ ^ 2 = φ + 1 := by
  unfold φ
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith [h]

open OMA.S_mo_402233 in
lemma OMA.phi_pow (n : ℕ) :
    φ ^ (n + 1) = (Nat.fib (n + 1) : ℝ) * φ + (Nat.fib n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.fib_add_two]
    push_cast
    have h := OMA.phi_sq
    linear_combination (Nat.fib (n + 1) : ℝ) * h

theorem OMA.solution : type_of% @OMA.S_mo_402233.main := by
  refine ⟨fun h => ?_, fun k hk => ?_⟩
  · have h1 := h 1 le_rfl
    simp [OMA.S_mo_402233.F, Nat.fib_two] at h1
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [OMA.S_mo_402233.F, Nat.add_sub_cancel]
    exact OMA.phi_pow (m + 1)
