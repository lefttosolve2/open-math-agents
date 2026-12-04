import OMAStatements.S_mo_330474

-- Problem: mo-330474
-- Upstream: formal-conjectures statements/mo-330474.lean (declaration OMA.S_mo_330474.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Brahmagupta identity; a nonzero integer pair has m^2 + n^2 >= 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_330474.main := by
  intro a b hne
  have hid : ∀ m n : ℤ, (a*m-b*n)^2+(b*m+a*n)^2=(a^2+b^2)*(m^2+n^2) := fun m n => by ring
  have hab : 0 < a ^ 2 + b ^ 2 := by
    rcases hne with h | h
    · have := lt_of_le_of_ne (sq_nonneg a) (Ne.symm (pow_ne_zero 2 h)); nlinarith [sq_nonneg b]
    · have := lt_of_le_of_ne (sq_nonneg b) (Ne.symm (pow_ne_zero 2 h)); nlinarith [sq_nonneg a]
  refine ⟨hid, fun m n hmn => ?_, fun m n h1 h2 => ?_⟩
  · have h1 : 1 ≤ m ^ 2 + n ^ 2 := by
      rcases hmn with h | h
      · have := lt_of_le_of_ne (sq_nonneg m) (Ne.symm (pow_ne_zero 2 h)); nlinarith [sq_nonneg n]
      · have := lt_of_le_of_ne (sq_nonneg n) (Ne.symm (pow_ne_zero 2 h)); nlinarith [sq_nonneg m]
    rw [hid]
    nlinarith [mul_nonneg hab.le (sub_nonneg.2 h1)]
  · have key : (a^2+b^2)*(m^2+n^2) = 0 := by rw [← hid m n, h1, h2]; ring
    have hmn : m ^ 2 + n ^ 2 = 0 := (mul_eq_zero.mp key).resolve_left hab.ne'
    have hm : m ^ 2 = 0 := by linarith [sq_nonneg m, sq_nonneg n]
    have hn : n ^ 2 = 0 := by linarith [sq_nonneg m, sq_nonneg n]
    exact ⟨by simpa using hm, by simpa using hn⟩
