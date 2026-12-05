import OMAStatements.S_mo_381732

open OMA.S_mo_381732

theorem OMA.solution : type_of% @OMA.S_mo_381732.main := by
  intro n hn
  constructor
  · intro x y hx hy
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hx i) (hy i)
  · let a : Fin n := ⟨0, by omega⟩
    let b : Fin n := ⟨1, by omega⟩
    have hab : a ≠ b := by
      intro h
      have hh := congrArg Fin.val h
      change (0 : ℕ) = 1 at hh
      omega
    let e (j i : Fin n) : ℝ := if i = j then 1 else 0
    have he (j : Fin n) : cone n (e j) := by
      intro i
      dsimp [e]
      split <;> norm_num
    refine ⟨e a, e b, he a, he b, ?_, ?_, ?_⟩
    · simp [dot, e, ite_mul]
    · simp [dot, e, ite_mul]
    · simp [dot, e, ite_mul, hab, Ne.symm hab]
