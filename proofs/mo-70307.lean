import OMAStatements.S_mo_70307

open OMA.S_mo_70307

private theorem coprimeMod42 (a i : ℕ) :
    Nat.Coprime (a + i) 42 ↔ Nat.Coprime (a % 42 + i) 42 := by
  conv_lhs => rw [← Nat.mod_add_div a 42]
  rw [add_right_comm, Nat.coprime_add_mul_left_left]

private theorem jacUpper : 6 ∈
    {m : ℕ | 0 < m ∧ ∀ a : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ Nat.Coprime (a + i) 42} := by
  refine ⟨by decide, fun a => ?_⟩
  have checked : ∀ r : Fin 42, ∃ i : Fin 7,
      1 ≤ i.val ∧ Nat.Coprime (r.val + i.val) 42 := by decide
  obtain ⟨i, hi, hc⟩ := checked ⟨a % 42, Nat.mod_lt _ (by decide)⟩
  exact ⟨i.val, hi, by have := i.isLt; omega, (coprimeMod42 a _).mpr hc⟩

private theorem jacSqUpper : 4 ∈
    {m : ℕ | 0 < m ∧ ∀ s : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ Nat.Coprime (s ^ 2 + i) 42} := by
  refine ⟨by decide, fun s => ?_⟩
  have checked : ∀ r : Fin 42, ∃ i : Fin 5,
      1 ≤ i.val ∧ Nat.Coprime (r.val ^ 2 + i.val) 42 := by decide
  obtain ⟨i, hi, hc⟩ := checked ⟨s % 42, Nat.mod_lt _ (by decide)⟩
  refine ⟨i.val, hi, by have := i.isLt; omega, (coprimeMod42 (s ^ 2) _).mpr ?_⟩
  rw [Nat.pow_mod]
  exact (coprimeMod42 ((s % 42) ^ 2) _).mp hc

theorem OMA.solution : type_of% @OMA.S_mo_70307.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    unfold jac jacSq
    apply csInf_le_csInf'
    · refine ⟨n + 1, by omega, fun a => ?_⟩
      have hr := Nat.mod_lt a hn
      have ha := Nat.mod_add_div a n
      refine ⟨n - a % n + 1, by omega, by omega, ?_⟩
      have h : a + (n - a % n + 1) = 1 + n * (a / n + 1) := by
        rw [Nat.mul_succ]
        omega
      rw [h, Nat.coprime_add_mul_left_left]
      exact Nat.coprime_one_left n
    · intro m hm
      exact ⟨hm.1, fun s => hm.2 (s ^ 2)⟩
  · unfold jac
    refine le_antisymm (csInf_le' jacUpper) (le_csInf ⟨6, jacUpper⟩ ?_)
    intro m hm
    obtain ⟨i, hi, him, hc⟩ := hm.2 5
    by_contra hn
    have : i < 6 := by omega
    interval_cases i <;> exact absurd hc (by decide)
  · unfold jacSq
    refine le_antisymm (csInf_le' jacSqUpper) (le_csInf ⟨4, jacSqUpper⟩ ?_)
    intro m hm
    obtain ⟨i, hi, him, hc⟩ := hm.2 1
    by_contra hn
    have : i < 4 := by omega
    interval_cases i <;> exact absurd hc (by decide)
