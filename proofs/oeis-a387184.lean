import OMAStatements.S_oeis_a387184

open OMA.S_oeis_a387184

theorem form_one (n m : ℕ) (hn : 1 < n) (hm : 1 < m) : member (n ^ 2 * m) := by
  let d := n ^ 2 * m
  have hd : m + 1 < d := by
    have hs : 4 ≤ n ^ 2 := by nlinarith
    have hb := Nat.mul_le_mul_right m hs
    dsimp [d]
    nlinarith
  have hm0 : 0 < m := by omega
  have hd0 : 0 < d := by omega
  refine ⟨m - 1, m, d - 1, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · have hmfact : m.factorial = m * (m - 1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel hm0]
      rw [Nat.factorial_succ]
      rw [Nat.sub_add_cancel hm0]
    have hdfact : d.factorial = d * (d - 1).factorial := by
      conv_lhs => rw [← Nat.sub_add_cancel hd0]
      rw [Nat.factorial_succ]
      rw [Nat.sub_add_cancel hd0]
    refine ⟨n * m * (m - 1).factorial * (d - 1).factorial, ?_⟩
    rw [hmfact, hdfact]
    dsimp [d]
    ring

theorem form_two (p : ℕ) (hp : p.Prime) (ho : Odd p) : member (p ^ 2) := by
  have hp3 : 3 ≤ p := by
    obtain ⟨k, hk⟩ := ho
    have := hp.two_le
    omega
  have hd : 4 + 1 < p ^ 2 := by nlinarith
  have hd0 : 0 < p ^ 2 := by omega
  refine ⟨3, 4, p ^ 2 - 1, by omega, by omega, by omega, by omega, ?_⟩
  have hf : (p ^ 2).factorial = p ^ 2 * (p ^ 2 - 1).factorial := by
    conv_lhs => rw [← Nat.sub_add_cancel hd0]
    rw [Nat.factorial_succ]
    rw [Nat.sub_add_cancel hd0]
  refine ⟨12 * p * (p ^ 2 - 1).factorial, ?_⟩
  rw [hf]
  norm_num [Nat.factorial]
  ring

theorem OMA.solution : type_of% @OMA.S_oeis_a387184.main := by
  refine ⟨form_one, form_two, ?_⟩
  intro d hd hsf h4
  have he : ∃ p, p.Prime ∧ p * p ∣ d := by
    by_contra h
    apply hsf
    rw [Nat.squarefree_iff_prime_squarefree]
    push_neg at h
    exact h
  obtain ⟨p, hp, k, hk⟩ := he
  have hp2 := hp.two_le
  have hkpos : 0 < k := by rw [hk] at hd; nlinarith
  by_cases hk1 : k = 1
  · subst k
    have hpne : p ≠ 2 := by intro e; subst p; apply h4; simpa using hk
    have hodd : Odd p := hp.odd_of_ne_two hpne
    have h := form_two p hp hodd
    convert h using 1 <;> nlinarith [hk]
  · have hk2 : 1 < k := by omega
    have h := form_one p k (by omega) hk2
    convert h using 1 <;> nlinarith [hk]
