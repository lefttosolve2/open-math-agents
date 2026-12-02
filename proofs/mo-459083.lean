import OMAStatements.S_mo_459083
import Mathlib

theorem OMA.mo459083_pow2 (q r : ℕ) : 2 ^ (6 * q + r) % 3 = 2 ^ r % 3 := by
  rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

theorem OMA.solution : type_of% @OMA.S_mo_459083.main := by
  intro n hn
  rcases (show n = 3 ∨ n = 4 ∨ 5 ≤ n by omega) with h | h | h
  · subst h; decide
  · subst h; decide
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
    have hf : OMA.S_mo_459083.facets (m + 5) = [m + 5 + 1, 2 * (m + 5), 2 ^ (m + 5)] := rfl
    rw [hf]
    have hp := OMA.mo459083_pow2 ((m + 5) / 6) ((m + 5) % 6)
    rw [Nat.div_add_mod] at hp
    simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, List.nodup_nil, not_or]
    have hr : (m + 5) % 6 < 6 := Nat.mod_lt _ (by norm_num)
    generalize hP : 2 ^ (m + 5) = P at hp ⊢
    generalize hR : (m + 5) % 6 = r at hp hr
    have e1 : (m + 5 + 1) % 3 = (r + 1) % 3 := by omega
    have e2 : 2 * (m + 5) % 3 = (2 * r) % 3 := by omega
    simp only [Nat.zero_add, Nat.reduceAdd] at hp ⊢
    rw [e1, e2, hp]
    interval_cases r <;> decide
