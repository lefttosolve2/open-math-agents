import OMAStatements.S_mse_1737737

namespace OMA.X_mse_1737737

open OMA.S_mse_1737737

lemma eval_pairs {K : Type} [Field K] (b : ℕ → K) : ∀ m a : ℕ,
    eval b (pairs a m) =
      ∑ i ∈ Finset.range m, (weight (a + i) : K) * (b (a + i) * b (a + m - 1 - i))
  | 0, a => by simp [pairs, eval]
  | 1, a => by simp [pairs, eval]
  | n + 2, a => by
    have ih := eval_pairs b n (a + 1)
    have hcons : eval b (pairs a (n + 2)) =
        ((weight a + weight (a + n + 1) : ℕ) : K) * (b a * b (a + n + 1)) +
          eval b (pairs (a + 1) n) := by
      simp [pairs, eval]
    rw [hcons, ih, Finset.sum_range_succ, Finset.sum_range_succ']
    have hmid : ∑ i ∈ Finset.range n,
        (weight (a + (i + 1)) : K) * (b (a + (i + 1)) * b (a + (n + 2) - 1 - (i + 1))) =
        ∑ i ∈ Finset.range n, (weight (a + 1 + i) : K) * (b (a + 1 + i) * b (a + 1 + n - 1 - i)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      have e1 : a + (i + 1) = a + 1 + i := by omega
      have e2 : a + (n + 2) - 1 - (i + 1) = a + 1 + n - 1 - i := by omega
      rw [e1, e2]
    rw [hmid]
    have e3 : a + (n + 2) - 1 - (n + 1) = a := by omega
    have e4 : a + (n + 2) - 1 - 0 = a + n + 1 := by omega
    have e5 : a + (n + 1) = a + n + 1 := by omega
    rw [e3, e4, e5]
    push_cast
    ring

lemma length_pairs : ∀ m a : ℕ, (pairs a m).length = (m + 1) / 2
  | 0, a => by simp [pairs]
  | 1, a => by simp [pairs]
  | n + 2, a => by
    simp only [pairs, List.length_cons]
    rw [length_pairs n (a + 1)]
    omega

end OMA.X_mse_1737737

open OMA.X_mse_1737737 in
theorem OMA.solution : type_of% @OMA.S_mse_1737737.main := by
  intro K _ _ P _ b hrec n hn
  refine ⟨?_, ?_, ?_⟩
  · rw [hrec n hn, eval_pairs]
    congr 1
    rw [Finset.sum_range_succ']
    simp only [OMA.S_mse_1737737.weight, Nat.add_zero, Nat.sub_self, Nat.mul_zero,
      Nat.cast_zero, zero_mul, add_zero]
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have e1 : n - (n - 1 - j) + 1 = j + 2 := by omega
    have e2 : n - (n - 1 - j) = j + 1 := by omega
    have e3 : n - 1 - j + 1 = n - j := by omega
    have e4 : 1 + (j + 1) = j + 2 := by omega
    have e5 : 1 + (n + 1) - 1 - (j + 1) = n - j := by omega
    have e6 : j + 2 - 1 = j + 1 := by omega
    rw [e1, e2, e3, e4, e5, e6]
    ring
  · rw [length_pairs]; omega
  · intro h3; rw [length_pairs]; omega
