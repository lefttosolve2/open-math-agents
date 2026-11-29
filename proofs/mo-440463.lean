import OMAStatements.S_mo_440463

namespace OMA.S_mo_440463Aux

open OMA.S_mo_440463

lemma isPisano_of (m n : ℕ) (h : 0 < n) (h0 : Nat.fib n % m = 0) (h1 : Nat.fib (n + 1) % m = 1 % m)
    (hlt : (List.range n).all (fun k => decide (k = 0) ||
      !(decide (Nat.fib k % m = 0) && decide (Nat.fib (k + 1) % m = 1 % m))) = true) :
    IsPisano m n := by
  refine ⟨⟨h, h0, h1⟩, ?_⟩
  rintro k ⟨hk, hk0, hk1⟩
  by_contra hc
  have := List.all_eq_true.1 hlt k (List.mem_range.2 (by omega))
  simp [hk0, hk1] at this
  omega

lemma same_of (m m' n : ℕ)
    (h : (List.range n).all (fun i => (List.range n).all (fun j =>
      decide (Nat.fib i % m = Nat.fib j % m ↔ Nat.fib i % m' = Nat.fib j % m'))) = true) :
    SamePartition m m' n := by
  intro i hi j hj
  have := List.all_eq_true.1 h i (List.mem_range.2 hi)
  have := List.all_eq_true.1 this j (List.mem_range.2 hj)
  simpa using this

end OMA.S_mo_440463Aux

open OMA.S_mo_440463 OMA.S_mo_440463Aux in
theorem OMA.solution : type_of% @OMA.S_mo_440463.main := by
  refine ⟨⟨isPisano_of 3 8 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel),
      by decide +kernel⟩,
    ⟨by norm_num, by norm_num,
      isPisano_of 6709 86 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel),
      isPisano_of 144481 86 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel),
      same_of _ _ _ (by decide +kernel)⟩,
    ⟨by norm_num, by norm_num, by norm_num,
      isPisano_of 709 118 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel),
      isPisano_of 8969 118 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel),
      isPisano_of 336419 118 (by norm_num) (by decide +kernel) (by decide +kernel) (by decide +kernel),
      same_of _ _ _ (by decide +kernel), ?_⟩⟩
  intro h
  have := h 1 (by norm_num) 1 (by norm_num)
  have key : ∃ i, i < 118 ∧ ∃ j, j < 118 ∧ ¬ (Nat.fib i % 709 = Nat.fib j % 709 ↔
      Nat.fib i % 8969 = Nat.fib j % 8969) := by decide +kernel
  obtain ⟨i, hi, j, hj, hne⟩ := key
  exact hne (h i hi j hj)
