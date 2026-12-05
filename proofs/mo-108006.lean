import OMAStatements.S_mo_108006

open Finset OMA.S_mo_108006

private theorem prime_dvd_block {p m k : ℕ} (hp : p.Prime) :
    p ∣ ∏ j ∈ range k, (m + j) ↔ ∃ j < k, p ∣ m + j := by
  induction k with
  | zero => simp [hp.not_dvd_one]
  | succ k ih =>
    rw [prod_range_succ, hp.dvd_mul, ih]
    constructor
    · rintro (⟨j, hj, hd⟩ | hd)
      · exact ⟨j, by omega, hd⟩
      · exact ⟨k, by omega, hd⟩
    · rintro ⟨j, hj, hd⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | rfl
      · exact Or.inl ⟨j, h, hd⟩
      · exact Or.inr hd

theorem OMA.solution : type_of% @OMA.S_mo_108006.main := by
  classical
  constructor
  · intro m n hnm
    obtain ⟨p, hp, hmp, hpm⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
    have witness : HasLargePrime m n (m + 1) := by
      refine ⟨p, hp, by omega, (prime_dvd_block hp).mpr ⟨p - m, by omega, ?_⟩⟩
      simp [Nat.add_sub_of_le (Nat.le_of_lt hmp)]
    have ex : ∃ k, HasLargePrime m n k := ⟨_, witness⟩
    exact ⟨Nat.find ex, Nat.find_min' ex witness, Nat.find_spec ex, fun _ => Nat.find_min ex⟩
  · intro n p hn hp hnp hpn hmin
    refine ⟨⟨p, hp, hnp, (prime_dvd_block hp).mpr ⟨p - (n + 1), by omega, ?_⟩⟩, ?_⟩
    · simp [Nat.add_sub_of_le (show n + 1 ≤ p by omega)]
    · intro j hj
      rintro ⟨q, hq, hnq, hd⟩
      obtain ⟨i, hi, hdiv⟩ := (prime_dvd_block hq).mp hd
      have hle := Nat.le_of_dvd (show 0 < n + 1 + i by omega) hdiv
      have := hmin q hq hnq
      omega
