import OMAStatements.S_mse_3743458
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3743458.main := by
  rintro k hk ⟨m, hm⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hm
  obtain ⟨c, hc⟩ : 4 ∣ ∑ i ∈ Finset.range j, 10 ^ (i + 1 + 1) :=
    Finset.dvd_sum (fun i _ => ⟨25 * 10 ^ i, by ring⟩)
  rw [hc] at hm
  norm_num at hm
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ m = 4 * q + r :=
    ⟨m / 4, m % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod m 4).symm⟩
  interval_cases r <;> ring_nf at hm <;> omega
