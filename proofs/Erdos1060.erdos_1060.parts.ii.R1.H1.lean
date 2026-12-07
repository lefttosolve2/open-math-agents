import OMAReductions.R_Erdos1060_erdos_1060_parts_ii_R1

/- If k·σ(k) = n then k ∣ n and k² ≤ k·σ(k) = n, so k ≤ √n: the counted set is inside the hypothesis's filtered divisor set, giving the bound with C = m. -/

open Asymptotics Finset Filter Real
open scoped ArithmeticFunction.sigma Classical

theorem OMA.solution : OMA.R_Erdos1060_erdos_1060_parts_ii_R1.H1 := by
  rintro ⟨m, hm⟩
  refine ⟨m, IsBigO.of_bound 1 ?_⟩
  filter_upwards [hm, eventually_ge_atTop 1] with n hn hn1
  have hlog : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast hn1)
  rw [norm_of_nonneg (by positivity), norm_of_nonneg (rpow_nonneg hlog _),
    rpow_natCast, one_mul]
  refine le_trans ?_ hn
  exact_mod_cast card_le_card (by
    intro k hk
    simp only [mem_filter, mem_Iic] at hk
    obtain ⟨_, hks⟩ := hk
    have hk0 : k ≠ 0 := by rintro rfl; simp at hks; omega
    have hσ : k ≤ σ 1 k := by
      rw [ArithmeticFunction.sigma_one_apply]
      exact single_le_sum (fun d _ => Nat.zero_le d) (Nat.mem_divisors_self k hk0)
    simp only [mem_filter, Nat.mem_divisors]
    refine ⟨⟨⟨σ 1 k, hks.symm⟩, by omega⟩, Nat.le_sqrt.2 ?_, hks⟩
    calc k * k ≤ k * σ 1 k := Nat.mul_le_mul_left k hσ
      _ = n := hks)
