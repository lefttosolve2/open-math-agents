import OMAReductions.R_Erdos10_erdos_10_R1

-- Credit: @Oceanswave
/-! Odd-to-all parity shift and `Finset`-to-`Multiset` bridge (`Erdos10.erdos_10.R1.H1`). -/

open Filter
open scoped Classical

theorem OMA.solution : OMA.R_Erdos10_erdos_10_R1.H1 := by
  rintro ⟨k, N, hodd⟩
  refine ⟨k + 1, ?_⟩
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  rcases Nat.even_or_odd n with heven | hodd_n
  · have hodd_pred : Odd (n - 1) := by
      obtain ⟨m, hm⟩ := heven
      refine ⟨m - 1, by omega⟩
    obtain ⟨p, hp, S, hScard, hsum⟩ := hodd (n - 1) (by omega) hodd_pred
    refine ⟨p, 0 ::ₘ S.val, hp, ?_, ?_⟩
    · rw [Multiset.card_cons]
      have : S.val.card = S.card := rfl
      omega
    · rw [Multiset.map_cons, Multiset.sum_cons]
      have hSsum : (S.val.map (2 ^ ·)).sum = ∑ e ∈ S, 2 ^ e := rfl
      rw [hSsum]
      omega
  · obtain ⟨p, hp, S, hScard, hsum⟩ := hodd n (by omega) hodd_n
    refine ⟨p, S.val, hp, ?_, ?_⟩
    · have : S.val.card = S.card := rfl
      omega
    · have hSsum : (S.val.map (2 ^ ·)).sum = ∑ e ∈ S, 2 ^ e := rfl
      rw [hSsum]
      exact hsum.symm
