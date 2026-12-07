import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R1

/-! From the dyadic bound to all `Y`. Two Collatz steps take an odd `m = 2k + 1` to `3k + 2`, so if
`m` never reaches `1`, neither does `3k + 2`. The map `m ↦ m / 2` is injective on odd numbers and
sends odd `m ∈ [50000, Y)` into `[25000, 2^K)` with `K = log₂ Y` (as `Y < 2^(K+1)`). Hence the
count up to `Y` is at most the dyadic count, which is `≤ 2^K / (4d) ≤ Y / (4d)` once `K ≥ K₀`,
i.e. for `Y ≥ 2^K₀`. -/

open CollatzConjecture in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R1.H1 := by
  unfold OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R1_H2_R1.H1
  intro hyp d hd
  obtain ⟨K₀, hK₀⟩ := hyp d hd
  refine ⟨2 ^ K₀, fun Y hY => ?_⟩
  have two : ∀ k, collatzStep^[2] (2 * k + 1) = 3 * k + 2 := by
    intro k
    have h1 : ¬ Even (2 * k + 1) := by
      rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one k
    have h2 : Even (3 * (2 * k + 1) + 1) := ⟨3 * k + 2, by ring⟩
    show collatzStep (collatzStep (2 * k + 1)) = 3 * k + 2
    have e1 : collatzStep (2 * k + 1) = 3 * (2 * k + 1) + 1 := by
      unfold collatzStep; rw [if_neg h1]
    rw [e1]
    unfold collatzStep
    rw [if_pos h2]
    omega
  have hK : K₀ ≤ Nat.log 2 Y := Nat.le_log_of_pow_le (by norm_num) hY
  have hYpos : Y ≠ 0 := by
    have : 0 < 2 ^ K₀ := by positivity
    omega
  have hb := hK₀ (Nat.log 2 Y) hK
  refine le_trans ?_ (le_trans hb (Nat.pow_log_le_self 2 hYpos))
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card_of_injOn (fun m => m / 2)
  · intro m hm
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hm ⊢
    obtain ⟨hmY, h50, hodd, hnot⟩ := hm
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) Y
      rw [pow_succ] at hlt
      omega
    · intro t ht
      apply hnot
      refine ⟨t + 2, ?_⟩
      rw [Function.iterate_add_apply]
      have hm2 : m = 2 * (m / 2) + 1 := by omega
      rw [hm2, two]
      exact ht
  · intro m hm m' hm' heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hm hm'
    simp only at heq
    omega
