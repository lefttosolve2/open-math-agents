import OMAStatements.S_oeis_a331121

namespace OMA.A331121Disproof

open OMA.S_oeis_a331121

lemma sigma_seven_pow_six : sigma (7 ^ 6) = 137257 := by
  unfold sigma
  have hp : Nat.Prime 7 := by norm_num
  rw [Nat.divisors_prime_pow hp]
  simp [Finset.sum_range_succ]

lemma tau_two : tau 2 = 2 := by
  unfold tau
  have hp : Nat.Prime 2 := by norm_num
  rw [Nat.Prime.divisors hp]
  simp

lemma a_seven_pow_six_le_two : a (7 ^ 6) ≤ 2 := by
  unfold a
  apply Nat.sInf_le
  refine ⟨by norm_num, ?_⟩
  rw [tau_two, sigma_seven_pow_six]
  norm_num

lemma seven_pow_six_mem_A024614 : 7 ^ 6 ∈ A024614 := by
  refine ⟨147, 245, by norm_num, by norm_num, by norm_num⟩

lemma seven_pow_six_not_mem_A088535 : 7 ^ 6 ∉ A088535 := by
  intro h
  have h3 : 3 ∣ sigma (7 ^ 6) := h.2.2
  rw [sigma_seven_pow_six] at h3
  norm_num at h3

lemma seven_pow_six_not_mem_A074384 : 7 ^ 6 ∉ A074384 := by
  intro h
  have h5 : sigma (7 ^ 6) % 6 = 5 := h.2
  rw [sigma_seven_pow_six] at h5
  norm_num at h5

end OMA.A331121Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a331121.main) := by
  intro h
  have hmem : 7 ^ 6 ∈ (OMA.S_oeis_a331121.A024614 \ OMA.S_oeis_a331121.A088535) \
      OMA.S_oeis_a331121.A074384 :=
    ⟨⟨OMA.A331121Disproof.seven_pow_six_mem_A024614,
      OMA.A331121Disproof.seven_pow_six_not_mem_A088535⟩,
     OMA.A331121Disproof.seven_pow_six_not_mem_A074384⟩
  rw [← h] at hmem
  have h4 : OMA.S_oeis_a331121.a (7 ^ 6) = 4 := hmem.2
  have hle : OMA.S_oeis_a331121.a (7 ^ 6) ≤ 2 := OMA.A331121Disproof.a_seven_pow_six_le_two
  omega
