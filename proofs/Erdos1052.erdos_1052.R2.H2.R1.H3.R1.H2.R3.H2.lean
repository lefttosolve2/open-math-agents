import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R3
-- Credit: @k-sandhu
-- Prime divisor r >= 3 of 1 + p divides RHS = 2^(a+1-k) * D * prod T, cannot divide 2^(a+1-k), so divides D or equals some q in T.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R3.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R3.H2
  intro D k a T _ _ hT heq p hp r hr hr3 hrp
  have h1 : 1 + p ∣ ∏ q ∈ T, (1 + q) := Finset.dvd_prod_of_mem (fun q => 1 + q) hp
  have h2 : r ∣ (2 ^ a + 1) * (∏ q ∈ T, (1 + q)) := dvd_mul_of_dvd_right (hrp.trans h1) _
  rw [heq] at h2
  rcases hr.dvd_mul.mp h2 with h21 | hprod
  · rcases hr.dvd_mul.mp h21 with hpow | hD
    · have hr2 : r ∣ 2 := hr.dvd_of_dvd_pow hpow
      have : r ≤ 2 := Nat.le_of_dvd (by decide) hr2
      omega
    · exact Or.inl hD
  · have hex : ∃ q ∈ T, r ∣ q := by
      revert hprod
      refine Finset.induction_on T ?_ ?_
      · simp only [Finset.prod_empty]
        intro h
        have : r ≤ 1 := Nat.le_of_dvd (by decide) h
        omega
      · intro x s hx ih hprod
        rw [Finset.prod_insert hx] at hprod
        rcases hr.dvd_mul.mp hprod with hrx | hrs
        · exact ⟨x, Finset.mem_insert_self x s, hrx⟩
        · obtain ⟨q, hqs, hrq⟩ := ih hrs
          exact ⟨q, Finset.mem_insert_of_mem hqs, hrq⟩
    obtain ⟨q, hqT, hrq⟩ := hex
    have hq_prime : q.Prime := (hT q hqT).1
    rcases hq_prime.eq_one_or_self_of_dvd r hrq with h1 | hEq
    · omega
    · exact Or.inr (hEq ▸ hqT)
