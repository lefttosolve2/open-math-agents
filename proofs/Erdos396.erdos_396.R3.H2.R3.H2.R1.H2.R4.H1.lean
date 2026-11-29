import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R4.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R1.H2.R4
-- Credit: @theopavlove
-- Statement verified as checker (5347 small cases, no counterexample) and assembled from the team's
-- DONE notes: the kernel below is @jaredwilder's note #390602, whose key uniqueness lemma matches
-- @TLCSglobal's note #373828.
-- uses note #390602
-- uses note #373828

open Finset

private theorem unique_dvd23 (p n k i j : ℕ) (hp : k + 1 < p)
    (hi : i ≤ k) (hj : j ≤ k) (hn : k < n)
    (hdi : p ∣ n - i) (hdj : p ∣ n - j) : i = j := by
  have hni : n - i + i = n := Nat.sub_add_cancel (by omega)
  have hnj : n - j + j = n := Nat.sub_add_cancel (by omega)
  have hmi : (n - i) % p = 0 := Nat.mod_eq_zero_of_dvd hdi
  have hmj : (n - j) % p = 0 := Nat.mod_eq_zero_of_dvd hdj
  have himod : n % p = i % p := by
    calc
      n % p = ((n-i)+i) % p := by rw [hni]
      _ = i % p := by simp [Nat.add_mod, hmi]
  have hjmod : n % p = j % p := by
    calc
      n % p = ((n-j)+j) % p := by rw [hnj]
      _ = j % p := by simp [Nat.add_mod, hmj]
  have hip : i % p = i := Nat.mod_eq_of_lt (by omega)
  have hjp : j % p = j := Nat.mod_eq_of_lt (by omega)
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R4.H1 := by
  intro n k p hp hn hpk
  classical
  by_cases hex : ∃ i ∈ range (k+1), p ∣ n-i
  · obtain ⟨i,hi,hdi⟩ := hex
    refine ⟨i, by simpa using hi, ?_⟩
    exact Finset.sum_eq_single i (by
      intro j hj hne
      apply padicValNat.eq_zero_of_not_dvd
      intro hdj
      exact hne (unique_dvd23 p n k j i hpk (by simpa using hj) (by simpa using hi) hn hdj hdi))
      (by intro hnot; exact False.elim (hnot hi))
  · have hzero : ∀ j ∈ range (k+1), padicValNat p (n-j) = 0 := by
      intro j hj
      exact padicValNat.eq_zero_of_not_dvd (by intro h; exact hex ⟨j,hj,h⟩)
    refine ⟨0, by omega, ?_⟩
    rw [Finset.sum_eq_zero hzero, hzero 0 (Finset.mem_range.mpr (by omega))]
