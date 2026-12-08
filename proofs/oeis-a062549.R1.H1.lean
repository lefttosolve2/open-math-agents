import OMAReductions.R_oeis_a062549_R1
import Mathlib

/-!
Step oeis-a062549.R1.H1: if S(n) divides P! for P the largest prime factor of S(n), then a(n) = P.
The least m with S(n) dividing m! is at most P, and at least P because P divides S(n), so P divides m!.
-/

theorem OMA.solution : OMA.R_oeis_a062549_R1.H1 := by
  intro n hn hdiv
  have h2 : 2 ≤ OMA.S_oeis_a062549.S n := by
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (n + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_range]
      omega
    have hpair : ∑ k ∈ ({0, 1} : Finset ℕ), k.factorial = 2 := by
      rw [Finset.sum_pair (by norm_num)]
      rfl
    unfold OMA.S_oeis_a062549.S
    calc 2 = ∑ k ∈ ({0, 1} : Finset ℕ), k.factorial := hpair.symm
      _ ≤ ∑ k ∈ Finset.range (n + 1), k.factorial := Finset.sum_le_sum_of_subset hsub
  have hbdd : BddAbove {p : ℕ | p.Prime ∧ p ∣ OMA.S_oeis_a062549.S n} :=
    ⟨OMA.S_oeis_a062549.S n, fun p hp => Nat.le_of_dvd (by omega) hp.2⟩
  have hne : ({p : ℕ | p.Prime ∧ p ∣ OMA.S_oeis_a062549.S n}).Nonempty :=
    ⟨(OMA.S_oeis_a062549.S n).minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd _⟩
  have hP := Nat.sSup_mem hne hbdd
  unfold OMA.S_oeis_a062549.largestPrimeFactor at hdiv ⊢
  unfold OMA.S_oeis_a062549.a
  apply le_antisymm
  · exact Nat.sInf_le hdiv
  · have hm := Nat.sInf_mem (s := {m : ℕ | OMA.S_oeis_a062549.S n ∣ m.factorial}) ⟨_, hdiv⟩
    exact (Nat.Prime.dvd_factorial hP.1).mp (dvd_trans hP.2 hm)
