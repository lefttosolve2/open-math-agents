import OMAReductions.R_oeis_a294925_R1
import Mathlib

/-! Induction on r: start from 2 and multiply by a fresh prime larger than the current product. -/

theorem A294925Exists : ∀ r : ℕ, 0 < r → ∃ B : ℕ, 0 < B ∧ 2 ∣ B ∧ Squarefree B ∧
    B.primeFactorsList.length = r := by
  intro r hr
  induction r, hr using Nat.le_induction with
  | base => exact ⟨2, by norm_num, dvd_rfl, Nat.prime_two.squarefree, by simp [Nat.primeFactorsList_prime Nat.prime_two]⟩
  | succ r _ ih =>
    obtain ⟨B, hB, h2, hsq, hlen⟩ := ih
    obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (B + 1)
    have hcop : Nat.Coprime B p := by
      rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
      intro hd
      have := Nat.le_of_dvd hB hd
      omega
    refine ⟨B * p, Nat.mul_pos hB hp.pos, Dvd.dvd.mul_right h2 p, ?_, ?_⟩
    · exact (Nat.squarefree_mul hcop).mpr ⟨hsq, hp.squarefree⟩
    · rw [(Nat.perm_primeFactorsList_mul_of_coprime hcop).length_eq, List.length_append, hlen,
        Nat.primeFactorsList_prime hp]
      rfl

theorem OMA.solution : OMA.R_oeis_a294925_R1.H1 := A294925Exists
