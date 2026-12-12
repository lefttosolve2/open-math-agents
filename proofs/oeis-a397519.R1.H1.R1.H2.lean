import OMAReductions.R_oeis_a397519_R1_H1_R1

open OMA.S_oeis_a397519

/-- Greedy choices respect inclusion of the displayed zero sets. -/
private lemma precedes {a : ℕ → ℕ} {n v : ℕ}
    (hn : IsLeast {w : ℕ | Eligible a n w} (a n)) (lt : v < a n)
    (incl : ∀ j, ZeroBit v j → ZeroBit (a n) j) : ∃ r < n, a r = v := by
  by_contra! missing
  have elig : Eligible a n v :=
    ⟨missing,fun r hr i j hi hj => hn.1.2 r hr i j hi (incl j hj)⟩
  exact (Nat.not_le_of_gt lt) (hn.2 elig)

theorem OMA.solution : OMA.R_oeis_a397519_R1_H1_R1.H2 := by
  intro a ha n K hK hp hd v hle lt
  apply precedes (ha n) lt
  intro j hj
  obtain ⟨hj,hbit⟩ := hj
  have small : j < K := by
    rcases eq_or_lt_of_le hle with eq | strict
    · subst v
      rw [Nat.log2_two_pow] at hj
      have hne : K ≠ j := by intro e; subst j; simp at hbit
      omega
    · by_cases z : v=0
      · subst v; simp at hj; omega
      · have vlog := (Nat.log2_lt z).mpr strict
        omega
  have hlog := (Nat.le_log2 hp.ne').mpr (Nat.le_of_dvd hp hd)
  refine ⟨by omega,?_⟩
  have bits := Nat.testBit_mod_two_pow (a n) K j
  rw [Nat.mod_eq_zero_of_dvd hd] at bits
  simpa [small] using bits.symm
