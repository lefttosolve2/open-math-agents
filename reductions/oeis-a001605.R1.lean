import OMAStatements.S_oeis_a001605

/-!
At a prime index p > 5, sieve only odd primes q that are 1 modulo 4.
The residue of q modulo 5 chooses which of q - 1 and q + 1 is a multiple
of p. The open step is to avoid this restricted product at unbounded indices.
-/
namespace OMA.R_oeis_a001605_R1

/-- The two neighboring indices give complementary divisibility tests. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 →
    (q ∣ Nat.fib (q - 1) ↔ q % 5 = 1 ∨ q % 5 = 4) ∧
    (q ∣ Nat.fib (q + 1) ↔ ¬ (q % 5 = 1 ∨ q % 5 = 4))

/-- Every nontrivial divisor at prime index p recurs exactly at multiples of p. -/
def H2 : Prop :=
  ∀ p d : ℕ, p.Prime → 1 < d → d ∣ Nat.fib p →
    ∀ n : ℕ, d ∣ Nat.fib n ↔ p ∣ n

/-- The sum of two coprime squares excludes prime factors 3 modulo 4. -/
def H3 : Prop :=
  ∀ n q : ℕ, Odd n → q.Prime → q ≠ 2 → q ∣ Nat.fib n → q % 4 = 1

/-- The remaining sieve problem, with the sign fixed by the residue modulo 5. -/
def H4 : Prop :=
  ∀ B : ℕ, ∃ p : ℕ, B + 5 < p ∧ p.Prime ∧
    Nat.Coprime (Nat.fib p)
      (∏ q ∈ (Finset.range (Nat.sqrt (Nat.fib p) + 1)).filter (fun q =>
        q.Prime ∧ q % 4 = 1 ∧
        (p ∣ q - 1 ↔ q % 5 = 1 ∨ q % 5 = 4) ∧
        (p ∣ q + 1 ↔ ¬ (q % 5 = 1 ∨ q % 5 = 4))), q)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a001605.main := by
  intro signs rank mod4 sieve
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨p, hpB, hp, clean⟩ := sieve B
  refine ⟨p, ?_, by omega⟩
  change (Nat.fib p).Prime
  by_contra hc
  let q := (Nat.fib p).minFac
  have hlarge := Nat.le_fib_self (n := p) (by omega)
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hdiv : q ∣ Nat.fib p := Nat.minFac_dvd _
  have hocc := rank p q hp hq.one_lt hdiv
  have h2 : q ≠ 2 := by
    intro he
    have hd := (hocc 3).mp (by rw [he]; decide)
    have := Nat.le_of_dvd (by decide : 0 < 3) hd
    omega
  have h5 : q ≠ 5 := by
    intro he
    have hd := (hocc 5).mp (by rw [he]; decide)
    have := Nat.le_of_dvd (by decide : 0 < 5) hd
    omega
  obtain ⟨minus, plus⟩ := signs q hq h2 h5
  have hsmall : q ≤ Nat.sqrt (Nat.fib p) :=
    Nat.le_sqrt.mpr (by simpa only [sq] using
      Nat.minFac_sq_le_self (Nat.fib_pos.mpr hp.pos) hc)
  apply hq.coprime_iff_not_dvd.mp _ hdiv
  apply Nat.Coprime.symm
  apply Nat.coprime_prod_right_iff.mp clean q
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hsmall),
    hq, mod4 p q (hp.odd_of_ne_two (by omega)) hq h2 hdiv,
    (hocc _).symm.trans minus, (hocc _).symm.trans plus⟩

end OMA.R_oeis_a001605_R1
