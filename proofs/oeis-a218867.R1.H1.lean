import OMAReductions.R_oeis_a218867_R1

open OMA.S_oeis_a218867 (Counted)

/-- Check for divisors only up to the square root. -/
private def decidePrime (p : ℕ) : Decidable p.Prime := by
  refine decidable_of_iff' (2 ≤ p ∧ ∀ i : Fin (p.sqrt + 1), 2 ≤ i.val → ¬ i.val ∣ p) ?_
  rw [Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun i hi => h i.val hi (Nat.le_of_lt_succ i.isLt)⟩
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun m hm hmp => h ⟨m, Nat.lt_succ_of_le hmp⟩ hm⟩

private instance countedDecidable (n p q : ℕ) : Decidable (Counted n p q) := by
  letI (a : ℕ) : Decidable a.Prime := decidePrime a
  unfold Counted
  infer_instance

/-- Entry `i` gives the witness `q` for `n = 50001 + i`. -/
private def secondPrimes : Vector ℕ 150 :=
  ⟨[397, 229, 277, 193, 97, 1093, 379, 43, 37, 67,
    487, 67, 223, 37, 97, 229, 37, 907, 19, 103,
    13, 79, 673, 79, 457, 97, 1009, 907, 43, 1093,
    1297, 19, 37, 223, 277, 223, 229, 13, 307, 97,
    127, 193, 379, 7, 43, 103, 307, 79, 307, 313,
    103, 109, 193, 37, 67, 67, 19, 7, 313, 3,
    1447, 229, 97, 13, 7, 463, 3019, 163, 3, 19,
    739, 7, 313, 313, 277, 613, 13, 97, 7, 43,
    103, 1489, 1213, 349, 163, 37, 109, 37, 19, 13,
    37, 499, 7, 43, 307, 103, 439, 193, 103, 313,
    79, 97, 13, 19, 853, 163, 313, 19, 379, 13,
    739, 1489, 163, 109, 43, 7, 109, 67, 499, 103,
    6997, 109, 397, 313, 37, 643, 19, 103, 13, 7,
    349, 3, 163, 97, 109, 13, 7, 109, 193, 193,
    3, 19, 1213, 7, 277, 397, 1549, 97, 13, 223].toArray, rfl⟩

private def firstPrime (n q : ℕ) : ℕ :=
  if n % 6 = 4 then n + q else n - (1 + n % 6) * q

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem checkedPairs :
    ∀ i : Fin 150, Counted (50001 + i.val)
      (firstPrime (50001 + i.val) (secondPrimes.get i)) (secondPrimes.get i) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a218867_R1.H1 := by
  intro n hn hg _
  let i : Fin 150 := ⟨n - 50001, by omega⟩
  have hi : 50001 + i.val = n := by
    change 50001 + (n - 50001) = n
    omega
  refine ⟨firstPrime (50001 + i.val) (secondPrimes.get i), secondPrimes.get i, ?_⟩
  rw [← hi]
  exact checkedPairs i
