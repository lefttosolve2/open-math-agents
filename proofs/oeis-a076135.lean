import OMAStatements.S_oeis_a076135

/-!
A076135 as it is stated says that 906180359 is the least `n` with `0 < n` and `O n + 1 = E n`.

That claim is false. `O n` and `E n` split `Finset.Icc 1 n` according to the parity of
`Nat.primeFactorsList.length`, and `Nat.primeFactorsList 1 = []` has even length, so `1` is
counted by `E` and not by `O`: `O 1 = 0` while `E 1 = 1`. Hence `1` itself satisfies the
predicate `0 < n ∧ O n + 1 = E n`, so the set contains an element strictly below 906180359 and
906180359 is not its least element.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a076135.main) := by
  intro h
  have hO : OMA.S_oeis_a076135.O 1 = 0 := by
    simp [OMA.S_oeis_a076135.O, Finset.filter_singleton]
  have hE : OMA.S_oeis_a076135.E 1 = 1 := by
    simp [OMA.S_oeis_a076135.E, Finset.filter_singleton]
  have hs : (1 : ℕ) ∈ {n : ℕ | 0 < n ∧ OMA.S_oeis_a076135.O n + 1 = OMA.S_oeis_a076135.E n} := by
    refine ⟨by norm_num, ?_⟩
    rw [hO, hE]
  have hle : 906180359 ≤ 1 := h.2 hs
  omega
