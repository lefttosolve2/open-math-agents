import OMAStatements.S_oeis_a245709

open OMA.S_oeis_a245709

private theorem shiftOdd (n : ℕ) : Odd (shift n) := by
  unfold shift
  suffices ∀ l : List ℕ, (∀ p ∈ l, p.Prime) →
      Odd ((l.map next).prod) by
    exact this _ (fun _ hp => Nat.prime_of_mem_primeFactorsList hp)
  intro l
  induction l with
  | nil => intro _; exact odd_one
  | cons p l ih =>
    intro hall
    have htail := ih (fun q hq => hall q (List.mem_cons_of_mem p hq))
    have hp := (hall p (List.mem_cons_self ..)).two_le
    obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (p + 1)
    have hnext : p < next p ∧ (next p).Prime :=
      csInf_mem (show {q | p < q ∧ Nat.Prime q}.Nonempty from ⟨q, hq, hqp⟩)
    simp only [List.map_cons, List.prod_cons]
    exact (hnext.2.odd_of_ne_two (by omega)).mul htail

theorem OMA.solution : type_of% @OMA.S_oeis_a245709.main := by
  intro n ⟨hn, ⟨e, he, hval, hindex⟩, _⟩
  have hpar : perm e % 2 = e % 2 := by
    rw [perm]
    split
    · rfl
    · split
      · rename_i h
        rw [h]
        obtain ⟨k, hk⟩ := shiftOdd (perm (e / 2))
        omega
      · rename_i h
        obtain ⟨k, hk⟩ := shiftOdd (1 + perm (e / 2))
        omega
  have ee : e = 2*n := by omega
  subst e
  unfold evenHalf
  omega
