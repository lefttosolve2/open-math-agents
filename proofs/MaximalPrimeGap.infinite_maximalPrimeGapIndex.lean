import FormalConjectures.Wikipedia.MaximalPrimeGap

/- Shorter version of the factorial-interval argument on main.
Split the count at the left endpoint to obtain consecutive indices directly. -/

open Nat Finset

theorem OMA.solution : type_of% @MaximalPrimeGap.infinite_maximalPrimeGapIndex := by
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  let M := (range (N + 1)).sup primeGap
  have h : ∃ n, M < primeGap n := by
    let x := (M + 1)!
    have hx : 0 < x := factorial_pos _
    have b := le_nth_count (p := Nat.Prime) infinite_setOfPred_prime (x + 2)
    cases e : count Nat.Prime (x + 2) with
    | zero => rw [e, nth_prime_zero_eq_two] at b; omega
    | succ c =>
      rw [e] at b
      have a := nth_lt_of_lt_count (show c < count Nat.Prime (x + 2) by omega)
      use c
      rw [primeGap]
      by_contra! w
      let p := nth Nat.Prime (c + 1)
      refine not_prime_of_dvd_of_lt (m := p - x) ?_ (by omega) (by omega) (prime_nth_prime (c + 1))
      have d : p - x ∣ x := dvd_factorial (by omega) (by omega)
      exact (d.add (dvd_refl _)).trans (dvd_of_eq (Nat.add_sub_of_le (by omega)))
  have g := Nat.find_spec h
  refine ⟨_, fun m hm => (not_lt.mp (Nat.find_min h hm)).trans_lt g, ?_⟩
  by_contra! w
  exact g.not_ge (le_sup (mem_range.mpr (by omega)))
