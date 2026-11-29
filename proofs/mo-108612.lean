import OMAStatements.S_mo_108612
import Mathlib

/-!
If `φ x = n` with `x ≠ 0`, every prime power `p^k` exactly dividing `x` has `p^(k-1) (p-1) ∣ n`,
so `p ≤ n + 1` and `p^k ≤ n (n + 1)`; hence `x ≤ (n (n + 1))^(n + 2)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_108612.main := by
  intro n
  apply Set.Finite.subset (Set.finite_Iic ((n * (n + 1)) ^ (n + 2)))
  intro x hx
  have hx' : Nat.totient x = n := hx
  rw [Set.mem_Iic]
  rcases Nat.eq_zero_or_pos x with rfl | hxpos
  · exact Nat.zero_le _
  have hx0 : x ≠ 0 := hxpos.ne'
  have hn : 0 < n := by
    rw [← hx']
    exact Nat.totient_pos.mpr hxpos
  have hfac : ∀ p ∈ x.primeFactors, p ^ (x.factorization p - 1) * (p - 1) ∣ n := by
    intro p hp
    rw [← hx', Nat.totient_eq_prod_factorization hx0, Finsupp.prod, Nat.support_factorization]
    exact Finset.dvd_prod_of_mem (fun p => p ^ (x.factorization p - 1) * (p - 1)) hp
  have hbound : ∀ p ∈ x.primeFactors, p ^ x.factorization p ≤ n * (n + 1) ∧ p < n + 2 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hk : 0 < x.factorization p :=
      hpp.factorization_pos_of_dvd hx0 (Nat.dvd_of_mem_primeFactors hp)
    have hle := Nat.le_of_dvd hn (hfac p hp)
    have h1 : 1 ≤ p - 1 := by
      have := hpp.two_le
      omega
    have h2 : 1 ≤ p ^ (x.factorization p - 1) := Nat.one_le_pow _ _ hpp.pos
    have h3 : p - 1 ≤ n := le_trans (Nat.le_mul_of_pos_left _ h2) hle
    have h4 : p ^ (x.factorization p - 1) ≤ n := le_trans (Nat.le_mul_of_pos_right _ h1) hle
    have h5 : p ^ x.factorization p = p ^ (x.factorization p - 1) * p := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    refine ⟨?_, by omega⟩
    rw [h5]
    exact Nat.mul_le_mul h4 (by omega)
  have hprod := (Nat.factorization_prod_pow_eq_self hx0).symm
  rw [Finsupp.prod, Nat.support_factorization] at hprod
  have hcard : x.primeFactors.card ≤ n + 2 := by
    calc x.primeFactors.card ≤ (Finset.range (n + 2)).card :=
          Finset.card_le_card (fun p hp => Finset.mem_range.mpr (hbound p hp).2)
      _ = n + 2 := Finset.card_range _
  calc x = ∏ p ∈ x.primeFactors, p ^ x.factorization p := hprod
    _ ≤ ∏ _p ∈ x.primeFactors, (n * (n + 1)) :=
        Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (hbound p hp).1)
    _ = (n * (n + 1)) ^ x.primeFactors.card := Finset.prod_const _
    _ ≤ (n * (n + 1)) ^ (n + 2) := Nat.pow_le_pow_right (Nat.mul_pos hn (Nat.succ_pos n)) hcard
