import OMAStatements.S_mo_108006
import Mathlib

/-!
(A) By Bertrand's postulate there is a prime `p` with `m < p ≤ 2 m`; it is the factor `m + (p - m)`
of the product of length `m + 1`, so some length works, and `Nat.find` gives the least one.
(B) The product of length `p - n` starting at `n + 1` ends with the factor `p`. A shorter product only
has factors `< p`, so any prime `q > n` dividing it would divide a factor, hence be `< p`,
contradicting the minimality of `p`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_108006.main := by
  classical
  refine ⟨?_, ?_⟩
  · intro m n hnm
    obtain ⟨p, hp, hmp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
    have hmem : p - m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    have hk : OMA.S_mo_108006.HasLargePrime m n (m + 1) :=
      ⟨p, hp, by omega,
        calc p = m + (p - m) := by omega
          _ ∣ _ := Finset.dvd_prod_of_mem (fun j => m + j) hmem⟩
    have hex : ∃ k, OMA.S_mo_108006.HasLargePrime m n k := ⟨_, hk⟩
    exact ⟨Nat.find hex, Nat.find_min' hex hk, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
  · intro n p _ hp hnp _ hmin
    refine ⟨⟨p, hp, hnp, ?_⟩, ?_⟩
    · have hmem : p - n - 1 ∈ Finset.range (p - n) := Finset.mem_range.mpr (by omega)
      calc p = n + 1 + (p - n - 1) := by omega
        _ ∣ _ := Finset.dvd_prod_of_mem (fun j => n + 1 + j) hmem
    · rintro j hj ⟨q, hq, hnq, hdvd⟩
      obtain ⟨i, hi, hqi⟩ := (Prime.dvd_finsetProd_iff hq.prime _).mp hdvd
      have h1 := Nat.le_of_dvd (by omega) hqi
      have h2 := hmin q hq hnq
      rw [Finset.mem_range] at hi
      omega
