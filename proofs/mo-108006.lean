import OMAStatements.S_mo_108006

open Finset

namespace ZetaAux108006

open OMA.S_mo_108006

theorem hasLarge_of_prime (m n p : ℕ) (hp : p.Prime) (hn : n < m) (hmp : m ≤ p) :
    HasLargePrime m n (p - m + 1) := by
  refine ⟨p, hp, lt_of_lt_of_le hn hmp, ?_⟩
  have h1 : p - m ∈ range (p - m + 1) := by simp
  have h2 := Finset.dvd_prod_of_mem (fun j => m + j) h1
  have e : m + (p - m) = p := by omega
  simpa only [e] using h2

theorem sol : (∀ m n : ℕ, n < m → ∃ k ≤ m + 1, HasLargePrime m n k ∧
      ∀ j < k, ¬ HasLargePrime m n j) ∧
    (∀ n p : ℕ, 0 < n → p.Prime → n < p → p ≤ 2 * n →
      (∀ q, q.Prime → n < q → p ≤ q) →
        HasLargePrime (n + 1) n (p - n) ∧
          ∀ j < p - n, ¬ HasLargePrime (n + 1) n j) := by
  classical
  constructor
  · intro m n hnm
    have hm : 0 < m := by omega
    obtain ⟨p, hp, hmp, hp2⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
    have hex : ∃ k, HasLargePrime m n k := ⟨p - m + 1, hasLarge_of_prime m n p hp hnm hmp.le⟩
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
    have := Nat.find_min' hex (hasLarge_of_prime m n p hp hnm hmp.le)
    omega
  · intro n p hn hp hnp hp2 hmin
    constructor
    · have := hasLarge_of_prime (n + 1) n p hp (by omega) (by omega)
      have e : p - (n + 1) + 1 = p - n := by omega
      rwa [e] at this
    · intro j hj ⟨q, hq, hnq, hqd⟩
      rw [Prime.dvd_finsetProd_iff hq.prime] at hqd
      obtain ⟨i, hi, hqi⟩ := hqd
      rw [Finset.mem_range] at hi
      have hle := Nat.le_of_dvd (by omega) hqi
      have := hmin q hq hnq
      omega

end ZetaAux108006

theorem OMA.solution : type_of% @OMA.S_mo_108006.main := ZetaAux108006.sol

