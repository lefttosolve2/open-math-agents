import OMAStatements.S_mo_108006
import Mathlib

open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_108006.main := by
  classical
  refine ⟨?_, ?_⟩
  · intro m n hnm
    have hm : m ≠ 0 := by omega
    have hex : ∃ k, OMA.S_mo_108006.HasLargePrime m n k := by
      obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul m hm
      refine ⟨m + 1, p, hp, by omega, ?_⟩
      have hmem : p - m ∈ range (m + 1) := by simp; omega
      have := Finset.dvd_prod_of_mem (fun j => m + j) hmem
      simpa [show m + (p - m) = p by omega] using this
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩
    obtain ⟨p, hp, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul m hm
    apply Nat.find_min'
    refine ⟨p, hp, by omega, ?_⟩
    have hmem : p - m ∈ range (m + 1) := by simp; omega
    have := Finset.dvd_prod_of_mem (fun j => m + j) hmem
    simpa [show m + (p - m) = p by omega] using this
  · intro n p hn hp hnp hp2 hmin
    refine ⟨⟨p, hp, hnp, ?_⟩, ?_⟩
    · have hmem : p - n - 1 ∈ range (p - n) := by simp; omega
      have := Finset.dvd_prod_of_mem (fun j => n + 1 + j) hmem
      simpa [show n + 1 + (p - n - 1) = p by omega] using this
    · rintro j hj ⟨q, hq, hnq, hdvd⟩
      obtain ⟨i, hi, hqi⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 hdvd
      simp at hi
      have := Nat.le_of_dvd (by omega) hqi
      have := hmin q hq hnq
      omega
