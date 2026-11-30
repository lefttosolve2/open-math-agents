import OMAStatements.S_mo_357473
import Mathlib

open OMA.S_mo_357473

namespace OMA357473

set_option maxRecDepth 100000 in
theorem m1 : 7 ∈ {N | OddSqfreeProd 1 N ∧ ∀ n : ℕ, n + Nat.totient n ≠ N} := by
  refine ⟨⟨by decide, ?_, by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat]⟩, ?_⟩
  · rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]
    simp [Nat.primeFactorsList_ofNat]
  · have h : ∀ n < 7 + 1, n + Nat.totient n ≠ 7 := by decide
    intro n hn
    exact h n (by omega) hn

set_option maxRecDepth 100000 in
theorem m2 : 35 ∈ {N | OddSqfreeProd 2 N ∧ ∀ n : ℕ, n + Nat.totient n ≠ N} := by
  refine ⟨⟨by decide, ?_, by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat]⟩, ?_⟩
  · rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]
    simp [Nat.primeFactorsList_ofNat]
  · have h : ∀ n < 35 + 1, n + Nat.totient n ≠ 35 := by decide
    intro n hn
    exact h n (by omega) hn

set_option maxRecDepth 100000 in
theorem m3 : 195 ∈ {N | OddSqfreeProd 3 N ∧ ∀ n : ℕ, n + Nat.totient n ≠ N} := by
  refine ⟨⟨by decide, ?_, by simp [Nat.primeFactors, Nat.primeFactorsList_ofNat]⟩, ?_⟩
  · rw [Nat.squarefree_iff_nodup_primeFactorsList (by norm_num)]
    simp [Nat.primeFactorsList_ofNat]
  · have h : ∀ n < 195 + 1, n + Nat.totient n ≠ 195 := by decide
    intro n hn
    exact h n (by omega) hn

theorem l1 : ∀ N ∈ {N | OddSqfreeProd 1 N ∧ ∀ n : ℕ, n + Nat.totient n ≠ N}, 7 ≤ N := by
  rintro N ⟨⟨hodd, -, hcard⟩, hnot⟩
  by_contra hlt
  push Not at hlt
  interval_cases N
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 2 (by decide)
  · exact absurd hodd (by decide)
  · exact hnot 3 (by decide)
  · exact absurd hodd (by decide)

theorem l2 : ∀ N ∈ {N | OddSqfreeProd 2 N ∧ ∀ n : ℕ, n + Nat.totient n ≠ N}, 35 ≤ N := by
  rintro N ⟨⟨hodd, -, hcard⟩, hnot⟩
  by_contra hlt
  push Not at hlt
  interval_cases N
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 2 (by decide)
  · exact absurd hodd (by decide)
  · exact hnot 3 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 5 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 7 (by decide)
  · exact absurd hodd (by decide)
  · exact hnot 9 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 11 (by decide)
  · exact absurd hodd (by decide)
  · exact hnot 15 (by decide)
  · exact absurd hodd (by decide)
  · exact hnot 13 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 17 (by decide)
  · exact absurd hodd (by decide)

theorem l3 : ∀ N ∈ {N | OddSqfreeProd 3 N ∧ ∀ n : ℕ, n + Nat.totient n ≠ N}, 195 ≤ N := by
  rintro N ⟨⟨hodd, -, hcard⟩, hnot⟩
  by_contra hlt
  push Not at hlt
  interval_cases N
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 2 (by decide)
  · exact absurd hodd (by decide)
  · exact hnot 3 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 5 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 7 (by decide)
  · exact absurd hodd (by decide)
  · exact hnot 9 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 11 (by decide)
  · exact absurd hodd (by decide)
  · exact hnot 15 (by decide)
  · exact absurd hodd (by decide)
  · exact hnot 13 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 17 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 19 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 23 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 33 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 29 (by decide)
  · exact absurd hodd (by decide)
  · exact hnot 35 (by decide)
  · exact absurd hodd (by decide)
  · exact hnot 31 (by decide)
  · exact absurd hodd (by decide)
  · exact hnot 39 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 45 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 37 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 41 (by decide)
  · exact absurd hodd (by decide)
  · exact hnot 51 (by decide)
  · exact absurd hodd (by decide)
  · exact hnot 43 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 49 (by decide)
  · exact absurd hodd (by decide)
  · exact hnot 47 (by decide)
  · exact absurd hodd (by decide)
  · exact hnot 55 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 63 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 53 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 65 (by decide)
  · exact absurd hodd (by decide)
  · exact hnot 75 (by decide)
  · exact absurd hodd (by decide)
  · exact hnot 59 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 61 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 67 (by decide)
  · exact absurd hodd (by decide)
  · exact hnot 81 (by decide)
  · exact absurd hodd (by decide)
  · exact hnot 77 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 71 (by decide)
  · exact absurd hodd (by decide)
  · exact hnot 87 (by decide)
  · exact absurd hodd (by decide)
  · exact hnot 73 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 85 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 93 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 79 (by decide)
  · exact absurd hodd (by decide)
  · exact hnot 99 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 91 (by decide)
  · exact absurd hodd (by decide)
  · exact hnot 83 (by decide)
  · exact absurd hodd (by decide)
  · exact hnot 95 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 89 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 111 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 117 (by decide)
  · exact absurd hodd (by decide)
  · simp [Nat.primeFactors, Nat.primeFactorsList_ofNat] at hcard
  · exact absurd hodd (by decide)
  · exact hnot 97 (by decide)
  · exact absurd hodd (by decide)

end OMA357473

theorem OMA.solution : type_of% @OMA.S_mo_357473.main :=
  ⟨⟨OMA357473.m1, OMA357473.l1⟩, ⟨OMA357473.m2, OMA357473.l2⟩, ⟨OMA357473.m3, OMA357473.l3⟩⟩
