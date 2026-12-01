import OMAStatements.S_mo_133306
import Mathlib

open OMA.S_mo_133306 in
theorem OMA.solution : type_of% @OMA.S_mo_133306.main := by
  intro n N hn hN
  have : ((Nat.divisors n).filter (fun d => N ≤ d)).card ≤ (Finset.Icc 1 (n / N)).card := by
    apply Finset.card_le_card_of_injOn (fun d => n / d)
    · intro d hd
      simp only [Finset.coe_filter, Nat.mem_divisors, Set.mem_setOf_eq] at hd
      obtain ⟨⟨hdn, -⟩, hNd⟩ := hd
      have hd0 : 0 < d := by omega
      have hdle : d ≤ n := Nat.le_of_dvd hn hdn
      simp only [Finset.coe_Icc, Set.mem_Icc]
      refine ⟨Nat.div_pos hdle hd0, Nat.div_le_div_left hNd hN⟩
    · intro d1 h1 d2 h2 e
      simp only [Finset.coe_filter, Nat.mem_divisors, Set.mem_setOf_eq] at h1 h2
      have := congrArg (fun m => n / m) e
      simp only at this
      rwa [Nat.div_div_self h1.1.1 (by omega), Nat.div_div_self h2.1.1 (by omega)] at this
  simpa using this
