import OMAStatements.S_oeis_a377321
import Mathlib.Tactic

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_oeis_a377321.main := by
  intro hGold n hn
  obtain ⟨p, q, hp, hq, hne, hpq⟩ := hGold (2 * n) ⟨n, by omega⟩ (by omega)
  have hnonempty : {k : ℕ | 0 < k ∧ (n - k).Prime ∧ (n + k).Prime}.Nonempty := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨n - p, by omega, ?_, ?_⟩
      · rwa [show n - (n - p) = p by omega]
      · rwa [show n + (n - p) = q by omega]
    · refine ⟨n - q, by omega, ?_, ?_⟩
      · rwa [show n - (n - q) = q by omega]
      · rwa [show n + (n - q) = p by omega]
  have hmem := Nat.sInf_mem hnonempty
  set k := OMA.S_oeis_a377321.A082467 n
  have hk_pos : 0 < k := hmem.1
  have hpm : (n - k).Prime := hmem.2.1
  have hpp : (n + k).Prime := hmem.2.2
  have hk_lt : k < n := by
    by_contra hge
    have h0 : n - k = 0 := by omega
    rw [h0] at hpm
    exact Nat.not_prime_zero hpm
  refine ⟨k, hk_pos, hk_lt, le_rfl, ?_⟩
  rw [hpm.primeFactors, hpp.primeFactors]
  simp
