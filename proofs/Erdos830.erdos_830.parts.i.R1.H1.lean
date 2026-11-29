import OMAReductions.R_Erdos830_erdos_830_parts_i_R1

/-! Proof of H1 for Erdos830.erdos_830.parts.i.R1. -/

private lemma sigma_one_eq_add_proper (n : ℕ) :
    ArithmeticFunction.sigma 1 n = n + ∑ d ∈ n.properDivisors, d := by
  have h1 : ArithmeticFunction.sigma 1 n = ∑ d ∈ n.divisors, d := by
    simp [ArithmeticFunction.sigma_apply]
  rw [h1, Nat.sum_divisors_eq_sum_properDivisors_add_self, add_comm]

theorem OMA.solution : OMA.R_Erdos830_erdos_830_parts_i_R1.H1 := by
  intro h2 hfin
  let S : Finset (ℕ × ℕ) := hfin.toFinset
  let N : ℕ := S.sup Prod.fst
  obtain ⟨a, haN, ha1, hne, hcyc⟩ := h2 (N + 1)
  let b : ℕ := ∑ d ∈ a.properDivisors, d
  have hamic : IsAmicable a b := by
    refine ⟨?_, ?_, hne⟩
    · exact sigma_one_eq_add_proper a
    · rw [sigma_one_eq_add_proper b, hcyc, add_comm]
  have hmem : (a, b) ∈ S := hfin.mem_toFinset.mpr hamic
  have hle : a ≤ N := Finset.le_sup (f := Prod.fst) hmem
  omega
