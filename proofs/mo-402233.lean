import OMAStatements.S_mo_402233

namespace OMA.P_mo_402233

private lemma phi_sq :
    OMA.S_mo_402233.φ ^ 2 = OMA.S_mo_402233.φ + 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [OMA.S_mo_402233.φ]
  nlinarith

private lemma phi_pow_succ_eq (k : ℕ) (hk : 1 ≤ k) :
    OMA.S_mo_402233.φ ^ (k + 1) =
      OMA.S_mo_402233.F k * OMA.S_mo_402233.φ + OMA.S_mo_402233.F (k - 1) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [OMA.S_mo_402233.F, Nat.sub_self, Nat.zero_add, Nat.fib_one, Nat.fib_two,
      Nat.cast_one, one_mul, show (1 : ℕ) + 1 = 2 by rfl]
    exact phi_sq
  | succ m hm ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 by rfl, pow_succ, ih, add_mul, mul_assoc, ← sq, phi_sq]
    have hfib : OMA.S_mo_402233.F (m + 1) = OMA.S_mo_402233.F m + OMA.S_mo_402233.F (m - 1) := by
      simp only [OMA.S_mo_402233.F]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
      simp only [add_tsub_cancel_right]
      have hrec : Nat.fib (k + 1 + 1 + 1) = Nat.fib (k + 1 + 1) + Nat.fib (k + 1) :=
        (Nat.fib_add_two (n := k + 1)).trans (Nat.add_comm _ _)
      exact_mod_cast hrec
    simp only [Nat.add_sub_cancel]
    rw [hfib]
    ring

/-- With the indexing `F 0 = F 1 = 1` (`Nat.fib (k + 1)`), the identity `φ^k = F k * φ + F (k - 1)`
fails at `k = 1`, while the shifted identity `φ^(k + 1) = F k * φ + F (k - 1)` holds for all
`k ≥ 1`. -/
theorem solution_main : type_of% @OMA.S_mo_402233.main := by
  refine ⟨?_, phi_pow_succ_eq⟩
  intro h
  have h1 := h 1 le_rfl
  simp only [pow_one, OMA.S_mo_402233.F, Nat.sub_self, Nat.zero_add,
    show (1 : ℕ) + 1 = 2 by rfl, Nat.fib_one, Nat.fib_two, Nat.cast_one, one_mul] at h1
  linarith

end OMA.P_mo_402233

theorem OMA.solution : type_of% @OMA.S_mo_402233.main :=
  OMA.P_mo_402233.solution_main
