import OMAStatements.S_mo_70307

open OMA.S_mo_70307 in
theorem OMA.solution : type_of% @OMA.S_mo_70307.main := by
  let S (n : ℕ) (f : ℕ → ℕ) := {m : ℕ | 0 < m ∧ ∀ a, ∃ i, 1 ≤ i ∧ i ≤ m ∧ Nat.Coprime (f a+i) n}
  let exactGap (b m a : ℕ) (hm : 0 < m)
      (up : ∀ t < 42, ∃ i ≤ m, 1 ≤ i ∧ Nat.Coprime (t^b+i) 42)
      (lo : ∀ i < m, 1 ≤ i → ¬ Nat.Coprime (a^b+i) 42) :
      sInf (S 42 (fun t => t^b)) = m := by
    have h : m ∈ S 42 (fun t => t^b) := ⟨hm, fun t => by
      obtain ⟨i, hi, ip, hc⟩ := up (t%42) (by omega)
      refine ⟨i, ip, hi, ?_⟩
      change Nat.gcd (t^b+i) 42 = 1
      change Nat.gcd ((t%42)^b+i) 42 = 1 at hc
      rw [Nat.gcd_comm (t^b+i), Nat.gcd_rec 42]
      rw [Nat.gcd_comm ((t%42)^b+i), Nat.gcd_rec 42] at hc
      rwa [Nat.add_mod, Nat.pow_mod, ← Nat.add_mod]
    ⟩
    obtain ⟨i, ip, hi, hc⟩ := (Nat.sInf_mem ⟨m,h⟩).2 a
    exact le_antisymm (Nat.sInf_le h) (le_of_not_gt fun lt => lo i (hi.trans_lt lt) ip hc)
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have h : n+1 ∈ S n id := ⟨by omega, fun a => by
      have ha := Nat.mod_lt a hn
      refine ⟨n+1-a%n, by omega, by omega, ?_⟩
      change Nat.Coprime (a+(n+1-a%n)) n
      rw [show a+(n+1-a%n) = 1+n*(a/n+1) by
        have := Nat.mod_add_div a n
        rw [Nat.mul_add, mul_one]
        omega, Nat.coprime_add_mul_left_left]
      exact Nat.coprime_one_left _
    ⟩
    exact Nat.sInf_le ⟨(Nat.sInf_mem ⟨n+1,h⟩).1, fun a => (Nat.sInf_mem ⟨n+1,h⟩).2 (a^2)⟩
  · simpa only [jac, S, pow_one] using exactGap 1 6 5 (by decide) (by decide +kernel) (by decide)
  · exact exactGap 2 4 1 (by decide) (by decide +kernel) (by decide)
