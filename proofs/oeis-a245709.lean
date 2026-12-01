import OMAStatements.S_oeis_a245709

-- Problem: A245709: fixed points of A245705 and A245706.
-- Upstream: statements/oeis-a245709.lean (declaration OMA.S_oeis_a245709.main)
-- Credit: @gaudinfrederic (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace P709

open OMA.S_oeis_a245709

theorem next_spec (p : ℕ) : p < next p ∧ Nat.Prime (next p) := by
  have hne : {q | p < q ∧ Nat.Prime q}.Nonempty := by
    obtain ⟨q, hq1, hq2⟩ := Nat.exists_infinite_primes (p + 1)
    exact ⟨q, by omega, hq2⟩
  exact Nat.sInf_mem hne

theorem next_odd {p : ℕ} (hp : p.Prime) : Odd (next p) := by
  obtain ⟨hlt, hpr⟩ := next_spec p
  exact hpr.odd_of_ne_two (by have := hp.two_le; omega)

theorem list_prod_odd (l : List ℕ) : (∀ x ∈ l, Odd x) → Odd l.prod := by
  induction l with
  | nil => intro _; exact odd_one
  | cons a l ih =>
    intro h
    rw [List.prod_cons]
    exact (h a List.mem_cons_self).mul (ih fun x hx => h x (List.mem_cons_of_mem a hx))

theorem shift_odd (m : ℕ) : Odd (shift m) := by
  show Odd (m.primeFactorsList.map next).prod
  apply list_prod_odd
  intro x hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact next_odd (Nat.prime_of_mem_primeFactorsList hp)

theorem perm_eq_even {n : ℕ} (hn : 1 ≤ n) : perm (2 * n) = 1 + shift (perm n) := by
  conv_lhs => rw [perm]
  split_ifs with h1 h2
  · exact absurd h1 (by omega)
  · have h : (2 * n) / 2 = n := by omega
    rw [h]
  · exact absurd h2 (by omega)

theorem perm_eq_odd {n : ℕ} (hn : 1 ≤ n) : perm (2 * n + 1) = shift (1 + perm n) := by
  conv_lhs => rw [perm]
  split_ifs with h1 h2
  · exact absurd h1 (by omega)
  · exact absurd h2 (by omega)
  · have h : (2 * n + 1) / 2 = n := by omega
    rw [h]

theorem perm_odd_val {m : ℕ} (hm : 1 < m) (h : m % 2 = 1) : Odd (perm m) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
  rw [perm_eq_odd (by omega : 1 ≤ k)]
  exact shift_odd _

theorem perm_even_val {n : ℕ} (hn : 1 ≤ n) : Even (perm (2 * n)) := by
  rw [perm_eq_even hn, Nat.add_comm]
  exact (shift_odd _).add_one

theorem main_proof (n : ℕ) (h : IsCommonFixed n) : evenHalf n = oddHalf n := by
  obtain ⟨hn, ecl, -⟩ := h
  obtain ⟨e, -, hpe, hde⟩ := ecl
  have h2e : 2 * evenHalf n = perm (2 * n) := by
    obtain ⟨s, hs⟩ := perm_even_val hn
    unfold evenHalf
    omega
  have hee : e = 2 * n := by
    rcases Nat.mod_two_eq_zero_or_one e with hpar | hpar
    · omega
    · exfalso
      have ho : Odd (perm e) := perm_odd_val (by omega) hpar
      obtain ⟨t, ht⟩ := ho
      omega
  rw [hee] at hpe
  omega

end P709

theorem OMA.solution : type_of% @OMA.S_oeis_a245709.main :=
  P709.main_proof
