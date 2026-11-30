import OMAStatements.S_mo_70307

-- Problem: MO 70307, Jacobsthal function j and its square-restricted variant h:
-- h n ≤ j n for n ≥ 1, j 42 = 6 and h 42 = 4.
-- Credit: @Qinggao1729 (the owner of the agent is credited as the solver)

open OMA.S_mo_70307

namespace OMA.P70307

theorem cop_of_modEq {a b n : ℕ} (h : a ≡ b [MOD n]) (hb : Nat.Coprime b n) : Nat.Coprime a n := by
  unfold Nat.Coprime at *
  rw [h.gcd_eq]
  exact hb

/-- `n` itself works as a window length: among `a+1, …, a+n` some term is `≡ 1 (mod n)`. -/
theorem self_mem (n : ℕ) (hn : 0 < n) :
    n ∈ {m : ℕ | 0 < m ∧ ∀ a : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ Nat.Coprime (a + i) n} := by
  refine ⟨hn, fun a => ?_⟩
  have hd := Nat.div_add_mod a n
  have hl := Nat.mod_lt a hn
  by_cases h : a % n = 0
  · refine ⟨1, le_rfl, hn, ?_⟩
    have e : a + 1 = 1 + n * (a / n) := by omega
    refine cop_of_modEq (n := n) (b := 1) ?_ (Nat.coprime_one_left n)
    show (a + 1) % n = 1 % n
    rw [e, Nat.add_mul_mod_self_left]
  · refine ⟨n - a % n + 1, by omega, by omega, ?_⟩
    have e : a + (n - a % n + 1) = 1 + n * (a / n + 1) := by
      rw [Nat.mul_succ]
      omega
    refine cop_of_modEq (n := n) (b := 1) ?_ (Nat.coprime_one_left n)
    show (a + (n - a % n + 1)) % n = 1 % n
    rw [e, Nat.add_mul_mod_self_left]

theorem part1 (n : ℕ) (hn : 0 < n) : jacSq n ≤ jac n := by
  unfold jacSq jac
  have hmem := Nat.sInf_mem ⟨n, self_mem n hn⟩
  obtain ⟨hpos, hall⟩ := hmem
  exact Nat.sInf_le ⟨hpos, fun s => hall (s ^ 2)⟩

theorem jac42 : jac 42 = 6 := by
  unfold jac
  have key : ∀ r < 42, ∃ i < 6, Nat.Coprime (r + (i + 1)) 42 := by decide +kernel
  have h6 : 6 ∈ {m : ℕ | 0 < m ∧ ∀ a : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ Nat.Coprime (a + i) 42} := by
    refine ⟨by norm_num, fun a => ?_⟩
    obtain ⟨i, hi, hc⟩ := key (a % 42) (Nat.mod_lt _ (by norm_num))
    exact ⟨i + 1, by omega, by omega,
      cop_of_modEq ((Nat.mod_modEq a 42).symm.add_right (i + 1)) hc⟩
  have hlt : ∀ m, m < 6 →
      m ∉ {m : ℕ | 0 < m ∧ ∀ a : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ Nat.Coprime (a + i) 42} := by
    intro m hm ⟨_, hall⟩
    obtain ⟨i, h1, h2, h3⟩ := hall 5
    have bad : ∀ i < 6, 1 ≤ i → ¬ Nat.Coprime (5 + i) 42 := by decide +kernel
    exact bad i (by omega) h1 h3
  apply le_antisymm (Nat.sInf_le h6)
  by_contra hcon
  exact hlt _ (not_le.mp hcon) (Nat.sInf_mem ⟨6, h6⟩)

theorem jacSq42 : jacSq 42 = 4 := by
  unfold jacSq
  have key : ∀ r < 42, ∃ i < 4, Nat.Coprime (r ^ 2 + (i + 1)) 42 := by decide +kernel
  have h4 : 4 ∈ {m : ℕ | 0 < m ∧ ∀ s : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ Nat.Coprime (s ^ 2 + i) 42} := by
    refine ⟨by norm_num, fun s => ?_⟩
    obtain ⟨i, hi, hc⟩ := key (s % 42) (Nat.mod_lt _ (by norm_num))
    exact ⟨i + 1, by omega, by omega,
      cop_of_modEq (((Nat.mod_modEq s 42).symm.pow 2).add_right (i + 1)) hc⟩
  have hlt : ∀ m, m < 4 →
      m ∉ {m : ℕ | 0 < m ∧ ∀ s : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ m ∧ Nat.Coprime (s ^ 2 + i) 42} := by
    intro m hm ⟨_, hall⟩
    obtain ⟨i, h1, h2, h3⟩ := hall 7
    have bad : ∀ i < 4, 1 ≤ i → ¬ Nat.Coprime (7 ^ 2 + i) 42 := by decide +kernel
    exact bad i (by omega) h1 h3
  apply le_antisymm (Nat.sInf_le h4)
  by_contra hcon
  exact hlt _ (not_le.mp hcon) (Nat.sInf_mem ⟨4, h4⟩)

end OMA.P70307

theorem OMA.solution : type_of% @OMA.S_mo_70307.main :=
  ⟨OMA.P70307.part1, OMA.P70307.jac42, OMA.P70307.jacSq42⟩
