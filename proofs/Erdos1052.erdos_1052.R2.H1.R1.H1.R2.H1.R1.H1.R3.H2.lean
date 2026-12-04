import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R3

theorem L1 : ∀ (p k : ℕ), p % 3 = 2 → p ^ (k + k) % 3 = 1 := by
  intro p k hp
  induction k with
  | zero => simp
  | succ k ih =>
    have h : k.succ + k.succ = (k + k) + 2 := by omega
    rw [h, pow_add, Nat.mul_mod, ih, Nat.pow_mod, hp] <;> norm_num

theorem L2 : ∀ (p a : ℕ), p % 3 = 2 → Odd a → 3 ∣ 1 + p ^ a := by
  intro p a hp hodd
  obtain ⟨k, hk⟩ := hodd
  have ha : a = (k + k) + 1 := by omega
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, ha, pow_succ, Nat.mul_mod, L1 p k hp, hp] <;> norm_num

theorem L3 : ∀ (p a : ℕ), p % 3 = 2 → Odd a → 1 ≤ (1 + p ^ a).factorization 3 := by
  intro p a hp ha
  change 0 < (1 + p ^ a).factorization 3
  apply (by decide : Nat.Prime 3).factorization_pos_of_dvd <;>
    first | exact L2 p a hp ha | positivity

theorem L4 : ∀ (P : Finset ℕ) (e : ℕ → ℕ), (∏ p ∈ P, (1 + p ^ e p)) ≠ 0 := by
  intro P e
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    rw [Finset.prod_insert hp]
    have hpos : 0 < 1 + p ^ e p := by positivity
    exact mul_ne_zero hpos.ne' ih

theorem L5 : ∀ (P : Finset ℕ) (e : ℕ → ℕ) (p : ℕ), p ∉ P → ((insert p P).filter (fun q => q % 3 = 2 ∧ Odd (e q))).card ≤ (P.filter (fun q => q % 3 = 2 ∧ Odd (e q))).card + (1 + p ^ e p).factorization 3 := by
  intro P e p hp
  let f : ℕ → Prop := fun q => q % 3 = 2 ∧ Odd (e q)
  letI : DecidablePred f :=
    fun q => (inferInstance : Decidable (q % 3 = 2 ∧ Odd (e q)))
  change ((insert p P).filter f).card ≤
    (P.filter f).card + (1 + p ^ e p).factorization 3
  by_cases h : f p
  · have hf : (insert p P).filter f = insert p (P.filter f) := by
      apply Finset.ext
      intro q
      by_cases hq : q = p
      · subst q
        simp [h]
      · simp [hq]
    have hp' : p ∉ P.filter f := by
      intro hm
      exact hp (Finset.mem_filter.mp hm).1
    have hv := L3 p (e p) h.1 h.2
    rw [hf, Finset.card_insert_of_notMem hp']
    omega
  · have hf : (insert p P).filter f = P.filter f := by
      apply Finset.ext
      intro q
      by_cases hq : q = p
      · subst q
        simp [h]
      · simp [hq]
    rw [hf]
    omega

theorem L6 : ∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3 := by
  intro P e
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
      have hcard := L5 P e p hp
      have hne : 1 + p ^ e p ≠ 0 := by positivity
      rw [Finset.prod_insert hp, Nat.factorization_mul hne (L4 P e), Finsupp.add_apply]
      omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R3.H2 := by
  intro P e
  exact L6 P e
