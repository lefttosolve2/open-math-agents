import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H2_R1_H2_R3

theorem L1 : ∀ (c a p : ℕ), 5 ≤ a → Nat.Prime p → ¬ p ∣ 2 ^ a * c → Odd p := by
  intro c a p ha hp hnd
  apply hp.odd_of_ne_two
  intro h
  subst p
  apply hnd
  cases a with
  | zero => omega
  | succ a =>
    refine ⟨2 ^ a * c, ?_⟩
    rw [pow_succ]
    ring

theorem L2 : ∀ (p : ℕ), Odd p → (2 : ℕ) ^ (if p % 4 = 3 then 2 else 1) ∣ 1 + p := by
  intro p hp
  by_cases h : p % 4 = 3
  · rw [if_pos h]
    change 4 ∣ 1 + p
    omega
  · rw [if_neg h]
    have hpmod := Nat.odd_iff.mp hp
    change 2 ∣ 1 + p
    omega

theorem L3 : ∀ (S : Finset ℕ), (∀ p ∈ S, Odd p) → (2 : ℕ) ^ ((S.filter (fun p => p % 4 = 3)).card + S.card) ∣ Finset.prod S (fun p => 1 + p) := by
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hp ih =>
    intro hodd
    have hpf : p ∉ T.filter (fun q => q % 4 = 3) := by
      intro hm
      exact hp (Finset.mem_filter.mp hm).1
    have hexp :
        ((insert p T).filter (fun q => q % 4 = 3)).card + (insert p T).card =
          (if p % 4 = 3 then 2 else 1) +
            ((T.filter (fun q => q % 4 = 3)).card + T.card) := by
      by_cases h4 : p % 4 = 3 <;>
        simp only [Finset.filter_insert, h4, if_true, if_false,
          Finset.card_insert_of_notMem hp, Finset.card_insert_of_notMem hpf] <;>
        omega
    rw [hexp, pow_add, Finset.prod_insert hp]
    exact mul_dvd_mul
      (L2 p (hodd p (Finset.mem_insert_self p T)))
      (ih (fun q hq => hodd q (Finset.mem_insert_of_mem hq)))

theorem L4 : ∀ (S : Finset ℕ), (∀ p ∈ S, Odd p) → Odd (Finset.prod S (fun p => p)) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro _
      rw [Finset.prod_empty]
      exact ⟨0, rfl⟩
  | @insert a s ha ih =>
      intro h
      rw [Finset.prod_insert ha]
      exact (h a (Finset.mem_insert_self a s)).mul
        (ih (fun p hp => h p (Finset.mem_insert_of_mem hp)))

theorem L5 : ∀ (n j k : ℕ), Odd n → (2 : ℕ) ^ k ∣ 2 ^ j * n → k ≤ j := by
  intro n j k hn
  induction j generalizing k with
  | zero =>
    intro h
    cases k with
    | zero => exact Nat.le_refl 0
    | succ k =>
      have hpow : (2 : ℕ) ∣ 2 ^ k.succ := by
        exact ⟨2 ^ k, by rw [pow_succ, Nat.mul_comm]⟩
      have htwo : (2 : ℕ) ∣ n := by
        simpa only [pow_zero, one_mul] using dvd_trans hpow h
      obtain ⟨s, hs⟩ := htwo
      have hodd := Nat.odd_iff.mp hn
      omega
  | succ j ih =>
    intro h
    cases k with
    | zero => exact Nat.zero_le _
    | succ k =>
      obtain ⟨t, ht⟩ := h
      have he : ((2 : ℕ) ^ j * n) * 2 = ((2 : ℕ) ^ k * t) * 2 := by
        calc
          ((2 : ℕ) ^ j * n) * 2 = 2 ^ j.succ * n := by
            rw [pow_succ]
            ring
          _ = 2 ^ k.succ * t := ht
          _ = ((2 : ℕ) ^ k * t) * 2 := by
            rw [pow_succ]
            ring
      have he' : (2 : ℕ) ^ j * n = 2 ^ k * t := by omega
      exact Nat.succ_le_succ (ih k ⟨t, he'⟩)

theorem L6 : ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → (∀ p ∈ S, Nat.Prime p ∧ ¬ p ∣ 2 ^ a * c) → Finset.prod (2 ^ a * c).primeFactors (fun p => 1 + p ^ (2 ^ a * c).factorization p) * Finset.prod S (fun p => 1 + p) = (2 * (2 ^ a * c)) * Finset.prod S (fun p => p) → (S.filter (fun p => p % 4 = 3)).card + S.card ≤ a + 1 := by
  intro c a S hc ha hp hbal
  have hodd : ∀ p ∈ S, Odd p := by
    intro p hmem
    exact L1 c a p ha (hp p hmem).1 (hp p hmem).2
  obtain ⟨t, ht⟩ := L3 S hodd
  have hd : (2 : ℕ) ^ ((S.filter (fun p => p % 4 = 3)).card + S.card) ∣
      (2 * (2 ^ a * c)) * Finset.prod S (fun p => p) := by
    refine ⟨Finset.prod (2 ^ a * c).primeFactors
      (fun p => 1 + p ^ (2 ^ a * c).factorization p) * t, ?_⟩
    rw [← hbal, ht]
    ring
  have hscale : (2 * (2 ^ a * c)) * Finset.prod S (fun p => p) =
      2 ^ (a + 1) * (c * Finset.prod S (fun p => p)) := by
    rw [pow_succ]
    ring
  rw [hscale] at hd
  exact L5 (c * Finset.prod S (fun p => p)) (a + 1)
    ((S.filter (fun p => p % 4 = 3)).card + S.card) (hc.mul (L4 S hodd)) hd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H2_R2_H2_R1_H2_R3.H3 := by
  intro c a S hc ha hS heq
  exact L6 c a S hc ha hS heq
