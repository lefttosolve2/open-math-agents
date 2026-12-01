import OMAStatements.S_mo_351457
import Mathlib

private def sumRem351457 (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => n % (k + 1) + sumRem351457 n k

private def hasDiv351457 (p : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => (decide (2 ≤ k + 1) && p % (k + 1) == 0) || hasDiv351457 p k

private def ok351457 (p : ℕ) : Bool :=
  (p == 2 || p == 11 || p == 17 || p == 2161) || Nat.gcd p (sumRem351457 p p) == 1 ||
    decide (p < 2) || hasDiv351457 p (p - 1)

private def allOk351457 : ℕ → Bool
  | 0 => ok351457 0
  | n + 1 => ok351457 (n + 1) && allOk351457 n

private lemma sum_eq_351457 (n : ℕ) :
    ∀ m, ∑ k ∈ Finset.Icc 1 m, n % k = sumRem351457 n m := by
  intro m
  induction m with
  | zero => simp [sumRem351457]
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    simp only [sumRem351457]
    ring

private lemma hasDiv_spec_351457 (p : ℕ) :
    ∀ k, hasDiv351457 p k = true → ∃ d, 2 ≤ d ∧ d ≤ k ∧ d ∣ p := by
  intro k
  induction k with
  | zero =>
    intro h
    simp [hasDiv351457] at h
  | succ k ih =>
    intro h
    simp only [hasDiv351457, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq] at h
    rcases h with ⟨h2, hmod⟩ | h
    · exact ⟨k + 1, h2, le_refl _, Nat.dvd_of_mod_eq_zero hmod⟩
    · obtain ⟨d, hd2, hdk, hdp⟩ := ih h
      exact ⟨d, hd2, by omega, hdp⟩

private lemma allOk_spec_351457 :
    ∀ n, allOk351457 n = true → ∀ p ≤ n, ok351457 p = true := by
  intro n
  induction n with
  | zero =>
    intro h p hp
    have hp0 : p = 0 := by omega
    subst hp0
    exact h
  | succ n ih =>
    intro h p hp
    simp only [allOk351457, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge p (n + 1) with hlt | hge
    · exact ih h.2 p (by omega)
    · have hpn : p = n + 1 := by omega
      subst hpn
      exact h.1

private lemma allOk_2161_351457 : allOk351457 2161 = true := by decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_351457.main := by
  intro p hp
  have hS : OMA.S_mo_351457.S p = sumRem351457 p p := sum_eq_351457 p p
  have hok := allOk_spec_351457 2161 allOk_2161_351457 p hp
  rw [hS]
  constructor
  · rintro ⟨hprime, hg⟩
    simp only [ok351457, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hok
    rcases hok with ((h | h) | h) | h
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    · omega
    · have := hprime.two_le
      omega
    · obtain ⟨d, hd2, hdk, hdp⟩ := hasDiv_spec_351457 p (p - 1) h
      have h1 := (Nat.dvd_prime hprime).mp hdp
      have h2 := hprime.two_le
      omega
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, by decide +kernel⟩
    · exact ⟨by norm_num, by decide +kernel⟩
    · exact ⟨by norm_num, by decide +kernel⟩
    · exact ⟨by norm_num, by decide +kernel⟩
