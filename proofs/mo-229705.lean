import OMAStatements.S_mo_229705

namespace OMA.X_mo_229705

noncomputable def P : ℕ → ℕ
  | 0 => 2
  | n + 1 => (Nat.exists_infinite_primes (2 * P n + 1)).choose

theorem P_spec (n : ℕ) : 2 * P n + 1 ≤ P (n + 1) ∧ (P (n + 1)).Prime :=
  (Nat.exists_infinite_primes (2 * P n + 1)).choose_spec

theorem P_prime : ∀ n, (P n).Prime
  | 0 => Nat.prime_two
  | n + 1 => (P_spec n).2

theorem P_mono : StrictMono P :=
  strictMono_nat_of_lt_succ fun n => by have := (P_spec n).1; omega

theorem P_double (n : ℕ) : ∀ m, n < m → 2 * P n ≤ P m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => show 2 * P n ≤ P (n + 1); have := (P_spec n).1; omega
  | succ m _ ih => have := (P_spec m).1; omega

end OMA.X_mo_229705

open OMA.X_mo_229705 in
theorem OMA.solution : type_of% @OMA.S_mo_229705.main := by
  refine ⟨P, P_mono, P_prime, fun m n h => ?_⟩
  have hm : (0 : ℝ) < P m := by exact_mod_cast (P_prime m).pos
  rcases lt_trichotomy n m with hnm | rfl | hnm
  · have h2 : ((2 * P n : ℕ) : ℝ) ≤ (P m : ℝ) := by exact_mod_cast P_double n m hnm
    push_cast at h2
    have : (P n : ℝ) / P m ≤ 1 / 2 := by
      rw [div_le_iff₀ hm]; linarith
    linarith [h.1]
  · rw [div_self hm.ne'] at h
    exact lt_irrefl _ h.2
  · have h3 : (P m : ℝ) < P n := by exact_mod_cast P_mono hnm
    have : 1 < (P n : ℝ) / P m := by rw [one_lt_div hm]; exact h3
    linarith [h.2]
