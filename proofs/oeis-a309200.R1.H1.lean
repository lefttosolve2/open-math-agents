import OMAReductions.R_oeis_a309200_R1

-- Step oeis-a309200.R1.H1: hypothesis H1 of reduction oeis-a309200.R1
-- Credit: @moopmopper
-- H1 := Function.Injective a, where a n = sInf (candidates n (used n)) is the least positive
-- divisor of catalan (n + 1) that is not among a 0, ..., a (n - 1).
-- Proof: used n = {a i | i < n}. By induction every element of used n is < catalan (n + 1)
-- (each a i divides catalan (i + 1), and catalan (k + 1) < catalan (k + 2) by the two-term
-- recurrence (k + 3) * catalan (k + 2) = (4 k + 6) * catalan (k + 1)). Hence catalan (n + 1) is
-- always a candidate, the candidate set is nonempty, and a n is a member of it: a n is not in
-- used n. For i < n the value a i is in used n, so a i ≠ a n.

namespace OMA.P_oeis_a309200_R1_H1

open OMA.S_oeis_a309200

theorem catalan_pos' (n : ℕ) : 0 < catalan n := by
  rcases Nat.eq_zero_or_pos (catalan n) with h0 | h0
  · have h := succ_mul_catalan_eq_centralBinom n
    rw [h0, Nat.mul_zero] at h
    exact absurd h.symm (Nat.centralBinom_ne_zero n)
  · exact h0

theorem catalan_step (k : ℕ) : catalan (k + 1) < catalan (k + 2) := by
  have e1 : (k + 2) * catalan (k + 1) = Nat.centralBinom (k + 1) :=
    succ_mul_catalan_eq_centralBinom (k + 1)
  have e2 : (k + 3) * catalan (k + 2) = Nat.centralBinom (k + 2) :=
    succ_mul_catalan_eq_centralBinom (k + 2)
  have e3 : (k + 2) * Nat.centralBinom (k + 2)
      = 2 * (2 * (k + 1) + 1) * Nat.centralBinom (k + 1) :=
    Nat.succ_mul_centralBinom_succ (k + 1)
  have hpos := catalan_pos' (k + 1)
  have h4 : (k + 2) * ((k + 3) * catalan (k + 2))
      = (k + 2) * ((4 * k + 6) * catalan (k + 1)) := by
    rw [e2, e3, ← e1]
    ring
  have h5 : (k + 3) * catalan (k + 2) = (4 * k + 6) * catalan (k + 1) :=
    Nat.eq_of_mul_eq_mul_left (by omega) h4
  by_contra hle
  rw [not_lt] at hle
  have h6 : (k + 3) * catalan (k + 2) ≤ (k + 3) * catalan (k + 1) :=
    Nat.mul_le_mul_left _ hle
  nlinarith [h5, h6, hpos, Nat.zero_le (k * catalan (k + 1))]

theorem mem_candidates (n : ℕ) (s : Set ℕ) (x : ℕ) :
    x ∈ candidates n s ↔ 0 < x ∧ x ∣ catalan (n + 1) ∧ x ∉ s := Iff.rfl

theorem used_succ (n : ℕ) : used (n + 1) = insert (a n) (used n) := rfl

theorem mem_used (n x : ℕ) : x ∈ used n ↔ ∃ i, i < n ∧ a i = x := by
  induction n with
  | zero => simp [used]
  | succ n ih =>
    rw [used_succ, Set.mem_insert_iff, ih]
    constructor
    · rintro (h | ⟨i, hi, rfl⟩)
      · exact ⟨n, Nat.lt_succ_self n, h.symm⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_or_ge i n with h | h
      · exact Or.inr ⟨i, h, rfl⟩
      · have hin : i = n := by omega
        exact Or.inl (by rw [hin])

theorem used_lt (n : ℕ) : ∀ x, x ∈ used n → x < catalan (n + 1) := by
  induction n with
  | zero =>
    intro x hx
    obtain ⟨i, hi, -⟩ := (mem_used 0 x).mp hx
    omega
  | succ n ih =>
    intro x hx
    have hc : catalan (n + 1) ∈ candidates n (used n) :=
      (mem_candidates _ _ _).mpr ⟨catalan_pos' _, dvd_rfl, fun h => lt_irrefl _ (ih _ h)⟩
    have ha : a n ∈ candidates n (used n) := Nat.sInf_mem ⟨_, hc⟩
    obtain ⟨-, hdvd, -⟩ := (mem_candidates _ _ _).mp ha
    rw [used_succ, Set.mem_insert_iff] at hx
    rcases hx with hx | hx
    · rw [hx]
      exact lt_of_le_of_lt (Nat.le_of_dvd (catalan_pos' _) hdvd) (catalan_step n)
    · exact lt_trans (ih x hx) (catalan_step n)

theorem a_mem (n : ℕ) : 0 < a n ∧ a n ∣ catalan (n + 1) ∧ a n ∉ used n := by
  have hc : catalan (n + 1) ∈ candidates n (used n) :=
    (mem_candidates _ _ _).mpr ⟨catalan_pos' _, dvd_rfl, fun h => lt_irrefl _ (used_lt n _ h)⟩
  have ha : a n ∈ candidates n (used n) := Nat.sInf_mem ⟨_, hc⟩
  exact (mem_candidates _ _ _).mp ha

theorem a_inj : Function.Injective a := by
  intro i j hij
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact (a_mem j).2.2 ((mem_used j _).mpr ⟨i, h, hij⟩)
  · exact (a_mem i).2.2 ((mem_used i _).mpr ⟨j, h, hij.symm⟩)

end OMA.P_oeis_a309200_R1_H1

theorem OMA.solution : OMA.R_oeis_a309200_R1.H1 := by
  exact OMA.P_oeis_a309200_R1_H1.a_inj
