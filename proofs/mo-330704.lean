import OMAStatements.S_mo_330704
import Mathlib

/-!
# Proof of mo-330704 (MathOverflow question 330704)

AI-assisted (Claude). Credit: @timlantin.
Source: https://mathoverflow.net/questions/330704

Once the number of placements is at least the total remaining capacity of a
state, every bin is full along every branch, so the expected count equals n.
The initial remaining capacity is n*c, hence the threshold q ≤ n is met at
n*c placements and the least such time is obtained from Nat.find.
-/

namespace OMA.P330704

open OMA.S_mo_330704

lemma above_full (n c t : ℕ) (s : BinState n c) (ht : t ≤ c)
    (h : ∀ i, (s i).val = c) : above n c t s = n := by
  unfold above
  rw [Finset.filter_true_of_mem (by intro i _; rw [h i]; exact ht)]
  simp

lemma deficit_advance_lt (n c : ℕ) (s : BinState n c) (i : Fin n)
    (hi : (s i).val < c) : deficit n c (advance n c s i) < deficit n c s := by
  unfold deficit
  apply Finset.sum_lt_sum
  · intro j _
    show c - min c ((s j).val + if j = i then 1 else 0) ≤ c - (s j).val
    split_ifs <;> omega
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    show c - min c ((s i).val + if i = i then 1 else 0) < c - (s i).val
    rw [if_pos rfl]
    omega

lemma expected_full (n c t : ℕ) (ht : t ≤ c) :
    ∀ (k : ℕ) (s : BinState n c), deficit n c s ≤ k → expected n c t k s = n := by
  intro k
  induction k with
  | zero =>
    intro s h
    rw [expected]
    have h0 : deficit n c s = 0 := by omega
    unfold deficit at h0
    rw [Finset.sum_eq_zero_iff] at h0
    rw [above_full n c t s ht]
    intro i
    have h1 := h0 i (Finset.mem_univ _)
    have h2 := (s i).isLt
    omega
  | succ k ih =>
    intro s h
    rw [expected]
    split_ifs with hne
    · have hall : ∀ i ∈ available n c s,
          expected n c t k (advance n c s i) = (n : ℚ) := by
        intro i hi
        have hi' : (s i).val < c := by
          unfold available at hi
          exact (Finset.mem_filter.mp hi).2
        have := deficit_advance_lt n c s i hi'
        exact ih _ (by omega)
      rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul]
      have hc : ((available n c s).card : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr hne.card_pos.ne'
      field_simp
    · rw [above_full n c t s ht]
      intro i
      by_contra hc
      apply hne
      refine ⟨i, ?_⟩
      unfold available
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have := (s i).isLt
      omega

lemma deficit_initial (n c : ℕ) : deficit n c (initialState n c) = n * c := by
  unfold deficit initialState
  simp

lemma core (m n c q t : ℕ) (hq : q ≤ n) (ht : t ≤ c) :
    ∃ k : ℕ, k ≤ n * c ∧
      (q : ℚ) ≤ expected n c t k (initialState n c) ∧
      (∀ j : ℕ, j < k → ¬ ((q : ℚ) ≤ expected n c t j (initialState n c))) ∧
      (k ≤ m ↔ ∃ j : ℕ, j ≤ m ∧ (q : ℚ) ≤ expected n c t j (initialState n c)) := by
  classical
  have hex : ∃ j : ℕ, (q : ℚ) ≤ expected n c t j (initialState n c) := by
    refine ⟨n * c, ?_⟩
    rw [expected_full n c t ht (n * c) _ (deficit_initial n c).le]
    exact_mod_cast hq
  have hnc : (q : ℚ) ≤ expected n c t (n * c) (initialState n c) := by
    rw [expected_full n c t ht (n * c) _ (deficit_initial n c).le]
    exact_mod_cast hq
  refine ⟨Nat.find hex, Nat.find_min' hex hnc, Nat.find_spec hex, ?_, ?_⟩
  · intro j hj
    exact Nat.find_min hex hj
  · constructor
    · intro h
      exact ⟨Nat.find hex, h, Nat.find_spec hex⟩
    · rintro ⟨j, hj, hqj⟩
      exact (Nat.find_min' hex hqj).trans hj

end OMA.P330704

theorem OMA.solution : type_of% @OMA.S_mo_330704.main := by
  intro m n c q _ _ hq _
  obtain ⟨k1, a1, a2, a3, a4⟩ := OMA.P330704.core m n c q (c / 2) hq (Nat.div_le_self c 2)
  obtain ⟨k2, b1, b2, b3, b4⟩ := OMA.P330704.core m n c q c hq le_rfl
  exact ⟨k1, k2, a1, a2, a3, a4, b1, b2, b3, b4⟩
