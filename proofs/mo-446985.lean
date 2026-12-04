import OMAStatements.S_mo_446985
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_446985.main := by

  have none_stays : ∀ (ord c : List ℕ) (t k : ℕ), OMA.S_mo_446985.run ord c t = none →
      OMA.S_mo_446985.run ord c (t + k) = none := by
    intro ord c t k h
    induction k with
    | zero => exact h
    | succ k ih =>
      show (OMA.S_mo_446985.run ord c (t + k)).bind (OMA.S_mo_446985.next ord) = none
      rw [ih]
      rfl
  have per : ∀ (ord c : List ℕ) (q : ℕ), OMA.S_mo_446985.run ord c q = some c →
      ∀ t, OMA.S_mo_446985.run ord c (t + q) = OMA.S_mo_446985.run ord c t := by
    intro ord c q h t
    induction t with
    | zero =>
      rw [Nat.zero_add]
      exact h
    | succ t ih =>
      have e : t + 1 + q = (t + q) + 1 := by omega
      rw [e]
      show (OMA.S_mo_446985.run ord c (t + q)).bind (OMA.S_mo_446985.next ord) =
        (OMA.S_mo_446985.run ord c t).bind (OMA.S_mo_446985.next ord)
      rw [ih]
  have key : ∀ (ord c : List ℕ) (q : ℕ), 0 < q → OMA.S_mo_446985.run ord c q = some c →
      OMA.S_mo_446985.IsPMM ord c := by
    intro ord c q hq h t
    have hn : ∀ n, OMA.S_mo_446985.run ord c (n * q) = some c := by
      intro n
      induction n with
      | zero =>
        rw [Nat.zero_mul]
        rfl
      | succ n ih =>
        rw [Nat.succ_mul, per ord c q h]
        exact ih
    by_contra hne
    have hnone : OMA.S_mo_446985.run ord c t = none := by
      cases hrun : OMA.S_mo_446985.run ord c t with
      | none => rfl
      | some v =>
        rw [hrun] at hne
        exact absurd rfl hne
    have h2 := none_stays ord c t (t * q - t) hnone
    have e : t + (t * q - t) = t * q := by
      have : t ≤ t * q := Nat.le_mul_of_pos_right t hq
      omega
    rw [e, hn t] at h2
    cases h2
  intro M hM
  simp only [Finset.mem_insert, Finset.mem_singleton] at hM
  rcases hM with rfl | rfl | rfl | rfl
  · exact ⟨[2, 1], [2, 0], by decide +kernel, rfl,
      key _ _ 2 (by norm_num) (by decide +kernel)⟩
  · exact ⟨[3, 1, 2, 4], [2, 0, 2, 1], by decide +kernel, rfl,
      key _ _ 6 (by norm_num) (by decide +kernel)⟩
  · exact ⟨[4, 5, 6, 1, 2, 3], [0, 2, 6, 1, 1, 0], by decide +kernel, rfl,
      key _ _ 14 (by norm_num) (by decide +kernel)⟩
  · exact ⟨[1, 2, 5, 6, 3, 7, 8, 4], [0, 0, 0, 2, 0, 3, 8, 4], by decide +kernel, rfl,
      key _ _ 22 (by norm_num) (by decide +kernel)⟩
