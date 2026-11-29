import OMAStatements.S_mo_264734
import Mathlib

/-!
Each inequality holds row by row: a constant row contributes equality, and a non-constant row is a
finite check on the bits involved.
-/

open OMA.S_mo_264734 in
theorem OMA.solution : type_of% @OMA.S_mo_264734.main := by
  intro n d X
  refine ⟨fun a => ?_, fun a b c => ?_, fun a b u v => ?_⟩
  · have e : constantRows X + ∑ j, distance X a j =
        ∑ i, ((if ∀ j k, X i j = X i k then 1 else 0) +
          ∑ j, (if X i a = X i j then 0 else 1)) := by
      unfold constantRows distance
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    have row : ∀ i, 1 ≤ (if ∀ j k, X i j = X i k then 1 else 0) +
        ∑ j, (if X i a = X i j then 0 else 1) := by
      intro i
      by_cases hc : ∀ j k, X i j = X i k
      · rw [if_pos hc]
        omega
      · rw [if_neg hc]
        push Not at hc
        obtain ⟨j, k, hjk⟩ := hc
        have key : 1 ≤ ∑ j, (if X i a = X i j then 0 else 1) := by
          by_cases h1 : X i a = X i j
          · have h2 : X i a ≠ X i k := fun h => hjk (h1.symm.trans h)
            calc 1 = (if X i a = X i k then 0 else 1) := by rw [if_neg h2]
              _ ≤ ∑ j, (if X i a = X i j then 0 else 1) :=
                Finset.single_le_sum (f := fun j => if X i a = X i j then 0 else 1)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
          · calc 1 = (if X i a = X i j then 0 else 1) := by rw [if_neg h1]
              _ ≤ ∑ j, (if X i a = X i j then 0 else 1) :=
                Finset.single_le_sum (f := fun j => if X i a = X i j then 0 else 1)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        omega
    rw [e]
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => row i
  · have e : 2 * constantRows X + distance X a b + distance X b c + distance X c a =
        ∑ i, (2 * (if ∀ j k, X i j = X i k then 1 else 0) + (if X i a = X i b then 0 else 1) +
          (if X i b = X i c then 0 else 1) + (if X i c = X i a then 0 else 1)) := by
      unfold constantRows distance
      rw [Finset.mul_sum]
      simp only [Finset.sum_add_distrib]
    have row : ∀ i, 2 * (if ∀ j k, X i j = X i k then 1 else 0) +
        (if X i a = X i b then 0 else 1) + (if X i b = X i c then 0 else 1) +
        (if X i c = X i a then 0 else 1) ≤ 2 := by
      intro i
      by_cases hc : ∀ j k, X i j = X i k
      · rw [if_pos hc, if_pos (hc a b), if_pos (hc b c), if_pos (hc c a)]
      · rw [if_neg hc]
        generalize X i a = p
        generalize X i b = q
        generalize X i c = r
        cases p <;> cases q <;> cases r <;> decide
    rw [e]
    calc _ ≤ ∑ _i : Fin n, 2 := Finset.sum_le_sum fun i _ => row i
      _ = 2 * n := by simp [mul_comm]
  · have e : 2 * constantRows X + distance X a b + distance X u v + columnSum X u + columnSum X v =
        ∑ i, (2 * (if ∀ j k, X i j = X i k then 1 else 0) + (if X i a = X i b then 0 else 1) +
          (if X i u = X i v then 0 else 1) + (X i u).toNat + (X i v).toNat) := by
      unfold constantRows distance columnSum
      rw [Finset.mul_sum]
      simp only [Finset.sum_add_distrib]
    have e' : 2 * n + columnSum X a + columnSum X b =
        ∑ i : Fin n, (2 + (X i a).toNat + (X i b).toNat) := by
      unfold columnSum
      simp only [Finset.sum_add_distrib]
      simp [mul_comm]
    have row : ∀ i, 2 * (if ∀ j k, X i j = X i k then 1 else 0) +
        (if X i a = X i b then 0 else 1) + (if X i u = X i v then 0 else 1) +
        (X i u).toNat + (X i v).toNat ≤ 2 + (X i a).toNat + (X i b).toNat := by
      intro i
      by_cases hc : ∀ j k, X i j = X i k
      · rw [if_pos hc, if_pos (hc a b), if_pos (hc u v), hc u a, hc v b]
      · rw [if_neg hc]
        generalize X i a = p
        generalize X i b = q
        generalize X i u = r
        generalize X i v = s
        cases p <;> cases q <;> cases r <;> cases s <;> decide
    rw [e, e']
    exact Finset.sum_le_sum fun i _ => row i
