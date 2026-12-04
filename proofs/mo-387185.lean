import OMAStatements.S_mo_387185
import Mathlib

open BigOperators
open OMA.S_mo_387185

theorem OMA.mv (m : ℕ) (v : Fin (m+1) → ℤ) (i : Fin m) :
    (A m).mulVec v i = -2 * v i.castSucc + v i.succ := by
  simp only [Matrix.mulVec, dotProduct, A]
  rw [Finset.sum_eq_add i.castSucc i.succ (Fin.castSucc_lt_succ (i := i)).ne]
  · simp [(Fin.castSucc_lt_succ (i := i)).ne']
  · intro j _ h
    simp [h.1, h.2]
  · simp
  · simp

theorem OMA.row (m : ℕ) (i : Fin m) :
    (Finset.univ.filter (fun j : Fin (m+1) => A m i j ≠ 0)).card ≤ 2 := by
  calc _ ≤ ({i.castSucc, i.succ} : Finset (Fin (m+1))).card := by
        apply Finset.card_le_card
        intro j hj
        have hj' : A m i j ≠ 0 := by simpa using hj
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra h
        simp only [not_or] at h
        simp only [A] at hj'
        rw [if_neg h.1, if_neg h.2] at hj'
        exact hj' rfl
    _ ≤ 2 := Finset.card_le_two

theorem OMA.col (m : ℕ) (j : Fin (m+1)) :
    (Finset.univ.filter (fun i : Fin m => A m i j ≠ 0)).card ≤ 2 := by
  calc _ ≤ ({j.val, j.val - 1} : Finset ℕ).card := by
        apply Finset.card_le_card_of_injOn (fun i => i.val)
        · intro i hi
          have hi' : A m i j ≠ 0 := by simpa using hi
          simp only [A] at hi'
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
          by_cases h1 : j = i.castSucc
          · left; simp [h1]
          · by_cases h2 : j = i.succ
            · right; simp [h2]
            · rw [if_neg h1, if_neg h2] at hi'; exact absurd rfl hi'
        · intro a _ b _ h
          exact Fin.ext h
    _ ≤ 2 := Finset.card_le_two

theorem OMA.ker (m : ℕ) (v : Fin (m+1) → ℤ) (h : (A m).mulVec v = 0) :
    ∀ k (hk : k < m+1), v ⟨k, hk⟩ = v 0 * 2^k := by
  intro k
  induction k with
  | zero => intro hk; simp
  | succ k ih =>
    intro hk
    have h1 := congrFun h ⟨k, by omega⟩
    rw [OMA.mv] at h1
    have e1 : (⟨k, by omega⟩ : Fin m).castSucc = ⟨k, by omega⟩ := rfl
    have e2 : (⟨k, by omega⟩ : Fin m).succ = ⟨k+1, hk⟩ := rfl
    rw [e1, e2, ih (by omega)] at h1
    simp at h1
    rw [pow_succ]
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_387185.main := by
  intro m
  refine ⟨OMA.row m, OMA.col m, ?_, ?_, ?_⟩
  · intro v h
    refine ⟨v 0, ?_⟩
    funext i
    rw [OMA.ker m v h i.val i.isLt]
    simp [g]
  · intro v h hv
    have hv0 : v 0 ≠ 0 := by
      intro h0
      apply hv
      funext i
      rw [OMA.ker m v h i.val i.isLt, h0]
      simp
    have hl := OMA.ker m v h m (by omega)
    have hsq : (1:ℤ) ≤ (v 0)^2 := by
      have := pow_pos (abs_pos.mpr hv0) 2
      rw [sq_abs] at this
      omega
    calc (4:ℤ)^m ≤ (v 0)^2 * 4^m := by
          have : (0:ℤ) ≤ 4^m := by positivity
          nlinarith
      _ = (v ⟨m, by omega⟩)^2 := by
          rw [hl, mul_pow, ← pow_mul, mul_comm m 2, pow_mul]; norm_num
      _ ≤ ∑ i : Fin (m+1), (v i)^2 :=
          Finset.single_le_sum (f := fun i => (v i)^2) (fun i _ => sq_nonneg _) (Finset.mem_univ _)
  · funext i
    rw [OMA.mv]
    simp [g, pow_succ]
    ring
