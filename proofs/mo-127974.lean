import OMAStatements.S_mo_127974
import Mathlib

open OMA.S_mo_127974

theorem OMA.solution : type_of% @OMA.S_mo_127974.main := by
  intro R _ n
  constructor
  · intro x xs i j
    change (step n x * product n xs) i j = _
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    by_cases h : t.val < i.val <;> simp [step,h] <;> ring
  · have scale (k : ℕ) : ∀ (f g : ℕ → R) (a : R) (r : ℕ),
        (∀ t, r ≤ t → t ≤ r+k → f t = a*g t) → diff k f r = a*diff k g r := by
      induction k with
      | zero => intro f g a r h; exact h r le_rfl (by omega)
      | succ k ih =>
        intro f g a r h
        apply ih
        intro t ht hu
        rw [h (t+1) (by omega) (by omega), h t ht (by omega), mul_sub]
    have row (B : Matrix (Fin n) (Fin n) R) (j : Fin n) (x : R) (s : ℕ) (hs : s+1<n) :
        entry (step n x * B) j (s+1) - entry (step n x * B) j s =
          (x-1)*entry B j s := by
      have hs' : s<n := by omega
      simp only [entry, hs, hs', dif_pos, Matrix.mul_apply, step, ← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_single (⟨s,hs'⟩ : Fin n)]
      · simp; ring
      · intro t _ hn
        have hne : t.val ≠ s := fun he => hn (Fin.ext he)
        by_cases h : t.val<s
        · simp [h, show t.val<s+1 by omega]
        · simp [h, show ¬ t.val<s+1 by omega]
      · simp
    intro xs
    induction xs with
    | nil =>
      intro j r hr
      have hh : r<n := by simpa using hr
      simp [product, diff, entry, hh, Matrix.one_apply, Fin.ext_iff]
    | cons x xs ih =>
      intro j r hr
      simp only [List.length_cons, diff] at *
      change diff xs.length (fun u => entry (step n x * product n xs) j (u+1) -
        entry (step n x * product n xs) j u) r = _
      rw [scale xs.length _ (entry (product n xs) j) (x-1) r
        (fun t ht hu => row _ _ _ _ (by omega)), ih j r (by omega)]
      simp [mul_assoc]
