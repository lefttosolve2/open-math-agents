import OMAStatements.S_mo_509066
import Mathlib.Data.Nat.Choose.Sum

open OMA.S_mo_509066 Finset

private theorem liftTwice {n} (r : Fin n) {F : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)}
    (hF : Function.Involutive F) (M) : Function.Involutive (liftMark r F M) := by
  intro t
  by_cases h : M ⊆ outside r t ∧ M ⊆ outside r (F t)
  · simp [liftMark,h.1,h.2,hF t]
  · simp [liftMark,h]

private theorem markSum {n} (r : Fin n) (w : Equiv.Perm (Fin n) → ℤ) (t) :
    (∑ M : Finset (Fin n), marked r w M t) = if outside r t = ∅ then w t else 0 := by
  classical
  unfold marked
  rw [← Finset.sum_filter]
  have he : univ.filter (fun M : Finset (Fin n) => M ⊆ outside r t) = (outside r t).powerset := by
    ext M
    simp
  rw [he,← Finset.sum_mul, Finset.sum_powerset_neg_one_pow_card]
  split <;> simp

private theorem cancel {α : Type} [Fintype α] [DecidableEq α] (f : α → α)
    (v : α → ℤ) (hf : Function.Involutive f)
    (hs : ∀ x, f x ≠ x → v (f x) = -v x) :
    (∑ x, v x) = ∑ x, if f x = x then v x else 0 := by
  let a (x : α) := if f x = x then 0 else v x
  have hzero : ∑ x, a x = 0 := by
    apply Finset.sum_ninvolution f
    · intro x
      by_cases h : f x = x
      · simp [a,h]
      · simp [a,h, hf x, Ne.symm h,hs x h]
    · intro x hx h
      exact hx (by simp [a,h])
    · simp
    · exact hf
  calc
    _ = ∑ x, ((if f x = x then v x else 0) + a x) := by
      apply sum_congr rfl
      intro x _
      by_cases h : f x = x <;> simp [a,h]
    _ = _ := by rw [sum_add_distrib,hzero,add_zero]

theorem OMA.solution : type_of% @OMA.S_mo_509066.main := by
  intro n r F w hF hw
  refine ⟨liftTwice r hF, ?_⟩
  simp_rw [← markSum r w]
  rw [sum_comm]
  apply sum_congr rfl
  intro M _
  apply cancel _ _ (liftTwice r hF M)
  intro t h
  by_cases hm : M ⊆ outside r t ∧ M ⊆ outside r (F t)
  · have hne : F t ≠ t := by simpa [liftMark,hm] using h
    simp [liftMark,hm,marked,hm.1,hm.2,hw t hne]
  · exact False.elim (h (by simp [liftMark,hm]))
