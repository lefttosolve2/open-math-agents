import OMAStatements.S_mo_453958
import Mathlib

open OMA.S_mo_453958 Polynomial

lemma iter_bound {α : Type} [Fintype α] (g : α → α) (P : α → Prop) (x : α) :
    (∃ t, P (g^[t] x)) ↔ ∃ t < Fintype.card α, P (g^[t] x) := by
  classical
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    let t := Nat.find h
    have ht : P (g^[t] x) := Nat.find_spec h
    have hmin : ∀ s < t, ¬ P (g^[s] x) := fun s hs => Nat.find_min h hs
    have hge : Fintype.card α ≤ t := by
      by_contra hlt; push Not at hlt; exact hcon t hlt ht
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Fintype.card α + 1) => g^[i.val] x) (by simp)
    have key : ∀ i j : Fin (Fintype.card α + 1), i.val < j.val →
        g^[i.val] x = g^[j.val] x → False := by
      intro i j hlt he
      have hj : j.val ≤ t := by have := j.isLt; omega
      have e1 : g^[t] x = g^[t - j.val] (g^[j.val] x) := by
        rw [← Function.iterate_add_apply]; congr 1; omega
      have e2 : g^[t - j.val] (g^[i.val] x) = g^[t - j.val + i.val] x := by
        rw [← Function.iterate_add_apply]
      rw [← he, e2] at e1
      exact hmin (t - j.val + i.val) (by omega) (e1 ▸ ht)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h1 | h1
    · exact key i j h1 heq
    · exact key j i h1 heq.symm
  · rintro ⟨t, _, ht⟩; exact ⟨t, ht⟩

lemma succ_pred {K : Type} [Field K] (f : Polynomial K) (a : K) (ha : f.eval a = 0) :
    succeeds f (a - 1) := by
  by_cases h : f.eval (a - 1) = 0
  · exact ⟨0, by simpa using h⟩
  · refine ⟨1, ?_⟩
    simp only [Function.iterate_one, step, sub_add_cancel, ha, zero_sub]
    rw [div_neg, div_self h]
    simpa using ha

theorem OMA.solution : type_of% @OMA.S_mo_453958.main := by
  intro K _ _
  refine ⟨fun f x => iter_bound (step f) (fun y => f.eval y = 0) x, fun f a ha => ⟨⟨0, by simpa using ha⟩, succ_pred f a ha⟩, ?_⟩
  intro N a
  classical
  set q := Fintype.card K with hq
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hpos : (q - 1) * (N + 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  refine ⟨(X - C a) ^ ((q - 1) * (N + 1)), ?_, ?_, ?_⟩
  · rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    have h1 : 1 ≤ q - 1 := by omega
    calc N < 1 * (N + 1) := by omega
      _ ≤ (q - 1) * (N + 1) := Nat.mul_le_mul_right _ h1
  · simp [zero_pow hpos]
  · have hval : ∀ y : K, y ≠ a → ((X - C a) ^ ((q - 1) * (N + 1))).eval y = 1 := by
      intro y hy
      rw [eval_pow, eval_sub, eval_X, eval_C, pow_mul, hq,
        FiniteField.pow_card_sub_one_eq_one _ (sub_ne_zero.2 hy), one_pow]
    intro x
    constructor
    · intro hs
      by_contra hx
      push Not at hx
      have hfix : step ((X - C a) ^ ((q - 1) * (N + 1))) x = x := by
        unfold step
        rw [hval x hx.1, hval (x + 1) (by intro h; apply hx.2; rw [← h]; ring)]
        simp
      obtain ⟨t, ht⟩ := hs
      rw [Function.iterate_fixed hfix, hval x hx.1] at ht
      exact one_ne_zero ht
    · rintro (rfl | rfl)
      · exact ⟨0, by simp [zero_pow hpos]⟩
      · exact succ_pred _ _ (by simp [zero_pow hpos])
