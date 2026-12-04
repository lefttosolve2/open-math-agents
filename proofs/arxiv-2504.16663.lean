import OMAStatements.S_arxiv_2504_16663
import Mathlib

open OMA.S_arxiv_2504_16663

private lemma pickSigns {B : Type} [BooleanAlgebra B] {I : Type} [DecidableEq I] (a : I → B) (t : Finset I) (y : B) (hy : y ≠ ⊥) : ∃ e : I → Bool, y ⊓ t.inf (fun i => if e i then a i else (a i)ᶜ) ≠ ⊥ := by
  classical
  induction t using Finset.induction_on generalizing y with
  | empty => exact ⟨fun _ => true, by simpa⟩
  | @insert j t hj ih =>
    have aux (b : Bool) (hb : y ⊓ (if b then a j else (a j)ᶜ) ≠ ⊥) : ∃ e : I → Bool, y ⊓ (insert j t).inf (fun i => if e i then a i else (a i)ᶜ) ≠ ⊥ := by
      obtain ⟨e, he⟩ := ih _ hb
      refine ⟨Function.update e j b, ?_⟩
      rw [Finset.inf_insert, Function.update_self, ← inf_assoc]
      convert he using 2
      apply Finset.inf_congr rfl
      intro i hi
      have hn : i ≠ j := fun hij => hj (hij ▸ hi)
      rw [Function.update_of_ne hn]
    by_cases h : y ⊓ a j = ⊥
    · apply aux false
      have hh : y ⊓ a j ⊔ y ⊓ (a j)ᶜ ≠ ⊥ := by simpa only [← inf_sup_left, sup_compl_eq_top, inf_top_eq] using hy
      simpa [h] using hh
    · exact aux true h

private lemma dichot {B : Type} [BooleanAlgebra B] {n} (a : Fin (n+1) → B) (e : Fin (n+1) → Bool) : ∀ x ∈ BooleanSubalgebra.closure (Set.range a), cell a e ≤ x ∨ cell a e ≤ xᶜ := by
  let c := cell a e
  let S : BooleanSubalgebra B := {
    carrier := {x | c ≤ x ∨ c ≤ xᶜ}
    bot_mem' := Or.inr (by simp)
    compl_mem' := by intro x hx; change c ≤ xᶜ ∨ c ≤ xᶜᶜ; simpa [or_comm] using hx
    supClosed' := by intro x hx y hy; change c ≤ x ⊔ y ∨ c ≤ (x ⊔ y)ᶜ; rcases hx with h|h; exact Or.inl (h.trans le_sup_left); rcases hy with k|k; exact Or.inl (k.trans le_sup_right); exact Or.inr (by simpa using le_inf h k)
    infClosed' := by intro x hx y hy; change c ≤ x ⊓ y ∨ c ≤ (x ⊓ y)ᶜ; rcases hx with h|h <;> rcases hy with k|k; exact Or.inl (le_inf h k); exact Or.inr (k.trans (compl_le_compl inf_le_right)); exact Or.inr (h.trans (compl_le_compl inf_le_left)); exact Or.inr (h.trans (compl_le_compl inf_le_left)) }
  apply BooleanSubalgebra.closure_le.mpr (show Set.range a ⊆ S from ?_)
  rintro _ ⟨i,rfl⟩
  have h := Finset.inf_le (s := Finset.univ) (f := fun j => if e j then a j else (a j)ᶜ) (Finset.mem_univ i)
  cases hi : e i <;> simp [hi] at h
  · exact Or.inr h
  · exact Or.inl h

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_16663.main := by
  classical
  intro B _ n a x
  constructor
  · intro hx
    let s := Finset.univ.filter (fun e => cell a e ≤ x)
    refine ⟨s, le_antisymm ?_ (Finset.sup_le fun i hi => (Finset.mem_filter.mp hi).2)⟩
    by_contra h
    have hn : x ⊓ (s.sup (cell a))ᶜ ≠ ⊥ := by
      intro hh
      apply h
      exact (isCompl_compl.symm.inf_left_eq_bot_iff).mp hh
    obtain ⟨e, he⟩ := pickSigns a Finset.univ _ hn
    change (x ⊓ (s.sup (cell a))ᶜ) ⊓ cell a e ≠ ⊥ at he
    rcases dichot a e x hx with k|k
    · have l : cell a e ≤ s.sup (cell a) := Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _,k⟩)
      exact he (le_bot_iff.mp (calc _ ≤ (s.sup (cell a))ᶜ ⊓ s.sup (cell a) := inf_le_inf inf_le_right l
                                    _ = ⊥ := compl_inf_self _))
    · exact he (le_bot_iff.mp (calc _ ≤ x ⊓ xᶜ := inf_le_inf inf_le_left k
                                    _ = ⊥ := inf_compl_eq_bot))
  · rintro ⟨s,rfl⟩
    let S := BooleanSubalgebra.closure (Set.range a)
    induction s using Finset.induction_on with
    | empty => simp [S]
    | @insert e s he ih =>
      simp only [Finset.sup_insert]
      exact S.sup_mem (by
        unfold cell
        let t : Finset (Fin (n + 1)) := Finset.univ
        change t.inf (fun i => if e i then a i else (a i)ᶜ) ∈ S
        induction t using Finset.induction_on with
        | empty => simpa using S.top_mem
        | @insert i t hi ht =>
          rw [Finset.inf_insert]
          apply S.inf_mem _ ht
          have h : a i ∈ S := BooleanSubalgebra.subset_closure ⟨i,rfl⟩
          cases e i <;> simp [h, S.compl_mem h]) ih
