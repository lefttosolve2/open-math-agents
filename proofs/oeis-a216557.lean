import OMAStatements.S_oeis_a216557
import Mathlib

namespace DecimalReturn
open OMA.S_oeis_a216557

private def adjacent (d e : Digit) : Prop := e = 0 → d = 1

private theorem bump_chain : ∀ d : Digit, (bump d).IsChain adjacent := by unfold adjacent; decide

private theorem bump_head :
    ∀ d e : Digit, e ∈ (bump d).head? → e ≠ 0 := by decide

private theorem singleton_bump :
    ∀ d : Digit, d ≠ 0 → ∃ c : Digit, bump c = [d] := by decide

private theorem step_cons (d : Digit) (w : Word) : step (d :: w) = bump d ++ step w := rfl

private theorem step_head (w : Word) : ∀ e ∈ (step w).head?, e ≠ 0 := by
  cases w with
  | nil => simp [step]
  | cons d w =>
    rw [step_cons]
    intro e he
    have hn : bump d ≠ [] := by unfold bump; split <;> simp
    exact bump_head d e (by simpa [List.head?_append, hn] using he)

private theorem step_chain (w : Word) : (step w).IsChain adjacent := by
  induction w with
  | nil => simp [step]
  | cons d w ih =>
    rw [step_cons]
    exact (bump_chain d).append ih fun _ _ e he h0 => False.elim (step_head w e he h0)

private theorem parse :
    ∀ w : Word, w.IsChain adjacent → (∀ e ∈ w.head?, e ≠ 0) →
      ∃ v : Word, step v = w
  | [], _, _ => ⟨[], rfl⟩
  | [d], _, hh => by
    obtain ⟨c, hc⟩ := singleton_bump d (hh d (by simp))
    exact ⟨[c], by rw [step_cons, hc]; rfl⟩
  | d :: e :: w, h, hh => by
    by_cases he : e = 0
    · subst e
      have hd : d = 1 := h.rel rfl
      subst d
      have hw : ∀ x ∈ w.head?, x ≠ 0 := by
        intro x hx h0
        have hc := h.tail.rel_head? hx
        exact (by decide : (0 : Digit) ≠ 1) (hc h0)
      obtain ⟨v,hv⟩ := parse w h.tail.tail hw
      exact ⟨9 :: v, by rw [step_cons, hv]; rfl⟩
    · obtain ⟨v,hv⟩ := parse (e :: w) h.tail (by simpa using he)
      obtain ⟨c,hc⟩ := singleton_bump d (hh d (by simp))
      exact ⟨c :: v, by rw [step_cons, hc, hv]; rfl⟩
termination_by w => w.length
decreasing_by all_goals simp_wf <;> omega

private theorem preimage_of_chain (n : Word) (hn : canonical n) (hc : n.IsChain adjacent) :
    ∃ l r : Digit, ∃ v : Word, canonical v ∧ step v = normalize (l :: (n ++ [r])) := by
  rcases hn with rfl | ⟨d, w, hd, rfl⟩
  · exact ⟨1, 2, [9, 1], Or.inr ⟨9, [1], by decide, rfl⟩, by decide⟩
  have hcw : ((d :: w) ++ [2]).IsChain adjacent :=
    hc.append (by simp) (by simp [adjacent])
  have hhead : ∀ x ∈ ((d :: w) ++ [2]).head?, x ≠ 0 := by simpa using hd
  obtain ⟨v,hv⟩ := parse ((d :: w) ++ [2]) hcw hhead
  refine ⟨2, 2, 1 :: v, Or.inr ⟨1, v, by decide, rfl⟩, ?_⟩
  rw [step_cons, hv]
  change [2] ++ ((d :: w) ++ [2]) = normalize (2 :: ((d :: w) ++ [2]))
  rfl

end DecimalReturn

theorem OMA.solution : type_of% @OMA.S_oeis_a216557.main := by
  intro n hn h
  have hempty : {k : ℕ | 0 < k ∧ n.IsInfix (OMA.S_oeis_a216557.step^[k] n)} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro k hk
    have hk' : 0 < k ∧ n.IsInfix (OMA.S_oeis_a216557.step^[k] n) := hk
    cases k with
    | zero => omega
    | succ j =>
      rw [Function.iterate_succ_apply'] at hk'
      obtain ⟨pre, post, heq⟩ := hk'.2
      have hall := DecimalReturn.step_chain (OMA.S_oeis_a216557.step^[j] n)
      rw [← heq] at hall
      have hc := hall.left_of_append.right_of_append
      obtain ⟨l,r,v,hv,he⟩ := DecimalReturn.preimage_of_chain n hn hc
      exact h l r ⟨v,hv,he⟩
  unfold OMA.S_oeis_a216557.returnTime
  rw [hempty]
  exact Nat.sInf_empty