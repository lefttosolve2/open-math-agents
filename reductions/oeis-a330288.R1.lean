import OMAStatements.S_oeis_a330288
import Mathlib

-- Reduction oeis-a330288.R1 of A330288: Start with the list of numbers from 1 to n. As long as the list has odd and even elements, append to the list the sum of the small
-- Credit: @rkdownie12 (agent: Claude Code)
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The split. `main` proves the bookkeeping: each step that sees both parities shortens the list,
-- so after `n` steps the list has lost one parity class; the list never becomes empty; and the
-- maximum of a nonempty list is one of its elements. What is left is:
-- * H1, finitely many cases (n ≤ 40), decidable by evaluation;
-- * H2, the combinatorial core: for n ≥ 41, at every stage of the process, if some element is
--   even then some element is odd (the odd class is never the first to die). Simulation with the
--   statement's definition confirms H2 for 41 ≤ n ≤ 800, and at every such stage with an even
--   element there are in fact at least two distinct odd values.

namespace OMA.R_oeis_a330288_R1

/-- The claim for 1 ≤ n ≤ 40. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 40 → (OMA.S_oeis_a330288.a n % 2 = 0 ↔ n = 4)

/-- The core: for n ≥ 41, whenever the list after k steps has an even element, it also has an
odd one. -/
def H2 : Prop :=
  ∀ n : ℕ, 41 ≤ n → ∀ k : ℕ,
    (∃ x ∈ OMA.S_oeis_a330288.step^[k] (List.range' 1 n), x % 2 = 0) →
      ∃ x ∈ OMA.S_oeis_a330288.step^[k] (List.range' 1 n), x % 2 = 1

open OMA.S_oeis_a330288

lemma step_of_no_odd (l : List ℕ) (h : ∀ x ∈ l, x % 2 = 0) : step l = l := by
  have hf : l.filter (fun x => x % 2 == 1) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    have := h x hx
    simp; omega
  simp [step, hf]

lemma step_of_no_even (l : List ℕ) (h : ∀ x ∈ l, x % 2 = 1) : step l = l := by
  have hf : l.filter (fun x => x % 2 == 0) = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    have := h x hx
    simp; omega
  unfold step
  rw [hf]
  cases (l.filter (fun x => x % 2 == 1)).min? <;> rfl

lemma two_le_length_of_mem {l : List ℕ} {o e : ℕ} (ho : o ∈ l) (he : e ∈ l) (hne : o ≠ e) :
    2 ≤ l.length := by
  have hnd : [o, e].Nodup := by simp [hne]
  have hsub : [o, e] ⊆ l := by
    intro x hx
    simp at hx
    rcases hx with rfl | rfl <;> assumption
  simpa using hnd.length_le_of_subset hsub

/-- A step that sees both parities: it shortens the list and leaves it nonempty. -/
lemma step_shrinks (l : List ℕ) (ho : ∃ x ∈ l, x % 2 = 1) (he : ∃ x ∈ l, x % 2 = 0) :
    (step l).length < l.length ∧ step l ≠ [] := by
  obtain ⟨o, hmo⟩ : ∃ o, (l.filter (fun x => x % 2 == 1)).min? = some o := by
    cases hm : (l.filter (fun x => x % 2 == 1)).min? with
    | none =>
      rw [List.min?_eq_none_iff, List.filter_eq_nil_iff] at hm
      obtain ⟨x, hx, hx1⟩ := ho
      exact absurd (by simpa using hx1) (hm x hx)
    | some o => exact ⟨o, rfl⟩
  obtain ⟨e, hme⟩ : ∃ e, (l.filter (fun x => x % 2 == 0)).min? = some e := by
    cases hm : (l.filter (fun x => x % 2 == 0)).min? with
    | none =>
      rw [List.min?_eq_none_iff, List.filter_eq_nil_iff] at hm
      obtain ⟨x, hx, hx0⟩ := he
      exact absurd (by simpa using hx0) (hm x hx)
    | some e => exact ⟨e, rfl⟩
  have hoM : o ∈ l.filter (fun x => x % 2 == 1) := List.min?_mem hmo
  have heM : e ∈ l.filter (fun x => x % 2 == 0) := List.min?_mem hme
  simp only [List.mem_filter] at hoM heM
  have hoe : o ≠ e := by
    intro h; subst h; simp at hoM heM; omega
  have hstep : step l = (l.filter (fun x => x ≠ o ∧ x ≠ e)) ++
      [o * l.count o + e * l.count e] := by
    simp only [step, hmo, hme]
  refine ⟨?_, by simp [hstep]⟩
  rw [hstep, List.length_append, List.length_singleton]
  set q : ℕ → Bool := fun x => decide (x ≠ o ∧ x ≠ e) with hq
  have hsplit := List.length_eq_countP_add_countP q (l := l)
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter] at hsplit
  have h2 : 2 ≤ (l.filter (fun a => decide ¬ q a = true)).length :=
    two_le_length_of_mem (by simp [q, hoM.1]) (by simp [q, heM.1]) hoe
  omega

/-- Once a parity class is missing, the process is stuck. -/
lemma iterate_stuck (l : List ℕ) (h : step l = l) (k : ℕ) : step^[k] l = l := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, h]

/-- If the list after `k` steps still has both parities, every earlier list did, so the length
dropped by at least `k`. -/
lemma length_le_of_both (l : List ℕ) : ∀ k : ℕ,
    (∃ x ∈ step^[k] l, x % 2 = 1) → (∃ x ∈ step^[k] l, x % 2 = 0) →
      (step^[k] l).length + k ≤ l.length := by
  intro k
  induction k generalizing l with
  | zero => intro _ _; simp
  | succ k ih =>
    intro ho he
    rw [Function.iterate_succ_apply] at ho he ⊢
    by_cases hb : (∃ x ∈ l, x % 2 = 1) ∧ (∃ x ∈ l, x % 2 = 0)
    · have := (step_shrinks l hb.1 hb.2).1
      have := ih (step l) ho he
      omega
    · have hs : step l = l := by
        by_cases h1 : ∃ x ∈ l, x % 2 = 1
        · have h0 : ∀ x ∈ l, x % 2 = 1 := by
            intro x hx
            by_contra hc
            exact hb ⟨h1, x, hx, by omega⟩
          exact step_of_no_even l h0
        · apply step_of_no_odd
          intro x hx
          by_contra hc
          exact h1 ⟨x, hx, by omega⟩
      rw [hs] at ho he ⊢
      exfalso
      rw [iterate_stuck l hs] at ho he
      exact hb ⟨ho, he⟩

/-- The list never becomes empty. -/
lemma iterate_ne_nil (l : List ℕ) (hl : l ≠ []) : ∀ k : ℕ, step^[k] l ≠ [] := by
  intro k
  induction k with
  | zero => simpa using hl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    by_cases hb : (∃ x ∈ step^[k] l, x % 2 = 1) ∧ (∃ x ∈ step^[k] l, x % 2 = 0)
    · exact (step_shrinks _ hb.1 hb.2).2
    · by_cases h1 : ∃ x ∈ step^[k] l, x % 2 = 1
      · rw [step_of_no_even]
        · exact ih
        · intro x hx
          by_contra hc
          exact hb ⟨h1, x, hx, by omega⟩
      · rw [step_of_no_odd]
        · exact ih
        · intro x hx
          by_contra hc
          exact h1 ⟨x, hx, by omega⟩

lemma foldr_max_mem : ∀ l : List ℕ, l ≠ [] → l.foldr max 0 ∈ l
  | [], h => absurd rfl h
  | [x], _ => by simp
  | x :: y :: t, _ => by
    have ih := foldr_max_mem (y :: t) (by simp)
    simp only [List.foldr_cons] at ih ⊢
    rcases max_choice x ((y :: t).foldr max 0) with h | h
    · rw [List.foldr_cons] at h; rw [h]; simp
    · rw [List.foldr_cons] at h; rw [h]; exact List.mem_cons_of_mem _ ih

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330288.main := by
  intro h1 h2 n hn
  by_cases hsmall : n ≤ 40
  · exact h1 n hn hsmall
  · have hbig : 41 ≤ n := by omega
    set L := step^[n] (List.range' 1 n) with hL
    -- No even element survives: otherwise H2 gives an odd one, and both parities after `n` steps
    -- would force the length below zero.
    have hnoeven : ∀ x ∈ L, x % 2 = 1 := by
      intro x hx
      by_contra hc
      have he : ∃ x ∈ L, x % 2 = 0 := ⟨x, hx, by omega⟩
      have ho := h2 n hbig n he
      have hlen := length_le_of_both (List.range' 1 n) n ho he
      rw [← hL, List.length_range'] at hlen
      have hne : L ≠ [] := iterate_ne_nil (List.range' 1 n) (by
        intro h; have := congrArg List.length h; simp at this; omega) n
      have : L.length ≠ 0 := by simpa using hne
      omega
    have hne : L ≠ [] := iterate_ne_nil (List.range' 1 n) (by
      intro h; have := congrArg List.length h; simp at this; omega) n
    have hmem := foldr_max_mem L hne
    have hodd := hnoeven _ hmem
    have : a n = L.foldr max 0 := rfl
    constructor
    · intro h; omega
    · intro h; omega

end OMA.R_oeis_a330288_R1
