import OMAStatements.S_mo_324117
import Mathlib

open OMA.S_mo_324117 in
theorem run_head_324117 : ∀ (w : List Bool) (j : ℕ), ∃ a t, run w j = a :: t ∧ j ≤ a := by
  intro w
  induction w with
  | nil => intro j; exact ⟨j, [], by simp [run], le_refl j⟩
  | cons b w ih =>
    intro j
    cases b with
    | true =>
      obtain ⟨a, t, h, hj⟩ := ih (j + 1)
      exact ⟨a, t, by simp [run, h], by omega⟩
    | false => exact ⟨j, run w 1, by simp [run], le_refl j⟩

open OMA.S_mo_324117 in
theorem run_sum_324117 : ∀ (w : List Bool) (j : ℕ), (run w j).sum = w.length + j := by
  intro w
  induction w with
  | nil => intro j; simp [run]
  | cons b w ih =>
    intro j
    cases b with
    | true => simp only [run, if_true, ih, List.length_cons]; omega
    | false =>
      simp only [run, Bool.false_eq_true, if_false, List.sum_cons, ih, List.length_cons]; omega

open OMA.S_mo_324117 in
theorem run_pos_324117 : ∀ (w : List Bool) (j : ℕ), 0 < j → ∀ x ∈ run w j, 0 < x := by
  intro w
  induction w with
  | nil => intro j hj x hx; simp [run] at hx; omega
  | cons b w ih =>
    intro j hj x hx
    cases b with
    | true => simp only [run, if_true] at hx; exact ih (j + 1) (by omega) x hx
    | false =>
      simp only [run, Bool.false_eq_true, if_false, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hj
      · exact ih 1 one_pos x hx

open OMA.S_mo_324117 in
theorem run_inj_324117 : ∀ (w w' : List Bool) (j : ℕ), run w j = run w' j → w = w' := by
  intro w
  induction w with
  | nil =>
    intro w' j h
    cases w' with
    | nil => rfl
    | cons b w' =>
      exfalso
      cases b with
      | true =>
        have h1 := congrArg List.sum h
        simp only [run, if_true, run_sum_324117, List.sum_cons, List.sum_nil] at h1
        omega
      | false =>
        simp only [run, Bool.false_eq_true, if_false, List.cons.injEq, true_and] at h
        obtain ⟨a, t, ht, _⟩ := run_head_324117 w' 1
        rw [ht] at h; simp at h
  | cons b w ih =>
    intro w' j h
    cases w' with
    | nil =>
      exfalso
      cases b with
      | true =>
        have h1 := congrArg List.sum h
        simp only [run, if_true, run_sum_324117, List.sum_cons, List.sum_nil] at h1
        omega
      | false =>
        simp only [run, Bool.false_eq_true, if_false, List.cons.injEq, true_and] at h
        obtain ⟨a, t, ht, _⟩ := run_head_324117 w 1
        rw [ht] at h; simp at h
    | cons b' w' =>
      cases b with
      | true =>
        cases b' with
        | true =>
          simp only [run, if_true] at h
          rw [ih w' (j + 1) h]
        | false =>
          exfalso
          simp only [run, if_true, Bool.false_eq_true, if_false] at h
          obtain ⟨a, t, ht, ha⟩ := run_head_324117 w (j + 1)
          rw [ht, List.cons.injEq] at h
          omega
      | false =>
        cases b' with
        | true =>
          exfalso
          simp only [run, if_true, Bool.false_eq_true, if_false] at h
          obtain ⟨a, t, ht, ha⟩ := run_head_324117 w' (j + 1)
          rw [ht, List.cons.injEq] at h
          omega
        | false =>
          simp only [run, Bool.false_eq_true, if_false, List.cons.injEq, true_and] at h
          rw [ih w' 1 h]

open OMA.S_mo_324117 in
theorem run_rep_324117 : ∀ (m : ℕ) (w : List Bool) (j : ℕ),
    run (List.replicate m true ++ w) j = run w (j + m) := by
  intro m
  induction m with
  | zero => intro w j; simp
  | succ m ih =>
    intro w j
    rw [List.replicate_succ, List.cons_append]
    simp only [run, if_true]
    rw [ih]; congr 1; omega

open OMA.S_mo_324117 in
theorem run_surj_324117 : ∀ c : List ℕ, (∀ x ∈ c, 0 < x) → c ≠ [] → ∃ w, run w 1 = c := by
  intro c
  induction c with
  | nil => intro _ h; exact absurd rfl h
  | cons a t ih =>
    intro hpos _
    have ha : 0 < a := hpos a (by simp)
    by_cases ht : t = []
    · subst ht
      refine ⟨List.replicate (a - 1) true, ?_⟩
      have := run_rep_324117 (a - 1) [] 1
      rw [List.append_nil] at this
      rw [this]; simp only [run]; congr 1; omega
    · obtain ⟨w', hw'⟩ := ih (fun x hx => hpos x (by simp [hx])) ht
      refine ⟨List.replicate (a - 1) true ++ false :: w', ?_⟩
      rw [run_rep_324117]
      simp only [run, Bool.false_eq_true, if_false, hw']
      congr 1; omega

open OMA.S_mo_324117 in
theorem OMA.solution : type_of% @OMA.S_mo_324117.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro w hw
    simp only [Set.mem_setOf_eq] at hw ⊢
    refine ⟨run_pos_324117 w 1 one_pos, ?_⟩
    simp only [f]; rw [run_sum_324117, hw]
  · intro w _ w' _ h
    exact run_inj_324117 w w' 1 h
  · intro c hc
    simp only [Set.mem_setOf_eq] at hc
    have hne : c ≠ [] := by intro h; rw [h] at hc; simp at hc
    obtain ⟨w, hw⟩ := run_surj_324117 c hc.1 hne
    refine ⟨w, ?_, hw⟩
    simp only [Set.mem_setOf_eq]
    have := run_sum_324117 w 1
    rw [hw, hc.2] at this
    omega
