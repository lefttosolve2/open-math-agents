import OMAStatements.S_mo_339662
import Mathlib

namespace OMA.X_mo_339662
open OMA.S_mo_339662

variable {n : ℕ}

theorem mem_wordsThrough {m : ℕ} {w : Word} : w ∈ wordsThrough m ↔ w.length ≤ m := by
  induction m generalizing w with
  | zero => cases w <;> simp [wordsThrough]
  | succ m ih =>
    cases w with
    | nil => simp [wordsThrough]
    | cons b w => cases b <;> simp [wordsThrough, ih]

theorem binary_length_le (k : Candidate n) : (binary k).length ≤ n.log2 + 1 := by
  unfold binary
  rw [List.length_reverse, Nat.size_eq_bits_len, Nat.size_le]
  exact lt_of_le_of_lt k.isLt Nat.lt_log2_self

theorem binary_length_le_longest (k : Candidate n) : (binary k).length ≤ longest n :=
  Finset.le_sup (f := fun k => (binary k).length) (Finset.mem_univ k)

theorem exists_query (q : Word) : ∃ q' ∈ queries n, ∀ k : Candidate n, truth q' k = truth q k := by
  by_cases h : q.length ≤ longest n + 1
  · exact ⟨q, mem_wordsThrough.2 h, fun _ => rfl⟩
  · refine ⟨List.replicate (longest n + 1) false, mem_wordsThrough.2 (by simp), fun k => ?_⟩
    have hk := binary_length_le_longest k
    simp only [truth]
    rw [decide_eq_decide]
    constructor
    · intro hi; have := hi.length_le; simp at this; omega
    · intro hi; have := hi.length_le; omega

theorem step_congr {S : State n} {q q' : Word} (h : ∀ k : Candidate n, truth q' k = truth q k)
    (b : Bool) : step S q' b = step S q b := by
  simp only [step, h]

theorem possible_step (S : State n) (q : Word) (b : Bool) (k : Candidate n) (e : ℕ) :
    possible S k ((if truth q k = b then 0 else 1) + e) ↔ possible (step S q b) k e := by
  unfold possible step
  by_cases h : truth q k = b
  · simp [h]
  · simp only [h, if_false, Finset.mem_filter, Finset.mem_union, ne_eq, not_false_eq_true,
      and_true, and_false, false_and, false_or]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by omega⟩
      · omega
    · rintro ⟨h1, h2⟩; left; exact ⟨h1, by omega⟩

theorem accepted_step (S : State n) (q : Word) (b : Bool) (k : Candidate n) (e : ℕ) :
    accepted true S k ((if truth q k = b then 0 else 1) + e) ↔ accepted true (step S q b) k e := by
  unfold accepted step
  by_cases h : truth q k = b
  · simp [h]
  · simp only [h, if_false, if_true, Finset.mem_filter, Finset.mem_union, ne_eq,
      not_false_eq_true, and_true, and_false, false_and, false_or, or_false]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, by omega⟩
      · omega
    · rintro ⟨h1, h2⟩; left; exact ⟨h1, by omega⟩

theorem errors_cons (k : Candidate n) (q : Word) (b : Bool) (h : Replies) :
    errors k ((q, b) :: h) = (if truth q k = b then 0 else 1) + errors k h := rfl

theorem wins_leaf (S : State n) (a : Option (Candidate n)) :
    Wins S (.leaf a) ↔ ∀ k ∈ viable S, a = some k := by
  constructor
  · intro hw k hk
    refine hw [] a (Play.leaf a) k ?_
    simp only [viable, Finset.mem_union] at hk
    rcases hk with hk | hk
    · exact Or.inl ⟨hk, by simp [errors]⟩
    · exact Or.inr ⟨hk, by simp [errors]⟩
  · intro h hs a' hp k hk
    cases hp
    apply h k
    simp only [possible, errors] at hk
    simp only [viable, Finset.mem_union]
    rcases hk with ⟨hk, _⟩ | ⟨hk, _⟩
    · exact Or.inl hk
    · exact Or.inr hk

theorem wins_ask (S : State n) (q : Word) (y z : OMA.S_mo_339662.Tree n) :
    Wins S (.ask q y z) ↔ Wins (step S q true) y ∧ Wins (step S q false) z := by
  constructor
  · intro hw
    refine ⟨fun h a hp k hk => hw _ a (Play.yes hp) k ?_, fun h a hp k hk => hw _ a (Play.no hp) k ?_⟩
    · rw [errors_cons]; exact (possible_step S q true k _).2 hk
    · rw [errors_cons]; exact (possible_step S q false k _).2 hk
  · rintro ⟨hy, hz⟩ h a hp k hk
    cases hp with
    | yes hp => exact hy _ a hp k ((possible_step S q true k _).1 (by rwa [errors_cons] at hk))
    | no hp => exact hz _ a hp k ((possible_step S q false k _).1 (by rwa [errors_cons] at hk))

theorem winsBy_leaf (S : State n) (a : Option (Candidate n)) :
    WinsBy true S (.leaf a) ↔ ∀ k ∈ S.spent, a = some k := by
  constructor
  · intro hw k hk
    exact hw [] a (Play.leaf a) k (Or.inr ⟨hk, rfl⟩)
  · intro h hs a' hp k hk
    cases hp
    apply h k
    rcases hk with ⟨_, hk⟩ | ⟨hk, _⟩
    · simp [errors] at hk
    · exact hk

theorem winsBy_ask (S : State n) (q : Word) (y z : OMA.S_mo_339662.Tree n) :
    WinsBy true S (.ask q y z) ↔ WinsBy true (step S q true) y ∧ WinsBy true (step S q false) z := by
  constructor
  · intro hw
    refine ⟨fun h a hp k hk => hw _ a (Play.yes hp) k ?_, fun h a hp k hk => hw _ a (Play.no hp) k ?_⟩
    · rw [errors_cons]; exact (accepted_step S q true k _).2 hk
    · rw [errors_cons]; exact (accepted_step S q false k _).2 hk
  · rintro ⟨hy, hz⟩ h a hp k hk
    cases hp with
    | yes hp => exact hy _ a hp k ((accepted_step S q true k _).1 (by rwa [errors_cons] at hk))
    | no hp => exact hz _ a hp k ((accepted_step S q false k _).1 (by rwa [errors_cons] at hk))

theorem win_zero_iff (S : State n) : win 0 S = true ↔ (viable S).card ≤ 1 := by simp [win]

theorem win_succ_iff (h : ℕ) (S : State n) : win (h+1) S = true ↔ (viable S).card ≤ 1 ∨
    ∃ q ∈ queries n, win h (step S q true) = true ∧ win h (step S q false) = true := by
  simp [win]

theorem win_of_card (h : ℕ) (S : State n) (hS : (viable S).card ≤ 1) : win h S = true := by
  cases h
  · exact (win_zero_iff S).2 hS
  · exact (win_succ_iff _ S).2 (Or.inl hS)

theorem win_succ_of_any (h : ℕ) (S : State n) (q : Word)
    (h1 : win h (step S q true) = true) (h2 : win h (step S q false) = true) : win (h+1) S = true := by
  obtain ⟨q', hq', ht⟩ := exists_query (n := n) q
  refine (win_succ_iff h S).2 (Or.inr ⟨q', hq', ?_, ?_⟩) <;> rw [step_congr ht] <;> assumption

theorem win_mono {h : ℕ} {S : State n} (hw : win h S = true) : win (h+1) S = true := by
  induction h generalizing S with
  | zero => exact win_of_card _ S ((win_zero_iff S).1 hw)
  | succ h ih =>
    rcases (win_succ_iff h S).1 hw with hc | ⟨q, hq, h1, h2⟩
    · exact win_of_card _ S hc
    · exact (win_succ_iff (h+1) S).2 (Or.inr ⟨q, hq, ih h1, ih h2⟩)

theorem win_mono' {h h' : ℕ} {S : State n} (hw : win h S = true) (hh : h ≤ h') : win h' S = true := by
  induction hh with
  | refl => exact hw
  | step _ ih => exact win_mono ih

theorem exists_leaf_of_card (S : State n) (hc : (viable S).card ≤ 1) :
    ∃ a : Option (Candidate n), ∀ k ∈ viable S, a = some k := by
  rcases (viable S).eq_empty_or_nonempty with he | ⟨x, hx⟩
  · exact ⟨none, fun k hk => by simp [he] at hk⟩
  · exact ⟨some x, fun k hk => by rw [Finset.card_le_one.1 hc x hx k hk]⟩

theorem win_iff_tree (h : ℕ) (S : State n) :
    win h S = true ↔ ∃ T : OMA.S_mo_339662.Tree n, T.height ≤ h ∧ Wins S T := by
  constructor
  · intro hw
    induction h generalizing S with
    | zero =>
      obtain ⟨a, ha⟩ := exists_leaf_of_card S ((win_zero_iff S).1 hw)
      exact ⟨.leaf a, le_refl _, (wins_leaf S a).2 ha⟩
    | succ h ih =>
      rcases (win_succ_iff h S).1 hw with hc | ⟨q, _, h1, h2⟩
      · obtain ⟨a, ha⟩ := exists_leaf_of_card S hc
        exact ⟨.leaf a, Nat.zero_le _, (wins_leaf S a).2 ha⟩
      · obtain ⟨y, hy, wy⟩ := ih _ h1
        obtain ⟨z, hz, wz⟩ := ih _ h2
        refine ⟨.ask q y z, ?_, (wins_ask S q y z).2 ⟨wy, wz⟩⟩
        simp only [OMA.S_mo_339662.Tree.height]; omega
  · rintro ⟨T, hT, hw⟩
    induction T generalizing h S with
    | leaf a =>
      apply win_of_card
      rw [wins_leaf] at hw
      exact Finset.card_le_one.2 fun x hx y hy => Option.some_injective _ ((hw x hx).symm.trans (hw y hy))
    | ask q y z ihy ihz =>
      rw [wins_ask] at hw
      simp only [OMA.S_mo_339662.Tree.height] at hT
      obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
      exact win_succ_of_any h' S q (ihy h' _ (by omega) hw.1) (ihz h' _ (by omega) hw.2)

theorem part1b (h : ℕ) (S : State n) (hc : 1 < (viable S).card) (hw : win (h+1) S = true) :
    ∃ q, winningQuestion false h S = some q ∧ ∀ b, win h (step S q b) = true := by
  rcases (win_succ_iff h S).1 hw with hc' | ⟨q, hq, h1, h2⟩
  · omega
  · have hne : ((queries n).filter (fun q => win h (step S q true) = true ∧
        win h (step S q false) = true)).Nonempty := ⟨q, Finset.mem_filter.2 ⟨hq, h1, h2⟩⟩
    refine ⟨((queries n).filter (fun q => win h (step S q true) = true ∧
        win h (step S q false) = true)).min' hne, ?_, ?_⟩
    · simp only [winningQuestion]
      simp only [Bool.false_eq_true, if_false]
      rw [dif_pos hne]
    · have hm := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
      intro b; cases b
      · exact hm.2
      · exact hm.1

theorem part1c (h : ℕ) (S : State n) (q : Word) (hw : win (h+1) S = false) :
    win h (step S q (respond h S q)) = false ∧ 1 < (viable (step S q (respond h S q))).card := by
  have hw' : ¬ ((viable S).card ≤ 1 ∨ ∃ q ∈ queries n, win h (step S q true) = true ∧
      win h (step S q false) = true) := by
    rw [← win_succ_iff]; simp [hw]
  push_neg at hw'
  obtain ⟨q', hq', ht⟩ := exists_query (n := n) q
  have key := hw'.2 q' hq'
  rw [step_congr ht, step_congr ht] at key
  have hlose : win h (step S q (respond h S q)) = false := by
    unfold respond
    cases hwt : win h (step S q true)
    · simpa using hwt
    · simpa using key hwt
  refine ⟨hlose, ?_⟩
  by_contra hc
  push_neg at hc
  rw [win_of_card h _ hc] at hlose
  exact Bool.noConfusion hlose

theorem exactWin_zero_iff (S : State n) : exactWin 0 S = true ↔ S.spent.card ≤ 1 := by
  simp [exactWin]

theorem exactWin_succ_iff (h : ℕ) (S : State n) : exactWin (h+1) S = true ↔
    ∃ q ∈ queries n, exactWin h (step S q true) = true ∧ exactWin h (step S q false) = true := by
  simp [exactWin]

theorem exactWin_succ_of_any (h : ℕ) (S : State n) (q : Word)
    (h1 : exactWin h (step S q true) = true) (h2 : exactWin h (step S q false) = true) :
    exactWin (h+1) S = true := by
  obtain ⟨q', hq', ht⟩ := exists_query (n := n) q
  refine (exactWin_succ_iff h S).2 ⟨q', hq', ?_, ?_⟩ <;> rw [step_congr ht] <;> assumption

theorem viable_step_subset (S : State n) (q : Word) (b : Bool) : viable (step S q b) ⊆ viable S := by
  intro k hk
  simp only [viable, step, Finset.mem_union, Finset.mem_filter] at hk ⊢
  tauto

theorem spent_subset_viable (S : State n) : S.spent ⊆ viable S := Finset.subset_union_right

theorem exactWin_of_card (h : ℕ) (S : State n) (hc : (viable S).card ≤ 1) : exactWin h S = true := by
  induction h generalizing S with
  | zero => exact (exactWin_zero_iff S).2 ((Finset.card_le_card (spent_subset_viable S)).trans hc)
  | succ h ih =>
    exact exactWin_succ_of_any h S [] (ih _ ((Finset.card_le_card (viable_step_subset S [] true)).trans hc))
      (ih _ ((Finset.card_le_card (viable_step_subset S [] false)).trans hc))

theorem exactWin_iff_tree (h : ℕ) (S : State n) :
    exactWin h S = true ↔ ∃ T : OMA.S_mo_339662.Tree n, FixedDepth T h ∧ WinsBy true S T := by
  constructor
  · intro hw
    induction h generalizing S with
    | zero =>
      have hc := (exactWin_zero_iff S).1 hw
      rcases S.spent.eq_empty_or_nonempty with he | ⟨x, hx⟩
      · exact ⟨.leaf none, trivial, (winsBy_leaf S none).2 fun k hk => by simp [he] at hk⟩
      · exact ⟨.leaf (some x), trivial, (winsBy_leaf S _).2 fun k hk => by
          rw [Finset.card_le_one.1 hc x hx k hk]⟩
    | succ h ih =>
      obtain ⟨q, _, h1, h2⟩ := (exactWin_succ_iff h S).1 hw
      obtain ⟨y, hy, wy⟩ := ih _ h1
      obtain ⟨z, hz, wz⟩ := ih _ h2
      exact ⟨.ask q y z, ⟨hy, hz⟩, (winsBy_ask S q y z).2 ⟨wy, wz⟩⟩
  · rintro ⟨T, hT, hw⟩
    induction T generalizing h S with
    | leaf a =>
      cases h with
      | succ h => exact absurd hT id
      | zero =>
        rw [winsBy_leaf] at hw
        exact (exactWin_zero_iff S).2 (Finset.card_le_one.2 fun x hx y hy =>
          Option.some_injective _ ((hw x hx).symm.trans (hw y hy)))
    | ask q y z ihy ihz =>
      cases h with
      | zero => exact absurd hT id
      | succ h =>
        rw [winsBy_ask] at hw
        exact exactWin_succ_of_any h S q (ihy h _ hT.1 hw.1) (ihz h _ hT.2 hw.2)

theorem part2b (h : ℕ) (S : State n) (hw : exactWin (h+1) S = true) :
    ∃ q, winningQuestion true h S = some q ∧ ∀ b, exactWin h (step S q b) = true := by
  obtain ⟨q, hq, h1, h2⟩ := (exactWin_succ_iff h S).1 hw
  have hne : ((queries n).filter (fun q => exactWin h (step S q true) = true ∧
      exactWin h (step S q false) = true)).Nonempty := ⟨q, Finset.mem_filter.2 ⟨hq, h1, h2⟩⟩
  refine ⟨((queries n).filter (fun q => exactWin h (step S q true) = true ∧
      exactWin h (step S q false) = true)).min' hne, ?_, ?_⟩
  · simp only [winningQuestion, if_true]
    rw [dif_pos hne]
  · have hm := (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2
    intro b; cases b
    · exact hm.2
    · exact hm.1

theorem part2c (h : ℕ) (S : State n) (q : Word) (hw : exactWin (h+1) S = false) :
    exactWin h (step S q (!(exactWin h (step S q true)))) = false ∧
      1 < (viable (step S q (!(exactWin h (step S q true))))).card := by
  have hw' : ¬ (∃ q ∈ queries n, exactWin h (step S q true) = true ∧
      exactWin h (step S q false) = true) := by
    rw [← exactWin_succ_iff]; simp [hw]
  obtain ⟨q', hq', ht⟩ := exists_query (n := n) q
  have key : ¬ (exactWin h (step S q true) = true ∧ exactWin h (step S q false) = true) := by
    intro hk; apply hw'; refine ⟨q', hq', ?_⟩; rw [step_congr ht, step_congr ht]; exact hk
  have hlose : exactWin h (step S q (!(exactWin h (step S q true)))) = false := by
    cases hwt : exactWin h (step S q true)
    · simpa using hwt
    · simp only [Bool.not_true]
      cases hf : exactWin h (step S q false)
      · rfl
      · exact absurd ⟨hwt, hf⟩ key
  refine ⟨hlose, ?_⟩
  by_contra hc
  rw [not_lt] at hc
  rw [exactWin_of_card h _ hc] at hlose
  exact Bool.noConfusion hlose

/-- Lie-free solvability of a candidate set within a number of questions. -/
def LF : ℕ → Finset (Candidate n) → Prop
  | 0, C => C.card ≤ 1
  | B+1, C => C.card ≤ 1 ∨ ∃ q : Word, LF B (C.filter fun k => truth q k = true) ∧
      LF B (C.filter fun k => truth q k = false)

theorem LF_of_card (B : ℕ) (C : Finset (Candidate n)) (hc : C.card ≤ 1) : LF B C := by
  cases B
  · exact hc
  · exact Or.inl hc

theorem LF_subset {B : ℕ} {C C' : Finset (Candidate n)} (hC : LF B C) (hs : C' ⊆ C) : LF B C' := by
  induction B generalizing C C' with
  | zero => exact (Finset.card_le_card hs).trans hC
  | succ B ih =>
    rcases hC with hc | ⟨q, h1, h2⟩
    · exact Or.inl ((Finset.card_le_card hs).trans hc)
    · exact Or.inr ⟨q, ih h1 (Finset.filter_subset_filter _ hs), ih h2 (Finset.filter_subset_filter _ hs)⟩

theorem LF_mono {B : ℕ} {C : Finset (Candidate n)} (hC : LF B C) : LF (B+1) C := by
  induction B generalizing C with
  | zero => exact Or.inl hC
  | succ B ih =>
    rcases hC with hc | ⟨q, h1, h2⟩
    · exact Or.inl hc
    · exact Or.inr ⟨q, ih h1, ih h2⟩

theorem LF_mono' {B B' : ℕ} {C : Finset (Candidate n)} (hC : LF B C) (hB : B ≤ B') : LF B' C := by
  induction hB with
  | refl => exact hC
  | step _ ih => exact LF_mono ih

theorem step_spentOnly (C : Finset (Candidate n)) (q : Word) (b : Bool) :
    step ⟨∅, C⟩ q b = ⟨∅, C.filter fun k => truth q k = b⟩ := by
  simp [step]

theorem step_fresh_same (C : Finset (Candidate n)) (q : Word) (b : Bool) :
    step (step ⟨C, ∅⟩ q b) q b = ⟨C.filter fun k => truth q k = b, ∅⟩ := by
  simp only [step, State.mk.injEq]
  constructor
  · ext k; simp [Finset.mem_filter]
  · ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.notMem_empty]; tauto

theorem step_fresh_diff (C : Finset (Candidate n)) (q : Word) (b : Bool) :
    step (step ⟨C, ∅⟩ q b) q (!b) = ⟨∅, C⟩ := by
  simp only [step, State.mk.injEq]
  constructor
  · ext k; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
    rintro ⟨⟨_, h1⟩, h2⟩; rw [h1] at h2; cases b <;> simp at h2
  · ext k; cases hb : truth q k <;> cases b <;> simp [hb]

theorem viable_mk (F Sp : Finset (Candidate n)) : viable ⟨F, Sp⟩ = F ∪ Sp := rfl

theorem win_spentOnly {B : ℕ} {C : Finset (Candidate n)} (hC : LF B C) : win B ⟨∅, C⟩ = true := by
  induction B generalizing C with
  | zero => exact (win_zero_iff _).2 (by rw [viable_mk, Finset.empty_union]; exact hC)
  | succ B ih =>
    rcases hC with hc | ⟨q, h1, h2⟩
    · exact win_of_card _ _ (by rw [viable_mk, Finset.empty_union]; exact hc)
    · refine win_succ_of_any B _ q ?_ ?_ <;> rw [step_spentOnly]
      · exact ih h1
      · exact ih h2

theorem win_fresh {B : ℕ} {C : Finset (Candidate n)} (hC : LF B C) : win (2*B+1) ⟨C, ∅⟩ = true := by
  induction B generalizing C with
  | zero => exact win_of_card _ _ (by rw [viable_mk, Finset.union_empty]; exact hC)
  | succ B ih =>
    rcases hC with hc | ⟨q, h1, h2⟩
    · exact win_of_card _ _ (by rw [viable_mk, Finset.union_empty]; exact hc)
    · have hsp : win (2*B+1) ⟨∅, C⟩ = true := by
        refine win_succ_of_any (2*B) _ q ?_ ?_ <;> rw [step_spentOnly]
        · exact win_mono' (win_spentOnly h1) (by omega)
        · exact win_mono' (win_spentOnly h2) (by omega)
      have hb : ∀ b : Bool, win (2*B+2) (step ⟨C, ∅⟩ q b) = true := by
        intro b
        cases b
        · refine win_succ_of_any (2*B+1) _ q ?_ ?_
          · have := step_fresh_diff C q false; simp only [Bool.not_false] at this
            rw [this]; exact hsp
          · rw [step_fresh_same]; exact ih h2
        · refine win_succ_of_any (2*B+1) _ q ?_ ?_
          · rw [step_fresh_same]; exact ih h1
          · have := step_fresh_diff C q true; simp only [Bool.not_true] at this
            rw [this]; exact hsp
      exact win_succ_of_any (2*B+2) _ q (hb true) (hb false)

theorem exactWin_spentOnly {B h : ℕ} {C : Finset (Candidate n)} (hC : LF B C) (hh : B ≤ h) :
    exactWin h ⟨∅, C⟩ = true := by
  induction B generalizing C h with
  | zero => exact exactWin_of_card _ _ (by rw [viable_mk, Finset.empty_union]; exact hC)
  | succ B ih =>
    rcases hC with hc | ⟨q, h1, h2⟩
    · exact exactWin_of_card _ _ (by rw [viable_mk, Finset.empty_union]; exact hc)
    · obtain ⟨h', rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
      refine exactWin_succ_of_any h' _ q ?_ ?_ <;> rw [step_spentOnly]
      · exact ih h1 (by omega)
      · exact ih h2 (by omega)

theorem exactWin_fresh {B h : ℕ} {C : Finset (Candidate n)} (hC : LF B C) (hh : 2*B+1 ≤ h) :
    exactWin h ⟨C, ∅⟩ = true := by
  induction B generalizing C h with
  | zero => exact exactWin_of_card _ _ (by rw [viable_mk, Finset.union_empty]; exact hC)
  | succ B ih =>
    rcases hC with hc | ⟨q, h1, h2⟩
    · exact exactWin_of_card _ _ (by rw [viable_mk, Finset.union_empty]; exact hc)
    · obtain ⟨h', rfl⟩ : ∃ h', h = h' + 2 := ⟨h - 2, by omega⟩
      have hsp : exactWin h' ⟨∅, C⟩ = true := by
        obtain ⟨h'', rfl⟩ : ∃ h'', h' = h'' + 1 := ⟨h' - 1, by omega⟩
        refine exactWin_succ_of_any h'' _ q ?_ ?_ <;> rw [step_spentOnly]
        · exact exactWin_spentOnly h1 (by omega)
        · exact exactWin_spentOnly h2 (by omega)
      have hb : ∀ b : Bool, exactWin (h'+1) (step ⟨C, ∅⟩ q b) = true := by
        intro b
        cases b
        · refine exactWin_succ_of_any h' _ q ?_ ?_
          · have := step_fresh_diff C q false; simp only [Bool.not_false] at this
            rw [this]; exact hsp
          · rw [step_fresh_same]; exact ih h2 (by omega)
        · refine exactWin_succ_of_any h' _ q ?_ ?_
          · rw [step_fresh_same]; exact ih h1 (by omega)
          · have := step_fresh_diff C q true; simp only [Bool.not_true] at this
            rw [this]; exact hsp
      exact exactWin_succ_of_any (h'+1) _ q (hb true) (hb false)

theorem suffix_of_no_ext {w s : Word} (h : w <:+: s) (h0 : ¬ (w ++ [false]) <:+: s)
    (h1 : ¬ (w ++ [true]) <:+: s) : w <:+ s := by
  obtain ⟨a, t, rfl⟩ := h
  cases t with
  | nil => exact ⟨a, by simp⟩
  | cons c t =>
    exfalso
    have : (w ++ [c]) <:+: a ++ w ++ c :: t := ⟨a, t, by simp⟩
    cases c
    · exact h0 this
    · exact h1 this

theorem ext_infix {w s : Word} (c b : Bool) (h : (c :: w) ++ [b] <:+: s) : (w ++ [b]) <:+: s :=
  List.IsInfix.trans ⟨[c], [], by simp⟩ h

theorem eq_of_no_pre {w s : Word} (h : w <:+ s) (h0 : ¬ (false :: w) <:+: s)
    (h1 : ¬ (true :: w) <:+: s) : w = s := by
  obtain ⟨a, rfl⟩ := h
  rcases List.eq_nil_or_concat a with ha | ⟨a', c, rfl⟩
  · simp [ha]
  · exfalso
    have : (c :: w) <:+: a'.concat c ++ w := ⟨a', [], by simp⟩
    cases c
    · exact h0 this
    · exact h1 this

theorem binary_injective : Function.Injective (binary (n := n)) := by
  intro k k' h
  unfold binary at h
  have h2 : (k.val + 1).bits = (k'.val + 1).bits := List.reverse_injective h
  have h3 : Nat.digits 2 (k.val + 1) = Nat.digits 2 (k'.val + 1) := by
    rw [Nat.digits_two_eq_bits, Nat.digits_two_eq_bits, h2]
  have h4 := Nat.digits_inj_iff.1 h3
  exact Fin.ext (by omega)

theorem true_mem_bits (m : ℕ) (hm : m ≠ 0) : true ∈ m.bits := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨j, hj | hj⟩ := Nat.even_or_odd' m
    · subst hj
      have hj0 : j ≠ 0 := by omega
      rw [Nat.bit0_bits j hj0]
      exact List.mem_cons_of_mem _ (ih j (by omega) hj0)
    · subst hj
      rw [Nat.bit1_bits]
      exact List.mem_cons_self

theorem true_infix_binary (k : Candidate n) : [true] <:+: binary k := by
  have h := List.mem_reverse.2 (true_mem_bits (k.val + 1) (by omega))
  obtain ⟨s, t, hst⟩ := List.append_of_mem h
  exact ⟨s, t, by unfold binary; rw [hst]; simp⟩

def Qset (n : ℕ) (w : Word) : Finset (Candidate n) :=
  Finset.univ.filter fun k => w <:+ binary k ∧ ¬ (w ++ [false]) <:+: binary k ∧
    ¬ (w ++ [true]) <:+: binary k

def Pset (n : ℕ) (w : Word) : Finset (Candidate n) := Finset.univ.filter fun k => w <:+: binary k

theorem truth_true {q : Word} {k : Candidate n} : truth q k = true ↔ q <:+: binary k := by
  simp [truth]

theorem truth_false {q : Word} {k : Candidate n} : truth q k = false ↔ ¬ q <:+: binary k := by
  simp [truth]

theorem Pset_long {w : Word} (hw : n.log2 + 1 < w.length) : (Pset n w).card ≤ 1 := by
  have : Pset n w = ∅ := by
    ext k; simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    intro hk; have := hk.length_le; have := binary_length_le k; omega
  rw [this]; simp

theorem Qset_long {w : Word} (hw : n.log2 + 1 < w.length) : (Qset n w).card ≤ 1 := by
  have : Qset n w = ∅ := by
    ext k; simp only [Qset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    rintro ⟨hk, -⟩; have := hk.length_le; have := binary_length_le k; omega
  rw [this]; simp

theorem Q_step (w : Word) (B : ℕ) (hext : ∀ c : Bool, LF B (Qset n (c :: w))) :
    LF (B+2) (Qset n w) := by
  refine Or.inr ⟨false :: w, LF_mono (LF_subset (hext false) ?_), Or.inr ⟨true :: w,
    LF_subset (hext true) ?_, LF_of_card _ _ ?_⟩⟩
  · intro k hk
    simp only [Qset, Finset.mem_filter, Finset.mem_univ, true_and, truth_true] at hk ⊢
    obtain ⟨⟨_, h0, h1⟩, hi⟩ := hk
    have e0 : ¬ ((false :: w) ++ [false]) <:+: binary k := fun h => h0 (ext_infix _ _ h)
    have e1 : ¬ ((false :: w) ++ [true]) <:+: binary k := fun h => h1 (ext_infix _ _ h)
    exact ⟨suffix_of_no_ext hi e0 e1, e0, e1⟩
  · intro k hk
    simp only [Qset, Finset.mem_filter, Finset.mem_univ, true_and, truth_true] at hk ⊢
    obtain ⟨⟨⟨_, h0, h1⟩, _⟩, hi⟩ := hk
    have e0 : ¬ ((true :: w) ++ [false]) <:+: binary k := fun h => h0 (ext_infix _ _ h)
    have e1 : ¬ ((true :: w) ++ [true]) <:+: binary k := fun h => h1 (ext_infix _ _ h)
    exact ⟨suffix_of_no_ext hi e0 e1, e0, e1⟩
  · refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [Qset, Finset.mem_filter, Finset.mem_univ, true_and, truth_false] at ha hb
    obtain ⟨⟨⟨ha1, -, -⟩, ha2⟩, ha3⟩ := ha
    obtain ⟨⟨⟨hb1, -, -⟩, hb2⟩, hb3⟩ := hb
    exact binary_injective ((eq_of_no_pre ha1 ha2 ha3).symm.trans (eq_of_no_pre hb1 hb2 hb3))

theorem Q_bound (d : ℕ) : ∀ w : Word, n.log2 + 1 - w.length = d → LF (2*d+2) (Qset n w) := by
  induction d with
  | zero =>
    intro w hw
    exact Q_step w 0 fun c => Qset_long (by simp; omega)
  | succ d ih =>
    intro w hw
    exact Q_step w (2*d+2) fun c => ih (c :: w) (by simp; omega)

theorem P_step (w : Word) (B : ℕ) (hext : ∀ c : Bool, LF B (Pset n (w ++ [c])))
    (hQ : LF B (Qset n w)) : LF (B+2) (Pset n w) := by
  refine Or.inr ⟨w ++ [false], LF_mono (LF_subset (hext false) ?_), Or.inr ⟨w ++ [true],
    LF_subset (hext true) ?_, LF_subset hQ ?_⟩⟩
  · intro k hk
    simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and, truth_true] at hk ⊢
    exact hk.2
  · intro k hk
    simp only [Pset, Finset.mem_filter, Finset.mem_univ, true_and, truth_true] at hk ⊢
    exact hk.2
  · intro k hk
    simp only [Pset, Qset, Finset.mem_filter, Finset.mem_univ, true_and, truth_false] at hk ⊢
    obtain ⟨⟨hi, h0⟩, h1⟩ := hk
    exact ⟨suffix_of_no_ext hi h0 h1, h0, h1⟩

theorem P_bound (d : ℕ) : ∀ w : Word, n.log2 + 1 - w.length = d → LF (2*d+4) (Pset n w) := by
  induction d with
  | zero =>
    intro w hw
    exact P_step w 2 (fun c => LF_of_card _ _ (Pset_long (by simp; omega))) (Q_bound 0 w hw)
  | succ d ih =>
    intro w hw
    exact P_step w (2*d+4) (fun c => ih (w ++ [c]) (by simp; omega)) (Q_bound (d+1) w hw)

theorem LF_univ : LF (2 * n.log2 + 4) (Finset.univ : Finset (Candidate n)) := by
  have h := P_bound (n := n) (n.log2) [true] (by simp)
  have he : Pset n [true] = Finset.univ := by
    ext k; simp [Pset, true_infix_binary k]
  rwa [he] at h

def winR (R : List Word) : ℕ → State n → Bool
  | 0, S => decide ((viable S).card ≤ 1)
  | h+1, S => decide ((viable S).card ≤ 1) ||
      R.any fun q => winR R h (step S q true) && winR R h (step S q false)

theorem win_le_winR (R : List Word)
    (hR : ∀ q ∈ queries n, ∃ r ∈ R, ∀ k : Candidate n, truth r k = truth q k)
    (h : ℕ) (S : State n) (hw : win h S = true) : winR R h S = true := by
  induction h generalizing S with
  | zero => simpa [winR, win] using hw
  | succ h ih =>
    rcases (win_succ_iff h S).1 hw with hc | ⟨q, hq, h1, h2⟩
    · simp [winR, hc]
    · obtain ⟨r, hr, ht⟩ := hR q hq
      simp only [winR, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
      right
      refine ⟨r, hr, ?_, ?_⟩ <;> rw [step_congr ht] <;> apply ih <;> assumption

def R3 : List Word := [[], [false], [true, true], [false, true]]
def R4 : List Word := [[], [false], [false, false], [true, true], [false, true]]

theorem hR3 : ∀ q ∈ queries 3, ∃ r ∈ R3, ∀ k : Candidate 3, truth r k = truth q k := by decide
theorem hR4 : ∀ q ∈ queries 4, ∃ r ∈ R4, ∀ k : Candidate 4, truth r k = truth q k := by decide

theorem winR3 : winR R3 4 (initial 3) = false := by decide
theorem winR4 : winR R4 4 (initial 4) = false := by decide

theorem card_filter_ne_true (F : Finset (Candidate n)) (q : Word) :
    (F.filter fun k => truth q k ≠ true).card = (F.filter fun k => truth q k = false).card := by
  congr 1; apply Finset.filter_congr; intro k _; simp

theorem card_filter_ne_false (F : Finset (Candidate n)) (q : Word) :
    (F.filter fun k => truth q k ≠ false).card = (F.filter fun k => truth q k = true).card := by
  congr 1; apply Finset.filter_congr; intro k _; simp

theorem step_disjoint (S : State n) (hd : Disjoint S.fresh S.spent) (q : Word) (b : Bool) :
    Disjoint (step S q b).fresh (step S q b).spent := by
  simp only [step]
  rw [Finset.disjoint_union_right]
  constructor
  · exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd
  · exact Finset.disjoint_filter_filter_not _ _ _

theorem step_card (S : State n) (hd : Disjoint S.fresh S.spent) (q : Word) (b : Bool) :
    (step S q b).spent.card = (S.spent.filter fun k => truth q k = b).card +
      (S.fresh.filter fun k => truth q k ≠ b).card := by
  simp only [step]
  rw [Finset.card_union_of_disjoint]
  exact Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hd.symm

theorem volume (h : ℕ) (S : State n) (hd : Disjoint S.fresh S.spent) (hw : win h S = true) :
    (h+1) * S.fresh.card + S.spent.card ≤ 2^h := by
  induction h generalizing S with
  | zero =>
    have := (win_zero_iff S).1 hw
    rw [viable, Finset.card_union_of_disjoint hd] at this
    simp; omega
  | succ h ih =>
    rcases (win_succ_iff h S).1 hw with hc | ⟨q, _, h1, h2⟩
    · rw [viable, Finset.card_union_of_disjoint hd] at hc
      have hp : h + 2 ≤ 2^(h+1) := Nat.lt_two_pow_self
      rcases (show S.fresh.card = 0 ∨ S.fresh.card = 1 by omega) with h0 | h0
      · rw [h0]; have : 1 ≤ 2^(h+1) := Nat.one_le_two_pow; omega
      · rw [h0]; omega
    · have e1 := ih _ (step_disjoint S hd q true) h1
      have e2 := ih _ (step_disjoint S hd q false) h2
      rw [step_card S hd] at e1 e2
      simp only [step] at e1 e2
      rw [card_filter_ne_true] at e1
      rw [card_filter_ne_false] at e2
      have hF := Finset.card_filter_add_card_filter_not (s := S.fresh)
        (fun k => truth q k = true)
      have hS := Finset.card_filter_add_card_filter_not (s := S.spent)
        (fun k => truth q k = true)
      rw [card_filter_ne_true] at hF
      have hS' : (S.spent.filter fun k => ¬ truth q k = true).card =
          (S.spent.filter fun k => truth q k = false).card := by
        congr 1; apply Finset.filter_congr; intro k _; simp
      rw [hS'] at hS
      rw [pow_succ]
      nlinarith

theorem initial_eq (n : ℕ) : initial n = ⟨Finset.univ, ∅⟩ := rfl

theorem win_init {B h : ℕ} (hC : LF B (Finset.univ : Finset (Candidate n))) (hh : 2*B+1 = h) :
    win h (initial n) = true := by
  rw [initial_eq, ← hh]; exact win_fresh hC

theorem win_bound (n : ℕ) : win (4*n.log2+9) (initial n) = true := by
  have h := win_fresh (LF_univ (n := n))
  rw [initial_eq]
  rwa [show 2 * (2 * n.log2 + 4) + 1 = 4 * n.log2 + 9 by ring] at h

theorem exactWin_bound (n : ℕ) : exactWin (4*n.log2+9) (initial n) = true := by
  rw [initial_eq]
  exact exactWin_fresh (LF_univ (n := n)) (by omega)

theorem pow_ineq (x : ℕ) (hx : 3 ≤ x) : 4*x + 12 ≤ 3 * 2^x := by
  induction x, hx using Nat.le_induction with
  | base => norm_num
  | succ x hx ih => rw [pow_succ]; have : 1 ≤ 2^x := Nat.one_le_two_pow; omega

theorem log_ineq (n : ℕ) (hn : 8 ≤ n) : 4*n.log2+9 ≤ 3*(n-1) := by
  have h1 : 2 ^ n.log2 ≤ n := Nat.log2_self_le (by omega)
  have h2 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have hx : 3 ≤ n.log2 := by
    by_contra hc
    push_neg at hc
    have : 2 ^ (n.log2 + 1) ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have := pow_ineq _ hx
  omega

theorem LF2 : LF 1 (Finset.univ : Finset (Candidate 2)) :=
  Or.inr ⟨[false], LF_of_card _ _ (by decide), LF_of_card _ _ (by decide)⟩

theorem LF3 : LF 2 (Finset.univ : Finset (Candidate 3)) :=
  Or.inr ⟨[false], LF_of_card _ _ (by decide),
    Or.inr ⟨[true, true], LF_of_card _ _ (by decide), LF_of_card _ _ (by decide)⟩⟩

theorem LF4 : LF 2 (Finset.univ : Finset (Candidate 4)) :=
  Or.inr ⟨[false], Or.inr ⟨[false, false], LF_of_card _ _ (by decide), LF_of_card _ _ (by decide)⟩,
    Or.inr ⟨[true, true], LF_of_card _ _ (by decide), LF_of_card _ _ (by decide)⟩⟩

theorem LF5 : LF 3 (Finset.univ : Finset (Candidate 5)) :=
  Or.inr ⟨[false],
    Or.inr ⟨[false, false], LF_of_card _ _ (by decide),
      Or.inr ⟨[false, true], LF_of_card _ _ (by decide), LF_of_card _ _ (by decide)⟩⟩,
    Or.inr ⟨[true, true], LF_of_card _ _ (by decide), LF_of_card _ _ (by decide)⟩⟩

theorem LF6 : LF 4 (Finset.univ : Finset (Candidate 6)) :=
  Or.inr ⟨[false],
    Or.inr ⟨[false, false], LF_of_card _ _ (by decide),
      Or.inr ⟨[false, true], LF_of_card _ _ (by decide),
        Or.inr ⟨[true, true], LF_of_card _ _ (by decide), LF_of_card _ _ (by decide)⟩⟩⟩,
    Or.inr ⟨[true, true], LF_of_card _ _ (by decide), LF_of_card _ _ (by decide)⟩⟩

theorem choices_nonempty (n : ℕ) :
    ((Finset.range (3*(n-1)+1)).filter (fun h => win h (initial n) = true)).Nonempty := by
  by_cases hn : 8 ≤ n
  · exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := log_ineq n hn; omega),
      win_bound n⟩⟩
  · have hn' : n ≤ 7 := by omega
    interval_cases n
    · exact ⟨0, by decide⟩
    · exact ⟨0, by decide⟩
    · exact ⟨3, Finset.mem_filter.2 ⟨by simp, win_init LF2 (by norm_num)⟩⟩
    · exact ⟨5, Finset.mem_filter.2 ⟨by simp, win_init LF3 (by norm_num)⟩⟩
    · exact ⟨5, Finset.mem_filter.2 ⟨by simp, win_init LF4 (by norm_num)⟩⟩
    · exact ⟨7, Finset.mem_filter.2 ⟨by simp, win_init LF5 (by norm_num)⟩⟩
    · exact ⟨9, Finset.mem_filter.2 ⟨by simp, win_init LF6 (by norm_num)⟩⟩
    · exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by decide), win_bound 7⟩⟩

theorem optimal_eq (n : ℕ) : optimal n =
    ((Finset.range (3*(n-1)+1)).filter (fun h => win h (initial n) = true)).min'
      (choices_nonempty n) := by
  unfold optimal
  dsimp only
  rw [dif_pos (choices_nonempty n)]

theorem optimal_spec (n : ℕ) (h : ℕ) : optimal n ≤ h ↔ win h (initial n) = true := by
  rw [optimal_eq]
  have hm := Finset.mem_filter.1 (Finset.min'_mem _ (choices_nonempty n))
  constructor
  · intro hle; exact win_mono' hm.2 hle
  · intro hw
    by_cases hh : h ≤ 3*(n-1)
    · exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hw⟩)
    · have := Finset.mem_range.1 hm.1; omega

theorem exact_nonempty (n : ℕ) :
    ((Finset.range (4*n.log2+9+1)).filter
      (fun h => 0 < h ∧ exactWin h (initial n) = true)).Nonempty :=
  ⟨_, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega, exactWin_bound n⟩⟩

theorem exactOptimal_eq (n : ℕ) : exactOptimal n =
    ((Finset.range (4*n.log2+9+1)).filter
      (fun h => 0 < h ∧ exactWin h (initial n) = true)).min' (exact_nonempty n) := by
  unfold exactOptimal
  dsimp only
  rw [dif_pos (exact_nonempty n)]

theorem part3 (n : ℕ) :
    (∀ h, optimal n ≤ h ↔ ∃ T : OMA.S_mo_339662.Tree n, T.height ≤ h ∧ Wins (initial n) T) ∧
      (optimal n+1) * n ≤ 2 ^ optimal n ∧ optimal n ≤ 4*n.log2+9 ∧
      0 < exactOptimal n ∧ exactOptimal n ≤ 4*n.log2+9 ∧
      exactWin (exactOptimal n) (initial n) = true ∧
      (∀ h, 0 < h → exactWin h (initial n) = true → exactOptimal n ≤ h) := by
  have hm := Finset.mem_filter.1 (Finset.min'_mem _ (exact_nonempty n))
  refine ⟨fun h => (optimal_spec n h).trans (win_iff_tree h _), ?_, (optimal_spec n _).2 (win_bound n),
    ?_, ?_, ?_, ?_⟩
  · have hw := (optimal_spec n (optimal n)).1 le_rfl
    have hv := volume _ _ (by rw [initial_eq]; exact Finset.disjoint_empty_right _) hw
    rw [initial_eq] at hv
    simpa using hv
  · rw [exactOptimal_eq]; exact hm.2.1
  · rw [exactOptimal_eq]; have := Finset.mem_range.1 hm.1; omega
  · rw [exactOptimal_eq]; exact hm.2.2
  · intro h hh hw
    rw [exactOptimal_eq]
    by_cases hb : h ≤ 4*n.log2+9
    · exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hh, hw⟩)
    · have := Finset.mem_range.1 hm.1; omega

theorem not_win3 (h : ℕ) (hh : h ≤ 4) : win h (initial 3) = false := by
  cases hw : win h (initial 3)
  · rfl
  · have := win_le_winR R3 hR3 4 _ (win_mono' hw hh)
    rw [winR3] at this; exact absurd this Bool.false_ne_true

theorem not_win4 (h : ℕ) (hh : h ≤ 4) : win h (initial 4) = false := by
  cases hw : win h (initial 4)
  · rfl
  · have := win_le_winR R4 hR4 4 _ (win_mono' hw hh)
    rw [winR4] at this; exact absurd this Bool.false_ne_true

theorem optimal3 : optimal 3 = 5 := by
  apply le_antisymm
  · exact (optimal_spec 3 5).2 (win_init LF3 (by norm_num))
  · by_contra hc
    have h4 : optimal 3 ≤ 4 := by omega
    have e1 := (optimal_spec 3 (optimal 3)).1 le_rfl
    have e2 := not_win3 (optimal 3) h4
    exact Bool.noConfusion (e1.symm.trans e2)

theorem optimal4 : optimal 4 = 5 := by
  apply le_antisymm
  · exact (optimal_spec 4 5).2 (win_init LF4 (by norm_num))
  · by_contra hc
    have h4 : optimal 4 ≤ 4 := by omega
    have e1 := (optimal_spec 4 (optimal 4)).1 le_rfl
    have e2 := not_win4 (optimal 4) h4
    exact Bool.noConfusion (e1.symm.trans e2)

end OMA.X_mo_339662

open OMA.X_mo_339662 in
theorem OMA.solution : type_of% @OMA.S_mo_339662.main := by
  refine ⟨fun n h S => ⟨win_iff_tree h S, part1b h S, fun q hw => part1c h S q hw⟩,
    fun n h S => ⟨exactWin_iff_tree h S, part2b h S, fun q hw => part2c h S q hw⟩,
    part3, optimal3, optimal4⟩
