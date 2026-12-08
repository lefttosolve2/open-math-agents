import OMAStatements.S_mo_283411
import Mathlib

theorem Ytr_down {C : Type*} {s : C → C → Prop} {c : C} {m : ℕ}
    (h : OMA.S_mo_283411.HasTrace s c m) : ∀ k, k ≤ m → OMA.S_mo_283411.HasTrace s c k := by
  induction h with
  | zero c => intro k hk; rw [Nat.le_zero.1 hk]; exact OMA.S_mo_283411.HasTrace.zero c
  | next hst _ ih =>
    intro k hk
    rcases k with _ | k
    · exact OMA.S_mo_283411.HasTrace.zero _
    · exact OMA.S_mo_283411.HasTrace.next hst (ih k (by omega))

theorem Ytr_proj {C Q : Type*} {s : C → C → Prop} {e : Q → Q → Prop} {r : C → Q}
    (hr : ∀ c d, s c d → e (r c) (r d)) {c : C} {m : ℕ}
    (h : OMA.S_mo_283411.HasTrace s c m) : OMA.S_mo_283411.HasTrace e (r c) m := by
  induction h with
  | zero c => exact OMA.S_mo_283411.HasTrace.zero _
  | next hst _ ih => exact OMA.S_mo_283411.HasTrace.next (hr _ _ hst) ih

theorem Ytr_succ {Q : Type*} [Finite Q] {e : Q → Q → Prop} {q : Q}
    (hq : ∀ m, OMA.S_mo_283411.HasTrace e q m) :
    ∃ q', e q q' ∧ ∀ m, OMA.S_mo_283411.HasTrace e q' m := by
  classical
  by_contra hcon
  push Not at hcon
  let b : Q → ℕ := fun q' => if h : e q q' then Nat.find (hcon q' h) else 0
  obtain ⟨M, hM⟩ := (Set.finite_range b).bddAbove
  have hq1 := hq (M + 1)
  cases hq1 with
  | next hst htr =>
    rename_i q'
    have hb : b q' ≤ M := hM ⟨q', rfl⟩
    have hspec : ¬ OMA.S_mo_283411.HasTrace e q' (b q') := by
      simp only [b, dif_pos hst]
      exact Nat.find_spec (hcon q' hst)
    exact hspec (Ytr_down htr _ hb)

theorem Ytr_inf {Q : Type*} [Finite Q] {e : Q → Q → Prop} {q : Q}
    (hq : ∀ m, OMA.S_mo_283411.HasTrace e q m) :
    ∃ g : ℕ → Q, g 0 = q ∧ ∀ n, e (g n) (g (n + 1)) := by
  classical
  let B : Q → Prop := fun x => ∀ m, OMA.S_mo_283411.HasTrace e x m
  let sc : Q → Q := fun x => if h : B x then Classical.choose (Ytr_succ (e := e) h) else x
  have hsc : ∀ x, B x → e x (sc x) ∧ B (sc x) := by
    intro x hx
    simp only [sc, dif_pos hx]
    exact Classical.choose_spec (Ytr_succ (e := e) hx)
  have hB : ∀ n, B (sc^[n] q) := by
    intro n
    induction n with
    | zero => exact hq
    | succ n ih => rw [Function.iterate_succ_apply']; exact (hsc _ ih).2
  refine ⟨fun n => sc^[n] q, rfl, fun n => ?_⟩
  show e (sc^[n] q) (sc^[n+1] q)
  rw [Function.iterate_succ_apply']
  exact (hsc _ (hB n)).1

theorem Ytr_lift {C Q : Type*} {s : C → C → Prop} {e : Q → Q → Prop} {r : C → Q}
    (hl : ∀ c q, e (r c) q → ∃ d, s c d ∧ r d = q) (g : ℕ → Q) (hg : ∀ n, e (g n) (g (n + 1)))
    (c0 : C) (h0 : r c0 = g 0) : ∃ f : ℕ → C, f 0 = c0 ∧ ∀ n, s (f n) (f (n + 1)) := by
  classical
  let nx : ℕ → C → C := fun n c =>
    if h : ∃ d, s c d ∧ r d = g (n + 1) then Classical.choose h else c
  let f : ℕ → C := fun n => Nat.rec c0 (fun k c => nx k c) n
  have hf : ∀ n, r (f n) = g n ∧ s (f n) (f (n + 1)) := by
    intro n
    induction n with
    | zero =>
      have h : ∃ d, s c0 d ∧ r d = g (0 + 1) := hl c0 _ (h0 ▸ hg 0)
      refine ⟨h0, ?_⟩
      show s c0 (nx 0 c0); simp only [nx, dif_pos h]; exact (Classical.choose_spec h).1
    | succ n ih =>
      have h : ∃ d, s (f n) d ∧ r d = g (n + 1) := hl (f n) _ (ih.1 ▸ hg n)
      have hr1 : r (f (n + 1)) = g (n + 1) := by
        show r (nx n (f n)) = _; simp only [nx, dif_pos h]; exact (Classical.choose_spec h).2
      refine ⟨hr1, ?_⟩
      have h' : ∃ d, s (f (n + 1)) d ∧ r d = g (n + 1 + 1) := hl (f (n + 1)) _ (hr1 ▸ hg (n + 1))
      show s (f (n + 1)) (nx (n + 1) (f (n + 1))); simp only [nx, dif_pos h']; exact (Classical.choose_spec h').1
  exact ⟨f, rfl, fun n => (hf n).2⟩

theorem OMA.solution : type_of% @OMA.S_mo_283411.main := by
  intro C Q _ step edge region start hr hl hno
  by_contra hcon
  push Not at hcon
  have hk : ∀ k, ∃ m, k ≤ m ∧ OMA.S_mo_283411.HasTrace step start m := by
    intro k
    induction k with
    | zero => exact ⟨0, le_rfl, OMA.S_mo_283411.HasTrace.zero _⟩
    | succ k ih =>
      obtain ⟨m, hm, ht⟩ := ih
      obtain ⟨m', ht', hlt⟩ := hcon m ht
      exact ⟨m', by omega, ht'⟩
  have hall : ∀ m, OMA.S_mo_283411.HasTrace edge (region start) m := by
    intro m
    obtain ⟨m', hm, ht⟩ := hk m
    exact Ytr_proj hr (Ytr_down ht m hm)
  obtain ⟨g, hg0, hg⟩ := Ytr_inf hall
  exact hno (Ytr_lift hl g hg start hg0.symm)
