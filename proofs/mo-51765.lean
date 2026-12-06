import OMAStatements.S_mo_51765
import Mathlib

open OMA.S_mo_51765

universe u v
variable {α : Type u} {σ : Type v}

private def transformDFA (M : DFA α σ) : DFA α (σ → σ) where
  step f a := fun s => M.step (f s) a
  start := id
  accept := Set.univ

private theorem transform_evalFrom (M : DFA α σ) (f : σ → σ)
    (w : List α) :
    (transformDFA M).evalFrom f w =
      fun s => M.evalFrom (f s) w := by
  induction w generalizing f with
  | nil => rfl
  | cons a w ih =>
    funext s
    simp only [DFA.evalFrom_cons, ih]
    rfl

private theorem transform_eval (M : DFA α σ) (w : List α) :
    (transformDFA M).eval w = fun s => M.evalFrom s w := by
  simpa only [DFA.eval, transformDFA, id_eq] using
    transform_evalFrom M id w

private theorem DFA.short_rep [Fintype σ]
    (M : DFA α σ) (w : List α) :
    ∃ v : List α, v.length < Fintype.card σ ∧ M.eval v = M.eval w := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    by_cases hw : w.length < Fintype.card σ
    · exact ⟨w, hw, rfl⟩
    · have hge : Fintype.card σ ≤ w.length := by omega
      obtain ⟨q,a,b,c,habc,hab,hb,ha,hloop,hc⟩ :=
        M.evalFrom_split (s:=M.start) (t:=M.eval w) hge rfl
      have hv : M.eval (a ++ c) = M.eval w := by
        change M.evalFrom M.start (a ++ c) = M.evalFrom M.start w
        rw [habc, M.evalFrom_of_append, M.evalFrom_of_append,
          M.evalFrom_of_append, ha, hloop]
      have hlt : (a ++ c).length < w.length := by
        have hbpos : 0 < b.length := List.length_pos_of_ne_nil hb
        rw [habc]
        simp only [List.length_append]
        omega
      obtain ⟨v,hvlen,hveq⟩ := ih (a++c).length (by omega) (a++c) rfl
      exact ⟨v,hvlen,hveq.trans hv⟩


private theorem repeatWord_succ (w : List α) (k : ℕ) :
    repeatWord w (k+1) = repeatWord w k ++ w := by
  simp [repeatWord, List.replicate_succ', List.flatten_append]

private theorem DFA.evalFrom_repeat (M : DFA α σ) (w : List α)
    (s : σ) (n : ℕ) :
    M.evalFrom s (repeatWord w n) =
      (fun t : σ => M.evalFrom t w)^[n] s := by
  induction n with
  | zero => simp [repeatWord]
  | succ n ih =>
    rw [repeatWord_succ, M.evalFrom_of_append, ih,
      Function.iterate_succ_apply']

private def unaryDFA (f : σ → σ) (s : σ) : DFA Unit σ where
  step t _ := f t
  start := f s
  accept := Set.univ

private theorem unitList (w : List Unit) :
    w = List.replicate w.length () := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    cases a
    simpa only [List.length_cons, List.replicate_succ] using
      congrArg (List.cons ()) ih

private theorem unary_eval (f : σ → σ) (s : σ) (n : ℕ) :
    (unaryDFA f s).eval (List.replicate n ()) =
      f^[n] (f s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', DFA.eval_append_singleton, ih,
      Function.iterate_succ_apply']
    rfl

private theorem iterate_short [Fintype σ] (f : σ → σ) (s : σ)
    (k : ℕ) (hk : 0 < k) :
    ∃ j : ℕ, 0 < j ∧ j ≤ Fintype.card σ ∧ f^[j] s = f^[k] s := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  obtain ⟨v, hvlen, hveq⟩ :=
    (unaryDFA f s).short_rep (List.replicate n ())
  refine ⟨v.length + 1, by omega, by omega, ?_⟩
  calc
    f^[v.length + 1] s = f^[v.length] (f s) := by
      simpa only [Nat.succ_eq_add_one] using Function.iterate_succ_apply f v.length s
    _ = f^[n] (f s) := by
      rw [← unary_eval f s v.length, ← unary_eval f s n, ← unitList v]
      exact hveq
    _ = f^[n + 1] s := by
      simpa only [Nat.succ_eq_add_one] using
        (Function.iterate_succ_apply f n s).symm

private theorem eval_repeat_eq (M : DFA α σ)
    (v w : List α)
    (h : ∀ s, M.evalFrom s v = M.evalFrom s w) (k : ℕ) :
    M.eval (repeatWord v k) = M.eval (repeatWord w k) := by
  change M.evalFrom M.start (repeatWord v k) =
    M.evalFrom M.start (repeatWord w k)
  rw [DFA.evalFrom_repeat, DFA.evalFrom_repeat]
  have heq : (fun s => M.evalFrom s v) =
      (fun s => M.evalFrom s w) := funext h
  rw [heq]

private theorem eval_repeat_short (M : DFA α σ) [Fintype σ]
    (w : List α) (k : ℕ) (hk : 0 < k) :
    ∃ j : ℕ, 0 < j ∧ j ≤ Fintype.card σ ∧
      M.eval (repeatWord w j) = M.eval (repeatWord w k) := by
  obtain ⟨j,hj,hjle,heq⟩ :=
    iterate_short (fun s => M.evalFrom s w) M.start k hk
  refine ⟨j,hj,hjle,?_⟩
  change M.evalFrom M.start (repeatWord w j) =
    M.evalFrom M.start (repeatWord w k)
  rwa [DFA.evalFrom_repeat, DFA.evalFrom_repeat]

private theorem circular_iff_small [Fintype α] [Fintype σ]
    [DecidableEq α] [DecidableEq σ] (M : DFA α σ) :
    Circular M ↔ SmallCheck M := by
  constructor
  · intro hc n w hacc k
    exact hc w.1 hacc (k.val+1) (by omega)
  · intro hc w hacc k hk
    obtain ⟨v, hvlen, hvtrans⟩ := (transformDFA M).short_rep w
    have htrans : ∀ s, M.evalFrom s v = M.evalFrom s w := by
      intro s
      have heq := congrArg (fun f : σ → σ => f s) hvtrans
      simpa only [transform_eval] using heq
    have hvacc : M.eval v ∈ M.accept := by
      change M.evalFrom M.start v ∈ M.accept
      rw [htrans M.start]
      exact hacc
    obtain ⟨j,hjpos,hjle,hjeq⟩ := eval_repeat_short M w k hk
    have hshort : v.length < Fintype.card (σ → σ) := hvlen
    have hkl : j-1 < Fintype.card σ := by omega
    have hsmall :=
      hc ⟨v.length,hshort⟩ (⟨v,rfl⟩ : List.Vector α v.length)
        hvacc ⟨j-1,hkl⟩
    have hident : (j-1)+1=j := by omega
    rw [hident] at hsmall
    rw [← hjeq, ← eval_repeat_eq M v w htrans j]
    exact hsmall




theorem OMA.solution : type_of% @OMA.S_mo_51765.main := by
  intro α σ _ _ _ _ M _
  have h : circularDecision M = true ↔ SmallCheck M := by
    unfold circularDecision
    simp
  exact h.trans (circular_iff_small M).symm
